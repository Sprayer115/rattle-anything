use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use assert_cmd::cargo::cargo_bin_cmd;

fn copy_tree(source: &Path, destination: &Path) {
    fs::create_dir_all(destination).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let entry = entry.unwrap();
        let dest = destination.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &dest);
        } else {
            fs::copy(entry.path(), dest).unwrap();
        }
    }
}

fn invoke(project: &Path, args: &[&str], expected: i32) -> String {
    let output = cargo_bin_cmd!("rattle-anything")
        .arg("-C")
        .arg(project)
        .args(["--worker", "fake"])
        .args(args)
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(expected), "{args:?}: {text}");
    assert!(!text.contains("verification: proved"), "{args:?}: {text}");
    assert!(
        !text.contains(r#""verification":"proved""#),
        "{args:?}: {text}"
    );
    text
}

#[test]
fn missing_manifest_names_init_in_every_command() {
    let temp = tempfile::tempdir().unwrap();
    let expected = format!(
        "no rattle-anything.toml in {}. Run `rattle-anything init` or pass -C DIR",
        temp.path().display()
    );
    for args in [
        &["record"][..],
        &["compare"],
        &["infer"],
        &["accept", "--all"],
        &["prove"],
        &["gate"],
    ] {
        let output = invoke(temp.path(), args, 2);
        assert!(output.contains(&expected), "{args:?}: {output}");
    }
}

#[test]
fn missing_project_files_name_the_previous_step() {
    let temp = tempfile::tempdir().unwrap();
    let project = temp.path();
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/max");
    fs::copy(
        example.join("rattle-anything.toml"),
        project.join("rattle-anything.toml"),
    )
    .unwrap();
    for (args, step) in [
        (&["infer"][..], "record"),
        (&["accept", "--all"], "infer"),
        (&["compare"], "record"),
    ] {
        let output = invoke(project, args, 2);
        assert!(
            output.contains(&format!("run `rattle-anything {step}` first")),
            "{args:?}: {output}"
        );
    }

    copy_tree(&example.join("original"), &project.join("original"));
    invoke(project, &["record"], 0);
    let output = invoke(project, &["compare"], 2);
    assert!(
        output.contains("run `rattle-anything scaffold` first"),
        "{output}"
    );
}

#[test]
fn prove_errors_end_with_the_honesty_line() {
    let temp = tempfile::tempdir().unwrap();
    let project = temp.path();
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/max");
    fs::copy(
        example.join("rattle-anything.toml"),
        project.join("rattle-anything.toml"),
    )
    .unwrap();
    let message = format!(
        "{} not found; run `rattle-anything scaffold` first",
        project.join("rattle").display()
    );
    for json in [false, true] {
        let mut command = cargo_bin_cmd!("rattle-anything");
        command.arg("-C").arg(project).args(["--worker", "fake"]);
        if json {
            command.arg("--json");
        }
        let output = command.arg("prove").output().unwrap();
        assert_eq!(output.status.code(), Some(2));
        let stdout = String::from_utf8(output.stdout).unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        if json {
            assert!(stderr.is_empty(), "{stderr}");
            let error: serde_json::Value = serde_json::from_str(&stdout).unwrap();
            assert_eq!(
                error,
                serde_json::json!({
                    "error": message,
                    "honesty": ["not proved: equivalence with the original"],
                })
            );
        } else {
            assert_eq!(stdout, "not proved: equivalence with the original\n");
            assert_eq!(stderr, format!("error: {message}\n"));
        }
    }
}

fn pipeline(name: &str) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let temp = tempfile::tempdir().unwrap();
    let project = temp.path().join("project");
    let file = format!("original/{name}.py");
    invoke(
        temp.path(),
        &[
            "init",
            "project",
            "--lang",
            "python",
            "--file",
            &file,
            "--fn",
            name,
            "--sig",
            "(x: u8, y: u8) -> u8",
        ],
        0,
    );
    let example = root.join("examples").join(name);
    copy_tree(&example.join("original"), &project.join("original"));
    copy_tree(&example.join("rattle/port"), &project.join("rattle/port"));
    for args in [
        &["record", "--seed", "42"][..],
        &["scaffold"],
        &["compare"],
        &["infer"],
        &["accept", "--all"],
    ] {
        invoke(&project, args, 0);
    }
    let simulated = invoke(&project, &["gate", "--simulated"], 0);
    assert!(
        simulated.contains("SIMULATED — nothing was proved"),
        "{simulated}"
    );
    let plain = invoke(&project, &["gate", "--json"], 1);
    let report: serde_json::Value = serde_json::from_str(&plain).unwrap();
    let checks = report["checks"].as_array().unwrap();
    let failures: Vec<_> = checks.iter().filter(|c| c["status"] == "fail").collect();
    assert_eq!(failures.len(), 1, "{plain}");
    assert_eq!(failures[0]["name"], "verdict", "{plain}");
    assert_eq!(report["verification"], "simulated", "{plain}");
    let contracts = fs::read_to_string(project.join("contracts.toml")).unwrap();
    assert!(contracts.contains(r#"status = "accepted""#), "{contracts}");
    assert!(!contracts.contains(r#"status = "proved""#), "{contracts}");
}

#[test]
fn max_pipeline() {
    pipeline("max");
}

#[test]
fn div_pipeline() {
    pipeline("div");
}

fn check_notices(root: &Path) -> Output {
    Command::new("sh")
        .arg(root.join("scripts/check-notices.sh"))
        .current_dir(root)
        .output()
        .unwrap()
}

#[test]
fn notice_audit_rejects_unlisted_headers() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let clean = check_notices(root);
    assert!(
        clean.status.success(),
        "{}",
        String::from_utf8_lossy(&clean.stderr)
    );
    let temp = tempfile::tempdir().unwrap();
    for dir in [
        "src",
        "templates",
        "examples",
        "skills",
        "LICENSES",
        "scripts",
    ] {
        copy_tree(&root.join(dir), &temp.path().join(dir));
    }
    for file in [
        "Cargo.toml",
        "Cargo.lock",
        "README.md",
        "LICENSE",
        "THIRD_PARTY_NOTICES.md",
    ] {
        fs::copy(root.join(file), temp.path().join(file)).unwrap();
    }
    let unplanted = check_notices(temp.path());
    assert!(
        unplanted.status.success(),
        "the unplanted copy must pass: {}",
        String::from_utf8_lossy(&unplanted.stderr)
    );
    let planted = temp.path().join("src/unlisted.rs");
    for header in [
        "// Adapted from an unlisted source\n",
        "// SPDX-License-Identifier: Apache-2.0\n",
        "/*\n   Copyright 2026 Anthropic PBC\n   SPDX-License-Identifier: Apache-2.0\n*/\n",
        "pub fn a() {} // Adapted from rattle compiler/x.rs, Copyright 2026 Anthropic PBC, Apache-2.0\n",
    ] {
        fs::write(&planted, header).unwrap();
        let result = check_notices(temp.path());
        assert!(!result.status.success(), "accepted {header:?}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(stderr.contains("src/unlisted.rs"), "{header:?}: {stderr}");
    }
    fs::remove_file(&planted).unwrap();

    // A notice row without a matching header fails as well.
    let notices = temp.path().join("THIRD_PARTY_NOTICES.md");
    let original_notices = fs::read_to_string(&notices).unwrap();
    let row = "| `src/literals.rs` | rust-anything `src/gate.rs` |\n";
    assert!(original_notices.contains(row));
    fs::write(
        &notices,
        original_notices.replace(
            row,
            &format!("{row}| `src/ghost.rs` | rust-anything `src/ghost.rs` |\n"),
        ),
    )
    .unwrap();
    let result = check_notices(temp.path());
    assert!(!result.status.success(), "accepted a row without a header");
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(stderr.contains("src/ghost.rs"), "{stderr}");
    fs::write(&notices, original_notices).unwrap();

    let copied = temp.path().join("skills/rattle/SKILL.md");
    fs::create_dir_all(copied.parent().unwrap()).unwrap();
    fs::write(
        &copied,
        "---\nname: rattle\ndescription: Write Rattle code.\nlicense: Apache-2.0\n---\n\n# Rattle\n",
    )
    .unwrap();
    let result = check_notices(temp.path());
    assert!(!result.status.success(), "accepted a copied skill");
}
