use std::path::{Path, PathBuf};

use serde::Serialize;

use crate::diff::decide_search_mode;
use crate::error::{Result, SpecbreakError};
use crate::protocol::{Manifest, SearchMode, Verdict};

#[derive(Debug, Clone, Serialize)]
pub struct BenchmarkEntry {
    pub name: String,
    pub kind: String,
    pub function: String,
    pub search_mode: SearchMode,
    pub expected_verdict: Verdict,
    pub manifest_path: PathBuf,
    pub has_committed_bundle: bool,
}

pub fn discover_benchmarks(root: &Path) -> Result<Vec<BenchmarkEntry>> {
    let targets_dir = root.join("targets");
    if !targets_dir.is_dir() {
        return Err(SpecbreakError::MissingInput(format!(
            "benchmark targets directory not found: {}",
            targets_dir.display()
        )));
    }
    let mut entries = Vec::new();
    for dir_entry in std::fs::read_dir(&targets_dir)? {
        let dir_entry = dir_entry?;
        let path = dir_entry.path();
        if !path.is_dir() {
            continue;
        }
        let manifest_path = path.join("specbreak.toml");
        if !manifest_path.is_file() {
            continue;
        }
        let manifest = Manifest::load(&manifest_path)?;
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("unknown")
            .to_owned();
        let kind = manifest.kind.clone().unwrap_or_else(|| "weak".to_owned());
        let expected_verdict = manifest.expected_verdict.unwrap_or(Verdict::Broken);
        let search_mode = decide_search_mode(&manifest.signature());
        let has_committed_bundle = path.join("committed_bundle/receipt.json").is_file();
        entries.push(BenchmarkEntry {
            name,
            kind,
            function: manifest.function,
            search_mode,
            expected_verdict,
            manifest_path,
            has_committed_bundle,
        });
    }
    entries.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(entries)
}
