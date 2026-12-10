def anneal_pin() -> str: ...
def canonical_json(raw_json: str) -> str: ...
def schema_json(name: str) -> str: ...
def load_profile_json(id_or_path: str) -> str: ...
def load_manifest_json(path: str) -> str: ...
def write_bundle_json(
    out_dir: str,
    receipt_json: str,
    witness_json: str,
    spec_lean: str,
    proof_lean: str,
    reference_rs: str,
    rival_rs: str | None,
    rival_proof_lean: str | None,
    spec_anneal_receipt_json: str | None,
    rival_anneal_receipt_json: str | None,
    manifest_toml: str,
) -> None: ...
def finalize_receipt_json(receipt_json: str) -> str: ...
def judge_verify_json(judge_json: str, request_json: str) -> str: ...
def run_differential_json(
    target_json: str,
    reference_rs: str,
    rival_rs: str,
    samples: int,
    seed: int,
) -> str: ...
def run_round_manifest_json(
    manifest_path: str,
    judge_json: str,
    out_dir: str | None,
    allow_same_family: bool,
) -> str: ...
def verify_bundle_json(path: str) -> str: ...
def badge_from_receipt_json(receipt_path: str) -> str: ...
def make_judge_request_json(
    kind: str,
    crate_name: str,
    function: str,
    rust_source: str,
    spec_lean: str,
    proof_lean: str,
    timeout_secs: int,
) -> str: ...
