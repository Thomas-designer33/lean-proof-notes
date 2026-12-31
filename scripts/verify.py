"""Check the archived bytes and the public Lean records using Python 3.9+."""
import hashlib
import json
from pathlib import Path, PurePosixPath
import re

ROOT = Path(__file__).resolve().parents[1] / "proofs"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(test, label):
    if not test:
        raise SystemExit(f"Check failed for {label}")


def check_manifest():
    manifest = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf8")
    files = {}
    for entry in manifest.splitlines():
        digest, path = entry.split("  ", 1)
        fields = PurePosixPath(path).parts
        require(1 <= len(fields) <= 2 and ".." not in fields and "\\" not in path, path)
        name = (ROOT / path).resolve()
        require(ROOT in name.parents and name not in files, path)
        require(hashlib.sha256(name.read_bytes()).hexdigest() == digest, path)
        files[name] = digest
    return files


def check_log(directory, name, files, extra=False):
    stem = "RealBound-" if extra else ""
    source = directory / (name + ".lean")
    log = directory / (stem + "verification.txt")
    config = directory / (stem + "nanoda.json")
    require(all(p in files for p in [source, log, config]), name)
    text = log.read_text(encoding="utf8")
    options = json.loads(config.read_text(encoding="utf-8-sig"))
    require(text.startswith("Lean 4.37.1") and name + ".lean" in text.splitlines()[0], name)
    require(re.search(r"(?m)^Source SHA-256\s+" + files[source] + r"$", text), name)
    require("All four verification stages returned exit code 0." in text, log)
    require("no errors" in text and "kernel accepts" in text and "sorryAx" not in text, log)
    require(set(options["permitted_axioms"]) == AXIOMS, config)
    require(options["unpermitted_axiom_hard_error"] is True, config)
    require(options["export_file_path"] == name + ".export", config)
    declarations = re.findall(r"(?m)^'([^']+)' (?:depends on|does not depend on)", text)
    require(declarations, log)
    for group in re.findall(r"depends on axioms: \[([^\]]*)\]", text):
        used = {x.strip() for x in group.split(",")}
        require(used <= AXIOMS | {"choice"}, name)
    return len(declarations)


def main():
    files = check_manifest()
    projects = sorted(p.parent for p in files if p.name == "lean-toolchain")
    require(projects and len(projects) == len(set(projects)), "project list")
    checks = sources = 0
    for path in projects:
        require((path / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1", path)
        require(all(path / f in files for f in ["Proof.md", "证明.md", "CREDITS.md"]), path)
        checks += check_log(path, path.name, files)
        sources += 1
        if path.name == "A403651":
            checks += check_log(path, "RealBound", files, extra=True)
            sources += 1
    for path in files:
        if path.suffix == ".lean":
            canonical = ROOT / ("A403651" if path.stem == "RealBound" else path.stem) / path.name
            require(files[path] == files.get(canonical), path)
    print(f"{len(projects)} projects, {sources} primary or supplementary sources, "
          f"{len(files)} manifest entries, {checks} recorded axiom reports.")
    print("Manifest and recorded checks agree. To run Lean, see REPRODUCE.md.")


if __name__ == "__main__":
    main()
