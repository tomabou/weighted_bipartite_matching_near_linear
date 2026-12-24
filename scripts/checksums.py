#!/usr/bin/env python3
"""Write a manifest to standard output for the proof or the release working tree."""
import argparse
import hashlib
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CONFIG = {
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "scripts/cache.sh",
    "verify.sh", "verify-near.sh", "verify-binary.sh", "verify-examples.sh",
    "Tests/Isolation.py",
}


def files():
    """Allow new extension sources before committing the working tree.
    For the source archive use the inventory shipped in SHA256SUMS.
    """
    if (ROOT / ".git").exists():
        items = subprocess.check_output(
            ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=ROOT)
        return set(items.decode("utf-8").strip("\0").split("\0"))
    return {line.split("  ", 1)[1] for line in
            (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines() if line}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=("proof", "release"))
    args = parser.parse_args()
    for name in sorted(files()):
        if not name or name == "SHA256SUMS":
            continue
        if args.scope == "proof" and not (name.endswith(".lean") or name in CONFIG):
            continue
        if (Path(name).is_absolute() or ".." in Path(name).parts or
                any(ch in name for ch in ("\n", "\r", "\\"))):
            raise ValueError(f"Unsupported checksum path {name!r}")
        digest = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        print(f"{digest}  {name}")


if __name__ == "__main__":
    main()
