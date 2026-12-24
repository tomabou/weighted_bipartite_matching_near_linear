#!/usr/bin/env python3
"""Confirm the dependency checkouts used by Lake against the pinned manifest."""
from pathlib import Path
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def capture(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def main():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    lean = capture("lean", "--version")
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {version}," not in lean:
        raise SystemExit("Lean does not match lean-toolchain")
    print(lean)
    print(capture("lake", "--version"))
    print("Tracked dependency sources")
    for pkg in manifest["packages"]:
        name = pkg["name"]
        folder = ROOT / manifest["packagesDir"] / name
        if not (folder / ".git").exists():
            raise SystemExit(f"No git checkout in {folder}")
        rev = capture("git", "rev-parse", "HEAD", cwd=folder)
        if rev != pkg["rev"]:
            raise SystemExit(f"{name} HEAD does not match lake-manifest.json")
        dirty = capture("git", "status", "--porcelain", "--untracked-files=no", cwd=folder)
        if dirty:
            raise SystemExit(f"Changed tracked sources in {name}\n{dirty}")
        print(f"{name} {rev} clean, matches lake-manifest.json")


if __name__ == "__main__":
    main()
