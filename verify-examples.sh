#!/usr/bin/env bash
# Supplementary checks only. Neither library imports these tests.
set -euo pipefail
cd "$(dirname "$0")"
lake build BinaryNear
lake env lean --run Tests/BinaryChecks.lean
python3 Tests/Isolation.py
