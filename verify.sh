#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean
lake env lean --run Tools/Replay.lean
lake env lean --run Tests/Checks.lean
