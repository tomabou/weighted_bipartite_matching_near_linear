#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build BinaryNear
lake env lean Tests/BinaryAudit.lean
lake env lean Tests/Interface.lean
lake env lean Tests/Support.lean
lake env lean Tests/Branches.lean
lake env lean --run Tools/Replay.lean --binary
