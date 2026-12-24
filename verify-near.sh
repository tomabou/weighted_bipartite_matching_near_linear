#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build Near
lake env lean Tests/NearAudit.lean
lake env lean --run Tools/Replay.lean --near
