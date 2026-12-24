#!/usr/bin/env bash
# Request only the mathlib modules used by this checkout and their imports.
set -euo pipefail
cd "$(dirname "$0")/.."
imports="$(find WeightedMatching BitBound Near BinaryNear Tools Tests -type f -name '*.lean' \
  -exec awk '$1 == "import" && $2 ~ /^Mathlib[.]/ { print $2 }' {} + | LC_ALL=C sort -u)"
if [[ -z "$imports" ]]; then
  echo 'No mathlib imports found.' >&2
  exit 1
fi
modules=()
while IFS= read -r module; do
  modules+=("$module")
done <<< "$imports"
lake exe cache get "${modules[@]}"
