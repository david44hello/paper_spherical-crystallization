#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
set +e
rg -n -w 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|csimp|debug\.skipKernelTC' \
  SphericalCrystallization.lean SphericalCrystallization comparator/Solution.lean
rg_rc=$?
set -e
if [ "$rg_rc" -ne 1 ]; then
  echo "Banned-word scan failed (rc=$rg_rc)." >&2
  exit 1
fi
test "$(rg -c '^  sorry$' comparator/Challenge.lean)" = 10
lake env lean --version
lake build
lake build Challenge Solution
report=$(lake env lean PrintAxioms.lean)
printf '%s\n' "$report"
python3 - "$report" <<'PY'
import json
import pathlib
import re
import sys

expected = re.findall(r"^#print axioms (\S+)$", pathlib.Path("PrintAxioms.lean").read_text(), re.M)
targets = set(json.loads(pathlib.Path("comparator.json").read_text())["theorem_names"])
reported = {}
for name, used in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", sys.argv[1]):
    reported[name] = {word.strip() for word in used.split(",") if word.strip()}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(expected) != len(set(expected)) or not targets <= set(expected) or set(reported) != set(expected):
    sys.exit("Missing, duplicate, or unexpected declaration in the axiom report.")
if any(deps - allowed for deps in reported.values()):
    sys.exit("A declaration depends on an unpermitted axiom.")
print(f"Verified {len(reported)} named axiom reports, including all {len(targets)} compared declarations.")
PY
