#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 GIT_OPTIONAL_LOCKS=0
cd "$(dirname "$0")"
dest=.lake/build/lib/lean
test ! -e .lake/build || { echo 'Use a fresh checkout with no .lake/build.' >&2; exit 1; }
mkdir -p "$dest" .lake/logs
python3 -IB verify.py pins
export LEAN_PATH="$PWD/$dest:$(lake env printenv LEAN_PATH)"
lean --version
mapfile -t mods < modules.txt
for m in "${mods[@]}"; do
  sha256sum "$m.lean"
  lean -j1 -DwarningAsError=true -o "$dest/$m.olean" "$m.lean"
  python3 -IB audit.py "$m" > .lake/logs/local.lean
  if test -s .lake/logs/local.lean; then
    { cat "$m.lean"; echo; cat .lake/logs/local.lean; } | lean -j1 -DwarningAsError=true --stdin | tee ".lake/logs/$m.private"
    python3 -IB verify.py audit ".lake/logs/$m.private" "$m"
  fi
done
python3 -IB audit.py > .lake/logs/Audit.lean
lean -j1 -DwarningAsError=true .lake/logs/Audit.lean | tee .lake/logs/public
python3 -IB verify.py audit .lake/logs/public
for m in "${mods[@]}"; do
  echo "Replaying $m"
  leanchecker -v "$m"
  echo "Checked $m"
done 2>&1 | tee .lake/logs/kernel.log
python3 -IB verify.py pins
echo "Replay complete for ${#mods[@]} modules"
