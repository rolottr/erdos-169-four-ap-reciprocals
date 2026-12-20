#!/usr/bin/env bash
# Standalone verification script for Erdős Problem #169 (f(4) > 4.441121944348).
# Runs:
#   1. Independent Python negative controls and full AP + 62-digit reciprocal check.
#   2. Static source scan of all 13 Lean modules and project/lakefile.toml.
#   3. Lean 4 build (`lake build`) of all modules under project/Record/.
#   4. Kernel replay (`leanchecker`) on all 13 Record.* modules.
#   5. Out-of-band axiom audit (`scripts/GateAudit.lean`, modules loaded as data)
#      on all 11 primary theorems.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT_DIR"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0

MODULES=(
  Record.Definitions
  Record.Transfer
  Record.Engine
  Record.Digits
  Record.Masks
  Record.Tests
  Record.Exclusion
  Record.Potential
  Record.Estimate
  Record.Data
  Record.Exact
  Record.Verify
  Record.Main
)

THEOREMS=(
  Record.all_checked
  Record.distinct
  Record.precise
  Record.target
  Record.shorter
  Record.finite_bound
  Record.no_four
  Record.exclusion
  Record.transfer
  Record.strict_lower
  Erdos169.reciprocalSum_le_f
)

ALLOWED_AXIOMS="propext Classical.choice Quot.sound"

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

echo "== [1/5] Independent Python self-test and exact witness verification"
python3 check.py --self-test
python3 check.py

echo "== [2/5] Static source scan (13 Lean modules + lakefile.toml)"
cd "$ROOT_DIR/project"
lean_files=$(find Record -name '*.lean' | sort)
file_count=$(printf '%s\n' "$lean_files" | grep -c .)
[ "$file_count" -eq 13 ] || fail "expected 13 Lean files under project/Record, found $file_count"

banned='(^|[^[:alnum:]_])(sorry|sorryAx|admit|native_decide|ofReduceBool|unsafe|implemented_by|trustCompiler)([^[:alnum:]_]|$)|(^|[^[:alnum:]_.'"'"'])(axiom|opaque|extern|initialize|builtin_initialize)([^[:alnum:]_'"'"']|$)|debug\.(skipKernelTC|byAsSorry)|decide[[:space:]]*\+[[:space:]]*native'
flagged='(^|[^[:alnum:]_.])(elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|run_cmd|run_elab|run_meta|simproc|dsimproc|addDecl|addDeclCore|addAndCompile|setEnv|modifyEnv|admitGoal|mkSorry|unsafeCast|evalConst|ofReduceNat)([^[:alnum:]_]|$)|#eval|#exit'

found=0
flag=0
for f in $lean_files; do
  hits=$(grep -nE "$banned" "$f" || true)
  if [ -n "$hits" ]; then
    printf '%s\n' "$hits" | sed "s|^|$f:|"
    found=1
  fi
  hits=$(grep -nE "$flagged" "$f" || true)
  if [ -n "$hits" ]; then
    printf '%s\n' "$hits" | sed "s|^|$f: flagged: |"
    flag=1
  fi
done
hits=$(grep -nEi 'skipKernelTC|byAsSorry|trustCompiler|leanOptions|moreLeanArgs|weakLeanArgs|moreServerArgs' lakefile.toml || true)
if [ -n "$hits" ]; then
  printf '%s\n' "$hits" | sed "s|^|lakefile.toml:|"
  found=1
fi
[ "$found" -eq 0 ] || fail "forbidden construct found in Lean source scan"
[ "$flag" -eq 0 ] || fail "flagged metaprogramming construct found in Lean source scan"
echo "PASS source scan ($file_count Lean files)"

echo "== [3/5] Lean 4 build (Mathlib cache + lake build)"
if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  lake exe cache get || echo "(Mathlib cache fetch unavailable; building from source)"
fi
lake build Record.Verify Record.Main Record.Transfer Record.Exclusion
echo "PASS lake build"

echo "== [4/5] Kernel replay (leanchecker on all 13 modules)"
checker=$(lake env sh -c 'command -v leanchecker || { [ -x "$LEAN_SYSROOT/bin/leanchecker" ] && echo "$LEAN_SYSROOT/bin/leanchecker"; }' || true)
[ -n "$checker" ] || fail "leanchecker not found in Lean toolchain"
for m in "${MODULES[@]}"; do
  lake env "$checker" "$m" || fail "leanchecker kernel replay failed for $m"
done
echo "PASS kernel replay (leanchecker) on all ${#MODULES[@]} modules"

echo "== [5/5] Out-of-band axiom audit (scripts/GateAudit.lean on all 11 theorems)"
nonce=$(od -An -N8 -tx1 /dev/urandom | tr -d ' \n')
mods_csv=$(IFS=,; echo "${MODULES[*]}")
thms_csv=$(IFS=,; echo "${THEOREMS[*]}")
audit_out=$(lake env sh -c 'p=$LEAN_PATH; env -u LEAN_PATH -u LEAN_SRC_PATH "$LEAN_SYSROOT/bin/lean" --run "$1" \
  --nonce "$2" --path "$p" --modules "$3" --theorems "$4"' \
  sh "$ROOT_DIR/scripts/GateAudit.lean" "$nonce" "$mods_csv" "$thms_csv" 2>&1) \
  || { echo "$audit_out"; fail "GateAudit.lean failed"; }

mine=$(printf '%s\n' "$audit_out" | grep "^${nonce}	" | cut -f2-)
for t in "${THEOREMS[@]}"; do
  kind=$(printf '%s\n' "$mine" | awk -F'\t' -v t="$t" '$1=="KIND" && $2==t {print $3}')
  count=$(printf '%s\n' "$mine" | awk -F'\t' -v t="$t" '$1=="AXIOMS" && $2==t' | wc -l | tr -d ' ')
  [ "$count" -eq 1 ] || fail "missing unique axiom report for $t"
  [ "$kind" = "theorem" ] || fail "$t has kind '${kind:-missing}', expected theorem"
  axioms=$(printf '%s\n' "$mine" | awk -F'\t' -v t="$t" '$1=="AXIOMS" && $2==t {print $3}' | tr ',' ' ')
  for ax in $axioms; do
    case " $ALLOWED_AXIOMS " in
      *" $ax "*) ;;
      *) fail "$t uses non-standard axiom '$ax' (allowed: $ALLOWED_AXIOMS)" ;;
    esac
  done
  echo "PASS axioms $t: [${axioms}]"
done

echo "RESULT: PASS"
