#!/bin/bash
# Independent dual-kernel recheck: Lean 4.36.0 compile + axiom gate, then leanexport of the FULLY QUALIFIED
# declaration names (taken from the file's own `#print axioms` lines) and nanoda_bin with the standard 3 axioms,
# plus two negative controls (drop Classical.choice / drop propext).
# Usage: dual_kernel_recheck.sh OUTDIR FILE.lean...
set -u
export CUDA_VISIBLE_DEVICES=""
TC="$HOME/projects/qforge-atlas/external/pequalnp-wave2-2026-11-24/work/elan436/toolchains/leanprover--lean4---v4.36.0"
LAKEDIR="$HOME/projects/qforge-atlas/external/pequalnp-wave2-2026-11-24/work/siteproofs/lean"
LP="$(cd "$LAKEDIR" && "$TC/bin/lake" env printenv LEAN_PATH)"
OUT="$1"; shift
mkdir -p "$OUT"
SUM="$OUT/summary.tsv"; : > "$SUM"
for f in "$@"; do
  abs="$(readlink -f "$f")"; stem="$(basename "$f" .lean)"; w="$OUT/$stem"; mkdir -p "$w"
  ( cd "$(dirname "$abs")" && LEAN_PATH="$LP" timeout 1800 "$TC/bin/lean" -o "$OLDPWD/$w/$stem.olean" "$abs" ) > "$w/lean_compile.log" 2>&1
  crc=$?
  sorry=no; grep -q "declaration uses 'sorry'" "$w/lean_compile.log" && sorry=yes
  # axioms printed by Lean
  ax="$(tr '\n' ' ' < "$w/lean_compile.log" | grep -oE "depends on axioms: \[[^]]*\]|does not depend on any axioms" | tr -d '\n' )"
  badax=no
  for a in $(tr '\n' ' ' < "$w/lean_compile.log" | grep -oE "depends on axioms: \[[^]]*\]" | sed -E 's/depends on axioms: \[//; s/\]//' | tr ',' ' '); do
    case "$a" in propext|Classical.choice|Quot.sound) ;; *) badax=yes;; esac
  done
  decls=$(grep -E "^#print axioms " "$abs" | awk '{print $3}' | tr '\n' ' ')
  ns=$(grep -E "^namespace " "$abs" | awk '{print $2}' | sort -u | tr -d "[:space:]")
  if [ $(echo $ns | wc -w) -eq 1 ]; then decls=$(for d in $decls; do case $d in *.*) echo $d;; *) echo $ns.$d;; esac; done | tr "\n" " "); fi
  ndecl=$(echo $decls | wc -w)
  ( cd "$w" && LEAN_PATH="$PWD:$LP" "$TC/bin/leanexport" "$stem" -- $decls ) > "$w/$stem.export" 2> "$w/export.err"
  erc=$?
  ebytes=$(wc -c < "$w/$stem.export")
  # every requested declaration must appear in the export (as a name entry)
  missing=0
  for d in $decls; do ok=1; IFS=. read -ra comps <<< "$d"; for c in "${comps[@]}"; do grep -qF "\"str\":\"$c\"" "$w/$stem.export" || ok=0; done; [ $ok -eq 1 ] || missing=$((missing+1)); done
  run_nanoda() { printf '%s\n' "{\"use_stdin\":false,\"export_file_path\":\"$w/$stem.export\",\"permitted_axioms\":$2,\"unpermitted_axiom_hard_error\":true,\"num_threads\":2,\"nat_extension\":true,\"string_extension\":true}" > "$w/nanoda_$1.json"; "$TC/bin/nanoda_bin" "$w/nanoda_$1.json" > "$w/nanoda_$1.log" 2>&1; echo $?; }
  pos=$(run_nanoda pos '["propext","Classical.choice","Quot.sound"]')
  nc=$(run_nanoda neg_noClassical '["propext","Quot.sound"]')
  np=$(run_nanoda neg_noPropext '["Classical.choice","Quot.sound"]')
  verdict=FAIL
  if [ $crc -eq 0 ] && [ $sorry = no ] && [ $badax = no ] && [ $erc -eq 0 ] && [ $ebytes -gt 1000 ] && [ $missing -eq 0 ] && [ "$pos" = 0 ]; then verdict=PASS; fi
  printf '%s\t%s\tcompile_rc=%s\tsorry=%s\tnonstd_axiom=%s\tdecls=%s\texport_rc=%s\texport_bytes=%s\tmissing_decls=%s\tnanoda_pos=%s\tneg_noClassical=%s\tneg_noPropext=%s\n' "$stem" "$verdict" $crc $sorry $badax $ndecl $erc $ebytes $missing "$pos" "$nc" "$np" >> "$SUM"
done
cat "$SUM"
