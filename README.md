# qforge-lab-carbon-lean-w61-w79

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Carbon Lean proofs **#81 to #99** (files `Carbon_Wave61_...` to `Carbon_Wave79_...`), copied read-only from the
sealed Wave 76 estate on node-b and re-checked independently on node-a with CPU only.
They extend the public vault [qforge-lab-carbon-lean-c34prep](https://github.com/cloudseedingtechnologies-ux/qforge-lab-carbon-lean-c34prep),
which holds proofs #1 to #80.

Classical formal mathematics only; no quantum hardware used. `QPU = false`.

## Independent re-check (node-a, 2026-12-14)

| Check | Result |
|---|---|
| Byte identity with the sealed files on node-b, and with the sha256 pins in the sealed Comparator v3.3 receipt `wave76_lean_comparator_v3_3_99of99.json` | **19 / 19 match** (`receipts/pin_check.json`, `receipts/SHA256SUMS`) |
| Lean 4.36.0 compile (commit 611c117b) with Mathlib fc4f59e5 | **19 / 19 compile**, no `sorry` |
| `#print axioms` | every printed declaration uses only axioms from `{propext, Classical.choice, Quot.sound}` |
| Export of every declaration named in the file's `#print axioms` lines (fully qualified), then `nanoda_bin` with the standard 3 axioms | **19 / 19 accepted**; export size 7.5 MB to 65 MB per file; every requested declaration found in its export |
| nanoda negative controls (drop `Classical.choice`; drop `propext`) | rejected (rc 1) on 19 / 19 |
| Planted fault: in Proof #99, `odd_to_even_lift` conclusion changed from `dEven + 2 <= d` to `dEven + 3 <= d` | **rejected** by Lean (`omega could not prove the goal`) |

The re-check script is `tools/dual_kernel_recheck.sh`; per-file results are in `receipts/dual_kernel_summary.tsv`.

### Note on the first pass

The first pass used the lab wrapper `lean436-check.sh` and printed `LEAN_OK_NANODA_OK` for all 19 files.
On inspection, 18 of those 19 runs exported only a 173-byte header: the wrapper takes declaration names from the
start of `theorem`/`lemma` lines without their namespace, and `leanexport` panics on the unqualified name while still
exiting 0. For those 18 files the wrapper's nanoda step checked an empty export. The Lean compile and axiom gate of
that pass were real. The logs are kept in `logs_wrapper_first_pass/` for transparency, and the dual-kernel result above
comes from the corrected export in `tools/dual_kernel_recheck.sh`. The sealed node-b logs for these waves record
multi-megabyte exports, so this note concerns the wrapper as run on node-a, not the sealed receipts.

## What the Lean files state

Each file is a set of finite Lean theorems. Read the header of each file for its statements. In outline:

- arithmetic and combinatorial steps used in distance arguments: pigeonhole bounds on the search depth `t`,
  parity lifts from "no odd weights" (for example Proof #99 `odd_to_even_lift`), even-parity lifting lemmas,
  and `X <-> Z` isometry closure lemmas;
- exact binomial counts (`Nat.choose`) and slab / factory dimension identities;
- soundness lemmas for index encodings and partitions used by the search kernels (split-32 filter, bucket-join
  partition, compact-slot encoding, quad-lane stride);
- sharpness mutants showing that weaker bounds fail.

**Scope of the distance labels.** Several headers quote code distances, for example `TRUE EXACT d = 24` for
`C60xD8/C2 [[480, 14]]` and `C72xD8/C2_02 [[576, 12]]`, or `EXACT d >= 22` with an upper bound `d <= 24` for
`C102xS3/C2 [[612, 22]]`. The Lean theorems checked here are the arithmetic and structural steps. The distance
conclusions also rest on inputs established outside these files: exhaustive searches with zero hits up to the search
weight, the all-even property of each code, the `X <-> Z` isometry, and upper-bound witnesses. Those search results
were produced on the GPU on node-b and are **not** re-run or certified by this repository. Treat the distance figures
as the lab's reported results, conditional on those inputs, and keep `EXACT d >= k` (lower bound) separate from
`d <= k` (UPPER_BOUND) and from closed `TRUE EXACT d = k`.

Likewise, lemmas about kernels, encodings, caches or circuits are theorems about finite mathematical models,
not proofs of CUDA code, and no GPU timing is established here.

## How to verify

With Lean 4.36.0, the matching Mathlib, `leanexport` and `nanoda_bin` installed in the layout the script expects
(see the paths at the top of the script):

```bash
export CUDA_VISIBLE_DEVICES=""
bash tools/dual_kernel_recheck.sh out lean/*.lean
(cd lean && sha256sum -c ../receipts/SHA256SUMS)
```

## Layout

- `lean/` - the 19 Lean files, byte-identical to the sealed copies
- `receipts/` - sealed Comparator v3.3 99/99 receipt, pin check, sha256 sums, dual-kernel summary
- `logs/dual_kernel/` - compile, export and nanoda logs of the corrected re-check, plus the planted-fault log
- `logs_wrapper_first_pass/` - first-pass wrapper logs (see note above)
- `mutant/` - the planted-fault copy of Proof #99
- `tools/dual_kernel_recheck.sh` - the re-check script

## Not included

- GPU distance-search outputs, kernels and timing benches from Waves 39 to 76 (not re-runnable on CPU here).
- The multi-file SlabStrict certificate sources (SlabCert #1 to #30), which were not re-checked here.

## License

MIT License. See [LICENSE](LICENSE). Copyright (c) 2026 Cloud Seeding Technologies.
