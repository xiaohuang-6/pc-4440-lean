# Development Log — PC-004440 (`weakDiagonalFloquetETH_of_cue_false`)

All timestamps are UTC on 2026-12-25.

## Summary of Approach

1. Checked GitHub (`OpenRSI-Foundation/physics-commons`) for existing `PC-4440` / `PC-004440` submissions. Only written solution `#615` (accepted, `written-review`), community review `#2825`, and challenge `#2240` (`challenge-partly-upheld`) existed; zero `checker-passed` Lean solutions were present.
2. Read the task specification (`instruction.md`, `tests/verifier/problem.yaml`, `tests/verifier/lean/Challenge.lean`, `tests/verifier/check.py`), issue `#615`, and issue `#2240`. Confirmed the registered target theorem is `weakDiagonalFloquetETH_of_cue_false` (formalizing the counterexample from `#615`, milestone `L3`, score `1`).
3. Structured the proof into three modules before splicing verbatim after `Challenge.lean` lines 1–102 into `submission/Solution.lean`:
   - `PC004440Cue`: ordered CUE quantile profile and finite-sample gap-average approximation (`exists_cue_quantile_profile`).
   - `PC004440Maj`: Jordan–Wigner Majorana Lie-algebra closure, parity-preserving bond pulse words, matrix-exponential helpers using locally scoped `Matrix.linftyOpNormedRing` instances (avoiding Mathlib's matrix norm/topology diamond with `Challenge.lean`), and `local_reachability`.
   - `PC004440Main`: coarse/fine chain split (`embedFine`), trivial-commutant lemma (`commutant_scalar_of_Z_XX`), cyclic phase-shift invariance (`shifted_sorted_profile`), three-slot `LocalDrive` construction (`build_counterexample_at`), and `weakDiagonalFloquetETH_of_cue_false` with observable `O = Z_1` and tolerance `ε = 1/2`.

## Verification Iterations on `submission/Solution.lean`

- **2026-12-25 (earlier in session)**: Completed `Part2_Majorana.lean` (resolving matrix norm diamonds via `@[instance_reducible] local instance (priority := 2000)`, factoring `conj_unitary_pair`, `diag_exp_I_unitary`, `int_eq_zero_of_mul_two_pi_lt`, and `local_reachability_op`, and fixing sign/case details in `majGamma_commutator`, `fullBondBlock_bondXX`, and `fullBondBlock_bondZZ`). Assembled `submission/Solution.lean` with `Challenge.lean` lines 1–102 byte-for-byte intact.
- **2026-12-25T14:28:34Z — Pass 1 (`sol_check1.log`)**: 105 errors (0 errors in `Challenge.lean`, `PC004440Cue`, and `PC004440Maj`; all errors in `PC004440Main`). Fixed `bitFin_inj`, `bitFin_div_pow_eq`, `evenConfig_parity_split`, `sectorToCoarseFine_bijective`, `embedFine_*`, `bondProj1`, `bondBlock_Z1_eq`, `bondBlock_XX_mul`, `commutant_scalar_of_Z_XX`, `shifted_sorted_profile`, `exp_diagonal_complex`, `exp_neg_I_mul_Z_cancel`, `hθ_sum`, and `weakDiagonalFloquetETH_of_cue_false`.
- **2026-12-25T14:37:22Z — Pass 2 (`sol_check2.log`)**: 107 errors (one duplicate `simp` line in `PC004440Maj` plus `Fin` / `omega` / `let`-unfolding cascades in `build_counterexample_at`). Removed duplicate `simp`, added `hsteps_eq` / `hsteps3_eq`, fixed `Equiv.sumCongr` composition in `period_one`, replaced missing `Matrix.diagonal_sum` / `Matrix.smul_diagonal`, and proved `exp_diagonal_complex` directly via entrywise `tsum`.
- **2026-12-25T14:48:02Z — Pass 3 (`sol_check3.log`)**: 68 errors (0 errors in lines 1–5669). Cleaned up `Fin` coercions, `flipTail` `Fin.cases`, `shifted_sorted_profile` index equalities, `bondSlot2` / `bondSlot3` rewrites, `hsplit` domain (`Fin r → ℕ`), and direct `change` proofs for `orthonormal` and `complete` (removing a 200k-heartbeat timeout).
- **2026-12-25T15:57:08Z — Pass 4 (`sol_check4_slurm.log`, compute node, 2m30s)**: 49 errors. Fixed `Nat.add_mod` and `Fin.ext_iff` simp loops, `Fin.cases` hypothesis reverting in `bondBlock_XX_mul`, `Finset.sum_filter` direction in `hslot1`, `hneg_blk` / `bondBlock b 0 = 0`, and explicit `basis` handling in `eigenvectors`.
- **2026-12-25T16:51:08Z — Pass 5 (`sol_check5_slurm.log`, compute node, 2m31s)**: 38 errors. Replaced `convert` in `embedFine_mul`, fixed `hθ_eq` helper in `shifted_sorted_profile`, named `hq` in `hH_at`/`hd_at`, replaced `mul_assoc` chains with explicit `rw [mul_assoc ...]`, and simplified `havg_eq` via `Fintype.sum_equiv (finCongr hD_sec)`.
- **2026-12-25T17:04:04Z — Pass 6 (`sol_check6_slurm.log`, compute node, 2m30s)**: 25 errors. Aligned `hsum_R` with `prefixBits hdim (evenConfig y)`, fixed `nlinarith` heartbeat timeouts in `hgap_θ₀` via direct `hkj`/`ring` rewrites, switched `mul_one` to `one_mul` in `hpair`, and fixed `hO_blk` index coercion.
- **2026-12-25T17:37:20Z — Pass 7 (`sol_check7_slurm.log`, compute node, 2m38s)**: 23 errors. Fixed `hsum_R` negative branch, `set s1`/`s2` parity splits in `embedFine_mul`, explicit `hθ_eq` arguments in `hgap_shift`, `h0eq` + `hiff` in `hθ_sum`, and `finCongr_apply` in `hgap_eq`.
- **2026-12-25T18:05:03Z — Pass 8 (`sol_check8_slurm.log`, compute node, 2m31s)**: 7 errors. Added `dif_pos`/`dif_neg` in `hgap_shift`, `Fin.succ` rewrite in `embedFine_mul`, and `h0eq` simp in `hθ_sum`.
- **2026-12-25T18:42:11Z — Pass 9 (`sol_check9_slurm.log`, compute node, 2m32s)**: 5 errors. Fixed `change` in `embedFine_mul`, parenthesis placement in `hgap_shift`, `simp only [h0eq, ...]` in `hθ_sum`, and `hb` → `ha` in `hsplit_list`.
- **2026-12-25T18:52:49Z — Pass 10 (`sol_check10_slurm.log`, compute node, 2m28s)**: 2 errors (both at line 6975, explicit indices missing in `hh₂_norm _ _ x y`). Supplied `⟨k.val - 1, hk⟩ ⟨b.val - (K + 1), hb.2⟩`.
- **2026-12-25T19:12:53Z–19:21:40Z — Pass 11 & Official Verification**:
  - `TYPECHECK_EXIT=0` (0 errors, completed 19:15:23Z).
  - `#print axioms weakDiagonalFloquetETH_of_cue_false`: `[propext, Classical.choice, Quot.sound]` (`AXIOM_EXIT=0`).
  - Official local V1 verifier (`check.py` with `lake comparator` in `bwrap`, kernel replay from export): `CHECK_LOCAL_EXIT=0` at 19:21:40Z, verdict:
    `{"valid": true, "level": "A", "milestone": "L3", "score": 1, "message": "accepted 1/1: ['weakDiagonalFloquetETH_of_cue_false']; time weakDiagonalFloquetETH_of_cue_false:306s"}`

## Pre-Submission Checks

- `Challenge.lean` preamble (lines 1–102) and `weakDiagonalFloquetETH_of_cue_false` signature match verbatim.
- Forbidden-construct scan on `submission/Solution.lean` (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `debug.skipKernelTC`, `Lean.Elab.Command`, `elab_rules`, `macro_rules`, `import Challenge`): 0 hits.
- File size: 442,990 bytes (< 2,000,000 bytes limit).
- Final re-check of `OpenRSI-Foundation/physics-commons` confirmed zero duplicate `checker-passed` Lean submissions for `PC-4440` / `PC-004440`.
