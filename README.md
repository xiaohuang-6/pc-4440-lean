# PC-4440 / PC-004440: Machine-Checked Lean 4 Proof of `weakDiagonalFloquetETH_of_cue_false`

Self-contained Lean 4 (`v4.35.0`) formalization of the counterexample (Physics Commons issue [#615](https://github.com/OpenRSI-Foundation/physics-commons/issues/615)) refuting the implication from limiting circular unitary ensemble (CUE) consecutive eigenphase spacings to weak diagonal Floquet ETH in the even spin-parity sector of open qubit chains with uniformly bounded, piecewise constant, nearest-neighbor drives.

## Result

- **Target theorem**: `weakDiagonalFloquetETH_of_cue_false`
- **File**: [`submission/Solution.lean`](submission/Solution.lean) (7,618 lines, 442,990 bytes, SHA-256 `1d3de569cf9387e8a47f49e307012a0b6c69b594b4ee1301b044cdcb13b6ce79`)
- **Axioms** (`#print axioms weakDiagonalFloquetETH_of_cue_false`): `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `@[implemented_by]` / `@[extern]`)
- **Official V1 Lean verifier verdict** ([`check_output.txt`](check_output.txt)):

```json
{"valid": true, "level": "A", "milestone": "L3", "score": 1, "message": "accepted 1/1: ['weakDiagonalFloquetETH_of_cue_false']; time weakDiagonalFloquetETH_of_cue_false:306s"}
```

## Proof Architecture

The fixed declarations from `Challenge.lean` (`namespace PC004440`, lines 1–102) and the exact signature of `weakDiagonalFloquetETH_of_cue_false` are preserved verbatim. All helper lemmas are isolated inside three private-purpose namespaces:

1. **`PC004440Cue`** (`submission/Solution.lean`, lines 104–1360):
   - Establishes `exists_cue_quantile_profile` (line 781): for any `d > 0` and `M > 0`, constructs sorted cyclic quantile spacings `s : Fin M → ℝ`, cumulative phases `t : Fin M → ℝ`, and mean phase `tbar ∈ [0, 1)` matching the finite-dimensional ordered CUE spacing expectation `cueGapAverage d f` up to the explicit modulus-of-continuity bound `η + 2 * ‖f‖ * (1 / R + 1 / M + R / (δ * M))`.
2. **`PC004440Maj`** (`submission/Solution.lean`, lines 1362–5637):
   - Develops the Jordan–Wigner Majorana generator algebra (`majGamma_commutator`, line 2265), exact two-qubit bond embeddings (`fullBondBlock_bondXX` at line 2998, `fullBondBlock_bondZZ` at line 3032), parity-preserving pulse words (`PulseWord`, lines 3178–3221), and operator-norm matrix exponential helpers.
   - Proves `local_reachability_op` (line 4638) and `local_reachability` (line 5203): for every fine chain of length `m ≥ 3`, there exists `ρ > 0` such that any parity-balanced diagonal target phase vector `θ` with `|θ x| < ρ` is synthesized exactly as a finite time-ordered product of parity-preserving Hermitian nearest-neighbor bond pulses with entry modulus `≤ 1` and total duration `1`.
   - Resolves the Mathlib `Matrix.linftyOpNormedRing` / `instTopologicalSpaceMatrix` diamond locally using scoped `@[instance_reducible] local instance (priority := 2000)` sections so `Challenge.lean`'s global matrix topology is untouched.
3. **`PC004440Main`** (`submission/Solution.lean`, lines 5642–7475):
   - Splits the chain of length `n + 2 = (K + 1) + r` (`r = m + 3`, `M = 2^(r - 1) = 2^(m + 2)`, `B = 2^(K + 1)`, `D = B * M`) into a coarse prefix and fine tail via `embedFine` (line 5835) and proves parity-sector bijectivity.
   - Proves `commutant_scalar_of_Z_XX` (line 6301): any even-sector operator commuting with `Z_{b+1}` and `X_b X_{b+1}` on every bond `b` is a scalar multiple of the identity.
   - Proves `shifted_sorted_profile` (line 6395): cyclic rotation and fractional-part shifting preserve monotonicity, `[0, 1)` range, phase factors, and exact gap average `(∑ j, f (s j)) / M`.
   - Constructs the three-slot `LocalDrive` in `build_counterexample_at` (line 6725) with uniform entry bound `3 * Real.pi`:
     - Slot 1 (duration `1/3`): coarse diagonal onsite terms placing `B` shifted blocks around the unit circle.
     - Slot 2 (total duration `1/3`): rescaled `local_reachability` pulse sequence on the fine tail encoding the CUE quantile profile `t(fineIdx f) - tbar`.
     - Slot 3 (total duration `1/3`): cancelling `±Z_{b+1}` and `±X_b X_{b+1}` identity loops on every bond, forcing `drive.isResolved` while contributing product `1` to `drive.floquet`.
   - In `weakDiagonalFloquetETH_of_cue_false` (line 7479), instantiates the local two-site observable `O = Z_1` (`observableBlock (fits m) O`), whose normalized even-sector trace is `0` while every computational-basis Floquet eigenstate has diagonal expectation `±1`, yielding constant `outlierFraction = 1` at `ε = 1/2` (contradicting convergence to `0`).

## Contents

- `submission/Solution.lean` — complete Lean 4 proof (zero `sorry`, zero custom `axiom`)
- `check_output.txt` — exact JSON verdict produced by the V1 Lean verifier (`lake comparator` with kernel replay)
- `log.md` — timestamped development and verification log
- `README.md` — this overview

## Reproduction

Run the Physics Commons PC-004440 V1 Lean verifier (`check.py` with `Challenge.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` for Lean `v4.35.0` with prebuilt Mathlib and PhysLean) against `submission/`:

```bash
python3 check.py submission
```

`check.py` verifies compilation, exact declaration equivalence with `Challenge.lean`, permitted axioms (`propext`, `Quot.sound`, `Classical.choice`), and kernel replay inside a bubblewrap sandbox, printing the JSON verdict above.

## Sources Opened

- Physics Commons problem page PC-4440: https://openrsi.foundation/openrsi-physics/#commons/p/PC-4440
- Task specification files for PC-004440 (`instruction.md`, `tests/verifier/problem.yaml`, `tests/verifier/lean/Challenge.lean`, `tests/verifier/check.py`)
- Earlier accepted written solution [#615](https://github.com/OpenRSI-Foundation/physics-commons/issues/615) and challenge [#2240](https://github.com/OpenRSI-Foundation/physics-commons/issues/2240)
- Lean `v4.35.0` with Mathlib and PhysLean (prebuilt environment)
