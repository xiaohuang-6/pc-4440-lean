import Mathlib

open Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction Matrix Topology

namespace PC004440

noncomputable section

abbrev SpinConfig (sites : ℕ) := Fin sites → Bool
abbrev BondBits := Bool × Bool
abbrev BondMatrix := Matrix BondBits BondBits ℂ

-- At chain size n + 2, the final n + 1 bits index the even-parity sector.
abbrev SectorIndex (n : ℕ) := SpinConfig (n + 1)
abbrev SectorMatrix (n : ℕ) := Matrix (SectorIndex n) (SectorIndex n) ℂ

def sectorDimension (n : ℕ) : ℕ := 2 ^ (n + 1)

def evenConfig {n : ℕ} (tail : SectorIndex n) : SpinConfig (n + 2) :=
  Fin.cases (decide ((∑ i : Fin (n + 1), if tail i then (1 : ℕ) else 0) % 2 = 1)) tail

def bondBlock {n : ℕ} (bond : Fin (n + 1)) (h : BondMatrix) : SectorMatrix n :=
  fun x y =>
    let a := evenConfig x
    let b := evenConfig y
    if ∀ i : Fin (n + 2), i ≠ bond.castSucc → i ≠ bond.succ → a i = b i then
      h (a bond.castSucc, a bond.succ) (b bond.castSucc, b bond.succ)
    else 0

structure LocalDrive (n : ℕ) where
  steps : ℕ
  duration : Fin steps → ℝ
  duration_pos : ∀ k, 0 < duration k
  period_one : (∑ k, duration k) = 1
  bondTerm : Fin steps → Fin (n + 1) → BondMatrix
  hermitian : ∀ k b, (bondTerm k b).IsHermitian
  parity_preserving :
    ∀ k b x y, (x.1 != x.2) ≠ (y.1 != y.2) → bondTerm k b x y = 0

def LocalDrive.hamiltonian {n : ℕ} (drive : LocalDrive n) (k : Fin drive.steps) :
    SectorMatrix n :=
  ∑ b, bondBlock b (drive.bondTerm k b)

def LocalDrive.floquet {n : ℕ} (drive : LocalDrive n) : SectorMatrix n :=
  (List.ofFn fun k =>
    NormedSpace.exp ((-(drive.duration k : ℂ) * Complex.I) • drive.hamiltonian k)).reverse.prod

-- Parity is resolved first. There is no further common unitary symmetry inside this block.
def LocalDrive.isResolved {n : ℕ} (drive : LocalDrive n) : Prop :=
  ∀ A : SectorMatrix n, (∀ k, Commute A (drive.hamiltonian k)) → ∃ z : ℂ, A = z • 1

def phaseFactor (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

structure SectorEigensystem {n : ℕ} (drive : LocalDrive n) where
  phase : Fin (sectorDimension n) → ℝ
  basis : Matrix (SectorIndex n) (Fin (sectorDimension n)) ℂ
  sorted : Monotone phase
  phase_range : ∀ i, phase i ∈ Set.Ico 0 1
  orthonormal : basisᴴ * basis = (1 : Matrix (Fin (sectorDimension n)) (Fin (sectorDimension n)) ℂ)
  complete : basis * basisᴴ = (1 : SectorMatrix n)
  eigenvectors : drive.floquet * basis = basis * Matrix.diagonal (fun i => phaseFactor (phase i))

-- Phases are in turns. Include the last-to-first gap through one full turn.
def unfoldedGap {d : ℕ} (θ : Fin d → ℝ) (i : Fin d) : ℝ :=
  (d : ℝ) * (if h : i.val + 1 < d then
    θ ⟨i.val + 1, h⟩ - θ i
  else
    1 + θ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - θ i)

def gapAverage {d : ℕ} (f : ℝ →ᵇ ℝ) (θ : Fin d → ℝ) : ℝ :=
  (∑ i, f (unfoldedGap θ i)) / d

-- Haar U(d) eigenphase density on the ordered chamber in turns.
def cueDensity {d : ℕ} (θ : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2

def cueGapAverage (d : ℕ) (f : ℝ →ᵇ ℝ) : ℝ :=
  ∫ θ in {θ : Fin d → ℝ | Monotone θ ∧ ∀ i, θ i ∈ Set.Ico 0 1},
    cueDensity θ * gapAverage f θ

def observableBlock {n k : ℕ} (fits : k ≤ n + 2)
    (O : Matrix (SpinConfig k) (SpinConfig k) ℂ) : SectorMatrix n :=
  fun x y =>
    let a := evenConfig x
    let b := evenConfig y
    if ∀ i : Fin (n + 2), k ≤ i.val → a i = b i then
      O (fun i => a (Fin.castLE fits i)) (fun i => b (Fin.castLE fits i))
    else 0

def outlierFraction {n : ℕ} {drive : LocalDrive n} (spectrum : SectorEigensystem drive)
    (O : SectorMatrix n) (ε : ℝ) : ℝ := by
  classical
  let diagonal := spectrum.basisᴴ * (O * spectrum.basis)
  let thermal := (Matrix.trace O).re / (sectorDimension n : ℝ)
  exact ((Finset.univ.filter fun i => ε < |(diagonal i i).re - thermal|).card : ℝ) /
    sectorDimension n

end

end PC004440

namespace PC004440Cue

open PC004440 Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction Matrix Topology ENNReal

noncomputable section

def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1

def chamber (d : ℕ) : Set (Fin d → ℝ) :=
  {θ : Fin d → ℝ | Monotone θ ∧ ∀ i, θ i ∈ Set.Ico 0 1}

def strictChamber (d : ℕ) : Set (Fin d → ℝ) :=
  {θ : Fin d → ℝ | StrictMono θ ∧ ∀ i, θ i ∈ Set.Ico 0 1}

lemma phaseFactor_add (s t : ℝ) :
    phaseFactor (s + t) = phaseFactor s * phaseFactor t := by
  unfold phaseFactor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phaseFactor_zero : phaseFactor 0 = 1 := by
  simp [phaseFactor]

lemma phaseFactor_int (n : ℤ) : phaseFactor (n : ℝ) = 1 := by
  unfold phaseFactor
  have : ((2 * Real.pi * (n : ℝ) : ℝ) * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma phaseFactor_fract (t : ℝ) : phaseFactor (Int.fract t) = phaseFactor t := by
  have h : t = Int.fract t + (Int.floor t : ℝ) := by
    unfold Int.fract; ring
  conv_rhs => rw [h, phaseFactor_add, phaseFactor_int, mul_one]

lemma phaseFactor_pow (t : ℝ) (k : ℕ) :
    (phaseFactor t) ^ k = phaseFactor ((k : ℝ) * t) := by
  unfold phaseFactor
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma star_phaseFactor (t : ℝ) : star (phaseFactor t) = phaseFactor (-t) := by
  unfold phaseFactor
  simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

lemma norm_phaseFactor (t : ℝ) : ‖phaseFactor t‖ = 1 := by
  unfold phaseFactor
  exact Complex.norm_exp_ofReal_mul_I _

lemma phaseFactor_sub (s t : ℝ) :
    phaseFactor (s - t) = phaseFactor s * star (phaseFactor t) := by
  rw [star_phaseFactor, sub_eq_add_neg, phaseFactor_add]

lemma integral_phaseFactor_int (k : ℤ) :
    ∫ t in Set.Ico (0 : ℝ) 1, phaseFactor ((k : ℝ) * t) = if k = 0 then (1 : ℂ) else 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · simp [hk, phaseFactor_zero]
  · simp only [hk, ↓reduceIte]
    have hc : (2 * Real.pi * (k : ℝ) * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, hk, Complex.I_ne_zero]
    have heq : (fun t : ℝ => phaseFactor ((k : ℝ) * t)) =
        fun t : ℝ => Complex.exp ((2 * Real.pi * (k : ℝ) * Complex.I : ℂ) * (t : ℂ)) := by
      ext t; unfold phaseFactor; congr 1; push_cast; ring
    rw [heq, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * (k : ℝ) * Complex.I : ℂ) * (1 : ℂ)) = 1 := by
      have : (2 * Real.pi * (k : ℝ) * Complex.I : ℂ) * 1 = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      div_eq_zero_iff, sub_eq_zero]
    left; exact h1

lemma continuous_phaseFactor : Continuous phaseFactor := by
  unfold phaseFactor
  fun_prop

lemma continuous_cueDensity (d : ℕ) : Continuous (cueDensity (d := d)) := by
  unfold cueDensity
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  have := continuous_phaseFactor
  fun_prop

lemma cueDensity_nonneg {d : ℕ} (θ : Fin d → ℝ) : 0 ≤ cueDensity θ := by
  unfold cueDensity
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro j _
  exact sq_nonneg _

lemma cueDensity_eq_prod_offdiag {d : ℕ} (θ : Fin d → ℝ) :
    (cueDensity θ) ^ 2 =
      ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2 := by
  unfold cueDensity
  rw [← Finset.prod_pow]
  have hsplit : ∀ i : Fin d, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    intro i; ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin d, Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    intro i; rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_Iio, Finset.mem_Ioi] at h1 h2
    exact lt_asymm h1 h2
  calc
    ∏ i : Fin d, (∏ j ∈ Finset.Ioi i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2) ^ 2
      = (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2) *
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2) := by
          simp_rw [sq]; rw [Finset.prod_mul_distrib]
    _ = (∏ i : Fin d, ∏ j ∈ Finset.Iio i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2) *
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2) := by
          congr 1
          have h1 : ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2 =
              ∏ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
                ‖phaseFactor (θ p.1) - phaseFactor (θ p.2)‖ ^ 2 := by
            rw [← Finset.prod_sigma (Finset.univ : Finset (Fin d)) (fun i => Finset.Ioi i)
              (fun p => ‖phaseFactor (θ p.1) - phaseFactor (θ p.2)‖ ^ 2)]
            refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
            · intro ⟨i, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
                Finset.mem_Ioi] at h; simp [h]
            · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
            · intro ⟨i, j⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
              exact ⟨⟨i, j⟩, by simp [h], rfl⟩
            · intro _ _; rfl
          have h2 : ∏ i : Fin d, ∏ j ∈ Finset.Iio i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2 =
              ∏ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1),
                ‖phaseFactor (θ p.1) - phaseFactor (θ p.2)‖ ^ 2 := by
            rw [← Finset.prod_sigma (Finset.univ : Finset (Fin d)) (fun i => Finset.Iio i)
              (fun p => ‖phaseFactor (θ p.1) - phaseFactor (θ p.2)‖ ^ 2)]
            refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
            · intro ⟨i, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
                Finset.mem_Iio] at h; simp [h]
            · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
            · intro ⟨i, j⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
              exact ⟨⟨i, j⟩, by simp [h], rfl⟩
            · intro _ _; rfl
          rw [h1, h2]
          refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
          · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro p hp; exact ⟨(p.2, p.1), by simp_all, by simp⟩
          · intro p _; rw [norm_sub_rev]
    _ = ∏ i : Fin d, (∏ j ∈ Finset.Iio i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2) *
          (∏ j ∈ Finset.Ioi i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2) := by
          rw [Finset.prod_mul_distrib]
    _ = ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖phaseFactor (θ i) - phaseFactor (θ j)‖ ^ 2 := by
          congr 1; ext i; rw [hsplit i, Finset.prod_union (hdisj i)]

lemma cueDensity_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (θ : Fin d → ℝ) :
    cueDensity (θ ∘ σ) = cueDensity θ := by
  have hsq : (cueDensity (θ ∘ σ)) ^ 2 = (cueDensity θ) ^ 2 := by
    rw [cueDensity_eq_prod_offdiag, cueDensity_eq_prod_offdiag]
    refine Finset.prod_bij (fun i _ => σ i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => σ.injective h)
      (fun j _ => ⟨σ.symm j, Finset.mem_univ _, by simp⟩) ?_
    intro i _
    refine Finset.prod_bij (fun j _ => σ j) ?_ (fun _ _ _ _ h => σ.injective h) ?_ (fun _ _ => rfl)
    · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      exact fun h => hj (σ.injective h)
    · intro k hk; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact ⟨σ.symm k, by simp [show σ.symm k ≠ i from fun h => hk (by rw [← h, σ.apply_symm_apply])],
        by simp⟩
  nlinarith [cueDensity_nonneg (θ ∘ σ), cueDensity_nonneg θ]

lemma cueDensity_eq_norm_det_sq {d : ℕ} (θ : Fin d → ℝ) :
    cueDensity θ = ‖(Matrix.vandermonde (fun i : Fin d => phaseFactor (θ i))).det‖ ^ 2 := by
  rw [Matrix.det_vandermonde, norm_prod, ← Finset.prod_pow]
  unfold cueDensity
  congr 1; ext i
  rw [norm_prod, ← Finset.prod_pow]
  congr 1; ext j
  rw [norm_sub_rev]

lemma integral_unitCube_cueDensity (d : ℕ) :
    ∫ θ in unitCube d, cueDensity θ = (d.factorial : ℝ) := by
  have hcomplex :
      ∫ θ in unitCube d, (cueDensity θ : ℂ) = ((d.factorial : ℝ) : ℂ) := by
    have hexpand : ∀ θ : Fin d → ℝ,
        (cueDensity θ : ℂ) =
          ∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
            ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin d, phaseFactor ((((σ.symm i).val : ℤ) - ((τ.symm i).val : ℤ) : ℝ) * θ i) := by
      intro θ
      rw [cueDensity_eq_norm_det_sq]
      have hnorm : ((‖(Matrix.vandermonde (fun i : Fin d => phaseFactor (θ i))).det‖ ^ 2 : ℝ) : ℂ) =
          (Matrix.vandermonde (fun i : Fin d => phaseFactor (θ i))).det *
          star (Matrix.vandermonde (fun i : Fin d => phaseFactor (θ i))).det := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm, Matrix.det_apply, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      calc
        ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, phaseFactor (θ (σ i)) ^ i.val) *
          star ((Equiv.Perm.sign τ : ℤ) • ∏ i : Fin d, phaseFactor (θ (τ i)) ^ i.val)
          = ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
              ((∏ i : Fin d, phaseFactor (θ (σ i)) ^ i.val) *
               ∏ i : Fin d, star (phaseFactor (θ (τ i)) ^ i.val)) := by
            simp only [zsmul_eq_mul, star_mul', star_intCast, Int.cast_mul, star_prod]; ring
        _ = ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
              ((∏ i : Fin d, phaseFactor (θ i) ^ (σ.symm i).val) *
               ∏ i : Fin d, star (phaseFactor (θ i) ^ (τ.symm i).val)) := by
            congr 1; congr 1
            · exact Fintype.prod_equiv σ _ _ fun i => by simp
            · exact Fintype.prod_equiv τ _ _ fun i => by simp
        _ = ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin d, phaseFactor ((((σ.symm i).val : ℤ) - ((τ.symm i).val : ℤ) : ℝ) * θ i) := by
            congr 1
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [phaseFactor_pow, phaseFactor_pow, star_phaseFactor, ← phaseFactor_add]
            congr 1; push_cast; ring
    have hsum_eq : ∀ θ : Fin d → ℝ,
        (cueDensity θ : ℂ) =
          ∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
            ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin d, phaseFactor ((((σ i).val : ℤ) - ((τ i).val : ℤ) : ℝ) * θ i) := by
      intro θ
      rw [hexpand θ]
      refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
      refine Fintype.sum_equiv (Equiv.inv _) _ _ fun τ => ?_
      simp [Equiv.Perm.sign_inv]
    simp_rw [hsum_eq]
    have hpi : Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) =
        (volume : Measure (Fin d → ℝ)).restrict (unitCube d) := by
      rw [← Measure.restrict_pi_pi]
      rfl
    have hint_term : ∀ σ τ : Equiv.Perm (Fin d),
        IntegrableOn (fun θ : Fin d → ℝ =>
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin d, phaseFactor ((((σ i).val : ℤ) - ((τ i).val : ℤ) : ℝ) * θ i))
          (unitCube d) volume := by
      intro σ τ
      have hc : Continuous (fun θ : Fin d → ℝ =>
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin d, phaseFactor ((((σ i).val : ℤ) - ((τ i).val : ℤ) : ℝ) * θ i)) := by
        have := continuous_phaseFactor
        fun_prop
      exact (hc.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ => Set.Ico_subset_Icc_self)
    rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hint_term σ τ]
    trans (∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
      if σ = τ then (1 : ℂ) else 0)
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_finsetSum _ fun τ _ => hint_term σ τ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul, ← hpi]
      have hprod_int := integral_fintype_prod_eq_prod
        (f := fun (i : Fin d) (t : ℝ) => phaseFactor ((((σ i).val : ℤ) - ((τ i).val : ℤ) : ℝ) * t))
        (μ := fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
      rw [hprod_int]
      have hprod : ∏ i : Fin d,
          ∫ t in Set.Ico (0 : ℝ) 1, phaseFactor ((((σ i).val : ℤ) - ((τ i).val : ℤ) : ℝ) * t) =
          if σ = τ then (1 : ℂ) else 0 := by
        have hstep : ∀ i : Fin d,
            ∫ t in Set.Ico (0 : ℝ) 1,
              phaseFactor ((((σ i).val : ℤ) - ((τ i).val : ℤ) : ℝ) * t) =
            if σ i = τ i then (1 : ℂ) else 0 := by
          intro i
          have hk := integral_phaseFactor_int (((σ i).val : ℤ) - ((τ i).val : ℤ))
          have hiff : (((σ i).val : ℤ) - ((τ i).val : ℤ) = 0) ↔ σ i = τ i := by
            constructor
            · intro h; exact Fin.ext (by omega)
            · intro h; simp [h]
          rw [show (fun t : ℝ => phaseFactor ((((σ i).val : ℤ) - ((τ i).val : ℤ) : ℝ) * t)) =
              (fun t : ℝ => phaseFactor (((((σ i).val : ℤ) - ((τ i).val : ℤ) : ℤ) : ℝ) * t)) by
                ext t; push_cast; rfl, hk]
          simp [hiff]
        simp_rw [hstep]
        by_cases hst : σ = τ
        · simp [hst]
        · simp only [hst, ↓reduceIte]
          have ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
            by_contra hall; push Not at hall; exact hst (Equiv.ext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hprod]
      by_cases hst : σ = τ
      · subst hst; simp
      · simp [hst]
    · simp [Fintype.card_perm]
  have hre := congrArg Complex.re hcomplex
  have hint : IntegrableOn (fun θ : Fin d → ℝ => (cueDensity θ : ℂ)) (unitCube d) volume :=
    (((continuous_cueDensity d).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
      (Set.pi_mono fun _ _ => Set.Ico_subset_Icc_self)).ofReal
  have hre_eq : (∫ θ in unitCube d, (cueDensity θ : ℂ)).re = ∫ θ in unitCube d, cueDensity θ := by
    change Complex.reCLM (∫ θ in unitCube d, (cueDensity θ : ℂ)) = ∫ θ in unitCube d, cueDensity θ
    rw [← Complex.reCLM.integral_comp_comm hint]
    simp
  rw [hre_eq] at hre
  simpa using hre

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma measurableSet_chamber (d : ℕ) : MeasurableSet (chamber d) := by
  unfold chamber
  have h1 : MeasurableSet {θ : Fin d → ℝ | Monotone θ} := by
    have : {θ : Fin d → ℝ | Monotone θ} =
        ⋂ i : Fin d, ⋂ j : Fin d, {θ : Fin d → ℝ | i ≤ j → θ i ≤ θ j} := by
      ext θ; simp [Monotone]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : i ≤ j
    · simp only [h, forall_const]
      exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [h]
  have h2 : MeasurableSet {θ : Fin d → ℝ | ∀ i, θ i ∈ Set.Ico (0 : ℝ) 1} := by
    have : {θ : Fin d → ℝ | ∀ i, θ i ∈ Set.Ico (0 : ℝ) 1} = unitCube d := by
      ext θ; simp [unitCube]
    rw [this]; exact measurableSet_unitCube d
  exact h1.inter h2

lemma measurableSet_strictChamber (d : ℕ) : MeasurableSet (strictChamber d) := by
  unfold strictChamber
  have h1 : MeasurableSet {θ : Fin d → ℝ | StrictMono θ} := by
    have : {θ : Fin d → ℝ | StrictMono θ} =
        ⋂ i : Fin d, ⋂ j : Fin d, {θ : Fin d → ℝ | i < j → θ i < θ j} := by
      ext θ; simp [StrictMono]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : i < j
    · simp only [h, forall_const]
      exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [h]
  have h2 : MeasurableSet {θ : Fin d → ℝ | ∀ i, θ i ∈ Set.Ico (0 : ℝ) 1} := by
    have : {θ : Fin d → ℝ | ∀ i, θ i ∈ Set.Ico (0 : ℝ) 1} = unitCube d := by
      ext θ; simp [unitCube]
    rw [this]; exact measurableSet_unitCube d
  exact h1.inter h2

lemma volume_diag_zero (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) {θ : Fin d → ℝ | ∃ i j : Fin d, i ≠ j ∧ θ i = θ j} = 0 := by
  have : {θ : Fin d → ℝ | ∃ i j : Fin d, i ≠ j ∧ θ i = θ j} =
      ⋃ i : Fin d, ⋃ j ∈ Finset.univ.erase i, {θ : Fin d → ℝ | θ i = θ j} := by
    ext θ; simp [eq_comm]
  rw [this]
  refine measure_iUnion_null fun i => measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr ?_
  intro j hj
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  let S : Submodule ℝ (Fin d → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)
  have hS : S ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ S := htop ▸ Submodule.mem_top
    simp [S, hij.symm] at hmem
  have hset : {θ : Fin d → ℝ | θ i = θ j} = (S : Set (Fin d → ℝ)) := by
    ext θ; simp [S, sub_eq_zero]
  rw [hset]
  exact Measure.addHaar_submodule volume S hS

lemma integral_chamber_cueDensity (d : ℕ) :
    ∫ θ in chamber d, cueDensity θ = 1 := by
  let diag : Set (Fin d → ℝ) := {θ | ∃ i j : Fin d, i ≠ j ∧ θ i = θ j}
  have hdiag : (volume : Measure (Fin d → ℝ)) diag = 0 := volume_diag_zero d
  have hmp : ∀ σ : Equiv.Perm (Fin d),
      MeasurePreserving (fun θ : Fin d → ℝ => θ ∘ σ) volume volume := fun σ => by
    have h := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin d => (volume : Measure ℝ)) σ.symm
    convert h using 1
    funext θ i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  let piece (σ : Equiv.Perm (Fin d)) : Set (Fin d → ℝ) :=
    (fun θ : Fin d → ℝ => θ ∘ σ) ⁻¹' strictChamber d
  have hmeas_piece : ∀ σ, MeasurableSet (piece σ) := fun σ =>
    (measurableSet_strictChamber d).preimage (by fun_prop)
  have hdisj : Pairwise fun σ τ : Equiv.Perm (Fin d) => Disjoint (piece σ) (piece τ) := by
    intro σ τ hne
    rw [Set.disjoint_left]
    intro θ hσ hτ
    apply hne
    have h1 : StrictMono (θ ∘ σ) := hσ.1
    have h2 : StrictMono (θ ∘ τ) := hτ.1
    have hle_perm : ∀ (e : Equiv.Perm (Fin d)), StrictMono e → e = Equiv.refl _ := by
      intro e he
      have hle : ∀ (k : ℕ) (hk : k < d), k ≤ (e ⟨k, hk⟩).val := by
        intro k; induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := he (show (⟨k, by omega⟩ : Fin d) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
          simp only [Fin.lt_def] at h2; omega
      have he_symm : StrictMono e.symm := fun a b hab => by
        by_contra h; push Not at h
        have := he.monotone h; simp at this; exact not_le_of_gt hab this
      have hle' : ∀ (k : ℕ) (hk : k < d), k ≤ (e.symm ⟨k, hk⟩).val := by
        intro k; induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := he_symm (show (⟨k, by omega⟩ : Fin d) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
          simp only [Fin.lt_def] at h2; omega
      ext x
      have h1 := hle x.val x.isLt
      have h2 := hle' (e x).val (e x).isLt
      simp only [Fin.eta, Equiv.symm_apply_apply] at h1 h2
      change (e x).val = x.val; omega
    have hsm_fg : StrictMono (τ.trans σ.symm) := by
      intro a b hab
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · have : σ (σ.symm (τ b)) = σ (σ.symm (τ a)) := by
          have := congrArg σ heq; simpa using this
        simp only [Equiv.apply_symm_apply] at this
        have := congrArg τ.symm this; simp at this
        exact absurd this (ne_of_gt hab)
      · have h1 : θ (σ (σ.symm (τ b))) < θ (σ (σ.symm (τ a))) := hσ.1 hlt
        simp only [Equiv.apply_symm_apply] at h1
        have h2 : θ (τ a) < θ (τ b) := hτ.1 hab
        exact lt_asymm h1 h2
    have hid := hle_perm (τ.trans σ.symm) hsm_fg
    apply Equiv.ext; intro x
    have hx := congrArg (fun e : Equiv.Perm (Fin d) => σ (e x)) hid
    simpa using hx.symm
  have hunion : (⋃ σ : Equiv.Perm (Fin d), piece σ) = unitCube d \ diag := by
    ext θ
    simp only [Set.mem_iUnion, piece, Set.mem_preimage, strictChamber, Set.mem_setOf_eq,
      Set.mem_diff, unitCube, Set.mem_univ_pi, Set.mem_Ico, diag, not_exists, not_and]
    constructor
    · rintro ⟨σ, hsm, hrange⟩
      refine ⟨fun i => hrange (σ.symm i) |>.imp_left (by simp) |>.imp_right (by simp), ?_⟩
      intro i j hij heq
      have := hsm.injective (show θ (σ (σ.symm i)) = θ (σ (σ.symm j)) by simpa using heq)
      exact hij (by simpa using congrArg σ this)
    · rintro ⟨hrange, hnodup⟩
      have hinj : Function.Injective θ := fun i j heq => by
        by_contra hne; exact hnodup i j hne heq
      let σ : Equiv.Perm (Fin d) := Tuple.sort θ
      refine ⟨σ, ?_, fun i => hrange (σ i)⟩
      intro i j hij
      exact lt_of_le_of_ne (Tuple.monotone_sort θ (le_of_lt hij)) fun heq =>
        ne_of_lt hij (σ.injective (hinj heq))
  have hint_unit : IntegrableOn (cueDensity (d := d)) (unitCube d) volume :=
    ((continuous_cueDensity d).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
      (Set.pi_mono fun _ _ => Set.Ico_subset_Icc_self)
  have hdiff_eq : ∫ θ in unitCube d, cueDensity θ =
      ∫ θ in unitCube d \ diag, cueDensity θ := by
    rw [setIntegral_congr_set]
    exact (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hdiag)).symm
  have hcham_eq : ∫ θ in strictChamber d, cueDensity θ = ∫ θ in chamber d, cueDensity θ := by
    rw [setIntegral_congr_set]
    have hsub : strictChamber d ⊆ chamber d := fun θ ⟨hsm, hr⟩ => ⟨hsm.monotone, hr⟩
    have hdiff_sub : chamber d \ strictChamber d ⊆ diag := by
      intro θ ⟨⟨hmo, hr⟩, hns⟩
      simp only [strictChamber, Set.mem_setOf_eq, not_and_or, not_forall] at hns
      rcases hns with hns | hbad
      · unfold StrictMono at hns; push_neg at hns
        rcases hns with ⟨i, j, hij, hge⟩
        exact ⟨i, j, ne_of_lt hij, le_antisymm (hmo (le_of_lt hij)) hge⟩
      · rcases hbad with ⟨i, hi⟩; exact absurd (hr i) hi
    exact ae_eq_set.mpr ⟨measure_mono_null (by simp [Set.diff_eq_empty.mpr hsub]) measure_empty,
      measure_mono_null hdiff_sub hdiag⟩
  have hsum_pieces : ∫ θ in unitCube d \ diag, cueDensity θ =
      ∑ σ : Equiv.Perm (Fin d), ∫ θ in piece σ, cueDensity θ := by
    rw [← hunion, integral_iUnion hmeas_piece hdisj
      (hint_unit.mono_set (fun θ hθ => ((hunion ▸ hθ) : θ ∈ unitCube d \ diag).1))]
    exact tsum_fintype _
  have hpiece_eq : ∀ σ : Equiv.Perm (Fin d),
      ∫ θ in piece σ, cueDensity θ = ∫ θ in strictChamber d, cueDensity θ := by
    intro σ
    have hfun : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ.symm)) =
        (fun θ : Fin d → ℝ => θ ∘ σ) := by
      funext θ i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
    have hemb : MeasurableEmbedding (fun θ : Fin d → ℝ => θ ∘ σ) :=
      hfun ▸ (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ.symm).measurableEmbedding
    have h := (hmp σ).setIntegral_preimage_emb hemb (cueDensity (d := d)) (strictChamber d)
    have heq : (fun θ : Fin d → ℝ => cueDensity (θ ∘ σ)) = cueDensity := by
      funext θ; exact cueDensity_comp_perm σ θ
    simpa [piece, heq] using h
  have htot : (d.factorial : ℝ) = (d.factorial : ℝ) * ∫ θ in chamber d, cueDensity θ := by
    calc
      (d.factorial : ℝ) = ∫ θ in unitCube d, cueDensity θ := (integral_unitCube_cueDensity d).symm
      _ = ∫ θ in unitCube d \ diag, cueDensity θ := hdiff_eq
      _ = ∑ σ : Equiv.Perm (Fin d), ∫ θ in piece σ, cueDensity θ := hsum_pieces
      _ = ∑ _σ : Equiv.Perm (Fin d), ∫ θ in strictChamber d, cueDensity θ := by
            simp_rw [hpiece_eq]
      _ = (d.factorial : ℝ) * ∫ θ in chamber d, cueDensity θ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, hcham_eq]
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  exact mul_left_cancel₀ hfac_ne (by linarith)

lemma unfoldedGap_nonneg {d : ℕ} {θ : Fin d → ℝ} (hθ : θ ∈ chamber d) (i : Fin d) :
    0 ≤ unfoldedGap θ i := by
  unfold unfoldedGap
  apply mul_nonneg (Nat.cast_nonneg d)
  split_ifs with h
  · exact sub_nonneg.mpr (hθ.1 (by simp [Fin.le_def]))
  · have h0 := (hθ.2 ⟨0, Nat.zero_lt_of_lt i.isLt⟩).1
    have hi := (hθ.2 i).2
    linarith

lemma unfoldedGap_le_d {d : ℕ} {θ : Fin d → ℝ} (hθ : θ ∈ chamber d) (i : Fin d) :
    unfoldedGap θ i ≤ d := by
  unfold unfoldedGap
  have hle1 : (if h : i.val + 1 < d then θ ⟨i.val + 1, h⟩ - θ i
      else 1 + θ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - θ i) ≤ 1 := by
    split_ifs with h
    · linarith [(hθ.2 ⟨i.val + 1, h⟩).2, (hθ.2 i).1]
    · have hmono : θ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ≤ θ i :=
        hθ.1 (Fin.le_def.mpr (Nat.zero_le _))
      linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

lemma sum_unfoldedGap {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ) :
    ∑ i : Fin d, unfoldedGap θ i = d := by
  unfold unfoldedGap
  rw [← Finset.mul_sum]
  have htel : ∑ i : Fin d, (if h : i.val + 1 < d then θ ⟨i.val + 1, h⟩ - θ i
      else 1 + θ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - θ i) = 1 := by
    let g : ℕ → ℝ := fun k => if h : k < d then θ ⟨k, h⟩ else 1 + θ ⟨0, hd⟩
    have heq : ∀ i : Fin d, (if h : i.val + 1 < d then θ ⟨i.val + 1, h⟩ - θ i
        else 1 + θ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - θ i) = g (i.val + 1) - g i.val := by
      intro i
      simp only [g, i.isLt, ↓reduceDIte]
      split_ifs <;> rfl
    simp_rw [heq]
    rw [Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) d, Finset.sum_range_sub g d]
    simp [g, hd]
  rw [htel, mul_one]

lemma measurable_unfoldedGap {d : ℕ} (i : Fin d) :
    Measurable (fun θ : Fin d → ℝ => unfoldedGap θ i) := by
  unfold unfoldedGap
  split_ifs
  · fun_prop
  · fun_prop

def cueChamberMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  (volume.restrict (chamber d)).withDensity (fun θ => ENNReal.ofReal (cueDensity θ))

def cueSpacingMeasure (d : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (1 / (d : ℝ))) •
    ∑ i : Fin d, (cueChamberMeasure d).map (fun θ => unfoldedGap θ i)

lemma integrableOn_chamber_cueDensity (d : ℕ) :
    IntegrableOn (cueDensity (d := d)) (chamber d) volume :=
  ((continuous_cueDensity d).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
    (fun _ h i _ => Set.Ico_subset_Icc_self (h.2 i))

lemma isProb_cueChamberMeasure (d : ℕ) : IsProbabilityMeasure (cueChamberMeasure d) := by
  constructor
  rw [cueChamberMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrableOn_chamber_cueDensity d
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ cueDensity_nonneg),
    integral_chamber_cueDensity d, ENNReal.ofReal_one]

lemma isProb_cueSpacingMeasure {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (cueSpacingMeasure d) := by
  have := isProb_cueChamberMeasure d
  constructor
  simp only [cueSpacingMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  have hterm : ∀ i : Fin d,
      ((cueChamberMeasure d).map (fun θ => unfoldedGap θ i)) Set.univ = 1 := by
    intro i
    rw [Measure.map_apply (measurable_unfoldedGap i) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp [hd_ne]

lemma integral_cueSpacingMeasure_eq {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ)
    (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) d, |f x| ≤ C) :
    ∫ x, f x ∂cueSpacingMeasure d =
      ∫ θ in chamber d, cueDensity θ * ((∑ i : Fin d, f (unfoldedGap θ i)) / d) := by
  have := isProb_cueChamberMeasure d
  rcases hbdd with ⟨C, hC⟩
  have hae_range : ∀ i : Fin d,
      ∀ᵐ θ ∂cueChamberMeasure d, unfoldedGap θ i ∈ Set.Icc (0 : ℝ) d := by
    intro i
    have hch : ∀ᵐ θ ∂volume.restrict (chamber d), θ ∈ chamber d :=
      ae_restrict_mem (measurableSet_chamber d)
    have hch' : ∀ᵐ θ ∂cueChamberMeasure d, θ ∈ chamber d :=
      MeasureTheory.withDensity_absolutelyContinuous _ _ hch
    exact hch'.mono fun θ hθ => ⟨unfoldedGap_nonneg hθ i, unfoldedGap_le_d hθ i⟩
  have hint_f : ∀ i : Fin d,
      Integrable f ((cueChamberMeasure d).map (fun θ => unfoldedGap θ i)) := by
    intro i
    refine Integrable.of_bound hf.aestronglyMeasurable (max C 0) ?_
    have : ∀ᵐ x ∂(cueChamberMeasure d).map (fun θ => unfoldedGap θ i), x ∈ Set.Icc (0 : ℝ) d :=
      (ae_map_iff (measurable_unfoldedGap i).aemeasurable measurableSet_Icc).mpr (hae_range i)
    exact this.mono fun x hx => (Real.norm_eq_abs _).le.trans ((hC x hx).trans (le_max_left _ _))
  have hint_comp : ∀ i : Fin d,
      Integrable (fun θ => f (unfoldedGap θ i)) (cueChamberMeasure d) := by
    intro i
    refine Integrable.of_bound (hf.comp (measurable_unfoldedGap i)).aestronglyMeasurable (max C 0) ?_
    exact (hae_range i).mono fun θ hθ =>
      (Real.norm_eq_abs _).le.trans ((hC _ hθ).trans (le_max_left _ _))
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [cueSpacingMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, integral_finsetSum_measure (fun i _ => hint_f i)]
  have hmap_eq : ∀ i : Fin d,
      ∫ x, f x ∂(cueChamberMeasure d).map (fun θ => unfoldedGap θ i) =
      ∫ θ, f (unfoldedGap θ i) ∂cueChamberMeasure d := fun i =>
    integral_map (measurable_unfoldedGap i).aemeasurable hf.aestronglyMeasurable
  simp_rw [hmap_eq]
  rw [← integral_finset_sum _ fun i _ => hint_comp i]
  have hwd : ∀ g : (Fin d → ℝ) → ℝ,
      ∫ θ, g θ ∂cueChamberMeasure d = ∫ θ in chamber d, cueDensity θ * g θ := by
    intro g
    rw [cueChamberMeasure, integral_withDensity_eq_integral_toReal_smul
      (by exact (continuous_cueDensity d).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (cueDensity_nonneg θ), smul_eq_mul]
  rw [hwd, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  ring

lemma integral_cueSpacingMeasure_bcf {d : ℕ} (hd : 0 < d) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂cueSpacingMeasure d = cueGapAverage d f := by
  unfold cueGapAverage gapAverage
  exact integral_cueSpacingMeasure_eq hd f f.continuous.measurable ⟨‖f‖, fun x _ => f.norm_coe_le_norm x⟩

lemma integral_cueSpacingMeasure_id {d : ℕ} (hd : 0 < d) :
    ∫ x, x ∂cueSpacingMeasure d = 1 := by
  have h := integral_cueSpacingMeasure_eq hd id measurable_id ⟨d, fun x hx => by
    change |x| ≤ d; rw [abs_of_nonneg hx.1]; exact hx.2⟩
  dsimp only [id_eq] at h
  rw [h]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp_rw [sum_unfoldedGap hd, div_self hd_ne, mul_one]
  exact integral_chamber_cueDensity d

lemma cueSpacingMeasure_Iio_zero {d : ℕ} :
    cueSpacingMeasure d (Set.Iio 0) = 0 := by
  simp only [cueSpacingMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  suffices h : ∑ i : Fin d, ((cueChamberMeasure d).map (fun θ => unfoldedGap θ i)) (Set.Iio 0) = 0 by
    simp [h]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.map_apply (measurable_unfoldedGap i) measurableSet_Iio]
  have hsub : (fun θ => unfoldedGap θ i) ⁻¹' Set.Iio 0 ∩ chamber d = ∅ := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    intro hlt hθ; exact not_lt_of_ge (unfoldedGap_nonneg hθ i) hlt
  rw [cueChamberMeasure, withDensity_apply _ ((measurable_unfoldedGap i) measurableSet_Iio),
    Measure.restrict_restrict ((measurable_unfoldedGap i) measurableSet_Iio), hsub,
    Measure.restrict_empty, lintegral_zero_measure]

lemma cueSpacingMeasure_Iic_d {d : ℕ} (hd : 0 < d) :
    cueSpacingMeasure d (Set.Iic d) = 1 := by
  have := isProb_cueSpacingMeasure hd
  have hcompl : cueSpacingMeasure d (Set.Iic (d : ℝ))ᶜ = 0 := by
    simp only [cueSpacingMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    have hsub : ∀ i : Fin d, (fun θ => unfoldedGap θ i) ⁻¹' (Set.Iic (d : ℝ))ᶜ ∩ chamber d = ∅ := by
      intro i; ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Iic,
        not_le, Set.mem_empty_iff_false, iff_false, not_and]
      intro hgt hθ; exact not_lt_of_ge (unfoldedGap_le_d hθ i) hgt
    have hzero : ∀ i : Fin d, ((cueChamberMeasure d).map (fun θ => unfoldedGap θ i)) (Set.Iic (d : ℝ))ᶜ = 0 := by
      intro i
      rw [Measure.map_apply (measurable_unfoldedGap i) measurableSet_Iic.compl,
        cueChamberMeasure, withDensity_apply _ ((measurable_unfoldedGap i) measurableSet_Iic.compl),
        Measure.restrict_restrict ((measurable_unfoldedGap i) measurableSet_Iic.compl), hsub i,
        Measure.restrict_empty, lintegral_zero_measure]
    simp_rw [hzero]; simp
  have := measure_add_measure_compl (μ := cueSpacingMeasure d) (measurableSet_Iic (a := (d : ℝ)))
  rw [hcompl, add_zero, measure_univ] at this
  exact this

lemma exists_cue_quantile_profile (d M : ℕ) (hd : 0 < d) (hM : 0 < M) :
    ∃ (s t : Fin M → ℝ) (tbar : ℝ),
      (∀ j, 0 ≤ s j) ∧
      (∑ j, s j = M) ∧
      (∀ j : Fin M, t j = (∑ a ∈ Finset.univ.filter (· < j), s a) / M) ∧
      Monotone t ∧
      (∀ j, t j ∈ Set.Ico 0 1) ∧
      (∀ j : Fin M,
        (if h : j.val + 1 < M then (M : ℝ) * (t ⟨j.val + 1, h⟩ - t j) else (M : ℝ) * (1 - t j)) = s j) ∧
      tbar = (∑ j, t j) / M ∧
      tbar ∈ Set.Ico 0 1 ∧
      ∀ (f : ℝ →ᵇ ℝ) (R δ η : ℝ), 0 < R → 0 < δ → 0 ≤ η →
        (∀ x ∈ Set.Icc 0 R, ∀ y ∈ Set.Icc 0 R, |x - y| < δ → |f x - f y| ≤ η) →
        |(∑ j : Fin M, f (s j)) / M - cueGapAverage d f| ≤
          η + 2 * ‖f‖ * (1 / R + 1 / (M : ℝ) + R / (δ * (M : ℝ))) := by
  let μ := cueSpacingMeasure d
  haveI : IsProbabilityMeasure μ := isProb_cueSpacingMeasure hd
  let F : ℝ → ℝ := fun x => (μ (Set.Iic x)).toReal
  have hF_mono : Monotone F := fun x y hxy =>
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr hxy))
  have hF_nonneg : ∀ x, 0 ≤ F x := fun _ => ENNReal.toReal_nonneg
  have hF_le_one : ∀ x, F x ≤ 1 := fun x => by
    rw [show (1 : ℝ) = (1 : ℝ≥0∞).toReal by simp]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)
  have hF_neg : ∀ x < 0, F x = 0 := fun x hx => by
    have : μ (Set.Iic x) = 0 :=
      measure_mono_null (Set.Iic_subset_Iio.mpr hx) cueSpacingMeasure_Iio_zero
    simp [F, this]
  have hF_d : F d = 1 := by
    change (cueSpacingMeasure d (Set.Iic (d : ℝ))).toReal = 1
    rw [cueSpacingMeasure_Iic_d hd, ENNReal.toReal_one]
  have hF_rc : ∀ x : ℝ, Tendsto F (𝓝[>] x) (𝓝 (F x)) := by
    intro x
    have hseq : ∀ n : ℕ, Tendsto (fun n : ℕ => μ (Set.Iic (x + 1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ (Set.Iic x))) := by
      intro _
      have hi : (⋂ n : ℕ, Set.Iic (x + 1 / ((n : ℝ) + 1))) = Set.Iic x := by
        ext y; simp only [Set.mem_iInter, Set.mem_Iic]
        constructor
        · intro hy; by_contra hgt; push_neg at hgt
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (y - x))
          have := hy n
          have hpos : 0 < y - x := by linarith
          have : 1 / ((n : ℝ) + 1) < y - x := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hpos).mp hn
            nlinarith
          linarith
        · intro hy n; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      rw [← hi]
      exact tendsto_measure_iInter_atTop
        (fun n => (measurableSet_Iic).nullMeasurableSet)
        (fun m n hmn => Set.Iic_subset_Iic.mpr (by
          gcongr))
        ⟨0, measure_ne_top μ _⟩
    have hseq' : Tendsto (fun n : ℕ => F (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (F x)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp (hseq 0)
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hseq' ε hε)
    refine ⟨1 / ((n : ℝ) + 1), by positivity, fun y hy hdist => ?_⟩
    have hyx : x < y := hy
    have hylt : y < x + 1 / ((n : ℝ) + 1) := by
      rw [Real.dist_eq, abs_of_pos (by linarith)] at hdist; linarith
    have h1 : F x ≤ F y := hF_mono (le_of_lt hyx)
    have h2 : F y ≤ F (x + 1 / ((n : ℝ) + 1)) := hF_mono (le_of_lt hylt)
    have h3 := hn n le_rfl
    rw [Real.dist_eq] at h3 ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])))] at h3
    linarith
  let Q : ℝ → ℝ := fun u =>
    if u ≤ 0 then 0 else if 1 ≤ u then d else sInf {x : ℝ | u ≤ F x}
  have hQ_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Q u = sInf {x : ℝ | u ≤ F x} := fun u hu => by
    simp [Q, not_le_of_gt hu.1, not_le_of_gt hu.2]
  have hQ_nonempty : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ({x : ℝ | u ≤ F x}).Nonempty := fun u hu =>
    ⟨d, by change u ≤ F d; rw [hF_d]; exact le_of_lt hu.2⟩
  have hQ_bddBelow : ∀ u ∈ Set.Ioo (0 : ℝ) 1, BddBelow {x : ℝ | u ≤ F x} := fun u hu =>
    ⟨0, fun x hx => by
      change u ≤ F x at hx
      by_contra hlt; push Not at hlt; rw [hF_neg x hlt] at hx; linarith [hu.1]⟩
  have hQ_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ Q u := fun u hu => by
    rw [hQ_eq u hu]
    exact le_csInf (hQ_nonempty u hu) fun x hx => by
      change u ≤ F x at hx
      by_contra hlt; push Not at hlt; rw [hF_neg x hlt] at hx; linarith [hu.1]
  have hQ_le_d : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Q u ≤ d := fun u hu => by
    rw [hQ_eq u hu]
    exact csInf_le (hQ_bddBelow u hu) (by change u ≤ F d; rw [hF_d]; exact le_of_lt hu.2)
  have hQ_mono_all : Monotone Q := by
    intro u v huv
    by_cases hu0 : u ≤ 0
    · simp only [Q, hu0, ↓reduceIte]
      split_ifs with hv0 hv1
      · exact le_rfl
      · exact Nat.cast_nonneg d
      · have hv : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hv0, lt_of_not_ge hv1⟩
        rw [← hQ_eq v hv]; exact hQ_nonneg v hv
    · by_cases hu1 : 1 ≤ u
      · have hv0 : ¬ v ≤ 0 := by linarith
        have hv1 : 1 ≤ v := by linarith
        simp [Q, hu0, hu1, hv0, hv1]
      · have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hu0, lt_of_not_ge hu1⟩
        have hv0 : ¬ v ≤ 0 := by linarith [hu.1]
        by_cases hv1 : 1 ≤ v
        · simp only [Q, hv0, hv1, ↓reduceIte, hu0, hu1]
          rw [← hQ_eq u hu]; exact hQ_le_d u hu
        · have hv : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hv0, lt_of_not_ge hv1⟩
          rw [hQ_eq u hu, hQ_eq v hv]
          exact csInf_le_csInf (hQ_bddBelow u hu) (hQ_nonempty v hv) fun x hx => huv.trans hx
  have hQ_mono : MonotoneOn Q (Set.Ioo (0 : ℝ) 1) := hQ_mono_all.monotoneOn _
  have hQ_galois : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ, Q u ≤ x ↔ u ≤ F x := by
    intro u hu x
    rw [hQ_eq u hu]
    constructor
    · intro hle
      by_contra hgt; push_neg at hgt
      have hrc := (hF_rc x)
      have hev : ∀ᶠ y in 𝓝[>] x, F y < u :=
        hrc.eventually (Iio_mem_nhds hgt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      have hlb : x + δ / 2 ≤ sInf {z : ℝ | u ≤ F z} := by
        refine le_csInf (hQ_nonempty u hu) fun z hz => ?_
        by_contra hlt; push Not at hlt
        have hz' : F z ≤ F (x + δ / 2) := hF_mono (le_of_lt hlt)
        have : F (x + δ / 2) < u := hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
          (by change x < x + δ / 2; linarith)
        have hzu : u ≤ F z := hz
        linarith
      linarith
    · intro hux
      exact csInf_le (hQ_bddBelow u hu) hux
  have hQ_meas : Measurable Q := hQ_mono_all.measurable
  have hQ_map : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map Q = μ := by
    have hprob_Ioo : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      constructor; simp [Real.volume_Ioo]
    haveI : IsFiniteMeasure ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map Q) :=
      Measure.isFiniteMeasure_map _ _
    refine Measure.ext_of_Iic _ _ fun x => ?_
    rw [Measure.map_apply hQ_meas measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioo]
    have hpre : Q ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (F x) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
      constructor
      · rintro ⟨hq, hu⟩; exact ⟨hu, (hQ_galois u hu x).mp hq⟩
      · rintro ⟨hu, hf⟩; exact ⟨(hQ_galois u hu x).mpr hf, hu⟩
    rw [hpre]
    have heq_set : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (F x) = Set.Ioc 0 (F x) \ {1} := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_diff,
        Set.mem_Ioc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, hle⟩; exact ⟨⟨h0, hle⟩, ne_of_lt h1⟩
      · rintro ⟨⟨h0, hle⟩, hne⟩
        exact ⟨⟨h0, lt_of_le_of_ne (hle.trans (hF_le_one x)) hne⟩, hle⟩
    rw [heq_set, measure_diff_null (measure_singleton 1), Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hQ_int_Ioo : IntegrableOn Q (Set.Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hQ_meas.aestronglyMeasurable d ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hQ_nonneg u hu)]
    exact hQ_le_d u hu
  have hQ_mean : ∫ u in Set.Ioo (0 : ℝ) 1, Q u = 1 := by
    have h := integral_map hQ_meas.aemeasurable (measurable_id.aestronglyMeasurable)
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [hQ_map] at h
    exact h.symm.trans (integral_cueSpacingMeasure_id hd)
  let I : Fin M → Set ℝ := fun j => Set.Ioo ((j.val : ℝ) / M) (((j.val : ℝ) + 1) / M)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hI_sub : ∀ j : Fin M, I j ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro j u hu
    refine ⟨lt_of_le_of_lt (by positivity) hu.1, lt_of_lt_of_le hu.2 ?_⟩
    rw [div_le_one hM_pos]
    exact_mod_cast j.isLt
  have hI_vol : ∀ j : Fin M, (volume : Measure ℝ) (I j) = ENNReal.ofReal (1 / (M : ℝ)) := by
    intro j; simp [I, Real.volume_Ioo]; congr 1; field_simp; ring
  have hI_disj : Pairwise fun i j : Fin M => Disjoint (I i) (I j) := by
    intro i j hne; rw [Set.disjoint_left]; intro u hi hj
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      have : ((i.val : ℝ) + 1) / M ≤ (j.val : ℝ) / M := by gcongr
      linarith [hi.2, hj.1]
    · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      have : ((j.val : ℝ) + 1) / M ≤ (i.val : ℝ) / M := by gcongr
      linarith [hi.1, hj.2]
  have hI_union_ae : (⋃ j : Fin M, I j) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
    have hsub : (⋃ j : Fin M, I j) ⊆ Set.Ioo (0 : ℝ) 1 := Set.iUnion_subset hI_sub
    have hdiff_sub : Set.Ioo (0 : ℝ) 1 \ (⋃ j : Fin M, I j) ⊆
        (Finset.univ.image fun j : Fin M => (j.val : ℝ) / M : Finset ℝ) := by
      intro u ⟨hu, hnu⟩
      simp only [Set.mem_iUnion, I, Set.mem_Ioo, not_exists, not_and, not_lt] at hnu
      let k := Nat.floor (u * M)
      have hk_lt : k < M := by
        rw [Nat.floor_lt (by nlinarith [hu.1])]
        nlinarith [hu.2]
      have hlo : (k : ℝ) / M ≤ u := by
        rw [div_le_iff₀ hM_pos]; exact Nat.floor_le (by nlinarith [hu.1])
      have hhi : u < ((k : ℝ) + 1) / M := by
        rw [lt_div_iff₀ hM_pos]; exact Nat.lt_floor_add_one (u * M)
      have heq : u = (k : ℝ) / M := by
        rcases eq_or_lt_of_le hlo with h | h
        · exact h.symm
        · have := hnu ⟨k, hk_lt⟩ h; linarith
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨⟨k, hk_lt⟩, heq.symm⟩
    exact ae_eq_set.mpr ⟨measure_mono_null (by simp [Set.sdiff_eq_empty.mpr hsub]) measure_empty,
      measure_mono_null hdiff_sub ((Finset.countable_toSet _).measure_zero volume)⟩
  let s : Fin M → ℝ := fun j => (M : ℝ) * ∫ u in I j, Q u
  have hs_nonneg : ∀ j, 0 ≤ s j := fun j =>
    mul_nonneg (Nat.cast_nonneg M)
      (setIntegral_nonneg measurableSet_Ioo fun u hu => hQ_nonneg u (hI_sub j hu))
  have hs_sum : ∑ j : Fin M, s j = M := by
    simp only [s, ← Finset.mul_sum]
    have hsum_int : ∑ j : Fin M, ∫ u in I j, Q u = ∫ u in ⋃ j : Fin M, I j, Q u :=
      ((integral_iUnion (fun _ => measurableSet_Ioo) hI_disj
        (hQ_int_Ioo.mono_set (Set.iUnion_subset hI_sub))).trans (tsum_fintype _)).symm
    rw [hsum_int, setIntegral_congr_set hI_union_ae, hQ_mean, mul_one]
  have hs_last_pos : 0 < s ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
    by_contra hle; push Not at hle
    have hlast_eq : (((M - 1 : ℕ) : ℝ) + 1) / M = 1 := by
      rw [show ((M - 1 : ℕ) : ℝ) + 1 = M by exact_mod_cast Nat.sub_add_cancel hM, div_self hM_ne]
    have hzero : s ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ = 0 :=
      le_antisymm hle (hs_nonneg _)
    have hint_zero : ∫ u in I ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, Q u = 0 := by
      have := hzero; simp only [s, mul_eq_zero, hM_ne, false_or] at this; exact this
    have hQ_zero_last : ∀ u ∈ I ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, Q u = 0 := by
      have hae : Q =ᵐ[volume.restrict (I ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
            hQ_nonneg u (hI_sub _ hu))
          (hQ_int_Ioo.mono_set (hI_sub _))).mp hint_zero
      intro u hu
      have hmid : ∃ v ∈ I ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, u < v ∧ Q v = 0 := by
        by_contra hno; push Not at hno
        have hpos_set : Set.Ioo u 1 ⊆ {v | Q v ≠ 0} := fun v hv =>
          hno v ⟨lt_trans hu.1 hv.1, by rw [hlast_eq]; exact hv.2⟩ hv.1
        have hu_lt1 : u < 1 := by have := hu.2; dsimp only [I] at this; rwa [hlast_eq] at this
        have hvol_pos : 0 < volume (Set.Ioo u 1) := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
        have hnull : volume.restrict (I ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) {v | Q v ≠ 0} = 0 :=
          ae_iff.mp hae
        rw [Measure.restrict_apply' measurableSet_Ioo] at hnull
        have hsub_u : Set.Ioo u 1 ⊆ {v | Q v ≠ 0} ∩ I ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := fun v hv =>
          ⟨hpos_set hv, ⟨lt_trans hu.1 hv.1, by rw [hlast_eq]; exact hv.2⟩⟩
        exact absurd (measure_mono_null hsub_u hnull) hvol_pos.ne'
      obtain ⟨v, hv, huv, hQv⟩ := hmid
      exact le_antisymm ((hQ_mono (hI_sub _ hu) (hI_sub _ hv) (le_of_lt huv)).trans_eq hQv)
        (hQ_nonneg u (hI_sub _ hu))
    let u₀ : ℝ := (((M - 1 : ℕ) : ℝ) + 1 / 2) / M
    have hu₀ : u₀ ∈ I ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
      simp only [I, Set.mem_Ioo, u₀]
      constructor <;> (apply div_lt_div_of_pos_right _ hM_pos; linarith)
    have hQ_all_zero : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Q u = 0 := by
      intro u hu
      by_cases hle' : u ≤ u₀
      · exact le_antisymm ((hQ_mono hu (hI_sub _ hu₀) hle').trans_eq (hQ_zero_last u₀ hu₀))
          (hQ_nonneg u hu)
      · exact hQ_zero_last u ⟨lt_trans hu₀.1 (lt_of_not_ge hle'), by rw [hlast_eq]; exact hu.2⟩
    have : ∫ u in Set.Ioo (0 : ℝ) 1, Q u = 0 :=
      (setIntegral_congr_fun measurableSet_Ioo hQ_all_zero).trans (by simp)
    linarith [hQ_mean]
  let t : Fin M → ℝ := fun j => (∑ a ∈ Finset.univ.filter (· < j), s a) / M
  have ht_mono : Monotone t := by
    intro i j hij; dsimp only [t]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact lt_of_lt_of_le ha hij)
      (fun a _ _ => hs_nonneg a)
  have ht_range : ∀ j : Fin M, t j ∈ Set.Ico 0 1 := by
    intro j
    refine ⟨div_nonneg (Finset.sum_nonneg fun a _ => hs_nonneg a) (le_of_lt hM_pos), ?_⟩
    rw [div_lt_one hM_pos]
    have hlast_fin : (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).val = M - 1 := rfl
    have hle_last : t j ≤ t ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ :=
      ht_mono (Fin.le_def.mpr (by rw [hlast_fin]; omega))
    have hsum_last : (∑ a ∈ Finset.univ.filter (· < (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M)), s a) +
        s ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ = ∑ a : Fin M, s a := by
      let last : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      have hsplit : (Finset.univ : Finset (Fin M)) =
          insert last (Finset.univ.filter (· < last)) := by
        ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, Fin.lt_def, true_iff, last]; omega
      conv_rhs => rw [hsplit]
      rw [Finset.sum_insert (by simp), add_comm]
    have : ∑ a ∈ Finset.univ.filter (· < j), s a ≤
        ∑ a ∈ Finset.univ.filter (· < (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M)), s a :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha ⊢
          omega)
        (fun a _ _ => hs_nonneg a)
    linarith [hs_sum, hs_last_pos]
  have ht_gaps : ∀ j : Fin M,
      (if h : j.val + 1 < M then (M : ℝ) * (t ⟨j.val + 1, h⟩ - t j) else (M : ℝ) * (1 - t j)) = s j := by
    intro j; split_ifs with h
    · dsimp only [t]; rw [← sub_div, mul_div_cancel₀ _ hM_ne]
      have hsplit : Finset.univ.filter (· < (⟨j.val + 1, h⟩ : Fin M)) =
          insert j (Finset.univ.filter (· < j)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.lt_def]; omega
      rw [hsplit, Finset.sum_insert (by simp)]; ring
    · dsimp only [t]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hM_ne]
      have hsplit : Finset.univ = insert j (Finset.univ.filter (· < j)) := by
        ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, Fin.lt_def, true_iff]; omega
      have htot := hs_sum
      conv_lhs at htot => rw [hsplit]
      rw [Finset.sum_insert (by simp)] at htot
      linarith
  let tbar : ℝ := (∑ j : Fin M, t j) / M
  have htbar_range : tbar ∈ Set.Ico 0 1 := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (ht_range j).1) (le_of_lt hM_pos), ?_⟩
    rw [div_lt_one hM_pos]
    have : ∑ j : Fin M, t j < ∑ _j : Fin M, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun j _ => (ht_range j).2
    simpa using this
  refine ⟨s, t, tbar, hs_nonneg, hs_sum, fun _ => rfl, ht_mono, ht_range, ht_gaps, rfl, htbar_range, ?_⟩
  intro f R δ η hR hδ hη hunif
  have hf_int_Q : IntegrableOn (fun u => f (Q u)) (Set.Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioo])
      (f.continuous.measurable.comp hQ_meas).aestronglyMeasurable ‖f‖ ?_
    exact ae_of_all _ fun u => f.norm_coe_le_norm (Q u)
  have hf_cue : cueGapAverage d f = ∑ j : Fin M, ∫ u in I j, f (Q u) := by
    rw [← integral_cueSpacingMeasure_bcf hd f, show cueSpacingMeasure d = μ from rfl, ← hQ_map,
      integral_map hQ_meas.aemeasurable f.continuous.aestronglyMeasurable,
      ← setIntegral_congr_set hI_union_ae,
      integral_iUnion (fun _ => measurableSet_Ioo) hI_disj
        (hf_int_Q.mono_set (Set.iUnion_subset hI_sub)),
      tsum_fintype]
  have herr_sum : |(∑ j : Fin M, f (s j)) / M - cueGapAverage d f| ≤
      (∑ j : Fin M, |f (s j) - (M : ℝ) * ∫ u in I j, f (Q u)|) / M := by
    rw [hf_cue]
    have heq : (∑ j : Fin M, f (s j)) / M - ∑ j : Fin M, ∫ u in I j, f (Q u) =
        (∑ j : Fin M, (f (s j) - (M : ℝ) * ∫ u in I j, f (Q u))) / M := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_cancel_left₀ _ hM_ne]
    rw [heq, abs_div, abs_of_pos hM_pos]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hM_pos)
  let a : Fin M → ℝ := fun j => if j.val = 0 then 0 else Q ((j.val : ℝ) / M)
  let b : Fin M → ℝ := fun j => if j.val + 1 = M then R + 1 else Q (((j.val : ℝ) + 1) / M)
  have ha_nonneg : ∀ j : Fin M, 0 ≤ a j := fun j => by
    dsimp only [a]; split_ifs with h
    · exact le_rfl
    · exact hQ_nonneg _ ⟨by positivity, by rw [div_lt_one hM_pos]; exact_mod_cast j.isLt⟩
  have ha_le_Q : ∀ j : Fin M, ∀ u ∈ I j, a j ≤ Q u := fun j u hu => by
    dsimp only [a]; split_ifs with h
    · exact hQ_nonneg u (hI_sub j hu)
    · exact hQ_mono ⟨by positivity, by rw [div_lt_one hM_pos]; exact_mod_cast j.isLt⟩
        (hI_sub j hu) (le_of_lt hu.1)
  have hQ_le_b : ∀ j : Fin M, b j ≤ R → ∀ u ∈ I j, Q u ≤ b j := fun j hb u hu => by
    have hne_last : j.val + 1 ≠ M := by
      intro heq; dsimp only [b] at hb; simp [heq] at hb; linarith
    dsimp only [b] at hb ⊢; simp only [hne_last, ↓reduceIte] at hb ⊢
    have hlt : ((j.val : ℝ) + 1) / M < 1 := by
      rw [div_lt_one hM_pos]; exact_mod_cast lt_of_le_of_ne j.isLt hne_last
    exact hQ_mono (hI_sub j hu) ⟨by positivity, hlt⟩ (le_of_lt hu.2)
  have ha_le_s : ∀ j : Fin M, a j ≤ s j := fun j => by
    have hconst : ∫ _u in I j, a j = (1 / (M : ℝ)) * a j := by
      rw [setIntegral_const, smul_eq_mul]; simp [Measure.real, hI_vol j, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1 / M)]
    have hle : ∫ _u in I j, a j ≤ ∫ u in I j, Q u :=
      setIntegral_mono_on (integrableOn_const (by rw [hI_vol j]; exact ENNReal.ofReal_ne_top))
        (hQ_int_Ioo.mono_set (hI_sub j)) measurableSet_Ioo (ha_le_Q j)
    rw [hconst] at hle
    dsimp only [s]; have := mul_le_mul_of_nonneg_left hle (le_of_lt hM_pos)
    rwa [← mul_assoc, mul_one_div_cancel hM_ne, one_mul] at this
  have hs_le_b : ∀ j : Fin M, b j ≤ R → s j ≤ b j := fun j hb => by
    have hconst : ∫ _u in I j, b j = (1 / (M : ℝ)) * b j := by
      rw [setIntegral_const, smul_eq_mul]; simp [Measure.real, hI_vol j, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1 / M)]
    have hle : ∫ u in I j, Q u ≤ ∫ _u in I j, b j :=
      setIntegral_mono_on (hQ_int_Ioo.mono_set (hI_sub j))
        (integrableOn_const (by rw [hI_vol j]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo (hQ_le_b j hb)
    rw [hconst] at hle
    dsimp only [s]; have := mul_le_mul_of_nonneg_left hle (le_of_lt hM_pos)
    rwa [← mul_assoc, mul_one_div_cancel hM_ne, one_mul] at this
  have hba_link : ∀ j : Fin M, (hj : j.val + 1 < M) → b j = a ⟨j.val + 1, hj⟩ := fun j hj => by
    dsimp only [a, b]
    have h1 : j.val + 1 ≠ M := ne_of_lt hj
    have h2 : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
    simp [h1, h2]
  have herr_bdd : ∀ j : Fin M, |f (s j) - (M : ℝ) * ∫ u in I j, f (Q u)| ≤ 2 * ‖f‖ := by
    intro j
    have hconst : f (s j) = (M : ℝ) * ∫ _u in I j, f (s j) := by
      rw [setIntegral_const, smul_eq_mul]
      simp [Measure.real, hI_vol j, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1 / M), hM_ne]
    rw [hconst, ← mul_sub, ← integral_sub
      (integrableOn_const (by rw [hI_vol j]; exact ENNReal.ofReal_ne_top))
      (hf_int_Q.mono_set (hI_sub j)), abs_mul, abs_of_pos hM_pos]
    calc
      (M : ℝ) * |∫ u in I j, (f (s j) - f (Q u))|
        ≤ (M : ℝ) * ∫ u in I j, |f (s j) - f (Q u)| :=
            mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (le_of_lt hM_pos)
      _ ≤ (M : ℝ) * ∫ _u in I j, (2 * ‖f‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hM_pos)
            refine setIntegral_mono_on
              ((integrableOn_const (by rw [hI_vol j]; exact ENNReal.ofReal_ne_top)).sub
                (hf_int_Q.mono_set (hI_sub j))).norm
              (integrableOn_const (by rw [hI_vol j]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioo fun u _ => ?_
            calc |f (s j) - f (Q u)| ≤ |f (s j)| + |f (Q u)| := abs_sub _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
              _ = 2 * ‖f‖ := by ring
      _ = 2 * ‖f‖ := by
            rw [setIntegral_const, smul_eq_mul]
            simp [Measure.real, hI_vol j, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1 / M), hM_ne]
  have herr_small : ∀ j : Fin M, b j ≤ R → b j - a j < δ →
      |f (s j) - (M : ℝ) * ∫ u in I j, f (Q u)| ≤ η := by
    intro j hb hosc
    have hconst : f (s j) = (M : ℝ) * ∫ _u in I j, f (s j) := by
      rw [setIntegral_const, smul_eq_mul]
      simp [Measure.real, hI_vol j, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1 / M), hM_ne]
    rw [hconst, ← mul_sub, ← integral_sub
      (integrableOn_const (by rw [hI_vol j]; exact ENNReal.ofReal_ne_top))
      (hf_int_Q.mono_set (hI_sub j)), abs_mul, abs_of_pos hM_pos]
    calc
      (M : ℝ) * |∫ u in I j, (f (s j) - f (Q u))|
        ≤ (M : ℝ) * ∫ u in I j, |f (s j) - f (Q u)| :=
            mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (le_of_lt hM_pos)
      _ ≤ (M : ℝ) * ∫ _u in I j, η := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hM_pos)
            refine setIntegral_mono_on
              ((integrableOn_const (by rw [hI_vol j]; exact ENNReal.ofReal_ne_top)).sub
                (hf_int_Q.mono_set (hI_sub j))).norm
              (integrableOn_const (by rw [hI_vol j]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioo fun u hu => ?_
            refine hunif (s j) ⟨(ha_nonneg j).trans (ha_le_s j), (hs_le_b j hb).trans hb⟩
              (Q u) ⟨(ha_nonneg j).trans (ha_le_Q j u hu), (hQ_le_b j hb u hu).trans hb⟩ ?_
            rw [abs_lt]; constructor <;> linarith [ha_le_s j, hs_le_b j hb, ha_le_Q j u hu, hQ_le_b j hb u hu]
      _ = η := by
            rw [setIntegral_const, smul_eq_mul]
            simp [Measure.real, hI_vol j, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1 / M), hM_ne]
  let high := Finset.univ.filter fun j : Fin M => R ≤ a j
  let cross := Finset.univ.filter fun j : Fin M => a j < R ∧ R < b j
  let big := Finset.univ.filter fun j : Fin M => b j ≤ R ∧ δ ≤ b j - a j
  let small := Finset.univ.filter fun j : Fin M => b j ≤ R ∧ b j - a j < δ
  have hcover : ∀ j : Fin M,
      |f (s j) - (M : ℝ) * ∫ u in I j, f (Q u)| ≤
        (if j ∈ small then η else 0) +
        (if j ∈ high then 2 * ‖f‖ else 0) +
        (if j ∈ cross then 2 * ‖f‖ else 0) +
        (if j ∈ big then 2 * ‖f‖ else 0) := by
    intro j
    have hn1 : 0 ≤ (if j ∈ small then η else 0) := by split_ifs <;> linarith
    have hn2 : 0 ≤ (if j ∈ high then 2 * ‖f‖ else 0) := by split_ifs <;> positivity
    have hn3 : 0 ≤ (if j ∈ cross then 2 * ‖f‖ else 0) := by split_ifs <;> positivity
    have hn4 : 0 ≤ (if j ∈ big then 2 * ‖f‖ else 0) := by split_ifs <;> positivity
    by_cases h1 : R ≤ a j
    · have hh : j ∈ high := by simp [high, h1]
      have hbd := herr_bdd j
      simp only [hh, ↓reduceIte] at hn2 ⊢; linarith
    · push Not at h1
      by_cases h2 : b j ≤ R
      · by_cases h3 : b j - a j < δ
        · have hs : j ∈ small := by simp [small, h2, h3]
          have hsm := herr_small j h2 h3
          simp only [hs, ↓reduceIte] at hn1 ⊢; linarith
        · push Not at h3
          have hb : j ∈ big := by simp [big, h2, h3]
          have hbd := herr_bdd j
          simp only [hb, ↓reduceIte] at hn4 ⊢; linarith
      · push Not at h2
        have hc : j ∈ cross := by simp [cross, h1, h2]
        have hbd := herr_bdd j
        simp only [hc, ↓reduceIte] at hn3 ⊢; linarith
  have hhigh_card : (high.card : ℝ) / M ≤ 1 / R := by
    have hmul : (high.card : ℝ) * R ≤ M := by
      calc (high.card : ℝ) * R = ∑ _j ∈ high, R := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ high, a j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j ∈ high, s j := Finset.sum_le_sum fun j _ => ha_le_s j
        _ ≤ ∑ j : Fin M, s j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hs_nonneg j
        _ = M := hs_sum
    rw [div_le_div_iff₀ hM_pos hR]; linarith
  have hcross_card : cross.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hne
    have hstep : ∀ x y : Fin M, x ∈ cross → y ∈ cross → x < y → False := by
      intro x y hx hy hxy
      simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hxlt : x.val + 1 < M := by omega
      have hlink := hba_link x hxlt
      have hy0 : y.val ≠ 0 := by omega
      have hmono : a ⟨x.val + 1, hxlt⟩ ≤ a y := by
        dsimp only [a]; simp only [Nat.succ_ne_zero, hy0, ↓reduceIte]
        exact hQ_mono ⟨by positivity, by rw [div_lt_one hM_pos]; exact_mod_cast hxlt⟩
          ⟨by positivity, by rw [div_lt_one hM_pos]; exact_mod_cast y.isLt⟩
          (by apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos); exact_mod_cast Nat.succ_le_of_lt hxy)
      linarith [hx.2, hy.1, hlink, hmono]
    rcases lt_or_gt_of_ne hne with h | h
    · exact hstep i j hi hj h
    · exact hstep j i hj hi h
  have hbig_card : (big.card : ℝ) ≤ R / δ := by
    rw [le_div_iff₀ hδ]
    let low := Finset.univ.filter fun j : Fin M => b j ≤ R
    have hsub_low : big ⊆ low := fun j hj => by
      simp only [big, low, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
    have hab_nonneg : ∀ j ∈ low, 0 ≤ b j - a j := fun j hj => by
      have hb := (Finset.mem_filter.mp hj).2
      linarith [ha_le_s j, hs_le_b j hb]
    have hsum_low : ∑ j ∈ low, (b j - a j) ≤ R := by
      by_cases hne : low.Nonempty
      · let jmax := low.max' hne
        have hjmax : jmax ∈ low := Finset.max'_mem low hne
        have hlt_max : ∀ j ∈ low, j ≤ jmax := fun j hj => Finset.le_max' low j hj
        have hrange_sub : low ⊆ Finset.univ.filter (fun j : Fin M => j.val ≤ jmax.val) :=
          fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt_max j hj
        have hjmax_lt : jmax.val + 1 < M := by
          have hb := (Finset.mem_filter.mp hjmax).2
          by_contra hge; have heq : jmax.val + 1 = M := by omega
          simp [b, heq] at hb; linarith
        have htel : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val ≤ jmax.val), (b j - a j) =
            b jmax - a ⟨0, hM⟩ := by
          let g : ℕ → ℝ := fun k => if hk : k < M then a ⟨k, hk⟩ else R + 1
          have heq_f : ∀ j ∈ Finset.univ.filter (fun j : Fin M => j.val ≤ jmax.val),
              b j - a j = g (j.val + 1) - g j.val := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hjl : j.val + 1 < M := by omega
            simp only [g, j.isLt, hjl, ↓reduceDIte, hba_link j hjl]
          rw [Finset.sum_congr rfl heq_f]
          have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val ≤ jmax.val),
              (g (j.val + 1) - g j.val) =
              ∑ k ∈ Finset.range (jmax.val + 1), (g (k + 1) - g k) := by
            refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              simp [Finset.mem_range]; omega
            · intro _ _ _ _ h; exact Fin.ext h
            · intro k hk; simp only [Finset.mem_range] at hk
              exact ⟨⟨k, by omega⟩, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
          rw [hsum_eq, Finset.sum_range_sub g (jmax.val + 1)]
          simp only [g, hjmax_lt, hM, ↓reduceDIte, hba_link jmax hjmax_lt]
        have hlow_mono : ∀ j ∈ Finset.univ.filter (fun j : Fin M => j.val ≤ jmax.val),
            0 ≤ b j - a j := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjl : j.val + 1 < M := by omega
          have hbj_le : b j ≤ b jmax := by
            dsimp only [b]; simp [ne_of_lt hjl, ne_of_lt hjmax_lt]
            exact hQ_mono ⟨by positivity, by rw [div_lt_one hM_pos]; exact_mod_cast hjl⟩
              ⟨by positivity, by rw [div_lt_one hM_pos]; exact_mod_cast hjmax_lt⟩
              (by apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos); exact_mod_cast Nat.succ_le_succ hj)
          have hb_le_R : b j ≤ R := hbj_le.trans (Finset.mem_filter.mp hjmax).2
          linarith [ha_le_s j, hs_le_b j hb_le_R]
        calc ∑ j ∈ low, (b j - a j)
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val ≤ jmax.val), (b j - a j) :=
              Finset.sum_le_sum_of_subset_of_nonneg hrange_sub fun j hj _ => hlow_mono j hj
          _ = b jmax - a ⟨0, hM⟩ := htel
          _ = b jmax := by simp [a]
          _ ≤ R := (Finset.mem_filter.mp hjmax).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact le_of_lt hR
    calc (big.card : ℝ) * δ = ∑ _j ∈ big, δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ big, (b j - a j) := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.2
      _ ≤ ∑ j ∈ low, (b j - a j) := Finset.sum_le_sum_of_subset_of_nonneg hsub_low fun j hj _ => hab_nonneg j hj
      _ ≤ R := hsum_low
  calc |(∑ j : Fin M, f (s j)) / M - cueGapAverage d f|
      ≤ (∑ j : Fin M, |f (s j) - (M : ℝ) * ∫ u in I j, f (Q u)|) / M := herr_sum
    _ ≤ (∑ j : Fin M, ((if j ∈ small then η else 0) +
          (if j ∈ high then 2 * ‖f‖ else 0) +
          (if j ∈ cross then 2 * ‖f‖ else 0) +
          (if j ∈ big then 2 * ‖f‖ else 0))) / M :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hcover j) (le_of_lt hM_pos)
    _ = ((small.card : ℝ) * η + (high.card : ℝ) * (2 * ‖f‖) +
          (cross.card : ℝ) * (2 * ‖f‖) + (big.card : ℝ) * (2 * ‖f‖)) / M := by
        simp [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_univ, nsmul_eq_mul]
    _ = (small.card : ℝ) / M * η + 2 * ‖f‖ * ((high.card : ℝ) / M + (cross.card : ℝ) / M + (big.card : ℝ) / M) := by
        ring
    _ ≤ 1 * η + 2 * ‖f‖ * (1 / R + 1 / (M : ℝ) + R / (δ * (M : ℝ))) := by
        have h1 : (small.card : ℝ) / M ≤ 1 := by
          rw [div_le_one hM_pos]
          exact_mod_cast (Finset.card_le_univ small).trans_eq (Fintype.card_fin M)
        have h2 : (cross.card : ℝ) / M ≤ 1 / M :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcross_card) (le_of_lt hM_pos)
        have h3 : (big.card : ℝ) / M ≤ R / (δ * M) := by
          rw [← div_div]
          exact div_le_div_of_nonneg_right hbig_card (le_of_lt hM_pos)
        exact add_le_add (mul_le_mul_of_nonneg_right h1 hη)
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hhigh_card h2) h3) (by positivity))
    _ = η + 2 * ‖f‖ * (1 / R + 1 / (M : ℝ) + R / (δ * (M : ℝ))) := by ring

end

end PC004440Cue

namespace PC004440Maj

open scoped Matrix

noncomputable section

lemma eq_zero_of_eq_neg_c {z : ℂ} (h : z = -z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma eq_zero_of_neg_eq_c {z : ℂ} (h : -z = z) : z = 0 := eq_zero_of_eq_neg_c h.symm

lemma list_eq_of_perm_of_sorted {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h₁ h₂

lemma card_symmDiff_add_two_mul_card_inter {α : Type*} [DecidableEq α] (S T : Finset α) :
    (symmDiff S T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have hd : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := rfl
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at h2
  rw [hsd, Finset.card_union_of_disjoint hd]
  omega

open PC004440
abbrev FullMatrix (m : ℕ) := Matrix (SpinConfig m) (SpinConfig m) ℂ

def spinParity {m : ℕ} (x : SpinConfig m) : Bool :=
  decide ((∑ i : Fin m, if x i then (1 : ℕ) else 0) % 2 = 1)

def parityOp (m : ℕ) : FullMatrix m :=
  Matrix.diagonal fun x => if spinParity x then (-1 : ℂ) else 1

def pauliX : Matrix Bool Bool ℂ := fun a b => if a != b then 1 else 0
def pauliY : Matrix Bool Bool ℂ := fun a b =>
  match a, b with
  | false, true => -Complex.I
  | true, false => Complex.I
  | _, _ => 0
def pauliZ : Matrix Bool Bool ℂ := fun a b => if a = b then (if a then -1 else 1) else 0

lemma pauliX_herm : pauliX.IsHermitian := by
  ext a b; cases a <;> cases b <;> simp [pauliX, Matrix.conjTranspose_apply]

lemma pauliY_herm : pauliY.IsHermitian := by
  ext a b; cases a <;> cases b <;> simp [pauliY, Matrix.conjTranspose_apply]

lemma pauliZ_herm : pauliZ.IsHermitian := by
  ext a b; cases a <;> cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]

lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply, Fintype.sum_bool]

lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliY, Matrix.mul_apply, Fintype.sum_bool]

lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliZ, Matrix.mul_apply, Fintype.sum_bool]

lemma pauliX_mul_Y : pauliX * pauliY = Complex.I • pauliZ := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]

lemma pauliY_mul_X : pauliY * pauliX = -(Complex.I • pauliZ) := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]

lemma pauliY_mul_Z : pauliY * pauliZ = Complex.I • pauliX := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]

lemma pauliZ_mul_Y : pauliZ * pauliY = -(Complex.I • pauliX) := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]

lemma pauliZ_mul_X : pauliZ * pauliX = Complex.I • pauliY := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]

lemma pauliX_mul_Z : pauliX * pauliZ = -(Complex.I • pauliY) := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]

def singleSiteOp {m : ℕ} (j : Fin m) (M : Matrix Bool Bool ℂ) : FullMatrix m :=
  fun x y => if ∀ i : Fin m, i ≠ j → x i = y i then M (x j) (y j) else 0

lemma singleSiteOp_one {m : ℕ} (j : Fin m) : singleSiteOp j (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  simp only [singleSiteOp, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    by_cases h1 : ∀ i : Fin m, i ≠ j → x i = y i
    · rw [if_pos h1]
      by_cases h2 : x j = y j
      · exfalso; apply hxy; funext i; by_cases hi : i = j
        · subst hi; exact h2
        · exact h1 i hi
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma singleSiteOp_conjTranspose {m : ℕ} (j : Fin m) (M : Matrix Bool Bool ℂ) :
    (singleSiteOp j M)ᴴ = singleSiteOp j Mᴴ := by
  ext x y
  simp only [singleSiteOp, Matrix.conjTranspose_apply]
  by_cases h : ∀ i : Fin m, i ≠ j → x i = y i
  · have h' : ∀ i : Fin m, i ≠ j → y i = x i := fun i hi => (h i hi).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ i : Fin m, i ≠ j → y i = x i := fun hc => h fun i hi => (hc i hi).symm
    rw [if_neg h', if_neg h, star_zero]

lemma singleSiteOp_smul {m : ℕ} (j : Fin m) (c : ℂ) (M : Matrix Bool Bool ℂ) :
    singleSiteOp j (c • M) = c • singleSiteOp j M := by
  ext x y; simp only [singleSiteOp, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma singleSiteOp_neg {m : ℕ} (j : Fin m) (M : Matrix Bool Bool ℂ) :
    singleSiteOp j (-M) = -singleSiteOp j M := by
  ext x y; simp only [singleSiteOp, Matrix.neg_apply]; split_ifs <;> simp

lemma singleSiteOp_mul {m : ℕ} (j : Fin m) (M N : Matrix Bool Bool ℂ) :
    singleSiteOp j M * singleSiteOp j N = singleSiteOp j (M * N) := by
  ext x y
  simp only [Matrix.mul_apply, singleSiteOp]
  by_cases h : ∀ i : Fin m, i ≠ j → x i = y i
  · rw [if_pos h]
    have hsum : ∑ z : SpinConfig m,
        (if ∀ i, i ≠ j → x i = z i then M (x j) (z j) else 0) *
        (if ∀ i, i ≠ j → z i = y i then N (z j) (y j) else 0) =
        ∑ b : Bool, M (x j) b * N b (y j) := by
      refine (Finset.sum_subset (s₁ := {Function.update x j false, Function.update x j true})
        (Finset.subset_univ _) ?_).symm.trans ?_
      · intro z _ hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have hne : ¬ ∀ i, i ≠ j → x i = z i := fun hall => by
          cases hb : z j
          · apply hz.1; funext i; by_cases hi : i = j
            · subst hi; simp [hb]
            · simp [hi, hall i hi]
          · apply hz.2; funext i; by_cases hi : i = j
            · subst hi; simp [hb]
            · simp [hi, hall i hi]
        rw [if_neg hne, zero_mul]
      · have hne_upd : Function.update x j false ≠ Function.update x j true := fun heq => by
          have := congrFun heq j; simp at this
        rw [Finset.sum_pair hne_upd, Fintype.sum_bool]
        have hf1 : ∀ i, i ≠ j → x i = Function.update x j false i := fun i hi => (Function.update_of_ne hi false x).symm
        have hf2 : ∀ i, i ≠ j → Function.update x j false i = y i := fun i hi => (Function.update_of_ne hi false x).trans (h i hi)
        have ht1 : ∀ i, i ≠ j → x i = Function.update x j true i := fun i hi => (Function.update_of_ne hi true x).symm
        have ht2 : ∀ i, i ≠ j → Function.update x j true i = y i := fun i hi => (Function.update_of_ne hi true x).trans (h i hi)
        rw [if_pos hf1, if_pos hf2, if_pos ht1, if_pos ht2,
          Function.update_self, Function.update_self]; ring
    exact hsum
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ i, i ≠ j → x i = z i
    · have h2 : ¬ ∀ i, i ≠ j → z i = y i := fun h2 => h fun i hi => (h1 i hi).trans (h2 i hi)
      simp [h2]
    · simp [h1]

lemma singleSiteOp_comm {m : ℕ} {i j : Fin m} (hij : i ≠ j) (M N : Matrix Bool Bool ℂ) :
    singleSiteOp i M * singleSiteOp j N = singleSiteOp j N * singleSiteOp i M := by
  ext x y
  simp only [Matrix.mul_apply, singleSiteOp]
  have hL : ∑ z : SpinConfig m,
      (if ∀ k, k ≠ i → x k = z k then M (x i) (z i) else 0) *
      (if ∀ k, k ≠ j → z k = y k then N (z j) (y j) else 0) =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then M (x i) (y i) * N (x j) (y j) else 0 := by
    let z₀ := Function.update x i (y i)
    rw [Finset.sum_eq_single z₀]
    · by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
      · have h1 : ∀ k, k ≠ i → x k = z₀ k := fun k hk => (Function.update_of_ne hk (y i) x).symm
        have h2 : ∀ k, k ≠ j → z₀ k = y k := fun k hk => by
          by_cases hki : k = i
          · subst hki; exact Function.update_self k (y k) x
          · exact (Function.update_of_ne hki (y i) x).trans (h k hki hk)
        have hzi : z₀ i = y i := Function.update_self i (y i) x
        have hzj : z₀ j = x j := Function.update_of_ne hij.symm (y i) x
        rw [if_pos h1, if_pos h2, if_pos h, hzi, hzj]
      · simp only [h, ↓reduceIte]
        have h2 : ¬ ∀ k, k ≠ j → z₀ k = y k := fun hc => h fun k hki hkj => by
          have := hc k hkj; simp only [z₀, Function.update_of_ne hki] at this; exact this
        simp only [h2, ↓reduceIte, mul_zero]
    · intro z _ hne
      by_cases h1 : ∀ k, k ≠ i → x k = z k
      · have h2 : ¬ ∀ k, k ≠ j → z k = y k := fun hc => hne <| by
          funext k; by_cases hki : k = i
          · rw [hki]; exact (hc i hij).trans (Function.update_self i (y i) x).symm
          · exact (h1 k hki).symm.trans (Function.update_of_ne hki (y i) x).symm
        simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ z₀) h
  have hR : ∑ z : SpinConfig m,
      (if ∀ k, k ≠ j → x k = z k then N (x j) (z j) else 0) *
      (if ∀ k, k ≠ i → z k = y k then M (z i) (y i) else 0) =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then M (x i) (y i) * N (x j) (y j) else 0 := by
    let z₀ := Function.update x j (y j)
    rw [Finset.sum_eq_single z₀]
    · by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
      · have h1 : ∀ k, k ≠ j → x k = z₀ k := fun k hk => (Function.update_of_ne hk (y j) x).symm
        have h2 : ∀ k, k ≠ i → z₀ k = y k := fun k hk => by
          by_cases hkj : k = j
          · subst hkj; exact Function.update_self k (y k) x
          · exact (Function.update_of_ne hkj (y j) x).trans (h k hk hkj)
        have hzj : z₀ j = y j := Function.update_self j (y j) x
        have hzi : z₀ i = x i := Function.update_of_ne hij (y j) x
        rw [if_pos h1, if_pos h2, if_pos h, hzi, hzj]; ring
      · simp only [h, ↓reduceIte]
        have h2 : ¬ ∀ k, k ≠ i → z₀ k = y k := fun hc => h fun k hki hkj => by
          have := hc k hki; simp only [z₀, Function.update_of_ne hkj] at this; exact this
        simp only [h2, ↓reduceIte, mul_zero]
    · intro z _ hne
      by_cases h1 : ∀ k, k ≠ j → x k = z k
      · have h2 : ¬ ∀ k, k ≠ i → z k = y k := fun hc => hne <| by
          funext k; by_cases hkj : k = j
          · rw [hkj]; exact (hc j hij.symm).trans (Function.update_self j (y j) x).symm
          · exact (h1 k hkj).symm.trans (Function.update_of_ne hkj (y j) x).symm
        simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ z₀) h
  rw [hL, hR]

def zPrefix {m : ℕ} (j : Fin m) : FullMatrix m :=
  Matrix.diagonal fun x =>
    (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < j), if x i then (1 : ℕ) else 0)

lemma zPrefix_herm {m : ℕ} (j : Fin m) : (zPrefix j).IsHermitian := by
  ext x y
  simp only [zPrefix, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

lemma zPrefix_sq {m : ℕ} (j : Fin m) : zPrefix j * zPrefix j = 1 := by
  ext x y
  simp only [zPrefix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · rw [← pow_add, ← two_mul, pow_mul]; norm_num
  · rfl

lemma zPrefix_comm_zPrefix {m : ℕ} (i j : Fin m) :
    zPrefix i * zPrefix j = zPrefix j * zPrefix i := by
  ext x y
  simp only [zPrefix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> ring

lemma zPrefix_comm_single {m : ℕ} {j k : Fin m} (hjk : j ≤ k) (M : Matrix Bool Bool ℂ) :
    zPrefix j * singleSiteOp k M = singleSiteOp k M * zPrefix j := by
  ext x y
  simp only [zPrefix, singleSiteOp, Matrix.diagonal_mul, Matrix.mul_diagonal]
  split_ifs with h
  · have hsum : (∑ i ∈ Finset.univ.filter (· < j), if x i then (1 : ℕ) else 0) =
        ∑ i ∈ Finset.univ.filter (· < j), if y i then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [h i (ne_of_lt (lt_of_lt_of_le hi hjk))]
    rw [hsum]; ring
  · simp

lemma neg_one_pow_flip_sum {m : ℕ} {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S)
    {x y : SpinConfig m} (hxy : ∀ k, k ≠ i → x k = y k) (hne : x i ≠ y i) :
    (-1 : ℂ) ^ (∑ k ∈ S, if x k then (1 : ℕ) else 0) =
      -((-1 : ℂ) ^ (∑ k ∈ S, if y k then (1 : ℕ) else 0)) := by
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  have hrest : (∑ k ∈ S.erase i, if x k then (1 : ℕ) else 0) =
      ∑ k ∈ S.erase i, if y k then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxy k (Finset.ne_of_mem_erase hk)]
  rw [hrest]
  cases hx : x i <;> cases hy : y i
  · exact absurd (hx.trans hy.symm) hne
  · simp [pow_add]
  · simp [pow_add]
  · exact absurd (hx.trans hy.symm) hne

lemma zPrefix_anticomm_single_offdiag {m : ℕ} {i j : Fin m} (hij : i < j)
    (M : Matrix Bool Bool ℂ) (hoff : ∀ b, M b b = 0) :
    zPrefix j * singleSiteOp i M = -(singleSiteOp i M * zPrefix j) := by
  ext x y
  simp only [zPrefix, singleSiteOp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  split_ifs with h
  · by_cases hxy : x i = y i
    · simp [hxy, hoff]
    · have hsign := neg_one_pow_flip_sum (S := Finset.univ.filter (· < j))
        (by simp [hij]) h hxy
      rw [hsign]; ring
  · simp

lemma zPrefix_mul_succ_eq_Z {m : ℕ} (j : Fin m) (hj : j.val + 1 < m) :
    zPrefix j * zPrefix ⟨j.val + 1, hj⟩ = singleSiteOp j pauliZ := by
  ext x y
  simp only [zPrefix, singleSiteOp, pauliZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    have hall : ∀ i : Fin m, i ≠ j → x i = x i := fun _ _ => rfl
    simp only [↓reduceIte, hall]
    have hsplit : Finset.univ.filter (· < (⟨j.val + 1, hj⟩ : Fin m)) =
        insert j (Finset.univ.filter (· < j)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff]; omega
    have hnotin : j ∉ Finset.univ.filter (· < j) := by simp
    rw [hsplit, Finset.sum_insert hnotin, ← pow_add]
    have heq : (∑ i ∈ Finset.univ.filter (· < j), if x i then (1 : ℕ) else 0) +
        ((if x j then 1 else 0) + ∑ i ∈ Finset.univ.filter (· < j), if x i then 1 else 0) =
        2 * (∑ i ∈ Finset.univ.filter (· < j), if x i then 1 else 0) +
        (if x j then 1 else 0) := by omega
    rw [heq, pow_add, pow_mul]; cases x j <;> norm_num
  · simp only [hxy, ↓reduceIte]
    by_cases h1 : ∀ i : Fin m, i ≠ j → x i = y i
    · rw [if_pos h1]
      by_cases h2 : x j = y j
      · exfalso; apply hxy; funext i; by_cases hi : i = j
        · subst hi; exact h2
        · exact h1 i hi
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma zPrefix_zero {m : ℕ} (h0 : 0 < m) : zPrefix (⟨0, h0⟩ : Fin m) = 1 := by
  ext x y
  simp only [zPrefix, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · have : Finset.univ.filter (· < (⟨0, h0⟩ : Fin m)) = ∅ := by
      ext i; simp [Fin.lt_def]
    simp [this]
  · rfl

lemma zPrefix_mul_succ_Z_mul_eq {m : ℕ} (j : Fin m) (hj : j.val + 1 < m) :
    zPrefix ⟨j.val + 1, hj⟩ = zPrefix j * singleSiteOp j pauliZ := by
  rw [← zPrefix_mul_succ_eq_Z j hj, ← mul_assoc, zPrefix_sq, one_mul]

def jwSite {m : ℕ} (a : Fin (2 * m)) : Fin m :=
  ⟨a.val / 2, by omega⟩

def jw {m : ℕ} (a : Fin (2 * m)) : FullMatrix m :=
  zPrefix (jwSite a) * singleSiteOp (jwSite a) (if a.val % 2 = 0 then pauliX else pauliY)

lemma jw_herm {m : ℕ} (a : Fin (2 * m)) : (jw a).IsHermitian := by
  unfold jw
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, singleSiteOp_conjTranspose,
    (zPrefix_herm _).eq, zPrefix_comm_single le_rfl]
  split_ifs
  · rw [pauliX_herm.eq]
  · rw [pauliY_herm.eq]

lemma jw_sq {m : ℕ} (a : Fin (2 * m)) : jw a * jw a = 1 := by
  unfold jw
  calc
    (zPrefix (jwSite a) * singleSiteOp (jwSite a) _) *
      (zPrefix (jwSite a) * singleSiteOp (jwSite a) _)
      = (zPrefix (jwSite a) * zPrefix (jwSite a)) *
        (singleSiteOp (jwSite a) _ * singleSiteOp (jwSite a) _) := by
          rw [mul_assoc, ← mul_assoc (singleSiteOp _ _), ← zPrefix_comm_single le_rfl,
            mul_assoc (zPrefix _), ← mul_assoc]
    _ = 1 := by
          rw [zPrefix_sq, one_mul, singleSiteOp_mul]
          split_ifs
          · rw [pauliX_sq, singleSiteOp_one]
          · rw [pauliY_sq, singleSiteOp_one]

lemma jw_anticomm {m : ℕ} {a b : Fin (2 * m)} (hab : a ≠ b) :
    jw a * jw b = -(jw b * jw a) := by
  have aux : ∀ {x y : Fin (2 * m)}, x.val < y.val → jw x * jw y = -(jw y * jw x) := by
    intro x y hxy
    unfold jw
    by_cases hsite : jwSite x = jwSite y
    · have hmodx : x.val % 2 = 0 := by unfold jwSite at hsite; simp only [Fin.ext_iff] at hsite; omega
      have hmody : y.val % 2 ≠ 0 := by unfold jwSite at hsite; simp only [Fin.ext_iff] at hsite; omega
      simp only [hsite, hmodx, hmody, ↓reduceIte]
      calc
        (zPrefix (jwSite y) * singleSiteOp (jwSite y) pauliX) *
          (zPrefix (jwSite y) * singleSiteOp (jwSite y) pauliY)
          = (zPrefix (jwSite y) * zPrefix (jwSite y)) *
            singleSiteOp (jwSite y) (pauliX * pauliY) := by
              rw [mul_assoc, ← mul_assoc (singleSiteOp _ _), ← zPrefix_comm_single le_rfl,
                mul_assoc, singleSiteOp_mul, ← mul_assoc]
        _ = singleSiteOp (jwSite y) (-(pauliY * pauliX)) := by
              rw [zPrefix_sq, one_mul, pauliX_mul_Y, pauliY_mul_X, neg_neg]
        _ = -((zPrefix (jwSite y) * singleSiteOp (jwSite y) pauliY) *
              (zPrefix (jwSite y) * singleSiteOp (jwSite y) pauliX)) := by
              rw [singleSiteOp_neg, mul_assoc, ← mul_assoc (singleSiteOp _ _),
                ← zPrefix_comm_single le_rfl, mul_assoc, singleSiteOp_mul, ← mul_assoc,
                zPrefix_sq, one_mul]
    · have hlt : jwSite x < jwSite y := by
        have hne : x.val / 2 ≠ y.val / 2 := fun he => hsite (Fin.ext he)
        unfold jwSite; simp only [Fin.lt_def] at hxy ⊢; omega
      have hoff : ∀ b, (if x.val % 2 = 0 then pauliX else pauliY) b b = 0 := fun b => by
        split_ifs <;> cases b <;> simp [pauliX, pauliY]
      let Mx : Matrix Bool Bool ℂ := if x.val % 2 = 0 then pauliX else pauliY
      let My : Matrix Bool Bool ℂ := if y.val % 2 = 0 then pauliX else pauliY
      have hcomm1 : zPrefix (jwSite x) * zPrefix (jwSite y) = zPrefix (jwSite y) * zPrefix (jwSite x) :=
        zPrefix_comm_zPrefix _ _
      have hcomm2 : zPrefix (jwSite x) * singleSiteOp (jwSite y) My =
          singleSiteOp (jwSite y) My * zPrefix (jwSite x) :=
        zPrefix_comm_single (le_of_lt hlt) My
      have hcomm3 : singleSiteOp (jwSite x) Mx * singleSiteOp (jwSite y) My =
          singleSiteOp (jwSite y) My * singleSiteOp (jwSite x) Mx :=
        singleSiteOp_comm (ne_of_lt hlt) Mx My
      have hanti : singleSiteOp (jwSite x) Mx * zPrefix (jwSite y) =
          -(zPrefix (jwSite y) * singleSiteOp (jwSite x) Mx) := by
        rw [zPrefix_anticomm_single_offdiag hlt Mx hoff, neg_neg]
      calc
        (zPrefix (jwSite x) * singleSiteOp (jwSite x) Mx) *
          (zPrefix (jwSite y) * singleSiteOp (jwSite y) My)
          = zPrefix (jwSite x) * (singleSiteOp (jwSite x) Mx * zPrefix (jwSite y)) *
            singleSiteOp (jwSite y) My := by simp only [mul_assoc]
        _ = -(zPrefix (jwSite x) * zPrefix (jwSite y) * singleSiteOp (jwSite x) Mx *
            singleSiteOp (jwSite y) My) := by rw [hanti]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -(zPrefix (jwSite y) * zPrefix (jwSite x) * singleSiteOp (jwSite y) My *
            singleSiteOp (jwSite x) Mx) := by
              rw [hcomm1, mul_assoc (zPrefix (jwSite y) * zPrefix (jwSite x)), hcomm3, ← mul_assoc]
        _ = -((zPrefix (jwSite y) * singleSiteOp (jwSite y) My) *
            (zPrefix (jwSite x) * singleSiteOp (jwSite x) Mx)) := by
              rw [mul_assoc (zPrefix (jwSite y)), hcomm2]; simp only [mul_assoc]
  rcases lt_or_gt_of_ne hab with h | h
  · exact aux h
  · rw [aux h, neg_neg]

lemma jw_mul_parityOp {m : ℕ} (a : Fin (2 * m)) :
    jw a * parityOp m = -(parityOp m * jw a) := by
  ext x y
  unfold jw
  have hdiag : zPrefix (jwSite a) * parityOp m = parityOp m * zPrefix (jwSite a) := by
    ext u v; simp only [zPrefix, parityOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> ring
  let M : Matrix Bool Bool ℂ := if a.val % 2 = 0 then pauliX else pauliY
  have hanti : singleSiteOp (jwSite a) M * parityOp m =
      -(parityOp m * singleSiteOp (jwSite a) M) := by
    ext u v
    simp only [parityOp, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
    dsimp only [singleSiteOp]
    by_cases h : ∀ i : Fin m, i ≠ jwSite a → u i = v i
    · rw [if_pos h]
      by_cases huv : u (jwSite a) = v (jwSite a)
      · have hoff : M (u (jwSite a)) (v (jwSite a)) = 0 := by
          rw [huv]; dsimp only [M]; split_ifs <;> cases v (jwSite a) <;> simp [pauliX, pauliY]
        simp [hoff]
      · have hpar : spinParity u ≠ spinParity v := by
          have := neg_one_pow_flip_sum (S := Finset.univ) (Finset.mem_univ (jwSite a)) h huv
          intro heq
          unfold spinParity at heq
          have hmod : (∑ k : Fin m, if u k then (1 : ℕ) else 0) % 2 =
              (∑ k : Fin m, if v k then (1 : ℕ) else 0) % 2 := by
            by_cases h1 : (∑ k : Fin m, if u k then (1 : ℕ) else 0) % 2 = 1 <;>
            by_cases h2 : (∑ k : Fin m, if v k then (1 : ℕ) else 0) % 2 = 1
            · rw [h1, h2]
            · simp only [h1, h2, decide_true, decide_false] at heq; exact absurd heq (by decide)
            · simp only [h1, h2, decide_true, decide_false] at heq; exact absurd heq (by decide)
            · omega
          have heqpow : (-1 : ℂ) ^ (∑ k : Fin m, if u k then (1 : ℕ) else 0) =
              (-1 : ℂ) ^ (∑ k : Fin m, if v k then (1 : ℕ) else 0) := by
            rw [← Nat.div_add_mod (∑ k : Fin m, if u k then 1 else 0) 2,
              ← Nat.div_add_mod (∑ k : Fin m, if v k then 1 else 0) 2,
              hmod, pow_add, pow_add, pow_mul, pow_mul]; norm_num
          rw [heqpow] at this; exact absurd (eq_zero_of_eq_neg_c this) (pow_ne_zero _ (by norm_num))
        cases hpu : spinParity u <;> cases hpv : spinParity v
        · exact absurd (hpu.trans hpv.symm) hpar
        · simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · exact absurd (hpu.trans hpv.symm) hpar
    · rw [if_neg h]; ring
  have hres : zPrefix (jwSite a) * singleSiteOp (jwSite a) M * parityOp m =
      -(parityOp m * (zPrefix (jwSite a) * singleSiteOp (jwSite a) M)) := by
    calc zPrefix (jwSite a) * singleSiteOp (jwSite a) M * parityOp m
        = zPrefix (jwSite a) * (singleSiteOp (jwSite a) M * parityOp m) := by rw [mul_assoc]
      _ = -(zPrefix (jwSite a) * parityOp m * singleSiteOp (jwSite a) M) := by
            rw [hanti, mul_neg, ← mul_assoc]
      _ = -(parityOp m * (zPrefix (jwSite a) * singleSiteOp (jwSite a) M)) := by
            rw [hdiag, mul_assoc]
  exact congrFun (congrFun hres x) y

lemma jw_pair_Z {m : ℕ} (j : Fin m) :
    jw ⟨2 * j.val, by omega⟩ * jw ⟨2 * j.val + 1, by omega⟩ = Complex.I • singleSiteOp j pauliZ := by
  have hsite1 : jwSite (⟨2 * j.val, by omega⟩ : Fin (2 * m)) = j := by
    ext; simp [jwSite]
  have hsite2 : jwSite (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = j := by
    ext; simp [jwSite]; omega
  have hm1 : (2 * j.val) % 2 = 0 := by omega
  have hm2 : (2 * j.val + 1) % 2 ≠ 0 := by omega
  unfold jw
  simp only [hsite1, hsite2, hm1, hm2, ↓reduceIte]
  rw [mul_assoc, ← mul_assoc (singleSiteOp _ _), ← zPrefix_comm_single le_rfl,
    mul_assoc, singleSiteOp_mul, ← mul_assoc, zPrefix_sq, one_mul, pauliX_mul_Y, singleSiteOp_smul]

lemma jw_pair_XX {m : ℕ} (j : Fin m) (hj : j.val + 1 < m) :
    jw ⟨2 * j.val + 1, by omega⟩ * jw ⟨2 * j.val + 2, by omega⟩ =
      Complex.I • (singleSiteOp j pauliX * singleSiteOp ⟨j.val + 1, hj⟩ pauliX) := by
  have hsite1 : jwSite (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = j := by
    ext; simp [jwSite]; omega
  have hsite2 : jwSite (⟨2 * j.val + 2, by omega⟩ : Fin (2 * m)) = ⟨j.val + 1, hj⟩ := by
    ext; simp [jwSite]
  have hm1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
  have hm2 : (2 * j.val + 2) % 2 = 0 := by omega
  unfold jw
  simp only [hsite1, hsite2, hm1, hm2, ↓reduceIte]
  rw [zPrefix_mul_succ_Z_mul_eq j hj]
  have hcomm : singleSiteOp j pauliY * zPrefix j = zPrefix j * singleSiteOp j pauliY :=
    (zPrefix_comm_single le_rfl _).symm
  calc
    zPrefix j * singleSiteOp j pauliY *
      (zPrefix j * singleSiteOp j pauliZ * singleSiteOp ⟨j.val + 1, hj⟩ pauliX)
      = (zPrefix j * (singleSiteOp j pauliY * zPrefix j) * singleSiteOp j pauliZ) *
        singleSiteOp ⟨j.val + 1, hj⟩ pauliX := by simp only [mul_assoc]
    _ = ((zPrefix j * zPrefix j) * (singleSiteOp j pauliY * singleSiteOp j pauliZ)) *
        singleSiteOp ⟨j.val + 1, hj⟩ pauliX := by rw [hcomm]; simp only [mul_assoc]
    _ = Complex.I • (singleSiteOp j pauliX * singleSiteOp ⟨j.val + 1, hj⟩ pauliX) := by
          rw [zPrefix_sq, one_mul, singleSiteOp_mul, pauliY_mul_Z, singleSiteOp_smul, smul_mul_assoc]

lemma jw_quad_ZZ {m : ℕ} (hm : 2 ≤ m) :
    jw (⟨0, by omega⟩ : Fin (2 * m)) * jw ⟨1, by omega⟩ * jw ⟨2, by omega⟩ * jw ⟨3, by omega⟩ =
      -(singleSiteOp (⟨0, by omega⟩ : Fin m) pauliZ * singleSiteOp (⟨1, by omega⟩ : Fin m) pauliZ) := by
  have h1 : jw (⟨0, by omega⟩ : Fin (2 * m)) * jw ⟨1, by omega⟩ =
      Complex.I • singleSiteOp (⟨0, by omega⟩ : Fin m) pauliZ :=
    jw_pair_Z (⟨0, by omega⟩ : Fin m)
  have h2 : jw (⟨2, by omega⟩ : Fin (2 * m)) * jw ⟨3, by omega⟩ =
      Complex.I • singleSiteOp (⟨1, by omega⟩ : Fin m) pauliZ :=
    jw_pair_Z (⟨1, by omega⟩ : Fin m)
  calc
    jw (⟨0, by omega⟩ : Fin (2 * m)) * jw ⟨1, by omega⟩ * jw ⟨2, by omega⟩ * jw ⟨3, by omega⟩
      = (jw ⟨0, by omega⟩ * jw ⟨1, by omega⟩) * (jw ⟨2, by omega⟩ * jw ⟨3, by omega⟩) := by
          simp only [mul_assoc]
    _ = (Complex.I • singleSiteOp (⟨0, by omega⟩ : Fin m) pauliZ) *
        (Complex.I • singleSiteOp (⟨1, by omega⟩ : Fin m) pauliZ) := by rw [h1, h2]
    _ = -(singleSiteOp (⟨0, by omega⟩ : Fin m) pauliZ * singleSiteOp (⟨1, by omega⟩ : Fin m) pauliZ) := by
          rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]

def majListProd {m : ℕ} (L : List (Fin (2 * m))) : FullMatrix m :=
  (L.map jw).prod

lemma majListProd_single_mul_comm {m : ℕ} (a : Fin (2 * m)) (L : List (Fin (2 * m)))
    (hnd : L.Nodup) :
    jw a * majListProd L =
      ((-1 : ℂ) ^ (L.length - (if a ∈ L then 1 else 0))) • (majListProd L * jw a) := by
  induction L with
  | nil => simp [majListProd]
  | cons b bs ih =>
    simp only [List.nodup_cons] at hnd
    have hstep := ih hnd.2
    have hcons : majListProd (b :: bs) = jw b * majListProd bs := rfl
    rw [hcons]; simp only [List.length_cons, List.mem_cons]
    by_cases hab : a = b
    · subst hab
      simp only [true_or, ↓reduceIte, hnd.1, Nat.add_sub_cancel]
      calc
        jw a * (jw a * majListProd bs)
          = (jw a * jw a) * majListProd bs := by rw [← mul_assoc]
        _ = majListProd bs := by rw [jw_sq, one_mul]
        _ = ((-1 : ℂ) ^ bs.length) • (((-1 : ℂ) ^ bs.length) • majListProd bs) := by
              rw [smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
        _ = ((-1 : ℂ) ^ bs.length) • (jw a * (majListProd bs * jw a)) := by
              congr 1
              rw [← mul_assoc, hstep]; simp only [hnd.1, ↓reduceIte, Nat.sub_zero, smul_mul_assoc, mul_assoc, jw_sq, mul_one]
        _ = ((-1 : ℂ) ^ bs.length) • (jw a * majListProd bs * jw a) := by rw [← mul_assoc]
    · simp only [hab, false_or]
      calc
        jw a * (jw b * majListProd bs)
          = (jw a * jw b) * majListProd bs := by rw [← mul_assoc]
        _ = -(jw b * (jw a * majListProd bs)) := by rw [jw_anticomm hab, neg_mul, mul_assoc]
        _ = -(((-1 : ℂ) ^ (bs.length - if a ∈ bs then 1 else 0)) • (jw b * (majListProd bs * jw a))) := by
              rw [hstep, mul_smul_comm]
        _ = ((-1 : ℂ) ^ (bs.length + 1 - if a ∈ bs then 1 else 0)) • (jw b * majListProd bs * jw a) := by
              rw [← neg_smul, mul_assoc (jw b)]
              congr 1
              split_ifs with ha
              · have hpos : 1 ≤ bs.length := List.length_pos_of_mem ha
                have : bs.length + 1 - 1 = (bs.length - 1) + 1 := by omega
                rw [this, pow_succ]; ring
              · simp [pow_succ]

lemma majListProd_mul_comm_single {m : ℕ} (a : Fin (2 * m)) (L : List (Fin (2 * m)))
    (hnd : L.Nodup) :
    majListProd L * jw a =
      ((-1 : ℂ) ^ (L.length + if a ∈ L then 1 else 0)) • (jw a * majListProd L) := by
  rw [majListProd_single_mul_comm a L hnd, smul_smul, ← pow_add]
  have heven : Even ((L.length + if a ∈ L then 1 else 0) + (L.length - if a ∈ L then 1 else 0)) := by
    split_ifs with h
    · have := List.length_pos_of_mem h; exact ⟨L.length, by omega⟩
    · exact ⟨L.length, by omega⟩
  rw [heven.neg_one_pow, one_smul]

lemma majListProd_reverse {m : ℕ} (L : List (Fin (2 * m))) (hnd : L.Nodup) :
    majListProd L.reverse =
      ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • majListProd L := by
  induction L with
  | nil => simp [majListProd]
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    have hstep := ih hnd.2
    simp only [majListProd, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.length_cons]
    change majListProd as.reverse * jw a = _
    rw [hstep, smul_mul_assoc, majListProd_mul_comm_single a as hnd.2]
    simp only [hnd.1, ↓reduceIte, add_zero, smul_smul, ← pow_add]
    congr 2
    have htri : (as.length + 1) * as.length / 2 = as.length * (as.length - 1) / 2 + as.length := by
      cases hn : as.length with
      | zero => simp
      | succ k =>
        have : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [Nat.add_sub_cancel, this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    rw [Nat.add_sub_cancel, htri]

lemma majListProd_conjTranspose {m : ℕ} (L : List (Fin (2 * m))) :
    (majListProd L)ᴴ = majListProd L.reverse := by
  induction L with
  | nil => simp [majListProd]
  | cons a as ih =>
    simp only [majListProd, List.map_cons, List.prod_cons, Matrix.conjTranspose_mul,
      (jw_herm a).eq, List.reverse_cons, List.map_append, List.map_nil, List.prod_append,
      List.prod_nil, mul_one]
    exact congrArg (· * jw a) ih

lemma majListProd_sq {m : ℕ} (L : List (Fin (2 * m))) (hnd : L.Nodup) :
    majListProd L * majListProd L =
      ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • (1 : FullMatrix m) := by
  induction L with
  | nil => simp [majListProd]
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    simp only [majListProd, List.map_cons, List.prod_cons, List.length_cons]
    calc
      (jw a * majListProd as) * (jw a * majListProd as)
        = jw a * (majListProd as * jw a) * majListProd as := by simp only [mul_assoc]
      _ = ((-1 : ℂ) ^ as.length) • ((jw a * jw a) * (majListProd as * majListProd as)) := by
            rw [majListProd_mul_comm_single a as hnd.2]
            simp only [hnd.1, ↓reduceIte, add_zero, mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = ((-1 : ℂ) ^ ((as.length + 1) * as.length / 2)) • 1 := by
            rw [jw_sq, one_mul, ih hnd.2, smul_smul, ← pow_add]
            congr 2
            cases hn : as.length with
            | zero => simp
            | succ k =>
              have : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
              rw [Nat.add_sub_cancel, this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]; omega

lemma majListProd_mul_comm {m : ℕ} (L₁ L₂ : List (Fin (2 * m)))
    (h₁ : L₁.Nodup) (h₂ : L₂.Nodup) :
    majListProd L₁ * majListProd L₂ =
      ((-1 : ℂ) ^ (L₁.length * L₂.length + (L₁.filter (· ∈ L₂)).length)) •
        (majListProd L₂ * majListProd L₁) := by
  induction L₁ with
  | nil => simp [majListProd]
  | cons a as ih =>
    simp only [List.nodup_cons] at h₁
    simp only [majListProd, List.map_cons, List.prod_cons, List.length_cons, List.filter_cons]
    calc
      (jw a * majListProd as) * majListProd L₂
        = jw a * (majListProd as * majListProd L₂) := by rw [mul_assoc]
      _ = ((-1 : ℂ) ^ (as.length * L₂.length + (as.filter (· ∈ L₂)).length)) •
            ((jw a * majListProd L₂) * majListProd as) := by
            rw [ih h₁.2, mul_smul_comm, mul_assoc]
      _ = ((-1 : ℂ) ^ ((as.length * L₂.length + (as.filter (· ∈ L₂)).length) +
            (L₂.length + if a ∈ L₂ then 1 else 0))) •
            (majListProd L₂ * (jw a * majListProd as)) := by
            rw [majListProd_single_mul_comm a L₂ h₂, smul_mul_assoc, smul_smul, ← pow_add,
              mul_assoc]
            have heven_diff : ∀ x y : ℕ, x % 2 = y % 2 → (-1 : ℂ) ^ x = (-1 : ℂ) ^ y := by
              intro x y hxy
              rw [← Nat.div_add_mod x 2, ← Nat.div_add_mod y 2, hxy, pow_add, pow_add, pow_mul, pow_mul]; norm_num
            have hmod_eq : (as.length * L₂.length + (as.filter (· ∈ L₂)).length + (L₂.length - if a ∈ L₂ then 1 else 0)) % 2 =
                (as.length * L₂.length + (as.filter (· ∈ L₂)).length + (L₂.length + if a ∈ L₂ then 1 else 0)) % 2 := by
              split_ifs with h
              · have := List.length_pos_of_mem h; omega
              · omega
            exact congrArg (· • (majListProd L₂ * (jw a * majListProd as))) (heven_diff _ _ hmod_eq)
      _ = _ := by
            congr 2
            by_cases ha : a ∈ L₂
            · simp only [ha, decide_true, ↓reduceIte, List.length_cons]; ring
            · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]; ring

def majMon {m : ℕ} (S : Finset (Fin (2 * m))) : FullMatrix m :=
  majListProd (S.sort (· ≤ ·))

def majGamma {m : ℕ} (S : Finset (Fin (2 * m))) : FullMatrix m :=
  (Complex.I ^ (S.card / 2)) • majMon S

lemma even_half_mul_pred_parity (q : ℕ) :
    (-1 : ℂ) ^ ((2 * q) * (2 * q - 1) / 2) = (-1 : ℂ) ^ q := by
  cases q with
  | zero => simp
  | succ k =>
    have h1 : (2 * (k + 1)) * (2 * (k + 1) - 1) / 2 = (k + 1) * (2 * k + 1) := by
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub, show 2 * (k + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring]
      exact Nat.mul_div_right _ (by norm_num)
    rw [h1, show (k + 1) * (2 * k + 1) = 2 * ((k + 1) * k) + (k + 1) by ring, pow_add, pow_mul]
    norm_num

lemma majGamma_herm {m : ℕ} {S : Finset (Fin (2 * m))} (hS : Even S.card) :
    (majGamma S).IsHermitian := by
  rcases hS with ⟨q, hq⟩
  have hq' : S.card = 2 * q := by omega
  have hdiv : S.card / 2 = q := by omega
  unfold majGamma majMon
  rw [hdiv, Matrix.IsHermitian, Matrix.conjTranspose_smul, majListProd_conjTranspose,
    majListProd_reverse _ (S.sort_nodup _), Finset.length_sort, hq', even_half_mul_pred_parity]
  rw [smul_smul, star_pow, Complex.star_def, Complex.conj_I, neg_eq_neg_one_mul, mul_pow,
    show (-1 : ℂ) ^ q * Complex.I ^ q * (-1 : ℂ) ^ q = Complex.I ^ q * ((-1 : ℂ) ^ q * (-1 : ℂ) ^ q) by ring,
    ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma majGamma_sq {m : ℕ} {S : Finset (Fin (2 * m))} (hS : Even S.card) :
    majGamma S * majGamma S = 1 := by
  rcases hS with ⟨q, hq⟩
  have hq' : S.card = 2 * q := by omega
  have hdiv : S.card / 2 = q := by omega
  unfold majGamma majMon
  rw [hdiv, smul_mul_smul_comm, majListProd_sq _ (S.sort_nodup _), Finset.length_sort, hq',
    even_half_mul_pred_parity, smul_smul, ← pow_add, ← two_mul, pow_mul, Complex.I_sq,
    ← mul_pow]
  norm_num

lemma majGamma_skew {m : ℕ} {S : Finset (Fin (2 * m))} (hS : Even S.card) :
    (Complex.I • majGamma S)ᴴ = -(Complex.I • majGamma S) := by
  rw [Matrix.conjTranspose_smul, (majGamma_herm hS).eq, Complex.star_def, Complex.conj_I, neg_smul]

lemma jw_mul_majMon {m : ℕ} (a : Fin (2 * m)) (S : Finset (Fin (2 * m))) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ jw a * majMon S = (s : ℂ) • majMon (symmDiff {a} S) := by
  let L₁ := (S.filter (· < a)).sort (· ≤ ·)
  let L₂ := (S.filter (a < ·)).sort (· ≤ ·)
  have hsorted : S.sort (· ≤ ·) = L₁ ++ (if a ∈ S then [a] else []) ++ L₂ := by
    have hsplit_eq : (S.filter (· < a) ∪ (if a ∈ S then {a} else ∅) ∪ S.filter (a < ·)) = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      split_ifs with ha
      · simp only [Finset.mem_singleton]; constructor
        · rintro ((⟨hx, _⟩ | rfl) | ⟨hx, _⟩) <;> assumption
        · intro hx; rcases lt_trichotomy x a with h | rfl | h
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hx, h⟩
      · simp only [Finset.notMem_empty, or_false]; constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
        · intro hx; rcases lt_trichotomy x a with h | rfl | h
          · exact Or.inl ⟨hx, h⟩
          · exact absurd hx ha
          · exact Or.inr ⟨hx, h⟩
    refine list_eq_of_perm_of_sorted ?_ (S.pairwise_sort _) ?_
    · refine (List.perm_ext_iff_of_nodup (S.sort_nodup _) ?_).mpr ?_
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨Finset.sort_nodup _ _, by split_ifs <;> simp, ?_⟩, Finset.sort_nodup _ _, ?_⟩
        · intro x hx y hy; split_ifs at hy
          · simp only [List.mem_singleton] at hy; subst hy
            have := (Finset.mem_sort (· ≤ ·)).mp hx; exact ne_of_lt (Finset.mem_filter.mp this).2
          · simp at hy
        · intro x hx y hy
          have hy' := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hy)).2
          simp only [List.mem_append] at hx
          rcases hx with hx | hx
          · have hx' := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2
            exact ne_of_lt (lt_trans hx' hy')
          · split_ifs at hx
            · simp only [List.mem_singleton] at hx; subst hx; exact ne_of_lt hy'
            · simp at hx
      · intro x; rw [Finset.mem_sort, List.mem_append, List.mem_append]
        conv_lhs => rw [← hsplit_eq]
        simp only [L₁, L₂, Finset.mem_union, Finset.mem_sort, Finset.mem_filter]
        split_ifs with ha
        · simp only [Finset.mem_singleton, List.mem_singleton]
        · simp only [Finset.notMem_empty, List.not_mem_nil, or_false]
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨Finset.pairwise_sort _ _, by split_ifs <;> simp, ?_⟩, Finset.pairwise_sort _ _, ?_⟩
      · intro x hx y hy; split_ifs at hy
        · simp only [List.mem_singleton] at hy; subst hy
          exact le_of_lt (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2
        · simp at hy
      · intro x hx y hy
        have hy' := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hy)).2
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · exact le_of_lt (lt_trans (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2 hy')
        · split_ifs at hx
          · simp only [List.mem_singleton] at hx; subst hx; exact le_of_lt hy'
          · simp at hx
  have hsorted' : (symmDiff {a} S).sort (· ≤ ·) = L₁ ++ (if a ∈ S then [] else [a]) ++ L₂ := by
    have hsplit_eq : (S.filter (· < a) ∪ (if a ∈ S then ∅ else {a}) ∪ S.filter (a < ·)) = symmDiff {a} S := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
      split_ifs with ha
      · simp only [Finset.notMem_empty, or_false]; constructor
        · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩)
          · exact Or.inr ⟨hx, ne_of_lt hlt⟩
          · exact Or.inr ⟨hx, ne_of_gt hgt⟩
        · rintro (⟨rfl, hne⟩ | ⟨hx, hne⟩)
          · exact absurd ha hne
          · rcases lt_or_gt_of_ne hne with h | h
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩
      · simp only [Finset.mem_singleton]; constructor
        · rintro ((⟨hx, hlt⟩ | rfl) | ⟨hx, hgt⟩)
          · exact Or.inr ⟨hx, ne_of_lt hlt⟩
          · exact Or.inl ⟨rfl, ha⟩
          · exact Or.inr ⟨hx, ne_of_gt hgt⟩
        · rintro (⟨rfl, _⟩ | ⟨hx, hne⟩)
          · exact Or.inl (Or.inr rfl)
          · rcases lt_or_gt_of_ne hne with h | h
            · exact Or.inl (Or.inl ⟨hx, h⟩)
            · exact Or.inr ⟨hx, h⟩
    refine list_eq_of_perm_of_sorted ?_ (Finset.pairwise_sort _ _) ?_
    · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).mpr ?_
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨Finset.sort_nodup _ _, by split_ifs <;> simp, ?_⟩, Finset.sort_nodup _ _, ?_⟩
        · intro x hx y hy; split_ifs at hy
          · simp at hy
          · simp only [List.mem_singleton] at hy; subst hy
            exact ne_of_lt (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2
        · intro x hx y hy
          have hy' := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hy)).2
          simp only [List.mem_append] at hx
          rcases hx with hx | hx
          · exact ne_of_lt (lt_trans (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2 hy')
          · split_ifs at hx
            · simp at hx
            · simp only [List.mem_singleton] at hx; subst hx; exact ne_of_lt hy'
      · intro x; rw [Finset.mem_sort, List.mem_append, List.mem_append]
        conv_lhs => rw [← hsplit_eq]
        simp only [L₁, L₂, Finset.mem_union, Finset.mem_sort, Finset.mem_filter]
        split_ifs with ha
        · simp only [Finset.notMem_empty, List.not_mem_nil, or_false]
        · simp only [Finset.mem_singleton, List.mem_singleton]
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨Finset.pairwise_sort _ _, by split_ifs <;> simp, ?_⟩, Finset.pairwise_sort _ _, ?_⟩
      · intro x hx y hy; split_ifs at hy
        · simp at hy
        · simp only [List.mem_singleton] at hy; subst hy
          exact le_of_lt (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2
      · intro x hx y hy
        have hy' := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hy)).2
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · exact le_of_lt (lt_trans (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2 hy')
        · split_ifs at hx
          · simp at hx
          · simp only [List.mem_singleton] at hx; subst hx; exact le_of_lt hy'
  have ha_notin : a ∉ L₁ := by
    intro h; have := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp h)).2; exact lt_irrefl _ this
  refine ⟨(-1 : ℤ) ^ L₁.length, neg_one_pow_eq_or ℤ L₁.length, ?_⟩
  have hcast : (((-1 : ℤ) ^ L₁.length : ℤ) : ℂ) = (-1 : ℂ) ^ L₁.length := by push_cast; rfl
  rw [hcast]
  unfold majMon
  rw [hsorted, hsorted']
  simp only [majListProd, List.map_append, List.prod_append]
  have hcomm := majListProd_single_mul_comm a L₁ (Finset.sort_nodup _ _)
  simp only [ha_notin, ↓reduceIte, Nat.sub_zero] at hcomm
  change jw a * (majListProd L₁ * _ * majListProd L₂) =
    ((-1 : ℂ) ^ L₁.length) • (majListProd L₁ * _ * majListProd L₂)
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc jw a * (majListProd L₁ * jw a * majListProd L₂)
        = (jw a * majListProd L₁) * jw a * majListProd L₂ := by simp only [mul_assoc]
      _ = ((-1 : ℂ) ^ L₁.length) • (majListProd L₁ * (jw a * jw a) * majListProd L₂) := by
            rw [hcomm]; simp only [smul_mul_assoc, mul_assoc]
      _ = ((-1 : ℂ) ^ L₁.length) • (majListProd L₁ * majListProd L₂) := by rw [jw_sq, mul_one]
  · simp only [ha, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc jw a * (majListProd L₁ * majListProd L₂)
        = (jw a * majListProd L₁) * majListProd L₂ := by simp only [mul_assoc]
      _ = ((-1 : ℂ) ^ L₁.length) • (majListProd L₁ * jw a * majListProd L₂) := by
            rw [hcomm]; simp only [smul_mul_assoc, mul_assoc]

lemma majMon_mul_majMon {m : ℕ} (S T : Finset (Fin (2 * m))) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ majMon S * majMon T = (s : ℂ) • majMon (symmDiff S T) := by
  have aux : ∀ (L : List (Fin (2 * m))) (T : Finset (Fin (2 * m))),
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        majListProd L * majMon T = (s : ℂ) • majMon (L.foldr (fun a U => symmDiff {a} U) T) := by
    intro L
    induction L with
    | nil => intro T; exact ⟨1, Or.inl rfl, by simp [majListProd]⟩
    | cons a as ih =>
      intro T
      obtain ⟨s₁, hs₁, h1⟩ := ih T
      obtain ⟨s₂, hs₂, h2⟩ := jw_mul_majMon a (as.foldr (fun a U => symmDiff {a} U) T)
      refine ⟨s₁ * s₂, ?_, ?_⟩
      · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
      · simp only [majListProd, List.map_cons, List.prod_cons, List.foldr_cons]
        rw [mul_assoc, show (as.map jw).prod = majListProd as from rfl, h1, mul_smul_comm, h2,
          smul_smul]; push_cast; rfl
  obtain ⟨s, hs, heq⟩ := aux (S.sort (· ≤ ·)) T
  refine ⟨s, hs, ?_⟩
  have hfold : ∀ (L : List (Fin (2 * m))) (T : Finset (Fin (2 * m))),
      L.Nodup → L.foldr (fun a U => symmDiff {a} U) T = symmDiff L.toFinset T := by
    intro L T hnd; induction L with
    | nil => simp [symmDiff]
    | cons a as ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.foldr_cons, List.toFinset_cons, ih hnd.2]
      ext x
      have hxa : x = a → x ∉ as.toFinset := fun h => h ▸ by simpa using hnd.1
      by_cases he : x = a <;> by_cases hx : x ∈ as.toFinset <;> by_cases ht : x ∈ T <;>
        simp [Finset.mem_symmDiff, he, hx, ht] at *
      all_goals tauto
  have hsort_toFinset : (S.sort (· ≤ ·)).toFinset = S := by
    ext x; simp [Finset.mem_sort]
  rw [hfold _ _ (S.sort_nodup _), hsort_toFinset] at heq
  exact heq

lemma majMon_mul_comm {m : ℕ} (S T : Finset (Fin (2 * m))) :
    majMon S * majMon T =
      ((-1 : ℂ) ^ (S.card * T.card + (S ∩ T).card)) • (majMon T * majMon S) := by
  unfold majMon
  rw [majListProd_mul_comm _ _ (S.sort_nodup _) (T.sort_nodup _)]
  congr 2
  rw [Finset.length_sort, Finset.length_sort]
  congr 1
  have hfilt : ((S.sort (· ≤ ·)).filter (· ∈ T.sort (· ≤ ·))).toFinset = S ∩ T := by
    ext x; simp [Finset.mem_sort]
  have hnd : ((S.sort (· ≤ ·)).filter (· ∈ T.sort (· ≤ ·))).Nodup :=
    (S.sort_nodup _).filter _
  rw [← hfilt, List.toFinset_card_of_nodup hnd]

lemma majGamma_commutator {m : ℕ} {S T : Finset (Fin (2 * m))}
    (hS : Even S.card) (hT : Even T.card) (hinter : Odd (S ∩ T).card) :
    ∃ r : ℝ, (r = 2 ∨ r = -2) ∧
      (Complex.I • majGamma S) * (Complex.I • majGamma T) -
        (Complex.I • majGamma T) * (Complex.I • majGamma S) =
        (r : ℂ) • (Complex.I • majGamma (symmDiff S T)) := by
  have hanti : majMon S * majMon T = -(majMon T * majMon S) := by
    rw [majMon_mul_comm S T]
    rcases hS with ⟨p, hp⟩; rcases hT with ⟨q, hq⟩; rcases hinter with ⟨k, hk⟩
    have hodd : Odd (S.card * T.card + (S ∩ T).card) := ⟨2 * p * q + k, by rw [hp, hq, hk]; ring⟩
    rw [hodd.neg_one_pow, neg_one_smul]
  obtain ⟨s, hs, hmul⟩ := majMon_mul_majMon S T
  rcases hS with ⟨p, hp⟩
  rcases hT with ⟨q, hq⟩
  rcases hinter with ⟨k, hk⟩
  have hsymm_card : (symmDiff S T).card = 2 * (p + q - (2 * k + 1)) := by
    have h1 := card_symmDiff_add_two_mul_card_inter S T
    omega
  have hle_inter : 2 * k + 1 ≤ p + q := by
    have h1 : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hI_diff : Complex.I ^ (p + q) =
      (((-1 : ℤ) ^ k : ℤ) : ℂ) * Complex.I * Complex.I ^ (p + q - (2 * k + 1)) := by
    have heq : p + q = (p + q - (2 * k + 1)) + (2 * k + 1) := by omega
    conv_lhs => rw [heq, pow_add, pow_succ, pow_mul, Complex.I_sq]
    push_cast; ring
  let r : ℝ := -2 * (s : ℝ) * ((-1 : ℝ) ^ k)
  refine ⟨r, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ k with hk' | hk' <;> simp [r, hk']
  · unfold majGamma
    have hdivS : S.card / 2 = p := by omega
    have hdivT : T.card / 2 = q := by omega
    have hdivR : (symmDiff S T).card / 2 = p + q - (2 * k + 1) := by omega
    rw [hdivS, hdivT, hdivR]
    calc
      (Complex.I • (Complex.I ^ p • majMon S)) * (Complex.I • (Complex.I ^ q • majMon T)) -
        (Complex.I • (Complex.I ^ q • majMon T)) * (Complex.I • (Complex.I ^ p • majMon S))
        = (Complex.I * Complex.I * Complex.I ^ p * Complex.I ^ q) • (majMon S * majMon T - majMon T * majMon S) := by
            simp only [smul_smul, smul_mul_smul_comm, mul_comm, mul_left_comm, mul_assoc, smul_sub]
      _ = ((-2 : ℂ) * Complex.I ^ (p + q)) • (majMon S * majMon T) := by
            have hsub : majMon S * majMon T - majMon T * majMon S = (2 : ℂ) • (majMon S * majMon T) := by
              rw [sub_eq_add_neg, ← hanti, two_smul]
            rw [hsub, smul_smul, pow_add]
            refine congrArg (fun z : ℂ => z • (majMon S * majMon T)) ?_
            rw [Complex.I_mul_I]; ring
      _ = (r : ℂ) • (Complex.I • (Complex.I ^ (p + q - (2 * k + 1)) • majMon (symmDiff S T))) := by
            rw [hmul, hI_diff, smul_smul, smul_smul, smul_smul]
            refine congrArg (fun z : ℂ => z • majMon (symmDiff S T)) ?_
            dsimp only [r]; push_cast; ring

lemma majMon_mul_parityOp {m : ℕ} (S : Finset (Fin (2 * m))) :
    majMon S * parityOp m = ((-1 : ℂ) ^ S.card) • (parityOp m * majMon S) := by
  have aux : ∀ L : List (Fin (2 * m)),
      majListProd L * parityOp m = ((-1 : ℂ) ^ L.length) • (parityOp m * majListProd L) := by
    intro L; induction L with
    | nil => simp [majListProd]
    | cons a as ih =>
      have hcons : majListProd (a :: as) = jw a * majListProd as := rfl
      rw [hcons, List.length_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, jw_mul_parityOp a,
        neg_mul, smul_neg, ← neg_smul, mul_assoc, pow_succ]
      exact congrArg (· • (parityOp m * (jw a * majListProd as))) (by ring)
  have h := aux (S.sort (· ≤ ·))
  rwa [Finset.length_sort] at h

lemma majGamma_parity_preserving {m : ℕ} {S : Finset (Fin (2 * m))} (hS : Even S.card)
    (x y : SpinConfig m) (hpar : spinParity x ≠ spinParity y) :
    majGamma S x y = 0 := by
  have hcomm : majMon S * parityOp m = parityOp m * majMon S := by
    rw [majMon_mul_parityOp S, hS.neg_one_pow, one_smul]
  have hentry := congrFun (congrFun hcomm x) y
  simp only [parityOp, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
  have hzero : majMon S x y = 0 := by
    cases hx : spinParity x <;> cases hy : spinParity y
    · exact absurd (hx.trans hy.symm) hpar
    · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, neg_mul, one_mul] at hentry
      exact eq_zero_of_neg_eq_c hentry
    · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, neg_mul, one_mul] at hentry
      exact eq_zero_of_eq_neg_c hentry
    · exact absurd (hx.trans hy.symm) hpar
  simp [majGamma, hzero]

lemma majMon_trace_zero {m : ℕ} {S : Finset (Fin (2 * m))} (hS : Even S.card)
    (hne : S.Nonempty) (hlt : S.card < 2 * m) :
    Matrix.trace (majMon S) = 0 ∧ Matrix.trace (parityOp m * majMon S) = 0 := by
  obtain ⟨a, ha⟩ := hne
  have hcompl_ne : (Finset.univ \ S).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : S = Finset.univ := Finset.eq_univ_of_forall fun x => by
      by_contra hxn; have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxn⟩
      rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
    rw [this, Finset.card_univ, Fintype.card_fin] at hlt; omega
  obtain ⟨b, hb⟩ := hcompl_ne
  have hbn : b ∉ S := (Finset.mem_sdiff.mp hb).2
  have hab : a ≠ b := fun h => hbn (h ▸ ha)
  let Q := jw a * jw b
  let Qinv := jw b * jw a
  have hQQ : Q * Qinv = 1 := by
    simp only [Q, Qinv, mul_assoc, ← mul_assoc (jw b), jw_sq, one_mul, jw_sq]
  have hQP : Q * parityOp m = parityOp m * Q := by
    calc Q * parityOp m = jw a * (jw b * parityOp m) := by simp only [Q, mul_assoc]
      _ = -(jw a * parityOp m * jw b) := by rw [jw_mul_parityOp b, mul_neg, ← mul_assoc]
      _ = parityOp m * Q := by rw [jw_mul_parityOp a, neg_mul, neg_neg]; simp only [Q, mul_assoc]
  have hQS : Q * majMon S = -(majMon S * Q) := by
    have h1 := majListProd_single_mul_comm a (S.sort (· ≤ ·)) (S.sort_nodup _)
    have h2 := majListProd_single_mul_comm b (S.sort (· ≤ ·)) (S.sort_nodup _)
    simp only [Finset.length_sort, Finset.mem_sort, ha, hbn, ↓reduceIte] at h1 h2
    rcases hS with ⟨q, hq⟩
    have h1' : jw a * majMon S = -(majMon S * jw a) := by
      have : Odd (S.card - 1) := ⟨q - 1, by have := Finset.card_pos.mpr ⟨a, ha⟩; omega⟩
      unfold majMon; rw [h1, this.neg_one_pow, neg_one_smul]
    have h2' : jw b * majMon S = majMon S * jw b := by
      have : Even (S.card - 0) := ⟨q, by omega⟩
      unfold majMon; rw [h2, Nat.sub_zero, Even.neg_one_pow ⟨q, by omega⟩, one_smul]
    simp only [Q, mul_assoc, h2', ← mul_assoc (jw a), h1', neg_mul]
  have hQQinv : Qinv * Q = 1 := by
    simp only [Q, Qinv, mul_assoc, ← mul_assoc (jw a), jw_sq, one_mul, jw_sq]
  constructor
  · have htr : Matrix.trace (majMon S) = -Matrix.trace (majMon S) := by
      calc Matrix.trace (majMon S)
          = Matrix.trace ((Qinv * Q) * majMon S) := by rw [hQQinv, one_mul]
        _ = Matrix.trace (Qinv * (Q * majMon S)) := by rw [mul_assoc]
        _ = Matrix.trace (Qinv * (-(majMon S * Q))) := by rw [hQS]
        _ = -Matrix.trace ((Qinv * majMon S) * Q) := by rw [mul_neg, Matrix.trace_neg, ← mul_assoc]
        _ = -Matrix.trace (Q * (Qinv * majMon S)) := by rw [Matrix.trace_mul_comm (Qinv * majMon S) Q]
        _ = -Matrix.trace (majMon S) := by rw [← mul_assoc, hQQ, one_mul]
    exact eq_zero_of_eq_neg_c htr
  · have htr : Matrix.trace (parityOp m * majMon S) = -Matrix.trace (parityOp m * majMon S) := by
      calc Matrix.trace (parityOp m * majMon S)
          = Matrix.trace ((Qinv * Q) * (parityOp m * majMon S)) := by rw [hQQinv, one_mul]
        _ = Matrix.trace (Qinv * ((Q * parityOp m) * majMon S)) := by simp only [mul_assoc]
        _ = Matrix.trace (Qinv * (parityOp m * (Q * majMon S))) := by rw [hQP]; simp only [mul_assoc]
        _ = -Matrix.trace ((Qinv * (parityOp m * majMon S)) * Q) := by
              rw [hQS, mul_neg, mul_neg, Matrix.trace_neg]; simp only [mul_assoc]
        _ = -Matrix.trace (Q * (Qinv * (parityOp m * majMon S))) := by
              rw [Matrix.trace_mul_comm (Qinv * (parityOp m * majMon S)) Q]
        _ = -Matrix.trace (parityOp m * majMon S) := by rw [← mul_assoc, hQQ, one_mul]
    exact eq_zero_of_eq_neg_c htr

lemma trace_parityOp_zero {m : ℕ} (hm : 0 < m) : Matrix.trace (parityOp m) = 0 := by
  have hanti := jw_mul_parityOp (⟨0, by omega⟩ : Fin (2 * m))
  have htr : Matrix.trace (parityOp m) = -Matrix.trace (parityOp m) := by
    calc Matrix.trace (parityOp m)
        = Matrix.trace (parityOp m * (jw ⟨0, by omega⟩ * jw ⟨0, by omega⟩)) := by rw [jw_sq, mul_one]
      _ = Matrix.trace ((jw ⟨0, by omega⟩ * parityOp m) * jw ⟨0, by omega⟩) := by
          rw [← mul_assoc, Matrix.trace_mul_cycle, mul_assoc]
      _ = Matrix.trace (-(parityOp m * (jw ⟨0, by omega⟩ * jw ⟨0, by omega⟩))) := by
          rw [hanti, neg_mul, mul_assoc]
      _ = -Matrix.trace (parityOp m) := by rw [jw_sq, mul_one, Matrix.trace_neg]
  exact eq_zero_of_eq_neg_c htr

lemma majMon_univ_eq {m : ℕ} :
    majMon (Finset.univ : Finset (Fin (2 * m))) = Complex.I ^ m • parityOp m := by
  have hsort : (Finset.univ : Finset (Fin (2 * m))).sort (· ≤ ·) = List.finRange (2 * m) := by
    refine list_eq_of_perm_of_sorted ?_ (Finset.pairwise_sort _ _)
      ((List.pairwise_lt_finRange (2 * m)).imp fun h => le_of_lt h)
    exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_finRange _)).mpr
      (fun x => by simp)
  have hstep : ∀ k : ℕ, (hk : k ≤ m) →
      majListProd ((List.finRange (2 * m)).take (2 * k)) =
        Complex.I ^ k • Matrix.diagonal fun x : SpinConfig m =>
          (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), if x i then (1 : ℕ) else 0) := by
    intro k
    induction k with
    | zero => intro _; simp [majListProd, Matrix.diagonal_one]
    | succ k ih =>
      intro hk
      have htake : (List.finRange (2 * m)).take (2 * (k + 1)) =
          (List.finRange (2 * m)).take (2 * k) ++ [⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          simp only [List.length_take, List.length_finRange, min_eq_left (by omega : 2 * (k + 1) ≤ 2 * m)] at h1
          simp only [List.getElem_take, List.getElem_finRange, List.getElem_append,
            List.length_take, List.length_finRange, min_eq_left (by omega : 2 * k ≤ 2 * m)]
          split_ifs with hlt
          · rfl
          · rcases (by omega : i - 2 * k = 0 ∨ i - 2 * k = 1) with h0 | h1'
            · simp only [h0, List.getElem_cons_zero]; apply Fin.ext; simp; omega
            · simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero]; apply Fin.ext; simp; omega
      rw [htake]; simp only [majListProd, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [show ((List.finRange (2 * m)).take (2 * k) |>.map jw).prod =
        majListProd ((List.finRange (2 * m)).take (2 * k)) from rfl,
        ih (by omega), jw_pair_Z ⟨k, by omega⟩, smul_mul_smul_comm, ← pow_succ]
      congr 1; ext x y
      simp only [Matrix.diagonal_mul, Matrix.diagonal_apply, singleSiteOp, pauliZ]
      by_cases hxy : x = y
      · subst hxy
        have hall : ∀ i : Fin m, i ≠ ⟨k, by omega⟩ → x i = x i := fun _ _ => rfl
        simp only [↓reduceIte, hall]
        have hsplit : Finset.univ.filter (fun i : Fin m => i.val < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin m => i.val < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hsplit, Finset.sum_insert (by simp), pow_add]
        cases x ⟨k, by omega⟩ <;> norm_num
      · simp only [hxy, ↓reduceIte]
        by_cases h1 : ∀ i : Fin m, i ≠ ⟨k, by omega⟩ → x i = y i
        · rw [if_pos h1]
          by_cases h2 : x ⟨k, by omega⟩ = y ⟨k, by omega⟩
          · exfalso; apply hxy; funext i; by_cases hi : i = ⟨k, by omega⟩
            · subst hi; exact h2
            · exact h1 i hi
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, mul_zero]
  have h := hstep m le_rfl
  rw [show (List.finRange (2 * m)).take (2 * m) = List.finRange (2 * m) by simp] at h
  unfold majMon; rw [hsort, h]
  congr 1; ext x y; simp only [parityOp, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    have hfilt : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
      ext i; simp [i.isLt]
    rw [hfilt]; unfold spinParity
    by_cases hodd : (∑ i : Fin m, if x i then (1 : ℕ) else 0) % 2 = 1
    · simp only [hodd, decide_true, ↓reduceIte]
      rw [← Nat.div_add_mod (∑ i : Fin m, if x i then 1 else 0) 2, hodd, pow_add, pow_mul]; norm_num
    · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [← Nat.div_add_mod (∑ i : Fin m, if x i then 1 else 0) 2,
        show _ % 2 = 0 by omega, pow_add, pow_mul]; norm_num
  · simp [hxy]

lemma majGamma_univ_trace_zero {m : ℕ} (hm : 0 < m) :
    Matrix.trace (majGamma (Finset.univ : Finset (Fin (2 * m)))) = 0 := by
  unfold majGamma
  rw [majMon_univ_eq, smul_smul, Matrix.trace_smul, trace_parityOp_zero hm, smul_zero]

/-! ### Skew-Hermitian parity-preserving subspace and Majorana basis -/

def skewParitySubspace (m : ℕ) : Submodule ℝ (FullMatrix m) where
  carrier := {A | Aᴴ = -A ∧ ∀ x y, spinParity x ≠ spinParity y → A x y = 0}
  add_mem' := fun ha hb => ⟨by rw [Matrix.conjTranspose_add, ha.1, hb.1]; abel,
    fun x y hp => by simp [ha.2 x y hp, hb.2 x y hp]⟩
  zero_mem' := ⟨by simp, fun _ _ _ => rfl⟩
  smul_mem' := fun r a ha => ⟨by
    change (r • a)ᴴ = -(r • a)
    rw [show r • a = (r : ℂ) • a from rfl, Matrix.conjTranspose_smul, ha.1,
      Complex.star_def, Complex.conj_ofReal, smul_neg],
    fun x y hp => by simp [ha.2 x y hp]⟩

def suSubspace (m : ℕ) : Submodule ℝ (FullMatrix m) where
  carrier := {A | Aᴴ = -A ∧ (∀ x y, spinParity x ≠ spinParity y → A x y = 0) ∧
    (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false), A x x = 0) ∧
    (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true), A x x = 0)}
  add_mem' := fun ha hb => ⟨by rw [Matrix.conjTranspose_add, ha.1, hb.1]; abel,
    fun x y hp => by simp [ha.2.1 x y hp, hb.2.1 x y hp],
    by simp [Finset.sum_add_distrib, ha.2.2.1, hb.2.2.1],
    by simp [Finset.sum_add_distrib, ha.2.2.2, hb.2.2.2]⟩
  zero_mem' := ⟨by simp, fun _ _ _ => rfl, by simp, by simp⟩
  smul_mem' := fun r a ha => ⟨by
    rw [show r • a = (r : ℂ) • a from rfl, Matrix.conjTranspose_smul, ha.1,
      Complex.star_def, Complex.conj_ofReal, smul_neg],
    fun x y hp => by simp [ha.2.1 x y hp],
    by simp [Complex.real_smul, ← Finset.mul_sum, ha.2.2.1],
    by simp [Complex.real_smul, ← Finset.mul_sum, ha.2.2.2]⟩

def evenSubsets (m : ℕ) : Finset (Finset (Fin (2 * m))) :=
  Finset.univ.filter fun S => Even S.card

lemma card_evenSubsets {m : ℕ} (hm : 0 < m) :
    (evenSubsets m).card = 2 ^ (2 * m - 1) := by
  let oddSubsets := Finset.univ.filter fun S : Finset (Fin (2 * m)) => ¬ Even S.card
  let flip : Finset (Fin (2 * m)) → Finset (Fin (2 * m)) := fun S => symmDiff {⟨0, by omega⟩} S
  have hbij : (evenSubsets m).card = oddSubsets.card := by
    refine Finset.card_bij (fun S _ => flip S) ?_ ?_ ?_
    · intro S hS
      simp only [evenSubsets, oddSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      intro hev
      dsimp only [flip] at hev
      by_cases h0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ S
      · have : (symmDiff {⟨0, by omega⟩} S).card + 1 = S.card := by
          have h := card_symmDiff_add_two_mul_card_inter {⟨0, by omega⟩} S
          have hi : ({⟨0, by omega⟩} ∩ S).card = 1 := by simp [h0]
          have hs : ({⟨0, by omega⟩} : Finset (Fin (2 * m))).card = 1 := by simp
          omega
        rcases hS with ⟨p, hp⟩; rcases hev with ⟨q, hq⟩; omega
      · have : (symmDiff {⟨0, by omega⟩} S).card = S.card + 1 := by
          have h := card_symmDiff_add_two_mul_card_inter {⟨0, by omega⟩} S
          have hi : ({⟨0, by omega⟩} ∩ S).card = 0 := by simp [h0]
          have hs : ({⟨0, by omega⟩} : Finset (Fin (2 * m))).card = 1 := by simp
          omega
        rcases hS with ⟨p, hp⟩; rcases hev with ⟨q, hq⟩; omega
    · intro S₁ _ S₂ _ h
      have hinv : ∀ S, flip (flip S) = S := fun S => by
        dsimp only [flip]; rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]
      have := congrArg flip h; simpa [hinv] using this
    · intro T hT
      refine ⟨flip T, ?_, by dsimp only [flip]; rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]⟩
      simp only [evenSubsets, oddSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      dsimp only [flip]
      by_cases h0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ T
      · have : (symmDiff {⟨0, by omega⟩} T).card + 1 = T.card := by
          have h := card_symmDiff_add_two_mul_card_inter {⟨0, by omega⟩} T
          have hi : ({⟨0, by omega⟩} ∩ T).card = 1 := by simp [h0]
          have hs : ({⟨0, by omega⟩} : Finset (Fin (2 * m))).card = 1 := by simp
          omega
        have hodd : T.card % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hT)
        exact Nat.even_iff.mpr (by omega)
      · have : (symmDiff {⟨0, by omega⟩} T).card = T.card + 1 := by
          have h := card_symmDiff_add_two_mul_card_inter {⟨0, by omega⟩} T
          have hi : ({⟨0, by omega⟩} ∩ T).card = 0 := by simp [h0]
          have hs : ({⟨0, by omega⟩} : Finset (Fin (2 * m))).card = 1 := by simp
          omega
        have hodd : T.card % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hT)
        exact Nat.even_iff.mpr (by omega)
  have hsum : (evenSubsets m).card + oddSubsets.card = 2 ^ (2 * m) := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin (2 * m)))))
      (fun S => Even S.card)
    simpa [evenSubsets, oddSubsets, Fintype.card_finset, Fintype.card_fin] using this
  have hpow : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
    ring
  omega

lemma majGamma_orthog {m : ℕ} (hm : 0 < m) {S T : Finset (Fin (2 * m))}
    (hS : Even S.card) (hT : Even T.card) :
    Matrix.trace ((Complex.I • majGamma S)ᴴ * (Complex.I • majGamma T)) =
      if S = T then ((2 ^ m : ℕ) : ℂ) else 0 := by
  rw [majGamma_skew hS, neg_mul, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, neg_neg]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, majGamma_sq hS, Matrix.trace_one, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hST, ↓reduceIte]
    obtain ⟨s, _, hmul⟩ := majMon_mul_majMon S T
    unfold majGamma
    rw [smul_mul_smul_comm, hmul, smul_smul, Matrix.trace_smul]
    have hne : (symmDiff S T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      exact hST (symmDiff_eq_bot.mp hemp)
    have heven_sd : Even (symmDiff S T).card := by
      have h := card_symmDiff_add_two_mul_card_inter S T
      rcases hS with ⟨p, hp⟩; rcases hT with ⟨q, hq⟩
      exact ⟨p + q - (S ∩ T).card, by
        have : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
        have : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        omega⟩
    by_cases hlt : (symmDiff S T).card < 2 * m
    · rw [(majMon_trace_zero heven_sd hne hlt).1, smul_zero]
    · have huniv : symmDiff S T = Finset.univ := by
        have h1 : (symmDiff S T).card ≤ 2 * m := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (symmDiff S T)
        exact Finset.eq_univ_of_card (symmDiff S T) (by simp [Fintype.card_fin]; omega)
      have htr : Matrix.trace (majMon (Finset.univ : Finset (Fin (2 * m)))) = 0 := by
        have h := majGamma_univ_trace_zero hm
        unfold majGamma at h; rw [Matrix.trace_smul, smul_eq_zero] at h
        exact h.resolve_left (pow_ne_zero _ Complex.I_ne_zero)
      rw [huniv, htr, smul_zero]

lemma card_spinParity_eq {m : ℕ} (hm : 0 < m) (p : Bool) :
    (Finset.univ.filter (fun x : SpinConfig m => spinParity x = p)).card = 2 ^ (m - 1) := by
  let flip0 : SpinConfig m → SpinConfig m := fun x => Function.update x ⟨0, hm⟩ (!(x ⟨0, hm⟩))
  have hinv : ∀ x, flip0 (flip0 x) = x := fun x => by
    funext i; by_cases hi : i = ⟨0, hm⟩
    · subst hi; simp [flip0]
    · simp [flip0, hi]
  have hpar : ∀ x, spinParity (flip0 x) = !(spinParity x) := fun x => by
    have hsum := neg_one_pow_flip_sum (S := Finset.univ) (Finset.mem_univ ⟨0, hm⟩)
      (x := flip0 x) (y := x)
      (fun k hk => by simp [flip0, hk])
      (by simp [flip0])
    unfold spinParity
    by_cases h1 : (∑ k : Fin m, if x k then (1 : ℕ) else 0) % 2 = 1 <;>
    by_cases h2 : (∑ k : Fin m, if flip0 x k then (1 : ℕ) else 0) % 2 = 1
    · exfalso
      have hp1 : (-1 : ℂ) ^ (∑ k : Fin m, if x k then 1 else 0) = -1 := by
        rw [← Nat.div_add_mod (∑ k : Fin m, if x k then 1 else 0) 2, h1, pow_add, pow_mul]; norm_num
      have hp2 : (-1 : ℂ) ^ (∑ k : Fin m, if flip0 x k then 1 else 0) = -1 := by
        rw [← Nat.div_add_mod (∑ k : Fin m, if flip0 x k then 1 else 0) 2, h2, pow_add, pow_mul]; norm_num
      rw [hp1, hp2] at hsum; norm_num at hsum
    · simp only [h1, h2, decide_true, decide_false]; rfl
    · simp only [h1, h2, decide_true, decide_false]; rfl
    · exfalso
      have hp1 : (-1 : ℂ) ^ (∑ k : Fin m, if x k then 1 else 0) = 1 := by
        rw [← Nat.div_add_mod (∑ k : Fin m, if x k then 1 else 0) 2, show _ % 2 = 0 by omega, pow_add, pow_mul]; norm_num
      have hp2 : (-1 : ℂ) ^ (∑ k : Fin m, if flip0 x k then 1 else 0) = 1 := by
        rw [← Nat.div_add_mod (∑ k : Fin m, if flip0 x k then 1 else 0) 2, show _ % 2 = 0 by omega, pow_add, pow_mul]; norm_num
      rw [hp1, hp2] at hsum; norm_num at hsum
  have hbij : (Finset.univ.filter (fun x : SpinConfig m => spinParity x = false)).card =
      (Finset.univ.filter (fun x : SpinConfig m => spinParity x = true)).card := by
    refine Finset.card_bij (fun x _ => flip0 x) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hpar, hx]; rfl
    · intro x₁ _ x₂ _ h; have := congrArg flip0 h; simpa [hinv] using this
    · intro y hy; refine ⟨flip0 y, ?_, hinv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hpar, hy]; rfl
  have htot : (Finset.univ.filter (fun x : SpinConfig m => spinParity x = false)).card +
      (Finset.univ.filter (fun x : SpinConfig m => spinParity x = true)).card = 2 ^ m := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (SpinConfig m)))
      (fun x => spinParity x = false)
    have hfeq : Finset.univ.filter (fun x : SpinConfig m => ¬ spinParity x = false) =
        Finset.univ.filter (fun x : SpinConfig m => spinParity x = true) := by
      ext x; cases spinParity x <;> simp
    rw [hfeq] at this
    simpa [Fintype.card_pi, Fintype.card_bool] using this
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  cases p <;> omega

lemma skewParity_span_majGamma {m : ℕ} (hm : 0 < m) :
    Submodule.span ℝ ((fun S : evenSubsets m => Complex.I • majGamma S.val) |> Set.range) =
      skewParitySubspace m := by
  let vec : evenSubsets m → FullMatrix m := fun S => Complex.I • majGamma S.val
  have hmem : ∀ S : evenSubsets m, vec S ∈ skewParitySubspace m := fun S => by
    have hS : Even S.val.card := (Finset.mem_filter.mp S.property).2
    refine ⟨majGamma_skew hS, fun x y hp => ?_⟩
    simp [vec, majGamma_parity_preserving hS x y hp]
  have hsub : Submodule.span ℝ (Set.range vec) ≤ skewParitySubspace m :=
    Submodule.span_le.mpr (by rintro _ ⟨S, rfl⟩; exact hmem S)
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc S
    have htr : Matrix.trace ((vec S)ᴴ * ∑ T : evenSubsets m, c T • vec T) = 0 := by
      rw [hc, mul_zero, Matrix.trace_zero]
    rw [Matrix.mul_sum, Matrix.trace_sum] at htr
    have hterm : ∀ T : evenSubsets m,
        Matrix.trace ((vec S)ᴴ * (c T • vec T)) = if S = T then (c S : ℂ) * (2 ^ m : ℂ) else 0 := by
      intro T
      rw [show c T • vec T = (c T : ℂ) • vec T from rfl, mul_smul_comm, Matrix.trace_smul,
        majGamma_orthog hm (Finset.mem_filter.mp S.property).2 (Finset.mem_filter.mp T.property).2]
      by_cases hST : S = T
      · subst hST; simp
      · have hval : S.val ≠ T.val := fun h => hST (Subtype.ext h)
        simp [hST, hval]
    simp_rw [hterm] at htr
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_eq_zero] at htr
    have hne : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    exact_mod_cast htr.resolve_right hne
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range vec)) = 2 ^ (2 * m - 1) := by
    rw [finrank_span_eq_card hli, Fintype.card_coe, card_evenSubsets hm]
  have hfin_le : Module.finrank ℝ (skewParitySubspace m) ≤ 2 ^ (2 * m - 1) := by
    let P_pairs (p : Bool) := Finset.univ.filter fun x : SpinConfig m => spinParity x = p
    let blockIdx := Σ p : Bool, {x : SpinConfig m // spinParity x = p} × {y : SpinConfig m // spinParity y = p}
    let M := 2 ^ (m - 1)
    have hcard_p : ∀ p : Bool, Fintype.card {x : SpinConfig m // spinParity x = p} = M := fun p => by
      rw [Fintype.card_subtype]; exact card_spinParity_eq hm p
    let equiv_p (p : Bool) : {x : SpinConfig m // spinParity x = p} ≃ Fin M :=
      Fintype.equivFinOfCardEq (hcard_p p)
    let toIdx : (Bool × Fin M × Fin M) → ℝ := fun _ => 0
    -- Explicit injective ℝ-linear map from skewParitySubspace m into Bool × (Fin M × Fin M → ℝ)
    -- sending A ↦ (p, i, j) ↦ if i < j then Re(A x_i x_j) else Im(A x_i x_j)
    let φ : skewParitySubspace m →ₗ[ℝ] (Bool × Fin M × Fin M → ℝ) :=
      { toFun := fun A ⟨p, i, j⟩ =>
          let x := ((equiv_p p).symm i).val
          let y := ((equiv_p p).symm j).val
          if i < j then (A.val x y).re else (A.val x y).im
        map_add' := fun A B => by funext ⟨p, i, j⟩; dsimp; split_ifs <;> simp
        map_smul' := fun r A => by funext ⟨p, i, j⟩; dsimp; split_ifs <;> simp }
    have hφ_inj : Function.Injective φ := by
      intro A B hAB
      apply Subtype.ext; ext x y
      by_cases hpar : spinParity x = spinParity y
      · let p := spinParity x
        let i := equiv_p p ⟨x, rfl⟩
        let j := equiv_p p ⟨y, hpar.symm⟩
        have hx : ((equiv_p p).symm i).val = x := by simp [i]
        have hy : ((equiv_p p).symm j).val = y := by simp [j]
        have hskewA : A.val y x = -star (A.val x y) := by
          have := congrFun (congrFun A.property.1 y) x
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
          rw [this]; simp
        have hskewB : B.val y x = -star (B.val x y) := by
          have := congrFun (congrFun B.property.1 y) x
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
          rw [this]; simp
        have hskewA' : A.val x y = -star (A.val y x) := by
          have := congrFun (congrFun A.property.1 x) y
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
          exact (neg_eq_iff_eq_neg.mp this.symm).symm ▸ by simp [this]
        have hre_skew : ∀ (C : skewParitySubspace m), (C.val x y).re = -(C.val y x).re := by
          intro C
          have := congrArg Complex.re (congrFun (congrFun C.property.1 x) y)
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
            Complex.conj_re, Complex.neg_re] at this
          linarith
        have him_skew : ∀ (C : skewParitySubspace m), (C.val x y).im = (C.val y x).im := by
          intro C
          have := congrArg Complex.im (congrFun (congrFun C.property.1 x) y)
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
            Complex.conj_im, Complex.neg_im] at this
          linarith
        rcases lt_trichotomy i j with hij | hij | hij
        · have hre : (A.val x y).re = (B.val x y).re := by
            have := congrFun hAB (p, i, j)
            simpa [φ, hij, hx, hy] using this
          have him : (A.val x y).im = (B.val x y).im := by
            have := congrFun hAB (p, j, i)
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, not_lt_of_gt hij, ↓reduceIte, hx, hy] at this
            rw [him_skew A, him_skew B]; exact this
          exact Complex.ext hre him
        · have hxy : x = y := by
            have := congrArg (fun k => ((equiv_p p).symm k).val) hij
            simpa [hx, hy] using this
          subst hxy
          have hreA : (A.val x x).re = 0 := by linarith [hre_skew A]
          have hreB : (B.val x x).re = 0 := by linarith [hre_skew B]
          have him : (A.val x x).im = (B.val x x).im := by
            have := congrFun hAB (p, i, i); simpa [φ, hx, hy] using this
          exact Complex.ext (hreA.trans hreB.symm) him
        · have hre : (A.val x y).re = (B.val x y).re := by
            have := congrFun hAB (p, j, i)
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte, hx, hy] at this
            rw [hre_skew A, hre_skew B, this]
          have him : (A.val x y).im = (B.val x y).im := by
            have := congrFun hAB (p, i, j); simpa [φ, not_lt_of_gt hij, hx, hy] using this
          exact Complex.ext hre him
      · rw [A.property.2 x y hpar, B.property.2 x y hpar]
    have hcard_cod : Fintype.card (Bool × Fin M × Fin M) = 2 ^ (2 * m - 1) := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, M]
      rw [← pow_add, ← pow_succ']
      congr 1; omega
    exact (LinearMap.finrank_le_finrank_of_injective hφ_inj).trans_eq
      (by rw [Module.finrank_pi, hcard_cod])
  exact Submodule.eq_of_le_of_finrank_le hsub (by rw [hfin_span]; exact hfin_le)

lemma suSubspace_le_span_majGamma {m : ℕ} (hm : 0 < m) :
    suSubspace m ≤
      Submodule.span ℝ ((Finset.univ.filter fun S : Finset (Fin (2 * m)) =>
        Even S.card ∧ S ≠ ∅ ∧ S ≠ Finset.univ).image (fun S => Complex.I • majGamma S) : Set (FullMatrix m)) := by
  intro A hA
  have hmem : A ∈ skewParitySubspace m := ⟨hA.1, hA.2.1⟩
  rw [← skewParity_span_majGamma hm] at hmem
  let vec : evenSubsets m → FullMatrix m := fun S => Complex.I • majGamma S.val
  have hmem' : ∃ c : evenSubsets m → ℝ, ∑ S : evenSubsets m, c S • vec S = A := by
    have := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    exact this
  obtain ⟨c, hc⟩ := hmem'
  have hc_empty : c ⟨∅, by simp [evenSubsets]⟩ = 0 := by
    have htr : Matrix.trace ((vec ⟨∅, by simp [evenSubsets]⟩)ᴴ * A) = 0 := by
      rw [show vec ⟨∅, by simp [evenSubsets]⟩ = Complex.I • 1 by simp [vec, majGamma, majMon, majListProd]]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I,
        neg_smul, neg_mul, smul_mul_assoc, one_mul, Matrix.trace_neg, Matrix.trace_smul,
        neg_eq_zero, smul_eq_zero]
      right
      have hsplit : Matrix.trace A =
          (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false), A x x) +
          (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true), A x x) := by
        simp only [Matrix.trace, Matrix.diag_apply]
        have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (SpinConfig m))
          (fun x => spinParity x = false) (fun x => A x x)
        have hfeq : Finset.univ.filter (fun x : SpinConfig m => ¬ spinParity x = false) =
            Finset.univ.filter (fun x : SpinConfig m => spinParity x = true) := by
          ext x; cases spinParity x <;> simp
        rw [hfeq] at this
        exact this.symm
      rw [hsplit, hA.2.2.1, hA.2.2.2, add_zero]
    rw [← hc, Matrix.mul_sum, Matrix.trace_sum] at htr
    have hterm : ∀ T : evenSubsets m,
        Matrix.trace ((vec ⟨∅, by simp [evenSubsets]⟩)ᴴ * (c T • vec T)) =
          if T.val = ∅ then (c T : ℂ) * (2 ^ m : ℂ) else 0 := by
      intro T
      rw [show c T • vec T = (c T : ℂ) • vec T from rfl, mul_smul_comm, Matrix.trace_smul,
        majGamma_orthog hm (by simp) (Finset.mem_filter.mp T.property).2]
      by_cases hT : T.val = ∅
      · simp [hT]
      · simp [hT, Ne.symm hT]
    simp_rw [hterm] at htr
    rw [Finset.sum_eq_single ⟨∅, by simp [evenSubsets]⟩] at htr
    · simp only [↓reduceIte, mul_eq_zero] at htr
      exact_mod_cast htr.resolve_right (pow_ne_zero m (by norm_num))
    · intro T _ hne; have : T.val ≠ ∅ := fun h => hne (Subtype.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc_univ : c ⟨Finset.univ, by simp [evenSubsets]⟩ = 0 := by
    have htr : Matrix.trace ((parityOp m) * A) = 0 := by
      rw [Matrix.trace]
      have hdiag : ∀ x : SpinConfig m, (parityOp m * A) x x =
          (if spinParity x then (-1 : ℂ) else 1) * A x x := fun x => by
        simp [parityOp, Matrix.diagonal_mul]
      simp_rw [Matrix.diag, hdiag]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (SpinConfig m))
        (fun x => spinParity x = false) (fun x => (if spinParity x then (-1 : ℂ) else 1) * A x x)).symm
      rw [hsplit]
      have h1 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
          (if spinParity x then (-1 : ℂ) else 1) * A x x = 0 := by
        have hcongr : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
            (if spinParity x then (-1 : ℂ) else 1) * A x x =
            ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false), A x x :=
          Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
        rw [hcongr]; exact hA.2.2.1
      have h2 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => ¬ spinParity x = false),
          (if spinParity x then (-1 : ℂ) else 1) * A x x = 0 := by
        have hfeq : Finset.univ.filter (fun x : SpinConfig m => ¬ spinParity x = false) =
            Finset.univ.filter (fun x : SpinConfig m => spinParity x = true) := by
          ext x; cases spinParity x <;> simp
        rw [hfeq]
        have hcongr : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
            (if spinParity x then (-1 : ℂ) else 1) * A x x =
            ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true), -A x x :=
          Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
        rw [hcongr, Finset.sum_neg_distrib, hA.2.2.2, neg_zero]
      rw [h1, h2, add_zero]
    have huniv_eq : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        vec ⟨Finset.univ, by simp [evenSubsets]⟩ = (s : ℂ) • (Complex.I • parityOp m) := by
      refine ⟨(-1 : ℤ) ^ m, neg_one_pow_eq_or ℤ m, ?_⟩
      simp only [vec, majGamma, Finset.card_univ, Fintype.card_fin,
        show 2 * m / 2 = m by omega, majMon_univ_eq, smul_smul]
      exact congrArg (· • parityOp m) (by
        push_cast
        calc Complex.I * Complex.I ^ m * Complex.I ^ m
            = Complex.I * (Complex.I ^ m * Complex.I ^ m) := by ring
          _ = Complex.I * (Complex.I ^ (2 * m)) := by rw [← pow_add, ← two_mul]
          _ = (-1 : ℂ) ^ m * Complex.I := by rw [pow_mul, Complex.I_sq]; ring)
    obtain ⟨s, _, hveq⟩ := huniv_eq
    have htr2 : Matrix.trace ((vec ⟨Finset.univ, by simp [evenSubsets]⟩)ᴴ * A) = 0 := by
      rw [hveq, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        show (parityOp m)ᴴ = parityOp m from by
          ext x y; simp only [parityOp, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases hxy : x = y
          · subst hxy; simp; cases spinParity x <;> simp
          · simp [hxy, Ne.symm hxy],
        smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, htr, smul_zero, smul_zero]
    rw [← hc, Matrix.mul_sum, Matrix.trace_sum] at htr2
    have hterm : ∀ T : evenSubsets m,
        Matrix.trace ((vec ⟨Finset.univ, by simp [evenSubsets]⟩)ᴴ * (c T • vec T)) =
          if T.val = Finset.univ then (c T : ℂ) * (2 ^ m : ℂ) else 0 := by
      intro T
      rw [show c T • vec T = (c T : ℂ) • vec T from rfl, mul_smul_comm, Matrix.trace_smul,
        majGamma_orthog hm (by simp) (Finset.mem_filter.mp T.property).2]
      by_cases hT : T.val = Finset.univ
      · simp [hT]
      · simp [hT, Ne.symm hT]
    simp_rw [hterm] at htr2
    rw [Finset.sum_eq_single ⟨Finset.univ, by simp [evenSubsets]⟩] at htr2
    · simp only [↓reduceIte, mul_eq_zero] at htr2
      exact_mod_cast htr2.resolve_right (pow_ne_zero m (by norm_num))
    · intro T _ hne; have : T.val ≠ Finset.univ := fun h => hne (Subtype.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hc]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases h1 : S.val = ∅
  · have : S = ⟨∅, by simp [evenSubsets]⟩ := Subtype.ext h1
    rw [this, hc_empty, zero_smul]; exact Submodule.zero_mem _
  · by_cases h2 : S.val = Finset.univ
    · have : S = ⟨Finset.univ, by simp [evenSubsets]⟩ := Subtype.ext h2
      rw [this, hc_univ, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨S.val, ⟨(Finset.mem_filter.mp S.property).2, h1, h2⟩, rfl⟩

/-! ### Bond generators and local reachability -/

def fullBondBlock {m : ℕ} (bond : Fin (m - 1)) (h : BondMatrix) : FullMatrix m :=
  fun x y =>
    if ∀ i : Fin m, i ≠ ⟨bond.val, by omega⟩ → i ≠ ⟨bond.val + 1, by omega⟩ → x i = y i then
      h (x ⟨bond.val, by omega⟩, x ⟨bond.val + 1, by omega⟩)
        (y ⟨bond.val, by omega⟩, y ⟨bond.val + 1, by omega⟩)
    else 0

def bondZ0 : BondMatrix := fun x y => if x = y then (if x.1 then -1 else 1) else 0
def bondZ1 : BondMatrix := fun x y => if x = y then (if x.2 then -1 else 1) else 0
def bondXX : BondMatrix := fun x y => if x.1 != y.1 ∧ x.2 != y.2 then 1 else 0
def bondZZ : BondMatrix := fun x y => if x = y then (if x.1 != x.2 then -1 else 1) else 0

lemma bondZ0_herm : bondZ0.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [bondZ0, Matrix.conjTranspose_apply]
lemma bondZ1_herm : bondZ1.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [bondZ1, Matrix.conjTranspose_apply]
lemma bondXX_herm : bondXX.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [bondXX, Matrix.conjTranspose_apply]
lemma bondZZ_herm : bondZZ.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [bondZZ, Matrix.conjTranspose_apply]

lemma bondZ0_par : ∀ x y : BondBits, (x.1 != x.2) ≠ (y.1 != y.2) → bondZ0 x y = 0 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bondZ0]
lemma bondZ1_par : ∀ x y : BondBits, (x.1 != x.2) ≠ (y.1 != y.2) → bondZ1 x y = 0 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bondZ1]
lemma bondXX_par : ∀ x y : BondBits, (x.1 != x.2) ≠ (y.1 != y.2) → bondXX x y = 0 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bondXX]
lemma bondZZ_par : ∀ x y : BondBits, (x.1 != x.2) ≠ (y.1 != y.2) → bondZZ x y = 0 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bondZZ]

lemma bondZ0_norm : ∀ x y, ‖bondZ0 x y‖ ≤ 1 := by
  rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [bondZ0]
lemma bondZ1_norm : ∀ x y, ‖bondZ1 x y‖ ≤ 1 := by
  rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [bondZ1]
lemma bondXX_norm : ∀ x y, ‖bondXX x y‖ ≤ 1 := by
  rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [bondXX]
lemma bondZZ_norm : ∀ x y, ‖bondZZ x y‖ ≤ 1 := by
  rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [bondZZ]

lemma fullBondBlock_bondZ0 {m : ℕ} (b : Fin (m - 1)) :
    fullBondBlock b bondZ0 = singleSiteOp ⟨b.val, by omega⟩ pauliZ := by
  ext x y; simp only [fullBondBlock, bondZ0, singleSiteOp, pauliZ]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h1 : ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → i ≠ ⟨b.val + 1, by omega⟩ → x i = y i
    · by_cases h2 : x ⟨b.val, by omega⟩ = y ⟨b.val, by omega⟩ ∧ x ⟨b.val + 1, by omega⟩ = y ⟨b.val + 1, by omega⟩
      · exfalso; apply hxy; funext i
        by_cases hi1 : i = ⟨b.val, by omega⟩
        · subst hi1; exact h2.1
        · by_cases hi2 : i = ⟨b.val + 1, by omega⟩
          · subst hi2; exact h2.2
          · exact h1 i hi1 hi2
      · have hp : (x ⟨b.val, by omega⟩, x ⟨b.val + 1, by omega⟩) ≠
            (y ⟨b.val, by omega⟩, y ⟨b.val + 1, by omega⟩) := fun he => h2 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
        rw [if_pos h1, if_neg hp]
        by_cases h3 : ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → x i = y i
        · have hxb : x ⟨b.val, by omega⟩ ≠ y ⟨b.val, by omega⟩ := fun he =>
            h2 ⟨he, h3 ⟨b.val + 1, by omega⟩ (by simp [Fin.ext_iff])⟩
          rw [if_pos h3, if_neg hxb]
        · rw [if_neg h3]
    · rw [if_neg h1]
      have h3 : ¬ ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → x i = y i := fun hc => h1 fun i hi _ => hc i hi
      rw [if_neg h3]

lemma fullBondBlock_bondZ1 {m : ℕ} (b : Fin (m - 1)) :
    fullBondBlock b bondZ1 = singleSiteOp ⟨b.val + 1, by omega⟩ pauliZ := by
  ext x y; simp only [fullBondBlock, bondZ1, singleSiteOp, pauliZ]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h1 : ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → i ≠ ⟨b.val + 1, by omega⟩ → x i = y i
    · by_cases h2 : x ⟨b.val, by omega⟩ = y ⟨b.val, by omega⟩ ∧ x ⟨b.val + 1, by omega⟩ = y ⟨b.val + 1, by omega⟩
      · exfalso; apply hxy; funext i
        by_cases hi1 : i = ⟨b.val, by omega⟩
        · subst hi1; exact h2.1
        · by_cases hi2 : i = ⟨b.val + 1, by omega⟩
          · subst hi2; exact h2.2
          · exact h1 i hi1 hi2
      · have hp : (x ⟨b.val, by omega⟩, x ⟨b.val + 1, by omega⟩) ≠
            (y ⟨b.val, by omega⟩, y ⟨b.val + 1, by omega⟩) := fun he => h2 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
        rw [if_pos h1, if_neg hp]
        by_cases h3 : ∀ i : Fin m, i ≠ ⟨b.val + 1, by omega⟩ → x i = y i
        · have hxb : x ⟨b.val + 1, by omega⟩ ≠ y ⟨b.val + 1, by omega⟩ := fun he =>
            h2 ⟨h3 ⟨b.val, by omega⟩ (by simp [Fin.ext_iff]), he⟩
          rw [if_pos h3, if_neg hxb]
        · rw [if_neg h3]
    · rw [if_neg h1]
      have h3 : ¬ ∀ i : Fin m, i ≠ ⟨b.val + 1, by omega⟩ → x i = y i := fun hc => h1 fun i _ hi => hc i hi
      rw [if_neg h3]

lemma fullBondBlock_bondXX {m : ℕ} (b : Fin (m - 1)) :
    fullBondBlock b bondXX =
      singleSiteOp ⟨b.val, by omega⟩ pauliX * singleSiteOp ⟨b.val + 1, by omega⟩ pauliX := by
  ext x y
  simp only [fullBondBlock, bondXX, Matrix.mul_apply, singleSiteOp, pauliX]
  let z₀ := Function.update x ⟨b.val, by omega⟩ (y ⟨b.val, by omega⟩)
  rw [Finset.sum_eq_single z₀]
  · by_cases h1 : ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → i ≠ ⟨b.val + 1, by omega⟩ → x i = y i
    · have ha : ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → x i = z₀ i := fun i hi => by simp [z₀, hi]
      have hb : ∀ i : Fin m, i ≠ ⟨b.val + 1, by omega⟩ → z₀ i = y i := fun i hi => by
        by_cases he : i = ⟨b.val, by omega⟩
        · subst he; simp [z₀]
        · simp [z₀, he, h1 i he hi]
      rw [if_pos h1, if_pos ha, if_pos hb]
      have hz0 : z₀ ⟨b.val, by omega⟩ = y ⟨b.val, by omega⟩ := by simp [z₀]
      have hz1 : z₀ ⟨b.val + 1, by omega⟩ = x ⟨b.val + 1, by omega⟩ := by
        simp [z₀, show (⟨b.val + 1, by omega⟩ : Fin m) ≠ ⟨b.val, by omega⟩ by simp [Fin.ext_iff]]
      rw [hz0, hz1]
      cases x ⟨b.val, by omega⟩ <;> cases y ⟨b.val, by omega⟩ <;>
        cases x ⟨b.val + 1, by omega⟩ <;> cases y ⟨b.val + 1, by omega⟩ <;> simp
    · simp only [h1, ↓reduceIte]
      have hb : ¬ ∀ i : Fin m, i ≠ ⟨b.val + 1, by omega⟩ → z₀ i = y i := fun hc => h1 fun i hi1 hi2 => by
        have := hc i hi2; simp [z₀, hi1] at this; exact this
      simp [hb]
  · intro z _ hne
    by_cases ha : ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → x i = z i
    · have hb : ¬ ∀ i : Fin m, i ≠ ⟨b.val + 1, by omega⟩ → z i = y i := fun hc => hne <| by
        funext i; by_cases he : i = ⟨b.val, by omega⟩
        · subst he; simp [z₀, hc ⟨b.val, by omega⟩ (by simp [Fin.ext_iff])]
        · simp [z₀, he, (ha i he).symm]
      simp [hb]
    · simp [ha]
  · intro h; exact absurd (Finset.mem_univ z₀) h

lemma fullBondBlock_bondZZ {m : ℕ} (b : Fin (m - 1)) :
    fullBondBlock b bondZZ =
      singleSiteOp ⟨b.val, by omega⟩ pauliZ * singleSiteOp ⟨b.val + 1, by omega⟩ pauliZ := by
  ext x y
  simp only [fullBondBlock, bondZZ, Matrix.mul_apply, singleSiteOp, pauliZ]
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, implies_true, and_self, mul_ite, mul_neg, mul_one, neg_mul, one_mul]
      cases x ⟨b.val, by omega⟩ <;> cases x ⟨b.val + 1, by omega⟩ <;> norm_num
    · have hne : ¬ (x ⟨b.val, by omega⟩, x ⟨b.val + 1, by omega⟩) =
          (y ⟨b.val, by omega⟩, y ⟨b.val + 1, by omega⟩) ∨
          ¬ ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → i ≠ ⟨b.val + 1, by omega⟩ → x i = y i := by
        by_contra hc; push Not at hc; apply hxy; funext i
        by_cases h1 : i = ⟨b.val, by omega⟩
        · subst h1; exact congrArg Prod.fst hc.1
        · by_cases h2 : i = ⟨b.val + 1, by omega⟩
          · subst h2; exact congrArg Prod.snd hc.1
          · exact hc.2 i h1 h2
      rcases hne with h1 | h2
      · simp only [h1, ↓reduceIte, ite_self]
        by_cases ha : ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → x i = y i
        · have hb : x ⟨b.val, by omega⟩ ≠ y ⟨b.val, by omega⟩ := fun he =>
            h1 (Prod.ext he (ha ⟨b.val + 1, by omega⟩ (by simp [Fin.ext_iff])))
          have hne1 : ¬ ∀ i : Fin m, i ≠ ⟨b.val + 1, by omega⟩ → x i = y i := fun hc =>
            hb (hc ⟨b.val, by omega⟩ (by simp [Fin.ext_iff]))
          rw [if_neg hne1, mul_zero]
        · by_cases hc : ∀ i : Fin m, i ≠ ⟨b.val + 1, by omega⟩ → x i = y i
          · have hx1 : x ⟨b.val + 1, by omega⟩ ≠ y ⟨b.val + 1, by omega⟩ := fun he =>
              h1 (Prod.ext (hc ⟨b.val, by omega⟩ (by simp [Fin.ext_iff])) he)
            simp [hx1]
          · rw [if_neg hc, mul_zero]
      · simp only [h2, ↓reduceIte]
        by_cases ha : ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → x i = y i
        · have hne1 : ¬ ∀ i : Fin m, i ≠ ⟨b.val + 1, by omega⟩ → x i = y i := fun hc =>
            h2 fun i hi1 _ => ha i hi1
          rw [if_neg hne1, mul_zero]
        · have hne1 : ¬ ∀ i : Fin m, i ≠ ⟨b.val + 1, by omega⟩ → x i = y i := fun hc =>
            h2 fun i _ hi2 => hc i hi2
          rw [if_neg hne1, mul_zero]
  · intro z _ hne
    by_cases ha : ∀ i : Fin m, i ≠ ⟨b.val, by omega⟩ → x i = z i
    · have hne' : x ⟨b.val, by omega⟩ ≠ z ⟨b.val, by omega⟩ := fun he => hne <| by
        funext i; by_cases hi : i = ⟨b.val, by omega⟩
        · subst hi; exact he.symm
        · exact (ha i hi).symm
      simp [hne']
    · simp [ha]
  · intro h; exact absurd (Finset.mem_univ x) h

structure GenPulse (m : ℕ) where
  bond : Fin (m - 1)
  mat : BondMatrix
  herm : mat.IsHermitian
  par : ∀ x y : BondBits, (x.1 != x.2) ≠ (y.1 != y.2) → mat x y = 0
  entry_le : ∀ x y, ‖mat x y‖ ≤ 1

def GenPulse.neg {m : ℕ} (g : GenPulse m) : GenPulse m where
  bond := g.bond
  mat := -g.mat
  herm := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, g.herm.eq]
  par := fun x y h => by simp [g.par x y h]
  entry_le := fun x y => by simp [g.entry_le x y]

def GenPulse.skewMat {m : ℕ} (g : GenPulse m) : FullMatrix m :=
  (-Complex.I) • fullBondBlock g.bond g.mat

lemma GenPulse.skewMat_neg {m : ℕ} (g : GenPulse m) :
    g.neg.skewMat = -g.skewMat := by
  simp only [GenPulse.skewMat, GenPulse.neg, smul_neg, neg_smul]
  ext x y; simp only [fullBondBlock, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma GenPulse.skewMat_mem_su {m : ℕ} (hm : 0 < m) (g : GenPulse m)
    (htr : ∀ p : Bool, ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p),
      fullBondBlock g.bond g.mat x x = 0) :
    g.skewMat ∈ suSubspace m := by
  have hblk_herm : (fullBondBlock g.bond g.mat).IsHermitian := by
    ext x y; simp only [fullBondBlock, Matrix.conjTranspose_apply]
    by_cases h : ∀ i : Fin m, i ≠ ⟨g.bond.val, by omega⟩ → i ≠ ⟨g.bond.val + 1, by omega⟩ → x i = y i
    · have h' : ∀ i : Fin m, i ≠ ⟨g.bond.val, by omega⟩ → i ≠ ⟨g.bond.val + 1, by omega⟩ → y i = x i :=
        fun i h1 h2 => (h i h1 h2).symm
      rw [if_pos h', if_pos h]
      exact congrFun (congrFun g.herm.eq _) _
    · have h' : ¬ ∀ i : Fin m, i ≠ ⟨g.bond.val, by omega⟩ → i ≠ ⟨g.bond.val + 1, by omega⟩ → y i = x i :=
        fun hc => h fun i h1 h2 => (hc i h1 h2).symm
      rw [if_neg h', if_neg h, star_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [GenPulse.skewMat, Matrix.conjTranspose_smul, hblk_herm.eq]
  · intro x y hp
    simp only [GenPulse.skewMat, fullBondBlock, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · have hbp : (x ⟨g.bond.val, by omega⟩ != x ⟨g.bond.val + 1, by omega⟩) ≠
          (y ⟨g.bond.val, by omega⟩ != y ⟨g.bond.val + 1, by omega⟩) := by
        intro heq; apply hp
        have hsum_eq : (∑ i : Fin m, if x i then (1 : ℕ) else 0) % 2 =
            (∑ i : Fin m, if y i then (1 : ℕ) else 0) % 2 := by
          let i1 : Fin m := ⟨g.bond.val, by omega⟩
          let i2 : Fin m := ⟨g.bond.val + 1, by omega⟩
          have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
          have hsplit : ∀ f : Fin m → ℕ, ∑ i : Fin m, f i =
              f i1 + f i2 + ∑ i ∈ (Finset.univ.erase i1).erase i2, f i := fun f => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩), add_assoc]
          rw [hsplit, hsplit]
          have hrest : (∑ i ∈ (Finset.univ.erase i1).erase i2, if x i then 1 else 0) =
              ∑ i ∈ (Finset.univ.erase i1).erase i2, if y i then 1 else 0 :=
            Finset.sum_congr rfl fun i hi => by
              rw [h i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)]
          rw [hrest]
          cases hx1 : x i1 <;> cases hx2 : x i2 <;> cases hy1 : y i1 <;> cases hy2 : y i2 <;>
            simp [i1, i2, hx1, hx2, hy1, hy2] at heq ⊢ <;> omega
        unfold spinParity; simp only [hsum_eq]
      rw [g.par _ _ hbp, mul_zero]
    · simp
  · simp [GenPulse.skewMat, ← Finset.mul_sum, htr false]
  · simp [GenPulse.skewMat, ← Finset.mul_sum, htr true]

def genIsBase {m : ℕ} (hm : 3 ≤ m) (g : GenPulse m) : Prop :=
  (g.mat = bondZ0 ∨ g.mat = -bondZ0) ∨
  (g.mat = bondZ1 ∨ g.mat = -bondZ1) ∨
  (g.mat = bondXX ∨ g.mat = -bondXX) ∨
  (g.bond.val = 0 ∧ (g.mat = bondZZ ∨ g.mat = -bondZZ))

def baseGenSet (m : ℕ) (hm : 3 ≤ m) : Set (FullMatrix m) :=
  {A | ∃ g : GenPulse m, genIsBase hm g ∧ A = g.skewMat}

lemma baseGenSet_neg {m : ℕ} {hm : 3 ≤ m} {A : FullMatrix m} (hA : A ∈ baseGenSet m hm) :
    -A ∈ baseGenSet m hm := by
  obtain ⟨g, hg, rfl⟩ := hA
  refine ⟨g.neg, ?_, g.skewMat_neg.symm⟩
  dsimp only [GenPulse.neg, genIsBase] at hg ⊢
  rcases hg with (h | h) | (h | h) | (h | h) | ⟨hb, h | h⟩
  · exact Or.inl (Or.inr (by rw [h]))
  · exact Or.inl (Or.inl (by rw [h, neg_neg]))
  · exact Or.inr (Or.inl (Or.inr (by rw [h])))
  · exact Or.inr (Or.inl (Or.inl (by rw [h, neg_neg])))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (by rw [h]))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (by rw [h, neg_neg]))))
  · exact Or.inr (Or.inr (Or.inr ⟨hb, Or.inr (by rw [h])⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hb, Or.inl (by rw [h, neg_neg])⟩))

structure PulseWord (m : ℕ) (hm : 3 ≤ m) where
  list : List (ℝ × {g : GenPulse m // genIsBase hm g})
  pos : ∀ p ∈ list, 0 < p.1

def PulseWord.totalTime {m : ℕ} {hm : 3 ≤ m} (w : PulseWord m hm) : ℝ :=
  (w.list.map Prod.fst).sum

def PulseWord.unitary {m : ℕ} {hm : 3 ≤ m} (w : PulseWord m hm) : FullMatrix m :=
  (w.list.map fun p => NormedSpace.exp ((p.1 : ℂ) • p.2.val.skewMat)).prod

def PulseWord.inv {m : ℕ} {hm : 3 ≤ m} (w : PulseWord m hm) : PulseWord m hm where
  list := w.list.reverse.map fun p => (p.1, ⟨p.2.val.neg, by
    have hg := p.2.property
    dsimp only [GenPulse.neg, genIsBase] at hg ⊢
    rcases hg with (h | h) | (h | h) | (h | h) | ⟨hb, h | h⟩
    · exact Or.inl (Or.inr (by rw [h]))
    · exact Or.inl (Or.inl (by rw [h, neg_neg]))
    · exact Or.inr (Or.inl (Or.inr (by rw [h])))
    · exact Or.inr (Or.inl (Or.inl (by rw [h, neg_neg])))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (by rw [h]))))
    · exact Or.inr (Or.inr (Or.inl (Or.inl (by rw [h, neg_neg]))))
    · exact Or.inr (Or.inr (Or.inr ⟨hb, Or.inr (by rw [h])⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hb, Or.inl (by rw [h, neg_neg])⟩))⟩)
  pos := fun p hp => by
    simp only [List.mem_map, List.mem_reverse] at hp
    obtain ⟨q, hq, rfl⟩ := hp; exact w.pos q hq

lemma PulseWord.inv_totalTime {m : ℕ} {hm : 3 ≤ m} (w : PulseWord m hm) :
    w.inv.totalTime = w.totalTime := by
  simp [PulseWord.inv, PulseWord.totalTime, List.map_map, Function.comp_def, List.sum_reverse]

def PulseWord.mul {m : ℕ} {hm : 3 ≤ m} (w₁ w₂ : PulseWord m hm) : PulseWord m hm where
  list := w₁.list ++ w₂.list
  pos := fun p hp => (List.mem_append.mp hp).elim (w₁.pos p) (w₂.pos p)

lemma PulseWord.mul_totalTime {m : ℕ} {hm : 3 ≤ m} (w₁ w₂ : PulseWord m hm) :
    (w₁.mul w₂).totalTime = w₁.totalTime + w₂.totalTime := by
  simp [PulseWord.mul, PulseWord.totalTime, List.map_append, List.sum_append]

lemma PulseWord.mul_unitary {m : ℕ} {hm : 3 ≤ m} (w₁ w₂ : PulseWord m hm) :
    (w₁.mul w₂).unitary = w₁.unitary * w₂.unitary := by
  simp [PulseWord.mul, PulseWord.unitary, List.map_append, List.prod_append]

def PulseWord.one {m : ℕ} {hm : 3 ≤ m} : PulseWord m hm where
  list := []
  pos := fun _ h => by simp at h

def PulseWord.single {m : ℕ} {hm : 3 ≤ m} (t : ℝ) (ht : 0 < t)
    (g : {g : GenPulse m // genIsBase hm g}) : PulseWord m hm where
  list := [(t, g)]
  pos := fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ht

lemma PulseWord.totalTime_nonneg {m : ℕ} {hm : 3 ≤ m} (w : PulseWord m hm) :
    0 ≤ w.totalTime := by
  unfold PulseWord.totalTime
  exact List.sum_nonneg fun r hr => by
    simp only [List.mem_map] at hr; obtain ⟨p, hp, rfl⟩ := hr; exact le_of_lt (w.pos p hp)

/-! ### Matrix exponential bridges (product topology vs operator norm) -/

private lemma matrix_linftyOp_top_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Matrix.linftyOpNormedRing (n := ι) (α := ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Matrix ι ι ℂ)) := by
  let nr := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  have hle_entry : ∀ (A : Matrix ι ι ℂ) (i j : ι), ‖A i j‖ ≤ @Norm.norm _ nr.toNorm A := by
    intro A i j
    letI : NormedRing (Matrix ι ι ℂ) := nr
    rw [Matrix.linfty_opNorm_def]
    have h1 : ‖A i j‖₊ ≤ ∑ k : ι, ‖A i k‖₊ :=
      Finset.single_le_sum (f := fun k : ι => ‖A i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
    have h2 : (∑ k : ι, ‖A i k‖₊) ≤ (Finset.univ : Finset ι).sup fun i' : ι => ∑ k : ι, ‖A i' k‖₊ :=
      Finset.le_sup (f := fun i' : ι => ∑ k : ι, ‖A i' k‖₊) (Finset.mem_univ i)
    exact_mod_cast (h1.trans h2)
  have hle_op : ∀ (A : Matrix ι ι ℂ) (δ : ℝ), 0 ≤ δ → (∀ i j, ‖A i j‖ ≤ δ) →
      @Norm.norm _ nr.toNorm A ≤ (Fintype.card ι : ℝ) * δ := by
    intro A δ hδ hA
    letI : NormedRing (Matrix ι ι ℂ) := nr
    rw [Matrix.linfty_opNorm_def]
    have hsup : ((Finset.univ : Finset ι).sup fun i' : ι => ∑ k : ι, ‖A i' k‖₊) ≤
        ⟨(Fintype.card ι : ℝ) * δ, by positivity⟩ := by
      refine Finset.sup_le fun i _ => ?_
      change ((∑ k : ι, ‖A i k‖₊ : NNReal) : ℝ) ≤ (Fintype.card ι : ℝ) * δ
      rw [NNReal.coe_sum]
      calc ∑ k : ι, (‖A i k‖₊ : ℝ) ≤ ∑ _k : ι, δ := Finset.sum_le_sum fun k _ => hA i k
        _ = (Fintype.card ι : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
    exact_mod_cast hsup
  refine TopologicalSpace.ext_iff.mpr fun s => ⟨fun hs => ?_, fun hs => ?_⟩
  · let s' : Set (ι → ι → ℂ) := s
    have hpi : @IsOpen (ι → ι → ℂ) Pi.topologicalSpace s' := by
      letI : TopologicalSpace (ι → ι → ℂ) := Pi.topologicalSpace
      change IsOpen s'
      rw [isOpen_pi_iff]
      intro A hA
      let A' : Matrix ι ι ℂ := A
      have hopen : ∃ ε > 0, ∀ B : Matrix ι ι ℂ, @Norm.norm _ nr.toNorm (B - A') < ε → B ∈ s := by
        letI : PseudoMetricSpace (Matrix ι ι ℂ) := nr.toPseudoMetricSpace
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hs A' hA
        exact ⟨ε, hε, fun B hB => hb (by simpa [Metric.mem_ball, dist_eq_norm] using hB)⟩
      obtain ⟨ε, hε, hball⟩ := hopen
      let δ : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      refine ⟨Finset.univ, fun i => {row | ∀ j : ι, ‖row j - A i j‖ < δ}, ?_, ?_⟩
      · intro i _
        refine ⟨?_, fun j => by simp [hδ]⟩
        have heq_set : {row : ι → ℂ | ∀ j : ι, ‖row j - A i j‖ < δ} =
            ⋂ j : ι, {row : ι → ℂ | ‖row j - A i j‖ < δ} := by
          ext row; simp
        dsimp only; rw [heq_set]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_lt (continuous_norm.comp ((continuous_apply j).sub continuous_const)) continuous_const
      · intro B hB
        exact hball B (by
          have hbd := hle_op (B - A) δ (le_of_lt hδ) fun i j => le_of_lt (by
            have := hB i (Finset.mem_univ i) j; simpa [Matrix.sub_apply] using this)
          have hlt : (Fintype.card ι : ℝ) * δ < ε := by
            dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
          exact lt_of_le_of_lt hbd hlt)
    exact hpi
  · letI : NormedRing (Matrix ι ι ℂ) := nr
    rw [Metric.isOpen_iff]
    intro A hA
    have hs' : @IsOpen (ι → ι → ℂ) Pi.topologicalSpace s := hs
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hs' A hA
    have hrow : ∀ i : ι, ∃ ε > 0, ∀ r : ι → ℂ, (∀ j : ι, ‖r j - A i j‖ < ε) → (i ∈ I → r ∈ u i) := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨J, v, hv, hsub_i⟩ := isOpen_pi_iff.mp (hu i hi).1 (A i) (hu i hi).2
        by_cases hJ : J.Nonempty
        · choose ε_j hε_j hb_j using fun j : J => Metric.isOpen_iff.mp (hv j.val j.property).1 (A i j.val) (hv j.val j.property).2
          have hneJ : (Finset.univ : Finset J).Nonempty := ⟨⟨hJ.choose, hJ.choose_spec⟩, Finset.mem_univ _⟩
          let ε := (Finset.univ : Finset J).inf' hneJ (fun j => ε_j j)
          refine ⟨ε, (Finset.lt_inf'_iff _).mpr (fun j _ => hε_j j), fun r hr _ => hsub_i fun j hj => ?_⟩
          apply hb_j ⟨j, hj⟩
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_lt_of_le (hr j) (Finset.inf'_le (fun j' : J => ε_j j') (Finset.mem_univ ⟨j, hj⟩))
        · rw [Finset.not_nonempty_iff_eq_empty] at hJ
          exact ⟨1, zero_lt_one, fun r _ _ => hsub_i fun j hj => absurd (hJ ▸ hj) (Finset.notMem_empty j)⟩
      · exact ⟨1, zero_lt_one, fun _ _ h => absurd h hi⟩
    choose ε_i hε_i hball_i using hrow
    by_cases hne : Nonempty ι
    · letI := hne
      let ε := (Finset.univ : Finset ι).inf' Finset.univ_nonempty ε_i
      refine ⟨ε, (Finset.lt_inf'_iff _).mpr (fun i _ => hε_i i), fun B hB => hsub fun i hi => ?_⟩
      apply hball_i i (B i) (fun j => ?_) hi
      have h1 : ‖B i j - A i j‖ ≤ @Norm.norm _ nr.toNorm (B - A) := by
        simpa [Matrix.sub_apply] using hle_entry (B - A) i j
      have h2 : @Norm.norm _ nr.toNorm (B - A) < ε := by
        simpa [dist_eq_norm] using hB
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Finset.inf'_le ε_i (Finset.mem_univ i)))
    · refine ⟨1, zero_lt_one, fun _ _ => hsub fun i _ => absurd ⟨i⟩ hne⟩

private lemma matrix_exp_eq_of_linftyOp (ι : Type*) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing; NormedSpace.exp A) =
      NormedSpace.exp A := by
  have aux : ∀ (t₁ t₂ : TopologicalSpace (Matrix ι ι ℂ))
      (r₁ : @IsTopologicalRing (Matrix ι ι ℂ) t₁ _) (r₂ : @IsTopologicalRing (Matrix ι ι ℂ) t₂ _),
      t₁ = t₂ → @NormedSpace.exp (Matrix ι ι ℂ) _ t₁ r₁ A = @NormedSpace.exp (Matrix ι ι ℂ) _ t₂ r₂ A := by
    intro t₁ t₂ r₁ r₂ heq; subst heq; rfl
  let nr := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  exact aux _ _ (letI := nr; inferInstance) inferInstance (matrix_linftyOp_top_eq ι)

lemma matrix_exp_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  have aux : ∀ (t₁ t₂ : TopologicalSpace (Matrix ι ι ℂ))
      (r₁ : @IsTopologicalRing (Matrix ι ι ℂ) t₁ _) (r₂ : @IsTopologicalRing (Matrix ι ι ℂ) t₂ _),
      t₁ = t₂ → @Continuous _ _ t₁ t₁ (@NormedSpace.exp _ _ t₁ r₁) →
      @Continuous _ _ t₂ t₂ (@NormedSpace.exp _ _ t₂ r₂) := by
    intro t₁ t₂ r₁ r₂ heq hc; subst heq; exact hc
  let nr := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  refine aux _ _ (letI := nr; inferInstance) inferInstance (matrix_linftyOp_top_eq ι) ?_
  letI : NormedRing (Matrix ι ι ℂ) := nr
  letI : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix ι ι ℂ)
  haveI : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℝ (Matrix ι ι ℂ)
  exact NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℂ)

lemma matrix_expSeries_summable_real {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) := by
  have aux : ∀ (t₁ t₂ : TopologicalSpace (Matrix ι ι ℂ)),
      t₁ = t₂ → @Summable _ ℕ _ t₁ (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) (SummationFilter.unconditional ℕ) →
      @Summable _ ℕ _ t₂ (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) (SummationFilter.unconditional ℕ) := by
    intro t₁ t₂ heq hs; subst heq; exact hs
  let nr := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  refine aux _ _ (matrix_linftyOp_top_eq ι) ?_
  letI : NormedRing (Matrix ι ι ℂ) := nr
  letI : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℝ (Matrix ι ι ℂ)
  exact NormedSpace.expSeries_summable' (𝕂 := ℝ) A

lemma matrix_expSeries_summable_complex {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
  have aux : ∀ (t₁ t₂ : TopologicalSpace (Matrix ι ι ℂ)),
      t₁ = t₂ → @Summable _ ℕ _ t₁ (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) (SummationFilter.unconditional ℕ) →
      @Summable _ ℕ _ t₂ (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) (SummationFilter.unconditional ℕ) := by
    intro t₁ t₂ heq hs; subst heq; exact hs
  let nr := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  refine aux _ _ (matrix_linftyOp_top_eq ι) ?_
  letI : NormedRing (Matrix ι ι ℂ) := nr
  letI : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℝ (Matrix ι ι ℂ)
  exact NormedSpace.expSeries_summable' (𝕂 := ℂ) A

section LInfOpAux
local instance (priority := 2000) linftyNACG (ι : Type*) [Fintype ι] [DecidableEq ι] :
    NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
local instance (priority := 2000) linftyACG (ι : Type*) [Fintype ι] [DecidableEq ι] :
    AddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
local instance (priority := 2000) linftyNR (ι : Type*) [Fintype ι] [DecidableEq ι] :
    NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
local instance (priority := 2000) linftyNS (ι : Type*) [Fintype ι] [DecidableEq ι] :
    NormedSpace ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedSpace
local instance (priority := 2000) linftyMod (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Module ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedSpace.toModule
local instance (priority := 2000) linftyNA (ι : Type*) [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
local instance (priority := 2000) linftyTop (ι : Type*) [Fintype ι] [DecidableEq ι] :
    TopologicalSpace (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private lemma matrix_hasDerivAt_exp_smul_entry_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (i j : ι) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B) i j) (B i j) 0 := by
  haveI : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℝ (Matrix ι ι ℂ)
  have h0 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) B 0 := by
    simpa using hasDerivAt_exp_smul_const B (0 : ℝ)
  let ev : Matrix ι ι ℂ →L[ℝ] ℂ := LinearMap.mkContinuous
    { toFun := fun X => X i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 (fun X => by
      rw [one_mul, Matrix.linfty_opNorm_def]
      exact_mod_cast (Finset.single_le_sum (f := fun k : ι => ‖X i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun i' : ι => ∑ k : ι, ‖X i' k‖₊) (Finset.mem_univ i)))
  exact ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0

private lemma matrix_tendsto_conj_exp_slope_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A) - B))
      (𝓝[>] 0) (𝓝 (A * B - B * A)) := by
  haveI : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℝ (Matrix ι ι ℂ)
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const A (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • A)) (-A) 0 := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg 0
    have h1' : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) A (-(0 : ℝ)) := by rwa [neg_zero]
    have hc := h1'.scomp (0 : ℝ) hneg
    simpa [Function.comp_def, neg_one_smul] using hc
  have h3 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A))
      (A * B - B * A) 0 := by
    have hm := (h1.mul_const B).mul h2
    rw [show A * B * NormedSpace.exp ((-(0 : ℝ)) • A) + NormedSpace.exp ((0 : ℝ) • A) * B * (-A) =
        A * B - B * A by simp [sub_eq_add_neg]] at hm
    exact hm
  simpa [smul_eq_mul, neg_smul] using h3.tendsto_slope_zero_right
end LInfOpAux

lemma matrix_hasDerivAt_exp_smul_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (i j : ι) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B) i j) (B i j) 0 := by
  have h := matrix_hasDerivAt_exp_smul_entry_aux B i j
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    (congrFun (congrFun (matrix_exp_eq_of_linftyOp ι (t • B)) i) j).symm)

lemma matrix_tendsto_conj_exp_slope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A) - B))
      (𝓝[>] 0) (𝓝 (A * B - B * A)) := by
  have aux : ∀ (t₁ t₂ : TopologicalSpace (Matrix ι ι ℂ))
      (r₁ : @IsTopologicalRing (Matrix ι ι ℂ) t₁ _) (r₂ : @IsTopologicalRing (Matrix ι ι ℂ) t₂ _),
      t₁ = t₂ →
      Tendsto (fun t : ℝ => t⁻¹ • (@NormedSpace.exp _ _ t₁ r₁ (t • A) * B * @NormedSpace.exp _ _ t₁ r₁ ((-t) • A) - B))
        (𝓝[>] 0) (@nhds _ t₁ (A * B - B * A)) →
      Tendsto (fun t : ℝ => t⁻¹ • (@NormedSpace.exp _ _ t₂ r₂ (t • A) * B * @NormedSpace.exp _ _ t₂ r₂ ((-t) • A) - B))
        (𝓝[>] 0) (@nhds _ t₂ (A * B - B * A)) := by
    intro t₁ t₂ r₁ r₂ heq ht; subst heq; exact ht
  let nr := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  exact aux _ _ (letI := nr; inferInstance) inferInstance (matrix_linftyOp_top_eq ι)
    (matrix_tendsto_conj_exp_slope_aux A B)

private lemma norm_exp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
      add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      zero_add, Complex.one_im, sub_zero]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        (2 * Real.sin (t / 2)) ^ 2 := by
      have hc : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (t / 2)
        have h2 := Real.sin_sq_add_cos_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h1; linarith
      have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have h1 := Real.sin_two_mul (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h1; exact h1
      rw [hc, hs]
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      nlinarith
    have habs : |2 * Real.sin (t / 2)| ≤ |t| := by
      calc |2 * Real.sin (t / 2)| = 2 * |Real.sin (t / 2)| := by rw [abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 2 * |t / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
        _ = |t| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [htrig]
    nlinarith [sq_abs (2 * Real.sin (t / 2)), sq_abs t, abs_nonneg (2 * Real.sin (t / 2)), abs_nonneg t]
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

private lemma matrix_exp_par_preserving {m : ℕ} (A : FullMatrix m)
    (hA : ∀ x y, spinParity x ≠ spinParity y → A x y = 0) :
    ∀ x y, spinParity x ≠ spinParity y → (NormedSpace.exp A) x y = 0 := by
  have hmul_par : ∀ X Y : FullMatrix m,
      (∀ x y, spinParity x ≠ spinParity y → X x y = 0) →
      (∀ x y, spinParity x ≠ spinParity y → Y x y = 0) →
      ∀ x y, spinParity x ≠ spinParity y → (X * Y) x y = 0 := by
    intro X Y hX hY x y hne; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h : spinParity x = spinParity z
    · rw [hY z y (h ▸ hne), mul_zero]
    · rw [hX x z h, zero_mul]
  intro x y hne
  have hpow : ∀ k : ℕ, (A ^ k) x y = 0 := by
    intro k; induction k generalizing x y with
    | zero => simp [Matrix.one_apply, show x ≠ y from fun h => hne (h ▸ rfl)]
    | succ k ih =>
      rw [pow_succ]; exact hmul_par (A ^ k) A (fun u v h => ih u v h) hA x y hne
  have hcont : Continuous (fun X : FullMatrix m => X x y) :=
    (continuous_apply y).comp (continuous_apply x)
  let L : FullMatrix m →ₗ[ℂ] ℂ :=
    ⟨⟨fun X => X x y, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hsum := (matrix_expSeries_summable_complex A).hasSum
  have hsum' := hsum.map L.toAddMonoidHom hcont
  simp only [Function.comp_def] at hsum'
  rw [show NormedSpace.exp A = ∑' n : ℕ, (n.factorial : ℂ)⁻¹ • A ^ n from
    congrFun (NormedSpace.exp_eq_tsum ℂ) A]
  change L.toAddMonoidHom (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • A ^ n) = 0
  rw [← hsum'.tsum_eq]
  have hzero : ∀ n : ℕ, L.toAddMonoidHom ((n.factorial : ℂ)⁻¹ • A ^ n) = 0 := fun n => by
    change ((n.factorial : ℂ)⁻¹ • A ^ n) x y = 0
    simp [Matrix.smul_apply, hpow n]
  rw [tsum_congr hzero, tsum_zero]


lemma exp_neg_mul_exp {m : ℕ} (A : FullMatrix m) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 ∧ NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  constructor
  · rw [← Matrix.exp_add_of_commute (-A) A (Commute.neg_left rfl), neg_add_cancel, NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), add_neg_cancel, NormedSpace.exp_zero]

lemma PulseWord.unitary_mul_inv {m : ℕ} {hm : 3 ≤ m} (w : PulseWord m hm) :
    w.unitary * w.inv.unitary = 1 ∧ w.inv.unitary * w.unitary = 1 := by
  cases w with | mk L hpos =>
  induction L with
  | nil => simp [PulseWord.unitary, PulseWord.inv]
  | cons p ps ih =>
    have hps := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    have hstep := exp_neg_mul_exp ((p.1 : ℂ) • p.2.val.skewMat)
    have heq_neg : (p.1 : ℂ) • p.2.val.neg.skewMat = -((p.1 : ℂ) • p.2.val.skewMat) := by
      rw [GenPulse.skewMat_neg, smul_neg]
    let f := fun q : ℝ × {g : GenPulse m // genIsBase hm g} => NormedSpace.exp ((q.1 : ℂ) • q.2.val.skewMat)
    let g := fun q : ℝ × {g : GenPulse m // genIsBase hm g} => (q.1, (⟨q.2.val.neg, by
      have hg := q.2.property; dsimp only [GenPulse.neg, genIsBase] at hg ⊢
      rcases hg with (h | h) | (h | h) | (h | h) | ⟨hb, h | h⟩
      · exact Or.inl (Or.inr (by rw [h]))
      · exact Or.inl (Or.inl (by rw [h, neg_neg]))
      · exact Or.inr (Or.inl (Or.inr (by rw [h])))
      · exact Or.inr (Or.inl (Or.inl (by rw [h, neg_neg])))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (by rw [h]))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl (by rw [h, neg_neg]))))
      · exact Or.inr (Or.inr (Or.inr ⟨hb, Or.inr (by rw [h])⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hb, Or.inl (by rw [h, neg_neg])⟩))⟩ : {g : GenPulse m // genIsBase hm g}))
    simp only [PulseWord.unitary, PulseWord.inv, List.map_cons, List.prod_cons,
      List.reverse_cons, List.map_append, List.map_nil, List.prod_append, List.prod_nil, mul_one] at hps ⊢
    change (f p * (ps.map f).prod) * (((ps.reverse.map g).map f).prod * f (g p)) = 1 ∧
      (((ps.reverse.map g).map f).prod * f (g p)) * (f p * (ps.map f).prod) = 1
    have hps1 : (ps.map f).prod * ((ps.reverse.map g).map f).prod = 1 := hps.1
    have hps2 : ((ps.reverse.map g).map f).prod * (ps.map f).prod = 1 := hps.2
    have hfg : f (g p) = NormedSpace.exp (-((p.1 : ℂ) • p.2.val.skewMat)) := by
      dsimp only [f, g]; rw [heq_neg]
    constructor
    · rw [mul_assoc (f p), ← mul_assoc (ps.map f).prod, hps1, one_mul, hfg]; exact hstep.2
    · rw [mul_assoc ((ps.reverse.map g).map f).prod, ← mul_assoc (f (g p)), hfg, hstep.1, one_mul]; exact hps2

lemma PulseWord.unitary_conjTranspose {m : ℕ} {hm : 3 ≤ m} (w : PulseWord m hm) :
    w.unitaryᴴ = w.inv.unitary := by
  have hexp_ct : ∀ A : FullMatrix m, Aᴴ = -A → (NormedSpace.exp A)ᴴ = NormedSpace.exp (-A) := fun A hA => by
    rw [← Matrix.exp_conjTranspose, hA]
  cases w with | mk L hpos =>
  induction L with
  | nil => simp [PulseWord.unitary, PulseWord.inv]
  | cons p ps ih =>
    have hskew : ((p.1 : ℂ) • p.2.val.skewMat)ᴴ = -((p.1 : ℂ) • p.2.val.skewMat) := by
      have hblk_herm : (fullBondBlock p.2.val.bond p.2.val.mat).IsHermitian := by
        ext x y; simp only [fullBondBlock, Matrix.conjTranspose_apply]
        by_cases h : ∀ i : Fin m, i ≠ ⟨p.2.val.bond.val, by omega⟩ → i ≠ ⟨p.2.val.bond.val + 1, by omega⟩ → x i = y i
        · have h' : ∀ i : Fin m, i ≠ ⟨p.2.val.bond.val, by omega⟩ → i ≠ ⟨p.2.val.bond.val + 1, by omega⟩ → y i = x i :=
            fun i h1 h2 => (h i h1 h2).symm
          rw [if_pos h', if_pos h]; exact congrFun (congrFun p.2.val.herm.eq _) _
        · have h' : ¬ ∀ i : Fin m, i ≠ ⟨p.2.val.bond.val, by omega⟩ → i ≠ ⟨p.2.val.bond.val + 1, by omega⟩ → y i = x i :=
            fun hc => h fun i h1 h2 => (hc i h1 h2).symm
          rw [if_neg h', if_neg h, star_zero]
      simp [GenPulse.skewMat, Matrix.conjTranspose_smul, hblk_herm.eq]
    have heq_neg : (p.1 : ℂ) • p.2.val.neg.skewMat = -((p.1 : ℂ) • p.2.val.skewMat) := by
      rw [GenPulse.skewMat_neg, smul_neg]
    have hih := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    simp only [PulseWord.unitary, PulseWord.inv, List.map_cons, List.prod_cons,
      Matrix.conjTranspose_mul, List.reverse_cons, List.map_append, List.map_nil,
      List.prod_append, List.prod_nil, mul_one] at hih ⊢
    rw [hih, hexp_ct _ hskew, ← heq_neg]

def reachSpan (m : ℕ) (hm : 3 ≤ m) (s : ℝ) : Submodule ℝ (FullMatrix m) :=
  Submodule.span ℝ
    {X : FullMatrix m | ∃ (w : PulseWord m hm) (g : {g : GenPulse m // genIsBase hm g}),
      w.totalTime < s ∧ X = w.unitary * g.val.skewMat * w.inv.unitary}

def goodDir (m : ℕ) (hm : 3 ≤ m) (X : FullMatrix m) : Prop :=
  ∀ s : ℝ, 0 < s → X ∈ reachSpan m hm s

lemma reachSpan_mono {m : ℕ} {hm : 3 ≤ m} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    reachSpan m hm s₁ ≤ reachSpan m hm s₂ :=
  Submodule.span_mono fun _ ⟨w, g, hw, heq⟩ => ⟨w, g, lt_of_lt_of_le hw h, heq⟩

lemma goodDir_of_base {m : ℕ} {hm : 3 ≤ m} (g : {g : GenPulse m // genIsBase hm g}) :
    goodDir m hm g.val.skewMat := fun s hs =>
  Submodule.subset_span ⟨PulseWord.one, g, by simpa [PulseWord.one, PulseWord.totalTime] using hs,
    by simp [PulseWord.one, PulseWord.inv, PulseWord.unitary]⟩

lemma goodDir_add {m : ℕ} {hm : 3 ≤ m} {X Y : FullMatrix m}
    (hX : goodDir m hm X) (hY : goodDir m hm Y) : goodDir m hm (X + Y) :=
  fun s hs => Submodule.add_mem _ (hX s hs) (hY s hs)

lemma goodDir_smul {m : ℕ} {hm : 3 ≤ m} (r : ℝ) {X : FullMatrix m}
    (hX : goodDir m hm X) : goodDir m hm (r • X) :=
  fun s hs => Submodule.smul_mem _ r (hX s hs)

lemma goodDir_neg {m : ℕ} {hm : 3 ≤ m} {X : FullMatrix m}
    (hX : goodDir m hm X) : goodDir m hm (-X) :=
  fun s hs => Submodule.neg_mem _ (hX s hs)

lemma goodDir_bracket {m : ℕ} {hm : 3 ≤ m}
    {X Y : FullMatrix m} (hX : goodDir m hm X) (hY : goodDir m hm Y) :
    goodDir m hm (X * Y - Y * X) := by
  intro s hs
  have hgen : ∀ (w : PulseWord m hm) (g : {g : GenPulse m // genIsBase hm g}),
      w.totalTime < s / 4 →
      (w.unitary * g.val.skewMat * w.inv.unitary) * Y -
        Y * (w.unitary * g.val.skewMat * w.inv.unitary) ∈ reachSpan m hm s := by
    intro w g hw
    let A := w.unitary * g.val.skewMat * w.inv.unitary
    have hY' := hY (s / 4) (by linarith)
    have hexp_mem : ∀ t : ℝ, 0 < t → t < s / 4 →
        NormedSpace.exp (t • A) * Y * NormedSpace.exp ((-t) • A) ∈ reachSpan m hm s := by
      intro t ht0 ht1
      have hconj_exp : NormedSpace.exp (t • A) =
          w.unitary * NormedSpace.exp (t • g.val.skewMat) * w.inv.unitary := by
        have hunit := w.unitary_mul_inv
        have hsmul : t • A = w.unitary * (t • g.val.skewMat) * w.inv.unitary := by
          simp [A, mul_smul_comm, smul_mul_assoc]
        rw [hsmul]
        let u : (FullMatrix m)ˣ := ⟨w.inv.unitary, w.unitary, hunit.2, hunit.1⟩
        exact Matrix.exp_units_conj' u (t • g.val.skewMat)
      let wt := (w.mul (PulseWord.single t ht0 g)).mul w.inv
      have hwt_time : wt.totalTime < 3 * s / 4 := by
        have h1 : wt.totalTime = w.totalTime + t + w.totalTime := by
          rw [show wt = (w.mul (PulseWord.single t ht0 g)).mul w.inv from rfl,
            PulseWord.mul_totalTime, PulseWord.mul_totalTime, PulseWord.inv_totalTime]
          simp [PulseWord.single, PulseWord.totalTime]
        linarith
      have hwt_u : wt.unitary = NormedSpace.exp (t • A) := by
        rw [hconj_exp]
        rw [show wt = (w.mul (PulseWord.single t ht0 g)).mul w.inv from rfl,
          PulseWord.mul_unitary, PulseWord.mul_unitary]
        simp [PulseWord.single, PulseWord.unitary, Complex.real_smul]
      have hwt_inv : wt.inv.unitary = NormedSpace.exp ((-t) • A) := by
        have hpair := exp_neg_mul_exp (t • A)
        calc wt.inv.unitary = wt.inv.unitary * (wt.unitary * NormedSpace.exp ((-t) • A)) := by
              rw [hwt_u, show (-t) • A = -(t • A) by rw [neg_smul], hpair.2, mul_one]
          _ = (wt.inv.unitary * wt.unitary) * NormedSpace.exp ((-t) • A) := by rw [← mul_assoc]
          _ = NormedSpace.exp ((-t) • A) := by rw [wt.unitary_mul_inv.2, one_mul]
      let f : FullMatrix m →ₗ[ℝ] FullMatrix m :=
        { toFun := fun Z => wt.unitary * Z * wt.inv.unitary
          map_add' := fun _ _ => by simp [mul_add, add_mul]
          map_smul' := fun r Z => by simp [mul_smul_comm, smul_mul_assoc] }
      have hf_mem : ∀ Z ∈ reachSpan m hm (s / 4), f Z ∈ reachSpan m hm s := by
        intro Z hZ
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
        · rintro _ ⟨v, g', hv, rfl⟩
          refine Submodule.subset_span ⟨wt.mul v, g', ?_, ?_⟩
          · rw [PulseWord.mul_totalTime]; have := v.totalTime_nonneg; linarith
          · have hinv_mul : (wt.mul v).inv.unitary = v.inv.unitary * wt.inv.unitary := by
              simp [PulseWord.mul, PulseWord.inv, PulseWord.unitary, List.reverse_append,
                List.map_append, List.prod_append]
            rw [PulseWord.mul_unitary, hinv_mul]
            simp only [f, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
        · simp [Submodule.zero_mem]
        · intro _ _ _ _ h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2
        · intro r _ _ h1; rw [map_smul]; exact Submodule.smul_mem _ r h1
      simpa [f, hwt_u, hwt_inv] using hf_mem Y hY'
    have htend : Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • A) * Y * NormedSpace.exp ((-t) • A) - Y))
        (𝓝[>] 0) (𝓝 (A * Y - Y * A)) :=
      matrix_tendsto_conj_exp_slope A Y
    have hclosed : IsClosed (reachSpan m hm s : Set (FullMatrix m)) :=
      Submodule.closed_of_finiteDimensional _
    refine hclosed.mem_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < s / 4)] with t ht
    exact Submodule.smul_mem _ t⁻¹ (Submodule.sub_mem _ (hexp_mem t ht.1 ht.2)
      (reachSpan_mono (by linarith) hY'))
  have hX' := hX (s / 4) (by linarith)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX'
  · rintro _ ⟨w, g, hw, rfl⟩; exact hgen w g hw
  · simp [Submodule.zero_mem]
  · intro X₁ X₂ _ _ h1 h2
    have : (X₁ + X₂) * Y - Y * (X₁ + X₂) = (X₁ * Y - Y * X₁) + (X₂ * Y - Y * X₂) := by
      simp [add_mul, mul_add]; abel
    rw [this]; exact Submodule.add_mem _ h1 h2
  · intro r X₁ _ h1
    have : (r • X₁) * Y - Y * (r • X₁) = r • (X₁ * Y - Y * X₁) := by
      simp [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [this]; exact Submodule.smul_mem _ r h1

lemma goodDir_majGamma_symmDiff {m : ℕ} {hm : 3 ≤ m} {S T : Finset (Fin (2 * m))}
    (hS : Even S.card) (hT : Even T.card) (hinter : Odd (S ∩ T).card)
    (hgS : goodDir m hm (Complex.I • majGamma S))
    (hgT : goodDir m hm (Complex.I • majGamma T)) :
    goodDir m hm (Complex.I • majGamma (symmDiff S T)) := by
  obtain ⟨r, hr, hcomm⟩ := majGamma_commutator hS hT hinter
  have hr_ne : r ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
  have hbr := goodDir_bracket hgS hgT
  rw [hcomm] at hbr
  have := goodDir_smul r⁻¹ hbr
  have heq_cancel : r⁻¹ • ((r : ℂ) • (Complex.I • majGamma (symmDiff S T))) =
      Complex.I • majGamma (symmDiff S T) := by
    change ((r⁻¹ : ℝ) : ℂ) • ((r : ℂ) • (Complex.I • majGamma (symmDiff S T))) = _
    rw [smul_smul]; simp [hr_ne]
  rwa [heq_cancel] at this

lemma goodDir_majGamma_all {m : ℕ} (hm : 3 ≤ m) (S : Finset (Fin (2 * m)))
    (hS : Even S.card) (hne : S ≠ ∅) (hnu : S ≠ Finset.univ) :
    goodDir m hm (Complex.I • majGamma S) := by
  have hpair_adj : ∀ a : ℕ, (ha : a + 1 < 2 * m) →
      goodDir m hm (Complex.I • majGamma ({⟨a, by omega⟩, ⟨a + 1, ha⟩} : Finset (Fin (2 * m)))) := by
    intro a ha
    have hsort : ({⟨a, by omega⟩, ⟨a + 1, ha⟩} : Finset (Fin (2 * m))).sort (· ≤ ·) =
        [⟨a, by omega⟩, ⟨a + 1, ha⟩] := by
      refine list_eq_of_perm_of_sorted ?_ (Finset.pairwise_sort _ _)
        (List.pairwise_cons.mpr ⟨fun y hy => by
          simp only [List.mem_singleton] at hy; subst hy; simp [Fin.le_def],
          List.pairwise_singleton _ _⟩)
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by simp [Fin.ext_iff])).mpr fun x => by
        simp
    have hcard : ({⟨a, by omega⟩, ⟨a + 1, ha⟩} : Finset (Fin (2 * m))).card = 2 := by
      rw [Finset.card_pair (by simp [Fin.ext_iff])]
    by_cases hev : a % 2 = 0
    · let j : Fin m := ⟨a / 2, by omega⟩
      have hZ := jw_pair_Z j
      have hmon : majMon ({⟨a, by omega⟩, ⟨a + 1, ha⟩} : Finset (Fin (2 * m))) =
          Complex.I • singleSiteOp j pauliZ := by
        unfold majMon; rw [hsort]; simp only [majListProd, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        rw [show (⟨a, by omega⟩ : Fin (2 * m)) = ⟨2 * j.val, by omega⟩ from Fin.ext (by simp [j]; omega),
          show (⟨a + 1, ha⟩ : Fin (2 * m)) = ⟨2 * j.val + 1, by omega⟩ from Fin.ext (by simp [j]; omega)]
        exact hZ
      have hgam : Complex.I • majGamma ({⟨a, by omega⟩, ⟨a + 1, ha⟩} : Finset (Fin (2 * m))) =
          -(Complex.I • singleSiteOp j pauliZ) := by
        unfold majGamma; rw [hcard, show (2 : ℕ) / 2 = 1 by rfl, pow_one, hmon,
          smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [hgam]
      by_cases hj : j.val + 1 < m
      · let g : GenPulse m := ⟨⟨j.val, by omega⟩, bondZ0, bondZ0_herm, bondZ0_par, bondZ0_norm⟩
        have heq : -(Complex.I • singleSiteOp j pauliZ) = g.skewMat := by
          simp [GenPulse.skewMat, g, fullBondBlock_bondZ0, neg_smul]
        rw [heq]; exact goodDir_of_base ⟨g, Or.inl (Or.inl rfl)⟩
      · let g : GenPulse m := ⟨⟨m - 2, by omega⟩, bondZ1, bondZ1_herm, bondZ1_par, bondZ1_norm⟩
        have hj_eq : (⟨(m - 2) + 1, by omega⟩ : Fin m) = j := Fin.ext (by
          have hjm := j.isLt; dsimp only [j] at hjm hj ⊢; omega)
        have heq : -(Complex.I • singleSiteOp j pauliZ) = g.skewMat := by
          simp [GenPulse.skewMat, g, fullBondBlock_bondZ1, hj_eq, neg_smul]
        rw [heq]; exact goodDir_of_base ⟨g, Or.inr (Or.inl (Or.inl rfl))⟩
    · let j : Fin m := ⟨a / 2, by omega⟩
      have hj : j.val + 1 < m := by simp [j]; omega
      have hXX := jw_pair_XX j hj
      have hmon : majMon ({⟨a, by omega⟩, ⟨a + 1, ha⟩} : Finset (Fin (2 * m))) =
          Complex.I • (singleSiteOp j pauliX * singleSiteOp ⟨j.val + 1, hj⟩ pauliX) := by
        unfold majMon; rw [hsort]; simp only [majListProd, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        rw [show (⟨a, by omega⟩ : Fin (2 * m)) = ⟨2 * j.val + 1, by omega⟩ from Fin.ext (by simp [j]; omega),
          show (⟨a + 1, ha⟩ : Fin (2 * m)) = ⟨2 * j.val + 2, by omega⟩ from Fin.ext (by simp [j]; omega)]
        exact hXX
      have hgam : Complex.I • majGamma ({⟨a, by omega⟩, ⟨a + 1, ha⟩} : Finset (Fin (2 * m))) =
          -(Complex.I • (singleSiteOp j pauliX * singleSiteOp ⟨j.val + 1, hj⟩ pauliX)) := by
        unfold majGamma; rw [hcard, show (2 : ℕ) / 2 = 1 by rfl, pow_one, hmon,
          smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [hgam]
      let g : GenPulse m := ⟨⟨j.val, by omega⟩, bondXX, bondXX_herm, bondXX_par, bondXX_norm⟩
      have heq : -(Complex.I • (singleSiteOp j pauliX * singleSiteOp ⟨j.val + 1, hj⟩ pauliX)) = g.skewMat := by
        simp [GenPulse.skewMat, g, fullBondBlock_bondXX, neg_smul]
      rw [heq]; exact goodDir_of_base ⟨g, Or.inr (Or.inr (Or.inl (Or.inl rfl)))⟩
  have hpair_lt : ∀ a b : Fin (2 * m), a < b → goodDir m hm (Complex.I • majGamma {a, b}) := by
    intro a b hab
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b.val = a.val + k + 1 := ⟨b.val - a.val - 1, by omega⟩
    induction k generalizing b with
    | zero =>
      have : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [this]; exact hpair_adj a.val (by omega)
    | succ k ih =>
      let c : Fin (2 * m) := ⟨a.val + k + 1, by omega⟩
      have hac : a < c := by simp [c, Fin.lt_def]
      have h1 := ih c hac (by simp [c])
      have h2 := hpair_adj c.val (by simp [c]; omega)
      have hcb : (⟨c.val + 1, by simp [c]; omega⟩ : Fin (2 * m)) = b := Fin.ext (by simp [c]; omega)
      rw [show (⟨c.val, by simp [c]; omega⟩ : Fin (2 * m)) = c from Fin.ext rfl, hcb] at h2
      have hsd : symmDiff ({a, c} : Finset (Fin (2 * m))) {c, b} = {a, b} := by
        ext x; have hne1 : a ≠ c := ne_of_lt hac
        have hne2 : c ≠ b := by intro he; have := congrArg Fin.val he; simp [c] at this; omega
        have hne3 : a ≠ b := ne_of_lt hab
        by_cases hxa : x = a <;> by_cases hxc : x = c <;> by_cases hxb : x = b <;>
          simp [Finset.mem_symmDiff, hxa, hxc, hxb, hne1, hne2, hne3,
            hne1.symm, hne2.symm, hne3.symm] at *
      have hinter : ({a, c} : Finset (Fin (2 * m))) ∩ {c, b} = {c} := by
        ext x; have hne3 : a ≠ b := ne_of_lt hab
        by_cases hxa : x = a <;> by_cases hxc : x = c <;> by_cases hxb : x = b <;>
          simp [hxa, hxc, hxb, hne3] at *
      rw [← hsd]
      exact goodDir_majGamma_symmDiff
        (by rw [Finset.card_pair (ne_of_lt hac)]; exact ⟨1, rfl⟩)
        (by rw [Finset.card_pair (by simp [c, Fin.ext_iff]; omega)]; exact ⟨1, rfl⟩)
        (by rw [hinter, Finset.card_singleton]; exact ⟨0, rfl⟩)
        h1 h2
  have hpair : ∀ a b : Fin (2 * m), a ≠ b → goodDir m hm (Complex.I • majGamma {a, b}) := fun a b hab => by
    rcases lt_or_gt_of_ne hab with h | h
    · exact hpair_lt a b h
    · rw [Finset.pair_comm]; exact hpair_lt b a h
  have hquad0 : goodDir m hm (Complex.I • majGamma ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (2 * m)))) := by
    let Q0 : Finset (Fin (2 * m)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    have hsort : Q0.sort (· ≤ ·) = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := by
      refine list_eq_of_perm_of_sorted ?_ (Finset.pairwise_sort _ _)
        (by simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq, Fin.le_def, and_true]; norm_num)
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by simp [Fin.ext_iff])).mpr fun x => by
        simp [Q0]
    have hcard : Q0.card = 4 := by
      simp [Q0, Finset.card_insert_of_notMem, Fin.ext_iff]
    have hmon : majMon Q0 = -(singleSiteOp (⟨0, by omega⟩ : Fin m) pauliZ * singleSiteOp (⟨1, by omega⟩ : Fin m) pauliZ) := by
      unfold majMon; rw [hsort]; simp only [majListProd, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
      exact jw_quad_ZZ (by omega)
    have hgam : Complex.I • majGamma Q0 =
        Complex.I • (singleSiteOp ⟨0, by omega⟩ pauliZ * singleSiteOp ⟨1, by omega⟩ pauliZ) := by
      unfold majGamma; rw [hcard, show (4 : ℕ) / 2 = 2 by rfl, Complex.I_sq, hmon,
        neg_one_smul, neg_neg]
    rw [hgam]
    let g : GenPulse m := ⟨⟨0, by omega⟩, bondZZ, bondZZ_herm, bondZZ_par, bondZZ_norm⟩
    have heq : Complex.I • (singleSiteOp ⟨0, by omega⟩ pauliZ * singleSiteOp ⟨1, by omega⟩ pauliZ) =
        g.neg.skewMat := by
      rw [GenPulse.skewMat_neg]; simp [GenPulse.skewMat, g, fullBondBlock_bondZZ, neg_smul]
    rw [heq]
    have hneg_base : genIsBase hm g.neg := Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
    exact goodDir_of_base ⟨g.neg, hneg_base⟩
  have hreplace : ∀ (U : Finset (Fin (2 * m))) (a b : Fin (2 * m)),
      Even U.card → a ∈ U → b ∉ U →
      goodDir m hm (Complex.I • majGamma U) →
      goodDir m hm (Complex.I • majGamma (insert b (U.erase a))) := by
    intro U a b hU ha hb hgU
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have hsd : symmDiff U {a, b} = insert b (U.erase a) := by
      ext x; by_cases hxa : x = a <;> by_cases hxb : x = b <;>
        simp [Finset.mem_symmDiff, hxa, hxb, ha, hb, hab] at *
    have hinter : U ∩ {a, b} = {a} := by
      ext x; by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [hxa, hxb, ha, hb]
    rw [← hsd]
    exact goodDir_majGamma_symmDiff hU
      (by rw [Finset.card_pair hab]; exact ⟨1, rfl⟩)
      (by rw [hinter, Finset.card_singleton]; exact ⟨0, rfl⟩)
      hgU (hpair a b hab)
  have hquad : ∀ U : Finset (Fin (2 * m)), U.card = 4 → goodDir m hm (Complex.I • majGamma U) := by
    intro U hU
    let Q0 : Finset (Fin (2 * m)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    have hQ0_card : Q0.card = 4 := by simp [Q0, Finset.card_insert_of_notMem, Fin.ext_iff]
    suffices h : ∀ k : ℕ, ∀ V : Finset (Fin (2 * m)), V.card = 4 → (V \ U).card = k →
        goodDir m hm (Complex.I • majGamma V) → goodDir m hm (Complex.I • majGamma U) by
      exact h (Q0 \ U).card Q0 hQ0_card rfl hquad0
    intro k; induction k with
    | zero =>
      intro V hV hdiff hgV
      have hsub : V ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
      have heq : V = U := Finset.eq_of_subset_of_card_le hsub (by omega)
      rwa [heq] at hgV
    | succ k ih =>
      intro V hV hdiff hgV
      have hVU_ne : (V \ U).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hVU_ne
      have haV : a ∈ V := (Finset.mem_sdiff.mp ha).1
      have haU : a ∉ U := (Finset.mem_sdiff.mp ha).2
      have hUV_ne : (U \ V).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have := Finset.eq_of_subset_of_card_le hemp (by omega)
        subst this; simp at hdiff
      obtain ⟨b, hb⟩ := hUV_ne
      have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
      have hbV : b ∉ V := (Finset.mem_sdiff.mp hb).2
      let V' := insert b (V.erase a)
      have hV'_card : V'.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hbV]), Finset.card_erase_of_mem haV]; omega
      have hV'_diff : V' \ U = (V \ U).erase a := by
        ext x; simp only [V', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hxa : x = a
        · rw [hxa]; simp only [true_or, not_true_eq_false, false_and, ↓reduceIte,
            Finset.mem_sdiff, haU, haV]
          have hab : a ≠ b := fun he => hbV (he ▸ haV)
          simp [hab]
        · by_cases hxb : x = b
          · subst hxb; simp [hxa, hbU, hbV]
          · simp [hxa, hxb]
      exact ih V' hV'_card (by rw [hV'_diff, Finset.card_erase_of_mem ha]; omega)
        (hreplace V a b (by rw [hV]; exact ⟨2, rfl⟩) haV hbV hgV)
  -- Strong induction on even card ∈ [2, 2m - 2]
  have hmain : ∀ k : ℕ, ∀ U : Finset (Fin (2 * m)),
      U.card = k → Even k → 2 ≤ k → k ≤ 2 * m - 2 →
      goodDir m hm (Complex.I • majGamma U) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro U hcard hev hge hle
      by_cases h2 : k = 2
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hcard.trans h2)
        exact hpair a b hab
      · by_cases h4 : k = 4
        · exact hquad U (hcard.trans h4)
        · have hk6 : 6 ≤ k := by rcases hev with ⟨q, hq⟩; omega
          have hcompl_ne : (Finset.univ \ U).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hUuniv : U = Finset.univ := Finset.eq_univ_of_forall fun x => by
              by_contra hxn; have : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxn⟩
              rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
            rw [hUuniv, Finset.card_univ, Fintype.card_fin] at hcard; omega
          obtain ⟨x, hx⟩ := hcompl_ne
          have hxn : x ∉ U := (Finset.mem_sdiff.mp hx).2
          obtain ⟨A, hAU, hA_card⟩ := Finset.exists_subset_card_eq (s := U) (n := 3) (by omega)
          let B := U \ A
          have hB_card : B.card = k - 3 := by
            have h1 := Finset.card_sdiff_add_card_eq_card hAU
            dsimp only [B]; omega
          let S₁ := insert x A
          let S₂ := insert x B
          have hxA : x ∉ A := fun h => hxn (hAU h)
          have hxB : x ∉ B := fun h => hxn (Finset.mem_sdiff.mp h).1
          have hS₁_card : S₁.card = 4 := by rw [Finset.card_insert_of_notMem hxA, hA_card]
          have hS₂_card : S₂.card = k - 2 := by rw [Finset.card_insert_of_notMem hxB, hB_card]; omega
          have hS₁_good := hquad S₁ hS₁_card
          have hS₂_good := ih (k - 2) (by omega) S₂ hS₂_card
            (by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩) (by omega) (by omega)
          have hsd : symmDiff S₁ S₂ = U := by
            ext y; by_cases hyx : y = x
            · subst hyx; simp [Finset.mem_symmDiff, S₁, S₂, hxn]
            · by_cases hyA : y ∈ A
              · simp [Finset.mem_symmDiff, S₁, S₂, B, hyx, hyA, hAU hyA]
              · simp [Finset.mem_symmDiff, S₁, S₂, B, hyx, hyA]
          have hinter : S₁ ∩ S₂ = {x} := by
            ext y; by_cases hyx : y = x
            · subst hyx; simp [S₁, S₂]
            · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
                S₁, S₂, B, hyx, false_or, iff_false, not_and]
              intro hyA _ hnot; exact hnot hyA
          rw [← hsd]
          exact goodDir_majGamma_symmDiff
            (by rw [hS₁_card]; exact ⟨2, rfl⟩)
            (by rw [hS₂_card]; rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩)
            (by rw [hinter, Finset.card_singleton]; exact ⟨0, rfl⟩)
            hS₁_good hS₂_good
  have hge2 : 2 ≤ S.card := by
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    rcases hS with ⟨q, hq⟩; omega
  have hle2m : S.card ≤ 2 * m - 2 := by
    have hlt : S.card < 2 * m := by
      have h1 := Finset.card_le_univ S; simp only [Fintype.card_fin] at h1
      by_contra hge; have heq : S.card = 2 * m := by omega
      exact hnu (Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using heq))
    rcases hS with ⟨q, hq⟩; omega
  exact hmain S.card S rfl hS hge2 hle2m

lemma suSubspace_le_reachSpan {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (hs : 0 < s) :
    suSubspace m ≤ reachSpan m hm s := by
  refine (suSubspace_le_span_majGamma (by omega)).trans ?_
  refine Submodule.span_le.mpr ?_
  rintro _ hmem
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and] at hmem
  obtain ⟨S, ⟨hS, hne, hnu⟩, rfl⟩ := hmem
  exact goodDir_majGamma_all hm S hS hne hnu s hs

/-! ### Frobenius norm uniqueness and Inverse Function Theorem -/

def frobSq {m : ℕ} (A : FullMatrix m) : ℝ :=
  ∑ x : SpinConfig m, ∑ y : SpinConfig m, ‖A x y‖ ^ 2

lemma frobSq_nonneg {m : ℕ} (A : FullMatrix m) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_eq_zero_iff {m : ℕ} (A : FullMatrix m) : frobSq A = 0 ↔ A = 0 := by
  unfold frobSq
  constructor
  · intro h
    ext x y
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h x (Finset.mem_univ _)
    have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hx y (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
  · intro h; subst h; simp

lemma frobSq_conjTranspose {m : ℕ} (A : FullMatrix m) : frobSq Aᴴ = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    simp [Matrix.conjTranspose_apply]

lemma frobSq_add_le {m : ℕ} (A B : FullMatrix m) :
    frobSq (A + B) ≤ 2 * (frobSq A + frobSq B) := by
  unfold frobSq
  calc ∑ x, ∑ y, ‖A x y + B x y‖ ^ 2
      ≤ ∑ x, ∑ y, (2 * (‖A x y‖ ^ 2 + ‖B x y‖ ^ 2)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have htri := norm_add_le (A x y) (B x y)
        have hsq : ‖A x y + B x y‖ ^ 2 ≤ (‖A x y‖ + ‖B x y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖A x y‖ - ‖B x y‖)]
    _ = 2 * (∑ x, ∑ y, ‖A x y‖ ^ 2 + ∑ x, ∑ y, ‖B x y‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]

lemma frobSq_mul_le {m : ℕ} (A B : FullMatrix m) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  unfold frobSq
  calc ∑ x, ∑ y, ‖(A * B) x y‖ ^ 2
      ≤ ∑ x, ∑ y, (∑ z, ‖A x z‖ ^ 2) * (∑ z, ‖B z y‖ ^ 2) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have h1 : ‖(A * B) x y‖ ≤ ∑ z, ‖A x z‖ * ‖B z y‖ := by
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_mul _ _).le)
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => ‖A x z‖) (fun z => ‖B z y‖)
        nlinarith [norm_nonneg ((A * B) x y)]
    _ = (∑ x, ∑ z, ‖A x z‖ ^ 2) * (∑ z, ∑ y, ‖B z y‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm

lemma frob_trace_re_abs_le {m : ℕ} (A B : FullMatrix m) :
    |(Matrix.trace (Aᴴ * B)).re| ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
  have h1 : |(Matrix.trace (Aᴴ * B)).re| ≤ ∑ x, ∑ y, ‖A y x‖ * ‖B y x‖ := by
    calc |(Matrix.trace (Aᴴ * B)).re| ≤ ‖Matrix.trace (Aᴴ * B)‖ := Complex.abs_re_le_norm _
      _ = ‖∑ x, ∑ y, star (A y x) * B y x‖ := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ ≤ ∑ x, ‖∑ y, star (A y x) * B y x‖ := norm_sum_le _ _
      _ ≤ ∑ x, ∑ y, ‖A y x‖ * ‖B y x‖ := Finset.sum_le_sum fun x _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by simp)
  have hsq : (∑ x : SpinConfig m, ∑ y : SpinConfig m, ‖A y x‖ * ‖B y x‖) ^ 2 ≤
      frobSq A * frobSq B := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SpinConfig m × SpinConfig m))
      (fun p => ‖A p.2 p.1‖) (fun p => ‖B p.2 p.1‖)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
    unfold frobSq
    have hA : ∑ x, ∑ y, ‖A y x‖ ^ 2 = ∑ x, ∑ y, ‖A x y‖ ^ 2 := Finset.sum_comm
    have hB : ∑ x, ∑ y, ‖B y x‖ ^ 2 = ∑ x, ∑ y, ‖B x y‖ ^ 2 := Finset.sum_comm
    rwa [hA, hB] at hcs
  have hle := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul (frobSq_nonneg A)] at hle
  exact h1.trans hle

lemma unitary_eq_of_skew_eq {m : ℕ} {U₁ U₂ : FullMatrix m}
    (hu₁ : U₁ᴴ * U₁ = 1) (hu₁' : U₁ * U₁ᴴ = 1)
    (hu₂ : U₂ᴴ * U₂ = 1) (hu₂' : U₂ * U₂ᴴ = 1)
    (hskew : U₁ - U₁ᴴ = U₂ - U₂ᴴ)
    (hb₁ : frobSq (U₁ - 1) ≤ (1 / 4 : ℝ) ^ 2)
    (hb₂ : frobSq (U₂ - 1) ≤ (1 / 4 : ℝ) ^ 2) :
    U₁ = U₂ := by
  let H₁ := (1 / 2 : ℂ) • (U₁ + U₁ᴴ)
  let H₂ := (1 / 2 : ℂ) • (U₂ + U₂ᴴ)
  let S := (1 / 2 : ℂ) • (U₁ - U₁ᴴ)
  have hU₁ : U₁ = H₁ + S := by
    simp only [H₁, S, ← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num
  have hU₂ : U₂ = H₂ + S := by
    simp only [H₂, S, hskew, ← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num
  have hH₁_sq : H₁ * H₁ = 1 + S * S := by
    have hct₁ : U₁ᴴ = H₁ - S := by
      simp only [H₁, S, ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num
    have hadd : U₁ᴴ * U₁ + U₁ * U₁ᴴ = (2 : ℂ) • 1 := by rw [hu₁, hu₁', two_smul]
    rw [hct₁, hU₁] at hadd
    have hexp : (H₁ - S) * (H₁ + S) + (H₁ + S) * (H₁ - S) = (2 : ℂ) • (H₁ * H₁ - S * S) := by
      simp [mul_add, sub_mul, mul_sub, add_mul, two_smul]; abel
    rw [hexp] at hadd
    have := congrArg (fun X => (1 / 2 : ℂ) • X) hadd
    simp only [smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at this
    rw [show H₁ * H₁ = (H₁ * H₁ - S * S) + S * S by abel, this]
  have hH₂_sq : H₂ * H₂ = 1 + S * S := by
    have hct₂ : U₂ᴴ = H₂ - S := by
      simp only [H₂, S, hskew, ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num
    have hadd : U₂ᴴ * U₂ + U₂ * U₂ᴴ = (2 : ℂ) • 1 := by rw [hu₂, hu₂', two_smul]
    rw [hct₂, hU₂] at hadd
    have hexp : (H₂ - S) * (H₂ + S) + (H₂ + S) * (H₂ - S) = (2 : ℂ) • (H₂ * H₂ - S * S) := by
      simp [mul_add, sub_mul, mul_sub, add_mul, two_smul]; abel
    rw [hexp] at hadd
    have := congrArg (fun X => (1 / 2 : ℂ) • X) hadd
    simp only [smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at this
    rw [show H₂ * H₂ = (H₂ * H₂ - S * S) + S * S by abel, this]
  let D := H₁ - H₂
  let E₁ := H₁ - 1
  let E₂ := H₂ - 1
  have hD_herm : Dᴴ = D := by
    simp [D, H₁, H₂, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, add_comm]
  have hE_bound : ∀ (U : FullMatrix m), frobSq (U - 1) ≤ (1 / 4 : ℝ) ^ 2 →
      frobSq ((1 / 2 : ℂ) • (U + Uᴴ) - 1) ≤ (1 / 4 : ℝ) ^ 2 := by
    intro U hU
    have heq : (1 / 2 : ℂ) • (U + Uᴴ) - 1 = (1 / 2 : ℂ) • ((U - 1) + (U - 1)ᴴ) := by
      ext x y
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    have hsmul : ∀ (X : FullMatrix m), frobSq ((1 / 2 : ℂ) • X) = (1 / 4 : ℝ) * frobSq X := by
      intro X; unfold frobSq
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
      norm_num
    rw [hsmul]
    have := frobSq_add_le (U - 1) (U - 1)ᴴ
    rw [frobSq_conjTranspose] at this
    linarith
  have hE₁_bd := hE_bound U₁ hb₁
  have hE₂_bd := hE_bound U₂ hb₂
  have hD_id : D * H₁ * D + D * D * H₂ = 0 := by
    have : H₁ * D + D * H₂ = 0 := by
      simp only [D, mul_sub, sub_mul]; rw [hH₁_sq, hH₂_sq]; abel
    calc D * H₁ * D + D * D * H₂ = D * (H₁ * D + D * H₂) := by simp [mul_add, mul_assoc]
      _ = 0 := by rw [this, mul_zero]
  have htr0 : (Matrix.trace (D * H₁ * D) + Matrix.trace (D * H₂ * D)).re = 0 := by
    have hcyc : Matrix.trace (D * H₂ * D) = Matrix.trace (D * D * H₂) := by
      rw [Matrix.trace_mul_cycle, mul_assoc]
    rw [hcyc, ← Matrix.trace_add, hD_id, Matrix.trace_zero, Complex.zero_re]
  have hexp_tr : Matrix.trace (D * H₁ * D) + Matrix.trace (D * H₂ * D) =
      (2 : ℂ) * Matrix.trace (Dᴴ * D) +
      Matrix.trace (Dᴴ * (E₁ * D)) + Matrix.trace (Dᴴ * (E₂ * D)) := by
    rw [show H₁ = 1 + E₁ by simp [E₁], show H₂ = 1 + E₂ by simp [E₂], hD_herm]
    simp only [mul_add, add_mul, mul_one, one_mul, mul_assoc, Matrix.trace_add]
    ring
  have htr_DD : (Matrix.trace (Dᴴ * D)).re = frobSq D := by
    unfold frobSq
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hbd_term : ∀ E : FullMatrix m, frobSq E ≤ (1 / 4 : ℝ) ^ 2 →
      |(Matrix.trace (Dᴴ * (E * D))).re| ≤ (1 / 4 : ℝ) * frobSq D := by
    intro E hE
    have h1 := frob_trace_re_abs_le D (E * D)
    have h2 : Real.sqrt (frobSq (E * D)) ≤ Real.sqrt (frobSq E) * Real.sqrt (frobSq D) := by
      rw [← Real.sqrt_mul (frobSq_nonneg E)]; exact Real.sqrt_le_sqrt (frobSq_mul_le E D)
    have h3 : Real.sqrt (frobSq E) ≤ 1 / 4 := by
      have := Real.sqrt_le_sqrt hE; rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] at this
    calc |(Matrix.trace (Dᴴ * (E * D))).re|
        ≤ Real.sqrt (frobSq D) * Real.sqrt (frobSq (E * D)) := h1
      _ ≤ Real.sqrt (frobSq D) * (Real.sqrt (frobSq E) * Real.sqrt (frobSq D)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Real.sqrt (frobSq E) * (Real.sqrt (frobSq D) * Real.sqrt (frobSq D)) := by ring
      _ = Real.sqrt (frobSq E) * frobSq D := by rw [Real.mul_self_sqrt (frobSq_nonneg D)]
      _ ≤ (1 / 4 : ℝ) * frobSq D := mul_le_mul_of_nonneg_right h3 (frobSq_nonneg D)
  rw [hexp_tr] at htr0
  have hre_add : ((2 : ℂ) * Matrix.trace (Dᴴ * D) + Matrix.trace (Dᴴ * (E₁ * D)) +
      Matrix.trace (Dᴴ * (E₂ * D))).re =
      2 * frobSq D + (Matrix.trace (Dᴴ * (E₁ * D))).re + (Matrix.trace (Dᴴ * (E₂ * D))).re := by
    simp [htr_DD]
  rw [hre_add] at htr0
  have hD_zero : frobSq D = 0 := by
    nlinarith [frobSq_nonneg D, (abs_le.mp (hbd_term E₁ hE₁_bd)).1, (abs_le.mp (hbd_term E₂ hE₂_bd)).1]
  have hD_eq : D = 0 := (frobSq_eq_zero_iff D).mp hD_zero
  have hH_eq : H₁ = H₂ := sub_eq_zero.mp hD_eq
  rw [hU₁, hU₂, hH_eq]

def parityBlockProj {m : ℕ} (p : Bool) : FullMatrix m :=
  Matrix.diagonal fun x => if spinParity x = p then (1 : ℂ) else 0

lemma parityBlock_det_exp_eq_one {m : ℕ} (A : FullMatrix m) (p : Bool)
    (hpar : ∀ x y, spinParity x ≠ spinParity y → A x y = 0)
    (htr : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p), A x x = 0) :
    let block (X : FullMatrix m) : Matrix {x : SpinConfig m // spinParity x = p}
        {x : SpinConfig m // spinParity x = p} ℂ := fun x y => X x.val y.val
    (block (NormedSpace.exp A)).det = 1 := by
  intro block
  have hmul : ∀ X Y : FullMatrix m,
      (∀ x y, spinParity x ≠ spinParity y → X x y = 0) →
      block (X * Y) = block X * block Y := by
    intro X Y hX; ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [block, Matrix.mul_apply]
    have hsub : ∑ z : SpinConfig m, X x z * Y z y =
        ∑ z ∈ Finset.univ.filter (fun z : SpinConfig m => spinParity z = p), X x z * Y z y := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [hX x z (by rw [hx]; exact Ne.symm hz), zero_mul]
    rw [hsub]
    symm
    exact Finset.sum_bij (fun z _ => z.val)
      (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hpow_par : ∀ k : ℕ, ∀ x y, spinParity x ≠ spinParity y → (A ^ k) x y = 0 := by
    intro k; induction k with
    | zero =>
      intro x y hne; simp [Matrix.one_apply, show x ≠ y from fun h => hne (h ▸ rfl)]
    | succ k ih =>
      intro x y hne; rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : spinParity x = spinParity z
      · rw [hpar z y (h1 ▸ hne), mul_zero]
      · rw [ih x z h1, zero_mul]
  have hblock_pow : ∀ k : ℕ, block (A ^ k) = (block A) ^ k := by
    intro k; induction k with
    | zero => rw [pow_zero, pow_zero]; ext ⟨x, _⟩ ⟨y, _⟩; by_cases h : x = y <;> simp [block, Matrix.one_apply, Subtype.ext_iff, h]
    | succ k ih => rw [pow_succ, hmul _ _ (hpow_par k), ih, pow_succ]
  have hblock_exp : ∀ t : ℝ, block (NormedSpace.exp (t • A)) = NormedSpace.exp (t • block A) := by
    intro t
    have hcont : Continuous block := by
      refine continuous_pi fun x => continuous_pi fun y => ?_
      exact (continuous_apply y.val).comp (continuous_apply x.val)
    let L : FullMatrix m →ₗ[ℝ] _ := ⟨⟨block, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hsum := (matrix_expSeries_summable_real (t • A)).hasSum
    have hsum' := hsum.map L.toAddMonoidHom hcont
    rw [show NormedSpace.exp (t • A) = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • A) ^ n from
      congrFun (NormedSpace.exp_eq_tsum ℝ) (t • A)]
    rw [show NormedSpace.exp (t • block A) = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • block A) ^ n from
      congrFun (NormedSpace.exp_eq_tsum ℝ) (t • block A)]
    change L.toAddMonoidHom (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) = _
    rw [← hsum'.tsum_eq]
    congr 1; funext k
    simp only [LinearMap.toAddMonoidHom_coe, L, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_pow]
    change (k.factorial : ℝ)⁻¹ • (t ^ k • block (A ^ k)) =
      (k.factorial : ℝ)⁻¹ • (t ^ k • (block A) ^ k)
    rw [hblock_pow k]
  let B := block A
  have hB_tr : Matrix.trace B = 0 := by
    change ∑ x : {x : SpinConfig m // spinParity x = p}, A x.val x.val = 0
    rw [Finset.sum_bij (s := Finset.univ) (t := Finset.univ.filter (fun x : SpinConfig m => spinParity x = p))
      (g := fun x => A x x) (fun x _ => x.val)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)]
    exact htr
  let f : ℝ → ℂ := fun t => (NormedSpace.exp (t • B)).det
  have hf_mul : ∀ s t : ℝ, f (s + t) = f s * f t := fun s t => by
    simp only [f, add_smul]
    rw [Matrix.exp_add_of_commute (s • B) (t • B) (Commute.smul_left (Commute.smul_right rfl _) _),
      Matrix.det_mul]
  have hf_deriv0 : HasDerivAt f 0 0 := by
    have hdet_eq : ∀ t : ℝ, f t =
        ∑ σ : Equiv.Perm {x : SpinConfig m // spinParity x = p},
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, NormedSpace.exp (t • B) (σ i) i := by
      intro t; simp only [f, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    have hentry : ∀ i j, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B) i j) (B i j) 0 :=
      fun i j => matrix_hasDerivAt_exp_smul_entry B i j
    have hterm : ∀ σ : Equiv.Perm {x : SpinConfig m // spinParity x = p},
        HasDerivAt (fun t : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, NormedSpace.exp (t • B) (σ i) i)
          (if σ = 1 then Matrix.trace B else 0) 0 := by
      intro σ
      have hprod := HasDerivAt.finset_prod (u := Finset.univ)
        (f := fun i t => NormedSpace.exp (t • B) (σ i) i)
        (f' := fun i => B (σ i) i) (x := 0) (fun i _ => hentry (σ i) i)
      have hmul' := hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
      convert hmul' using 1
      · funext t; simp [Finset.prod_apply]
      have hexp0 : NormedSpace.exp ((0 : ℝ) • B) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
      simp only [hexp0, Matrix.one_apply]
      by_cases h1 : σ = 1
      · subst h1; simp [Matrix.trace, Matrix.diag]
      · simp only [h1, ↓reduceIte]
        have ⟨i₁, hi₁⟩ : ∃ i, σ i ≠ i := by
          by_contra hall; push Not at hall; exact h1 (Equiv.ext hall)
        have hbij_ne : ∃ i₂, i₂ ≠ i₁ ∧ σ i₂ ≠ i₂ := by
          by_contra hall; push Not at hall
          have hinj : σ (σ i₁) = σ i₁ := by
            by_cases h : σ i₁ = i₁
            · exact absurd h hi₁
            · exact hall (σ i₁) h
          exact hi₁ (σ.injective hinj)
        obtain ⟨i₂, h12, hi₂⟩ := hbij_ne
        suffices hsum : ∑ i, (∏ j ∈ Finset.univ.erase i, (if σ j = j then (1 : ℂ) else 0)) * B (σ i) i = 0 by
          simp only [smul_eq_mul]; rw [hsum, mul_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h : i = i₁
        · rw [h]
          have hz : ∏ j ∈ Finset.univ.erase i₁, (if σ j = j then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h12, Finset.mem_univ _⟩) (by simp [hi₂])
          simp [hz]
        · have hz : ∏ j ∈ Finset.univ.erase i, (if σ j = j then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩) (by simp [hi₁])
          simp [hz]
    have hsum_d := HasDerivAt.sum (u := Finset.univ) (fun σ _ => hterm σ)
    have heq_f : f = fun t => ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, NormedSpace.exp (t • B) (σ i) i :=
      funext hdet_eq
    rw [heq_f]
    convert hsum_d using 1
    · funext t; simp [Finset.sum_apply]
    rw [Finset.sum_eq_single 1]
    · simp only [↓reduceIte, hB_tr]
    · intro σ _ hne; rw [if_neg hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hshift : (fun s => f (t + s)) = fun s => f t * f s := funext (hf_mul t)
    have h1 := hf_deriv0.const_mul (f t)
    rw [mul_zero, show (0 : ℝ) = t - t by ring] at h1
    have h2 : HasDerivAt (fun u => f t * f (u - t)) 0 t := by
      have hsub : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id' t).sub_const t
      have h1' : HasDerivAt (fun s : ℝ => f t * f s) 0 ((fun u : ℝ => u - t) t) := by
        simpa [sub_self] using h1
      have hc := HasDerivAt.scomp (h := fun u : ℝ => u - t) t h1' hsub
      rw [smul_zero] at hc
      exact hc
    have heq : (fun u => f t * f (u - t)) = f := by
      funext u; rw [← hf_mul t (u - t), add_sub_cancel]
    rwa [heq] at h2
  have hconst : f 1 = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hf_deriv t).differentiableAt) (fun t => (hf_deriv t).deriv) 1 0
  have hf1 : f 1 = (block (NormedSpace.exp A)).det := by
    simp only [f, one_smul, B]; rw [show block (NormedSpace.exp A) = NormedSpace.exp (block A) by
      simpa only [one_smul] using hblock_exp 1]
  have hf0 : f 0 = 1 := by simp [f]
  rw [← hf1, hconst, hf0]

lemma spinParity_flip_two {m : ℕ} {i j : Fin m} (hij : i ≠ j) (x : SpinConfig m) :
    spinParity (Function.update (Function.update x i (!(x i))) j (!(x j))) = spinParity x := by
  let y := Function.update x i (!(x i))
  let z := Function.update y j (!(x j))
  have hyj : y j = x j := Function.update_of_ne hij.symm _ _
  have h1 := neg_one_pow_flip_sum (S := Finset.univ) (Finset.mem_univ i) (x := y) (y := x)
    (fun k hk => by simp [y, hk]) (by simp [y])
  have h2 := neg_one_pow_flip_sum (S := Finset.univ) (Finset.mem_univ j) (x := z) (y := y)
    (fun k hk => by simp [z, hk]) (by simp [z, hyj])
  have hpow_eq : (-1 : ℂ) ^ (∑ k : Fin m, if z k then (1 : ℕ) else 0) =
      (-1 : ℂ) ^ (∑ k : Fin m, if x k then (1 : ℕ) else 0) := by
    rw [h2, h1, neg_neg]
  have hmod : (∑ k : Fin m, if z k then (1 : ℕ) else 0) % 2 =
      (∑ k : Fin m, if x k then (1 : ℕ) else 0) % 2 := by
    by_contra hne
    have : (∑ k : Fin m, if z k then 1 else 0) % 2 = 0 ∧ (∑ k : Fin m, if x k then 1 else 0) % 2 = 1 ∨
        (∑ k : Fin m, if z k then 1 else 0) % 2 = 1 ∧ (∑ k : Fin m, if x k then 1 else 0) % 2 = 0 := by omega
    rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← Nat.div_add_mod (∑ k, if z k then 1 else 0) 2,
        ← Nat.div_add_mod (∑ k, if x k then 1 else 0) 2, ha, hb, pow_add, pow_add, pow_mul, pow_mul] at hpow_eq
      norm_num at hpow_eq
    · rw [← Nat.div_add_mod (∑ k, if z k then 1 else 0) 2,
        ← Nat.div_add_mod (∑ k, if x k then 1 else 0) 2, ha, hb, pow_add, pow_add, pow_mul, pow_mul] at hpow_eq
      norm_num at hpow_eq
  unfold spinParity; simp only [z, y, hmod]

lemma trace_block_Z_zero {m : ℕ} (hm : 2 ≤ m) (j : Fin m) (p : Bool) :
    ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p),
      singleSiteOp j pauliZ x x = 0 := by
  obtain ⟨k, hjk⟩ : ∃ k : Fin m, j ≠ k :=
    if h : j.val = 0 then ⟨⟨1, by omega⟩, by simp [Fin.ext_iff, h]⟩
    else ⟨⟨0, by omega⟩, by simp [Fin.ext_iff, h]⟩
  let flip : SpinConfig m → SpinConfig m := fun x =>
    Function.update (Function.update x j (!(x j))) k (!(x k))
  have hinv : ∀ x, flip (flip x) = x := fun x => by
    funext i; by_cases hi : i = j
    · subst hi; simp [flip, hjk]
    · by_cases hk : i = k
      · subst hk; simp [flip, hjk.symm]
      · simp [flip, hi, hk]
  have hsum : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p),
      singleSiteOp j pauliZ x x =
      -(∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p),
      singleSiteOp j pauliZ x x) := by
    conv_rhs => rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => flip x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [spinParity_flip_two hjk x]; exact hx
    · intro x₁ _ x₂ _ h; have := congrArg flip h; simpa [hinv] using this
    · intro y hy; refine ⟨flip y, ?_, hinv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [spinParity_flip_two hjk y]; exact hy
    · intro x _; simp only [singleSiteOp, pauliZ, implies_true, ↓reduceIte, flip,
        Function.update_of_ne hjk, Function.update_self]
      cases x j <;> norm_num
  exact eq_zero_of_eq_neg_c hsum

lemma trace_block_ZZ_zero {m : ℕ} (hm : 3 ≤ m) (p : Bool) :
    ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p),
      (singleSiteOp (⟨0, by omega⟩ : Fin m) pauliZ * singleSiteOp (⟨1, by omega⟩ : Fin m) pauliZ) x x = 0 := by
  let j : Fin m := ⟨0, by omega⟩
  let k : Fin m := ⟨2, by omega⟩
  have hjk : j ≠ k := by simp [j, k, Fin.ext_iff]
  let flip : SpinConfig m → SpinConfig m := fun x =>
    Function.update (Function.update x j (!(x j))) k (!(x k))
  have hinv : ∀ x, flip (flip x) = x := fun x => by
    funext i; by_cases hi : i = j
    · subst hi; simp [flip, hjk]
    · by_cases hk : i = k
      · subst hk; simp [flip, hjk.symm]
      · simp [flip, hi, hk]
  have hdiag : ∀ x : SpinConfig m,
      (singleSiteOp (⟨0, by omega⟩ : Fin m) pauliZ * singleSiteOp (⟨1, by omega⟩ : Fin m) pauliZ) x x =
        (if x ⟨0, by omega⟩ then (-1 : ℂ) else 1) * (if x ⟨1, by omega⟩ then (-1 : ℂ) else 1) := by
    intro x; rw [← fullBondBlock_bondZZ (⟨0, by omega⟩ : Fin (m - 1))]
    simp only [fullBondBlock, bondZZ, implies_true, ↓reduceIte]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> norm_num
  have hsum : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p),
      (singleSiteOp (⟨0, by omega⟩ : Fin m) pauliZ * singleSiteOp (⟨1, by omega⟩ : Fin m) pauliZ) x x =
      -(∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p),
      (singleSiteOp (⟨0, by omega⟩ : Fin m) pauliZ * singleSiteOp (⟨1, by omega⟩ : Fin m) pauliZ) x x) := by
    conv_rhs => rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => flip x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [spinParity_flip_two hjk x]; exact hx
    · intro x₁ _ x₂ _ h; have := congrArg flip h; simpa [hinv] using this
    · intro y hy; refine ⟨flip y, ?_, hinv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [spinParity_flip_two hjk y]; exact hy
    · intro x _
      rw [hdiag x, hdiag (flip x)]
      have h0 : flip x ⟨0, by omega⟩ = !(x ⟨0, by omega⟩) := by
        simp [flip, j, k, show (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ by simp [Fin.ext_iff]]
      have h1 : flip x ⟨1, by omega⟩ = x ⟨1, by omega⟩ := by
        simp [flip, j, k, show (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff],
          show (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ by simp [Fin.ext_iff]]
      rw [h0, h1]; cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> norm_num
  exact eq_zero_of_eq_neg_c hsum

lemma baseGen_mem_su {m : ℕ} (hm : 3 ≤ m) (g : GenPulse m) (hg : genIsBase hm g) :
    g.skewMat ∈ suSubspace m := by
  refine g.skewMat_mem_su (by omega) fun p => ?_
  have h2m : 2 ≤ m := by omega
  rcases hg with (h | h) | (h | h) | (h | h) | ⟨hb, h | h⟩
  · rw [h, fullBondBlock_bondZ0]; exact trace_block_Z_zero h2m _ p
  · rw [h, show fullBondBlock g.bond (-bondZ0) = -fullBondBlock g.bond bondZ0 by
      ext x y; simp only [fullBondBlock, Matrix.neg_apply]; split_ifs <;> simp,
      fullBondBlock_bondZ0]
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib, trace_block_Z_zero h2m _ p, neg_zero]
  · rw [h, fullBondBlock_bondZ1]; exact trace_block_Z_zero h2m _ p
  · rw [h, show fullBondBlock g.bond (-bondZ1) = -fullBondBlock g.bond bondZ1 by
      ext x y; simp only [fullBondBlock, Matrix.neg_apply]; split_ifs <;> simp,
      fullBondBlock_bondZ1]
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib, trace_block_Z_zero h2m _ p, neg_zero]
  · rw [h]; refine Finset.sum_eq_zero fun x _ => by simp [fullBondBlock, bondXX]
  · rw [h]; refine Finset.sum_eq_zero fun x _ => by simp [fullBondBlock, bondXX]
  · have hb0 : g.bond = ⟨0, by omega⟩ := Fin.ext hb
    rw [hb0, h, fullBondBlock_bondZZ]; exact trace_block_ZZ_zero hm p
  · have hb0 : g.bond = ⟨0, by omega⟩ := Fin.ext hb
    rw [hb0, h, show fullBondBlock ⟨0, by omega⟩ (-bondZZ) = -fullBondBlock ⟨0, by omega⟩ bondZZ by
      ext x y; simp only [fullBondBlock, Matrix.neg_apply]; split_ifs <;> simp,
      fullBondBlock_bondZZ]
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib, trace_block_ZZ_zero hm p, neg_zero]

lemma PulseWord.unitary_par {m : ℕ} {hm : 3 ≤ m} (w : PulseWord m hm) :
    ∀ x y, spinParity x ≠ spinParity y → w.unitary x y = 0 := by
  have hmul_par : ∀ A B : FullMatrix m,
      (∀ x y, spinParity x ≠ spinParity y → A x y = 0) →
      (∀ x y, spinParity x ≠ spinParity y → B x y = 0) →
      ∀ x y, spinParity x ≠ spinParity y → (A * B) x y = 0 := by
    intro A B hA hB x y hne; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h : spinParity x = spinParity z
    · rw [hB z y (h ▸ hne), mul_zero]
    · rw [hA x z h, zero_mul]
  have hexp_par : ∀ A : FullMatrix m,
      (∀ x y, spinParity x ≠ spinParity y → A x y = 0) →
      ∀ x y, spinParity x ≠ spinParity y → (NormedSpace.exp A) x y = 0 := by
    intro A hA x y hne
    have hpow : ∀ k : ℕ, (A ^ k) x y = 0 := by
      intro k; induction k generalizing x y with
      | zero => simp [Matrix.one_apply, show x ≠ y from fun h => hne (h ▸ rfl)]
      | succ k ih =>
        rw [pow_succ]; exact hmul_par (A ^ k) A (fun u v h => ih u v h) hA x y hne
    have hcont : Continuous (fun X : FullMatrix m => X x y) :=
      (continuous_apply y).comp (continuous_apply x)
    let L : FullMatrix m →ₗ[ℝ] ℂ :=
      ⟨⟨fun X => X x y, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hsum := (matrix_expSeries_summable_real A).hasSum
    have hsum' := hsum.map L.toAddMonoidHom hcont
    simp only [Function.comp_def] at hsum'
    rw [show NormedSpace.exp A = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • A ^ n from
      congrFun (NormedSpace.exp_eq_tsum ℝ) A]
    change L.toAddMonoidHom (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • A ^ n) = 0
    rw [← hsum'.tsum_eq]
    have hzero : ∀ n : ℕ, L.toAddMonoidHom ((n.factorial : ℝ)⁻¹ • A ^ n) = 0 := fun n => by
      change ((n.factorial : ℝ)⁻¹ • A ^ n) x y = 0
      simp [Matrix.smul_apply, hpow n]
    rw [tsum_congr hzero, tsum_zero]
  cases w with | mk L hpos =>
  induction L with
  | nil => intro x y hne; simp [PulseWord.unitary, Matrix.one_apply, show x ≠ y from fun h => hne (h ▸ rfl)]
  | cons p ps ih =>
    simp only [PulseWord.unitary, List.map_cons, List.prod_cons]
    refine hmul_par _ _ ?_ (ih fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    refine hexp_par _ fun x y hne => ?_
    have hsu := baseGen_mem_su hm p.2.val p.2.property
    simp [hsu.2.1 x y hne]

lemma PulseWord.det_block_one {m : ℕ} {hm : 3 ≤ m} (w : PulseWord m hm) (p : Bool) :
    let block (X : FullMatrix m) : Matrix {x : SpinConfig m // spinParity x = p}
        {x : SpinConfig m // spinParity x = p} ℂ := fun x y => X x.val y.val
    (block w.unitary).det = 1 := by
  intro block
  have hmul : ∀ X Y : FullMatrix m,
      (∀ x y, spinParity x ≠ spinParity y → X x y = 0) →
      block (X * Y) = block X * block Y := by
    intro X Y hX; ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [block, Matrix.mul_apply]
    have hsub : ∑ z : SpinConfig m, X x z * Y z y =
        ∑ z ∈ Finset.univ.filter (fun z : SpinConfig m => spinParity z = p), X x z * Y z y := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [hX x z (by rw [hx]; exact Ne.symm hz), zero_mul]
    rw [hsub]
    symm
    exact Finset.sum_bij (fun z _ => z.val)
      (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  cases w with | mk L hpos =>
  induction L with
  | nil =>
    simp only [PulseWord.unitary, List.map_nil, List.prod_nil]
    have : block 1 = 1 := by ext ⟨x, _⟩ ⟨y, _⟩; simp [block, Matrix.one_apply, Subtype.ext_iff]
    rw [this, Matrix.det_one]
  | cons q qs ih =>
    have hq_su := baseGen_mem_su hm q.2.val q.2.property
    have hq_par : ∀ x y, spinParity x ≠ spinParity y → ((q.1 : ℂ) • q.2.val.skewMat) x y = 0 :=
      fun x y hne => by simp [hq_su.2.1 x y hne]
    have hq_tr : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p),
        ((q.1 : ℂ) • q.2.val.skewMat) x x = 0 := by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      cases p
      · rw [hq_su.2.2.1, mul_zero]
      · rw [hq_su.2.2.2, mul_zero]
    have hexp_par : ∀ x y, spinParity x ≠ spinParity y →
        (NormedSpace.exp ((q.1 : ℂ) • q.2.val.skewMat)) x y = 0 :=
      (PulseWord.single q.1 (hpos q (List.mem_cons_self ..)) q.2).unitary_par
        |> fun h => by simpa [PulseWord.single, PulseWord.unitary] using h
    have hih := ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr))
    simp only [PulseWord.unitary, List.map_cons, List.prod_cons] at hih ⊢
    rw [hmul _ _ hexp_par, Matrix.det_mul, parityBlock_det_exp_eq_one _ p hq_par hq_tr,
      one_mul, hih]

lemma conj_word_mem_su {m : ℕ} {hm : 3 ≤ m} (w : PulseWord m hm)
    {X : FullMatrix m} (hX : X ∈ suSubspace m) :
    w.unitary * X * w.inv.unitary ∈ suSubspace m := by
  have hct : w.inv.unitary = w.unitaryᴴ := w.unitary_conjTranspose.symm
  have hparU := w.unitary_par
  have hparI := w.inv.unitary_par
  have hpar_mul : ∀ A B : FullMatrix m,
      (∀ x y, spinParity x ≠ spinParity y → A x y = 0) →
      (∀ x y, spinParity x ≠ spinParity y → B x y = 0) →
      ∀ x y, spinParity x ≠ spinParity y → (A * B) x y = 0 := by
    intro A B hA hB x y hne; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h : spinParity x = spinParity z
    · rw [hB z y (h ▸ hne), mul_zero]
    · rw [hA x z h, zero_mul]
  have htr_p : ∀ p : Bool,
      ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p),
        (w.unitary * X * w.inv.unitary) x x = 0 := by
    intro p
    let block (A : FullMatrix m) : Matrix {x : SpinConfig m // spinParity x = p}
        {x : SpinConfig m // spinParity x = p} ℂ := fun x y => A x.val y.val
    have hbmul : ∀ A B : FullMatrix m,
        (∀ x y, spinParity x ≠ spinParity y → A x y = 0) →
        block (A * B) = block A * block B := by
      intro A B hA; ext ⟨x, hx⟩ ⟨y, hy⟩; simp only [block, Matrix.mul_apply]
      have hsub : ∑ z : SpinConfig m, A x z * B z y =
          ∑ z ∈ Finset.univ.filter (fun z : SpinConfig m => spinParity z = p), A x z * B z y := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [hA x z (by rw [hx]; exact Ne.symm hz), zero_mul]
      rw [hsub]; symm
      exact Finset.sum_bij (fun z _ => z.val)
        (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [show ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = p),
          (w.unitary * X * w.inv.unitary) x x =
        ∑ x : {x : SpinConfig m // spinParity x = p}, (w.unitary * X * w.inv.unitary) x.val x.val from
      (Finset.sum_bij (fun x _ => x.val)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm]
    change Matrix.trace (block (w.unitary * X * w.inv.unitary)) = 0
    rw [hbmul _ _ (hpar_mul _ _ hparU hX.2.1), hbmul _ _ hparU,
      Matrix.trace_mul_cycle, ← hbmul _ _ hparI, w.unitary_mul_inv.2]
    have h1 : block 1 = 1 := by ext ⟨x, _⟩ ⟨y, _⟩; simp [block, Matrix.one_apply, Subtype.ext_iff]
    rw [h1, one_mul]
    change ∑ x : {x : SpinConfig m // spinParity x = p}, X x.val x.val = 0
    rw [Finset.sum_bij (s := Finset.univ) (t := Finset.univ.filter (fun x : SpinConfig m => spinParity x = p))
      (g := fun x => X x x) (fun x _ => x.val)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)]
    cases p
    · exact hX.2.2.1
    · exact hX.2.2.2
  refine ⟨?_, hpar_mul _ _ (hpar_mul _ _ hparU hX.2.1) hparI, htr_p false, htr_p true⟩
  rw [hct, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX.1, neg_mul, mul_neg, mul_assoc]

private lemma conj_unitary_pair {m : ℕ} (W I E : FullMatrix m)
    (hWI : W * I = 1 ∧ I * W = 1) (hct : I = Wᴴ) (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1) :
    (W * E * I)ᴴ * (W * E * I) = 1 ∧ (W * E * I) * (W * E * I)ᴴ = 1 := by
  have hIct : Iᴴ = W := by rw [hct, Matrix.conjTranspose_conjTranspose]
  have hWct : Wᴴ = I := hct.symm
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hIct, hWct]
    calc W * (Eᴴ * I) * (W * E * I)
        = W * (Eᴴ * ((I * W) * E)) * I := by simp only [mul_assoc]
      _ = 1 := by rw [hWI.2, one_mul, hE.1, mul_one, hWI.1]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hIct, hWct]
    calc W * E * I * (W * (Eᴴ * I))
        = W * (E * ((I * W) * Eᴴ)) * I := by simp only [mul_assoc]
      _ = 1 := by rw [hWI.2, one_mul, hE.2, mul_one, hWI.1]

private lemma diag_exp_I_unitary {m : ℕ} (f : SpinConfig m → ℝ) :
    let D : FullMatrix m := Matrix.diagonal fun x => Complex.exp ((f x : ℂ) * Complex.I)
    Dᴴ * D = 1 ∧ D * Dᴴ = 1 := by
  intro D
  have hct : Dᴴ = Matrix.diagonal fun x => Complex.exp (-(f x : ℂ) * Complex.I) := by
    ext x y; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
    · simp [h, Ne.symm h]
  constructor
  · rw [hct, Matrix.diagonal_mul_diagonal]
    ext x y; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> [rw [← Complex.exp_add]; rfl]; simp
  · rw [hct, Matrix.diagonal_mul_diagonal]
    ext x y; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> [rw [← Complex.exp_add]; rfl]; simp

private lemma int_eq_zero_of_mul_two_pi_lt {M : ℝ} (hM : 0 < M) {α : ℝ} {k : ℤ}
    (hα : |α| < Real.pi / M) (him : M * α = (k : ℝ) * (2 * Real.pi)) : α = 0 := by
  have h1 : |M * α| < Real.pi := by
    rw [abs_mul, abs_of_pos hM]; have := (lt_div_iff₀ hM).mp hα; linarith
  rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
  have hlt1 : |(k : ℝ)| < 1 / 2 := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [← mul_lt_mul_iff_left₀ h2pi]; linarith
  rw [abs_lt] at hlt1
  have hk0 : k = 0 := by
    have ha : (-1 : ℤ) < k := Int.cast_lt (R := ℝ) |>.mp (by push_cast; linarith [hlt1.1])
    have hb : k < (1 : ℤ) := Int.cast_lt (R := ℝ) |>.mp (by push_cast; linarith [hlt1.2])
    omega
  subst hk0; simp at him
  exact him.resolve_left hM.ne'

section LocalReachOp
@[instance_reducible] local instance (priority := 2000) linftyNR_reach (ι : Type*) [Fintype ι] [DecidableEq ι] :
    NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
@[instance_reducible] local instance (priority := 2000) linftyNA_reach (ι : Type*) [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
@[instance_reducible] local instance (priority := 2000) linftyACG_reach (ι : Type*) [Fintype ι] [DecidableEq ι] :
    AddCommGroup (Matrix ι ι ℂ) := (linftyNR_reach ι).toAddCommGroup
@[instance_reducible] local instance (priority := 2000) linftyMod_reach (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Module ℝ (Matrix ι ι ℂ) := (linftyNA_reach ι).toModule
@[instance_reducible] local instance (priority := 2000) linftyTop_reach (ι : Type*) [Fintype ι] [DecidableEq ι] :
    TopologicalSpace (Matrix ι ι ℂ) := (linftyNR_reach ι).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private lemma local_reachability_op {m : ℕ} (hm : 3 ≤ m) {d : ℕ} (hd_pos : 0 < d)
    (e wU wI gM : Fin d → FullMatrix m)
    (expPi : FullMatrix m → FullMatrix m)
    (hexp_eq : ∀ A, NormedSpace.exp A = expPi A)
    (he_mem_su : ∀ i, e i ∈ suSubspace m)
    (he_eq : ∀ i, e i = wU i * gM i * wI i)
    (hWU : ∀ i, wU i * wI i = 1 ∧ wI i * wU i = 1)
    (hWct : ∀ i, wI i = (wU i)ᴴ)
    (hWpar : ∀ i x y, spinParity x ≠ spinParity y → wU i x y = 0)
    (hIpar : ∀ i x y, spinParity x ≠ spinParity y → wI i x y = 0)
    (hWdet : ∀ i (b : Bool),
      (Matrix.of fun (x y : {x : SpinConfig m // spinParity x = b}) => wU i x.val y.val).det = 1)
    (hIdet : ∀ i (b : Bool),
      (Matrix.of fun (x y : {x : SpinConfig m // spinParity x = b}) => wI i x.val y.val).det = 1)
    (hEpar : ∀ i (t : ℝ) x y, spinParity x ≠ spinParity y → expPi ((t : ℂ) • gM i) x y = 0)
    (hEdet : ∀ i (t : ℝ) (b : Bool),
      (Matrix.of fun (x y : {x : SpinConfig m // spinParity x = b}) =>
        expPi ((t : ℂ) • gM i) x.val y.val).det = 1)
    (hEunit : ∀ i (t : ℝ),
      (expPi ((t : ℂ) • gM i))ᴴ * expPi ((t : ℂ) • gM i) = 1 ∧
      expPi ((t : ℂ) • gM i) * (expPi ((t : ℂ) • gM i))ᴴ = 1)
    (eL_lin : ((Fin d → ℝ) × ℝ × ℝ) ≃ₗ[ℝ] skewParitySubspace m)
    (heL_apply : ∀ p : (Fin d → ℝ) × ℝ × ℝ,
      (eL_lin p).val = (∑ i : Fin d, p.1 i • e i) +
        p.2.1 • (Complex.I • Matrix.diagonal fun x : SpinConfig m => if spinParity x = false then (1 : ℂ) else 0) +
        p.2.2 • (Complex.I • Matrix.diagonal fun x : SpinConfig m => if spinParity x = true then (1 : ℂ) else 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (θ : SpinConfig m → ℝ),
        (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false), θ x = 0) →
        (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true), θ x = 0) →
        (∀ x, |θ x| < ρ) →
        ∃ s : Fin d → ℝ,
          (∀ i, |s i| < 1 / (2 * (d : ℝ))) ∧
          (List.ofFn fun i : Fin d => wU i * expPi ((s i : ℂ) • gM i) * wI i).prod =
            Matrix.diagonal (fun x => Complex.exp ((θ x : ℂ) * Complex.I)) := by
  haveI : CompleteSpace (FullMatrix m) := FiniteDimensional.complete ℝ (FullMatrix m)
  let M : ℕ := 2 ^ (m - 1)
  have hM_pos : 0 < M := Nat.pow_pos (by norm_num)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  let P0 : FullMatrix m := Matrix.diagonal fun x => if spinParity x = false then (1 : ℂ) else 0
  let P1 : FullMatrix m := Matrix.diagonal fun x => if spinParity x = true then (1 : ℂ) else 0
  let Dom := (Fin d → ℝ) × ℝ × ℝ
  let eL : Dom ≃L[ℝ] skewParitySubspace m := eL_lin.toContinuousLinearEquiv
  let W_fn : (Fin d → ℝ) → FullMatrix m := fun s =>
    (List.ofFn fun i : Fin d => wU i * NormedSpace.exp (s i • gM i) * wI i).prod
  have hW_eq_pi : ∀ s : Fin d → ℝ, W_fn s =
      (List.ofFn fun i : Fin d => wU i * expPi ((s i : ℂ) • gM i) * wI i).prod := by
    intro s; simp only [W_fn]; congr 1; apply List.ext_getElem
    · simp
    · intro i hi hi'; simp only [List.getElem_ofFn]
      rw [hexp_eq (s ⟨i, by simp at hi; exact hi⟩ • gM ⟨i, by simp at hi; exact hi⟩),
        show s ⟨i, by simp at hi; exact hi⟩ • gM ⟨i, by simp at hi; exact hi⟩ =
          (s ⟨i, by simp at hi; exact hi⟩ : ℂ) • gM ⟨i, by simp at hi; exact hi⟩ by
          ext x y; simp [Complex.real_smul]]
  have hfac_zero : ∀ i : Fin d, wU i * NormedSpace.exp ((0 : ℝ) • gM i) * wI i = 1 := fun i => by
    rw [zero_smul, NormedSpace.exp_zero, mul_one, (hWU i).1]
  have hW0 : W_fn 0 = 1 := by
    simp only [W_fn]
    suffices h : ∀ L : List (Fin d),
        (L.map fun i => wU i * NormedSpace.exp (((0 : Fin d → ℝ) i) • gM i) * wI i).prod = 1 by
      simpa [List.ofFn_eq_map] using h (List.finRange d)
    intro L; induction L with
    | nil => simp
    | cons i is ih => rw [List.map_cons, List.prod_cons, Pi.zero_apply, hfac_zero i, ih, one_mul]
  let diagPhase : ℝ × ℝ → FullMatrix m := fun α =>
    Matrix.diagonal fun x : SpinConfig m => Complex.exp ((if spinParity x then α.2 else α.1 : ℝ) * Complex.I)
  have hd0 : diagPhase 0 = 1 := by
    ext x y; simp [diagPhase, Matrix.diagonal_apply, Matrix.one_apply]
  let extU : Dom → FullMatrix m := fun p => diagPhase p.2 * W_fn p.1
  let projSkewLin : FullMatrix m →ₗ[ℝ] skewParitySubspace m :=
    { toFun := fun X => ⟨(1 / 2 : ℂ) • Matrix.of (fun x y => if spinParity x = spinParity y then X x y - star (X y x) else 0), by
        constructor
        · ext x y; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
            Matrix.neg_apply, smul_eq_mul, star_mul', star_sub, star_star]
          by_cases h : spinParity x = spinParity y
          · rw [if_pos h.symm, if_pos h]
            simp only [Complex.star_def, one_div, map_inv₀, map_ofNat, map_sub, Complex.conj_conj]
            ring
          · rw [if_neg (fun hs => h hs.symm), if_neg h]; simp
        · intro x y hp; simp [hp]⟩
      map_add' := fun X Y => Subtype.ext <| by
        ext x y; simp only [Submodule.coe_add, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul]
        by_cases h : spinParity x = spinParity y
        · simp only [h, ↓reduceIte, star_add]; ring
        · simp only [h, ↓reduceIte]; ring
      map_smul' := fun r X => Subtype.ext <| by
        ext x y; simp only [Submodule.coe_smul_of_tower, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul, RingHom.id_apply, Complex.real_smul, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        by_cases h : spinParity x = spinParity y
        · simp only [h, ↓reduceIte]; ring
        · simp only [h, ↓reduceIte]; ring }
  let projSkew : FullMatrix m →L[ℝ] skewParitySubspace m :=
    LinearMap.mkContinuous projSkewLin (Fintype.card (SpinConfig m) : ℝ) (fun X => by
      change ‖(projSkewLin X).val‖ ≤ (Fintype.card (SpinConfig m) : ℝ) * ‖X‖
      rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
      change ((Finset.univ.sup fun i => ∑ j, ‖(projSkewLin X).val i j‖₊ : NNReal) : ℝ) ≤
        (Fintype.card (SpinConfig m) : ℝ) * ((Finset.univ.sup fun i => ∑ j, ‖X i j‖₊ : NNReal) : ℝ)
      rw [show (Fintype.card (SpinConfig m) : ℝ) * ((Finset.univ.sup fun i => ∑ j, ‖X i j‖₊ : NNReal) : ℝ) =
        (((Fintype.card (SpinConfig m) : NNReal) * Finset.univ.sup fun i => ∑ j, ‖X i j‖₊ : NNReal) : ℝ) by
        push_cast; rfl]
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ => ?_)
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_natCast]
      have hle : ∀ i j : SpinConfig m, ‖X i j‖ ≤ ((Finset.univ.sup fun i' => ∑ j', ‖X i' j'‖₊ : NNReal) : ℝ) :=
        fun i j => by
          have h1 : ‖X i j‖₊ ≤ ∑ j' : SpinConfig m, ‖X i j'‖₊ :=
            Finset.single_le_sum (f := fun j' => ‖X i j'‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
          have h2 : (∑ j' : SpinConfig m, ‖X i j'‖₊) ≤ Finset.univ.sup fun i' => ∑ j', ‖X i' j'‖₊ :=
            Finset.le_sup (f := fun i' => ∑ j', ‖X i' j'‖₊) (Finset.mem_univ i)
          exact_mod_cast (h1.trans h2)
      calc ∑ y : SpinConfig m, ‖(projSkewLin X).val x y‖
          ≤ ∑ _y : SpinConfig m, ((Finset.univ.sup fun i' => ∑ j', ‖X i' j'‖₊ : NNReal) : ℝ) := by
            refine Finset.sum_le_sum fun y _ => ?_
            dsimp only [projSkewLin, LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, norm_mul,
              show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
            split_ifs
            · calc (1 / 2 : ℝ) * ‖X x y - star (X y x)‖
                  ≤ (1 / 2 : ℝ) * (‖X x y‖ + ‖star (X y x)‖) := by gcongr; exact norm_sub_le _ _
                _ = (1 / 2 : ℝ) * (‖X x y‖ + ‖X y x‖) := by simp
                _ ≤ _ := by linarith [hle x y, hle y x]
            · simp
        _ = (Fintype.card (SpinConfig m) : ℝ) * ((Finset.univ.sup fun i' => ∑ j', ‖X i' j'‖₊ : NNReal) : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul])
  let extSkew : Dom → skewParitySubspace m := fun p => projSkew (extU p)
  have hfactor_deriv : ∀ i : Fin d,
      HasStrictFDerivAt (fun s : Fin d → ℝ => wU i * NormedSpace.exp (s i • gM i) * wI i)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℝ) i) (e i)) 0 := by
    intro i
    have hexp_s : HasStrictFDerivAt (fun t : ℝ => NormedSpace.exp (t • gM i))
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (gM i)) 0 := by
      have hlin := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (gM i)).hasStrictFDerivAt (x := (0 : ℝ))
      have h0 : HasStrictFDerivAt (NormedSpace.exp : FullMatrix m → FullMatrix m)
          (ContinuousLinearMap.id ℝ (FullMatrix m))
          ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (gM i)) 0) := by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := FullMatrix m)
      simpa [Function.comp_def] using h0.comp (0 : ℝ) hlin
    have hcomp := hexp_s.comp (0 : Fin d → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasStrictFDerivAt
    let mulL : FullMatrix m →L[ℝ] FullMatrix m :=
      { toFun := fun X => wU i * X * wI i
        map_add' := fun _ _ => by simp [mul_add, add_mul]
        map_smul' := fun _ _ => by simp [mul_smul_comm, smul_mul_assoc]
        cont := (continuous_const.mul continuous_id).mul continuous_const }
    have hfinal := mulL.hasStrictFDerivAt.comp (0 : Fin d → ℝ) hcomp
    convert hfinal using 1
    · funext s; rfl
    · exact ContinuousLinearMap.ext fun s => by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply, mulL,
          ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          he_eq i, mul_smul_comm, smul_mul_assoc]
  have hW_deriv : HasStrictFDerivAt W_fn
      (∑ i : Fin d, ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℝ) i) (e i)) 0 := by
    have hlist : ∀ L : List (Fin d),
        HasStrictFDerivAt (fun s : Fin d → ℝ =>
          (L.map fun i => wU i * NormedSpace.exp (s i • gM i) * wI i).prod)
          ((L.map fun i => ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℝ) i) (e i)).sum) 0 := by
      intro L; induction L with
      | nil => simpa using hasStrictFDerivAt_const (1 : FullMatrix m) (0 : Fin d → ℝ)
      | cons i is ih =>
        have h1 := hfactor_deriv i
        have hval1 : wU i * NormedSpace.exp (((0 : Fin d → ℝ) i) • gM i) * wI i = 1 := by
          rw [Pi.zero_apply, hfac_zero i]
        have hval2 : (is.map fun j => wU j * NormedSpace.exp (((0 : Fin d → ℝ) j) • gM j) * wI j).prod = 1 := by
          clear h1 ih
          induction is with
          | nil => simp
          | cons j js ihj => rw [List.map_cons, List.prod_cons, Pi.zero_apply, hfac_zero j, ihj, one_mul]
        have hmul := h1.mul' ih
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        convert hmul using 1
        have hval2' : (is.map fun j => wU j * wI j).prod = 1 := by simpa using hval2
        exact ContinuousLinearMap.ext fun s => by
          simp [hval1, hval2', (hWU i).1, add_comm]
    have h := hlist (List.finRange d)
    convert h using 1
    · funext s; simp [W_fn, List.ofFn_eq_map]
    · simp only [Fin.sum_univ_def]
  have hdiag_deriv : HasStrictFDerivAt diagPhase
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (Complex.I • P0)) +
       (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (Complex.I • P1))) 0 := by
    have h0 : HasStrictFDerivAt (fun α : ℝ × ℝ => Complex.exp ((α.1 : ℂ) * Complex.I))
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) Complex.I) 0 := by
      have hlin := (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) Complex.I).hasStrictFDerivAt (x := (0 : ℝ × ℝ))
      have hexp : HasStrictFDerivAt Complex.exp
          (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp 0)))
          ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) Complex.I) 0) := by
        simpa using (Complex.hasStrictDerivAt_exp 0).hasStrictFDerivAt.restrictScalars ℝ
      convert hexp.comp (0 : ℝ × ℝ) hlin using 1
      · funext α; simp [Complex.real_smul]
      · refine ContinuousLinearMap.ext fun α => ?_
        simp [Complex.real_smul, Complex.exp_zero, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply]
    have h1 : HasStrictFDerivAt (fun α : ℝ × ℝ => Complex.exp ((α.2 : ℂ) * Complex.I))
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I) 0 := by
      have hlin := (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I).hasStrictFDerivAt (x := (0 : ℝ × ℝ))
      have hexp : HasStrictFDerivAt Complex.exp
          (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp 0)))
          ((ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I) 0) := by
        simpa using (Complex.hasStrictDerivAt_exp 0).hasStrictFDerivAt.restrictScalars ℝ
      convert hexp.comp (0 : ℝ × ℝ) hlin using 1
      · funext α; simp [Complex.real_smul]
      · refine ContinuousLinearMap.ext fun α => ?_
        simp [Complex.real_smul, Complex.exp_zero, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply]
    let diagMap : (SpinConfig m → ℂ) →L[ℝ] FullMatrix m := LinearMap.mkContinuous
      { toFun := fun v => Matrix.diagonal v
        map_add' := fun _ _ => (Matrix.diagonal_add _ _).symm
        map_smul' := fun r v => Matrix.diagonal_smul r v }
      1 (fun v => by
        rw [one_mul, Matrix.linfty_opNorm_def, show ‖v‖ = (‖v‖₊ : ℝ) from rfl]
        refine NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ => ?_)
        rw [Finset.sum_eq_single x (fun y _ hne => by simp [Matrix.diagonal_apply, Ne.symm hne])
          (fun h => absurd (Finset.mem_univ x) h)]
        change ‖Matrix.diagonal v x x‖ ≤ ‖v‖
        simpa [Matrix.diagonal_apply] using norm_le_pi_norm v x)
    have hvec : HasStrictFDerivAt (fun α : ℝ × ℝ => fun x : SpinConfig m =>
        Complex.exp ((if spinParity x then α.2 else α.1 : ℝ) * Complex.I))
        (ContinuousLinearMap.pi fun x => if spinParity x
          then ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I
          else ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) Complex.I) 0 := by
      refine hasStrictFDerivAt_pi.mpr fun x => ?_
      split_ifs with hx <;> [exact h1; exact h0]
    convert diagMap.hasStrictFDerivAt.comp (0 : ℝ × ℝ) hvec using 1
    · funext α; ext x y
      simp only [Function.comp_apply, diagPhase, diagMap, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply]
    · refine ContinuousLinearMap.ext fun α => Matrix.ext fun x y => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.pi_apply,
        diagMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, P0, P1, Complex.real_smul]
      cases hpx : spinParity x <;> by_cases hxy : x = y <;> simp [hpx, hxy]
  have hextU_deriv : HasStrictFDerivAt extU
      ((skewParitySubspace m).subtypeL.comp eL.toContinuousLinearMap) 0 := by
    have h1 := hdiag_deriv.comp (0 : Dom) (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (ℝ × ℝ)).hasStrictFDerivAt
    have h2 := hW_deriv.comp (0 : Dom) (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (ℝ × ℝ)).hasStrictFDerivAt
    have hmul := h1.mul' h2
    convert hmul using 1
    · funext ⟨s, α0, α1⟩; rfl
    · exact ContinuousLinearMap.ext fun ⟨s, α0, α1⟩ => by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply]
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.add_apply,
          map_zero, hd0, hW0, MulOpposite.op_one, one_smul,
          Submodule.coe_subtypeL', Submodule.subtype_apply]
        rw [show (eL.toContinuousLinearMap (s, α0, α1)).val = (eL_lin (s, α0, α1)).val from rfl,
          heL_apply (s, α0, α1)]
        change (∑ i : Fin d, s i • e i) + α0 • (Complex.I • P0) + α1 • (Complex.I • P1) =
          (∑ i : Fin d, s i • e i) + (α0 • (Complex.I • P0) + α1 • (Complex.I • P1))
        abel
  have hproj_eq_self : ∀ Y : skewParitySubspace m, projSkew Y.val = Y := by
    intro Y; apply Subtype.ext; ext x y
    dsimp only [projSkew, projSkewLin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases h : spinParity x = spinParity y
    · rw [if_pos h]
      have hsk := congrFun (congrFun Y.property.1 x) y
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hsk
      rw [hsk]; ring
    · rw [if_neg h, mul_zero]; exact (Y.property.2 x y h).symm
  have hextSkew_deriv : HasStrictFDerivAt extSkew eL.toContinuousLinearMap 0 := by
    have hcomp := projSkew.hasStrictFDerivAt.comp (0 : Dom) hextU_deriv
    have hlin : projSkew.comp ((skewParitySubspace m).subtypeL.comp eL.toContinuousLinearMap) =
        eL.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun p => hproj_eq_self (eL p)
    rw [← hlin]; exact hcomp
  let φ := hextSkew_deriv.toOpenPartialHomeomorph extSkew
  have h0_src : (0 : Dom) ∈ φ.source := hextSkew_deriv.mem_toOpenPartialHomeomorph_source
  have hφ0 : φ 0 = 0 := by
    apply Subtype.ext; ext x y
    have h0U : extU 0 = 1 := by
      change diagPhase 0 * W_fn 0 = 1; rw [hd0, hW0, one_mul]
    change (projSkew (extU 0)).val x y = 0
    rw [h0U]
    dsimp only [projSkew, projSkewLin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  have hW_unitary : ∀ s : Fin d → ℝ, (W_fn s)ᴴ * W_fn s = 1 ∧ W_fn s * (W_fn s)ᴴ = 1 := by
    intro s
    have hlist_u : ∀ L : List (Fin d),
        let P := (L.map fun i => wU i * expPi ((s i : ℂ) • gM i) * wI i).prod
        Pᴴ * P = 1 ∧ P * Pᴴ = 1 := by
      intro L; induction L with
      | nil => simp
      | cons i is ih =>
        let A := wU i * expPi ((s i : ℂ) • gM i) * wI i
        let B := (is.map fun j => wU j * expPi ((s j : ℂ) • gM j) * wI j).prod
        have hi : Aᴴ * A = 1 ∧ A * Aᴴ = 1 :=
          conj_unitary_pair (wU i) (wI i) (expPi ((s i : ℂ) • gM i)) (hWU i) (hWct i) (hEunit i (s i))
        have hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1 := ih
        change (A * B)ᴴ * (A * B) = 1 ∧ (A * B) * (A * B)ᴴ = 1
        rw [Matrix.conjTranspose_mul]
        constructor
        · calc Bᴴ * Aᴴ * (A * B) = Bᴴ * ((Aᴴ * A) * B) := by simp only [mul_assoc]
            _ = 1 := by rw [hi.1, one_mul, hB.1]
        · calc A * B * (Bᴴ * Aᴴ) = A * ((B * Bᴴ) * Aᴴ) := by simp only [mul_assoc]
            _ = 1 := by rw [hB.2, one_mul, hi.2]
    rw [hW_eq_pi s]
    simpa [List.ofFn_eq_map] using hlist_u (List.finRange d)
  have hextU_unitary : ∀ p : Dom, (extU p)ᴴ * extU p = 1 ∧ extU p * (extU p)ᴴ = 1 := by
    intro p
    have hd_u : (diagPhase p.2)ᴴ * diagPhase p.2 = 1 ∧ diagPhase p.2 * (diagPhase p.2)ᴴ = 1 :=
      diag_exp_I_unitary (fun x => if spinParity x then p.2.2 else p.2.1)
    have hW := hW_unitary p.1
    constructor
    · simp only [extU, Matrix.conjTranspose_mul]
      calc _ = (W_fn p.1)ᴴ * (((diagPhase p.2)ᴴ * diagPhase p.2) * W_fn p.1) := by simp only [mul_assoc]
        _ = 1 := by rw [hd_u.1, one_mul, hW.1]
    · simp only [extU, Matrix.conjTranspose_mul]
      calc _ = diagPhase p.2 * ((W_fn p.1 * (W_fn p.1)ᴴ) * (diagPhase p.2)ᴴ) := by simp only [mul_assoc]
        _ = 1 := by rw [hW.2, one_mul, hd_u.2]
  have hextU_cont : Continuous extU := by
    have hdiag_c : Continuous diagPhase := by
      let diagMap : (SpinConfig m → ℂ) →L[ℝ] FullMatrix m := LinearMap.mkContinuous
        { toFun := fun v => Matrix.diagonal v
          map_add' := fun _ _ => (Matrix.diagonal_add _ _).symm
          map_smul' := fun r v => Matrix.diagonal_smul r v }
        1 (fun v => by
          rw [one_mul, Matrix.linfty_opNorm_def, show ‖v‖ = (‖v‖₊ : ℝ) from rfl]
          refine NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ => ?_)
          rw [Finset.sum_eq_single x (fun y _ hne => by simp [Matrix.diagonal_apply, Ne.symm hne])
            (fun h => absurd (Finset.mem_univ x) h)]
          change ‖Matrix.diagonal v x x‖ ≤ ‖v‖
          simpa [Matrix.diagonal_apply] using norm_le_pi_norm v x)
      exact diagMap.continuous.comp (continuous_pi fun x => by
        cases hpx : spinParity x <;> simp only [hpx, ↓reduceIte, Bool.false_eq_true] <;> fun_prop)
    have hW_c : Continuous W_fn := by
      have hfac_c : ∀ i : Fin d, Continuous (fun s : Fin d → ℝ => wU i * NormedSpace.exp (s i • gM i) * wI i) := by
        intro i
        letI : NormedAlgebra ℚ (FullMatrix m) := NormedAlgebra.restrictScalars ℚ ℝ (FullMatrix m)
        have hexp_c : Continuous (NormedSpace.exp : FullMatrix m → FullMatrix m) :=
          NormedSpace.exp_continuous (𝔸 := FullMatrix m)
        exact (continuous_const.mul (hexp_c.comp ((continuous_apply i).smul continuous_const))).mul continuous_const
      have hlist_c : ∀ L : List (Fin d), Continuous (fun s : Fin d → ℝ =>
          (L.map fun i => wU i * NormedSpace.exp (s i • gM i) * wI i).prod) := by
        intro L; induction L with
        | nil => exact continuous_const
        | cons i is ih => exact (hfac_c i).mul ih
      simpa [W_fn, List.ofFn_eq_map] using hlist_c (List.finRange d)
    exact (hdiag_c.comp continuous_snd).mul (hW_c.comp continuous_fst)
  have hfrob_cont : Continuous (frobSq (m := m)) := by
    have hentry_c : ∀ x y : SpinConfig m, Continuous (fun X : FullMatrix m => ‖X x y‖ ^ 2) := fun x y => by
      let ev : FullMatrix m →L[ℝ] ℂ := LinearMap.mkContinuous
        { toFun := fun X => X x y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        1 (fun X => by
          rw [one_mul, Matrix.linfty_opNorm_def]
          exact_mod_cast (Finset.single_le_sum (f := fun k => ‖X x k‖₊) (fun _ _ => bot_le) (Finset.mem_univ y)).trans
            (Finset.le_sup (f := fun i => ∑ k, ‖X i k‖₊) (Finset.mem_univ x)))
      have hc_ev : Continuous (fun X : FullMatrix m => X x y) :=
        ev.continuous.congr fun X => by dsimp only [ev]; rw [LinearMap.mkContinuous_apply]; rfl
      exact (continuous_pow 2).comp (continuous_norm.comp hc_ev)
    unfold frobSq
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => hentry_c x y
  have hball_frob : ∀ᶠ p : Dom in 𝓝 0, frobSq (extU p - 1) < (1 / 4 : ℝ) ^ 2 := by
    have hc : Continuous (fun p : Dom => frobSq (extU p - 1)) :=
      hfrob_cont.comp (hextU_cont.sub continuous_const)
    have h0 : frobSq (extU 0 - 1) = 0 := by simp [extU, hd0, hW0, frobSq]
    exact hc.continuousAt.eventually (show Set.Iio ((1 / 4 : ℝ) ^ 2) ∈ 𝓝 (frobSq (extU 0 - 1)) by
      rw [h0]; exact Iio_mem_nhds (by norm_num))
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hball_frob
  let ε : ℝ := min ε₁ (min (1 / (2 * (d : ℝ))) (Real.pi / (M : ℝ)))
  have hε_pos : 0 < ε := by positivity
  have hsymm_cont : ContinuousAt φ.symm 0 := by
    rw [← hφ0]; exact φ.continuousAt_symm (φ.map_source h0_src)
  have htgt_nhds : φ.target ∈ 𝓝 (0 : skewParitySubspace m) := by
    rw [← hφ0]; exact φ.open_target.mem_nhds (φ.map_source h0_src)
  have hev_y : ∀ᶠ Y : skewParitySubspace m in 𝓝 0, Y ∈ φ.target ∧ φ.symm Y ∈ Metric.ball (0 : Dom) ε :=
    Filter.inter_mem htgt_nhds (by
      have h0' : φ.symm 0 = 0 := by rw [← hφ0]; exact φ.left_inv h0_src
      exact hsymm_cont.eventually (by rw [h0']; exact Metric.ball_mem_nhds 0 hε_pos))
  obtain ⟨δ_sk, hδ_sk, hball_sk⟩ := Metric.eventually_nhds_iff.mp hev_y
  let ρ : ℝ := min (δ_sk / 2) (1 / (4 * (2 : ℝ) ^ m))
  refine ⟨ρ, by positivity, ?_⟩
  intro θ hθ0 hθ1 hθ_bd
  let V : FullMatrix m := Matrix.diagonal fun x : SpinConfig m => Complex.exp ((θ x : ℂ) * Complex.I)
  have hV_unit : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := diag_exp_I_unitary θ
  have hV_frob : frobSq (V - 1) ≤ (1 / 4 : ℝ) ^ 2 := by
    unfold frobSq
    calc ∑ x : SpinConfig m, ∑ y : SpinConfig m, ‖(V - 1) x y‖ ^ 2
        = ∑ x : SpinConfig m, ‖Complex.exp ((θ x : ℂ) * Complex.I) - 1‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_eq_single x
            (fun y _ hne => by simp [V, Matrix.diagonal_apply, Matrix.one_apply, Ne.symm hne])
            (fun h => absurd (Finset.mem_univ x) h)).trans (by simp [V])
      _ ≤ ∑ _x : SpinConfig m, ρ ^ 2 := Finset.sum_le_sum fun x _ => by
          have := (norm_exp_I_mul_sub_one_le (θ x)).trans (le_of_lt (hθ_bd x))
          nlinarith [norm_nonneg (Complex.exp ((θ x : ℂ) * Complex.I) - 1)]
      _ = (2 : ℝ) ^ m * ρ ^ 2 := by simp [Fintype.card_pi, Fintype.card_bool]
      _ ≤ (2 : ℝ) ^ m * (1 / (4 * (2 : ℝ) ^ m)) ^ 2 := by gcongr; exact min_le_right _ _
      _ ≤ (1 / 4 : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          field_simp; nlinarith
  let Y : skewParitySubspace m := projSkew V
  have hY_dist : dist Y 0 < δ_sk := by
    have hnorm_le : ‖Y.val‖ ≤ ρ := by
      rw [Matrix.linfty_opNorm_def, show ρ = ((⟨ρ, by positivity⟩ : NNReal) : ℝ) from rfl]
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ => ?_)
      change ((∑ y : SpinConfig m, ‖Y.val x y‖₊ : NNReal) : ℝ) ≤ ρ
      rw [NNReal.coe_sum]
      rw [Finset.sum_eq_single x (fun y _ hne => by
        dsimp only [Y, projSkew, projSkewLin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        simp [V, Matrix.diagonal_apply, hne, Ne.symm hne])
        (fun h => absurd (Finset.mem_univ x) h)]
      dsimp only [Y, projSkew, projSkewLin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, V, Matrix.diagonal_apply,
        Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, ← neg_mul]
      change ‖(1 / 2 : ℂ) * (Complex.exp ((θ x : ℂ) * Complex.I) - Complex.exp (-(θ x : ℂ) * Complex.I))‖ ≤ ρ
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have h1 : ‖Complex.exp ((θ x : ℂ) * Complex.I) - Complex.exp (-(θ x : ℂ) * Complex.I)‖ ≤ 2 * |θ x| := by
        calc _ = ‖(Complex.exp ((θ x : ℂ) * Complex.I) - 1) - (Complex.exp (-(θ x : ℂ) * Complex.I) - 1)‖ := by ring_nf
          _ ≤ ‖Complex.exp ((θ x : ℂ) * Complex.I) - 1‖ + ‖Complex.exp (-(θ x : ℂ) * Complex.I) - 1‖ := norm_sub_le _ _
          _ ≤ |θ x| + |-θ x| := add_le_add (norm_exp_I_mul_sub_one_le _) (by simpa using norm_exp_I_mul_sub_one_le (-θ x))
          _ = 2 * |θ x| := by rw [abs_neg]; ring
      linarith [hθ_bd x]
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hnorm_le.trans (min_le_left _ _)) (by linarith)
  have ⟨hY_tgt, hsymm_mem⟩ := hball_sk hY_dist
  let p : Dom := φ.symm Y
  have hp_eq : extSkew p = Y := φ.right_inv hY_tgt
  have hp_ball : dist p 0 < ε := by simpa [Metric.mem_ball] using hsymm_mem
  have hp_frob : frobSq (extU p - 1) ≤ (1 / 4 : ℝ) ^ 2 :=
    le_of_lt (hball₁ (lt_of_lt_of_le hp_ball (min_le_left _ _)))
  have hmul_par : ∀ A B : FullMatrix m,
      (∀ x y, spinParity x ≠ spinParity y → A x y = 0) →
      (∀ x y, spinParity x ≠ spinParity y → B x y = 0) →
      ∀ x y, spinParity x ≠ spinParity y → (A * B) x y = 0 := fun A B hA hB x y hne => by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h : spinParity x = spinParity z
    · rw [hB z y (h ▸ hne), mul_zero]
    · rw [hA x z h, zero_mul]
  have hW_par : ∀ x y, spinParity x ≠ spinParity y → W_fn p.1 x y = 0 := by
    rw [hW_eq_pi p.1]
    have hlist_p : ∀ L : List (Fin d), ∀ x y, spinParity x ≠ spinParity y →
        (L.map fun i => wU i * expPi ((p.1 i : ℂ) • gM i) * wI i).prod x y = 0 := by
      intro L; induction L with
      | nil => intro x y hne; simp [Matrix.one_apply, show x ≠ y from fun h => hne (h ▸ rfl)]
      | cons i is ih =>
        exact hmul_par _ _ (hmul_par _ _ (hmul_par _ _ (hWpar i) (hEpar i (p.1 i))) (hIpar i)) ih
    simpa [List.ofFn_eq_map] using hlist_p (List.finRange d)
  have hskew_eq : extU p - (extU p)ᴴ = V - Vᴴ := by
    have hpar_U : ∀ x y, spinParity x ≠ spinParity y → extU p x y = 0 := fun x y hne => by
      simp only [extU, diagPhase, Matrix.diagonal_mul]; rw [hW_par x y hne, mul_zero]
    have hval := congrArg Subtype.val hp_eq
    ext x y
    have hxy := congrFun (congrFun hval x) y
    dsimp only [extSkew, Y, projSkew, projSkewLin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at hxy
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.sub_apply, Matrix.conjTranspose_apply] at hxy ⊢
    by_cases h : spinParity x = spinParity y
    · simp only [h, ↓reduceIte] at hxy; linear_combination 2 * hxy
    · rw [hpar_U x y h, hpar_U y x (Ne.symm h)]
      simp [V, Matrix.diagonal_apply, show x ≠ y from fun he => h (he ▸ rfl),
        show y ≠ x from fun he => h (he ▸ rfl)]
  have hextU_eq_V : extU p = V :=
    unitary_eq_of_skew_eq (hextU_unitary p).1 (hextU_unitary p).2 hV_unit.1 hV_unit.2
      hskew_eq hp_frob hV_frob
  have hα_zero : ∀ b : Bool, (if b then p.2.2 else p.2.1) = 0 := by
    intro b
    let block (X : FullMatrix m) : Matrix {x : SpinConfig m // spinParity x = b}
        {x : SpinConfig m // spinParity x = b} ℂ := fun x y => X x.val y.val
    have hbmul : ∀ A B : FullMatrix m,
        (∀ x y, spinParity x ≠ spinParity y → A x y = 0) →
        block (A * B) = block A * block B := by
      intro A B hA; ext ⟨x, hx⟩ ⟨y, hy⟩; simp only [block, Matrix.mul_apply]
      have hsub : ∑ z : SpinConfig m, A x z * B z y =
          ∑ z ∈ Finset.univ.filter (fun z : SpinConfig m => spinParity z = b), A x z * B z y := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [hA x z (by rw [hx]; exact Ne.symm hz), zero_mul]
      rw [hsub]; symm
      exact Finset.sum_bij (fun z _ => z.val)
        (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hdet_V : (block V).det = 1 := by
      have hdiag : block V = Matrix.diagonal (fun x : {x : SpinConfig m // spinParity x = b} =>
          Complex.exp ((θ x.val : ℂ) * Complex.I)) := by
        ext ⟨x, _⟩ ⟨y, _⟩; simp [block, V, Matrix.diagonal_apply, Subtype.ext_iff]
      rw [hdiag, Matrix.det_diagonal, ← Complex.exp_sum]
      have hsum : ∑ x : {x : SpinConfig m // spinParity x = b}, (θ x.val : ℂ) * Complex.I = 0 := by
        rw [← Finset.sum_mul, Finset.sum_bij (s := Finset.univ)
          (t := Finset.univ.filter (fun x : SpinConfig m => spinParity x = b))
          (g := fun x => (θ x : ℂ)) (fun x _ => x.val)
          (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl), ← Complex.ofReal_sum]
        cases b <;> [rw [hθ0]; rw [hθ1]] <;> simp
      rw [hsum, Complex.exp_zero]
    have hdet_W : (block (W_fn p.1)).det = 1 := by
      rw [hW_eq_pi p.1]
      have hlist_det : ∀ L : List (Fin d),
          let P := (L.map fun i => wU i * expPi ((p.1 i : ℂ) • gM i) * wI i).prod
          (block P).det = 1 ∧ (∀ x y, spinParity x ≠ spinParity y → P x y = 0) := by
        intro L; induction L with
        | nil =>
          refine ⟨?_, fun x y hne => by simp [Matrix.one_apply, show x ≠ y from fun h => hne (h ▸ rfl)]⟩
          have : block 1 = 1 := by ext ⟨x, _⟩ ⟨y, _⟩; simp [block, Matrix.one_apply]
          simp [this]
        | cons i is ih =>
          have hfp := hmul_par _ _ (hmul_par _ _ (hWpar i) (hEpar i (p.1 i))) (hIpar i)
          have hfd : (block (wU i * expPi ((p.1 i : ℂ) • gM i) * wI i)).det = 1 := by
            rw [hbmul _ _ (hmul_par _ _ (hWpar i) (hEpar i (p.1 i))),
              hbmul _ _ (hWpar i), Matrix.det_mul, Matrix.det_mul,
              show (block (wU i)).det = 1 from hWdet i b,
              show (block (expPi ((p.1 i : ℂ) • gM i))).det = 1 from hEdet i (p.1 i) b,
              show (block (wI i)).det = 1 from hIdet i b, mul_one, mul_one]
          exact ⟨by rw [List.map_cons, List.prod_cons, hbmul _ _ hfp, Matrix.det_mul, hfd, ih.1, mul_one],
            by rw [List.map_cons, List.prod_cons]; exact hmul_par _ _ hfp ih.2⟩
      simpa [List.ofFn_eq_map] using (hlist_det (List.finRange d)).1
    have hdet_d : (block (diagPhase p.2)).det =
        Complex.exp ((((M : ℝ) * (if b then p.2.2 else p.2.1) : ℝ) : ℂ) * Complex.I) := by
      have hdiag : block (diagPhase p.2) = Matrix.diagonal (fun _ : {x : SpinConfig m // spinParity x = b} =>
          Complex.exp (((if b then p.2.2 else p.2.1 : ℝ) : ℂ) * Complex.I)) := by
        ext ⟨x, hx⟩ ⟨y, _⟩; simp [block, diagPhase, Matrix.diagonal_apply, Subtype.ext_iff, hx]
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
        Fintype.card_subtype, card_spinParity_eq (by omega) b, ← Complex.exp_nat_mul]
      congr 1; dsimp only [M]; push_cast; ring
    have hdet_eq : (block (diagPhase p.2)).det = 1 := by
      have hpar_d : ∀ x y, spinParity x ≠ spinParity y → diagPhase p.2 x y = 0 := fun x y hne => by
        simp [diagPhase, Matrix.diagonal_apply, show x ≠ y from fun h => hne (h ▸ rfl)]
      have h := congrArg (fun X => (block X).det) hextU_eq_V
      rw [show extU p = diagPhase p.2 * W_fn p.1 from rfl, hbmul _ _ hpar_d,
        Matrix.det_mul, hdet_W, mul_one, hdet_V] at h
      exact h
    rw [hdet_d, Complex.exp_eq_one_iff] at hdet_eq
    obtain ⟨k, hk⟩ := hdet_eq
    have him : (M : ℝ) * (if b then p.2.2 else p.2.1) = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_mul, sub_zero, zero_add,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at this
      linarith
    have hα_lt : |(if b then p.2.2 else p.2.1)| < Real.pi / (M : ℝ) := by
      have hdist_le : |(if b then p.2.2 else p.2.1)| ≤ dist p 0 := by
        rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
        cases b
        · exact (le_max_left ‖p.2.1‖ ‖p.2.2‖).trans (le_max_right ‖p.1‖ _)
        · exact (le_max_right ‖p.2.1‖ ‖p.2.2‖).trans (le_max_right ‖p.1‖ _)
      exact lt_of_le_of_lt hdist_le (lt_of_lt_of_le hp_ball (le_trans (min_le_right _ _) (min_le_right _ _)))
    exact int_eq_zero_of_mul_two_pi_lt (Nat.cast_pos.mpr hM_pos) hα_lt him
  have hW_eq_V : W_fn p.1 = V := by
    have hd1 : diagPhase p.2 = 1 := by
      ext x y; simp only [diagPhase, Matrix.diagonal_apply, Matrix.one_apply]
      have h0 : p.2.1 = 0 := by simpa using hα_zero false
      have h1 : p.2.2 = 0 := by simpa using hα_zero true
      simp [h0, h1]
    simpa [extU, hd1] using hextU_eq_V
  refine ⟨p.1, fun i => ?_, ?_⟩
  · have hle : |p.1 i| ≤ dist p 0 := by
      rw [dist_zero_right, Prod.norm_def]
      exact (norm_le_pi_norm p.1 i).trans (le_max_left _ _)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hp_ball (le_trans (min_le_right _ _) (min_le_left _ _)))
  · rw [← hW_eq_pi p.1]; exact hW_eq_V
end LocalReachOp

theorem local_reachability (m : ℕ) (hm : 3 ≤ m) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (θ : SpinConfig m → ℝ),
        (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false), θ x = 0) →
        (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true), θ x = 0) →
        (∀ x, |θ x| < ρ) →
        ∃ (steps : ℕ) (dur : Fin steps → ℝ) (h : Fin steps → Fin (m - 1) → BondMatrix),
          (∀ k, 0 < dur k) ∧
          (∑ k, dur k = 1) ∧
          (∀ k b, (h k b).IsHermitian) ∧
          (∀ k b x y, (x.1 != x.2) ≠ (y.1 != y.2) → h k b x y = 0) ∧
          (∀ k b x y, ‖h k b x y‖ ≤ 1) ∧
          ((List.ofFn fun k =>
            NormedSpace.exp ((-(dur k : ℂ) * Complex.I) • ∑ b, fullBondBlock b (h k b))).reverse.prod) =
            Matrix.diagonal (fun x => Complex.exp ((θ x : ℂ) * Complex.I)) := by
  let d := Module.finrank ℝ (suSubspace m)
  have hd_pos : 0 < d := by
    let g : GenPulse m := ⟨⟨0, by omega⟩, bondZ0, bondZ0_herm, bondZ0_par, bondZ0_norm⟩
    have hmem : g.skewMat ∈ suSubspace m := baseGen_mem_su hm g (Or.inl (Or.inl rfl))
    have hne : g.skewMat ≠ 0 := fun hz => by
      have := congrFun (congrFun hz (fun _ => false)) (fun _ => false)
      simp [GenPulse.skewMat, g, fullBondBlock_bondZ0, singleSiteOp, pauliZ] at this
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨g.skewMat, hmem⟩, fun h => hne (congrArg Subtype.val h)⟩
  let η : ℝ := 1 / (4 * (d : ℝ))
  have hη : 0 < η := by positivity
  let genSet : Set (FullMatrix m) :=
    {X | ∃ (w : PulseWord m hm) (g : {g : GenPulse m // genIsBase hm g}),
      w.totalTime < η ∧ X = w.unitary * g.val.skewMat * w.inv.unitary}
  have hgen_sub_su : genSet ⊆ (suSubspace m : Set (FullMatrix m)) := by
    rintro _ ⟨w, g, _, rfl⟩
    exact conj_word_mem_su w (baseGen_mem_su hm g.val g.property)
  have hspan_eq : Submodule.span ℝ genSet = suSubspace m :=
    le_antisymm (Submodule.span_le.mpr hgen_sub_su) (suSubspace_le_reachSpan hm hη)
  obtain ⟨bSet, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ genSet
  have hb_span_su : Submodule.span ℝ bSet = suSubspace m := by rw [hb_span, hspan_eq]
  haveI : Finite bSet := Module.Finite.finite_basis (Module.Basis.span hb_li)
  letI : Fintype bSet := Fintype.ofFinite bSet
  have hcard_b : Fintype.card bSet = d := by
    have hfr := finrank_span_eq_card hb_li
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hb_span_su] at hfr
    exact hfr.symm
  let idx : Fin d ≃ bSet := (Fintype.equivFinOfCardEq hcard_b).symm
  let e : Fin d → FullMatrix m := fun i => (idx i).val
  have he_mem_gen : ∀ i : Fin d, e i ∈ genSet := fun i => hb_sub (idx i).property
  have he_mem_su : ∀ i : Fin d, e i ∈ suSubspace m := fun i => hgen_sub_su (he_mem_gen i)
  let w_of : Fin d → PulseWord m hm := fun i => Classical.choose (he_mem_gen i)
  let g_of : Fin d → {g : GenPulse m // genIsBase hm g} :=
    fun i => Classical.choose (Classical.choose_spec (he_mem_gen i))
  have hw_lt : ∀ i : Fin d, (w_of i).totalTime < η :=
    fun i => (Classical.choose_spec (Classical.choose_spec (he_mem_gen i))).1
  have he_eq : ∀ i : Fin d, e i = (w_of i).unitary * (g_of i).val.skewMat * (w_of i).inv.unitary :=
    fun i => (Classical.choose_spec (Classical.choose_spec (he_mem_gen i))).2
  let M : ℕ := 2 ^ (m - 1)
  have hM_pos : 0 < M := Nat.pow_pos (by norm_num)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  let P0 : FullMatrix m := Matrix.diagonal fun x => if spinParity x = false then (1 : ℂ) else 0
  let P1 : FullMatrix m := Matrix.diagonal fun x => if spinParity x = true then (1 : ℂ) else 0
  let Dom := (Fin d → ℝ) × ℝ × ℝ
  let L_val : Dom →ₗ[ℝ] FullMatrix m :=
    { toFun := fun p => (∑ i : Fin d, p.1 i • e i) +
        p.2.1 • (Complex.I • P0) + p.2.2 • (Complex.I • P1)
      map_add' := fun p q => by
        ext x y
        have h1 : (p + q).1 = fun i => p.1 i + q.1 i := rfl
        have h2 : (p + q).2.1 = p.2.1 + q.2.1 := rfl
        have h3 : (p + q).2.2 = p.2.2 + q.2.2 := rfl
        simp only [h1, h2, h3, add_smul, Finset.sum_add_distrib,
          Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      map_smul' := fun r p => by
        ext x y
        have h1 : (r • p).1 = fun i => r * p.1 i := rfl
        have h2 : (r • p).2.1 = r * p.2.1 := rfl
        have h3 : (r • p).2.2 = r * p.2.2 := rfl
        simp only [h1, h2, h3, RingHom.id_apply, Matrix.add_apply, Matrix.sum_apply,
          Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
        rw [mul_add, mul_add, Finset.mul_sum]
        have hsum_eq : ∑ i : Fin d, (r : ℂ) * ((p.1 i : ℂ) * e i x y) =
            ∑ i : Fin d, (r : ℂ) * (p.1 i : ℂ) * e i x y :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_eq]; ring }
  have hL_mem : ∀ p : Dom, L_val p ∈ skewParitySubspace m := fun p => by
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hsu := he_mem_su i; exact ⟨hsu.1, hsu.2.1⟩
    · refine Submodule.smul_mem _ _ ⟨?_, ?_⟩
      · ext x y; simp only [P0, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, Matrix.neg_apply, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; simp; split_ifs <;> simp
        · simp [hxy, Ne.symm hxy]
      · intro x y hp; simp only [P0, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; exact absurd rfl hp
        · simp [hxy]
    · refine Submodule.smul_mem _ _ ⟨?_, ?_⟩
      · ext x y; simp only [P1, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, Matrix.neg_apply, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; simp; split_ifs <;> simp
        · simp [hxy, Ne.symm hxy]
      · intro x y hp; simp only [P1, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; exact absurd rfl hp
        · simp [hxy]
  let L : Dom →ₗ[ℝ] skewParitySubspace m :=
    { toFun := fun p => ⟨L_val p, hL_mem p⟩
      map_add' := fun p q => Subtype.ext (L_val.map_add p q)
      map_smul' := fun r p => Subtype.ext (L_val.map_smul r p) }
  have hL_bij : Function.Bijective L := by
    constructor
    · intro p q hpq
      have hzero : L_val (p - q) = 0 := by
        have := congrArg Subtype.val hpq
        simpa [L, sub_eq_zero, map_sub] using this
      have htr0 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
          L_val (p - q) x x = 0 := by rw [hzero]; simp
      have htr1 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
          L_val (p - q) x x = 0 := by rw [hzero]; simp
      have hα0 : p.2.1 - q.2.1 = 0 := by
        have hsub1 : (p - q).1 = fun i => p.1 i - q.1 i := rfl
        have hsub2 : (p - q).2.1 = p.2.1 - q.2.1 := rfl
        have hsub3 : (p - q).2.2 = p.2.2 - q.2.2 := rfl
        simp only [L_val, LinearMap.coe_mk, AddHom.coe_mk, hsub1, hsub2, hsub3,
          Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_add_distrib] at htr0
        have he0 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
            ∑ i : Fin d, (p.1 i - q.1 i) • e i x x = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Finset.smul_sum, (he_mem_su i).2.2.1, smul_zero]
        have hp0 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
            (p.2.1 - q.2.1) • (Complex.I • P0 x x) = ((p.2.1 - q.2.1) * (M : ℝ) : ℂ) * Complex.I := by
          have hcongr : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
              (p.2.1 - q.2.1) • (Complex.I • P0 x x) =
              ∑ _x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
              (p.2.1 - q.2.1 : ℂ) * Complex.I :=
            Finset.sum_congr rfl fun x hx => by
              simp [P0, (Finset.mem_filter.mp hx).2, Complex.real_smul, smul_eq_mul]
          rw [hcongr, Finset.sum_const, card_spinParity_eq (by omega) false,
            nsmul_eq_mul]; dsimp only [M]; push_cast; ring
        have hp1 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
            (p.2.2 - q.2.2) • (Complex.I • P1 x x) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [P1, (Finset.mem_filter.mp hx).2]
        rw [he0, hp0, hp1, zero_add, add_zero, mul_eq_zero] at htr0
        have hre := htr0.resolve_right Complex.I_ne_zero
        have : (p.2.1 - q.2.1) * (M : ℝ) = 0 := by exact_mod_cast hre
        exact (mul_eq_zero.mp this).resolve_right hM_ne
      have hα1 : p.2.2 - q.2.2 = 0 := by
        have hsub1 : (p - q).1 = fun i => p.1 i - q.1 i := rfl
        have hsub2 : (p - q).2.1 = p.2.1 - q.2.1 := rfl
        have hsub3 : (p - q).2.2 = p.2.2 - q.2.2 := rfl
        simp only [L_val, LinearMap.coe_mk, AddHom.coe_mk, hsub1, hsub2, hsub3,
          Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_add_distrib] at htr1
        have he1 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
            ∑ i : Fin d, (p.1 i - q.1 i) • e i x x = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Finset.smul_sum, (he_mem_su i).2.2.2, smul_zero]
        have hp0 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
            (p.2.1 - q.2.1) • (Complex.I • P0 x x) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [P0, (Finset.mem_filter.mp hx).2]
        have hp1 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
            (p.2.2 - q.2.2) • (Complex.I • P1 x x) = ((p.2.2 - q.2.2) * (M : ℝ) : ℂ) * Complex.I := by
          have hcongr : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
              (p.2.2 - q.2.2) • (Complex.I • P1 x x) =
              ∑ _x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
              (p.2.2 - q.2.2 : ℂ) * Complex.I :=
            Finset.sum_congr rfl fun x hx => by
              simp [P1, (Finset.mem_filter.mp hx).2, Complex.real_smul, smul_eq_mul]
          rw [hcongr, Finset.sum_const, card_spinParity_eq (by omega) true,
            nsmul_eq_mul]; dsimp only [M]; push_cast; ring
        rw [he1, hp0, hp1, zero_add, zero_add, mul_eq_zero] at htr1
        have hre := htr1.resolve_right Complex.I_ne_zero
        have : (p.2.2 - q.2.2) * (M : ℝ) = 0 := by exact_mod_cast hre
        exact (mul_eq_zero.mp this).resolve_right hM_ne
      have hs_sum : ∑ i : Fin d, (p.1 i - q.1 i) • e i = 0 := by
        have hsub1 : (p - q).1 = fun i => p.1 i - q.1 i := rfl
        have hsub2 : (p - q).2.1 = p.2.1 - q.2.1 := rfl
        have hsub3 : (p - q).2.2 = p.2.2 - q.2.2 := rfl
        change (∑ i : Fin d, (p - q).1 i • e i) + (p - q).2.1 • (Complex.I • P0) +
          (p - q).2.2 • (Complex.I • P1) = 0 at hzero
        rw [hsub1, hsub2, hsub3, hα0, hα1] at hzero
        simpa using hzero
      have hli_e : LinearIndependent ℝ e := hb_li.comp idx idx.injective
      have hs_zero : ∀ i : Fin d, p.1 i - q.1 i = 0 :=
        Fintype.linearIndependent_iff.mp hli_e (fun i => p.1 i - q.1 i) hs_sum
      exact Prod.ext (funext fun i => sub_eq_zero.mp (hs_zero i))
        (Prod.ext (sub_eq_zero.mp hα0) (sub_eq_zero.mp hα1))
    · intro A
      let α0 : ℝ := (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false), A.val x x).im / M
      let α1 : ℝ := (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true), A.val x x).im / M
      have hdiag_re : ∀ x : SpinConfig m, (A.val x x).re = 0 := fun x => by
        have := congrArg Complex.re (congrFun (congrFun A.property.1 x) x)
        simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
          Complex.conj_re, Complex.neg_re] at this; linarith
      let B : FullMatrix m := A.val - α0 • (Complex.I • P0) - α1 • (Complex.I • P1)
      have hB_su : B ∈ suSubspace m := by
        have hP0_mem := hL_mem (0, 1, 0)
        have hP1_mem := hL_mem (0, 0, 1)
        have hB_sk : B ∈ skewParitySubspace m :=
          Submodule.sub_mem _ (Submodule.sub_mem _ A.property
            (Submodule.smul_mem _ α0 (by simpa [L_val] using hP0_mem)))
            (Submodule.smul_mem _ α1 (by simpa [L_val] using hP1_mem))
        refine ⟨hB_sk.1, hB_sk.2, ?_, ?_⟩
        · have : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false), B x x =
              (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false), A.val x x) -
              ((α0 * M : ℝ) : ℂ) * Complex.I := by
            simp only [B, Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib]
            have h0 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
                α0 • (Complex.I • P0 x x) = ((α0 * M : ℝ) : ℂ) * Complex.I := by
              have hcongr : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
                  α0 • (Complex.I • P0 x x) =
                  ∑ _x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
                  (α0 : ℂ) * Complex.I :=
                Finset.sum_congr rfl fun x hx => by
                  simp [P0, (Finset.mem_filter.mp hx).2, Complex.real_smul, smul_eq_mul]
              rw [hcongr, Finset.sum_const, card_spinParity_eq (by omega) false, nsmul_eq_mul]; dsimp only [M]; push_cast; ring
            have h1 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = false),
                α1 • (Complex.I • P1 x x) = 0 :=
              Finset.sum_eq_zero fun x hx => by simp [P1, (Finset.mem_filter.mp hx).2]
            rw [h0, h1, sub_zero]
          rw [this]; apply Complex.ext
          · simp [Complex.re_sum, hdiag_re]
          · simp [α0, mul_div_cancel₀ _ hM_ne]
        · have : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true), B x x =
              (∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true), A.val x x) -
              ((α1 * M : ℝ) : ℂ) * Complex.I := by
            simp only [B, Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib]
            have h0' : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
                α0 • (Complex.I • P0 x x) = 0 :=
              Finset.sum_eq_zero fun x hx => by simp [P0, (Finset.mem_filter.mp hx).2]
            have h1 : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
                α1 • (Complex.I • P1 x x) = ((α1 * M : ℝ) : ℂ) * Complex.I := by
              have hcongr : ∑ x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
                  α1 • (Complex.I • P1 x x) =
                  ∑ _x ∈ Finset.univ.filter (fun x : SpinConfig m => spinParity x = true),
                  (α1 : ℂ) * Complex.I :=
                Finset.sum_congr rfl fun x hx => by
                  simp [P1, (Finset.mem_filter.mp hx).2, Complex.real_smul, smul_eq_mul]
              rw [hcongr, Finset.sum_const, card_spinParity_eq (by omega) true, nsmul_eq_mul]; dsimp only [M]; push_cast; ring
            rw [h0', h1, sub_zero]
          rw [this]; apply Complex.ext
          · simp [Complex.re_sum, hdiag_re]
          · simp [α1, mul_div_cancel₀ _ hM_ne]
      rw [← hb_span_su] at hB_su
      have hrange : bSet = Set.range e := by
        ext X; constructor
        · intro hX; exact ⟨idx.symm ⟨X, hX⟩, by simp [e]⟩
        · rintro ⟨i, rfl⟩; exact (idx i).property
      rw [hrange, Submodule.mem_span_range_iff_exists_fun ℝ] at hB_su
      obtain ⟨c, hc⟩ := hB_su
      refine ⟨(c, α0, α1), Subtype.ext ?_⟩
      change (∑ i : Fin d, c i • e i) + α0 • (Complex.I • P0) + α1 • (Complex.I • P1) = A.val
      rw [hc]; simp only [B]; abel
  have hEunit : ∀ i (t : ℝ),
      (NormedSpace.exp ((t : ℂ) • (g_of i).val.skewMat))ᴴ * NormedSpace.exp ((t : ℂ) • (g_of i).val.skewMat) = 1 ∧
      NormedSpace.exp ((t : ℂ) • (g_of i).val.skewMat) * (NormedSpace.exp ((t : ℂ) • (g_of i).val.skewMat))ᴴ = 1 := by
    intro i t
    have hblk_herm : (fullBondBlock (g_of i).val.bond (g_of i).val.mat).IsHermitian := by
      ext x y; simp only [fullBondBlock, Matrix.conjTranspose_apply]
      by_cases h : ∀ j : Fin m, j ≠ ⟨(g_of i).val.bond.val, by omega⟩ → j ≠ ⟨(g_of i).val.bond.val + 1, by omega⟩ → x j = y j
      · have h' : ∀ j : Fin m, j ≠ ⟨(g_of i).val.bond.val, by omega⟩ → j ≠ ⟨(g_of i).val.bond.val + 1, by omega⟩ → y j = x j :=
          fun j h1 h2 => (h j h1 h2).symm
        rw [if_pos h, if_pos h']
        exact congrFun (congrFun (g_of i).val.herm.eq (x ⟨(g_of i).val.bond.val, by omega⟩, x ⟨(g_of i).val.bond.val + 1, by omega⟩))
          (y ⟨(g_of i).val.bond.val, by omega⟩, y ⟨(g_of i).val.bond.val + 1, by omega⟩)
      · have h' : ¬ ∀ j : Fin m, j ≠ ⟨(g_of i).val.bond.val, by omega⟩ → j ≠ ⟨(g_of i).val.bond.val + 1, by omega⟩ → y j = x j :=
          fun hc => h fun j h1 h2 => (hc j h1 h2).symm
        simp [h, h']
    have hskew : ((t : ℂ) • (g_of i).val.skewMat)ᴴ = -((t : ℂ) • (g_of i).val.skewMat) := by
      simp [GenPulse.skewMat, Matrix.conjTranspose_smul, hblk_herm.eq]
    have hct : (NormedSpace.exp ((t : ℂ) • (g_of i).val.skewMat))ᴴ = NormedSpace.exp (-((t : ℂ) • (g_of i).val.skewMat)) := by
      rw [← Matrix.exp_conjTranspose, hskew]
    rw [hct]; exact exp_neg_mul_exp _
  obtain ⟨ρ, hρ_pos, hreach⟩ := local_reachability_op hm hd_pos e
    (fun i => (w_of i).unitary) (fun i => (w_of i).inv.unitary) (fun i => (g_of i).val.skewMat)
    NormedSpace.exp (fun A => matrix_exp_eq_of_linftyOp (SpinConfig m) A)
    he_mem_su he_eq
    (fun i => (w_of i).unitary_mul_inv)
    (fun i => (w_of i).unitary_conjTranspose.symm)
    (fun i => (w_of i).unitary_par)
    (fun i => (w_of i).inv.unitary_par)
    (fun i b => (w_of i).det_block_one b)
    (fun i b => (w_of i).inv.det_block_one b)
    (fun i t => matrix_exp_par_preserving _ (fun x y hne => by
      have hsu := baseGen_mem_su hm (g_of i).val (g_of i).property; simp [hsu.2.1 x y hne]))
    (fun i t b => parityBlock_det_exp_eq_one _ b
      (fun x y hne => by have hsu := baseGen_mem_su hm (g_of i).val (g_of i).property; simp [hsu.2.1 x y hne])
      (by
        have hsu := baseGen_mem_su hm (g_of i).val (g_of i).property
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        cases b <;> [rw [hsu.2.2.1]; rw [hsu.2.2.2]] <;> rw [mul_zero]))
    hEunit
    (LinearEquiv.ofBijective L hL_bij)
    (fun _ => rfl)
  refine ⟨ρ, hρ_pos, fun θ hθ0 hθ1 hθ_bd => ?_⟩
  obtain ⟨s, hs_bd, hW_eq_V⟩ := hreach θ hθ0 hθ1 hθ_bd
  -- Convert W_fn s into a PulseWord of totalTime < 1, pad with idle step, and reverse!
  let midWord (i : Fin d) : PulseWord m hm :=
    if hpos : 0 < s i then PulseWord.single (s i) hpos (g_of i)
    else if hneg : s i < 0 then PulseWord.single (-(s i)) (by linarith) ⟨(g_of i).val.neg, by
      have hg := (g_of i).property; dsimp only [GenPulse.neg, genIsBase] at hg ⊢
      rcases hg with (h | h) | (h | h) | (h | h) | ⟨hb, h | h⟩
      · exact Or.inl (Or.inr (by rw [h]))
      · exact Or.inl (Or.inl (by rw [h, neg_neg]))
      · exact Or.inr (Or.inl (Or.inr (by rw [h])))
      · exact Or.inr (Or.inl (Or.inl (by rw [h, neg_neg])))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (by rw [h]))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl (by rw [h, neg_neg]))))
      · exact Or.inr (Or.inr (Or.inr ⟨hb, Or.inr (by rw [h])⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hb, Or.inl (by rw [h, neg_neg])⟩))⟩
    else PulseWord.one
  have hmid_u : ∀ i : Fin d, (midWord i).unitary =
      NormedSpace.exp ((s i : ℂ) • (g_of i).val.skewMat) := by
    intro i; dsimp only [midWord]; split_ifs with hpos hneg
    · simp [PulseWord.single, PulseWord.unitary]
    · simp only [PulseWord.single, PulseWord.unitary, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, GenPulse.skewMat_neg, smul_neg,
        Complex.ofReal_neg, neg_smul, neg_neg]
    · have hz : s i = 0 := by linarith
      simp [hz, PulseWord.one, PulseWord.unitary]
  have hmid_t : ∀ i : Fin d, (midWord i).totalTime = |s i| := by
    intro i; dsimp only [midWord]; split_ifs with hpos hneg
    · simp [PulseWord.single, PulseWord.totalTime, abs_of_pos hpos]
    · simp [PulseWord.single, PulseWord.totalTime, abs_of_neg hneg]
    · have hz : s i = 0 := by linarith
      simp [hz, PulseWord.one, PulseWord.totalTime]
  let facWord (i : Fin d) : PulseWord m hm := ((w_of i).mul (midWord i)).mul (w_of i).inv
  let fullWord : PulseWord m hm := (List.finRange d).foldr (fun i acc => (facWord i).mul acc) PulseWord.one
  have hfull_u : fullWord.unitary = (List.ofFn fun i : Fin d =>
      (w_of i).unitary * NormedSpace.exp ((s i : ℂ) • (g_of i).val.skewMat) * (w_of i).inv.unitary).prod := by
    have hfold : ∀ L : List (Fin d),
        (L.foldr (fun i acc => (facWord i).mul acc) PulseWord.one).unitary =
          (L.map fun i => (w_of i).unitary * NormedSpace.exp ((s i : ℂ) • (g_of i).val.skewMat) * (w_of i).inv.unitary).prod := by
      intro L; induction L with
      | nil => simp [PulseWord.one, PulseWord.unitary]
      | cons i is ih =>
        simp only [List.foldr_cons, PulseWord.mul_unitary, ih, List.map_cons, List.prod_cons,
          facWord, hmid_u]
    simpa [fullWord, List.ofFn_eq_map] using hfold (List.finRange d)
  have hfull_t : fullWord.totalTime < 1 := by
    have hfold : ∀ L : List (Fin d),
        (L.foldr (fun i acc => (facWord i).mul acc) PulseWord.one).totalTime =
          (L.map fun i => 2 * (w_of i).totalTime + |s i|).sum := by
      intro L; induction L with
      | nil => simp [PulseWord.one, PulseWord.totalTime]
      | cons i is ih =>
        simp only [List.foldr_cons, PulseWord.mul_totalTime, ih, List.map_cons, List.sum_cons,
          facWord, PulseWord.inv_totalTime, hmid_t]; ring
    have heq := hfold (List.finRange d)
    have hsum : fullWord.totalTime = ∑ i : Fin d, (2 * (w_of i).totalTime + |s i|) := by
      rw [show fullWord.totalTime = _ from heq, ← Fin.sum_univ_def]
    rw [hsum]
    have hbd_i : ∀ i : Fin d, 2 * (w_of i).totalTime + |s i| < 1 / (d : ℝ) := by
      intro i
      have h1 : (w_of i).totalTime < 1 / (4 * (d : ℝ)) := hw_lt i
      have h2 : |s i| < 1 / (2 * (d : ℝ)) := hs_bd i
      have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have : 2 * (1 / (4 * (d : ℝ))) + 1 / (2 * (d : ℝ)) = 1 / (d : ℝ) := by field_simp; ring
      linarith
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun i _ => hbd_i i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hd_pos.ne')] at hlt
    exact hlt
  let revList := fullWord.list.reverse
  let steps := revList.length + 1
  let dur : Fin steps → ℝ := fun k =>
    if h : k.val < revList.length then (revList[k.val]'h).1 else 1 - fullWord.totalTime
  let h : Fin steps → Fin (m - 1) → BondMatrix := fun k b =>
    if hk : k.val < revList.length then
      if b = (revList[k.val]'hk).2.val.bond then (revList[k.val]'hk).2.val.mat else 0
    else 0
  refine ⟨steps, dur, h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp only [dur]; split_ifs with hk
    · exact fullWord.pos _ (List.mem_reverse.mp (List.getElem_mem hk))
    · linarith
  · have hsplit := Fin.sum_univ_castSucc (f := dur)
    rw [hsplit]
    have h1 : ∑ k : Fin revList.length, dur k.castSucc = fullWord.totalTime := by
      simp only [dur, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
      have : (∑ k : Fin revList.length, (revList[k.val]).1) = (revList.map Prod.fst).sum := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
      rw [this]; simp [revList, PulseWord.totalTime, List.map_reverse, List.sum_reverse]
    have h2 : dur (Fin.last revList.length) = 1 - fullWord.totalTime := by
      simp [dur]
    rw [h1, h2]; ring
  · intro k b; dsimp only [h]; split_ifs
    · exact (revList[k.val]).2.val.herm
    · exact Matrix.isHermitian_zero
    · exact Matrix.isHermitian_zero
  · intro k b x y hp; dsimp only [h]; split_ifs
    · exact (revList[k.val]).2.val.par x y hp
    · rfl
    · rfl
  · intro k b x y; dsimp only [h]; split_ifs
    · exact (revList[k.val]).2.val.entry_le x y
    · simp
    · simp
  · have hsum_blk : ∀ k : Fin steps, ∑ b : Fin (m - 1), fullBondBlock b (h k b) =
        if hk : k.val < revList.length then fullBondBlock (revList[k.val]'hk).2.val.bond (revList[k.val]'hk).2.val.mat else 0 := by
      intro k; split_ifs with hk
      · rw [Finset.sum_eq_single (revList[k.val]'hk).2.val.bond]
        · simp [h, hk]
        · intro b _ hne; ext x y; simp [h, hk, hne, fullBondBlock, Matrix.zero_apply]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · refine Finset.sum_eq_zero fun b _ => by ext x y; simp [h, hk, fullBondBlock, Matrix.zero_apply]
    simp_rw [hsum_blk]
    have hrev : (List.ofFn fun k : Fin steps =>
        NormedSpace.exp ((-(dur k : ℂ) * Complex.I) •
          if hk : k.val < revList.length then
            fullBondBlock (revList[k.val]'hk).2.val.bond (revList[k.val]'hk).2.val.mat
          else 0)).reverse =
        1 :: fullWord.list.map (fun q => NormedSpace.exp ((q.1 : ℂ) • q.2.val.skewMat)) := by
      have hof : (List.ofFn fun k : Fin steps =>
          NormedSpace.exp ((-(dur k : ℂ) * Complex.I) •
            if hk : k.val < revList.length then
              fullBondBlock (revList[k.val]'hk).2.val.bond (revList[k.val]'hk).2.val.mat
            else 0)) =
          revList.map (fun q => NormedSpace.exp ((q.1 : ℂ) • q.2.val.skewMat)) ++ [1] := by
        apply List.ext_getElem
        · simp [steps]
        · intro i h1 h2
          simp only [List.getElem_ofFn, List.getElem_append, List.length_map]
          split_ifs with hi
          · simp only [dur, hi, ↓reduceDIte, List.getElem_map, GenPulse.skewMat, smul_smul]; congr 2; ring
          · simp [dur, hi]
      rw [hof, List.reverse_append, List.reverse_singleton, List.map_reverse, List.reverse_reverse]
      simp [revList]
    rw [hrev, List.prod_cons, one_mul]
    change fullWord.unitary = Matrix.diagonal (fun x => Complex.exp ((θ x : ℂ) * Complex.I))
    rw [hfull_u, hW_eq_V]

end

end PC004440Maj




namespace PC004440Main

open PC004440 PC004440Cue PC004440Maj Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction Matrix Topology

noncomputable section

def bitFin : ∀ {k : ℕ}, SpinConfig k → ℕ
  | 0, _ => 0
  | k + 1, b => (if b ⟨0, Nat.succ_pos k⟩ then 2 ^ k else 0) + bitFin (fun i : Fin k => b i.succ)

lemma bitFin_lt : ∀ {k : ℕ} (b : SpinConfig k), bitFin b < 2 ^ k
  | 0, _ => by simp [bitFin]
  | k + 1, b => by
    have ih := bitFin_lt (fun i : Fin k => b i.succ)
    unfold bitFin
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    cases b ⟨0, Nat.succ_pos k⟩ <;> simp <;> omega

lemma bitFin_inj : ∀ {k : ℕ} {a b : SpinConfig k}, bitFin a = bitFin b → a = b
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, a, b, h => by
    have ha := bitFin_lt (fun i : Fin k => a i.succ)
    have hb := bitFin_lt (fun i : Fin k => b i.succ)
    unfold bitFin at h
    have h0 : a 0 = b 0 := by
      cases hx : a 0 <;> cases hy : b 0 <;>
        simp [hx, hy, show (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 from rfl] at h ⊢
      · exact False.elim (by omega)
      · exact False.elim (by omega)
    have hrest : bitFin (fun i : Fin k => a i.succ) = bitFin (fun i : Fin k => b i.succ) := by
      rw [show (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 from rfl, h0] at h; omega
    have htail := bitFin_inj hrest
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

def bitFinEquiv (k : ℕ) : SpinConfig k ≃ Fin (2 ^ k) :=
  Equiv.ofBijective (fun b => ⟨bitFin b, bitFin_lt b⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => bitFin_inj (congrArg Fin.val h),
       by simp [Fintype.card_pi, Fintype.card_bool]⟩)

lemma bitFin_div_pow_eq : ∀ {k : ℕ} (b : SpinConfig k),
    (∑ i : Fin k, if b i then (1 / (2 : ℝ) ^ (i.val + 1)) else 0) =
      (bitFin b : ℝ) / (2 : ℝ) ^ k
  | 0, _ => by simp [bitFin]
  | k + 1, b => by
    rw [Fin.sum_univ_succ]
    have ih := bitFin_div_pow_eq (fun i : Fin k => b i.succ)
    have htail : (∑ i : Fin k, if b i.succ then (1 / (2 : ℝ) ^ (i.succ.val + 1)) else 0) =
        (1 / 2 : ℝ) * (∑ i : Fin k, if b i.succ then (1 / (2 : ℝ) ^ (i.val + 1)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · simp only [Fin.val_succ, pow_succ]; ring
      · simp
    rw [htail, ih]
    have hbf : bitFin b = (if b 0 then 2 ^ k else 0) + bitFin (fun i : Fin k => b i.succ) := rfl
    rw [hbf]
    cases hb0 : b 0
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_add, pow_succ]; ring
    · simp only [hb0, ↓reduceIte, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ, Fin.val_zero, pow_zero]
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp

def prefixBits {K r n : ℕ} (hdim : n + 2 = (K + 1) + r) (a : SpinConfig (n + 2)) :
    SpinConfig (K + 1) :=
  fun i => a ⟨i.val, by omega⟩

def fineBits {K r n : ℕ} (hdim : n + 2 = (K + 1) + r) (a : SpinConfig (n + 2)) :
    SpinConfig r :=
  fun i => a ⟨K + 1 + i.val, by omega⟩

lemma evenConfig_parity_split {K r n : ℕ} (hdim : n + 2 = (K + 1) + r) (x : SectorIndex n) :
    spinParity (prefixBits hdim (evenConfig x)) = spinParity (fineBits hdim (evenConfig x)) := by
  let a := evenConfig x
  have hsum : (∑ i : Fin (n + 2), if a i then (1 : ℕ) else 0) =
      (∑ i : Fin (K + 1), if prefixBits hdim a i then 1 else 0) +
      (∑ i : Fin r, if fineBits hdim a i then 1 else 0) := by
    let e : Fin (K + 1) ⊕ Fin r ≃ Fin (n + 2) :=
      finSumFinEquiv.trans (finCongr hdim.symm)
    rw [← Fintype.sum_equiv e (fun s => if a (e s) then 1 else 0) (fun i => if a i then 1 else 0) (fun _ => rfl),
      Fintype.sum_sum_type]
    congr 1
  have heven : (∑ i : Fin (n + 2), if a i then (1 : ℕ) else 0) % 2 = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [a, evenConfig, Fin.cases_zero, Fin.cases_succ]
    by_cases hodd : (∑ i : Fin (n + 1), if x i then (1 : ℕ) else 0) % 2 = 1
    · simp only [hodd, decide_true, ↓reduceIte]
      rw [Nat.add_mod, hodd]
    · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
  unfold spinParity
  rw [hsum] at heven
  set s1 := ∑ i : Fin (K + 1), if prefixBits hdim a i then (1 : ℕ) else 0
  set s2 := ∑ i : Fin r, if fineBits hdim a i then (1 : ℕ) else 0
  have hmod := Nat.add_mod s1 s2 2
  by_cases h1 : s1 % 2 = 1 <;> by_cases h2 : s2 % 2 = 1 <;> simp [h1, h2]
  · omega
  · omega

def fineIdx {r : ℕ} (f : SpinConfig r) : Fin (2 ^ (r - 1)) :=
  bitFinEquiv (r - 1) (fun i : Fin (r - 1) => f ⟨i.val + 1, by omega⟩)

def sectorToCoarseFine {K r n : ℕ} (hdim : n + 2 = (K + 1) + r) (x : SectorIndex n) :
    Fin (2 ^ (K + 1) * 2 ^ (r - 1)) :=
  ⟨(bitFinEquiv (K + 1) (prefixBits hdim (evenConfig x))).val * 2 ^ (r - 1) +
    (fineIdx (fineBits hdim (evenConfig x))).val, by
    have h1 := (bitFinEquiv (K + 1) (prefixBits hdim (evenConfig x))).isLt
    have h2 := (fineIdx (fineBits hdim (evenConfig x))).isLt
    nlinarith⟩

lemma sectorToCoarseFine_bijective {K r n : ℕ} (hdim : n + 2 = (K + 1) + r) (hr : 1 ≤ r) :
    Function.Bijective (sectorToCoarseFine hdim) := by
  have hinj : Function.Injective (sectorToCoarseFine hdim) := by
    intro x y hxy
    have hval := congrArg Fin.val hxy
    simp only [sectorToCoarseFine] at hval
    have hM_pos : 0 < 2 ^ (r - 1) := Nat.pow_pos (by norm_num)
    have hfx := (fineIdx (fineBits hdim (evenConfig x))).isLt
    have hfy := (fineIdx (fineBits hdim (evenConfig y))).isLt
    have hp_eq : bitFinEquiv (K + 1) (prefixBits hdim (evenConfig x)) =
        bitFinEquiv (K + 1) (prefixBits hdim (evenConfig y)) := Fin.ext <| by
      have hdiv := congrArg (· / 2 ^ (r - 1)) hval
      rw [mul_comm _ (2 ^ (r - 1)), mul_comm _ (2 ^ (r - 1)),
        Nat.mul_add_div hM_pos, Nat.mul_add_div hM_pos,
        Nat.div_eq_of_lt hfx, Nat.div_eq_of_lt hfy] at hdiv
      omega
    have hf_eq : fineIdx (fineBits hdim (evenConfig x)) =
        fineIdx (fineBits hdim (evenConfig y)) := Fin.ext <| by
      have hmod := congrArg (· % 2 ^ (r - 1)) hval
      rw [mul_comm _ (2 ^ (r - 1)), mul_comm _ (2 ^ (r - 1)),
        Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hfx, Nat.mod_eq_of_lt hfy] at hmod
      exact hmod
    have hpre : prefixBits hdim (evenConfig x) = prefixBits hdim (evenConfig y) :=
      (bitFinEquiv (K + 1)).injective hp_eq
    have hftail : ∀ i : Fin (r - 1),
        fineBits hdim (evenConfig x) ⟨i.val + 1, by omega⟩ =
        fineBits hdim (evenConfig y) ⟨i.val + 1, by omega⟩ := fun i =>
      congrFun ((bitFinEquiv (r - 1)).injective hf_eq) i
    have hpar_eq : spinParity (fineBits hdim (evenConfig x)) =
        spinParity (fineBits hdim (evenConfig y)) := by
      rw [← evenConfig_parity_split hdim x, ← evenConfig_parity_split hdim y, hpre]
    have hf0 : fineBits hdim (evenConfig x) ⟨0, by omega⟩ =
        fineBits hdim (evenConfig y) ⟨0, by omega⟩ := by
      have hsum_eq : ∀ f : SpinConfig r,
          (∑ i : Fin r, if f i then (1 : ℕ) else 0) =
          (if f ⟨0, by omega⟩ then 1 else 0) +
          ∑ i : Fin (r - 1), if f ⟨i.val + 1, by omega⟩ then 1 else 0 := by
        intro f
        let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
        rw [← Fintype.sum_equiv e.symm (fun j => if f (e.symm j) then 1 else 0) (fun i => if f i then 1 else 0)
          (fun _ => rfl), Fin.sum_univ_succ]
        congr 1
      have h1 := hsum_eq (fineBits hdim (evenConfig x))
      have h2 := hsum_eq (fineBits hdim (evenConfig y))
      have ht : (∑ i : Fin (r - 1), if fineBits hdim (evenConfig x) ⟨i.val + 1, by omega⟩ then (1 : ℕ) else 0) =
          ∑ i : Fin (r - 1), if fineBits hdim (evenConfig y) ⟨i.val + 1, by omega⟩ then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun i _ => by rw [hftail i]
      unfold spinParity at hpar_eq
      rw [h1, h2, ht] at hpar_eq
      cases ha : fineBits hdim (evenConfig x) ⟨0, by omega⟩ <;>
      cases hb : fineBits hdim (evenConfig y) ⟨0, by omega⟩
      · rfl
      · simp [ha, hb] at hpar_eq; omega
      · simp [ha, hb] at hpar_eq; omega
      · rfl
    have hev_eq : evenConfig x = evenConfig y := by
      funext i
      by_cases hi : i.val < K + 1
      · exact congrFun hpre ⟨i.val, hi⟩
      · by_cases hi0 : i.val = K + 1
        · have := hf0; simp only [fineBits] at this; convert this using 2 <;> (ext; omega)
        · have := hftail ⟨i.val - (K + 1) - 1, by omega⟩
          simp only [fineBits] at this
          have harg : (⟨K + 1 + (i.val - (K + 1) - 1 + 1), by omega⟩ : Fin (n + 2)) = i :=
            Fin.ext (by dsimp only; omega)
          rwa [harg] at this
    funext i
    have := congrFun hev_eq i.succ
    simpa [evenConfig] using this
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← pow_add]; congr 1; omega

def coarseFineEquiv {K r n : ℕ} (hdim : n + 2 = (K + 1) + r) (hr : 1 ≤ r) :
    SectorIndex n ≃ Fin (2 ^ (K + 1) * 2 ^ (r - 1)) :=
  Equiv.ofBijective (sectorToCoarseFine hdim) (sectorToCoarseFine_bijective hdim hr)

/-! ### Embedding fine-chain operators into the full chain even sector -/

def embedFine {K r n : ℕ} (hdim : n + 2 = (K + 1) + r) (A : FullMatrix r) : SectorMatrix n :=
  fun x y =>
    if prefixBits hdim (evenConfig x) = prefixBits hdim (evenConfig y) then
      A (fineBits hdim (evenConfig x)) (fineBits hdim (evenConfig y))
    else 0

lemma embedFine_one {K r n : ℕ} (hdim : n + 2 = (K + 1) + r) (hr : 1 ≤ r) :
    embedFine hdim (1 : FullMatrix r) = 1 := by
  ext x y; simp only [embedFine, Matrix.one_apply]
  by_cases h1 : prefixBits hdim (evenConfig x) = prefixBits hdim (evenConfig y)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : fineBits hdim (evenConfig x) = fineBits hdim (evenConfig y)
    · rw [if_pos h2]
      have hxy : x = y := funext fun i => by
        have hev : evenConfig x = evenConfig y := funext fun j => by
          by_cases hj : j.val < K + 1
          · exact congrFun h1 ⟨j.val, hj⟩
          · have := congrFun h2 ⟨j.val - (K + 1), by omega⟩
            simp only [fineBits] at this
            have harg : (⟨K + 1 + (j.val - (K + 1)), by omega⟩ : Fin (n + 2)) = j :=
              Fin.ext (by dsimp only; omega)
            rwa [harg] at this
        have := congrFun hev i.succ; simpa [evenConfig] using this
      rw [if_pos hxy]
    · rw [if_neg h2, if_neg (fun hxy => h2 (by rw [hxy]))]
  · simp only [h1, ↓reduceIte]
    rw [if_neg (fun hxy => h1 (by rw [hxy]))]

lemma embedFine_mul {K r n : ℕ} (hdim : n + 2 = (K + 1) + r) (hr : 1 ≤ r)
    (A B : FullMatrix r) (hA : ∀ f g, spinParity f ≠ spinParity g → A f g = 0) :
    embedFine hdim (A * B) = embedFine hdim A * embedFine hdim B := by
  ext x y
  simp only [embedFine, Matrix.mul_apply]
  by_cases hpre : prefixBits hdim (evenConfig x) = prefixBits hdim (evenConfig y)
  · simp only [hpre, ↓reduceIte]
    set p := prefixBits hdim (evenConfig x)
    set par := spinParity p
    have hsum_L : ∑ f : SpinConfig r, A (fineBits hdim (evenConfig x)) f * B f (fineBits hdim (evenConfig y)) =
        ∑ f ∈ Finset.univ.filter (fun f : SpinConfig r => spinParity f = par),
          A (fineBits hdim (evenConfig x)) f * B f (fineBits hdim (evenConfig y)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hxpar : spinParity (fineBits hdim (evenConfig x)) = par :=
        (evenConfig_parity_split hdim x).symm
      rw [hA _ _ (by rw [hxpar]; exact Ne.symm hf), zero_mul]
    have hsum_R : ∑ z : SectorIndex n,
        (if prefixBits hdim (evenConfig y) = prefixBits hdim (evenConfig z) then A (fineBits hdim (evenConfig x)) (fineBits hdim (evenConfig z)) else 0) *
        (if prefixBits hdim (evenConfig z) = prefixBits hdim (evenConfig y) then B (fineBits hdim (evenConfig z)) (fineBits hdim (evenConfig y)) else 0) =
        ∑ z ∈ Finset.univ.filter (fun z : SectorIndex n => prefixBits hdim (evenConfig z) = p),
          A (fineBits hdim (evenConfig x)) (fineBits hdim (evenConfig z)) *
          B (fineBits hdim (evenConfig z)) (fineBits hdim (evenConfig y)) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun z : SectorIndex n => prefixBits hdim (evenConfig z) = p))
        (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun z hz => ?_
        have hzp : prefixBits hdim (evenConfig z) = p := (Finset.mem_filter.mp hz).2
        simp [hzp, ← hpre]
      · intro z _ hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [← hpre, if_neg (Ne.symm hz), zero_mul]
    rw [hsum_L, hsum_R]
    refine Finset.sum_bij (fun f _ => (by
      -- construct the unique SectorIndex z with prefix p and fine f
      let full : SpinConfig (n + 2) := fun i =>
        if hi : i.val < K + 1 then p ⟨i.val, hi⟩ else f ⟨i.val - (K + 1), by omega⟩
      exact fun j : Fin (n + 1) => full j.succ)) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      let full : SpinConfig (n + 2) := fun i =>
        if hi : i.val < K + 1 then p ⟨i.val, hi⟩ else f ⟨i.val - (K + 1), by omega⟩
      have hfull_even : (∑ i : Fin (n + 2), if full i then (1 : ℕ) else 0) % 2 = 0 := by
        let e : Fin (K + 1) ⊕ Fin r ≃ Fin (n + 2) := finSumFinEquiv.trans (finCongr hdim.symm)
        rw [← Fintype.sum_equiv e (fun s => if full (e s) then 1 else 0) (fun i => if full i then 1 else 0) (fun _ => rfl),
          Fintype.sum_sum_type]
        have hs1 : (∑ i : Fin (K + 1), if full (e (Sum.inl i)) then 1 else 0) =
            ∑ i : Fin (K + 1), if p i then 1 else 0 :=
          Finset.sum_congr rfl fun i _ => by
            have hv : (e (Sum.inl i)).val = i.val := by
              simp [e, finSumFinEquiv_apply_left]
            dsimp only [full]; simp only [hv, i.isLt, ↓reduceDIte]
        have hs2 : (∑ i : Fin r, if full (e (Sum.inr i)) then 1 else 0) =
            ∑ i : Fin r, if f i then 1 else 0 :=
          Finset.sum_congr rfl fun i _ => by
            have hv : (e (Sum.inr i)).val = K + 1 + i.val := by
              simp [e, finSumFinEquiv_apply_right]
            dsimp only [full]; simp only [hv, show ¬ K + 1 + i.val < K + 1 by omega, ↓reduceDIte]
            have harg : (⟨K + 1 + i.val - (K + 1), by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
            rw [harg]
        rw [hs1, hs2]
        dsimp only [par] at hf; unfold spinParity at hf
        set s1 := ∑ i : Fin (K + 1), if p i then (1 : ℕ) else 0
        set s2 := ∑ i : Fin r, if f i then (1 : ℕ) else 0
        have hmod := Nat.add_mod s1 s2 2
        by_cases h1 : s1 % 2 = 1 <;> by_cases h2 : s2 % 2 = 1 <;> simp [h1, h2] at hf <;> omega
      have hev_eq : evenConfig (fun j : Fin (n + 1) => full j.succ) = full := by
        funext i
        refine Fin.cases ?_ (fun j => by simp [evenConfig]) i
        simp only [evenConfig, Fin.cases_zero]
        rw [Fin.sum_univ_succ] at hfull_even
        by_cases h0 : full 0 = true
        · simp [h0] at hfull_even ⊢; rw [Nat.add_mod] at hfull_even; omega
        · have hf0 : full 0 = false := by cases h : full 0 <;> simp_all
          simp [hf0] at hfull_even ⊢; omega
      funext i; simp only [prefixBits, hev_eq, full, i.isLt, ↓reduceDIte]
    · intro f₁ hf₁ f₂ hf₂ heq
      funext i
      have := congrFun heq ⟨K + i.val, by omega⟩
      dsimp only at this
      have hne : ¬ K + i.val + 1 < K + 1 := by omega
      simp only [Fin.val_succ, hne, ↓reduceDIte] at this
      have harg : (⟨K + i.val + 1 - (K + 1), by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
      simpa only [harg] using this
    · intro z hz
      have hzp : prefixBits hdim (evenConfig z) = p := (Finset.mem_filter.mp hz).2
      refine ⟨fineBits hdim (evenConfig z), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← evenConfig_parity_split hdim z, hzp], ?_⟩
      funext j; dsimp only
      by_cases hj : j.val + 1 < K + 1
      · simp only [Fin.val_succ, hj, ↓reduceDIte]
        have := congrFun hzp ⟨j.val + 1, hj⟩
        simpa [prefixBits, evenConfig] using this.symm
      · simp only [Fin.val_succ, hj, ↓reduceDIte, fineBits]
        rw [show (⟨K + 1 + (j.val + 1 - (K + 1)), by omega⟩ : Fin (n + 2)) = j.succ from
          Fin.ext (by change K + 1 + (j.val + 1 - (K + 1)) = j.val + 1; omega)]
        simp [evenConfig]
    · intro f hf
      have hfp : spinParity f = par := (Finset.mem_filter.mp hf).2
      let full : SpinConfig (n + 2) := fun i =>
        if hi : i.val < K + 1 then p ⟨i.val, hi⟩ else f ⟨i.val - (K + 1), by omega⟩
      have hfull_even : (∑ i : Fin (n + 2), if full i then (1 : ℕ) else 0) % 2 = 0 := by
        let e : Fin (K + 1) ⊕ Fin r ≃ Fin (n + 2) := finSumFinEquiv.trans (finCongr hdim.symm)
        rw [← Fintype.sum_equiv e (fun s => if full (e s) then 1 else 0) (fun i => if full i then 1 else 0) (fun _ => rfl),
          Fintype.sum_sum_type]
        have hs1 : (∑ i : Fin (K + 1), if full (e (Sum.inl i)) then 1 else 0) =
            ∑ i : Fin (K + 1), if p i then 1 else 0 :=
          Finset.sum_congr rfl fun i _ => by
            have hv : (e (Sum.inl i)).val = i.val := by
              simp [e, finSumFinEquiv_apply_left]
            dsimp only [full]; simp only [hv, i.isLt, ↓reduceDIte]
        have hs2 : (∑ i : Fin r, if full (e (Sum.inr i)) then 1 else 0) =
            ∑ i : Fin r, if f i then 1 else 0 :=
          Finset.sum_congr rfl fun i _ => by
            have hv : (e (Sum.inr i)).val = K + 1 + i.val := by
              simp [e, finSumFinEquiv_apply_right]
            dsimp only [full]; simp only [hv, show ¬ K + 1 + i.val < K + 1 by omega, ↓reduceDIte]
            have harg : (⟨K + 1 + i.val - (K + 1), by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
            rw [harg]
        rw [hs1, hs2]
        dsimp only [par] at hfp; unfold spinParity at hfp
        set s1 := ∑ i : Fin (K + 1), if p i then (1 : ℕ) else 0
        set s2 := ∑ i : Fin r, if f i then (1 : ℕ) else 0
        have hmod := Nat.add_mod s1 s2 2
        by_cases h1 : s1 % 2 = 1 <;> by_cases h2 : s2 % 2 = 1 <;> simp [h1, h2] at hfp <;> omega
      have hev_eq : evenConfig (fun j : Fin (n + 1) => full j.succ) = full := by
        funext i
        refine Fin.cases ?_ (fun j => by simp [evenConfig]) i
        simp only [evenConfig, Fin.cases_zero]
        rw [Fin.sum_univ_succ] at hfull_even
        by_cases h0 : full 0 = true
        · simp [h0] at hfull_even ⊢; rw [Nat.add_mod] at hfull_even; omega
        · have hf0 : full 0 = false := by cases h : full 0 <;> simp_all
          simp [hf0] at hfull_even ⊢; omega
      have hfb : fineBits hdim (evenConfig (fun j : Fin (n + 1) => full j.succ)) = f := by
        funext i; simp only [fineBits, hev_eq, full, show ¬ K + 1 + i.val < K + 1 by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hfb]
  · simp only [hpre, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : prefixBits hdim (evenConfig x) = prefixBits hdim (evenConfig z)
    · have h2 : prefixBits hdim (evenConfig z) ≠ prefixBits hdim (evenConfig y) :=
        fun h => hpre (h1.trans h)
      simp [h2]
    · simp [h1]

lemma embedFine_exp {K r n : ℕ} (hdim : n + 2 = (K + 1) + r) (hr : 1 ≤ r)
    (A : FullMatrix r) (hA : ∀ f g, spinParity f ≠ spinParity g → A f g = 0) :
    NormedSpace.exp (embedFine hdim A) = embedFine hdim (NormedSpace.exp A) := by
  have hpow_par : ∀ k : ℕ, ∀ f g, spinParity f ≠ spinParity g → (A ^ k) f g = 0 := by
    intro k; induction k with
    | zero => intro f g hne; simp [Matrix.one_apply, show f ≠ g from fun h => hne (h ▸ rfl)]
    | succ k ih =>
      intro f g hne; rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h : spinParity f = spinParity z
      · rw [hA z g (h ▸ hne), mul_zero]
      · rw [ih f z h, zero_mul]
  have hpow : ∀ k : ℕ, (embedFine hdim A) ^ k = embedFine hdim (A ^ k) := by
    intro k; induction k with
    | zero => exact (embedFine_one hdim hr).symm
    | succ k ih => rw [pow_succ, ih, ← embedFine_mul hdim hr _ _ (hpow_par k), pow_succ]
  have hcont : Continuous (embedFine hdim : FullMatrix r → SectorMatrix n) := by
    refine continuous_pi fun x => continuous_pi fun y => ?_
    simp only [embedFine]; split_ifs
    · exact (continuous_apply _).comp (continuous_apply _)
    · exact continuous_const
  let L : FullMatrix r →ₗ[ℂ] SectorMatrix n :=
    ⟨⟨embedFine hdim, fun X Y => by ext x y; simp only [embedFine, Matrix.add_apply]; split_ifs <;> simp⟩,
     fun c X => by ext x y; simp only [embedFine, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp⟩
  have hsum := (matrix_expSeries_summable_complex A).hasSum
  have hsum' := hsum.map L.toAddMonoidHom hcont
  simp only [Function.comp_def] at hsum'
  rw [show NormedSpace.exp (embedFine hdim A) = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • (embedFine hdim A) ^ k from
    congrFun (NormedSpace.exp_eq_tsum ℂ) _]
  rw [show NormedSpace.exp A = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • A ^ k from
    congrFun (NormedSpace.exp_eq_tsum ℂ) _]
  change _ = L.toAddMonoidHom (∑' k : ℕ, (k.factorial : ℂ)⁻¹ • A ^ k)
  rw [← hsum'.tsum_eq]
  congr 1; funext k
  simp only [LinearMap.toAddMonoidHom_coe, L, LinearMap.coe_mk, AddHom.coe_mk, map_smul, hpow k]

lemma embedFine_bondBlock {K r n : ℕ} (hdim : n + 2 = (K + 1) + r)
    (b : Fin (r - 1)) (h : BondMatrix) :
    bondBlock (⟨K + 1 + b.val, by omega⟩ : Fin (n + 1)) h =
      embedFine hdim (fullBondBlock b h) := by
  ext x y
  simp only [bondBlock, embedFine, fullBondBlock]
  by_cases hpre : prefixBits hdim (evenConfig x) = prefixBits hdim (evenConfig y)
  · simp only [hpre, ↓reduceIte]
    have hiff : (∀ i : Fin (n + 2), i ≠ (⟨K + 1 + b.val, by omega⟩ : Fin (n + 1)).castSucc →
        i ≠ (⟨K + 1 + b.val, by omega⟩ : Fin (n + 1)).succ → evenConfig x i = evenConfig y i) ↔
        (∀ j : Fin r, j ≠ ⟨b.val, by omega⟩ → j ≠ ⟨b.val + 1, by omega⟩ →
          fineBits hdim (evenConfig x) j = fineBits hdim (evenConfig y) j) := by
      constructor
      · intro hall j h1 h2
        exact hall ⟨K + 1 + j.val, by omega⟩
          (fun he => h1 (Fin.ext (by have hval : (⟨K + 1 + j.val, by omega⟩ : Fin (n + 2)).val = (⟨K + 1 + b.val, by omega⟩ : Fin (n + 1)).castSucc.val := congrArg Fin.val he; simp at hval; omega)))
          (fun he => h2 (Fin.ext (by have hval : K + 1 + j.val = K + 1 + b.val + 1 := congrArg Fin.val he; change j.val = b.val + 1; omega)))
      · intro hall i h1 h2
        by_cases hi : i.val < K + 1
        · exact congrFun hpre ⟨i.val, hi⟩
        · have h := hall ⟨i.val - (K + 1), by omega⟩
            (fun he => h1 (Fin.ext (by have hval : i.val - (K + 1) = b.val := congrArg Fin.val he; change i.val = K + 1 + b.val; omega)))
            (fun he => h2 (Fin.ext (by have hval : i.val - (K + 1) = b.val + 1 := congrArg Fin.val he; change i.val = K + 1 + b.val + 1; omega)))
          simp only [fineBits] at h
          have harg : (⟨K + 1 + (i.val - (K + 1)), by omega⟩ : Fin (n + 2)) = i :=
            Fin.ext (by dsimp only; omega)
          rwa [harg] at h
    simp only [hiff]
    by_cases hcond : ∀ j : Fin r, j ≠ ⟨b.val, by omega⟩ → j ≠ ⟨b.val + 1, by omega⟩ →
        fineBits hdim (evenConfig x) j = fineBits hdim (evenConfig y) j
    · rw [if_pos hcond, if_pos hcond]
      simp only [fineBits]
      have h0 : (⟨K + 1 + b.val, by omega⟩ : Fin (n + 1)).castSucc = ⟨K + 1 + b.val, by omega⟩ :=
        Fin.ext (by simp [Fin.val_castSucc])
      have h1' : (⟨K + 1 + b.val, by omega⟩ : Fin (n + 1)).succ = ⟨K + 1 + (b.val + 1), by omega⟩ :=
        Fin.ext (by simp [Fin.val_succ]; omega)
      rw [h0, h1']
    · rw [if_neg hcond, if_neg hcond]
  · simp only [hpre, ↓reduceIte]
    have hnot : ¬ ∀ i : Fin (n + 2), i ≠ (⟨K + 1 + b.val, by omega⟩ : Fin (n + 1)).castSucc →
        i ≠ (⟨K + 1 + b.val, by omega⟩ : Fin (n + 1)).succ → evenConfig x i = evenConfig y i := by
      intro hall; apply hpre; funext j
      exact hall ⟨j.val, by omega⟩
        (fun he => by have := congrArg Fin.val he; simp only [Fin.val_castSucc, Fin.val_mk] at this; omega)
        (fun he => by have := congrArg Fin.val he; simp only [Fin.val_succ, Fin.val_mk] at this; omega)
    rw [if_neg hnot]

/-! ### Elementary bond operators for coarse slot and resolution loops -/

def bondProj1 (c : ℂ) : BondMatrix :=
  fun x y => if x = y ∧ x.1 = true then c else 0

lemma bondProj1_herm {r : ℝ} : (bondProj1 (r : ℂ)).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
    simp [bondProj1, Matrix.conjTranspose_apply]

lemma bondProj1_par (c : ℂ) : ∀ x y : BondBits, (x.1 != x.2) ≠ (y.1 != y.2) → bondProj1 c x y = 0 := by
  rintro ⟨a, b⟩ ⟨c', d⟩ h; cases a <;> cases b <;> cases c' <;> cases d <;> simp_all [bondProj1]

lemma bondBlock_proj1 {n : ℕ} (b : Fin (n + 1)) (c : ℂ) :
    bondBlock b (bondProj1 c) = Matrix.diagonal fun x : SectorIndex n =>
      if evenConfig x b.castSucc then c else 0 := by
  ext x y; simp only [bondBlock, bondProj1, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; apply hxy; funext i
      have hev : evenConfig x = evenConfig y := funext fun j => by
        by_cases hj1 : j = b.castSucc
        · subst hj1; exact congrArg Prod.fst h2.1
        · by_cases hj2 : j = b.succ
          · subst hj2; exact congrArg Prod.snd h2.1
          · exact h1 j hj1 hj2
      have := congrFun hev i.succ; simpa [evenConfig] using this
    · rfl
    · rfl

lemma bondBlock_Z1_eq {n : ℕ} (b : Fin (n + 1)) :
    bondBlock b bondZ1 = Matrix.diagonal fun x : SectorIndex n =>
      if x b then (-1 : ℂ) else 1 := by
  ext x y; simp only [bondBlock, bondZ1, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp [evenConfig]
  · simp only [hxy, ↓reduceIte]
    by_cases h1 : ∀ i : Fin (n + 2), i ≠ b.castSucc → i ≠ b.succ → evenConfig x i = evenConfig y i
    · rw [if_pos h1]
      by_cases h2 : (evenConfig x b.castSucc, evenConfig x b.succ) = (evenConfig y b.castSucc, evenConfig y b.succ)
      · exfalso; apply hxy; funext i
        have hev : evenConfig x = evenConfig y := funext fun j => by
          by_cases hj1 : j = b.castSucc
          · subst hj1; exact congrArg Prod.fst h2
          · by_cases hj2 : j = b.succ
            · subst hj2; exact congrArg Prod.snd h2
            · exact h1 j hj1 hj2
        have := congrFun hev i.succ; simpa [evenConfig] using this
      · rw [if_neg h2]
    · rw [if_neg h1]

def flipTail {n : ℕ} (b : Fin (n + 1)) (x : SectorIndex n) : SectorIndex n :=
  if hb : b.val = 0 then
    Function.update x ⟨0, Nat.succ_pos n⟩ (!(x ⟨0, Nat.succ_pos n⟩))
  else
    Function.update (Function.update x ⟨b.val - 1, by omega⟩ (!(x ⟨b.val - 1, by omega⟩)))
      b (!(x b))

lemma bondBlock_XX_mul {n : ℕ} (b : Fin (n + 1)) (A : SectorMatrix n) (x y : SectorIndex n) :
    (bondBlock b bondXX * A) x y = A (flipTail b x) y ∧
    (A * bondBlock b bondXX) x y = A x (flipTail b y) := by
  have heq_row : ∀ u v : SectorIndex n, bondBlock b bondXX u v = if v = flipTail b u then 1 else 0 := by
    intro u v
    simp only [bondBlock, bondXX]
    by_cases h : v = flipTail b u
    · subst h; simp only [↓reduceIte]
      have hcond : ∀ i : Fin (n + 2), i ≠ b.castSucc → i ≠ b.succ →
          evenConfig u i = evenConfig (flipTail b u) i := by
        intro i h1 h2
        by_cases hb : b.val = 0
        · revert h1 h2; refine Fin.cases ?_ (fun j => ?_) i <;> intro h1 h2
          · exfalso; exact h1 (Fin.ext (by simp [hb]))
          · have hj0 : j ≠ (0 : Fin (n + 1)) := fun he =>
              h2 (Fin.ext (by have := congrArg Fin.val he; simp [hb] at this ⊢; omega))
            simp [evenConfig, flipTail, hb, hj0]
        · have hne_sites : (⟨b.val - 1, by omega⟩ : Fin (n + 1)) ≠ b := by simp [Fin.ext_iff]; omega
          have hpar_eq : (∑ k : Fin (n + 1), if flipTail b u k then (1 : ℕ) else 0) % 2 =
              (∑ k : Fin (n + 1), if u k then (1 : ℕ) else 0) % 2 := by
            let y1 := Function.update u ⟨b.val - 1, by omega⟩ (!(u ⟨b.val - 1, by omega⟩))
            have hft : flipTail b u = Function.update y1 b (!(u b)) := by simp [flipTail, hb, y1]
            rw [hft]
            have hp1 := neg_one_pow_flip_sum (S := Finset.univ) (Finset.mem_univ ⟨b.val - 1, by omega⟩)
              (x := y1) (y := u) (fun k hk => by simp [y1, hk]) (by simp [y1])
            have hp2 := neg_one_pow_flip_sum (S := Finset.univ) (Finset.mem_univ b)
              (x := Function.update y1 b (!(u b))) (y := y1) (fun k hk => by simp [hk])
              (by simp [y1, hne_sites.symm])
            have hpeq : (-1 : ℂ) ^ (∑ k, if Function.update y1 b (!(u b)) k then (1 : ℕ) else 0) =
                (-1 : ℂ) ^ (∑ k, if u k then (1 : ℕ) else 0) := by rw [hp2, hp1, neg_neg]
            by_contra hne
            have : (∑ k, if Function.update y1 b (!(u b)) k then 1 else 0) % 2 = 0 ∧
                (∑ k, if u k then 1 else 0) % 2 = 1 ∨
                (∑ k, if Function.update y1 b (!(u b)) k then 1 else 0) % 2 = 1 ∧
                (∑ k, if u k then 1 else 0) % 2 = 0 := by omega
            rcases this with ⟨ha, hc⟩ | ⟨ha, hc⟩
            · rw [← Nat.div_add_mod (∑ k, if Function.update y1 b (!(u b)) k then 1 else 0) 2,
                ← Nat.div_add_mod (∑ k, if u k then 1 else 0) 2, ha, hc, pow_add, pow_add, pow_mul, pow_mul] at hpeq
              norm_num at hpeq
            · rw [← Nat.div_add_mod (∑ k, if Function.update y1 b (!(u b)) k then 1 else 0) 2,
                ← Nat.div_add_mod (∑ k, if u k then 1 else 0) 2, ha, hc, pow_add, pow_add, pow_mul, pow_mul] at hpeq
              norm_num at hpeq
          revert h1 h2; refine Fin.cases ?_ (fun j => ?_) i <;> intro h1 h2
          · simp only [evenConfig, Fin.cases_zero, hpar_eq]
          · have hjb : j ≠ b := fun he => h2 (congrArg Fin.succ he)
            have hjm : j ≠ ⟨b.val - 1, by omega⟩ := fun he =>
              h1 (Fin.ext (by have hval : j.val = b.val - 1 := congrArg Fin.val he; change j.val + 1 = b.val; omega))
            simp only [evenConfig, Fin.cases_succ, flipTail, hb, ↓reduceDIte,
              Function.update_of_ne hjb, Function.update_of_ne hjm]
      rw [if_pos hcond]
      have hflip_bits : evenConfig u b.castSucc != evenConfig (flipTail b u) b.castSucc ∧
          evenConfig u b.succ != evenConfig (flipTail b u) b.succ := by
        by_cases hb : b.val = 0
        · have hb0 : b = ⟨0, Nat.succ_pos n⟩ := Fin.ext hb
          have hs2 : evenConfig (flipTail b u) b.succ = !(evenConfig u b.succ) := by
            have h1s : b.succ = (0 : Fin (n + 1)).succ := congrArg Fin.succ hb0
            rw [h1s]; simp only [evenConfig, Fin.cases_succ, flipTail, hb, ↓reduceDIte]
            rw [show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 from rfl, Function.update_self]
          have hs1 : evenConfig (flipTail b u) b.castSucc = !(evenConfig u b.castSucc) := by
            have hbc : b.castSucc = (0 : Fin (n + 2)) := Fin.ext (by simp [hb])
            rw [hbc]; simp only [evenConfig, Fin.cases_zero]
            have hne := neg_one_pow_flip_sum (S := Finset.univ) (Finset.mem_univ ⟨0, Nat.succ_pos n⟩)
              (x := flipTail b u) (y := u)
              (fun k hk => by
                have hk0 : k ≠ 0 := hk
                simp [flipTail, hb, hk0])
              (by simp [flipTail, hb])
            by_cases h1 : (∑ k, if u k then (1 : ℕ) else 0) % 2 = 1 <;>
            by_cases h2 : (∑ k, if flipTail b u k then (1 : ℕ) else 0) % 2 = 1
            · exfalso
              rw [← Nat.div_add_mod (∑ k, if flipTail b u k then 1 else 0) 2,
                ← Nat.div_add_mod (∑ k, if u k then 1 else 0) 2, h1, h2, pow_add, pow_add, pow_mul, pow_mul] at hne
              norm_num at hne
            · simp only [h1, h2, decide_true, decide_false, Bool.not_true]
            · simp only [h1, h2, decide_true, decide_false, Bool.not_false]
            · exfalso
              rw [← Nat.div_add_mod (∑ k, if flipTail b u k then 1 else 0) 2,
                ← Nat.div_add_mod (∑ k, if u k then 1 else 0) 2,
                show _ % 2 = 0 by omega, show _ % 2 = 0 by omega, pow_add, pow_add, pow_mul, pow_mul] at hne
              norm_num at hne
          rw [hs1, hs2]; cases evenConfig u b.castSucc <;> cases evenConfig u b.succ <;> simp
        · have hne_sites : (⟨b.val - 1, by omega⟩ : Fin (n + 1)) ≠ b := by simp [Fin.ext_iff]; omega
          have hbc : b.castSucc = (⟨b.val - 1, by omega⟩ : Fin (n + 1)).succ := Fin.ext (by simp; omega)
          have hs1 : evenConfig (flipTail b u) b.castSucc = !(evenConfig u b.castSucc) := by
            rw [hbc]; simp [evenConfig, flipTail, hb, hne_sites]
          have hs2 : evenConfig (flipTail b u) b.succ = !(evenConfig u b.succ) := by
            simp [evenConfig, flipTail, hb]
          rw [hs1, hs2]; cases evenConfig u b.castSucc <;> cases evenConfig u b.succ <;> simp
      simp [hflip_bits]
    · simp only [h, ↓reduceIte]
      split_ifs with h1 h2
      · exfalso; apply h; funext j
        by_cases hb : b.val = 0
        · have hb0 : b = ⟨0, Nat.succ_pos n⟩ := Fin.ext hb
          by_cases hj : j = ⟨0, Nat.succ_pos n⟩
          · subst hj; have := h2.2; rw [hb0] at this; simp only [evenConfig, Fin.cases_succ] at this
            simp only [flipTail, hb, ↓reduceDIte, Function.update_self]
            have h0eq : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
            rw [h0eq] at this ⊢
            cases hu : u 0 <;> cases hv : v 0 <;>
              simp [hu, hv] at this ⊢
          · have := h1 j.succ (by intro he; have := congrArg Fin.val he; simp [Fin.val_castSucc, hb] at this)
              (by intro he; exact hj (Fin.ext (by have := congrArg Fin.val he; simp [Fin.val_succ, hb] at this ⊢; omega)))
            simp only [evenConfig, Fin.cases_succ] at this
            simp only [flipTail, hb, ↓reduceDIte, Function.update_of_ne hj]
            exact this.symm
        · have hne_sites : (⟨b.val - 1, by omega⟩ : Fin (n + 1)) ≠ b := by simp [Fin.ext_iff]; omega
          by_cases hj1 : j = ⟨b.val - 1, by omega⟩
          · subst hj1
            have := h2.1
            have hbc : b.castSucc = (⟨b.val - 1, by omega⟩ : Fin (n + 1)).succ := Fin.ext (by simp [Fin.val_castSucc]; omega)
            rw [hbc] at this; simp only [evenConfig, Fin.cases_succ] at this
            simp only [flipTail, hb, ↓reduceDIte, Function.update_of_ne hne_sites, Function.update_self]
            cases hu : u ⟨b.val - 1, by omega⟩ <;> cases hv : v ⟨b.val - 1, by omega⟩ <;>
              simp [hu, hv] at this ⊢
          · by_cases hj2 : j = b
            · subst hj2; have := h2.2; simp only [evenConfig, Fin.cases_succ] at this
              simp only [flipTail, hb, ↓reduceDIte, Function.update_self]
              cases hu : u j <;> cases hv : v j <;> simp [hu, hv] at this ⊢
            · have := h1 j.succ
                (fun he => hj1 (Fin.ext (by have := congrArg Fin.val he; simp [Fin.val_castSucc] at this ⊢; omega)))
                (fun he => hj2 (Fin.ext (by have := congrArg Fin.val he; simp [Fin.val_succ] at this ⊢; omega)))
              simp only [evenConfig, Fin.cases_succ] at this
              simp only [flipTail, hb, ↓reduceDIte, Function.update_of_ne hj2, Function.update_of_ne hj1]
              exact this.symm
      · rfl
      · rfl
  have hflip_inv : ∀ u, flipTail b (flipTail b u) = u := fun u => by
    funext i; by_cases hb : b.val = 0
    · by_cases hi : i = ⟨0, Nat.succ_pos n⟩ <;> simp [flipTail, hb, hi]
    · have hne_sites : (⟨b.val - 1, by omega⟩ : Fin (n + 1)) ≠ b := by simp [Fin.ext_iff]; omega
      by_cases hi1 : i = ⟨b.val - 1, by omega⟩
      · subst hi1; simp [flipTail, hb, hne_sites]
      · by_cases hi2 : i = b
        · subst hi2; simp [flipTail, hb]
        · simp [flipTail, hb, hi1, hi2]
  constructor
  · rw [Matrix.mul_apply]; simp_rw [heq_row]
    rw [Finset.sum_eq_single (flipTail b x)]
    · simp
    · intro z _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.mul_apply]; simp_rw [heq_row]
    rw [Finset.sum_eq_single (flipTail b y)]
    · simp [hflip_inv y]
    · intro z _ hne
      have : y ≠ flipTail b z := fun he => hne (by rw [he, hflip_inv z])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma commutant_scalar_of_Z_XX {n : ℕ} (A : SectorMatrix n)
    (hZ : ∀ b : Fin (n + 1), Commute A (bondBlock b bondZ1))
    (hXX : ∀ b : Fin (n + 1), Commute A (bondBlock b bondXX)) :
    ∃ z : ℂ, A = z • 1 := by
  have hdiag : ∀ x y : SectorIndex n, x ≠ y → A x y = 0 := by
    intro x y hne
    have ⟨b, hb⟩ : ∃ b : Fin (n + 1), x b ≠ y b := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hcomm := congrFun (congrFun (hZ b).eq x) y
    rw [bondBlock_Z1_eq] at hcomm
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hcomm
    cases hx : x b <;> cases hy : y b
    · exact absurd (hx.trans hy.symm) hb
    · simp [hx, hy] at hcomm; exact eq_zero_of_eq_neg_c hcomm.symm
    · simp [hx, hy] at hcomm; exact eq_zero_of_eq_neg_c hcomm
    · exact absurd (hx.trans hy.symm) hb
  have hflip_eq : ∀ b : Fin (n + 1), ∀ x : SectorIndex n, A (flipTail b x) (flipTail b x) = A x x := by
    intro b x
    have hcomm := congrFun (congrFun (hXX b).eq x) (flipTail b x)
    rw [(bondBlock_XX_mul b A x (flipTail b x)).2, (bondBlock_XX_mul b A x (flipTail b x)).1] at hcomm
    have hinv : flipTail b (flipTail b x) = x := by
      funext i; by_cases hb : b.val = 0
      · by_cases hi : i = ⟨0, Nat.succ_pos n⟩ <;> simp [flipTail, hb, hi]
      · have hne_sites : (⟨b.val - 1, by omega⟩ : Fin (n + 1)) ≠ b := by simp [Fin.ext_iff]; omega
        by_cases hi1 : i = ⟨b.val - 1, by omega⟩
        · subst hi1; simp [flipTail, hb, hne_sites]
        · by_cases hi2 : i = b
          · subst hi2; simp [flipTail, hb]
          · simp [flipTail, hb, hi1, hi2]
    rw [hinv] at hcomm; exact hcomm.symm
  have hsingle_flip : ∀ (k : ℕ) (hk : k < n + 1) (x : SectorIndex n),
      A (Function.update x ⟨k, hk⟩ (!(x ⟨k, hk⟩))) (Function.update x ⟨k, hk⟩ (!(x ⟨k, hk⟩))) = A x x := by
    intro k; induction k with
    | zero =>
      intro hk x
      have := hflip_eq ⟨0, hk⟩ x
      simpa [flipTail] using this
    | succ k ih =>
      intro hk x
      let y := Function.update x ⟨k, by omega⟩ (!(x ⟨k, by omega⟩))
      have h1 := ih (by omega) x
      have h2 := hflip_eq ⟨k + 1, hk⟩ y
      have hft : flipTail ⟨k + 1, hk⟩ y = Function.update x ⟨k + 1, hk⟩ (!(x ⟨k + 1, hk⟩)) := by
        funext i
        have hne : (⟨k, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by simp [Fin.ext_iff]
        by_cases hi1 : i = ⟨k, by omega⟩
        · subst hi1; simp [flipTail, y, hne]
        · by_cases hi2 : i = ⟨k + 1, hk⟩
          · subst hi2; simp [flipTail, y, hne.symm]
          · simp [flipTail, y, hi1, hi2]
      rw [hft] at h2; exact h2.trans h1
  let x0 : SectorIndex n := fun _ => false
  have hconst : ∀ x : SectorIndex n, A x x = A x0 x0 := by
    intro x
    suffices h : ∀ c : ℕ, ∀ y : SectorIndex n,
        (Finset.univ.filter (fun i : Fin (n + 1) => y i = true)).card = c → A y y = A x0 x0 by
      exact h _ x rfl
    intro c; induction c with
    | zero =>
      intro y hy
      have heq : y = x0 := funext fun i => by
        by_contra hne
        have ht : y i = true := by cases h : y i <;> simp_all [x0]
        have hmem : i ∈ Finset.univ.filter (fun i : Fin (n + 1) => y i = true) := by simp [ht]
        have : 0 < (Finset.univ.filter (fun i : Fin (n + 1) => y i = true)).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      rw [heq]
    | succ c ih =>
      intro y hy
      obtain ⟨i, hi⟩ : (Finset.univ.filter (fun i : Fin (n + 1) => y i = true)).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hyi : y i = true := (Finset.mem_filter.mp hi).2
      let y' := Function.update y i false
      have hcard : (Finset.univ.filter (fun j : Fin (n + 1) => y' j = true)).card = c := by
        have hfeq : Finset.univ.filter (fun j : Fin (n + 1) => y' j = true) =
            (Finset.univ.filter (fun j : Fin (n + 1) => y j = true)).erase i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, y']
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [hfeq, Finset.card_erase_of_mem hi]; omega
      have hupd : Function.update y i (!(y i)) = y' := by simp [y', hyi]
      have hstep := hsingle_flip i.val i.isLt y
      rw [hupd] at hstep
      exact hstep.symm.trans (ih y' hcard)
  refine ⟨A x0 x0, ?_⟩
  ext x y; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simp [hconst x]
  · simp [hxy, hdiag x y hxy]

/-! ### Phase shift cyclic invariance -/

lemma shifted_sorted_profile {B M : ℕ} (hB : 0 < B) (hM : 0 < M)
    (t : Fin M → ℝ) (ht0 : t ⟨0, hM⟩ = 0) (ht_mono : Monotone t) (ht_range : ∀ j, t j ∈ Set.Ico 0 1)
    (tbar : ℝ) (htbar_eq : tbar = (∑ j : Fin M, t j) / M) (htbar_range : tbar ∈ Set.Ico 0 1)
    (s : Fin M → ℝ)
    (ht_gaps : ∀ j : Fin M,
      (if h : j.val + 1 < M then (M : ℝ) * (t ⟨j.val + 1, h⟩ - t j) else (M : ℝ) * (1 - t j)) = s j) :
    let D := B * M
    let θ₀ : Fin D → ℝ := fun k => (((k.val / M : ℕ) : ℝ) + t ⟨k.val % M, Nat.mod_lt _ hM⟩) / (B : ℝ)
    let r₀ : ℕ := (Finset.univ.filter fun j : Fin M => t j < tbar).card
    let θs : Fin D → ℝ := fun k => Int.fract (θ₀ ⟨(k.val + r₀) % D, Nat.mod_lt _ (Nat.mul_pos hB hM)⟩ - tbar / (B : ℝ))
    Monotone θs ∧
    (∀ k : Fin D, θs k ∈ Set.Ico 0 1) ∧
    (∀ k : Fin D, phaseFactor (θs k) =
      phaseFactor (θ₀ ⟨(k.val + r₀) % D, Nat.mod_lt _ (Nat.mul_pos hB hM)⟩ - tbar / (B : ℝ))) ∧
    (∀ f : ℝ →ᵇ ℝ, gapAverage f θs = (∑ j : Fin M, f (s j)) / (M : ℝ)) := by
  intro D θ₀ r₀ θs
  have hD_pos : 0 < D := Nat.mul_pos hB hM
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hθ₀_mono : Monotone θ₀ := by
    intro i j hij; dsimp only [θ₀]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hB_pos)
    by_cases hq : i.val / M = j.val / M
    · rw [hq]; gcongr; refine ht_mono (Fin.le_def.mpr ?_)
      have hi := Nat.div_add_mod i.val M
      have hj := Nat.div_add_mod j.val M
      have hle := Fin.le_def.mp hij
      rw [hq] at hi; nlinarith
    · have hlt : i.val / M + 1 ≤ j.val / M := by
        have := Nat.div_le_div_right (Fin.le_def.mp hij) (c := M); omega
      have hcast : ((i.val / M : ℕ) : ℝ) + 1 ≤ ((j.val / M : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith [(ht_range ⟨i.val % M, Nat.mod_lt _ hM⟩).2, (ht_range ⟨j.val % M, Nat.mod_lt _ hM⟩).1]
  have hθ₀_range : ∀ k : Fin D, θ₀ k ∈ Set.Ico 0 1 := fun k => by
    dsimp only [θ₀]
    have hq_lt : k.val / M < B := (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [D] using k.isLt)
    refine ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (k.val / M), (ht_range ⟨k.val % M, Nat.mod_lt _ hM⟩).1]) (le_of_lt hB_pos), ?_⟩
    rw [div_lt_one hB_pos]
    have : ((k.val / M : ℕ) : ℝ) + 1 ≤ B := by exact_mod_cast hq_lt
    linarith [(ht_range ⟨k.val % M, Nat.mod_lt _ hM⟩).2]
  have hr₀_lt_M : r₀ < M := by
    by_contra hge
    have hcard_all : (Finset.univ.filter fun j : Fin M => t j < tbar).card = M := by
      have := Finset.card_le_univ (Finset.univ.filter fun j : Fin M => t j < tbar)
      simp only [Fintype.card_fin] at this; omega
    have hall : ∀ j : Fin M, t j < tbar := by
      have heq := Finset.eq_univ_of_card (Finset.univ.filter fun j : Fin M => t j < tbar)
        (by simpa [Fintype.card_fin] using hcard_all)
      intro j; have : j ∈ Finset.univ.filter (fun j : Fin M => t j < tbar) := heq.symm ▸ Finset.mem_univ j
      exact (Finset.mem_filter.mp this).2
    have hlt : ∑ j : Fin M, t j < ∑ _j : Fin M, tbar :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j _ => hall j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    rw [htbar_eq] at hlt; have : (M : ℝ) * ((∑ j : Fin M, t j) / M) = ∑ j : Fin M, t j := by field_simp
    linarith
  have hr₀_iff : ∀ j : Fin M, j.val < r₀ ↔ t j < tbar := by
    intro j; constructor
    · intro hlt
      by_contra hge; push Not at hge
      have hsub : Finset.univ.filter (fun a : Fin M => t a < tbar) ⊆ Finset.univ.filter (fun a : Fin M => a.val < j.val) := by
        intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        by_contra hja; push Not at hja
        linarith [ht_mono (Fin.le_def.mpr hja)]
      have hcard_le := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter (fun a : Fin M => a.val < j.val)).card = j.val := by
        refine (Finset.card_bij (fun a _ => a.val)
          (fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact Finset.mem_range.mpr ha)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
            by simp [Finset.mem_range] at hk ⊢; exact hk, rfl⟩)).trans (Finset.card_range j.val)
      omega
    · intro hlt
      have hsub : Finset.univ.filter (fun a : Fin M => a.val ≤ j.val) ⊆ Finset.univ.filter (fun a : Fin M => t a < tbar) := by
        intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact lt_of_le_of_lt (ht_mono (Fin.le_def.mpr ha)) hlt
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter (fun a : Fin M => a.val ≤ j.val)).card = j.val + 1 := by
        refine (Finset.card_bij (fun a _ => a.val)
          (fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact Finset.mem_range.mpr (by omega))
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
            by simp [Finset.mem_range] at hk ⊢; omega, rfl⟩)).trans (Finset.card_range (j.val + 1))
      omega
  have hr_lt_D : r₀ < D := lt_of_lt_of_le hr₀_lt_M (Nat.le_mul_of_pos_left M hB)
  have hθs_eq : ∀ k : Fin D, θs k =
      if h : k.val + r₀ < D then θ₀ ⟨k.val + r₀, h⟩ - tbar / (B : ℝ)
      else 1 + θ₀ ⟨k.val + r₀ - D, by have := k.isLt; omega⟩ - tbar / (B : ℝ) := by
    intro k; dsimp only [θs]
    split_ifs with hlt
    · have hmod : (k.val + r₀) % D = k.val + r₀ := Nat.mod_eq_of_lt hlt
      have hval_ge : 0 ≤ θ₀ ⟨k.val + r₀, hlt⟩ - tbar / (B : ℝ) := by
        dsimp only [θ₀]
        by_cases hq : (k.val + r₀) / M = 0
        · have hr_ge : r₀ ≤ (k.val + r₀) % M := by
            have := Nat.div_add_mod (k.val + r₀) M; rw [hq, mul_zero, zero_add] at this; omega
          have hge_t : tbar ≤ t ⟨(k.val + r₀) % M, Nat.mod_lt _ hM⟩ := by
            by_contra hlt'; have := (hr₀_iff ⟨(k.val + r₀) % M, Nat.mod_lt _ hM⟩).mpr (lt_of_not_ge hlt')
            dsimp only at this; omega
          simp only [hq, Nat.cast_zero, zero_add]
          exact div_le_div_of_nonneg_right hge_t (le_of_lt hB_pos) |> fun h => by linarith
        · have hq1 : (1 : ℝ) ≤ (((k.val + r₀) / M : ℕ) : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq)
          rw [sub_nonneg]; refine div_le_div_of_nonneg_right ?_ (le_of_lt hB_pos)
          linarith [htbar_range.2, (ht_range ⟨(k.val + r₀) % M, Nat.mod_lt _ hM⟩).1]
      have hval_lt : θ₀ ⟨k.val + r₀, hlt⟩ - tbar / (B : ℝ) < 1 := by
        have := (hθ₀_range ⟨k.val + r₀, hlt⟩).2
        have : 0 ≤ tbar / (B : ℝ) := div_nonneg htbar_range.1 (le_of_lt hB_pos)
        linarith
      simp only [hmod]
      exact Int.fract_eq_self.mpr ⟨hval_ge, hval_lt⟩
    · have hkD : k.val < D := k.isLt
      have hsub_lt : k.val + r₀ - D < D := by omega
      have hmod : (k.val + r₀) % D = k.val + r₀ - D := by
        have heq : k.val + r₀ = (k.val + r₀ - D) + D := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]; omega
      have hidx_lt_r : k.val + r₀ - D < r₀ := by omega
      have hq0 : (k.val + r₀ - D) / M = 0 := Nat.div_eq_of_lt (lt_trans hidx_lt_r hr₀_lt_M)
      have hm_eq : (k.val + r₀ - D) % M = k.val + r₀ - D := Nat.mod_eq_of_lt (lt_trans hidx_lt_r hr₀_lt_M)
      have ht_lt : t ⟨(k.val + r₀ - D) % M, Nat.mod_lt _ hM⟩ < tbar :=
        (hr₀_iff ⟨(k.val + r₀ - D) % M, Nat.mod_lt _ hM⟩).mp (by simpa [hm_eq] using hidx_lt_r)
      have hval_lt0 : θ₀ ⟨k.val + r₀ - D, hsub_lt⟩ - tbar / (B : ℝ) < 0 := by
        dsimp only [θ₀]; simp only [hq0, Nat.cast_zero, zero_add]
        rw [sub_neg]; exact div_lt_div_of_pos_right ht_lt hB_pos
      have hval_ge : 0 ≤ 1 + (θ₀ ⟨k.val + r₀ - D, hsub_lt⟩ - tbar / (B : ℝ)) := by
        have := (hθ₀_range ⟨k.val + r₀ - D, hsub_lt⟩).1
        have : tbar / (B : ℝ) < 1 := by
          rw [div_lt_one hB_pos]; linarith [htbar_range.2, show (1 : ℝ) ≤ B by exact_mod_cast hB]
        linarith
      simp only [hmod]
      have hfr : Int.fract (θ₀ ⟨k.val + r₀ - D, hsub_lt⟩ - tbar / (B : ℝ)) =
          Int.fract (1 + (θ₀ ⟨k.val + r₀ - D, hsub_lt⟩ - tbar / (B : ℝ))) :=
        (Int.fract_add_one _).symm.trans (by congr 1; ring)
      rw [hfr, Int.fract_eq_self.mpr ⟨hval_ge, by linarith⟩]; ring
  refine ⟨?_, fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun k => phaseFactor_fract _, ?_⟩
  · intro i j hij
    have hi_lt : i.val < D := i.isLt
    have hj_lt : j.val < D := j.isLt
    have hr_lt_D : r₀ < D := lt_of_lt_of_le hr₀_lt_M (Nat.le_mul_of_pos_left M hB)
    rw [hθs_eq i, hθs_eq j]
    split_ifs with hi hj hj
    · linarith [hθ₀_mono (show (⟨i.val + r₀, hi⟩ : Fin D) ≤ ⟨j.val + r₀, hj⟩ by
        simp only [Fin.le_def]; have := Fin.le_def.mp hij; omega)]
    · linarith [(hθ₀_range ⟨i.val + r₀, hi⟩).2, (hθ₀_range ⟨j.val + r₀ - D, by omega⟩).1]
    · exfalso; have := Fin.le_def.mp hij; omega
    · linarith [hθ₀_mono (show (⟨i.val + r₀ - D, by omega⟩ : Fin D) ≤ ⟨j.val + r₀ - D, by omega⟩ by
        simp only [Fin.le_def]; have := Fin.le_def.mp hij; omega)]
  · intro f
    have hgap_shift : ∀ k : Fin D,
        unfoldedGap θs k = unfoldedGap θ₀ ⟨(k.val + r₀) % D, Nat.mod_lt _ hD_pos⟩ := by
      have hr_lt_D : r₀ < D := lt_of_lt_of_le hr₀_lt_M (Nat.le_mul_of_pos_left M hB)
      intro k; have hk_lt : k.val < D := k.isLt
      unfold unfoldedGap; congr 1
      rw [hθs_eq k]
      have hθ_eq : ∀ (a b : ℕ) (ha : a < D) (hb : b < D), a = b → θ₀ ⟨a, ha⟩ = θ₀ ⟨b, hb⟩ :=
        fun _ _ _ _ h => by subst h; rfl
      by_cases h1 : k.val + 1 < D
      · simp only [h1, ↓reduceDIte, hθs_eq ⟨k.val + 1, h1⟩]
        by_cases h2 : k.val + r₀ + 1 < D
        · have h3 : k.val + r₀ < D := by omega
          have hmod1 : (k.val + r₀) % D = k.val + r₀ := Nat.mod_eq_of_lt h3
          have hlt1 : (k.val + r₀) % D + 1 < D := by omega
          simp only [h3, show k.val + 1 + r₀ < D by omega, hlt1, ↓reduceIte, ↓reduceDIte, hmod1]
          rw [dif_pos h2, sub_sub_sub_cancel_right]
          exact congrArg₂ (· - ·)
            (hθ_eq (k.val + 1 + r₀) (k.val + r₀ + 1) (by omega) (by omega) (by omega))
            (hθ_eq (k.val + r₀) (k.val + r₀) h3 h3 rfl)
        · by_cases h3 : k.val + r₀ < D
          · have hmod1 : (k.val + r₀) % D = k.val + r₀ := Nat.mod_eq_of_lt h3
            have hnot1 : ¬ (k.val + r₀) % D + 1 < D := by omega
            simp only [h3, show ¬ k.val + 1 + r₀ < D by omega, hnot1, ↓reduceIte, ↓reduceDIte, hmod1]
            rw [dif_neg h2, sub_sub_sub_cancel_right]
            exact congrArg₂ (· - ·)
              (congrArg (1 + ·) (hθ_eq (k.val + 1 + r₀ - D) 0 (by omega) hD_pos (by omega)))
              (hθ_eq (k.val + r₀) (k.val + r₀) h3 h3 rfl)
          · have hsub_lt : k.val + r₀ - D < D := by omega
            have hmod1 : (k.val + r₀) % D = k.val + r₀ - D := by
              have heq : k.val + r₀ = (k.val + r₀ - D) + D := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]; omega
            have hlt1 : (k.val + r₀) % D + 1 < D := by omega
            simp only [h3, show ¬ k.val + 1 + r₀ < D by omega, hlt1, ↓reduceIte, ↓reduceDIte, hmod1]
            rw [dif_pos (by omega), show 1 + θ₀ ⟨k.val + 1 + r₀ - D, by omega⟩ - tbar / (B : ℝ) -
              (1 + θ₀ ⟨k.val + r₀ - D, by omega⟩ - tbar / (B : ℝ)) =
              θ₀ ⟨k.val + 1 + r₀ - D, by omega⟩ - θ₀ ⟨k.val + r₀ - D, by omega⟩ by ring]
            exact congrArg₂ (· - ·)
              (hθ_eq (k.val + 1 + r₀ - D) (k.val + r₀ - D + 1) (by omega) (by omega) (by omega))
              (hθ_eq (k.val + r₀ - D) (k.val + r₀ - D) hsub_lt hsub_lt rfl)
      · have hk_last : k.val + 1 = D := by omega
        simp only [h1, ↓reduceDIte, hθs_eq ⟨0, hD_pos⟩]
        by_cases hr0 : r₀ = 0
        · have hmod1 : (k.val + r₀) % D = k.val := by simp [hr0, Nat.mod_eq_of_lt hk_lt]
          simp only [hr0, add_zero, hD_pos, hk_lt, h1, hmod1, ↓reduceIte, ↓reduceDIte, Nat.mod_eq_of_lt hk_lt]
          rw [show 1 + (θ₀ ⟨0, hD_pos⟩ - tbar / (B : ℝ)) - (θ₀ ⟨k.val, hk_lt⟩ - tbar / (B : ℝ)) =
            1 + θ₀ ⟨0, hD_pos⟩ - θ₀ ⟨k.val, hk_lt⟩ by ring]
        · have hlt0 : 0 + r₀ < D := by omega
          have hnot : ¬ k.val + r₀ < D := by omega
          have hmod1 : (k.val + r₀) % D = r₀ - 1 := by
            rw [show k.val + r₀ = (r₀ - 1) + D by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hlt1 : (k.val + r₀) % D + 1 < D := by omega
          simp only [hlt0, hnot, hlt1, ↓reduceIte, ↓reduceDIte, hmod1, show r₀ - 1 + 1 < D by omega]
          rw [show 1 + (θ₀ ⟨0 + r₀, hlt0⟩ - tbar / (B : ℝ)) - (1 + θ₀ ⟨k.val + r₀ - D, by omega⟩ - tbar / (B : ℝ)) =
            θ₀ ⟨0 + r₀, hlt0⟩ - θ₀ ⟨k.val + r₀ - D, by omega⟩ by ring]
          exact congrArg₂ (· - ·)
            (hθ_eq (0 + r₀) (r₀ - 1 + 1) hlt0 (by omega) (by omega))
            (hθ_eq (k.val + r₀ - D) (r₀ - 1) (by omega) (by omega) (by omega))
    have hgap_θ₀ : ∀ k : Fin D, unfoldedGap θ₀ k = s ⟨k.val % M, Nat.mod_lt _ hM⟩ := by
      intro k; unfold unfoldedGap
      have hD_cast : (D : ℝ) = (B : ℝ) * (M : ℝ) := by exact_mod_cast rfl
      rw [hD_cast]
      let q := k.val / M
      let j : Fin M := ⟨k.val % M, Nat.mod_lt _ hM⟩
      have hkj : k.val = q * M + j.val := (Nat.div_add_mod k.val M).symm.trans (by ring)
      have hq_lt : q < B := (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [D] using k.isLt)
      rw [← ht_gaps j]
      by_cases hj : j.val + 1 < M
      · have hk1 : k.val + 1 < D := by
          have h1 : (q + 1) * M ≤ B * M := Nat.mul_le_mul_right M hq_lt
          have h2 : k.val + 1 < (q + 1) * M := by rw [hkj, add_mul, one_mul]; omega
          exact lt_of_lt_of_le h2 h1
        have hq1 : (k.val + 1) / M = q := by
          rw [show k.val + 1 = M * q + (j.val + 1) by rw [hkj]; ring, Nat.mul_add_div hM, Nat.div_eq_of_lt hj, add_zero]
        have hm1 : (k.val + 1) % M = j.val + 1 := by
          rw [show k.val + 1 = M * q + (j.val + 1) by rw [hkj]; ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        simp only [hk1, hj, ↓reduceDIte, θ₀, hq1, hm1]
        change (B : ℝ) * (M : ℝ) * (((q : ℝ) + t ⟨j.val + 1, hj⟩) / B - ((q : ℝ) + t j) / B) = _
        field_simp; ring
      · have hj_last : j.val + 1 = M := by omega
        simp only [hj, ↓reduceDIte]
        by_cases hq1 : q + 1 < B
        · have hk1 : k.val + 1 < D := by
            have h1 : k.val + 1 = (q + 1) * M := by rw [hkj, add_assoc, hj_last]; ring
            rw [h1]; exact Nat.mul_lt_mul_of_pos_right hq1 hM
          have hq' : (k.val + 1) / M = q + 1 := by
            rw [show k.val + 1 = (q + 1) * M by rw [hkj, add_assoc, hj_last]; ring, Nat.mul_div_cancel _ hM]
          have hm' : (k.val + 1) % M = 0 := by
            rw [show k.val + 1 = (q + 1) * M by rw [hkj, add_assoc, hj_last]; ring, Nat.mul_mod_left]
          simp only [hk1, ↓reduceDIte, θ₀, hq', hm', ht0, add_zero]
          change (B : ℝ) * (M : ℝ) * ((((q + 1 : ℕ) : ℝ)) / B - ((q : ℝ) + t j) / B) = _
          push_cast; field_simp; ring
        · have hk_last : ¬ k.val + 1 < D := by
            have h1 : k.val + 1 = (q + 1) * M := by rw [hkj, add_assoc, hj_last]; ring
            have h2 : B * M ≤ (q + 1) * M := Nat.mul_le_mul_right M (by omega)
            rw [h1]; exact not_lt.mpr h2
          simp only [hk_last, ↓reduceDIte, θ₀, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, ht0, add_zero]
          have hq_eq : q + 1 = B := by omega
          have : (B : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hq_eq.symm
          change (B : ℝ) * (M : ℝ) * (1 + (0 : ℝ) / B - ((q : ℝ) + t j) / B) = _
          field_simp; rw [this]; ring
    unfold gapAverage
    simp_rw [hgap_shift, hgap_θ₀]
    let rot : Equiv.Perm (Fin D) :=
      { toFun := fun k => ⟨(k.val + r₀) % D, Nat.mod_lt _ hD_pos⟩
        invFun := fun k => ⟨(k.val + (D - r₀ % D)) % D, Nat.mod_lt _ hD_pos⟩
        left_inv := fun k => Fin.ext <| by
          dsimp only
          have hr_lt : r₀ % D < D := Nat.mod_lt _ hD_pos
          have h1 : ((k.val + r₀) % D + (D - r₀ % D)) % D = (k.val + r₀ + (D - r₀ % D)) % D :=
            Nat.mod_add_mod _ _ _
          rw [h1]
          have h2 : k.val + r₀ + (D - r₀ % D) = k.val + (r₀ / D + 1) * D := by
            have hdm := Nat.div_add_mod r₀ D
            rw [show (r₀ / D + 1) * D = D * (r₀ / D) + D by ring]; omega
          rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
        right_inv := fun k => Fin.ext <| by
          dsimp only
          have hr_lt : r₀ % D < D := Nat.mod_lt _ hD_pos
          have h1 : ((k.val + (D - r₀ % D)) % D + r₀) % D = (k.val + (D - r₀ % D) + r₀) % D :=
            Nat.mod_add_mod _ _ _
          rw [h1]
          have h2 : k.val + (D - r₀ % D) + r₀ = k.val + (r₀ / D + 1) * D := by
            have hdm := Nat.div_add_mod r₀ D
            rw [show (r₀ / D + 1) * D = D * (r₀ / D) + D by ring]; omega
          rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt] }
    change (∑ x : Fin D, f (s ⟨(rot x).val % M, Nat.mod_lt _ hM⟩)) / (D : ℝ) = _
    rw [Fintype.sum_equiv rot _ (fun k : Fin D => f (s ⟨k.val % M, Nat.mod_lt _ hM⟩)) (fun _ => rfl)]
    have hsum_bm : ∑ k : Fin D, f (s ⟨k.val % M, Nat.mod_lt _ hM⟩) =
        (B : ℝ) * ∑ j : Fin M, f (s j) := by
      let e : Fin B × Fin M ≃ Fin D :=
        { toFun := fun ⟨a, j⟩ => ⟨a.val * M + j.val, by
            have ha : a.val + 1 ≤ B := a.isLt
            have h1 : (a.val + 1) * M ≤ B * M := Nat.mul_le_mul_right M ha
            change a.val * M + j.val < B * M; linarith [j.isLt]⟩
          invFun := fun k => (⟨k.val / M, (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [D] using k.isLt)⟩,
            ⟨k.val % M, Nat.mod_lt _ hM⟩)
          left_inv := fun ⟨a, j⟩ => Prod.ext
            (Fin.ext (by dsimp only; rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt j.isLt, add_zero]))
            (Fin.ext (by dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]))
          right_inv := fun k => Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod]) }
      rw [← Fintype.sum_equiv e (fun p => f (s p.2)) (fun k => f (s ⟨k.val % M, Nat.mod_lt _ hM⟩))
        (fun ⟨a, j⟩ => by simp [e, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])]
      rw [Fintype.sum_prod_type]; simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_bm, show (D : ℝ) = (B : ℝ) * (M : ℝ) by exact_mod_cast rfl]
    field_simp

/-! ### Main counterexample construction and theorem -/

lemma exp_diagonal_complex {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i => Complex.exp (v i)) := by
  have hpow : ∀ k : ℕ, (Matrix.diagonal v) ^ k = Matrix.diagonal (fun i => v i ^ k) := fun k => by
    induction k with
    | zero => ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    | succ k ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; congr 1
  rw [show NormedSpace.exp (Matrix.diagonal v) = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • (Matrix.diagonal v) ^ k from
    congrFun (NormedSpace.exp_eq_tsum ℂ) _]
  ext i j
  have hcont : Continuous (fun X : Matrix ι ι ℂ => X i j) := (continuous_apply j).comp (continuous_apply i)
  let ev : Matrix ι ι ℂ →ₗ[ℂ] ℂ := ⟨⟨fun X => X i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hsum' := (matrix_expSeries_summable_complex (Matrix.diagonal v)).hasSum.map ev.toAddMonoidHom hcont
  simp only [Function.comp_def] at hsum'
  change ev.toAddMonoidHom (∑' k : ℕ, (k.factorial : ℂ)⁻¹ • (Matrix.diagonal v) ^ k) = _
  rw [← hsum'.tsum_eq]
  have hterm : ∀ k : ℕ, ev.toAddMonoidHom ((k.factorial : ℂ)⁻¹ • (Matrix.diagonal v) ^ k) =
      (k.factorial : ℂ)⁻¹ * (if i = j then v i ^ k else 0) := fun k => by
    change ((k.factorial : ℂ)⁻¹ • (Matrix.diagonal v) ^ k) i j = _
    rw [hpow, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  rw [tsum_congr hterm, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Complex.exp_eq_exp_ℂ, show NormedSpace.exp (v i) = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • v i ^ k from
      congrFun (NormedSpace.exp_eq_tsum ℂ) _]
    simp only [smul_eq_mul]
  · simp [hij]

lemma exp_neg_I_mul_Z_cancel {n : ℕ} (τ : ℝ) (H : SectorMatrix n) :
    NormedSpace.exp ((-(τ : ℂ) * Complex.I) • (-H)) *
      NormedSpace.exp ((-(τ : ℂ) * Complex.I) • H) = 1 := by
  rw [smul_neg, ← Matrix.exp_add_of_commute _ _ (by rw [Commute, SemiconjBy, neg_mul, mul_neg]),
    neg_add_cancel, NormedSpace.exp_zero]

lemma build_counterexample_at (m : ℕ) :
    ∃ (K : ℕ) (drive : LocalDrive (K + (m + 3) - 1)) (spectrum : SectorEigensystem drive),
      (∀ j b x y, ‖drive.bondTerm j b x y‖ ≤ 3 * Real.pi) ∧
      drive.isResolved ∧
      (∀ i : Fin (sectorDimension (K + (m + 3) - 1)),
        ((spectrum.basisᴴ * (Matrix.diagonal (fun x : SectorIndex (K + (m + 3) - 1) =>
          if x ⟨0, Nat.succ_pos _⟩ then (-1 : ℂ) else 1) * spectrum.basis)) i i).re = 1 ∨
        ((spectrum.basisᴴ * (Matrix.diagonal (fun x : SectorIndex (K + (m + 3) - 1) =>
          if x ⟨0, Nat.succ_pos _⟩ then (-1 : ℂ) else 1) * spectrum.basis)) i i).re = -1) ∧
      (∀ (f : ℝ →ᵇ ℝ) (R δ η : ℝ), 0 < R → 0 < δ → 0 ≤ η →
        (∀ x ∈ Set.Icc 0 R, ∀ y ∈ Set.Icc 0 R, |x - y| < δ → |f x - f y| ≤ η) →
        |gapAverage f spectrum.phase - cueGapAverage (sectorDimension (K + (m + 3) - 1)) f| ≤
          η + 2 * ‖f‖ * (1 / R + 1 / ((2 ^ (m + 2) : ℕ) : ℝ) + R / (δ * ((2 ^ (m + 2) : ℕ) : ℝ)))) := by
  let r : ℕ := m + 3
  have hr : 3 ≤ r := by omega
  let M : ℕ := 2 ^ (r - 1)
  have hM_pos : 0 < M := Nat.pow_pos (by norm_num)
  have hM_eq : M = 2 ^ (m + 2) := by simp [M, r]
  obtain ⟨ρ, hρ_pos, hreach⟩ := local_reachability r hr
  -- Choose K so large that 2π / 2^(K + 1) < ρ
  obtain ⟨K, hK_lt⟩ : ∃ K : ℕ, 2 * Real.pi / (2 : ℝ) ^ (K + 1) < ρ := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.pi / ρ)
    refine ⟨K, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hpow_gt : (K : ℝ) < (2 : ℝ) ^ (K + 1) := by
      have : K < 2 ^ (K + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have := (div_lt_iff₀ hρ_pos).mp hK
    nlinarith
  let B : ℕ := 2 ^ (K + 1)
  have hB_pos : 0 < B := Nat.pow_pos (by norm_num)
  let n : ℕ := K + r - 1
  have hdim : n + 2 = (K + 1) + r := by omega
  let D : ℕ := 2 ^ (n + 1)
  have hD_eq : D = B * M := by
    simp only [D, B, M, ← pow_add]; congr 1; omega
  have hD_pos : 0 < D := Nat.pow_pos (by norm_num)
  have hsec_eq : sectorDimension n = D := rfl
  -- Obtain CUE quantile profile for (D, M)
  obtain ⟨s, t, tbar, hs_nonneg, hs_sum, ht_def, ht_mono, ht_range, ht_gaps, htbar_eq, htbar_range, happrox⟩ :=
    exists_cue_quantile_profile D M hD_pos hM_pos
  have ht0 : t ⟨0, hM_pos⟩ = 0 := by rw [ht_def]; simp
  -- Define fine angles θ_fine on SpinConfig r
  let θ_fine : SpinConfig r → ℝ := fun f =>
    (2 * Real.pi / (B : ℝ)) * (t (fineIdx f) - tbar)
  have hθ_sum : ∀ p : Bool,
      ∑ f ∈ Finset.univ.filter (fun f : SpinConfig r => spinParity f = p), θ_fine f = 0 := by
    intro p
    simp only [θ_fine, ← Finset.mul_sum]
    have hbij : ∑ f ∈ Finset.univ.filter (fun f : SpinConfig r => spinParity f = p),
        (t (fineIdx f) - tbar) = ∑ j : Fin M, (t j - tbar) := by
      refine Finset.sum_bij (fun f _ => fineIdx f) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
        have htail : ∀ i : Fin (r - 1), f₁ ⟨i.val + 1, by omega⟩ = f₂ ⟨i.val + 1, by omega⟩ :=
          fun i => congrFun ((bitFinEquiv (r - 1)).injective heq) i
        have hf0 : f₁ ⟨0, by omega⟩ = f₂ ⟨0, by omega⟩ := by
          have hsum_eq : ∀ f : SpinConfig r,
              (∑ i : Fin r, if f i then (1 : ℕ) else 0) =
              (if f ⟨0, by omega⟩ then 1 else 0) +
              ∑ i : Fin (r - 1), if f ⟨i.val + 1, by omega⟩ then 1 else 0 := by
            intro f
            let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
            rw [← Fintype.sum_equiv e.symm (fun j => if f (e.symm j) then 1 else 0) (fun i => if f i then 1 else 0)
              (fun _ => rfl), Fin.sum_univ_succ]
            congr 1
          have hp_eq : spinParity f₁ = spinParity f₂ := hf₁.trans hf₂.symm
          unfold spinParity at hp_eq; rw [hsum_eq f₁, hsum_eq f₂] at hp_eq
          have hts : (∑ i : Fin (r - 1), if f₁ ⟨i.val + 1, by omega⟩ then (1 : ℕ) else 0) =
              ∑ i : Fin (r - 1), if f₂ ⟨i.val + 1, by omega⟩ then 1 else 0 :=
            Finset.sum_congr rfl fun i _ => by rw [htail i]
          rw [hts] at hp_eq
          set s_tail := ∑ i : Fin (r - 1), if f₂ ⟨i.val + 1, by omega⟩ then 1 else 0
          cases h1 : f₁ ⟨0, by omega⟩ <;> cases h2 : f₂ ⟨0, by omega⟩ <;>
            simp [h1, h2] at hp_eq ⊢
          · exfalso
            have h0eq : (0 : Fin r) = ⟨0, by omega⟩ := rfl
            simp only [h0eq, h1, h2, Bool.false_eq_true, ↓reduceIte, zero_add] at hp_eq
            have h1p : (1 + s_tail) % 2 ≠ s_tail % 2 := by rw [Nat.add_mod]; omega
            have hiff : (s_tail % 2 = 1) ↔ ((1 + s_tail) % 2 = 1) := by simpa using congrArg (· = true) hp_eq
            omega
          · exfalso
            have h0eq : (0 : Fin r) = ⟨0, by omega⟩ := rfl
            simp only [h0eq, h1, h2, Bool.false_eq_true, ↓reduceIte, zero_add] at hp_eq
            have h1p : (1 + s_tail) % 2 ≠ s_tail % 2 := by rw [Nat.add_mod]; omega
            have hiff : ((1 + s_tail) % 2 = 1) ↔ (s_tail % 2 = 1) := by simpa using congrArg (· = true) hp_eq
            omega
        funext i
        by_cases hi : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi; rw [this, hf0]
        · have := htail ⟨i.val - 1, by omega⟩
          have harg : (⟨i.val - 1 + 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
          rwa [harg] at this
      · intro j _
        let g := (bitFinEquiv (r - 1)).symm j
        let b0 : Bool := xor p (spinParity g)
        let f : SpinConfig r := fun i =>
          if hi : i.val = 0 then b0 else g ⟨i.val - 1, by omega⟩
        refine ⟨f, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsum_f : (∑ i : Fin r, if f i then (1 : ℕ) else 0) =
              (if b0 then 1 else 0) + ∑ i : Fin (r - 1), if g i then 1 else 0 := by
            let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
            rw [← Fintype.sum_equiv e.symm (fun k => if f (e.symm k) then 1 else 0) (fun i => if f i then 1 else 0)
              (fun _ => rfl), Fin.sum_univ_succ]
            congr 1
          set sg := ∑ i : Fin (r - 1), if g i then 1 else 0
          have hsf : spinParity f = decide (((if b0 then 1 else 0) + sg) % 2 = 1) := by
            unfold spinParity; rw [hsum_f]
          have hsg : spinParity g = decide (sg % 2 = 1) := rfl
          rw [hsf]; dsimp only [b0]; simp only [hsg]
          cases p <;> by_cases hodd : sg % 2 = 1 <;> simp [hodd, Nat.add_mod] <;> omega
        · have hg_eq : (fun i : Fin (r - 1) => f ⟨i.val + 1, by omega⟩) = g := by
            funext i; simp [f]
          simp [fineIdx, hg_eq, g]
    rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, htbar_eq]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have : (M : ℝ) * ((∑ j : Fin M, t j) / M) = ∑ j : Fin M, t j := by field_simp
    rw [this, sub_self, mul_zero]
  have hθ_bd : ∀ f : SpinConfig r, |θ_fine f| < ρ := by
    intro f
    have hdiff : |t (fineIdx f) - tbar| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(ht_range (fineIdx f)).1, (ht_range (fineIdx f)).2, htbar_range.1, htbar_range.2]
    calc |θ_fine f| = (2 * Real.pi / (B : ℝ)) * |t (fineIdx f) - tbar| := by
          simp [θ_fine, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (B : ℝ))]
      _ ≤ 2 * Real.pi / (B : ℝ) := mul_le_of_le_one_right (by positivity) hdiff
      _ < ρ := by simpa [B] using hK_lt
  obtain ⟨steps₂, dur₂, h₂, hdur₂_pos, hdur₂_sum, hh₂_herm, hh₂_par, hh₂_norm, hprod₂⟩ :=
    hreach θ_fine (hθ_sum false) (hθ_sum true) hθ_bd
  -- Build the 3-slot LocalDrive n:
  -- Slot 1 (1 step): coarse onsite Hamiltonian with duration 1/3, scaled by 3
  -- Slot 2 (steps₂ steps): fine drive embedded on bonds K+1..K+r-1, duration dur₂/3, scaled by 3
  -- Slot 3 (4*(n+1) steps): identity loops +Z_{b+1}, -Z_{b+1}, +X_b X_{b+1}, -X_b X_{b+1}, duration 1/(12*(n+1))
  let steps₃ : ℕ := 4 * (n + 1)
  let steps : ℕ := 1 + steps₂ + steps₃
  let dur : Fin steps → ℝ := fun k =>
    if k.val = 0 then 1 / 3
    else if h : k.val - 1 < steps₂ then dur₂ ⟨k.val - 1, h⟩ / 3
    else 1 / (12 * ((n + 1 : ℕ) : ℝ))
  let bondSlot1 : Fin (n + 1) → BondMatrix := fun b =>
    if b.val < K + 1 then bondProj1 ((-6 * Real.pi / (2 : ℝ) ^ (b.val + 1) : ℝ) : ℂ) else 0
  let bondSlot2 (j : Fin steps₂) : Fin (n + 1) → BondMatrix := fun b =>
    if h : K + 1 ≤ b.val ∧ b.val - (K + 1) < r - 1 then
      (3 : ℂ) • h₂ j ⟨b.val - (K + 1), h.2⟩
    else 0
  let bondSlot3 (j : Fin steps₃) : Fin (n + 1) → BondMatrix := fun b =>
    let q : ℕ := j.val / 4
    let rem : ℕ := j.val % 4
    if b.val = q then
      if rem = 0 then bondZ1
      else if rem = 1 then -bondZ1
      else if rem = 2 then bondXX
      else -bondXX
    else 0
  let bondTerm : Fin steps → Fin (n + 1) → BondMatrix := fun k =>
    if k.val = 0 then bondSlot1
    else if h : k.val - 1 < steps₂ then bondSlot2 ⟨k.val - 1, h⟩
    else bondSlot3 ⟨k.val - 1 - steps₂, by omega⟩
  let drive : LocalDrive n :=
    { steps := steps
      duration := dur
      duration_pos := fun k => by
        dsimp only [dur]; split_ifs with h0 h1
        · norm_num
        · exact div_pos (hdur₂_pos _) (by norm_num)
        · positivity
      period_one := by
        let e : Fin 1 ⊕ (Fin steps₂ ⊕ Fin steps₃) ≃ Fin steps :=
          (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by omega)))
        rw [← Fintype.sum_equiv e (fun s => dur (e s)) dur (fun _ => rfl),
          Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hs1 : ∑ i : Fin 1, dur (e (Sum.inl i)) = 1 / 3 := by
          have heq : ∀ i : Fin 1, (e (Sum.inl i)).val = 0 := fun i => by
            simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
              finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
            omega
          have hdur1 : ∀ i : Fin 1, dur (e (Sum.inl i)) = 1 / 3 := fun i => by
            dsimp only [dur]; rw [heq i]; simp
          simp_rw [hdur1]; simp
        have hs2 : ∑ i : Fin steps₂, dur (e (Sum.inr (Sum.inl i))) = 1 / 3 := by
          have heq : ∀ i : Fin steps₂, dur (e (Sum.inr (Sum.inl i))) = dur₂ i / 3 := fun i => by
            have hv : (e (Sum.inr (Sum.inl i))).val = 1 + i.val := by
              simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
                finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply,
                Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
            dsimp only [dur]; rw [hv]
            simp [i.isLt]
          simp_rw [heq, ← Finset.sum_div, hdur₂_sum]
        have hs3 : ∑ i : Fin steps₃, dur (e (Sum.inr (Sum.inr i))) = 1 / 3 := by
          have heq : ∀ i : Fin steps₃, dur (e (Sum.inr (Sum.inr i))) = 1 / (12 * ((n + 1 : ℕ) : ℝ)) := fun i => by
            have hv : (e (Sum.inr (Sum.inr i))).val = 1 + (steps₂ + i.val) := by
              simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
                finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
            dsimp only [dur]; rw [hv]
            have hne0 : 1 + (steps₂ + i.val) ≠ 0 := by omega
            have hnot : ¬ (1 + (steps₂ + i.val) - 1 < steps₂) := by omega
            simp [hne0, hnot]
          simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, steps₃]
          have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast; field_simp; ring
        rw [hs1, hs2, hs3]; norm_num
      bondTerm := bondTerm
      hermitian := fun k b => by
        dsimp only [bondTerm]; split_ifs
        · dsimp only [bondSlot1]; split_ifs
          · exact bondProj1_herm
          · exact Matrix.isHermitian_zero
        · dsimp only [bondSlot2]; split_ifs
          · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hh₂_herm _ _).eq]; simp
          · exact Matrix.isHermitian_zero
        · dsimp only [bondSlot3]; split_ifs
          · exact bondZ1_herm
          · rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, bondZ1_herm.eq]
          · exact bondXX_herm
          · rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, bondXX_herm.eq]
          · exact Matrix.isHermitian_zero
      parity_preserving := fun k b x y hp => by
        dsimp only [bondTerm]; split_ifs
        · dsimp only [bondSlot1]; split_ifs
          · exact bondProj1_par _ x y hp
          · rfl
        · dsimp only [bondSlot2]; split_ifs
          · simp [hh₂_par _ _ x y hp]
          · rfl
        · dsimp only [bondSlot3]; split_ifs
          · exact bondZ1_par x y hp
          · simp [bondZ1_par x y hp]
          · exact bondXX_par x y hp
          · simp [bondXX_par x y hp]
          · rfl }
  -- Bound on bondTerm entries: ≤ 3π
  have hbound : ∀ k b x y, ‖drive.bondTerm k b x y‖ ≤ 3 * Real.pi := by
    intro k b x y
    dsimp only [drive, bondTerm]; split_ifs with h0 hk
    · dsimp only [bondSlot1]; split_ifs
      · dsimp only [bondProj1]; split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
            show (-6 * Real.pi) = -(6 * Real.pi) by ring, abs_neg,
            abs_of_pos (by positivity : 0 < 6 * Real.pi),
            abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (b.val + 1))]
          have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (b.val + 1) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
              _ ≤ (2 : ℝ) ^ (b.val + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
        · simp; positivity
      · simp; positivity
    · dsimp only [bondSlot2]; split_ifs with hb
      · simp only [Matrix.smul_apply, smul_eq_mul, norm_mul]
        have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
        rw [h3]; nlinarith [hh₂_norm ⟨k.val - 1, hk⟩ ⟨b.val - (K + 1), hb.2⟩ x y, Real.pi_gt_three]
      · simp; positivity
    · dsimp only [bondSlot3]; split_ifs
      · linarith [bondZ1_norm x y, Real.pi_gt_three]
      · simp; linarith [bondZ1_norm x y, Real.pi_gt_three]
      · linarith [bondXX_norm x y, Real.pi_gt_three]
      · simp; linarith [bondXX_norm x y, Real.pi_gt_three]
      · simp; positivity
  have hsteps_eq : drive.steps = 1 + steps₂ + steps₃ := rfl
  have hsteps3_eq : steps₃ = 4 * (n + 1) := rfl
  -- Resolution: Slot 3 contains ±Z_{b+1} and ±X_b X_{b+1} for all b
  have hres : drive.isResolved := by
    intro A hcomm
    have hH3 : ∀ j : Fin steps₃,
        drive.hamiltonian ⟨1 + steps₂ + j.val, by rw [hsteps_eq]; omega⟩ =
          bondBlock ⟨j.val / 4, by omega⟩
            (if j.val % 4 = 0 then bondZ1
             else if j.val % 4 = 1 then -bondZ1
             else if j.val % 4 = 2 then bondXX
             else -bondXX) := by
      intro j
      unfold LocalDrive.hamiltonian
      have hbt : drive.bondTerm ⟨1 + steps₂ + j.val, by rw [hsteps_eq]; omega⟩ = bondSlot3 j := by
        simp [drive, bondTerm, show 1 + steps₂ + j.val ≠ 0 by omega,
          show ¬ (1 + steps₂ + j.val - 1 < steps₂) by omega]
        congr 1; ext; dsimp only; omega
      rw [hbt, Finset.sum_eq_single ⟨j.val / 4, by omega⟩]
      · simp [bondSlot3]
      · intro b _ hne
        have : b.val ≠ j.val / 4 := fun h => hne (Fin.ext h)
        simp only [bondSlot3, this, ↓reduceIte]
        ext x y; simp [bondBlock]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine commutant_scalar_of_Z_XX A ?_ ?_
    · intro b
      have h := hcomm ⟨1 + steps₂ + (4 * b.val), by rw [hsteps_eq]; omega⟩
      rw [hH3 ⟨4 * b.val, by omega⟩] at h
      simpa [show (4 * b.val) / 4 = b.val by omega, show (4 * b.val) % 4 = 0 by omega] using h
    · intro b
      have h := hcomm ⟨1 + steps₂ + (4 * b.val + 2), by rw [hsteps_eq]; omega⟩
      rw [hH3 ⟨4 * b.val + 2, by omega⟩] at h
      simpa [show (4 * b.val + 2) / 4 = b.val by omega, show (4 * b.val + 2) % 4 = 2 by omega] using h
  -- Compute drive.floquet = diagonal (fun x => phaseFactor ((a_x + t(fineIdx f_x) - tbar) / B))
  have hfloq : drive.floquet = Matrix.diagonal fun x : SectorIndex n =>
      phaseFactor (((bitFinEquiv (K + 1) (prefixBits hdim (evenConfig x))).val : ℝ) / B +
        (t (fineIdx (fineBits hdim (evenConfig x))) - tbar) / B) := by
    let stepU (k : Fin steps) : SectorMatrix n :=
      NormedSpace.exp ((-(drive.duration k : ℂ) * Complex.I) • drive.hamiltonian k)
    have hsplit_list : List.ofFn stepU =
        [stepU ⟨0, by omega⟩] ++
        (List.ofFn fun j : Fin steps₂ => stepU ⟨1 + j.val, by omega⟩) ++
        (List.ofFn fun j : Fin steps₃ => stepU ⟨1 + steps₂ + j.val, by omega⟩) := by
      apply List.ext_getElem
      · simp [steps]; omega
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_append, List.length_singleton, List.length_ofFn]
        split_ifs with ha hb
        · have : i = 0 := by omega
          subst this; rfl
        · congr 1; ext; dsimp only; omega
        · congr 1; ext; simp only [List.length_append, List.length_singleton, List.length_ofFn] at h1 h2 ha ⊢
          have hhi : i < 1 + steps₂ + steps₃ := by simpa [steps] using h1
          have hlo : ¬ i < 1 + steps₂ := by omega
          change i = 1 + steps₂ + (i - (1 + steps₂)); omega
    have hslot3_prod : (List.ofFn fun j : Fin steps₃ => stepU ⟨1 + steps₂ + j.val, by omega⟩).reverse.prod = 1 := by
      have hpair : ∀ (b : Fin (n + 1)),
          let τ : ℝ := 1 / (12 * ((n + 1 : ℕ) : ℝ))
          stepU ⟨1 + steps₂ + (4 * b.val + 3), by omega⟩ *
          stepU ⟨1 + steps₂ + (4 * b.val + 2), by omega⟩ *
          stepU ⟨1 + steps₂ + (4 * b.val + 1), by omega⟩ *
          stepU ⟨1 + steps₂ + (4 * b.val), by omega⟩ = 1 := by
        intro b τ
        have hH_at : ∀ (q : ℕ) (hq : q < 4),
            drive.hamiltonian ⟨1 + steps₂ + (4 * b.val + q), by have := b.isLt; rw [hsteps_eq, hsteps3_eq]; omega⟩ =
            bondBlock b (if q = 0 then bondZ1 else if q = 1 then -bondZ1 else if q = 2 then bondXX else -bondXX) := by
          intro q hq; unfold LocalDrive.hamiltonian
          have hbt : drive.bondTerm ⟨1 + steps₂ + (4 * b.val + q), by have := b.isLt; rw [hsteps_eq, hsteps3_eq]; omega⟩ =
              bondSlot3 ⟨4 * b.val + q, by have := b.isLt; rw [hsteps3_eq]; omega⟩ := by
            simp [drive, bondTerm, show 1 + steps₂ + (4 * b.val + q) ≠ 0 by omega,
              show ¬ (1 + steps₂ + (4 * b.val + q) - 1 < steps₂) by omega]
            congr 1; ext; dsimp only; omega
          rw [hbt, Finset.sum_eq_single b]
          · simp [bondSlot3, show (4 * b.val + q) / 4 = b.val by omega,
              show (4 * b.val + q) % 4 = q by omega]
          · intro b' _ hne
            have : b'.val ≠ b.val := fun h => hne (Fin.ext h)
            simp only [bondSlot3, show (4 * b.val + q) / 4 = b.val by omega, this, ↓reduceIte]
            ext x y; simp [bondBlock]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hd_at : ∀ (q : ℕ) (hq : q < 4), drive.duration ⟨1 + steps₂ + (4 * b.val + q), by have := b.isLt; rw [hsteps_eq, hsteps3_eq]; omega⟩ = τ := by
          intro q _; simp [drive, dur, τ, show 1 + steps₂ + (4 * b.val + q) ≠ 0 by omega,
            show ¬ (1 + steps₂ + (4 * b.val + q) - 1 < steps₂) by omega]
        have hneg_blk : ∀ M : BondMatrix, bondBlock b (-M) = -bondBlock b M := fun M => by
          ext x y; simp only [bondBlock, Matrix.neg_apply]; split_ifs <;> simp
        have h0eq : (⟨1 + steps₂ + 4 * b.val, by have := b.isLt; rw [hsteps_eq, hsteps3_eq]; omega⟩ : Fin drive.steps) =
            ⟨1 + steps₂ + (4 * b.val + 0), by have := b.isLt; rw [hsteps_eq, hsteps3_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
        simp only [stepU, h0eq, hd_at 0 (by omega), hd_at 1 (by omega), hd_at 2 (by omega), hd_at 3 (by omega),
          hH_at 0 (by omega), hH_at 1 (by omega), hH_at 2 (by omega), hH_at 3 (by omega),
          ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          show (3 : ℕ) ≠ 2 by decide, hneg_blk]
        rw [mul_assoc (NormedSpace.exp ((-(τ : ℂ) * Complex.I) • (-bondBlock b bondXX)) *
              NormedSpace.exp ((-(τ : ℂ) * Complex.I) • bondBlock b bondXX)),
            exp_neg_I_mul_Z_cancel, one_mul, exp_neg_I_mul_Z_cancel]
      have hquad : ∀ k : ℕ, k ≤ n + 1 →
          ((List.ofFn fun j : Fin steps₃ => stepU ⟨1 + steps₂ + j.val, by omega⟩).take (4 * k)).reverse.prod = 1 := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have htake : (List.ofFn fun j : Fin steps₃ => stepU ⟨1 + steps₂ + j.val, by omega⟩).take (4 * (k + 1)) =
              (List.ofFn fun j : Fin steps₃ => stepU ⟨1 + steps₂ + j.val, by omega⟩).take (4 * k) ++
              [stepU ⟨1 + steps₂ + (4 * k), by omega⟩,
               stepU ⟨1 + steps₂ + (4 * k + 1), by omega⟩,
               stepU ⟨1 + steps₂ + (4 * k + 2), by omega⟩,
               stepU ⟨1 + steps₂ + (4 * k + 3), by omega⟩] := by
            apply List.ext_getElem
            · simp [steps₃]; omega
            · intro i h1 h2
              have hmin : min (4 * k) steps₃ = 4 * k := Nat.min_eq_left (by omega)
              simp only [List.getElem_take, List.getElem_ofFn, List.getElem_append,
                List.length_take, List.length_ofFn, hmin]
              split_ifs with hlt
              · rfl
              · have hi_lt : i < 4 * (k + 1) := (by simpa [List.length_take] using h1 : i < 4 * (k + 1) ∧ _).1
                have hcases : i - 4 * k = 0 ∨ i - 4 * k = 1 ∨ i - 4 * k = 2 ∨ i - 4 * k = 3 := by omega
                rcases hcases with h | h | h | h
                · have hi_eq : i = 4 * k := by omega
                  simp [h, hi_eq]
                · have hi_eq : i = 4 * k + 1 := by omega
                  simp [h, hi_eq]
                · have hi_eq : i = 4 * k + 2 := by omega
                  simp [h, hi_eq]
                · have hi_eq : i = 4 * k + 3 := by omega
                  simp [h, hi_eq]
          rw [htake, List.reverse_append, List.prod_append, ih (by omega), mul_one]
          simpa [mul_assoc] using hpair ⟨k, hk⟩
      have hall := hquad (n + 1) le_rfl
      have hlen : (List.ofFn fun j : Fin steps₃ => stepU ⟨1 + steps₂ + j.val, by omega⟩).length = 4 * (n + 1) := by
        rw [List.length_ofFn]
      rw [← hlen, List.take_length] at hall
      exact hall
    have hslot2_prod : (List.ofFn fun j : Fin steps₂ => stepU ⟨1 + j.val, by omega⟩).reverse.prod =
        Matrix.diagonal fun x : SectorIndex n =>
          phaseFactor ((t (fineIdx (fineBits hdim (evenConfig x))) - tbar) / B) := by
      have hstep_eq : ∀ j : Fin steps₂,
          stepU ⟨1 + j.val, by omega⟩ =
          embedFine hdim (NormedSpace.exp ((-(dur₂ j : ℂ) * Complex.I) • ∑ b : Fin (r - 1), fullBondBlock b (h₂ j b))) := by
        intro j
        have hd : drive.duration ⟨1 + j.val, by rw [hsteps_eq]; omega⟩ = dur₂ j / 3 := by
          simp [drive, dur, j.isLt]
        have hH : drive.hamiltonian ⟨1 + j.val, by rw [hsteps_eq]; omega⟩ =
            (3 : ℂ) • embedFine hdim (∑ b : Fin (r - 1), fullBondBlock b (h₂ j b)) := by
          unfold LocalDrive.hamiltonian
          have hbt : drive.bondTerm ⟨1 + j.val, by rw [hsteps_eq]; omega⟩ = bondSlot2 j := by
            simp [drive, bondTerm, j.isLt]
          rw [hbt]
          have hsub : ∑ b : Fin (n + 1), bondBlock b (bondSlot2 j b) =
              ∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => K + 1 ≤ b.val ∧ b.val - (K + 1) < r - 1),
                bondBlock b (bondSlot2 j b) := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_).symm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            ext x y; simp only [bondBlock, bondSlot2, hb, ↓reduceDIte]; split_ifs <;> rfl
          rw [hsub]
          have hbij : ∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => K + 1 ≤ b.val ∧ b.val - (K + 1) < r - 1),
                bondBlock b (bondSlot2 j b) =
              ∑ b : Fin (r - 1), (3 : ℂ) • bondBlock ⟨K + 1 + b.val, by omega⟩ (h₂ j b) := by
            refine Finset.sum_bij (fun b hb => ⟨b.val - (K + 1), (Finset.mem_filter.mp hb).2.2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun b₁ hb₁ b₂ hb₂ heq => Fin.ext (by
                have h1 := (Finset.mem_filter.mp hb₁).2.1
                have h2 := (Finset.mem_filter.mp hb₂).2.1
                have := congrArg Fin.val heq; simp at this; omega))
              (fun b _ => ⟨⟨K + 1 + b.val, by omega⟩, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact b.isLt⟩,
                Fin.ext (by dsimp only; omega)⟩)
              (fun b hb => by
                have hcond := (Finset.mem_filter.mp hb).2
                have hb_eq : (⟨K + 1 + (b.val - (K + 1)), by omega⟩ : Fin (n + 1)) = b :=
                  Fin.ext (by dsimp only; omega)
                rw [hb_eq]; ext x y
                simp only [Matrix.smul_apply, smul_eq_mul, bondBlock, bondSlot2, dif_pos hcond]
                by_cases hc : ∀ i : Fin (n + 2), i ≠ b.castSucc → i ≠ b.succ → evenConfig x i = evenConfig y i
                · rw [if_pos hc, if_pos hc]
                · rw [if_neg hc, if_neg hc, mul_zero])
          rw [hbij]; simp_rw [embedFine_bondBlock hdim]
          ext x y; simp only [embedFine, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          split_ifs <;> simp [Finset.mul_sum]
        have hpar : ∀ f g : SpinConfig r, spinParity f ≠ spinParity g →
            ((-(dur₂ j : ℂ) * Complex.I) • ∑ b : Fin (r - 1), fullBondBlock b (h₂ j b)) f g = 0 := by
          intro f g hne
          simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
          simp only [fullBondBlock]; split_ifs with h
          · have hbp : (f ⟨b.val, by omega⟩ != f ⟨b.val + 1, by omega⟩) ≠
                (g ⟨b.val, by omega⟩ != g ⟨b.val + 1, by omega⟩) := by
              intro heq; apply hne
              let i1 : Fin r := ⟨b.val, by omega⟩; let i2 : Fin r := ⟨b.val + 1, by omega⟩
              have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
              have hsplit : ∀ w : Fin r → ℕ, ∑ i : Fin r, w i =
                  w i1 + w i2 + ∑ i ∈ (Finset.univ.erase i1).erase i2, w i := fun w => by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩), add_assoc]
              have hrest : (∑ i ∈ (Finset.univ.erase i1).erase i2, if f i then 1 else 0) =
                  ∑ i ∈ (Finset.univ.erase i1).erase i2, if g i then 1 else 0 :=
                Finset.sum_congr rfl fun i hi => by
                  rw [h i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)]
              unfold spinParity
              rw [hsplit (fun i => if f i then 1 else 0), hsplit (fun i => if g i then 1 else 0), hrest]
              cases h1 : f i1 <;> cases h2 : f i2 <;> cases h3 : g i1 <;> cases h4 : g i2 <;>
                simp [i1, i2, h1, h2, h3, h4] at heq ⊢ <;> omega
            exact hh₂_par j b _ _ hbp
          · rfl
        have hsmul : (-(drive.duration ⟨1 + j.val, by rw [hsteps_eq]; omega⟩ : ℂ) * Complex.I) •
            drive.hamiltonian ⟨1 + j.val, by rw [hsteps_eq]; omega⟩ =
            embedFine hdim ((-(dur₂ j : ℂ) * Complex.I) • ∑ b : Fin (r - 1), fullBondBlock b (h₂ j b)) := by
          rw [hd, hH, smul_smul]; ext x y
          simp only [embedFine, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring
        change NormedSpace.exp _ = _; rw [hsmul, embedFine_exp hdim (by omega) _ hpar]
      simp_rw [hstep_eq]
      -- Push embedFine through reverse.prod
      have hprod_emb : ∀ L : List (FullMatrix r),
          (∀ A ∈ L, ∀ f g, spinParity f ≠ spinParity g → A f g = 0) →
          (L.map (embedFine hdim)).prod = embedFine hdim L.prod := by
        intro L; induction L with
        | nil => intro _; exact (embedFine_one hdim (by omega)).symm
        | cons A As ih =>
          intro hpar
          simp only [List.map_cons, List.prod_cons]
          rw [ih (fun B hB => hpar B (List.mem_cons_of_mem _ hB)),
            ← embedFine_mul hdim (by omega) A As.prod (hpar A (List.mem_cons_self ..))]
      have hrev_eq : (List.ofFn fun j : Fin steps₂ =>
            embedFine hdim (NormedSpace.exp ((-(dur₂ j : ℂ) * Complex.I) • ∑ b : Fin (r - 1), fullBondBlock b (h₂ j b)))).reverse =
          (List.ofFn fun j : Fin steps₂ =>
            NormedSpace.exp ((-(dur₂ j : ℂ) * Complex.I) • ∑ b : Fin (r - 1), fullBondBlock b (h₂ j b))).reverse.map (embedFine hdim) := by
        rw [List.map_reverse, List.map_ofFn]; rfl
      rw [hrev_eq, hprod_emb]
      · rw [hprod₂]; ext x y
        simp only [embedFine, Matrix.diagonal_apply]
        by_cases hxy : x = y
        · subst hxy; simp [θ_fine, phaseFactor]; congr 1; push_cast; ring
        · simp only [hxy, ↓reduceIte]
          split_ifs with h1 h2
          · exfalso; apply hxy; funext i
            have hev : evenConfig x = evenConfig y := funext fun j => by
              by_cases hj : j.val < K + 1
              · exact congrFun h1 ⟨j.val, hj⟩
              · have := congrFun h2 ⟨j.val - (K + 1), by omega⟩
                simp only [fineBits] at this
                have harg : (⟨K + 1 + (j.val - (K + 1)), by omega⟩ : Fin (n + 2)) = j :=
                  Fin.ext (by dsimp only; omega)
                rwa [harg] at this
            have := congrFun hev i.succ; simpa [evenConfig] using this
          · rfl
          · rfl
      · intro A hA f g hne
        simp only [List.mem_reverse, List.mem_ofFn] at hA
        obtain ⟨j, rfl⟩ := hA
        have hpar_H : ∀ u v : SpinConfig r, spinParity u ≠ spinParity v →
            ((-(dur₂ j : ℂ) * Complex.I) • ∑ b : Fin (r - 1), fullBondBlock b (h₂ j b)) u v = 0 := by
          intro u v huv; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
          simp only [fullBondBlock]; split_ifs with hc
          · have hbp : (u ⟨b.val, by omega⟩ != u ⟨b.val + 1, by omega⟩) ≠
                (v ⟨b.val, by omega⟩ != v ⟨b.val + 1, by omega⟩) := by
              intro heq; apply huv
              let i1 : Fin r := ⟨b.val, by omega⟩; let i2 : Fin r := ⟨b.val + 1, by omega⟩
              have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
              have hsp : ∀ w : Fin r → ℕ, ∑ i : Fin r, w i =
                  w i1 + w i2 + ∑ i ∈ (Finset.univ.erase i1).erase i2, w i := fun w => by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩), add_assoc]
              have hrest : (∑ i ∈ (Finset.univ.erase i1).erase i2, if u i then 1 else 0) =
                  ∑ i ∈ (Finset.univ.erase i1).erase i2, if v i then 1 else 0 :=
                Finset.sum_congr rfl fun i hi => by
                  rw [hc i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)]
              unfold spinParity
              rw [hsp (fun i => if u i then 1 else 0), hsp (fun i => if v i then 1 else 0), hrest]
              cases h1 : u i1 <;> cases h2 : u i2 <;> cases h3 : v i1 <;> cases h4 : v i2 <;>
                simp [i1, i2, h1, h2, h3, h4] at heq ⊢ <;> omega
            exact hh₂_par j b _ _ hbp
          · rfl
        have hpow_par : ∀ k : ℕ, ∀ u v, spinParity u ≠ spinParity v →
            (((-(dur₂ j : ℂ) * Complex.I) • ∑ b : Fin (r - 1), fullBondBlock b (h₂ j b)) ^ k) u v = 0 := by
          intro k; induction k with
          | zero => intro u v h; simp [Matrix.one_apply, show u ≠ v from fun he => h (he ▸ rfl)]
          | succ k ih =>
            intro u v h; rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ => ?_
            by_cases hz : spinParity u = spinParity z
            · rw [hpar_H z v (hz ▸ h), mul_zero]
            · rw [ih u z hz, zero_mul]
        have hcont : Continuous (fun X : FullMatrix r => X f g) := (continuous_apply g).comp (continuous_apply f)
        let ev : FullMatrix r →ₗ[ℂ] ℂ := ⟨⟨fun X => X f g, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        set Mj : FullMatrix r := (-(dur₂ j : ℂ) * Complex.I) • ∑ b : Fin (r - 1), fullBondBlock b (h₂ j b)
        have hsum := (matrix_expSeries_summable_complex Mj).hasSum
        have hsum' := hsum.map ev.toAddMonoidHom hcont
        simp only [Function.comp_def] at hsum'
        rw [show NormedSpace.exp Mj = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • Mj ^ k from
          congrFun (NormedSpace.exp_eq_tsum ℂ) _]
        change ev.toAddMonoidHom (∑' k : ℕ, (k.factorial : ℂ)⁻¹ • Mj ^ k) = 0
        rw [← hsum'.tsum_eq]
        have hzero : ∀ k : ℕ, ev.toAddMonoidHom ((k.factorial : ℂ)⁻¹ • Mj ^ k) = 0 := fun k => by
          change ((k.factorial : ℂ)⁻¹ • Mj ^ k) f g = 0
          simp [Matrix.smul_apply, hpow_par k f g hne]
        rw [tsum_congr hzero, tsum_zero]
    have hslot1 : stepU ⟨0, by omega⟩ = Matrix.diagonal fun x : SectorIndex n =>
        phaseFactor (((bitFinEquiv (K + 1) (prefixBits hdim (evenConfig x))).val : ℝ) / B) := by
      have hd : drive.duration ⟨0, by rw [hsteps_eq]; omega⟩ = 1 / 3 := by simp [drive, dur]
      have hH : drive.hamiltonian ⟨0, by rw [hsteps_eq]; omega⟩ = Matrix.diagonal fun x : SectorIndex n =>
          ∑ i : Fin (K + 1), if prefixBits hdim (evenConfig x) i then
            ((-6 * Real.pi / (2 : ℝ) ^ (i.val + 1) : ℝ) : ℂ) else 0 := by
        unfold LocalDrive.hamiltonian
        have hbt : drive.bondTerm ⟨0, by rw [hsteps_eq]; omega⟩ = bondSlot1 := by simp [drive, bondTerm]
        rw [hbt]
        have hterm : ∀ b : Fin (n + 1), bondBlock b (bondSlot1 b) =
            Matrix.diagonal fun x : SectorIndex n =>
              if hb : b.val < K + 1 then
                if evenConfig x b.castSucc then ((-6 * Real.pi / (2 : ℝ) ^ (b.val + 1) : ℝ) : ℂ) else 0
              else 0 := by
          intro b; dsimp only [bondSlot1]; split_ifs with hb
          · exact bondBlock_proj1 b _
          · ext x y; simp [bondBlock, Matrix.diagonal_apply]
        simp_rw [hterm]
        have hdiag_sum : (∑ b : Fin (n + 1), Matrix.diagonal fun x : SectorIndex n =>
              if hb : b.val < K + 1 then
                if evenConfig x b.castSucc then ((-6 * Real.pi / (2 : ℝ) ^ (b.val + 1) : ℝ) : ℂ) else 0
              else 0) =
            Matrix.diagonal fun x : SectorIndex n =>
              ∑ b : Fin (n + 1), if hb : b.val < K + 1 then
                if evenConfig x b.castSucc then ((-6 * Real.pi / (2 : ℝ) ^ (b.val + 1) : ℝ) : ℂ) else 0
              else 0 := by
          ext x y; simp only [Matrix.sum_apply, Matrix.diagonal_apply]
          split_ifs <;> simp
        rw [hdiag_sum]
        congr 1; funext x
        have hsub : ∑ b : Fin (n + 1),
            (if hb : b.val < K + 1 then
              if evenConfig x b.castSucc then ((-6 * Real.pi / (2 : ℝ) ^ (b.val + 1) : ℝ) : ℂ) else 0
            else 0) =
            ∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => b.val < K + 1),
              if evenConfig x b.castSucc then ((-6 * Real.pi / (2 : ℝ) ^ (b.val + 1) : ℝ) : ℂ) else 0 := by
          rw [Finset.sum_filter (p := fun b : Fin (n + 1) => b.val < K + 1)]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b.val < K + 1 <;> simp [hb]
        rw [hsub]; symm
        refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (n + 1)))
          (fun i _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.isLt)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; exact this))
          (fun b hb => ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => by simp [prefixBits])
      change NormedSpace.exp _ = _
      have hsmul_diag : ∀ (c : ℂ) (v : SectorIndex n → ℂ), c • Matrix.diagonal v = Matrix.diagonal (fun x => c * v x) :=
        fun c v => by ext x y; simp [Matrix.smul_apply, Matrix.diagonal_apply]
      rw [hd, hH, hsmul_diag, exp_diagonal_complex]
      congr 1; funext x
      have hbit := bitFin_div_pow_eq (prefixBits hdim (evenConfig x))
      unfold phaseFactor; congr 1
      have hsum : (∑ i : Fin (K + 1), if prefixBits hdim (evenConfig x) i then
            ((-6 * Real.pi / (2 : ℝ) ^ (i.val + 1) : ℝ) : ℂ) else 0) =
          ((-6 * Real.pi : ℝ) : ℂ) * ((bitFinEquiv (K + 1) (prefixBits hdim (evenConfig x))).val / (B : ℝ) : ℝ) := by
        rw [show ((bitFinEquiv (K + 1) (prefixBits hdim (evenConfig x))).val : ℝ) / B =
          (bitFin (prefixBits hdim (evenConfig x)) : ℝ) / (2 : ℝ) ^ (K + 1) by
            simp only [bitFinEquiv, Equiv.ofBijective_apply, B]; push_cast; rfl, ← hbit]
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> (push_cast; ring)
      rw [hsum]; push_cast; ring
    unfold LocalDrive.floquet
    change (List.ofFn stepU).reverse.prod = _
    rw [hsplit_list, List.reverse_append, List.reverse_append, List.prod_append, List.prod_append,
      hslot3_prod, one_mul, hslot2_prod, List.reverse_singleton, List.prod_singleton, hslot1,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext x
    rw [← phaseFactor_add, add_comm]
  -- Build SectorEigensystem using shifted_sorted_profile and permutation matrix basis
  obtain ⟨hθs_mono, hθs_range, hθs_phase, hθs_avg⟩ :=
    shifted_sorted_profile hB_pos hM_pos t ht0 ht_mono ht_range tbar htbar_eq htbar_range s ht_gaps
  let r₀ : ℕ := (Finset.univ.filter fun j : Fin M => t j < tbar).card
  let rot : Equiv.Perm (Fin (B * M)) :=
    { toFun := fun k => ⟨(k.val + r₀) % (B * M), Nat.mod_lt _ (Nat.mul_pos hB_pos hM_pos)⟩
      invFun := fun k => ⟨(k.val + (B * M - r₀ % (B * M))) % (B * M), Nat.mod_lt _ (Nat.mul_pos hB_pos hM_pos)⟩
      left_inv := fun k => Fin.ext <| by
        dsimp only
        have hlt : r₀ % (B * M) < B * M := Nat.mod_lt _ (Nat.mul_pos hB_pos hM_pos)
        rw [Nat.mod_add_mod,
          show k.val + r₀ + (B * M - r₀ % (B * M)) = k.val + (r₀ / (B * M) + 1) * (B * M) by
            have hdm := Nat.div_add_mod r₀ (B * M)
            rw [show (r₀ / (B * M) + 1) * (B * M) = B * M * (r₀ / (B * M)) + B * M by ring]; omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun k => Fin.ext <| by
        dsimp only
        have hlt : r₀ % (B * M) < B * M := Nat.mod_lt _ (Nat.mul_pos hB_pos hM_pos)
        rw [Nat.mod_add_mod,
          show k.val + (B * M - r₀ % (B * M)) + r₀ = k.val + (r₀ / (B * M) + 1) * (B * M) by
            have hdm := Nat.div_add_mod r₀ (B * M)
            rw [show (r₀ / (B * M) + 1) * (B * M) = B * M * (r₀ / (B * M)) + B * M by ring]; omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt] }
  let eIdx : Fin (sectorDimension n) ≃ SectorIndex n :=
    (finCongr hsec_eq).trans (finCongr hD_eq) |>.trans rot |>.trans (coarseFineEquiv hdim (by omega)).symm
  let basis : Matrix (SectorIndex n) (Fin (sectorDimension n)) ℂ :=
    fun x i => if x = eIdx i then 1 else 0
  let phase : Fin (sectorDimension n) → ℝ := fun i =>
    Int.fract ((((rot ⟨i.val, by omega⟩).val / M : ℕ) : ℝ) / B +
      (t ⟨(rot ⟨i.val, by omega⟩).val % M, Nat.mod_lt _ hM_pos⟩ - tbar) / B)
  let spec : SectorEigensystem drive :=
    { phase := fun i =>
        Int.fract (((((rot ⟨i.val, by omega⟩).val / M : ℕ) : ℝ) +
          t ⟨(rot ⟨i.val, by omega⟩).val % M, Nat.mod_lt _ hM_pos⟩) / B - tbar / B)
      basis := basis
      sorted := fun i j hij => hθs_mono (Fin.le_def.mpr (Fin.le_def.mp hij))
      phase_range := fun i => hθs_range ⟨i.val, by omega⟩
      orthonormal := by
        ext i j
        change (∑ x : SectorIndex n, star (basis x i) * basis x j) = if i = j then 1 else 0
        rw [Finset.sum_eq_single (eIdx i)]
        · by_cases h : i = j
          · subst h; simp [basis]
          · simp [basis, h, show eIdx i ≠ eIdx j from fun he => h (eIdx.injective he)]
        · intro x _ hne; simp [basis, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      complete := by
        ext x y
        change (∑ i : Fin (sectorDimension n), basis x i * star (basis y i)) = if x = y then 1 else 0
        rw [Finset.sum_eq_single (eIdx.symm x)]
        · by_cases h : x = y
          · subst h; simp [basis]
          · simp [basis, h, Ne.symm h]
        · intro i _ hne
          have : x ≠ eIdx i := fun he => hne (by rw [he, eIdx.symm_apply_apply])
          simp [basis, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      eigenvectors := by
        rw [hfloq]; ext x i
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        dsimp only [basis]
        by_cases hxi : x = eIdx i
        · subst hxi
          rw [if_pos rfl]
          have hcf : coarseFineEquiv hdim (by omega) (eIdx i) = rot ⟨i.val, by omega⟩ := by
            simp only [eIdx, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
            exact congrArg rot (Fin.ext rfl)
          have hdiv_eq : (bitFinEquiv (K + 1) (prefixBits hdim (evenConfig (eIdx i)))).val =
              (rot ⟨i.val, by omega⟩).val / M := by
            have := congrArg Fin.val hcf; simp only [coarseFineEquiv, Equiv.ofBijective_apply,
              sectorToCoarseFine] at this
            have hdiv := congrArg (· / M) this
            rw [mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt (fineIdx _).isLt, add_zero] at hdiv
            exact hdiv
          have hmod_eq : (fineIdx (fineBits hdim (evenConfig (eIdx i)))).val =
              (rot ⟨i.val, by omega⟩).val % M := by
            have := congrArg Fin.val hcf; simp only [coarseFineEquiv, Equiv.ofBijective_apply,
              sectorToCoarseFine] at this
            have hmod := congrArg (· % M) this
            rw [mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt (fineIdx _).isLt] at hmod
            exact hmod
          rw [phaseFactor_fract, mul_one, one_mul]
          congr 1; rw [hdiv_eq]
          have hf_eq : fineIdx (fineBits hdim (evenConfig (eIdx i))) =
              ⟨(rot ⟨i.val, by omega⟩).val % M, Nat.mod_lt _ hM_pos⟩ := Fin.ext hmod_eq
          rw [hf_eq]; ring
        · rw [if_neg hxi, mul_zero, zero_mul] }
  refine ⟨K, drive, spec, hbound, hres, ?_, ?_⟩
  · intro i
    have hent : (spec.basisᴴ * (Matrix.diagonal (fun x : SectorIndex n =>
        if x ⟨0, Nat.succ_pos n⟩ then (-1 : ℂ) else 1) * spec.basis)) i i =
        if eIdx i ⟨0, Nat.succ_pos n⟩ then (-1 : ℂ) else 1 := by
      have hsb : spec.basis = basis := rfl
      rw [hsb, Matrix.mul_apply]
      simp_rw [Matrix.conjTranspose_apply, Matrix.diagonal_mul]
      rw [Finset.sum_eq_single (eIdx i)]
      · dsimp only [basis]; rw [if_pos rfl, star_one, one_mul, mul_one]
      · intro x _ hne; dsimp only [basis]; rw [if_neg hne, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hent]; cases eIdx i ⟨0, Nat.succ_pos n⟩ <;> simp
  · intro f R δ η hR hδ hη hunif
    have hD_sec : sectorDimension n = B * M := hsec_eq.trans hD_eq
    let θs : Fin (B * M) → ℝ := fun k =>
      Int.fract (((((k.val + r₀) % (B * M) / M : ℕ) : ℝ) +
        t ⟨(k.val + r₀) % (B * M) % M, Nat.mod_lt _ hM_pos⟩) / B - tbar / B)
    have hgap_eq : ∀ i : Fin (sectorDimension n),
        unfoldedGap spec.phase i = unfoldedGap θs (finCongr hD_sec i) := fun i => by
      dsimp only [unfoldedGap]
      have hden_r : (sectorDimension n : ℝ) = ((B * M : ℕ) : ℝ) := congrArg Nat.cast hD_sec
      rw [hden_r]
      refine congrArg (((B * M : ℕ) : ℝ) * ·) ?_
      simp only [finCongr_apply, Fin.val_cast]
      by_cases hlt : i.val + 1 < B * M
      · rw [dif_pos (by omega), dif_pos hlt]; rfl
      · rw [dif_neg (by omega), dif_neg hlt]; rfl
    have havg_eq : gapAverage f spec.phase = gapAverage f θs := by
      unfold gapAverage
      rw [congrArg Nat.cast hD_sec]
      exact congrArg (· / ((B * M : ℕ) : ℝ))
        (Fintype.sum_equiv (finCongr hD_sec) _ _ fun i => congrArg f (hgap_eq i))
    have hcue_eq : cueGapAverage (sectorDimension n) f = cueGapAverage D f :=
      congrArg (fun d => cueGapAverage d f) hsec_eq
    rw [havg_eq, hθs_avg f, hcue_eq, ← hM_eq]
    exact happrox f R δ η hR hδ hη hunif

end

end PC004440Main

open PC004440 in
/-- The CUE implication fails for open chains: the negation of the implication for all admissible data. -/
theorem weakDiagonalFloquetETH_of_cue_false :
    ¬ (∀ (sizeOffset : ℕ → ℕ), Tendsto sizeOffset atTop atTop →
      ∀ (drive : (m : ℕ) → LocalDrive (sizeOffset m))
        (spectrum : (m : ℕ) → SectorEigensystem (drive m)),
        (∃ J : ℝ, ∀ m j b x y, ‖(drive m).bondTerm j b x y‖ ≤ J) →
        (∀ m, (drive m).isResolved) →
        (∀ f : ℝ →ᵇ ℝ, Tendsto (fun m =>
          gapAverage f (spectrum m).phase - cueGapAverage (sectorDimension (sizeOffset m)) f)
          atTop (𝓝 0)) →
        ∀ (k : ℕ) (fits : ∀ m, k ≤ sizeOffset m + 2)
          (O : Matrix (SpinConfig k) (SpinConfig k) ℂ), O.IsHermitian →
          ∀ ε : ℝ, 0 < ε →
            Tendsto (fun m => outlierFraction (spectrum m) (observableBlock (fits m) O) ε)
              atTop (𝓝 0)) := by
  intro hall
  let K_of (m : ℕ) : ℕ := Classical.choose (PC004440Main.build_counterexample_at m)
  let sizeOffset (m : ℕ) : ℕ := K_of m + (m + 3) - 1
  let drive (m : ℕ) : LocalDrive (sizeOffset m) :=
    Classical.choose (Classical.choose_spec (PC004440Main.build_counterexample_at m))
  let spectrum (m : ℕ) : SectorEigensystem (drive m) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (PC004440Main.build_counterexample_at m)))
  have hspec (m : ℕ) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (PC004440Main.build_counterexample_at m)))
  have htend_off : Tendsto sizeOffset atTop atTop :=
    tendsto_atTop_mono (fun m => by dsimp [sizeOffset]; omega) tendsto_id
  have hbdd : ∃ J : ℝ, ∀ m j b x y, ‖(drive m).bondTerm j b x y‖ ≤ J :=
    ⟨3 * Real.pi, fun m => (hspec m).1⟩
  have hres : ∀ m, (drive m).isResolved := fun m => (hspec m).2.1
  have hcue : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun m =>
      gapAverage f (spectrum m).phase - cueGapAverage (sectorDimension (sizeOffset m)) f)
      atTop (𝓝 0) := by
    intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := max ‖f‖ 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let R : ℝ := 8 * C / ε
    have hR_pos : 0 < R := by positivity
    have hunif := (isCompact_Icc (a := (0 : ℝ)) (b := R)).uniformContinuousOn_of_continuous
      f.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 4) (by linarith)
    let M_bd : ℝ := 8 * C * (1 + R / δ) / ε
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt M_bd
    refine ⟨m₀, fun m hm => ?_⟩
    have hbd := (hspec m).2.2.2 f R δ (ε / 4) hR_pos hδ_pos (by linarith) fun x hx y hy hxy =>
      le_of_lt (by simpa [Real.dist_eq] using hδ x hx y hy (by simpa [Real.dist_eq] using hxy))
    rw [Real.dist_eq, sub_zero]
    have hM_gt : M_bd < ((2 ^ (m + 2) : ℕ) : ℝ) := by
      have : m₀ < 2 ^ (m + 2) := lt_of_le_of_lt hm (lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_right (by norm_num) (by omega)))
      exact lt_trans hm₀ (by exact_mod_cast this)
    have hM_pos : (0 : ℝ) < ((2 ^ (m + 2) : ℕ) : ℝ) := by positivity
    have ht1 : 2 * ‖f‖ * (1 / R) ≤ ε / 4 := by
      have : ‖f‖ ≤ C := le_max_left _ _
      have hR_eq : 2 * C * (1 / R) = ε / 4 := by dsimp only [R]; field_simp; ring
      nlinarith
    have ht2 : 2 * ‖f‖ * (1 / ((2 ^ (m + 2) : ℕ) : ℝ) + R / (δ * ((2 ^ (m + 2) : ℕ) : ℝ))) < ε / 2 := by
      have : ‖f‖ ≤ C := le_max_left _ _
      have heq : 1 / ((2 ^ (m + 2) : ℕ) : ℝ) + R / (δ * ((2 ^ (m + 2) : ℕ) : ℝ)) =
          (1 + R / δ) / ((2 ^ (m + 2) : ℕ) : ℝ) := by field_simp
      rw [heq]
      have hlt : 2 * C * ((1 + R / δ) / ((2 ^ (m + 2) : ℕ) : ℝ)) < ε / 4 := by
        rw [show 2 * C * ((1 + R / δ) / ((2 ^ (m + 2) : ℕ) : ℝ)) =
          (2 * C * (1 + R / δ)) / ((2 ^ (m + 2) : ℕ) : ℝ) by ring, div_lt_iff₀ hM_pos]
        have hM_mul : 8 * C * (1 + R / δ) < ((2 ^ (m + 2) : ℕ) : ℝ) * ε :=
          (div_lt_iff₀ hε).mp hM_gt
        linarith
      nlinarith [show 0 ≤ (1 + R / δ) / ((2 ^ (m + 2) : ℕ) : ℝ) by positivity]
    linarith
  let fits (m : ℕ) : 2 ≤ sizeOffset m + 2 := by dsimp [sizeOffset]; omega
  let O : Matrix (SpinConfig 2) (SpinConfig 2) ℂ :=
    Matrix.diagonal fun c => if c ⟨1, by norm_num⟩ then (-1 : ℂ) else 1
  have hO_herm : O.IsHermitian := by
    ext a b; simp only [O, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; cases a ⟨1, by norm_num⟩ <;> simp
    · simp [hab, Ne.symm hab]
  have htend_zero := hall sizeOffset htend_off drive spectrum hbdd hres hcue 2 fits O hO_herm (1 / 2) (by norm_num)
  have hconst_one : ∀ m : ℕ, outlierFraction (spectrum m) (observableBlock (fits m) O) (1 / 2) = 1 := by
    intro m
    let n := sizeOffset m
    have hO_blk : observableBlock (fits m) O =
        Matrix.diagonal fun x : SectorIndex n => if x ⟨0, Nat.succ_pos n⟩ then (-1 : ℂ) else 1 := by
      ext x y; simp only [observableBlock, O, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        have hidx : Fin.castLE (fits m) ⟨1, by norm_num⟩ = (0 : Fin (n + 1)).succ :=
          Fin.ext rfl
        simp only [evenConfig, hidx, Fin.cases_succ, implies_true, ↓reduceIte]
        have h0eq : (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := rfl
        rw [h0eq]
      · simp only [hxy, ↓reduceIte]
        by_cases h1 : ∀ j : Fin (n + 2), 2 ≤ j.val → evenConfig x j = evenConfig y j
        · rw [if_pos h1]
          by_cases h2 : (fun i : Fin 2 => evenConfig x (Fin.castLE (fits m) i)) =
              (fun i : Fin 2 => evenConfig y (Fin.castLE (fits m) i))
          · exfalso; apply hxy; funext i
            have hev : evenConfig x = evenConfig y := funext fun j => by
              by_cases hj : j.val < 2
              · have := congrFun h2 ⟨j.val, hj⟩
                simpa [Fin.castLE] using this
              · exact h1 j (by omega)
            have := congrFun hev i.succ; simpa [evenConfig] using this
          · rw [if_neg h2]
        · rw [if_neg h1]
    have htr_zero : Matrix.trace (observableBlock (fits m) O) = 0 := by
      rw [hO_blk, Matrix.trace_diagonal]
      let flip0 : SectorIndex n → SectorIndex n :=
        fun x => Function.update x ⟨0, Nat.succ_pos n⟩ (!(x ⟨0, Nat.succ_pos n⟩))
      have hinv : ∀ x, flip0 (flip0 x) = x := fun x => by
        funext i; by_cases hi : i = ⟨0, Nat.succ_pos n⟩ <;> simp [flip0, hi]
      have hneg : ∑ x : SectorIndex n, (if x ⟨0, Nat.succ_pos n⟩ then (-1 : ℂ) else 1) =
          -(∑ x : SectorIndex n, (if x ⟨0, Nat.succ_pos n⟩ then (-1 : ℂ) else 1)) := by
        conv_rhs => rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun x _ => flip0 x) (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => by have := congrArg flip0 h; simpa [hinv] using this)
          (fun y _ => ⟨flip0 y, Finset.mem_univ _, hinv y⟩)
          (fun x _ => by
            simp only [flip0, Function.update_self]
            cases h0 : x ⟨0, Nat.succ_pos n⟩ <;> simp [h0])
      have : (2 : ℂ) * ∑ x : SectorIndex n, (if x ⟨0, Nat.succ_pos n⟩ then (-1 : ℂ) else 1) = 0 := by
        linear_combination hneg
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    unfold outlierFraction
    simp only [htr_zero, Complex.zero_re, zero_div, sub_zero]
    have hfilt : Finset.univ.filter (fun i : Fin (sectorDimension n) =>
        (1 / 2 : ℝ) < |(((spectrum m).basisᴴ * (observableBlock (fits m) O * (spectrum m).basis)) i i).re|) =
        Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [hO_blk]
      rcases (hspec m).2.2.1 i with h1 | h1 <;> (rw [h1]; norm_num)
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    have hd_pos : (0 : ℝ) < sectorDimension n := by unfold sectorDimension; positivity
    exact div_self hd_pos.ne'
  have htend_one : Tendsto (fun m => outlierFraction (spectrum m) (observableBlock (fits m) O) (1 / 2))
      atTop (𝓝 1) := by
    simp_rw [hconst_one]; exact tendsto_const_nhds
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique htend_one htend_zero
  norm_num at heq
