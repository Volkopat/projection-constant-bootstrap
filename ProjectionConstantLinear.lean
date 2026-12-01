import Mathlib

namespace OMA.S_arxiv_2610_06141

noncomputable def projectionConstant {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ P : (Fin N → ℝ) →L[ℝ] V,
    (∀ v : V, P (v : Fin N → ℝ) = v) ∧ ‖P‖ = r}

noncomputable def distanceToSupSpace {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ T : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
    ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ = r}

/-!
# Exact Quadratic Bootstrap & Optimal-Order Dimension-Free Linear Stability of ℓ_∞^n

For any nonzero subspace `V ⊆ ℓ_∞^N` with projection constant `lam = projectionConstant V`
and Banach–Mazur distance `D = distanceToSupSpace V` to `ℓ_∞^(dim V)`:

1. `exact_quadratic_bootstrap`: Whenever `D < 2` and `D * lam < 2`,
   `D * (2 - D * lam) ≤ lam * (2 - D)`, i.e., `lam * D ^ 2 - (2 + lam) * D + 2 * lam ≥ 0`.
2. `linear_branch_bound` / `linear_branch_bound_of_le_sqrt_two`: Whenever
   `lam < (2 + 4 * √2) / 7` and `D ≤ √2` (more generally `D < upperBranch lam`),
   `D ≤ lowerBranch lam = (2 + lam - √(4 + 4 * lam - 7 * lam ^ 2)) / (2 * lam)`.
3. `conjecture_1_1_when_D_le_sqrt2`: Under the same hypotheses,
   `D ≤ lam / (4 - 3 * lam)` (strictly `<` for `lam > 1`), proving Conjecture 1.1 of
   Deręgowska–Lewandowska (arXiv:2610.06141) in all dimensions and codimensions in this regime.
4. `linear_explicit_quadratic` & `linear_explicit_three`: Elementary explicit bounds
   `D ≤ 1 + 2 * (lam - 1) + 9 * (lam - 1) ^ 2` (for `lam ≤ 21 / 20`) and
   `D ≤ 1 + 3 * (lam - 1)` (for `lam ≤ 14 / 13`).
5. `zippin_bernau_linear_upgrade` & `kobos_linear_upgrade`: Upgrading the published seeds
   of Zippin–Bernau (`1 + 64 ε^(1/8)`) and Kobos (`1 + 14 (n ε)^(1/3)`, arXiv:2611.19902)
   directly to the dimension-independent linear-order bound `1 + 2 ε + 9 ε^2`.
-/

section Helpers

private lemma exists_ne_zero_of_ne_bot {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥) :
    ∃ v : V, v ≠ 0 := by
  by_contra h
  push Not at h
  apply hV
  rw [Submodule.eq_bot_iff]
  intro x hx
  have := h ⟨x, hx⟩
  exact congrArg Subtype.val this

private lemma nonempty_fin_of_ne_bot {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥) :
    Nonempty (Fin N) := by
  obtain ⟨v, hv⟩ := exists_ne_zero_of_ne_bot hV
  by_contra hN
  have hsub : IsEmpty (Fin N) := not_nonempty_iff.mp hN
  apply hv
  ext j
  exact hsub.elim j

private lemma finrank_pos_of_ne_bot {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥) :
    0 < Module.finrank ℝ V := by
  obtain ⟨v, hv⟩ := exists_ne_zero_of_ne_bot hV
  have : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  exact Module.finrank_pos

private lemma exists_coord_abs_eq_norm {m : ℕ} [Nonempty (Fin m)] (x : Fin m → ℝ) :
    ∃ i : Fin m, |x i| = ‖x‖ := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j : Fin m => ‖x j‖₊)
  refine ⟨i, ?_⟩
  rw [Pi.norm_def, hi]
  exact (Real.norm_eq_abs (x i)).symm

private lemma pi_eq_sum_single {m : ℕ} (x : Fin m → ℝ) :
    x = ∑ i : Fin m, x i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma projectionConstant_set_nonempty {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    {r : ℝ | ∃ P : (Fin N → ℝ) →L[ℝ] V,
      (∀ v : V, P (v : Fin N → ℝ) = v) ∧ ‖P‖ = r}.Nonempty := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  let p : (Fin N → ℝ) →ₗ[ℝ] V := V.projectionOnto W hW
  let P : (Fin N → ℝ) →L[ℝ] V := p.toContinuousLinearMap
  refine ⟨‖P‖, P, ?_, rfl⟩
  intro v
  exact Submodule.projectionOnto_apply_left hW v

private lemma one_le_of_mem_projectionConstant_set {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (hV : V ≠ ⊥) {r : ℝ}
    (hr : r ∈ {r : ℝ | ∃ P : (Fin N → ℝ) →L[ℝ] V,
      (∀ v : V, P (v : Fin N → ℝ) = v) ∧ ‖P‖ = r}) : 1 ≤ r := by
  rcases hr with ⟨P, hP, rfl⟩
  obtain ⟨v, hv⟩ := exists_ne_zero_of_ne_bot hV
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : ‖v‖ ≤ ‖P‖ * ‖v‖ := by
    calc
      ‖v‖ = ‖P (v : Fin N → ℝ)‖ := by rw [hP v]
      _ ≤ ‖P‖ * ‖(v : Fin N → ℝ)‖ := P.le_opNorm _
      _ = ‖P‖ * ‖v‖ := rfl
  nlinarith

theorem one_le_projectionConstant {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥) :
    1 ≤ projectionConstant V := by
  apply le_csInf (projectionConstant_set_nonempty V)
  intro r hr
  exact one_le_of_mem_projectionConstant_set hV hr

private lemma distanceToSupSpace_set_nonempty {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    {r : ℝ | ∃ T : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ = r}.Nonempty := by
  let e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFun
  let T : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := e.toContinuousLinearEquiv
  exact ⟨‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖, T, rfl⟩

private lemma one_le_of_mem_distanceToSupSpace_set {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (hV : V ≠ ⊥) {r : ℝ}
    (hr : r ∈ {r : ℝ | ∃ T : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ = r}) : 1 ≤ r := by
  rcases hr with ⟨T, rfl⟩
  obtain ⟨v, hv⟩ := exists_ne_zero_of_ne_bot hV
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : ‖v‖ ≤ (‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖) * ‖v‖ := by
    calc
      ‖v‖ = ‖T.symm (T v)‖ := by simp
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T v‖ := T.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * (‖T.toContinuousLinearMap‖ * ‖v‖) := by
        gcongr
        exact T.toContinuousLinearMap.le_opNorm v
      _ = (‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖) * ‖v‖ := by ring
  nlinarith

theorem one_le_distanceToSupSpace {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥) :
    1 ≤ distanceToSupSpace V := by
  apply le_csInf (distanceToSupSpace_set_nonempty V)
  intro r hr
  exact one_le_of_mem_distanceToSupSpace_set hV hr

end Helpers

section QuadraticBootstrap

/-- Core single-step improvement: for any `D' > D` and `lam' > lam` with `D' < 2` and
`D' * lam' < 2`, constructing a new basis via thresholded weights `α i j` yields
`D * (2 - D' * lam') ≤ lam' * (2 - D')`. -/
private lemma exact_quadratic_bootstrap_step {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥)
    {D' lam' : ℝ}
    (hD' : distanceToSupSpace V < D') (hD'2 : D' < 2)
    (hlam' : projectionConstant V < lam') (hprod : D' * lam' < 2) :
    distanceToSupSpace V * (2 - D' * lam') ≤ lam' * (2 - D') := by
  set n := Module.finrank ℝ V with hn_def
  have : Nonempty (Fin N) := nonempty_fin_of_ne_bot hV
  have hn_pos : 0 < n := finrank_pos_of_ne_bot hV
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have h1D : 1 ≤ distanceToSupSpace V := one_le_distanceToSupSpace hV
  have h1lam : 1 ≤ projectionConstant V := one_le_projectionConstant hV
  have hD'_gt_one : 1 < D' := lt_of_le_of_lt h1D hD'
  have hlam'_pos : 0 < lam' := by linarith
  -- Extract T : V ≃L[ℝ] (Fin n → ℝ) with ‖T‖ * ‖T.symm‖ < D'
  have hT_ex : ∃ r ∈ {r : ℝ | ∃ T : V ≃L[ℝ] (Fin n → ℝ),
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ = r}, r < D' :=
    (csInf_lt_iff ⟨1, fun r hr => one_le_of_mem_distanceToSupSpace_set hV hr⟩
      (distanceToSupSpace_set_nonempty V)).mp hD'
  rcases hT_ex with ⟨_, ⟨T, rfl⟩, hT_lt⟩
  -- Define S := ‖T‖ • T.symm : (Fin n → ℝ) →L[ℝ] V
  let S : (Fin n → ℝ) →L[ℝ] V := ‖T.toContinuousLinearMap‖ • T.symm.toContinuousLinearMap
  have hS_norm : ‖S‖ < D' := by
    have hle : ‖S‖ ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)) ?_
      intro x
      change ‖‖T.toContinuousLinearMap‖ • T.symm x‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (T.symm.toContinuousLinearMap.le_opNorm x)
        (ContinuousLinearMap.opNorm_nonneg _)
    linarith
  have hS_lower : ∀ x : Fin n → ℝ, ‖x‖ ≤ ‖S x‖ := by
    intro x
    calc
      ‖x‖ = ‖T (T.symm x)‖ := by simp
      _ ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm x‖ := T.toContinuousLinearMap.le_opNorm _
      _ = ‖‖T.toContinuousLinearMap‖ • T.symm x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
      _ = ‖S x‖ := rfl
  have hSe_ge_one : ∀ i : Fin n, 1 ≤ ‖S (Pi.single i (1 : ℝ))‖ := by
    intro i
    have h1 : ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = 1 := by simp [Pi.norm_single]
    simpa [h1] using hS_lower (Pi.single i (1 : ℝ))
  -- Normalize the basis images v0 i and pick peak coordinates k i
  let v0 : Fin n → V := fun i => (‖S (Pi.single i (1 : ℝ))‖)⁻¹ • S (Pi.single i (1 : ℝ))
  have hv0_norm : ∀ i : Fin n, ‖v0 i‖ = 1 := by
    intro i
    have hpos : 0 < ‖S (Pi.single i (1 : ℝ))‖ := lt_of_lt_of_le zero_lt_one (hSe_ge_one i)
    simp only [v0, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  have hk_ex : ∀ i : Fin n, ∃ j : Fin N, |(v0 i : Fin N → ℝ) j| = 1 := by
    intro i
    obtain ⟨j, hj⟩ := exists_coord_abs_eq_norm (v0 i : Fin N → ℝ)
    exact ⟨j, by rw [hj]; exact hv0_norm i⟩
  choose k hk using hk_ex
  -- Sign-flip so v i (k i) = 1
  let σ : Fin n → ℝ := fun i => if 0 ≤ (v0 i : Fin N → ℝ) (k i) then 1 else -1
  let vV : Fin n → V := fun i => σ i • v0 i
  let v : Fin n → Fin N → ℝ := fun i => (vV i : Fin N → ℝ)
  have hσ_abs : ∀ i, |σ i| = 1 := by
    intro i; simp only [σ]; split_ifs <;> norm_num
  have hv_peak : ∀ i : Fin n, v i (k i) = 1 := by
    intro i
    have hmul : σ i * (v0 i : Fin N → ℝ) (k i) = |(v0 i : Fin N → ℝ) (k i)| := by
      simp only [σ]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    calc
      v i (k i) = σ i * (v0 i : Fin N → ℝ) (k i) := rfl
      _ = |(v0 i : Fin N → ℝ) (k i)| := hmul
      _ = 1 := hk i
  have hv_le_one : ∀ i j, |v i j| ≤ 1 := by
    intro i j
    have h1 : |v i j| ≤ ‖vV i‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (vV i : Fin N → ℝ) j
    have h2 : ‖vV i‖ = 1 := by
      simp only [vV, norm_smul, Real.norm_eq_abs, hσ_abs i, hv0_norm i, one_mul]
    linarith
  have hv_col_sum : ∀ j : Fin N, ∑ i : Fin n, |v i j| ≤ D' := by
    intro j
    let sgn : Fin n → ℝ := fun i =>
      if 0 ≤ ((S (Pi.single i (1 : ℝ)) : V) : Fin N → ℝ) j then 1 else -1
    have hsgn_norm : ‖sgn‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      simp only [sgn]; split_ifs <;> norm_num
    have hsum_eq :
        ((S sgn : V) : Fin N → ℝ) j =
          ∑ i : Fin n, |((S (Pi.single i (1 : ℝ)) : V) : Fin N → ℝ) j| := by
      have hdecomp : S sgn = ∑ i : Fin n, sgn i • S (Pi.single i (1 : ℝ)) := by
        conv_lhs => rw [pi_eq_sum_single sgn]
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [map_smul]
      rw [hdecomp]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hstep1 :
        ∑ i : Fin n, |v i j| ≤
          ∑ i : Fin n, |((S (Pi.single i (1 : ℝ)) : V) : Fin N → ℝ) j| := by
      refine Finset.sum_le_sum ?_
      intro i _
      have hge1 : 1 ≤ ‖S (Pi.single i (1 : ℝ))‖ := hSe_ge_one i
      have hpos : 0 < ‖S (Pi.single i (1 : ℝ))‖ := lt_of_lt_of_le zero_lt_one hge1
      have hveq : |v i j| =
          (‖S (Pi.single i (1 : ℝ))‖)⁻¹ *
            |((S (Pi.single i (1 : ℝ)) : V) : Fin N → ℝ) j| := by
        simp only [v, vV, v0, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
          abs_mul, hσ_abs i, one_mul, abs_inv, abs_of_pos hpos]
      rw [hveq]
      have hinv : (‖S (Pi.single i (1 : ℝ))‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      nlinarith [abs_nonneg (((S (Pi.single i (1 : ℝ)) : V) : Fin N → ℝ) j)]
    have hstep2 :
        ∑ i : Fin n, |((S (Pi.single i (1 : ℝ)) : V) : Fin N → ℝ) j| ≤ ‖S‖ := by
      calc
        ∑ i : Fin n, |((S (Pi.single i (1 : ℝ)) : V) : Fin N → ℝ) j|
            = ((S sgn : V) : Fin N → ℝ) j := hsum_eq.symm
        _ ≤ |((S sgn : V) : Fin N → ℝ) j| := le_abs_self _
        _ ≤ ‖S sgn‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (S sgn : Fin N → ℝ) j
        _ ≤ ‖S‖ * ‖sgn‖ := S.le_opNorm sgn
        _ ≤ ‖S‖ * 1 := by gcongr
        _ = ‖S‖ := mul_one _
    linarith
  -- Extract projection P : (Fin N → ℝ) →L[ℝ] V with ‖P‖ < lam'
  have hP_ex : ∃ r ∈ {r : ℝ | ∃ P : (Fin N → ℝ) →L[ℝ] V,
      (∀ x : V, P (x : Fin N → ℝ) = x) ∧ ‖P‖ = r}, r < lam' :=
    (csInf_lt_iff ⟨1, fun r hr => one_le_of_mem_projectionConstant_set hV hr⟩
      (projectionConstant_set_nonempty V)).mp hlam'
  rcases hP_ex with ⟨_, ⟨P, hP_proj, rfl⟩, hP_lt⟩
  -- Matrix entries p a b of P
  let p : Fin N → Fin N → ℝ := fun a b => ((P (Pi.single b (1 : ℝ)) : V) : Fin N → ℝ) a
  have hP_apply : ∀ (y : Fin N → ℝ) (a : Fin N),
      ((P y : V) : Fin N → ℝ) a = ∑ b : Fin N, p a b * y b := by
    intro y a
    have hdecomp : P y = ∑ b : Fin N, y b • P (Pi.single b (1 : ℝ)) := by
      conv_lhs => rw [pi_eq_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [map_smul]
    rw [hdecomp]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, p]
    refine Finset.sum_congr rfl ?_
    intro b _
    ring
  have hp_row_sum : ∀ a : Fin N, ∑ b : Fin N, |p a b| ≤ lam' := by
    intro a
    let z : Fin N → ℝ := fun b => if 0 ≤ p a b then 1 else -1
    have hz_norm : ‖z‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro b
      rw [Real.norm_eq_abs]
      simp only [z]; split_ifs <;> norm_num
    have hsum_z : ∑ b : Fin N, |p a b| = ((P z : V) : Fin N → ℝ) a := by
      rw [hP_apply z a]
      refine Finset.sum_congr rfl ?_
      intro b _
      simp only [z]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    calc
      ∑ b : Fin N, |p a b| = ((P z : V) : Fin N → ℝ) a := hsum_z
      _ ≤ |((P z : V) : Fin N → ℝ) a| := le_abs_self _
      _ ≤ ‖P z‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (P z : Fin N → ℝ) a
      _ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
      _ ≤ ‖P‖ * 1 := by gcongr
      _ = ‖P‖ := mul_one _
      _ ≤ lam' := hP_lt.le
  have hpv_ge_one : ∀ i : Fin n, 1 ≤ ∑ b : Fin N, |p (k i) b| * |v i b| := by
    intro i
    have h1 : ∑ b : Fin N, p (k i) b * v i b = 1 := by
      rw [← hP_apply (v i) (k i)]
      change ((P (vV i : Fin N → ℝ) : V) : Fin N → ℝ) (k i) = 1
      rw [hP_proj (vV i)]
      exact hv_peak i
    calc
      (1 : ℝ) = |∑ b : Fin N, p (k i) b * v i b| := by rw [h1, abs_one]
      _ ≤ ∑ b : Fin N, |p (k i) b * v i b| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : Fin N, |p (k i) b| * |v i b| := by
        refine Finset.sum_congr rfl ?_
        intro b _
        exact abs_mul _ _
  -- Thresholded weights α i j
  let θ : ℝ := D' - 1
  have hθ_pos : 0 < θ := by simp only [θ]; linarith
  have h1mθ_eq : 1 - θ = 2 - D' := by simp only [θ]; ring
  have h1mθ_pos : 0 < 1 - θ := by linarith
  let α : Fin n → Fin N → ℝ := fun i j => max 0 (|v i j| - θ) / (1 - θ)
  have hα_nonneg : ∀ i j, 0 ≤ α i j := fun i j =>
    div_nonneg (le_max_left _ _) h1mθ_pos.le
  have hα_ge : ∀ i j, (|v i j| - θ) / (1 - θ) ≤ α i j := fun i j =>
    div_le_div_of_nonneg_right (le_max_right _ _) h1mθ_pos.le
  have hα_col_sum : ∀ j : Fin N, ∑ i : Fin n, α i j ≤ 1 := by
    intro j
    rw [← Finset.sum_div, div_le_one h1mθ_pos]
    let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => θ < |v i j|)
    have hsum_A : ∑ i : Fin n, max 0 (|v i j| - θ) = ∑ i ∈ A, (|v i j| - θ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => θ < |v i j|)]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ θ < |v i j|),
            max 0 (|v i j| - θ) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hle : |v i j| ≤ θ := not_lt.mp (Finset.mem_filter.mp hi).2
        exact max_eq_left (by linarith)
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hgt : θ < |v i j| := (Finset.mem_filter.mp hi).2
      exact max_eq_right (by linarith)
    rw [hsum_A]
    rcases Nat.lt_or_ge A.card 2 with hcard | hcard
    · interval_cases hc : A.card
      · rw [Finset.card_eq_zero.mp hc, Finset.sum_empty]
        exact h1mθ_pos.le
      · obtain ⟨i0, hAeq⟩ := Finset.card_eq_one.mp hc
        rw [hAeq, Finset.sum_singleton]
        linarith [hv_le_one i0 j]
    · have hA_sub : ∑ i ∈ A, |v i j| ≤ ∑ i : Fin n, |v i j| :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => abs_nonneg (v i j))
      have hcard_real : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcol := hv_col_sum j
      nlinarith
  -- Lower bound on diagonal weights m i and c
  let m : Fin n → ℝ := fun i => ∑ j : Fin N, α i j * |p (k i) j|
  let c : ℝ := (2 - D' * lam') / (2 - D')
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  have hm_nonneg : ∀ i : Fin n, 0 ≤ m i := fun i =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (hα_nonneg i j) (abs_nonneg _))
  have h2m_sub_lam : ∀ i : Fin n, c ≤ 2 * m i - lam' := by
    intro i
    have hm_lb : (1 - θ * lam') / (1 - θ) ≤ m i := by
      have h1 :
          ∑ j : Fin N, ((|v i j| - θ) / (1 - θ)) * |p (k i) j| ≤ m i := by
        refine Finset.sum_le_sum ?_
        intro j _
        exact mul_le_mul_of_nonneg_right (hα_ge i j) (abs_nonneg _)
      have h2 :
          ∑ j : Fin N, ((|v i j| - θ) / (1 - θ)) * |p (k i) j| =
            ((∑ j : Fin N, |p (k i) j| * |v i j|) -
              θ * (∑ j : Fin N, |p (k i) j|)) / (1 - θ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      have h3 :
          (1 - θ * lam') / (1 - θ) ≤
            ((∑ j : Fin N, |p (k i) j| * |v i j|) -
              θ * (∑ j : Fin N, |p (k i) j|)) / (1 - θ) := by
        refine div_le_div_of_nonneg_right ?_ h1mθ_pos.le
        have ha := hpv_ge_one i
        have hb := hp_row_sum (k i)
        nlinarith
      linarith
    have hEq : 2 * ((1 - θ * lam') / (1 - θ)) - lam' = c := by
      simp only [c, θ]
      have hne : (2 - D' : ℝ) ≠ 0 := by linarith
      have hne' : (1 - (D' - 1) : ℝ) ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    linarith
  -- Construct new basis u i, w i = P (u i), and linear map L : (Fin n → ℝ) →ₗ[ℝ] V
  let u : Fin n → Fin N → ℝ := fun i j => α i j * (if 0 ≤ p (k i) j then 1 else -1)
  have hu_abs : ∀ i j, |u i j| = α i j := by
    intro i j
    simp only [u, abs_mul, abs_of_nonneg (hα_nonneg i j)]
    split_ifs <;> norm_num
  let w : Fin n → V := fun i => P (u i)
  let L : (Fin n → ℝ) →ₗ[ℝ] V :=
    { toFun := fun x => ∑ i : Fin n, x i • w i
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  -- Upper bound: ‖L x‖ ≤ lam' * ‖x‖
  have hL_upper : ∀ x : Fin n → ℝ, ‖L x‖ ≤ lam' * ‖x‖ := by
    intro x
    let U : Fin N → ℝ := ∑ i : Fin n, x i • u i
    have hLU : L x = P U := by
      change ∑ i : Fin n, x i • P (u i) = P (∑ i : Fin n, x i • u i)
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul]
    have hU_norm : ‖U‖ ≤ ‖x‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro j
      rw [Real.norm_eq_abs]
      simp only [U, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        |∑ i : Fin n, x i * u i j| ≤ ∑ i : Fin n, |x i * u i j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |x i| * α i j := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [abs_mul, hu_abs i j]
        _ ≤ ∑ i : Fin n, ‖x‖ * α i j := by
          refine Finset.sum_le_sum ?_
          intro i _
          have hxi : |x i| ≤ ‖x‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_le_pi_norm x i
          exact mul_le_mul_of_nonneg_right hxi (hα_nonneg i j)
        _ = ‖x‖ * ∑ i : Fin n, α i j := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left (hα_col_sum j) (norm_nonneg x)
        _ = ‖x‖ := mul_one _
    calc
      ‖L x‖ = ‖P U‖ := by rw [hLU]
      _ ≤ ‖P‖ * ‖U‖ := P.le_opNorm U
      _ ≤ lam' * ‖x‖ := by
        exact mul_le_mul hP_lt.le hU_norm (norm_nonneg U) hlam'_pos.le
  -- Lower bound: c * ‖x‖ ≤ ‖L x‖
  have hL_lower : ∀ x : Fin n → ℝ, c * ‖x‖ ≤ ‖L x‖ := by
    intro x
    obtain ⟨i, hi⟩ := exists_coord_abs_eq_norm x
    have hdiag : ((w i : V) : Fin N → ℝ) (k i) = m i := by
      simp only [w, hP_apply (u i) (k i), m, u]
      refine Finset.sum_congr rfl ?_
      intro j _
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]; ring
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]; ring
    have hoff_sum :
        ∑ r ∈ Finset.univ.erase i, |((w r : V) : Fin N → ℝ) (k i)| ≤ lam' - m i := by
      have h1 :
          ∑ r ∈ Finset.univ.erase i, |((w r : V) : Fin N → ℝ) (k i)| ≤
            ∑ r ∈ Finset.univ.erase i, ∑ j : Fin N, |p (k i) j| * α r j := by
        refine Finset.sum_le_sum ?_
        intro r _
        simp only [w, hP_apply (u r) (k i)]
        calc
          |∑ j : Fin N, p (k i) j * u r j| ≤ ∑ j : Fin N, |p (k i) j * u r j| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin N, |p (k i) j| * α r j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [abs_mul, hu_abs r j]
      have h2 :
          ∑ r ∈ Finset.univ.erase i, ∑ j : Fin N, |p (k i) j| * α r j =
            ∑ j : Fin N, |p (k i) j| * (∑ r ∈ Finset.univ.erase i, α r j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [← Finset.mul_sum]
      have h3 :
          ∑ j : Fin N, |p (k i) j| * (∑ r ∈ Finset.univ.erase i, α r j) ≤
            ∑ j : Fin N, |p (k i) j| * (1 - α i j) := by
        refine Finset.sum_le_sum ?_
        intro j _
        have hsplit : (∑ r ∈ Finset.univ.erase i, α r j) + α i j = ∑ r : Fin n, α r j :=
          Finset.sum_erase_add Finset.univ (fun r => α r j) (Finset.mem_univ i)
        have hle : ∑ r ∈ Finset.univ.erase i, α r j ≤ 1 - α i j := by
          linarith [hα_col_sum j]
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      have h4 :
          ∑ j : Fin N, |p (k i) j| * (1 - α i j) =
            (∑ j : Fin N, |p (k i) j|) - m i := by
        simp only [m, mul_sub, mul_one, Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      linarith [hp_row_sum (k i)]
    have hcoord_eq :
        ((L x : V) : Fin N → ℝ) (k i) =
          x i * m i + ∑ r ∈ Finset.univ.erase i, x r * ((w r : V) : Fin N → ℝ) (k i) := by
      have hLx : ((L x : V) : Fin N → ℝ) (k i) =
          ∑ r : Fin n, x r * ((w r : V) : Fin N → ℝ) (k i) := by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
          Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hLx, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag]
    have hrest_le :
        |∑ r ∈ Finset.univ.erase i, x r * ((w r : V) : Fin N → ℝ) (k i)| ≤
          ‖x‖ * (lam' - m i) := by
      calc
        |∑ r ∈ Finset.univ.erase i, x r * ((w r : V) : Fin N → ℝ) (k i)|
            ≤ ∑ r ∈ Finset.univ.erase i, |x r * ((w r : V) : Fin N → ℝ) (k i)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Finset.univ.erase i, |x r| * |((w r : V) : Fin N → ℝ) (k i)| := by
          refine Finset.sum_congr rfl ?_
          intro r _
          exact abs_mul _ _
        _ ≤ ∑ r ∈ Finset.univ.erase i, ‖x‖ * |((w r : V) : Fin N → ℝ) (k i)| := by
          refine Finset.sum_le_sum ?_
          intro r _
          have hxr : |x r| ≤ ‖x‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_le_pi_norm x r
          exact mul_le_mul_of_nonneg_right hxr (abs_nonneg _)
        _ = ‖x‖ * ∑ r ∈ Finset.univ.erase i, |((w r : V) : Fin N → ℝ) (k i)| :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ ‖x‖ * (lam' - m i) := mul_le_mul_of_nonneg_left hoff_sum (norm_nonneg x)
    have hdiag_abs : |x i * m i| = ‖x‖ * m i := by
      rw [abs_mul, hi, abs_of_nonneg (hm_nonneg i)]
    have hrev :
        |x i * m i| - |∑ r ∈ Finset.univ.erase i, x r * ((w r : V) : Fin N → ℝ) (k i)| ≤
          |((L x : V) : Fin N → ℝ) (k i)| := by
      rw [hcoord_eq]
      have htri := abs_sub_abs_le_abs_sub (x i * m i)
        (-(∑ r ∈ Finset.univ.erase i, x r * ((w r : V) : Fin N → ℝ) (k i)))
      rw [abs_neg, sub_neg_eq_add] at htri
      exact htri
    have hnorm_ge : |((L x : V) : Fin N → ℝ) (k i)| ≤ ‖L x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (L x : Fin N → ℝ) (k i)
    have h2m := h2m_sub_lam i
    nlinarith [norm_nonneg x]
  -- L is injective, hence bijective by finite dimensionality
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : c * ‖x‖ ≤ 0 := by simpa [hx] using hL_lower x
    have h2 : ‖x‖ ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (le_antisymm h2 (norm_nonneg x))
  have hL_bij : Function.Bijective L := by
    refine ⟨hL_inj, ?_⟩
    have hfr : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ V := by
      rw [Module.finrank_fin_fun ℝ, hn_def]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hL_inj
  let eL : (Fin n → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofBijective L hL_bij
  let Tnew : V ≃L[ℝ] (Fin n → ℝ) := eL.symm.toContinuousLinearEquiv
  have hTnew_symm : ‖Tnew.symm.toContinuousLinearMap‖ ≤ lam' := by
    refine ContinuousLinearMap.opNorm_le_bound _ hlam'_pos.le ?_
    intro x
    exact hL_upper x
  have hTnew : ‖Tnew.toContinuousLinearMap‖ ≤ c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc_pos.le) ?_
    intro y
    have hly : L (Tnew y) = y := eL.apply_symm_apply y
    have h1 : c * ‖Tnew y‖ ≤ ‖y‖ := by simpa [hly] using hL_lower (Tnew y)
    calc
      ‖Tnew y‖ = c⁻¹ * (c * ‖Tnew y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
  have hD_le : distanceToSupSpace V ≤
      ‖Tnew.toContinuousLinearMap‖ * ‖Tnew.symm.toContinuousLinearMap‖ := by
    apply csInf_le ⟨1, fun r hr => one_le_of_mem_distanceToSupSpace_set hV hr⟩
    exact ⟨Tnew, rfl⟩
  have hD_le_c : distanceToSupSpace V ≤ c⁻¹ * lam' := by
    calc
      distanceToSupSpace V ≤ ‖Tnew.toContinuousLinearMap‖ * ‖Tnew.symm.toContinuousLinearMap‖ :=
        hD_le
      _ ≤ c⁻¹ * lam' :=
        mul_le_mul hTnew hTnew_symm (ContinuousLinearMap.opNorm_nonneg _)
          (inv_nonneg.mpr hc_pos.le)
  have hden_pos : 0 < 2 - D' * lam' := by linarith
  have h2mD_pos : 0 < 2 - D' := by linarith
  have hmul : distanceToSupSpace V * c ≤ lam' := by
    calc
      distanceToSupSpace V * c ≤ (c⁻¹ * lam') * c :=
        mul_le_mul_of_nonneg_right hD_le_c hc_pos.le
      _ = lam' := by field_simp [hc_pos.ne']
  have hmul' : distanceToSupSpace V * (2 - D' * lam') / (2 - D') ≤ lam' := by
    simpa [c, mul_div_assoc] using hmul
  exact (div_le_iff₀ h2mD_pos).mp hmul'

/-- **Exact Quadratic Bootstrap Theorem.**
For any nonzero subspace `V ⊆ ℓ_∞^N` with `D = distanceToSupSpace V` and
`lam = projectionConstant V`, whenever `D < 2` and `D * lam < 2`,
`D * (2 - D * lam) ≤ lam * (2 - D)`. -/
theorem exact_quadratic_bootstrap {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    let lam := projectionConstant V
    let D := distanceToSupSpace V
    D < 2 → D * lam < 2 → D * (2 - D * lam) ≤ lam * (2 - D) := by
  intro lam D hD2 hDlam
  have h1D : 1 ≤ D := one_le_distanceToSupSpace hV
  have h1lam : 1 ≤ lam := one_le_projectionConstant hV
  by_contra hlt
  push Not at hlt
  set gap : ℝ := D * (2 - D * lam) - lam * (2 - D) with hgap_def
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  set M : ℝ := D * (D + lam) + 2 + D with hM_def
  have hM_pos : 0 < M := by nlinarith
  set δ : ℝ := min 1 (min ((2 - D) / 2) (min ((2 - D * lam) / (2 * (D + lam + 1)))
      (gap / (2 * M)))) with hδ_def
  have hδ_pos : 0 < δ := by
    refine lt_min zero_lt_one (lt_min (by linarith) (lt_min ?_ ?_))
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos hgap_pos (by linarith)
  have hδ_le_1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_D : δ ≤ (2 - D) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_prod : δ ≤ (2 - D * lam) / (2 * (D + lam + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_gap : δ ≤ gap / (2 * M) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hD'_lt : D + δ < 2 := by linarith
  have hprod_lt : (D + δ) * (lam + δ) < 2 := by
    have hmul : δ * (D + lam + 1) ≤ (2 - D * lam) / 2 := by
      have hpos : 0 < D + lam + 1 := by linarith
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (D + lam + 1))).mp hδ_le_prod
      linarith
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    nlinarith
  have hstep :=
    exact_quadratic_bootstrap_step hV (lt_add_of_pos_right D hδ_pos) hD'_lt
      (lt_add_of_pos_right lam hδ_pos) hprod_lt
  have hδM : δ * M ≤ gap / 2 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * M)).mp hδ_le_gap
    linarith
  have hδsq : δ ^ 2 ≤ δ := by nlinarith
  -- Expand hstep: gap ≤ (D * (D + lam) + (2 - D - lam)) * δ + (D - 1) * δ^2 ≤ M * δ ≤ gap / 2
  nlinarith

/-- Equivalent polynomial form of `exact_quadratic_bootstrap`:
`lam * D ^ 2 - (2 + lam) * D + 2 * lam ≥ 0`. -/
theorem exact_quadratic_bootstrap_poly {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    let lam := projectionConstant V
    let D := distanceToSupSpace V
    D < 2 → D * lam < 2 → 0 ≤ lam * D ^ 2 - (2 + lam) * D + 2 * lam := by
  intro lam D hD2 hDlam
  have h := exact_quadratic_bootstrap V hV hD2 hDlam
  nlinarith

end QuadraticBootstrap

section LinearBranchAndCorollaries

/-- Lower root `D_-(lam) = 1 + 2(lam - 1) + 6(lam - 1)^2 + O((lam - 1)^3)` of the
quadratic bootstrap polynomial `lam * D^2 - (2 + lam) * D + 2 * lam = 0`. -/
noncomputable def lowerBranch (lam : ℝ) : ℝ :=
  (2 + lam - Real.sqrt (4 + 4 * lam - 7 * lam ^ 2)) / (2 * lam)

/-- Upper root `D_+(lam)` of the quadratic bootstrap polynomial. -/
noncomputable def upperBranch (lam : ℝ) : ℝ :=
  (2 + lam + Real.sqrt (4 + 4 * lam - 7 * lam ^ 2)) / (2 * lam)

private lemma disc_pos_of_lt_threshold {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < (2 + 4 * Real.sqrt 2) / 7) :
    0 < 4 + 4 * lam - 7 * lam ^ 2 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hfac :
      4 + 4 * lam - 7 * lam ^ 2 =
        ((2 + 4 * Real.sqrt 2) - 7 * lam) * (7 * lam - (2 - 4 * Real.sqrt 2)) / 7 := by
    nlinarith
  rw [hfac]
  apply div_pos _ (by norm_num)
  apply mul_pos <;> linarith

private lemma upperBranch_le_two {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < (2 + 4 * Real.sqrt 2) / 7) :
    upperBranch lam ≤ 2 := by
  have hΔ : 0 < 4 + 4 * lam - 7 * lam ^ 2 := disc_pos_of_lt_threshold h1 h2
  have hlam : 0 < lam := by linarith
  simp only [upperBranch]
  rw [div_le_iff₀ (by linarith)]
  have hsq : Real.sqrt (4 + 4 * lam - 7 * lam ^ 2) ≤ 3 * lam - 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  linarith

private lemma upperBranch_mul_lam_le_two {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < (2 + 4 * Real.sqrt 2) / 7) :
    upperBranch lam * lam ≤ 2 := by
  have hΔ : 0 < 4 + 4 * lam - 7 * lam ^ 2 := disc_pos_of_lt_threshold h1 h2
  have hlam : 0 < lam := by linarith
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlam_lt : lam < 2 := by linarith
  simp only [upperBranch]
  have hcancel : (2 + lam + Real.sqrt (4 + 4 * lam - 7 * lam ^ 2)) / (2 * lam) * lam =
      (2 + lam + Real.sqrt (4 + 4 * lam - 7 * lam ^ 2)) / 2 := by
    field_simp [hlam.ne']
  rw [hcancel, div_le_iff₀ (by norm_num)]
  have hsq : Real.sqrt (4 + 4 * lam - 7 * lam ^ 2) ≤ 2 - lam := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  linarith

private lemma sqrt_two_lt_upperBranch {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < (2 + 4 * Real.sqrt 2) / 7) :
    Real.sqrt 2 < upperBranch lam := by
  have hΔ : 0 < 4 + 4 * lam - 7 * lam ^ 2 := disc_pos_of_lt_threshold h1 h2
  have hlam : 0 < lam := by linarith
  have hsqrtΔ : 0 < Real.sqrt (4 + 4 * lam - 7 * lam ^ 2) := Real.sqrt_pos.mpr hΔ
  have hlt : lowerBranch lam < upperBranch lam := by
    simp only [lowerBranch, upperBranch]
    apply div_lt_div_of_pos_right _ (by linarith)
    linarith
  have hprod : lowerBranch lam * upperBranch lam = 2 := by
    simp only [lowerBranch, upperBranch]
    set s : ℝ := Real.sqrt (4 + 4 * lam - 7 * lam ^ 2)
    have hsq : s ^ 2 = 4 + 4 * lam - 7 * lam ^ 2 := Real.sq_sqrt hΔ.le
    field_simp [hlam.ne']
    nlinarith
  have hup_pos : 0 < upperBranch lam := by
    simp only [upperBranch]
    exact div_pos (by linarith) (by linarith)
  have hup_sq : 2 < (upperBranch lam) ^ 2 := by
    nlinarith
  rw [Real.sqrt_lt' hup_pos]
  exact hup_sq

/-- **Sharp Lower-Branch Bound.**
For any nonzero subspace `V ⊆ ℓ_∞^N` with `lam < (2 + 4 * √2) / 7` and `D < upperBranch lam`,
`D ≤ lowerBranch lam`. -/
theorem linear_branch_bound {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    let lam := projectionConstant V
    let D := distanceToSupSpace V
    lam < (2 + 4 * Real.sqrt 2) / 7 → D < upperBranch lam → D ≤ lowerBranch lam := by
  intro lam D hlam hD_lt
  have h1lam : 1 ≤ lam := one_le_projectionConstant hV
  have hlam_pos : 0 < lam := by linarith
  have hΔ : 0 < 4 + 4 * lam - 7 * lam ^ 2 := disc_pos_of_lt_threshold h1lam hlam
  have hD2 : D < 2 := lt_of_lt_of_le hD_lt (upperBranch_le_two h1lam hlam)
  have hDlam : D * lam < 2 := by
    have h1 : D * lam < upperBranch lam * lam := mul_lt_mul_of_pos_right hD_lt hlam_pos
    exact lt_of_lt_of_le h1 (upperBranch_mul_lam_le_two h1lam hlam)
  have hpoly : 0 ≤ lam * D ^ 2 - (2 + lam) * D + 2 * lam :=
    exact_quadratic_bootstrap_poly V hV hD2 hDlam
  have hfac :
      lam * (D - lowerBranch lam) * (D - upperBranch lam) =
        lam * D ^ 2 - (2 + lam) * D + 2 * lam := by
    simp only [lowerBranch, upperBranch]
    set s : ℝ := Real.sqrt (4 + 4 * lam - 7 * lam ^ 2)
    have hsq : s ^ 2 = 4 + 4 * lam - 7 * lam ^ 2 := Real.sq_sqrt hΔ.le
    field_simp [hlam_pos.ne']
    nlinarith
  have hneg : D - upperBranch lam < 0 := sub_neg.mpr hD_lt
  have hnonpos : D - lowerBranch lam ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hmul_neg : lam * (D - lowerBranch lam) * (D - upperBranch lam) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hlam_pos hpos) hneg
    linarith
  linarith

/-- Corollary of `linear_branch_bound` under the clean threshold `D ≤ √2`. -/
theorem linear_branch_bound_of_le_sqrt_two {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    let lam := projectionConstant V
    let D := distanceToSupSpace V
    lam < (2 + 4 * Real.sqrt 2) / 7 → D ≤ Real.sqrt 2 → D ≤ lowerBranch lam := by
  intro lam D hlam hD
  have h1lam : 1 ≤ lam := one_le_projectionConstant hV
  exact linear_branch_bound V hV hlam (lt_of_le_of_lt hD (sqrt_two_lt_upperBranch h1lam hlam))

/-- Exact algebraic comparison: `lowerBranch lam ≤ lam / (4 - 3 * lam)` for all
`1 ≤ lam < (2 + 4 * √2) / 7` (strictly `<` whenever `1 < lam`). -/
theorem lowerBranch_le_conjecture_bound {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < (2 + 4 * Real.sqrt 2) / 7) :
    lowerBranch lam ≤ lam / (4 - 3 * lam) := by
  have hlam_pos : 0 < lam := by linarith
  have hΔ : 0 < 4 + 4 * lam - 7 * lam ^ 2 := disc_pos_of_lt_threshold h1 h2
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h4m3 : 0 < 4 - 3 * lam := by linarith
  simp only [lowerBranch]
  rw [div_le_div_iff₀ (by linarith) h4m3]
  have hmain : 8 - 2 * lam - 5 * lam ^ 2 ≤ (4 - 3 * lam) * Real.sqrt (4 + 4 * lam - 7 * lam ^ 2) := by
    by_cases hneg : 8 - 2 * lam - 5 * lam ^ 2 ≤ 0
    · have hrhs : 0 ≤ (4 - 3 * lam) * Real.sqrt (4 + 4 * lam - 7 * lam ^ 2) :=
        mul_nonneg h4m3.le (Real.sqrt_nonneg _)
      linarith
    · push Not at hneg
      have h12 : 0 < 12 - 11 * lam := by nlinarith
      have hsq_le :
          (8 - 2 * lam - 5 * lam ^ 2) ^ 2 ≤
            ((4 - 3 * lam) * Real.sqrt (4 + 4 * lam - 7 * lam ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hΔ.le]
        have hid :
            (4 - 3 * lam) ^ 2 * (4 + 4 * lam - 7 * lam ^ 2) - (8 - 2 * lam - 5 * lam ^ 2) ^ 2 =
              8 * lam ^ 2 * (lam - 1) * (12 - 11 * lam) := by ring
        have hnonneg : 0 ≤ 8 * lam ^ 2 * (lam - 1) * (12 - 11 * lam) := by positivity
        linarith
      nlinarith [mul_nonneg h4m3.le (Real.sqrt_nonneg (4 + 4 * lam - 7 * lam ^ 2))]
  nlinarith

/-- Strict improvement over `lam / (4 - 3 * lam)` whenever `1 < lam < (2 + 4 * √2) / 7`. -/
theorem lowerBranch_lt_conjecture_bound {lam : ℝ}
    (h1 : 1 < lam) (h2 : lam < (2 + 4 * Real.sqrt 2) / 7) :
    lowerBranch lam < lam / (4 - 3 * lam) := by
  have hlam_pos : 0 < lam := by linarith
  have hΔ : 0 < 4 + 4 * lam - 7 * lam ^ 2 := disc_pos_of_lt_threshold h1.le h2
  have hsqrtΔ : 0 < Real.sqrt (4 + 4 * lam - 7 * lam ^ 2) := Real.sqrt_pos.mpr hΔ
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h4m3 : 0 < 4 - 3 * lam := by linarith
  simp only [lowerBranch]
  rw [div_lt_div_iff₀ (by linarith) h4m3]
  have hmain : 8 - 2 * lam - 5 * lam ^ 2 < (4 - 3 * lam) * Real.sqrt (4 + 4 * lam - 7 * lam ^ 2) := by
    by_cases hneg : 8 - 2 * lam - 5 * lam ^ 2 ≤ 0
    · have hrhs : 0 < (4 - 3 * lam) * Real.sqrt (4 + 4 * lam - 7 * lam ^ 2) :=
        mul_pos h4m3 hsqrtΔ
      linarith
    · push Not at hneg
      have h12 : 0 < 12 - 11 * lam := by nlinarith
      have hsq_lt :
          (8 - 2 * lam - 5 * lam ^ 2) ^ 2 <
            ((4 - 3 * lam) * Real.sqrt (4 + 4 * lam - 7 * lam ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hΔ.le]
        have hid :
            (4 - 3 * lam) ^ 2 * (4 + 4 * lam - 7 * lam ^ 2) - (8 - 2 * lam - 5 * lam ^ 2) ^ 2 =
              8 * lam ^ 2 * (lam - 1) * (12 - 11 * lam) := by ring
        have hpos : 0 < 8 * lam ^ 2 * (lam - 1) * (12 - 11 * lam) := by positivity
        linarith
      nlinarith [mul_pos h4m3 hsqrtΔ]
  nlinarith

/-- **Deręgowska–Lewandowska Conjecture 1.1 in ALL dimensions and ALL codimensions**
whenever `lam < (2 + 4 * √2) / 7` and `D ≤ √2`. -/
theorem conjecture_1_1_when_D_le_sqrt2 {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    let lam := projectionConstant V
    let D := distanceToSupSpace V
    lam < (2 + 4 * Real.sqrt 2) / 7 → D ≤ Real.sqrt 2 → D ≤ lam / (4 - 3 * lam) := by
  intro lam D hlam hD
  have h1lam : 1 ≤ lam := one_le_projectionConstant hV
  exact (linear_branch_bound_of_le_sqrt_two V hV hlam hD).trans
    (lowerBranch_le_conjecture_bound h1lam hlam)

/-- Helper: any `B ≤ (2 + lam) / (2 * lam)` with `lam * B^2 - (2 + lam) * B + 2 * lam ≤ 0`
upper-bounds `lowerBranch lam`. -/
private lemma lowerBranch_le_of_poly {lam B : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < (2 + 4 * Real.sqrt 2) / 7)
    (hB_mid : 2 * lam * B ≤ 2 + lam)
    (hB_poly : lam * B ^ 2 - (2 + lam) * B + 2 * lam ≤ 0) :
    lowerBranch lam ≤ B := by
  have hlam : 0 < lam := by linarith
  have hΔ : 0 < 4 + 4 * lam - 7 * lam ^ 2 := disc_pos_of_lt_threshold h1 h2
  simp only [lowerBranch]
  rw [div_le_iff₀ (by linarith)]
  have hsq : (2 + lam - 2 * lam * B) ^ 2 ≤ 4 + 4 * lam - 7 * lam ^ 2 := by
    have hid :
        (2 + lam - 2 * lam * B) ^ 2 - (4 + 4 * lam - 7 * lam ^ 2) =
          4 * lam * (lam * B ^ 2 - (2 + lam) * B + 2 * lam) := by ring
    nlinarith
  have hle : 2 + lam - 2 * lam * B ≤ Real.sqrt (4 + 4 * lam - 7 * lam ^ 2) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 + lam - 2 * lam * B)]
    exact Real.sqrt_le_sqrt hsq
  linarith

private lemma threshold_gt_14_13 : (14 / 13 : ℝ) < (2 + 4 * Real.sqrt 2) / 7 := by
  have hsqrt2 : (141 / 100 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Explicit optimal-slope quadratic bound: for `lam ≤ 21 / 20` and `D ≤ √2`,
`D ≤ 1 + 2 * (lam - 1) + 9 * (lam - 1) ^ 2`. -/
theorem linear_explicit_quadratic {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    let lam := projectionConstant V
    let D := distanceToSupSpace V
    lam ≤ 21 / 20 → D ≤ Real.sqrt 2 →
      D ≤ 1 + 2 * (lam - 1) + 9 * (lam - 1) ^ 2 := by
  intro lam D hlam hD
  have h1lam : 1 ≤ lam := one_le_projectionConstant hV
  have hlam_lt : lam < (2 + 4 * Real.sqrt 2) / 7 := by
    linarith [threshold_gt_14_13]
  have hlb := linear_branch_bound_of_le_sqrt_two V hV hlam_lt hD
  set ε : ℝ := lam - 1
  have hε0 : 0 ≤ ε := by simp only [ε]; linarith
  have hε1 : ε ≤ 1 / 20 := by simp only [ε]; linarith
  have hlam_eq : projectionConstant V = 1 + ε := by simp only [ε, lam]; ring
  refine hlb.trans (lowerBranch_le_of_poly h1lam hlam_lt ?_ ?_)
  · rw [hlam_eq]; nlinarith
  · rw [hlam_eq]
    have hid :
        (1 + ε) * (1 + 2 * ε + 9 * ε ^ 2) ^ 2 - (2 + (1 + ε)) * (1 + 2 * ε + 9 * ε ^ 2) +
            2 * (1 + ε) =
          ε ^ 2 * (-3 + 49 * ε + 117 * ε ^ 2 + 81 * ε ^ 3) := by ring
    rw [hid]
    have hinner : -3 + 49 * ε + 117 * ε ^ 2 + 81 * ε ^ 3 ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hinner

/-- Explicit linear bound: for `lam ≤ 14 / 13` and `D ≤ √2`, `D ≤ 1 + 3 * (lam - 1)`. -/
theorem linear_explicit_three {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    let lam := projectionConstant V
    let D := distanceToSupSpace V
    lam ≤ 14 / 13 → D ≤ Real.sqrt 2 → D ≤ 1 + 3 * (lam - 1) := by
  intro lam D hlam hD
  have h1lam : 1 ≤ lam := one_le_projectionConstant hV
  have hlam_lt : lam < (2 + 4 * Real.sqrt 2) / 7 := lt_of_le_of_lt hlam threshold_gt_14_13
  have hlb := linear_branch_bound_of_le_sqrt_two V hV hlam_lt hD
  set ε : ℝ := lam - 1
  have hε0 : 0 ≤ ε := by simp only [ε]; linarith
  have hε1 : ε ≤ 1 / 13 := by simp only [ε]; linarith
  have hlam_eq : projectionConstant V = 1 + ε := by simp only [ε, lam]; ring
  refine hlb.trans (lowerBranch_le_of_poly h1lam hlam_lt ?_ ?_)
  · rw [hlam_eq]; nlinarith
  · rw [hlam_eq]
    have hid :
        (1 + ε) * (1 + 3 * ε) ^ 2 - (2 + (1 + ε)) * (1 + 3 * ε) + 2 * (1 + ε) =
          ε * (-1 + 12 * ε + 9 * ε ^ 2) := by ring
    rw [hid]
    have hinner : -1 + 12 * ε + 9 * ε ^ 2 ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos hε0 hinner

/-- **Zippin–Bernau Linear Upgrade.**
Any subspace satisfying the Zippin (1981) / Bernau (1983) seed `D ≤ 1 + 64 * (lam - 1)^(1/8)`
for `lam - 1 ≤ 160^(-8)` automatically satisfies the dimension-free linear-order estimates
`D ≤ lowerBranch lam`, `D ≤ 1 + 2 * (lam - 1) + 9 * (lam - 1)^2`, and `D ≤ lam / (4 - 3 * lam)`. -/
theorem zippin_bernau_linear_upgrade {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    let lam := projectionConstant V
    let D := distanceToSupSpace V
    lam - 1 ≤ (160 : ℝ)⁻¹ ^ (8 : ℕ) →
    D ≤ 1 + 64 * (lam - 1) ^ ((1 : ℝ) / 8) →
      D ≤ lowerBranch lam ∧
      D ≤ 1 + 2 * (lam - 1) + 9 * (lam - 1) ^ 2 ∧
      D ≤ lam / (4 - 3 * lam) := by
  intro lam D hε hseed
  have h1lam : 1 ≤ lam := one_le_projectionConstant hV
  have hε0 : 0 ≤ lam - 1 := sub_nonneg.mpr h1lam
  have hlam20 : lam ≤ 21 / 20 := by
    have hpow : ((160 : ℝ)⁻¹) ^ (8 : ℕ) ≤ 1 / 20 := by norm_num
    linarith
  have hlam_lt : lam < (2 + 4 * Real.sqrt 2) / 7 := by linarith [threshold_gt_14_13]
  have hrpow : (lam - 1) ^ ((1 : ℝ) / 8) ≤ (160 : ℝ)⁻¹ := by
    calc
      (lam - 1) ^ ((1 : ℝ) / 8) ≤ (((160 : ℝ)⁻¹) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow hε0 hε (by norm_num)
      _ = (((160 : ℝ)⁻¹) ^ ((8 : ℕ) : ℝ)) ^ ((1 : ℝ) / 8) := by rw [Real.rpow_natCast]
      _ = ((160 : ℝ)⁻¹) ^ ((8 : ℝ) * ((1 : ℝ) / 8)) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ = (160 : ℝ)⁻¹ := by norm_num
  have hsqrt2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hD_sqrt2 : D ≤ Real.sqrt 2 := by linarith
  exact ⟨linear_branch_bound_of_le_sqrt_two V hV hlam_lt hD_sqrt2,
    linear_explicit_quadratic V hV hlam20 hD_sqrt2,
    conjecture_1_1_when_D_le_sqrt2 V hV hlam_lt hD_sqrt2⟩

/-- **Kobos (arXiv:2611.19902v1) Linear Upgrade.**
Whenever Kobos's dimension-dependent bound `D ≤ 1 + 14 * (n * (lam - 1))^(1/3)` is at most
`7 / 5`, it immediately sharpens to the dimension-independent linear-order bounds
`D ≤ lowerBranch lam`, `D ≤ 1 + 2 * (lam - 1) + 9 * (lam - 1)^2`, and `D ≤ lam / (4 - 3 * lam)`. -/
theorem kobos_linear_upgrade {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    let lam := projectionConstant V
    let D := distanceToSupSpace V
    let n : ℝ := (Module.finrank ℝ V : ℝ)
    14 * (n * (lam - 1)) ^ ((1 : ℝ) / 3) ≤ 2 / 5 →
    D ≤ 1 + 14 * (n * (lam - 1)) ^ ((1 : ℝ) / 3) →
      D ≤ lowerBranch lam ∧
      D ≤ 1 + 2 * (lam - 1) + 9 * (lam - 1) ^ 2 ∧
      D ≤ lam / (4 - 3 * lam) := by
  intro lam D n hsmall hseed
  have h1lam : 1 ≤ lam := one_le_projectionConstant hV
  have hε0 : 0 ≤ lam - 1 := sub_nonneg.mpr h1lam
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ Module.finrank ℝ V := finrank_pos_of_ne_bot hV
    change (1 : ℝ) ≤ (Module.finrank ℝ V : ℝ)
    exact_mod_cast this
  have hnε0 : 0 ≤ n * (lam - 1) := mul_nonneg (by linarith) hε0
  have hcube : (n * (lam - 1)) ^ ((1 : ℝ) / 3) ≤ 1 / 35 := by linarith
  have hnε_le : n * (lam - 1) ≤ (1 / 35 : ℝ) ^ (3 : ℕ) := by
    calc
      n * (lam - 1) = (n * (lam - 1)) ^ (((1 : ℝ) / 3) * (3 : ℝ)) := by norm_num
      _ = ((n * (lam - 1)) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := Real.rpow_mul hnε0 _ _
      _ ≤ (1 / 35 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnε0 _) hcube (by norm_num)
      _ = (1 / 35 : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
  have hlam20 : lam ≤ 21 / 20 := by
    have h1 : lam - 1 ≤ n * (lam - 1) := by nlinarith
    have h2 : (1 / 35 : ℝ) ^ (3 : ℕ) ≤ 1 / 20 := by norm_num
    linarith
  have hlam_lt : lam < (2 + 4 * Real.sqrt 2) / 7 := by linarith [threshold_gt_14_13]
  have hsqrt2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hD_sqrt2 : D ≤ Real.sqrt 2 := by linarith
  exact ⟨linear_branch_bound_of_le_sqrt_two V hV hlam_lt hD_sqrt2,
    linear_explicit_quadratic V hV hlam20 hD_sqrt2,
    conjecture_1_1_when_D_le_sqrt2 V hV hlam_lt hD_sqrt2⟩

/-- Non-vacuousness sanity check: for any `N ≥ 1`, the full space `⊤ ⊆ ℓ_∞^N` is nonzero
and attains `projectionConstant ⊤ = 1` and `distanceToSupSpace ⊤ = 1`. -/
theorem top_example_sanity {N : ℕ} (hN : 0 < N) :
    let V : Submodule ℝ (Fin N → ℝ) := ⊤
    V ≠ ⊥ ∧ projectionConstant V = 1 ∧ distanceToSupSpace V = 1 := by
  intro V
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hV : V ≠ ⊥ := by
    intro hbot
    have h1 : (fun _ : Fin N => (1 : ℝ)) ∈ V := Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at h1
    have := congrFun h1 ⟨0, hN⟩
    norm_num at this
  have hP1 : projectionConstant V = 1 := by
    apply le_antisymm _ (one_le_projectionConstant hV)
    let P : (Fin N → ℝ) →L[ℝ] V :=
      (Submodule.topEquiv (R := ℝ) (M := Fin N → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hPnorm : ‖P‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
      intro x
      simp [P]
    calc
      projectionConstant V ≤ ‖P‖ := by
        apply csInf_le ⟨1, fun r hr => one_le_of_mem_projectionConstant_set hV hr⟩
        exact ⟨P, fun v => rfl, rfl⟩
      _ ≤ 1 := hPnorm
  have hD1 : distanceToSupSpace V = 1 := by
    apply le_antisymm _ (one_le_distanceToSupSpace hV)
    have hfr : Module.finrank ℝ V = N := by
      have h1 : Module.finrank ℝ V = Module.finrank ℝ (Fin N → ℝ) :=
        LinearEquiv.finrank_eq (Submodule.topEquiv (R := ℝ) (M := Fin N → ℝ))
      rw [h1, Module.finrank_fin_fun ℝ]
    let eCast : (Fin N → ℝ) ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      LinearEquiv.funCongrLeft ℝ ℝ (finCongr hfr)
    let T : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      ((Submodule.topEquiv (R := ℝ) (M := Fin N → ℝ)).trans eCast).toContinuousLinearEquiv
    have hTnorm : ‖T.toContinuousLinearMap‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
      intro v
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      intro i
      exact norm_le_pi_norm (v : Fin N → ℝ) (finCongr hfr i)
    have hTsnorm : ‖T.symm.toContinuousLinearMap‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
      intro x
      rw [one_mul]
      change ‖(T.symm x : Fin N → ℝ)‖ ≤ ‖x‖
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro i
      exact norm_le_pi_norm x (finCongr hfr.symm i)
    calc
      distanceToSupSpace V ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ := by
        apply csInf_le ⟨1, fun r hr => one_le_of_mem_distanceToSupSpace_set hV hr⟩
        exact ⟨T, rfl⟩
      _ ≤ 1 * 1 := mul_le_mul hTnorm hTsnorm (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  exact ⟨hV, hP1, hD1⟩

end LinearBranchAndCorollaries

end OMA.S_arxiv_2610_06141
