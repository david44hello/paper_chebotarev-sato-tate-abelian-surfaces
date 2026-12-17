-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CST.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The semicircle law

The change of variables `x = 2 cos θ`, the moments, symmetry, absence of atoms and the
orthogonality `∫ U_m(x / 2) dμ = 0` for `m ≥ 1`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real intervalIntegral

namespace CST

/-- The density of the semicircle law. -/
noncomputable def scDensity (x : ℝ) : ℝ := √(4 - x ^ 2) / (2 * π)

lemma scDensity_nonneg (x : ℝ) : 0 ≤ scDensity x := by
  unfold scDensity; positivity

lemma continuous_scDensity : Continuous scDensity := by
  unfold scDensity; fun_prop

lemma scDensity_neg (x : ℝ) : scDensity (-x) = scDensity x := by
  unfold scDensity; ring_nf

/-- Integration against `μ` as an interval integral. -/
theorem integral_semicircle_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂semicircle = ∫ x in (-2 : ℝ)..2, f x * scDensity x := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    semicircle, restrict_withDensity measurableSet_Icc,
    integral_withDensity_eq_integral_toReal_smul₀]
  · refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    unfold scDensity
    ring
  · exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
  · exact Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

lemma scDensity_two_cos {θ : ℝ} (h : θ ∈ Set.uIcc 0 π) :
    scDensity (2 * cos θ) * (2 * sin θ) = 2 / π * sin θ ^ 2 := by
  rw [Set.uIcc_of_le pi_pos.le] at h
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h.1 h.2
  have h4 : 4 - (2 * cos θ) ^ 2 = (2 * sin θ) ^ 2 := by nlinarith [sin_sq_add_cos_sq θ]
  unfold scDensity
  rw [h4, Real.sqrt_sq (by positivity)]
  field_simp

/-- The change of variables `x = 2 cos θ`:
`∫ f dμ = (2 / π) ∫_0^π f(2 cos θ) sin² θ dθ`. -/
theorem integral_semicircle_cos (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂semicircle = 2 / π * ∫ θ in (0 : ℝ)..π, f (2 * cos θ) * sin θ ^ 2 := by
  have hsub : ∫ θ in (0 : ℝ)..π, (f (2 * cos θ) * scDensity (2 * cos θ)) * -(2 * sin θ) =
      ∫ x in (2 * cos 0)..(2 * cos π), f x * scDensity x :=
    intervalIntegral.integral_comp_mul_deriv (f := fun θ ↦ 2 * cos θ)
      (f' := fun θ ↦ -(2 * sin θ)) (g := fun x ↦ f x * scDensity x)
      (fun θ _ ↦ by simpa using (hasDerivAt_cos θ).const_mul 2) (by fun_prop)
      (hf.mul continuous_scDensity)
  rw [cos_zero, cos_pi] at hsub
  rw [integral_semicircle_eq, ← intervalIntegral.integral_const_mul]
  have h2 : ∫ x in (-2 : ℝ)..2, f x * scDensity x =
      -∫ x in (2 * 1 : ℝ)..(2 * -1), f x * scDensity x := by
    rw [integral_symm]; norm_num
  rw [h2, ← hsub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have := scDensity_two_cos hθ
  linear_combination f (2 * cos θ) * this

/-- The Wallis recursion on `[0, π]`. -/
lemma integral_cos_pow_zero_pi (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos θ ^ (n + 2) = (n + 1) / (n + 2) * ∫ θ in (0 : ℝ)..π, cos θ ^ n := by
  rw [integral_cos_pow, sin_pi, sin_zero]; ring

/-- `4^j ∫_0^π cos^{2j} = π · binom(2j, j)`. -/
lemma integral_cos_pow_even_zero_pi (j : ℕ) :
    4 ^ j * ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * j) = π * (j.centralBinom : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hcb : ((j : ℝ) + 1) * ((j + 1).centralBinom : ℝ) =
        2 * (2 * j + 1) * (j.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    have hj : (0 : ℝ) < j + 1 := by positivity
    have e : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [e, integral_cos_pow_zero_pi, pow_succ]
    have hcb' : ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * (j.centralBinom : ℝ) / (j + 1) := by
      rw [eq_div_iff hj.ne']; linarith
    have key : (4 : ℝ) ^ j * 4 * ((((2 * j : ℕ) : ℝ) + 1) / (((2 * j : ℕ) : ℝ) + 2) *
        ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * j)) = 4 * ((((2 * j : ℕ) : ℝ) + 1) /
        (((2 * j : ℕ) : ℝ) + 2)) * (4 ^ j * ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * j)) := by ring
    rw [key, ih, hcb']
    push_cast
    field_simp
    ring

/-- the even moments of `μ` are the Catalan numbers. -/
theorem semicircle_moment_even (j : ℕ) :
    ∫ x, x ^ (2 * j) ∂semicircle = (catalan j : ℝ) := by
  rw [integral_semicircle_cos _ (by fun_prop)]
  have h1 : ∀ θ : ℝ, (2 * cos θ) ^ (2 * j) * sin θ ^ 2 =
      4 ^ j * (cos θ ^ (2 * j) - cos θ ^ (2 * j + 2)) := by
    intro θ
    rw [mul_pow, pow_mul, sin_sq]
    norm_num
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦ cos x ^ (2 * j)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ cos x ^ (2 * j + 2)).intervalIntegrable _ _),
    integral_cos_pow_zero_pi]
  have hW := integral_cos_pow_even_zero_pi j
  have hcat : ((j : ℝ) + 1) * (catalan j : ℝ) = (j.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom j
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hcat' : (catalan j : ℝ) = (j.centralBinom : ℝ) / (j + 1) := by
    rw [eq_div_iff hj.ne']; linarith
  rw [hcat']
  have hpi : π ≠ 0 := pi_ne_zero
  set W := ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * j)
  have hW' : (j.centralBinom : ℝ) = 4 ^ j * W / π := by
    rw [eq_div_iff hpi]; linarith
  rw [hW']
  push_cast
  field_simp
  ring

/-- Integrals of odd functions against `μ` vanish. -/
lemma integral_semicircle_odd (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂semicircle = 0 := by
  rw [integral_semicircle_eq]
  have h := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := 2)
    (fun x ↦ f x * scDensity x)
  simp only [neg_neg, hf, scDensity_neg, neg_mul, intervalIntegral.integral_neg] at h
  linarith

/-- the odd moments of `μ` vanish. -/
theorem semicircle_moment_odd (j : ℕ) :
    ∫ x, x ^ (2 * j + 1) ∂semicircle = 0 :=
  integral_semicircle_odd _ fun x ↦ by rw [Odd.neg_pow ⟨j, rfl⟩]

/-- `∫_{-2}^2 √(4 - x²) / (2π) dx = 1`. -/
lemma integral_scDensity : ∫ x in (-2 : ℝ)..2, scDensity x = 1 := by
  have h := semicircle_moment_even 0
  rw [integral_semicircle_eq] at h
  simpa using h

/-- `μ` is a probability measure. -/
theorem semicircle_univ : semicircle Set.univ = 1 := by
  rw [semicircle, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    withDensity_apply _ measurableSet_Icc]
  have hint : IntegrableOn scDensity (Set.Icc (-2 : ℝ) 2) :=
    continuous_scDensity.integrableOn_Icc
  have := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ scDensity_nonneg x)
  change ∫⁻ x in Set.Icc (-2 : ℝ) 2, ENNReal.ofReal (scDensity x) = 1
  rw [← this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_scDensity, ENNReal.ofReal_one]

instance semicircle_isProbabilityMeasure : IsProbabilityMeasure semicircle :=
  ⟨semicircle_univ⟩

/-- `μ` is absolutely continuous with respect to Lebesgue measure. -/
lemma semicircle_ac : semicircle ≪ volume :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (withDensity_absolutelyContinuous _ _)

/-- `μ` has no atoms. -/
theorem semicircle_singleton (a : ℝ) : semicircle {a} = 0 :=
  semicircle_ac (Real.volume_singleton : volume ({a} : Set ℝ) = 0)

/-- The measure of a measurable set inside `[-2, 2]` is the integral of the density. -/
lemma semicircle_apply_of_subset {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Icc (-2 : ℝ) 2) :
    semicircle s = ENNReal.ofReal (∫ x in s, scDensity x) := by
  rw [semicircle, Measure.restrict_apply hs, Set.inter_eq_left.mpr hsub, withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal
      (continuous_scDensity.integrableOn_Icc.mono_set hsub)
      (Eventually.of_forall fun x ↦ scDensity_nonneg x)]
  rfl

lemma integral_scDensity_halves :
    ∫ x in (-2 : ℝ)..0, scDensity x = ∫ x in (0 : ℝ)..2, scDensity x := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2) scDensity
  simp only [scDensity_neg, neg_zero] at h
  exact h.symm

lemma integral_scDensity_half_right : ∫ x in (0 : ℝ)..2, scDensity x = 1 / 2 := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (continuous_scDensity.intervalIntegrable (μ := volume) (-2) 0)
    (continuous_scDensity.intervalIntegrable (μ := volume) 0 2)
  rw [integral_scDensity, integral_scDensity_halves] at hadd
  linarith

/-- `μ (0, ∞) = 1/2`. -/
theorem semicircle_Ioi : semicircle (Set.Ioi 0) = 2⁻¹ := by
  have hsplit : semicircle (Set.Ioi 0) = semicircle (Set.Ioc 0 2) := by
    rw [semicircle, Measure.restrict_apply measurableSet_Ioi,
      Measure.restrict_apply measurableSet_Ioc]
    congr 1
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨⟨h1, h3⟩, by linarith, h3⟩
    · rintro ⟨⟨h1, _⟩, _, h3⟩; exact ⟨h1, by linarith, h3⟩
  rw [hsplit, semicircle_apply_of_subset measurableSet_Ioc
    (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩), ← intervalIntegral.integral_of_le (by norm_num),
    integral_scDensity_half_right]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

instance semicircle_nullSingleton : NullSingletonClass semicircle := ⟨semicircle_singleton⟩

/-- `μ (-∞, 0) = 1/2`. -/
theorem semicircle_Iio : semicircle (Set.Iio 0) = 2⁻¹ := by
  have hIci : semicircle (Set.Ici (0 : ℝ)) = 2⁻¹ := by
    rw [← semicircle_Ioi]
    exact (measure_congr (Ioi_ae_eq_Ici (μ := semicircle) (a := (0 : ℝ)))).symm
  have hc : semicircle (Set.Ici (0 : ℝ))ᶜ = semicircle Set.univ - semicircle (Set.Ici 0) :=
    measure_compl measurableSet_Ici (measure_ne_top _ _)
  rw [Set.compl_Ici, hIci, semicircle_univ, ENNReal.one_sub_inv_two] at hc
  exact hc

/-- `μ` is carried by `[-2, 2]`. -/
theorem semicircle_compl_Icc : semicircle (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
  rw [semicircle, Measure.restrict_apply' measurableSet_Icc, Set.compl_inter_self, measure_empty]

/-- `∫_0^π cos (k θ) dθ = 0` for `k ≥ 1`. -/
lemma integral_cos_nat_mul_zero_pi (k : ℕ) (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ cos x) hk', integral_cos]
  simp [Real.sin_nat_mul_pi]

/-- `∫ U_m(x / 2) dμ = 0` for `m ≥ 1` (orthogonality of the characters of `SU(2)`). -/
theorem integral_chebU_semicircle (m : ℕ) (hm : 1 ≤ m) :
    ∫ x, chebU m x ∂semicircle = 0 := by
  unfold chebU
  rw [integral_semicircle_cos (fun x ↦ (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (x / 2))
    ((Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.comp (continuous_id.div_const 2))]
  have h1 : ∀ θ : ℝ, (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (2 * cos θ / 2) * sin θ ^ 2 =
      (cos ((m : ℝ) * θ) - cos (((m + 2 : ℕ) : ℝ) * θ)) / 2 := by
    intro θ
    have hU := Polynomial.Chebyshev.U_real_cos θ (m : ℤ)
    have e : 2 * cos θ / 2 = cos θ := by ring
    rw [e]
    have hc1 := cos_sub ((((m : ℤ) : ℝ) + 1) * θ) θ
    have hc2 := cos_add ((((m : ℤ) : ℝ) + 1) * θ) θ
    have a1 : (((m : ℤ) : ℝ) + 1) * θ - θ = (m : ℝ) * θ := by push_cast; ring
    have a2 : (((m : ℤ) : ℝ) + 1) * θ + θ = ((m + 2 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [a1] at hc1
    rw [a2] at hc2
    rw [hc1, hc2, ← hU]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_nat_mul_zero_pi m hm, integral_cos_nat_mul_zero_pi (m + 2) (by omega)]
  simp

/-- `μ` is carried by `[-2, 2]`. -/
theorem semicircle_ae_Icc : ∀ᵐ x ∂semicircle, x ∈ Set.Icc (-2 : ℝ) 2 :=
  ae_restrict_mem measurableSet_Icc

/-- Every continuous function is `μ`-integrable. -/
theorem semicircle_integrable_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g semicircle := by
  have hi : IntegrableOn g (Set.Icc (-2 : ℝ) 2) semicircle :=
    ContinuousOn.integrableOn_compact isCompact_Icc hg.continuousOn
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem semicircle_ae_Icc] at hi

/-- Every power `x ^ k` is `μ`-integrable. -/
theorem semicircle_integrable_pow (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) semicircle :=
  semicircle_integrable_of_continuous (continuous_pow k)

theorem thmB_semicircle_probability_proved : IsProbabilityMeasure semicircle :=
  semicircle_isProbabilityMeasure

theorem thmB_semicircle_moments_proved (j : ℕ) :
    ∫ x, x ^ (2 * j) ∂semicircle = (catalan j : ℝ) ∧ ∫ x, x ^ (2 * j + 1) ∂semicircle = 0 :=
  ⟨semicircle_moment_even j, semicircle_moment_odd j⟩

theorem thmB_isogenous_second_moment_proved : ∫ x, (x ^ 2 - 2) ^ 2 ∂semicircle = 2 := by
  have e : (fun x : ℝ ↦ (x ^ 2 - 2) ^ 2) =
      fun x ↦ (x ^ (2 * 2) - 4 * x ^ (2 * 1)) + 4 := by
    funext x; ring
  have h4 : Integrable (fun x : ℝ ↦ x ^ (2 * 2)) semicircle := semicircle_integrable_pow _
  have h2 : Integrable (fun x : ℝ ↦ 4 * x ^ (2 * 1)) semicircle :=
    (semicircle_integrable_pow _).const_mul 4
  have h42 : Integrable (fun x : ℝ ↦ x ^ (2 * 2) - 4 * x ^ (2 * 1)) semicircle := h4.sub h2
  rw [e, integral_add h42 (integrable_const 4), integral_sub h4 h2, MeasureTheory.integral_const_mul,
    semicircle_moment_even, semicircle_moment_even, MeasureTheory.integral_const]
  simp [catalan_two, catalan_one]

end CST
