-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CST.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The five prime means and the covariance of the concatenated coordinates. -/

open Filter Topology
noncomputable section
namespace CST

variable {ι : Type*} {S : ℕ → Finset ι}

private theorem meansAdd {f g : ι → ℝ} {a b : ℝ} (hf : MeanTendsto S f a)
    (hg : MeanTendsto S g b) : MeanTendsto S (fun w => f w + g w) (a+b) := by
  unfold MeanTendsto at *
  simpa only [sampleMean, Finset.sum_add_distrib, add_div] using hf.add hg

private theorem meansScale {f : ι → ℝ} {a : ℝ} (c : ℝ) (h : MeanTendsto S f a) :
    MeanTendsto S (fun w => c * f w) (c * a) := by
  unfold MeanTendsto sampleMean at *
  simpa only [← Finset.mul_sum, mul_div_assoc] using h.const_mul c

/-- A nonzero limiting mean rules out infinitely many empty samples. -/
public theorem eventualSample {g : ι → ℝ} (h : MeanTendsto S g (-1)) :
    ∀ᶠ n in atTop, (S n).Nonempty := by
  unfold MeanTendsto at h
  filter_upwards [h.eventually_lt_const (by norm_num : (-1 : ℝ) < 0)] with n hn
  by_contra hempty
  simp [sampleMean, Finset.not_nonempty_iff_eq_empty.mp hempty] at hn

/-- The four marginal moments require no mixed cubic input. -/
public theorem marginalMoments (S : ℕ → Finset ι) (x y : ι → ℝ)
    (h1 : MeanTendsto S (fun v ↦ x v + y v) 0)
    (h2 : MeanTendsto S (fun v ↦ x v * y v) (-1))
    (h3 : MeanTendsto S (fun v ↦ x v ^ 2 + y v ^ 2) 3)
    (h5 : MeanTendsto S (fun v ↦ x v ^ 2 * y v ^ 2) 2) :
    MeanTendsto S (fun v ↦ a1 (x v) (y v)) 0 ∧
      MeanTendsto S (fun v ↦ a2 (x v) (y v) - 1) 0 ∧
      MeanTendsto S (fun v ↦ a1 (x v) (y v) ^ 2) 1 ∧
      MeanTendsto S (fun v ↦ (a2 (x v) (y v) - 1) ^ 2) 1 := by
  have hc : MeanTendsto S (fun _ => 1) 1 := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventualSample h2] with n hn
    have hc : ((S n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hn)
    simp [sampleMean, hc]
  refine ⟨h1, ?_, ?_, ?_⟩
  · convert meansAdd hc h2 using 2 <;> try unfold a2
    all_goals ring
  · convert meansAdd h3 (meansScale 2 h2) using 2 <;> try unfold a1
    all_goals ring
  · convert meansAdd (meansAdd hc (meansScale 2 h2)) h5 using 2 <;> try unfold a2
    all_goals ring

public theorem thmF_identity_covariance_proved {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (h1 : MeanTendsto S (fun v ↦ x v + y v) 0)
    (h2 : MeanTendsto S (fun v ↦ x v * y v) (-1))
    (h3 : MeanTendsto S (fun v ↦ x v ^ 2 + y v ^ 2) 3)
    (h4 : MeanTendsto S (fun v ↦ x v * y v * (x v + y v)) 0)
    (h5 : MeanTendsto S (fun v ↦ x v ^ 2 * y v ^ 2) 2) :
    MeanTendsto S (fun v ↦ a1 (x v) (y v)) 0 ∧
      MeanTendsto S (fun v ↦ a2 (x v) (y v) - 1) 0 ∧
      MeanTendsto S (fun v ↦ a1 (x v) (y v) ^ 2) 1 ∧
      MeanTendsto S (fun v ↦ (a2 (x v) (y v) - 1) ^ 2) 1 ∧
      MeanTendsto S (fun v ↦ a1 (x v) (y v) * (a2 (x v) (y v) - 1)) 0 := by
  obtain ⟨mt,mb,vt,vb⟩ := marginalMoments S x y h1 h2 h3 h5
  refine ⟨mt,mb,vt,vb,?_⟩
  convert meansAdd h1 h4 using 2 <;> try unfold a1 a2
  all_goals ring

public theorem thmF_joint_covariance_proved {ι : Type*} {r : ℕ} (S : ℕ → Finset ι) (x y : Fin r → ι → ℝ)
    (h1 : ∀ i, MeanTendsto S (fun v ↦ x i v + y i v) 0)
    (h2 : ∀ i, MeanTendsto S (fun v ↦ x i v * y i v) (-1))
    (h3 : ∀ i, MeanTendsto S (fun v ↦ x i v ^ 2 + y i v ^ 2) 3)
    (h4 : ∀ i, MeanTendsto S (fun v ↦ x i v * y i v * (x i v + y i v)) 0)
    (h5 : ∀ i, MeanTendsto S (fun v ↦ x i v ^ 2 * y i v ^ 2) 2)
    (hVV : ∀ i j, i ≠ j →
      MeanTendsto S (fun v ↦ a1 (x i v) (y i v) * a1 (x j v) (y j v)) 0)
    (hVW : ∀ i j, i ≠ j →
      MeanTendsto S (fun v ↦ a1 (x i v) (y i v) * (a2 (x j v) (y j v) - 1)) 0)
    (hWW : ∀ i j, i ≠ j →
      MeanTendsto S (fun v ↦ (a2 (x i v) (y i v) - 1) * (a2 (x j v) (y j v) - 1)) 0) :
    (∀ k, MeanTendsto S (concatCoord x y k) 0) ∧
      ∀ k l, MeanTendsto S (fun v ↦ concatCoord x y k v * concatCoord x y l v)
        (if k = l then 1 else 0) := by
  have single := fun i => thmF_identity_covariance_proved S (x i) (y i)
    (h1 i) (h2 i) (h3 i) (h4 i) (h5 i)
  constructor
  · rintro (i | i)
    · exact (single i).1
    · exact (single i).2.1
  · rintro (i | i) (j | j)
    · by_cases h : i = j
      · subst j
        simpa [concatCoord, sq] using (single i).2.2.1
      · simpa [concatCoord,h] using hVV i j h
    · by_cases h : i = j
      · subst j
        simpa [concatCoord] using (single i).2.2.2.2
      · simpa [concatCoord] using hVW i j h
    · by_cases h : j = i
      · subst j
        simpa [concatCoord, mul_comm] using (single i).2.2.2.2
      · simpa [concatCoord, mul_comm] using hVW j i h
    · by_cases h : i = j
      · subst j
        simpa [concatCoord, sq] using (single i).2.2.2.1
      · simpa [concatCoord,h] using hWW i j h

end CST
