-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CST.Defs
import CST.Proofs.Semicircle
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Character tests imply all polynomial moments in the triangle. The
character recurrence for the finite samples agrees with that for integration
against the semicircle. Two binomial expansions then transfer the triangular
degree bound to the surface coefficients with their respective weights. -/

open Filter Topology Finset MeasureTheory
noncomputable section
namespace CST

variable {ι : Type*} {S : ℕ → Finset ι}

private theorem addMeans {f g : ι → ℝ} {a b : ℝ} (hf : MeanTendsto S f a)
    (hg : MeanTendsto S g b) : MeanTendsto S (fun w => f w + g w) (a+b) := by
  unfold MeanTendsto at *
  simpa only [sampleMean, Finset.sum_add_distrib, add_div] using hf.add hg

private theorem modeZero (x : ℝ) : chebU 0 x = 1 := by simp [chebU]

private theorem modeOne (x : ℝ) : chebU 1 x = x := by
  simp [chebU]
  ring

private theorem modePair (k : ℕ) (x : ℝ) :
    x * chebU (k+1) x = chebU (k+2) x + chebU k x := by
  unfold chebU
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Polynomial.Chebyshev.U_add_two,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  ring


private theorem modeIntegrable (n k : ℕ) :
    Integrable (fun x => x^n * chebU k x) semicircle := by
  have hc : Continuous (chebU k) :=
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous.comp (continuous_id.div_const 2)
  exact semicircle_integrable_of_continuous ((continuous_pow n).mul hc)

private theorem powerStep (x g : ι → ℝ) (z : ℝ) (d : ℕ)
    (h : ∀ k ≤ d, MeanTendsto S (fun w => chebU k (x w) * g w) (if k = 0 then z else 0))
    (n k : ℕ) (hn : n+k ≤ d) :
    MeanTendsto S (fun w => x w ^ n * chebU k (x w) * g w)
      ((∫ t, t ^ n * chebU k t ∂semicircle) * z) := by
  induction n generalizing k with
  | zero =>
    rcases k with _|k
    · simpa [modeZero] using h 0 (by omega)
    · simpa [integral_chebU_semicircle _ (by omega : 1 ≤ k+1)] using h (k+1) (by omega)
  | succ n ih =>
    cases k with
    | zero =>
      simpa [modeOne, modeZero, pow_succ] using ih 1 (by omega)
    | succ k =>
      have hs := addMeans (ih (k+2) (by omega)) (ih k (by omega))
      have hid (t : ℝ) : t^(n+1) * chebU (k+1) t =
          t^n * chebU (k+2) t + t^n * chebU k t := by
        rw [pow_succ, mul_assoc, modePair, mul_add]
      simp_rw [hid]
      rw [integral_add (modeIntegrable _ _) (modeIntegrable _ _), add_mul]
      simpa only [add_mul] using hs

private theorem markedIntegrals (x y : ι → ℝ) (d : ℕ)
    (h : ∀ a b : ℕ, a+b ≤ d → MeanTendsto S (fun w => chebU a (x w) * chebU b (y w))
      (if a = 0 ∧ b = 0 then 1 else 0))
    (i j : ℕ) (hij : i+j ≤ d) :
    MeanTendsto S (fun w => x w ^ i * y w ^ j)
      ((∫ t, t ^ i ∂semicircle) * ∫ t, t ^ j ∂semicircle) := by
  have haux : ∀ a ≤ d-j, MeanTendsto S (fun w => chebU a (x w) * y w ^ j)
      (if a = 0 then ∫ t, t ^ j ∂semicircle else 0) := by
    intro a ha
    have hh : ∀ b ≤ j, MeanTendsto S (fun w => chebU b (y w) * chebU a (x w))
        (if b = 0 then (if a = 0 then 1 else 0) else 0) := by
      intro b hbj
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
        simpa [ha0, hb0, mul_comm] using h a b (by omega)
    have hv := powerStep y (fun w => chebU a (x w)) _ j hh j 0 (by omega)
    simpa [modeZero, mul_ite, mul_comm] using hv
  have hv := powerStep x (fun w => y w ^ j) _ (d-j) haux i 0 (by omega)
  simpa [modeZero] using hv

private theorem unitMean (hS : ∀ᶠ n in atTop, (S n).Nonempty) :
    MeanTendsto S (fun _ => 1) 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hS] with n hn
  have hc : ((S n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hn)
  simp [sampleMean, hc]

private theorem sumMeans {f : ℕ → ι → ℝ} {g : ℕ → ℝ} (s : Finset ℕ)
    (h : ∀ k ∈ s, MeanTendsto S (f k) (g k)) :
    MeanTendsto S (fun w => ∑ k ∈ s, f k w) (∑ k ∈ s, g k) := by
  unfold MeanTendsto sampleMean at *
  have hl := tendsto_finsetSum (f := fun k n => (∑ w ∈ S n, f k w) / ((S n).card : ℝ)) s h
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  rw [← Finset.sum_div, Finset.sum_comm]

private theorem scaleMean {f : ι → ℝ} {a : ℝ} (c : ℝ) (h : MeanTendsto S f a) :
    MeanTendsto S (fun w => c * f w) (c * a) := by
  unfold MeanTendsto sampleMean at *
  simpa only [← Finset.mul_sum, mul_div_assoc] using h.const_mul c

private theorem surfaceExpansion (i j : ℕ) (x y : ℝ) :
    a1 x y ^ i * a2 x y ^ j =
    ∑ k ∈ range (i+1), ∑ l ∈ range (j+1),
      ((i.choose k : ℝ) * (j.choose l : ℝ) * 2^(j-l)) * (x^(k+l) * y^(i-k+l)) := by
  unfold a1 a2
  rw [add_comm 2, add_pow, add_pow, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [pow_add, pow_add, mul_pow]
  ring

/-- On a split component all weighted moments follow from the triangular
range of marked moments, with the degree bound preserved exactly. -/
private theorem splitMoments (x y : ι → ℝ) (m : ℕ → ℝ) (d : ℕ)
    (h : ∀ a b : ℕ, a+b ≤ d → MeanTendsto S (fun w => x w ^ a * y w ^ b) (m a * m b))
    (i j : ℕ) (hij : i+2*j ≤ d) :
    MeanTendsto S (fun w => a1 (x w) (y w) ^ i * a2 (x w) (y w) ^ j)
      (∑ k ∈ range (i+1), ∑ l ∈ range (j+1),
        ((i.choose k : ℝ) * (j.choose l : ℝ) * 2^(j-l)) * (m (k+l) * m (i-k+l))) := by
  simp only [surfaceExpansion]
  refine sumMeans _ fun k hk => sumMeans _ fun l hl => ?_
  rw [mem_range] at hk hl
  exact scaleMean _ (h (k+l) (i-k+l) (by omega))

/-- On an exchanging component use the trace at the prime of squared norm. -/
private theorem inertMoments (z : ι → ℝ) (m : ℕ → ℝ) (d : ℕ)
    (h : ∀ a : ℕ, 2*a ≤ d → MeanTendsto S (fun w => z w ^ a) (m a))
    (i j : ℕ) (hij : i+2*j ≤ d) :
    MeanTendsto S (fun w => (0 : ℝ)^i * (-z w)^j) ((0 : ℝ)^i * (-1)^j * m j) := by
  have hp := scaleMean ((0 : ℝ)^i * (-1)^j) (h j (by omega))
  simpa only [neg_eq_neg_one_mul (z _), mul_pow, mul_assoc] using hp


private theorem splitIntegral (i j : ℕ) :
    (∫ p, a1 p.1 p.2 ^ i * a2 p.1 p.2 ^ j ∂(semicircle.prod semicircle)) =
      ∑ k ∈ range (i+1), ∑ l ∈ range (j+1),
        ((i.choose k : ℝ) * (j.choose l : ℝ) * 2^(j-l)) *
          ((∫ t, t^(k+l) ∂semicircle) * (∫ t, t^(i-k+l) ∂semicircle)) := by
  have hint (k l : ℕ) : Integrable (fun p : ℝ × ℝ =>
      ((i.choose k : ℝ) * (j.choose l : ℝ) * 2^(j-l)) * (p.1^(k+l) * p.2^(i-k+l)))
      (semicircle.prod semicircle) :=
    ((semicircle_integrable_pow (k+l)).mul_prod (semicircle_integrable_pow (i-k+l))).const_mul _
  simp_rw [surfaceExpansion]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hint k l))]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun l _ => hint k l)]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x^(k+l)) (fun y : ℝ => y^(i-k+l))]

public theorem thmG_split_moments_proved {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hU : ∀ m n : ℕ, 0 < m + n → m + n ≤ 8 →
      MeanTendsto S (fun v ↦ chebU m (x v) * chebU n (y v)) 0) :
    (∀ i j : ℕ, i + j ≤ 8 → MeanTendsto S (fun v ↦ x v ^ i * y v ^ j)
        ((∫ s, s ^ i ∂semicircle) * ∫ s, s ^ j ∂semicircle)) ∧
      ∀ i j : ℕ, i + 2 * j ≤ 8 →
        MeanTendsto S (fun v ↦ a1 (x v) (y v) ^ i * a2 (x v) (y v) ^ j)
          (∫ p, a1 p.1 p.2 ^ i * a2 p.1 p.2 ^ j ∂(semicircle.prod semicircle)) := by
  have hall : ∀ a b : ℕ, a+b ≤ 8 → MeanTendsto S (fun w => chebU a (x w) * chebU b (y w))
      (if a = 0 ∧ b = 0 then 1 else 0) := by
    intro a b hab
    split
    · next h =>
        obtain ⟨rfl,rfl⟩ := h
        simpa [modeZero] using unitMean hS
    · exact hU a b (by omega) hab
  have hmarked := markedIntegrals x y 8 hall
  refine ⟨hmarked, ?_⟩
  intro i j hij
  rw [splitIntegral]
  exact splitMoments x y (fun k => ∫ t, t ^ k ∂semicircle) 8 hmarked i j hij

public theorem thmG_exchanging_moments_proved {ι : Type*} (S : ℕ → Finset ι) (z : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hU : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → MeanTendsto S (fun v ↦ chebU m (z v)) 0) :
    ∀ i j : ℕ, i + 2 * j ≤ 8 →
      MeanTendsto S (fun v ↦ (0 : ℝ) ^ i * (-z v) ^ j) (∫ s, (0 : ℝ) ^ i * (-s) ^ j ∂semicircle) := by
  have hchar : ∀ k ≤ 4, MeanTendsto S (fun w => chebU k (z w) * 1) (if k = 0 then 1 else 0) := by
    intro k hk
    by_cases h : k = 0
    · simpa [h, modeZero] using unitMean hS
    · simpa [h] using hU k (by omega) hk
  have hz : ∀ k : ℕ, 2*k ≤ 8 → MeanTendsto S (fun w => z w ^ k) (∫ t, t^k ∂semicircle) := by
    intro k hk
    simpa [modeZero] using powerStep z (fun _ => 1) 1 4 hchar k 0 (by omega)
  intro i j hij
  have he : (fun s : ℝ => (0 : ℝ)^i * (-s)^j) = fun s => 0^i * (-1)^j * s^j := by
    funext s
    rw [neg_eq_neg_one_mul s, mul_pow, mul_assoc]
  rw [he, integral_const_mul]
  exact inertMoments z (fun k => ∫ t, t^k ∂semicircle) 8 hz i j hij

public theorem thmG_values_proved :
    ∫ p, a1 p.1 p.2 ^ 8 ∂(semicircle.prod semicircle) = 588 ∧
      ∫ p, a2 p.1 p.2 ^ 4 ∂(semicircle.prod semicircle) = 44 ∧
      ∫ s, (-s) ^ 4 ∂semicircle = 2 := by
  have hm0 : ∫ t, t ^ 0 ∂semicircle = 1 := by simp
  have hm1 : ∫ t, t ^ 1 ∂semicircle = 0 := semicircle_moment_odd 0
  have hm2 : ∫ t, t ^ 2 ∂semicircle = 1 := by
    simpa using semicircle_moment_even 1
  have hm3 : ∫ t, t ^ 3 ∂semicircle = 0 := semicircle_moment_odd 1
  have hm4 : ∫ t, t ^ 4 ∂semicircle = 2 := by
    simpa [catalan_two] using semicircle_moment_even 2
  have hm5 : ∫ t, t ^ 5 ∂semicircle = 0 := semicircle_moment_odd 2
  have hm6 : ∫ t, t ^ 6 ∂semicircle = 5 := by
    simpa [catalan_three] using semicircle_moment_even 3
  have hm7 : ∫ t, t ^ 7 ∂semicircle = 0 := semicircle_moment_odd 3
  have hm8 : ∫ t, t ^ 8 ∂semicircle = 14 := by
    have hc : catalan 4 = 14 := by rw [catalan_eq_centralBinom_div]; decide
    simpa [hc] using semicircle_moment_even 4
  have he : ∫ t, t ∂semicircle = 0 := by simpa using hm1
  have ht := splitIntegral 8 0
  have hb := splitIntegral 0 4
  norm_num [Finset.sum_range_succ, Nat.choose, hm0, he, hm2, hm3, hm4, hm5, hm6, hm7, hm8] at ht hb
  have hn (s : ℝ) : (-s)^4 = s^4 := by ring
  exact ⟨ht, hb, by simpa only [hn] using hm4⟩

end CST
