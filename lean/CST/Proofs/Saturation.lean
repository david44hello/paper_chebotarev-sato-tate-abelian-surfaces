-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CST.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integral-order saturation for the trivial line on a common field.
We combine the two transported relations in one square at each step.
No passage from logarithmic to natural means is needed here. -/

open Filter Topology
noncomputable section
namespace CST

/-- If two asymptotically orthogonal unit vectors have the same integral
correlation with a third unit vector, both correlations must vanish. -/
private theorem integralCorrelation {κ : Type*} (l : Filter κ) [l.NeBot]
    (E : κ → C(ℝ × ℝ, ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ᶠ n in l, Monotone (E n))
    (A B V : C(ℝ × ℝ, ℝ)) (d : ℤ)
    (ha : Tendsto (fun n => E n (A * A)) l (𝓝 1))
    (hb : Tendsto (fun n => E n (B * B)) l (𝓝 1))
    (hv : Tendsto (fun n => E n (V * V)) l (𝓝 1))
    (hab : Tendsto (fun n => E n (A * B)) l (𝓝 0))
    (hav : Tendsto (fun n => E n (A * V)) l (𝓝 (d : ℝ)))
    (hbv : Tendsto (fun n => E n (B * V)) l (𝓝 (d : ℝ))) : d = 0 := by
  have hp : (0 : C(ℝ × ℝ, ℝ)) ≤
      A*A + B*B + (2 : ℝ) • (A*B) + (4*(d : ℝ)^2) • (V*V) -
        (4*(d : ℝ)) • (A*V+B*V) := by
    refine ContinuousMap.le_def.mpr fun p => ?_
    simp only [ContinuousMap.zero_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    linarith only [sq_nonneg (A p+B p-2*(d : ℝ)*V p)]
  have hlim := (((ha.add hb).add (hab.const_mul 2)).add
    (hv.const_mul (4*(d : ℝ)^2))).sub ((hav.add hbv).const_mul (4*(d : ℝ)))
  have hn := ge_of_tendsto (b := (0:ℝ)) hlim (by
    filter_upwards [hpos] with n hm
    simpa only [map_zero, map_add, map_sub, map_smul, smul_eq_mul] using hm hp)
  by_contra hd
  have hsq : (1:ℤ) ≤ d^2 := by
    rcases lt_or_gt_of_ne hd with h | h
    · have : d ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ d := by omega
      nlinarith
  have hsq' : (1:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hsq
  linarith only [hn,hsq']

private theorem chZero (x : ℝ) : chebU 0 x = 1 := by simp [chebU]

private theorem chOne (x : ℝ) : chebU 1 x = x := by
  simp [chebU]
  ring

private theorem chStep (k : ℕ) (x : ℝ) :
    chebU (k+2) x = x * chebU (k+1) x - chebU k x := by
  unfold chebU
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Polynomial.Chebyshev.U_add_two,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  ring

private theorem chTwo (x : ℝ) : chebU 2 x = x^2-1 := by
  rw [show chebU 2 x = _ from chStep 0 x]
  norm_num only [Nat.reduceAdd, chOne, chZero]
  ring

private theorem chThree (x : ℝ) : chebU 3 x = x^3-2*x := by
  rw [show chebU 3 x = _ from chStep 1 x]
  norm_num only [Nat.reduceAdd, chTwo, chOne]
  ring

private theorem chFour (x : ℝ) : chebU 4 x = x^4-3*x^2+1 := by
  rw [show chebU 4 x = _ from chStep 2 x]
  norm_num only [Nat.reduceAdd, chThree, chTwo]
  ring

private theorem chFive (x : ℝ) : chebU 5 x = x^5-4*x^3+3*x := by
  rw [show chebU 5 x = _ from chStep 3 x]
  norm_num only [Nat.reduceAdd, chFour, chThree]
  ring

private theorem chSix (x : ℝ) : chebU 6 x = x^6-5*x^4+6*x^2-1 := by
  rw [show chebU 6 x = _ from chStep 4 x]
  norm_num only [Nat.reduceAdd, chFive, chFour]
  ring

private theorem chSeven (x : ℝ) : chebU 7 x = x^7-6*x^5+10*x^3-4*x := by
  rw [show chebU 7 x = _ from chStep 5 x]
  norm_num only [Nat.reduceAdd, chSix, chFive]
  ring

private theorem chEight (x : ℝ) : chebU 8 x = x^8-7*x^6+15*x^4-10*x^2+1 := by
  rw [show chebU 8 x = _ from chStep 6 x]
  norm_num only [Nat.reduceAdd, chSeven, chSix]
  ring

/-- Untwisted saturation for the two exceptional pairs and their reversals.
The mean of the constant character tends to one. The weights need not
be normalized separately at each parameter. -/
public theorem sec11_6_saturation_proved {κ : Type*} (l : Filter κ) [l.NeBot]
    (E : κ → C(ℝ × ℝ, ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ᶠ n in l, Monotone (E n))
    (e : ℕ → ℕ → C(ℝ × ℝ, ℝ))
    (he : ∀ i j (p : ℝ × ℝ), e i j p = chebU i p.1 * chebU j p.2)
    (hlow : ∀ i j : ℕ, i + j ≤ 7 ∨ (i ≤ 4 ∧ j ≤ 4) ∨ (i = 8 ∧ j = 0) ∨ (i = 0 ∧ j = 8) →
      Tendsto (fun n => E n (e i j)) l (𝓝 (if i = 0 ∧ j = 0 then 1 else 0)))
    (d r : ℤ)
    (h62 : Tendsto (fun n => E n (e 6 2)) l (𝓝 (d : ℝ)))
    (h26 : Tendsto (fun n => E n (e 2 6)) l (𝓝 (d : ℝ)))
    (h53 : Tendsto (fun n => E n (e 5 3)) l (𝓝 (r : ℝ)))
    (h35 : Tendsto (fun n => E n (e 3 5)) l (𝓝 (r : ℝ))) :
    d = 0 ∧ r = 0 := by
  have h00 : Tendsto (fun n => E n (e 0 0)) l (𝓝 1) := by
    simpa using hlow 0 0 (by decide)
  have h02 : Tendsto (fun n => E n (e 0 2)) l (𝓝 0) := by
    simpa using hlow 0 2 (by decide)
  have h04 : Tendsto (fun n => E n (e 0 4)) l (𝓝 0) := by
    simpa using hlow 0 4 (by decide)
  have h06 : Tendsto (fun n => E n (e 0 6)) l (𝓝 0) := by
    simpa using hlow 0 6 (by decide)
  have h08 : Tendsto (fun n => E n (e 0 8)) l (𝓝 0) := by
    simpa using hlow 0 8 (by decide)
  have h11 : Tendsto (fun n => E n (e 1 1)) l (𝓝 0) := by
    simpa using hlow 1 1 (by decide)
  have h13 : Tendsto (fun n => E n (e 1 3)) l (𝓝 0) := by
    simpa using hlow 1 3 (by decide)
  have h15 : Tendsto (fun n => E n (e 1 5)) l (𝓝 0) := by
    simpa using hlow 1 5 (by decide)
  have h20 : Tendsto (fun n => E n (e 2 0)) l (𝓝 0) := by
    simpa using hlow 2 0 (by decide)
  have h22 : Tendsto (fun n => E n (e 2 2)) l (𝓝 0) := by
    simpa using hlow 2 2 (by decide)
  have h24 : Tendsto (fun n => E n (e 2 4)) l (𝓝 0) := by
    simpa using hlow 2 4 (by decide)
  have h31 : Tendsto (fun n => E n (e 3 1)) l (𝓝 0) := by
    simpa using hlow 3 1 (by decide)
  have h33 : Tendsto (fun n => E n (e 3 3)) l (𝓝 0) := by
    simpa using hlow 3 3 (by decide)
  have h40 : Tendsto (fun n => E n (e 4 0)) l (𝓝 0) := by
    simpa using hlow 4 0 (by decide)
  have h42 : Tendsto (fun n => E n (e 4 2)) l (𝓝 0) := by
    simpa using hlow 4 2 (by decide)
  have h44 : Tendsto (fun n => E n (e 4 4)) l (𝓝 0) := by
    simpa using hlow 4 4 (by decide)
  have h51 : Tendsto (fun n => E n (e 5 1)) l (𝓝 0) := by
    simpa using hlow 5 1 (by decide)
  have h60 : Tendsto (fun n => E n (e 6 0)) l (𝓝 0) := by
    simpa using hlow 6 0 (by decide)
  have h80 : Tendsto (fun n => E n (e 8 0)) l (𝓝 0) := by
    simpa using hlow 8 0 (by decide)
  -- The four-by-four box and the axes give the first orthogonal pair.
  have h22_22 : Tendsto (fun n => E n (e 2 2 * e 2 2)) l (𝓝 1) := by
    have hid : e 2 2 * e 2 2 = e 4 4 + e 4 2 + e 4 0 + e 2 4 + e 2 2 + e 2 0 + e 0 4 + e 0 2 + e 0 0 := by
      ext p
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, he, chZero, chTwo, chFour]
      ring
    simp only [hid, map_add]
    simpa only [zero_add, add_zero] using (((((((h44.add h42).add h40).add h24).add h22).add h20).add h04).add h02).add h00
  have h40_40 : Tendsto (fun n => E n (e 4 0 * e 4 0)) l (𝓝 1) := by
    have hid : e 4 0 * e 4 0 = e 8 0 + e 6 0 + e 4 0 + e 2 0 + e 0 0 := by
      ext p
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, he, chZero, chTwo, chFour, chSix, chEight]
      ring
    simp only [hid, map_add]
    simpa only [zero_add, add_zero] using (((h80.add h60).add h40).add h20).add h00
  have h04_04 : Tendsto (fun n => E n (e 0 4 * e 0 4)) l (𝓝 1) := by
    have hid : e 0 4 * e 0 4 = e 0 8 + e 0 6 + e 0 4 + e 0 2 + e 0 0 := by
      ext p
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, he, chZero, chTwo, chFour, chSix, chEight]
      ring
    simp only [hid, map_add]
    simpa only [zero_add, add_zero] using (((h08.add h06).add h04).add h02).add h00
  have h40_04 : Tendsto (fun n => E n (e 4 0 * e 0 4)) l (𝓝 0) := by
    have hid : e 4 0 * e 0 4 = e 4 4 := by
      ext p
      simp only [ContinuousMap.mul_apply, he, chZero, chFour]
      ring
    simp only [hid]
    exact h44
  have h40_22 : Tendsto (fun n => E n (e 4 0 * e 2 2)) l (𝓝 (d : ℝ)) := by
    have hid : e 4 0 * e 2 2 = e 6 2 + e 4 2 + e 2 2 := by
      ext p
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, he, chZero, chTwo, chFour, chSix]
      ring
    simp only [hid, map_add]
    simpa only [zero_add, add_zero] using (h62.add h42).add h22
  have h04_22 : Tendsto (fun n => E n (e 0 4 * e 2 2)) l (𝓝 (d : ℝ)) := by
    have hid : e 0 4 * e 2 2 = e 2 6 + e 2 4 + e 2 2 := by
      ext p
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, he, chZero, chTwo, chFour, chSix]
      ring
    simp only [hid, map_add]
    simpa only [zero_add, add_zero] using (h26.add h24).add h22
  have hd := integralCorrelation l E hpos (e 4 0) (e 0 4) (e 2 2) d
    h40_40 h04_04 h22_22 h40_04 h40_22 h04_22
  have hz62 : Tendsto (fun n => E n (e 6 2)) l (𝓝 0) := by simpa [hd] using h62
  have hz26 : Tendsto (fun n => E n (e 2 6)) l (𝓝 0) := by simpa [hd] using h26
  -- Both new squared norms now have limit one. Neither needs the (7,1) modes.
  have h31_31 : Tendsto (fun n => E n (e 3 1 * e 3 1)) l (𝓝 1) := by
    have hid : e 3 1 * e 3 1 = e 6 2 + e 6 0 + e 4 2 + e 4 0 + e 2 2 + e 2 0 + e 0 2 + e 0 0 := by
      ext p
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, he, chZero, chOne, chTwo, chThree, chFour, chSix]
      ring
    simp only [hid, map_add]
    simpa only [zero_add, add_zero] using ((((((hz62.add h60).add h42).add h40).add h22).add h20).add h02).add h00
  have h13_13 : Tendsto (fun n => E n (e 1 3 * e 1 3)) l (𝓝 1) := by
    have hid : e 1 3 * e 1 3 = e 2 6 + e 2 4 + e 2 2 + e 2 0 + e 0 6 + e 0 4 + e 0 2 + e 0 0 := by
      ext p
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, he, chZero, chOne, chTwo, chThree, chFour, chSix]
      ring
    simp only [hid, map_add]
    simpa only [zero_add, add_zero] using ((((((hz26.add h24).add h22).add h20).add h06).add h04).add h02).add h00
  have h31_13 : Tendsto (fun n => E n (e 3 1 * e 1 3)) l (𝓝 0) := by
    have hid : e 3 1 * e 1 3 = e 4 4 + e 4 2 + e 2 4 + e 2 2 := by
      ext p
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, he, chOne, chTwo, chThree, chFour]
      ring
    simp only [hid, map_add]
    simpa only [zero_add, add_zero] using ((h44.add h42).add h24).add h22
  have h31_22 : Tendsto (fun n => E n (e 3 1 * e 2 2)) l (𝓝 (r : ℝ)) := by
    have hid : e 3 1 * e 2 2 = e 5 3 + e 5 1 + e 3 3 + e 3 1 + e 1 3 + e 1 1 := by
      ext p
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, he, chOne, chTwo, chThree, chFive]
      ring
    simp only [hid, map_add]
    simpa only [zero_add, add_zero] using ((((h53.add h51).add h33).add h31).add h13).add h11
  have h13_22 : Tendsto (fun n => E n (e 1 3 * e 2 2)) l (𝓝 (r : ℝ)) := by
    have hid : e 1 3 * e 2 2 = e 3 5 + e 3 3 + e 3 1 + e 1 5 + e 1 3 + e 1 1 := by
      ext p
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, he, chOne, chTwo, chThree, chFive]
      ring
    simp only [hid, map_add]
    simpa only [zero_add, add_zero] using ((((h35.add h33).add h31).add h15).add h13).add h11
  exact ⟨hd, integralCorrelation l E hpos (e 3 1) (e 1 3) (e 2 2) r
    h31_31 h13_13 h22_22 h31_13 h31_22 h13_22⟩

end CST
