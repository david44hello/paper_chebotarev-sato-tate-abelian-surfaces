-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CST.Defs
import CST.Proofs.Covariance
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A quadratic minorant for the two trace signs. The square used below
is the square in the centered Cauchy inequality at its extremal mean.
It works before taking limits, even when the sign frequencies oscillate. -/

open Filter Topology
noncomputable section
namespace CST

private theorem traceMinorant (a r x b : ℝ)
    (hr : 0 ≤ r) (hd : 0 ≤ 6*r - 2*a) (hx : |x| ≤ 4) (hb : 2*|x| ≤ 3+b) :
    (4*r-1)*x^2 - r^2*b^2 - a^2 - (2*r*a)*b + (6*r-2*a)*x ≤
      (6*r-2*a)*8*(if 0 < x then 1 else 0) := by
  have he : |x| + x ≤ 8*(if 0 < x then 1 else 0) := by
    split
    · linarith [le_abs_self x]
    · rename_i h
      rw [abs_of_nonpos (le_of_not_gt h)]
      linarith
  have hk := mul_le_mul_of_nonneg_left hb (mul_nonneg hr (abs_nonneg x))
  have hs := sq_nonneg (r*b - (|x|-a))
  have ht := mul_le_mul_of_nonneg_left he hd
  have heq : r * |x|^2 = r * x^2 := by rw [sq_abs]
  linarith only [ht, hk, hs, heq, sq_abs x]

private theorem traceAverage {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (mono : Monotone E) (unit : E 1 = 1) (t b : Ω → ℝ)
    (ht : ∀ w, |t w| ≤ 4) (hb : ∀ w, 2*|t w| ≤ 3+b w)
    (a r : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ 6*r - 2*a) :
    (4*r-1)*E (fun w => t w ^ 2) - r^2*E (fun w => b w ^ 2) - a^2 -
      (2*r*a)*E b + (6*r-2*a)*E t ≤
        (6*r-2*a)*8*E (fun w => if 0 < t w then 1 else 0) := by
  have h : (4*r-1) • (fun w => t w ^ 2) - r^2 • (fun w => b w ^ 2) -
      a^2 • (1 : Ω → ℝ) - (2*r*a) • b + (6*r-2*a) • t ≤
      ((6*r-2*a)*8) • (fun w => if 0 < t w then (1 : ℝ) else 0) := by
    intro w
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] using traceMinorant a r (t w) (b w) hr hd (ht w) (hb w)
  simpa only [map_add, map_sub, map_smul, smul_eq_mul, unit, mul_one] using mono h

private theorem positiveDensity {Ω ι : Type*} (l : Filter ι) [l.NeBot]
    (E : ι → (Ω → ℝ) →ₗ[ℝ] ℝ)
    (mono : ∀ᶠ n in l, Monotone (E n)) (unit : ∀ᶠ n in l, E n 1 = 1)
    (t b : Ω → ℝ) (ht : ∀ w, |t w| ≤ 4) (hb : ∀ w, 2*|t w| ≤ 3+b w)
    (mt : Tendsto (fun n => E n t) l (𝓝 0)) (mb : Tendsto (fun n => E n b) l (𝓝 0))
    (vt : Tendsto (fun n => E n (fun w => t w ^ 2)) l (𝓝 1))
    (vb : Tendsto (fun n => E n (fun w => b w ^ 2)) l (𝓝 1)) :
    (6 - Real.sqrt 6)/80 ≤ liminf (fun n => E n (fun w => if 0 < t w then 1 else 0)) l := by
  let a := (6 - Real.sqrt 6)/10
  let r := 2 - 3*a
  have hr : 0 < r := by unfold r a; linarith [Real.sqrt_nonneg 6]
  have hd : 0 < 6*r-2*a := by unfold r a; linarith [Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 6)]
  have hlim := ((((vt.const_mul (4*r-1)).sub (vb.const_mul (r^2))).sub
    (tendsto_const_nhds (x := a^2))).sub (mb.const_mul (2*r*a))).add (mt.const_mul (6*r-2*a))
  have hval : (4*r-1)*1-r^2*1-a^2-2*r*a*0+(6*r-2*a)*0 =
      (6*r-2*a)*8*((6-Real.sqrt 6)/80) := by
    unfold r a
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  rw [hval] at hlim
  have hu : ∀ᶠ n in l, E n (fun w => if 0 < t w then 1 else 0) ≤ 1 := by
    filter_upwards [mono, unit] with n hm hn
    apply le_trans _ hn.le
    apply hm
    intro w
    simp only [Pi.one_apply]
    split <;> norm_num
  apply le_of_forall_lt
  intro z hz
  obtain ⟨c, hzc, hc⟩ := exists_between hz
  refine hzc.trans_le ?_
  apply le_liminf_of_le (IsCoboundedUnder.of_frequently_le hu.frequently)
  have hp := mul_pos hd (by norm_num : (0:ℝ) < 8)
  filter_upwards [mono, unit, hlim.eventually_const_lt (mul_lt_mul_of_pos_left hc hp)]
    with n hm hn hlo
  exact le_of_mul_le_mul_left (hlo.le.trans (traceAverage (E n) hm hn t b ht hb a r
    hr.le hd.le)) hp

/-- Both signs of the trace, in any averaging scheme with the four
specified moments. No limit for either sign frequency is assumed. -/
private theorem traceSigns {Ω ι : Type*} (l : Filter ι) [l.NeBot]
    (E : ι → (Ω → ℝ) →ₗ[ℝ] ℝ)
    (mono : ∀ᶠ n in l, Monotone (E n)) (unit : ∀ᶠ n in l, E n 1 = 1)
    (t b : Ω → ℝ) (ht : ∀ w, |t w| ≤ 4) (hb : ∀ w, 2*|t w| ≤ 3+b w)
    (mt : Tendsto (fun n => E n t) l (𝓝 0)) (mb : Tendsto (fun n => E n b) l (𝓝 0))
    (vt : Tendsto (fun n => E n (fun w => t w ^ 2)) l (𝓝 1))
    (vb : Tendsto (fun n => E n (fun w => b w ^ 2)) l (𝓝 1)) :
    (6 - Real.sqrt 6)/80 ≤ liminf (fun n => E n (fun w => if 0 < t w then 1 else 0)) l ∧
    (6 - Real.sqrt 6)/80 ≤ liminf (fun n => E n (fun w => if t w < 0 then 1 else 0)) l := by
  refine ⟨positiveDensity l E mono unit t b ht hb mt mb vt vb, ?_⟩
  have mt' : Tendsto (fun n => E n (-t)) l (𝓝 0) := by simpa using mt.neg
  have vt' : Tendsto (fun n => E n (fun w => (-t) w ^ 2)) l (𝓝 1) := by simpa using vt
  simpa using positiveDensity l E mono unit (-t) b (by simpa using ht) (by simpa using hb)
    mt' mb vt' vb

/-- Support inequalities from two symplectic torus coordinates. -/
private theorem traceSupport (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |x+y| ≤ 4 ∧ 2*|x+y| ≤ 3+(1+x*y) := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← abs_mul, abs_le]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 2+x by linarith) (show 0 ≤ 2+y by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx₂) (sub_nonneg.mpr hy₂)]

variable {ι : Type*}

private def sampleLin (S : Finset ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := sampleMean S
  map_add' f g := by simp [sampleMean, Finset.sum_add_distrib, add_div]
  map_smul' r f := by simp [sampleMean, ← Finset.mul_sum, mul_div_assoc]

private theorem sampleMono (S : Finset ι) : Monotone (sampleLin S) := by
  intro f g h
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i))
    (Nat.cast_nonneg _)

private theorem densityOfLiminf (S : ℕ → Finset ι) (P : Set ι) [DecidablePred (· ∈ P)]
    (c : ℝ) (h : c ≤ liminf (fun n => sampleLin (S n) (fun w => if w ∈ P then 1 else 0)) atTop) :
    HasLowerDensityAtLeast S P c := by
  intro ε hε
  have hu : IsBoundedUnder (· ≥ ·) atTop
      (fun n => sampleLin (S n) (fun w => if w ∈ P then 1 else 0)) := by
    refine ⟨0, eventually_map.mpr (Eventually.of_forall fun n => ?_)⟩
    change 0 ≤ sampleLin (S n) _
    rw [← map_zero (sampleLin (S n))]
    apply sampleMono
    intro w
    simp only [Pi.zero_apply]
    split <;> norm_num
  have hev := eventually_lt_of_lt_liminf ((sub_lt_self c hε).trans_le h) hu
  filter_upwards [hev] with n hn
  have hfun : P.indicator (fun _ => (1 : ℝ)) = (fun w => if w ∈ P then 1 else 0) := by
    funext w
    by_cases hw : w ∈ P <;> simp [hw]
  rw [sampleProportion, hfun]
  exact hn.le

/-- Apply the two quadratic bounds to actual finite samples along a sequence. -/
private theorem sampleTraceSigns (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (hx : ∀ w, |x w| ≤ 2) (hy : ∀ w, |y w| ≤ 2)
    (mt : MeanTendsto S (fun w => a1 (x w) (y w)) 0)
    (mb : MeanTendsto S (fun w => a2 (x w) (y w) - 1) 0)
    (vt : MeanTendsto S (fun w => a1 (x w) (y w) ^ 2) 1)
    (vb : MeanTendsto S (fun w => (a2 (x w) (y w) - 1) ^ 2) 1) :
    HasLowerDensityAtLeast S {w | 0 < a1 (x w) (y w)} ((6 - Real.sqrt 6)/80) ∧
    HasLowerDensityAtLeast S {w | a1 (x w) (y w) < 0} ((6 - Real.sqrt 6)/80) := by
  have hunit : ∀ᶠ n in atTop, sampleLin (S n) 1 = 1 := by
    filter_upwards [hne] with n hn
    have hc : ((S n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hn)
    change sampleMean (S n) 1 = 1
    simp [sampleMean, hc]
  have hs := traceSigns atTop (fun n => sampleLin (S n))
    (Eventually.of_forall (fun n => sampleMono (S n))) hunit
    (fun w => a1 (x w) (y w)) (fun w => a2 (x w) (y w) - 1)
    (fun w => (traceSupport _ _ (hx w) (hy w)).1)
    (fun w => by unfold a1 a2; linarith [(traceSupport _ _ (hx w) (hy w)).2])
    mt mb vt vb
  exact ⟨densityOfLiminf _ _ _ hs.1, densityOfLiminf _ _ _ hs.2⟩


public theorem sec10_4_support_proved (x y : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    |a1 x y| ≤ 4 ∧ 2 * |a1 x y| ≤ 3 + (a2 x y - 1) := by
  have hs := traceSupport x y (abs_le.mpr hx) (abs_le.mpr hy)
  refine ⟨hs.1, ?_⟩
  unfold a1 a2
  linarith [hs.2]

public theorem sec10_4_root_bound_proved (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1)
    (h : 2 ≤ 3 * m + Real.sqrt (1 - m ^ 2)) : (6 - Real.sqrt 6) / 10 ≤ m := by
  have hm : 0 ≤ 1 - m ^ 2 := by nlinarith
  have hr := Real.sq_sqrt hm
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have hp := Real.sqrt_nonneg 6
  by_contra! hlt
  have hl : Real.sqrt 6 < 6 - 10*m := by linarith
  have hq : 2 - 3*m ≤ Real.sqrt (1-m^2) := by linarith
  have he := pow_le_pow_left₀ (show 0 ≤ 2-3*m by linarith) hq 2
  nlinarith [sq_lt_sq' (by linarith : -(6 - 10*m) < Real.sqrt 6) hl]

public theorem thmF_sign_density_proved {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (h1 : MeanTendsto S (fun v ↦ x v + y v) 0)
    (h2 : MeanTendsto S (fun v ↦ x v * y v) (-1))
    (h3 : MeanTendsto S (fun v ↦ x v ^ 2 + y v ^ 2) 3)
    (h5 : MeanTendsto S (fun v ↦ x v ^ 2 * y v ^ 2) 2) :
    HasLowerDensityAtLeast S {v | 0 < a1 (x v) (y v)} ((6 - Real.sqrt 6) / 80) ∧
      HasLowerDensityAtLeast S {v | a1 (x v) (y v) < 0} ((6 - Real.sqrt 6) / 80) := by
  obtain ⟨mt,mb,vt,vb⟩ := marginalMoments S x y h1 h2 h3 h5
  exact sampleTraceSigns S x y (eventualSample h2)
    (fun w => abs_le.mpr (hx w)) (fun w => abs_le.mpr (hy w)) mt mb vt vb

/-! The general threshold bound, including sequences with empty samples. -/

private theorem thresholdPoint (a b t x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hx : x ∈ Set.Icc (-a) b) :
    x ^ 2 + a * x ≤ (a+b) * (t + (b-t)*(if t < x then 1 else 0)) := by
  obtain ⟨hlo,hhi⟩ := hx
  split
  · nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ b+a+x by linarith)]
  · rename_i h
    rcases le_total x 0 with hn|hp
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ x+a by linarith),
        mul_nonneg (show 0 ≤ a+b by linarith) ht]
    · nlinarith [mul_nonneg hp (sub_nonneg.mpr hhi),
        mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ a+b by linarith)]

private theorem thresholdMean (T : Finset ι) (f : ι → ℝ) (a b t : ℝ) (ha : 0 < a)
    (hb : 0 < b) (ht : 0 ≤ t) (hf : ∀ v, f v ∈ Set.Icc (-a) b) :
    sampleMean T (fun w => f w ^ 2) + a * sampleMean T f ≤
      (a+b) * (t + (b-t)*sampleProportion T {w | t < f w}) := by
  let χ := ({w | t < f w} : Set ι).indicator (fun _ => (1 : ℝ))
  have hu : sampleLin T 1 ≤ 1 := by
    change sampleMean T 1 ≤ 1
    by_cases h : T.Nonempty
    · have hc : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr h)
      simp [sampleMean,hc]
    · simp [sampleMean, Finset.not_nonempty_iff_eq_empty.mp h]
  have hp : (fun w => f w ^ 2) + a • f ≤ (a+b) • (t • (1 : ι → ℝ) + (b-t) • χ) := by
    intro w
    have he : χ w = if t < f w then 1 else 0 := by
      by_cases h : t < f w <;> simp [χ,h]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, he]
      using thresholdPoint a b t (f w) ha hb ht (hf w)
  have h := sampleMono T hp
  simp only [map_add, map_smul, smul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (add_nonneg ha.le hb.le))
  exact mul_le_of_le_one_right ht hu

private theorem thresholdPlus (S : ℕ → Finset ι) (f : ι → ℝ) (a b σ2 t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (htb : t < b)
    (hf : ∀ v, f v ∈ Set.Icc (-a) b)
    (hmean : MeanTendsto S f 0) (hvar : MeanTendsto S (fun v ↦ f v ^ 2) σ2) :
    HasLowerDensityAtLeast S {v | t < f v} (max (σ2 / (a + b) - t) 0 / (b - t)) := by
  intro ε hε
  have hab : 0 < a+b := add_pos ha hb
  have hbt := sub_pos.mpr htb
  rcases le_total (σ2 / (a+b) - t) 0 with hn|hp
  · rw [max_eq_right hn, zero_div]
    apply Eventually.of_forall
    intro n
    refine (sub_nonpos.mpr hε.le).trans ?_
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [max_eq_left hp]
  unfold MeanTendsto at hmean hvar
  have hlim := ((((hvar.add (hmean.const_mul a)).div_const (a+b)).sub
    (tendsto_const_nhds (x := t))).div_const (b-t))
  rw [mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually_const_lt (sub_lt_self _ hε)] with n hn
  refine hn.le.trans ((div_le_iff₀ hbt).mpr ?_)
  rw [sub_le_iff_le_add, div_le_iff₀ hab, mul_comm _ (a+b), add_comm _ t, mul_comm _ (b-t)]
  exact thresholdMean (S n) f a b t ha hb ht hf

public theorem sec10_2_sign_bound_proved {ι : Type*} (S : ℕ → Finset ι) (f : ι → ℝ) (a b σ2 t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hta : t < a) (htb : t < b)
    (hf : ∀ v, f v ∈ Set.Icc (-a) b)
    (hmean : MeanTendsto S f 0) (hvar : MeanTendsto S (fun v ↦ f v ^ 2) σ2) :
    HasLowerDensityAtLeast S {v | t < f v} (max (σ2 / (a + b) - t) 0 / (b - t)) ∧
      HasLowerDensityAtLeast S {v | f v < -t} (max (σ2 / (a + b) - t) 0 / (a - t)) := by
  refine ⟨thresholdPlus S f a b σ2 t ha hb ht htb hf hmean hvar, ?_⟩
  have hf' : ∀ v, -f v ∈ Set.Icc (-b) a := by
    intro v
    exact ⟨neg_le_neg (hf v).2, by linarith [(hf v).1]⟩
  have hm : MeanTendsto S (fun v => -f v) 0 := by
    unfold MeanTendsto sampleMean at *
    simpa [Finset.sum_neg_distrib, neg_div] using hmean.neg
  have hv : MeanTendsto S (fun v => (-f v)^2) σ2 := by simpa using hvar
  have hs : {v | t < -f v} = {v | f v < -t} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hi <;> linarith
  have hn := thresholdPlus S _ b a σ2 t hb ha ht hta hf' hm hv
  rwa [add_comm b a, hs] at hn

public theorem sec10_2_sign_densities_proved {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (h1 : MeanTendsto S (fun v ↦ x v + y v) 0)
    (h2 : MeanTendsto S (fun v ↦ x v * y v) (-1))
    (h3 : MeanTendsto S (fun v ↦ x v ^ 2 + y v ^ 2) 3)
    (h5 : MeanTendsto S (fun v ↦ x v ^ 2 * y v ^ 2) 2) :
    HasLowerDensityAtLeast S {v | 0 < a1 (x v) (y v)} (1 / 32) ∧
      HasLowerDensityAtLeast S {v | a1 (x v) (y v) < 0} (1 / 32) ∧
      HasLowerDensityAtLeast S {v | 0 < a2 (x v) (y v) - 1} (1 / 40) ∧
      HasLowerDensityAtLeast S {v | a2 (x v) (y v) - 1 < 0} (1 / 24) := by
  obtain ⟨mt,mb,vt,vb⟩ := marginalMoments S x y h1 h2 h3 h5
  have ht : ∀ v, a1 (x v) (y v) ∈ Set.Icc (-4) 4 := fun v =>
    abs_le.mp (sec10_4_support_proved _ _ (hx v) (hy v)).1
  have hb : ∀ v, a2 (x v) (y v) - 1 ∈ Set.Icc (-3) 5 := by
    intro v
    have hxy := mul_le_mul (abs_le.mpr (hx v)) (abs_le.mpr (hy v)) (abs_nonneg _)
      (by norm_num)
    rw [← abs_mul, abs_le] at hxy
    unfold a2
    constructor <;> linarith [hxy.1, hxy.2]
  have htr := sec10_2_sign_bound_proved S _ 4 4 1 0 (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) ht mt vt
  have hmid := sec10_2_sign_bound_proved S _ 3 5 1 0 (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) hb mb vb
  norm_num at htr hmid ⊢
  exact ⟨htr.1,htr.2,hmid⟩

end CST
