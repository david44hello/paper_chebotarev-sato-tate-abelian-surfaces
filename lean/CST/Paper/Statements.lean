-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CST.Defs
public import CST.Proofs.Semicircle
public import CST.Proofs.Laws
public import CST.Proofs.Covariance
public import CST.Proofs.Trace
public import CST.Proofs.Mixed
public import CST.Proofs.Dihedral
public import CST.Proofs.Saturation
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Statements

One theorem per formalized claim of the paper *Chebotarev–Sato–Tate laws and moments for
abelian surfaces in towers of number fields*. Each docstring names the claim of the paper.

Prime samples. A claim about primes is stated for an arbitrary sequence of finite samples
`S n` (the good primes of norm at most `X_n` in a fixed relative class, `X_n → ∞`) and the
observations at each prime: the torus coordinates `x, y ∈ [-2, 2]` of the normalized Frobenius
class of a generic surface (Theorem F), the two marked split traces `x, y` (Theorems B and G),
or the return trace `z` at inert primes (Theorems B and G).

Analytic input. The paper obtains limits of prime means from the analytic properties of
automorphic `L`-functions (§2.7(d), §10.2, §11; potential modularity [BCGP], Theorem I). The
arithmetic proofs establishing the prime-mean limits are outside this formalization: these
limits enter as explicit hypotheses, each named in its docstring. The following statements
prove specified consequences of those limits.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace CST

/-! ## Theorem B: the semicircle law -/

/-- Theorem B: `μ(dx) = √(4 - x²) dx / (2π)` on `[-2, 2]` is a probability measure. -/
theorem thmB_semicircle_probability : IsProbabilityMeasure semicircle :=
  thmB_semicircle_probability_proved

/-- Theorem B (the law `μ`): its even moments are the Catalan numbers and its odd moments
vanish. -/
theorem thmB_semicircle_moments (j : ℕ) :
    ∫ x, x ^ (2 * j) ∂semicircle = (catalan j : ℝ) ∧ ∫ x, x ^ (2 * j + 1) ∂semicircle = 0 :=
  thmB_semicircle_moments_proved j

/-- Theorem B, ordered (split) primes: "the marked split traces are independent with law `μ`".
Analytic input: for every `(m, n) ≠ (0, 0)` the prime mean of `U_m(x/2) U_n(y/2)` tends to
zero (the standard and Rankin products of the two planes, §§2–4). -/
theorem thmB_split_law {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ m n : ℕ, (m, n) ≠ (0, 0) →
      MeanTendsto S (fun v ↦ chebU m (x v) * chebU n (y v)) 0)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    MeanTendsto S (fun v ↦ f (x v, y v)) (∫ p, f p ∂(semicircle.prod semicircle)) :=
  thmB_split_law_proved S x y hS hx hy hU f hf

/-- Theorem B, inert (exchanging) primes: "`z` has this same signed law". Analytic input: for
every `m ≥ 1` the prime mean of `U_m(z/2)` tends to zero (the two Asai signs, §3). -/
theorem thmB_inert_law {ι : Type*} (S : ℕ → Finset ι) (z : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hz : ∀ v, z v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ m : ℕ, 1 ≤ m → MeanTendsto S (fun v ↦ chebU m (z v)) 0)
    (g : ℝ → ℝ) (hg : Continuous g) :
    MeanTendsto S (fun v ↦ g (z v)) (∫ s, g s ∂semicircle) :=
  thmB_inert_law_proved S z hS hz hU g hg

/-- Theorem B, geometrically isogenous case: the inert trace has the law of `η(v)(x² - 2)` with
`x` distributed by `μ`; its second moment is two, not the semicircle's one. -/
theorem thmB_isogenous_second_moment : ∫ x, (x ^ 2 - 2) ^ 2 ∂semicircle = 2 :=
  thmB_isogenous_second_moment_proved

/-! ## Theorem F: moments of a generic surface -/

/-- §10.2(c), (10.5) and Theorem F: "the five identities give `E(s+t) = 0`, `E(st) = -1`,
`E(s²+t²) = 3`, `E(st(s+t)) = 0` and `E(s²t²) = 2`. Thus `s+t` and `1+st` are centered, have
second moment one and have mixed moment zero": `(a₁, a₂ - 1)` has mean zero and covariance
matrix the identity. Analytic input: the five identities, as limits of prime means in the
class (§10.2 Theorem with the Wiener–Ikehara argument of §2.7(d)). -/
theorem thmF_identity_covariance {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (h1 : MeanTendsto S (fun v ↦ x v + y v) 0)
    (h2 : MeanTendsto S (fun v ↦ x v * y v) (-1))
    (h3 : MeanTendsto S (fun v ↦ x v ^ 2 + y v ^ 2) 3)
    (h4 : MeanTendsto S (fun v ↦ x v * y v * (x v + y v)) 0)
    (h5 : MeanTendsto S (fun v ↦ x v ^ 2 * y v ^ 2) 2) :
    MeanTendsto S (fun v ↦ a1 (x v) (y v)) 0 ∧
      MeanTendsto S (fun v ↦ a2 (x v) (y v) - 1) 0 ∧
      MeanTendsto S (fun v ↦ a1 (x v) (y v) ^ 2) 1 ∧
      MeanTendsto S (fun v ↦ (a2 (x v) (y v) - 1) ^ 2) 1 ∧
      MeanTendsto S (fun v ↦ a1 (x v) (y v) * (a2 (x v) (y v) - 1)) 0 :=
  thmF_identity_covariance_proved S x y h1 h2 h3 h4 h5

/-- Theorem F and (10.5): "For a finite list of pairwise geometrically nonisogenous such
surfaces the concatenated vector has identity covariance." Analytic input: the five identities
for each surface, and for distinct surfaces the vanishing of the prime means of the cross modes
`V_i V_j`, `V_i W_j`, `W_i W_j` (§10.2 Theorem, "all cross products between these two basic
parameters of geometrically nonisogenous generic surfaces", with Theorem I). -/
theorem thmF_joint_covariance {ι : Type*} {r : ℕ} (S : ℕ → Finset ι) (x y : Fin r → ι → ℝ)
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
        (if k = l then 1 else 0) :=
  thmF_joint_covariance_proved S x y h1 h2 h3 h4 h5 hVV hVW hWW

/-- §10.2(c), (10.6): for a centered `f` with `-a ≤ f ≤ b` and second moment `σ²`, the lower
densities of `f > t` and `f < -t` are at least `(σ²/(a+b) - t)₊/(b - t)` and
`(σ²/(a+b) - t)₊/(a - t)` for `0 ≤ t < min(a, b)`, "without assuming the existence of sign
densities". -/
theorem sec10_2_sign_bound {ι : Type*} (S : ℕ → Finset ι) (f : ι → ℝ) (a b σ2 t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hta : t < a) (htb : t < b)
    (hf : ∀ v, f v ∈ Set.Icc (-a) b)
    (hmean : MeanTendsto S f 0) (hvar : MeanTendsto S (fun v ↦ f v ^ 2) σ2) :
    HasLowerDensityAtLeast S {v | t < f v} (max (σ2 / (a + b) - t) 0 / (b - t)) ∧
      HasLowerDensityAtLeast S {v | f v < -t} (max (σ2 / (a + b) - t) 0 / (a - t)) :=
  sec10_2_sign_bound_proved S f a b σ2 t ha hb ht hta htb hf hmean hvar

/-- §10.2(c): "each sign of `a₁` has lower density at least `1/32`. For `a₂ - 1` one can take
`(a, b) = (3, 5)` ... giving `1/40` and `1/24`." Analytic input: four of the five identities of
`thmF_identity_covariance` (`h1`, `h2`, `h3`, `h5`; the identity `h4` is not needed). -/
theorem sec10_2_sign_densities {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (h1 : MeanTendsto S (fun v ↦ x v + y v) 0)
    (h2 : MeanTendsto S (fun v ↦ x v * y v) (-1))
    (h3 : MeanTendsto S (fun v ↦ x v ^ 2 + y v ^ 2) 3)
    (h5 : MeanTendsto S (fun v ↦ x v ^ 2 * y v ^ 2) 2) :
    HasLowerDensityAtLeast S {v | 0 < a1 (x v) (y v)} (1 / 32) ∧
      HasLowerDensityAtLeast S {v | a1 (x v) (y v) < 0} (1 / 32) ∧
      HasLowerDensityAtLeast S {v | 0 < a2 (x v) (y v) - 1} (1 / 40) ∧
      HasLowerDensityAtLeast S {v | a2 (x v) (y v) - 1 < 0} (1 / 24) :=
  sec10_2_sign_densities_proved S x y hx hy h1 h2 h3 h5

/-- §10.4(d): "Its torus coordinates give `2|t| ≤ 3 + b` from the two nonnegative products
`(2 ± x)(2 ± y)`", with `t = a₁`, `b = a₂ - 1`; also `|t| ≤ 4`. -/
theorem sec10_4_support (x y : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    |a1 x y| ≤ 4 ∧ 2 * |a1 x y| ≤ 3 + (a2 x y - 1) :=
  sec10_4_support_proved x y hx hy

/-- (10.9): `2 ≤ 3m + √(1 - m²)` with `0 ≤ m ≤ 1` gives `m ≥ (6 - √6)/10`. -/
theorem sec10_4_root_bound (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1)
    (h : 2 ≤ 3 * m + Real.sqrt (1 - m ^ 2)) : (6 - Real.sqrt 6) / 10 ≤ m :=
  sec10_4_root_bound_proved m h0 h1 h

/-- Theorem F and §10.4(d): "Each sign of `a₁` has conditional lower density at least
`(6 - √6)/80`." Analytic input: four of the five identities of `thmF_identity_covariance`
(`h1`, `h2`, `h3`, `h5`; the identity `h4` is not needed). -/
theorem thmF_sign_density {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (h1 : MeanTendsto S (fun v ↦ x v + y v) 0)
    (h2 : MeanTendsto S (fun v ↦ x v * y v) (-1))
    (h3 : MeanTendsto S (fun v ↦ x v ^ 2 + y v ^ 2) 3)
    (h5 : MeanTendsto S (fun v ↦ x v ^ 2 * y v ^ 2) 2) :
    HasLowerDensityAtLeast S {v | 0 < a1 (x v) (y v)} ((6 - Real.sqrt 6) / 80) ∧
      HasLowerDensityAtLeast S {v | a1 (x v) (y v) < 0} ((6 - Real.sqrt 6) / 80) :=
  thmF_sign_density_proved S x y hx hy h1 h2 h3 h5

/-- §10.4(c): the reciprocal pairing confines the splitting group of one generic quartic to the
dihedral group of order eight, and "a transposition and a four-cycle generate the full dihedral
group, regardless of their choices". -/
theorem sec10_4_dihedral :
    Nat.card (Subgroup.centralizer {rootPairing}) = 8 ∧
      ∀ σ τ : Equiv.Perm (Fin 4), σ ∈ Subgroup.centralizer {rootPairing} →
        τ ∈ Subgroup.centralizer {rootPairing} → σ.IsSwap → τ.cycleType = {4} →
        Subgroup.closure {σ, τ} = Subgroup.centralizer {rootPairing} :=
  sec10_4_dihedral_proved

/-! ## Theorem G: mixed ordering, moments through weight eight -/

/-- Theorem G, split primes: "the average of `a₁^i a₂^j` for `i + 2j ≤ 8` is obtained on split
primes from `(a₁, a₂) = (x+y, 2+xy)` for independent semicircles ... The split assertion holds for
every marked moment `x^i y^j` of total degree at most eight." Analytic input: for
`0 < m + n ≤ 8` the prime mean of `U_m(x/2) U_n(y/2)` tends to zero (§11.2–§11.6). -/
theorem thmG_split_moments {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hU : ∀ m n : ℕ, 0 < m + n → m + n ≤ 8 →
      MeanTendsto S (fun v ↦ chebU m (x v) * chebU n (y v)) 0) :
    (∀ i j : ℕ, i + j ≤ 8 → MeanTendsto S (fun v ↦ x v ^ i * y v ^ j)
        ((∫ s, s ^ i ∂semicircle) * ∫ s, s ^ j ∂semicircle)) ∧
      ∀ i j : ℕ, i + 2 * j ≤ 8 →
        MeanTendsto S (fun v ↦ a1 (x v) (y v) ^ i * a2 (x v) (y v) ^ j)
          (∫ p, a1 p.1 p.2 ^ i * a2 p.1 p.2 ^ j ∂(semicircle.prod semicircle)) :=
  thmG_split_moments_proved S x y hS hU

/-- Theorem G, exchanging primes: the averages of `a₁^i a₂^j` for `i + 2j ≤ 8` are obtained from
`(a₁, a₂) = (0, -z)` for a single semicircle `z` ("the return trace `z` here has weight two").
Analytic input: for `1 ≤ m ≤ 4` the prime mean of `U_m(z/2)` tends to zero (§11.3). -/
theorem thmG_exchanging_moments {ι : Type*} (S : ℕ → Finset ι) (z : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hU : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → MeanTendsto S (fun v ↦ chebU m (z v)) 0) :
    ∀ i j : ℕ, i + 2 * j ≤ 8 →
      MeanTendsto S (fun v ↦ (0 : ℝ) ^ i * (-z v) ^ j) (∫ s, (0 : ℝ) ^ i * (-s) ^ j ∂semicircle) :=
  thmG_exchanging_moments_proved S z hS hU

/-- Theorem G and §11.6(a): the three nontrivial reference integrals, "the eighth trace moments
are 588 and zero, respectively" (588 on a split class) and "the fourth middle moment is
`16 + 24 + 4 = 44` on the split class and two on an exchanging one". The exchanging eighth trace
moment zero already follows from the substitution `a₁ = 0` in `thmG_exchanging_moments`. -/
theorem thmG_values :
    ∫ p, a1 p.1 p.2 ^ 8 ∂(semicircle.prod semicircle) = 588 ∧
      ∫ p, a2 p.1 p.2 ^ 4 ∂(semicircle.prod semicircle) = 44 ∧
      ∫ s, (-s) ^ 4 ∂semicircle = 2 :=
  thmG_values_proved

/-- §11.6(b)–(c), "saturation of an integral order", for the trivial line at height zero. Let
`E n` be positive linear averages of continuous functions of the two traces (for instance the prime
weights (11.11)) and `e i j = U_i(x/2) U_j(y/2)`. Assume the limits known from §11.2: every
`e i j` with `i + j ≤ 7`, in the four-by-four box, or an eighth marginal has average tending to
zero, except `e 0 0`, whose average tends to one. If the averages of `e 6 2` and `e 2 6` tend to a
common integer `d` and those of `e 5 3` and `e 3 5` to a common integer `r` (the pole orders of the
germs, transported to the conjugate), then `d = r = 0`: "Hence the germs are units". The twisted
case and the passage to natural density are not formalized. -/
theorem sec11_6_saturation {κ : Type*} (l : Filter κ) [l.NeBot]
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
    d = 0 ∧ r = 0 :=
  sec11_6_saturation_proved l E hpos e he hlow d r h62 h26 h53 h35

end CST
