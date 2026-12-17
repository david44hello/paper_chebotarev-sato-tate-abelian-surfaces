-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Definitions

The objects of the paper used in the formalized statements.

* `semicircle`: the measure `μ(dx) = √(4 - x²) dx / (2π)` on `[-2, 2]` (Theorem B).
* `chebU m x = U_m(x / 2)`: the character of the `m`-th symmetric power of the standard
  representation of `SU(2)` at an element of trace `x`.
* `sampleMean S f`: the prime mean `(∑_{v ∈ S} f v) / #S` of a finite sample `S`. In the paper
  `S` is the set of good primes `v` of norm at most `X` whose finite Frobenius lies in a fixed
  class `𝒞`. Equation (1.2) divides by the predicted count `(|𝒞|/|Γ|) Li(X)` instead of `#S`;
  the two denominators agree asymptotically by finite Chebotarev, so the limits are the same.
  A sequence `S : ℕ → Finset ι` stands for `X → ∞`.
* `MeanTendsto S f c`: the prime means of `f` along the samples `S n` tend to `c`.
* `sampleProportion S P`: the proportion of the sample lying in `P`.
* `HasLowerDensityAtLeast S P c`: the lower natural density of `P` along `S` is at least `c`.

Torus coordinates. A unitary symplectic class of dimension four has eigenvalues
`e^{± iθ₁}, e^{± iθ₂}`; put `x = 2 cos θ₁`, `y = 2 cos θ₂ ∈ [-2, 2]`. Its normalized polynomial
`1 - a₁ u + a₂ u² - a₁ u³ + u⁴` (Theorem F) has `a₁ = x + y` and `a₂ = 2 + x y`
(§10.2(c), §10.4(d), §11.6(a)).

* `a1 x y`, `a2 x y`: these two coefficients.
* `concatCoord x y`: the coordinates `(a₁, a₂ - 1)` of a list of surfaces, concatenated.
* `rootPairing`: the reciprocal pairing of the four roots of a symplectic Frobenius quartic.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace CST

/-- The semicircle measure `μ(dx) = √(4 - x²) dx / (2π)` on `[-2, 2]` (Theorem B). -/
noncomputable def semicircle : Measure ℝ :=
  (volume.withDensity fun x ↦ ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi))).restrict
    (Set.Icc (-2) 2)

/-- `chebU m x = U_m(x / 2)`, the character of `Sym^m` of the standard representation of `SU(2)`
at an element of trace `x ∈ [-2, 2]`. -/
noncomputable def chebU (m : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (x / 2)

/-- The prime mean `(∑_{v ∈ S} f v) / #S` of a finite sample `S` (the quotient in (1.2), with
the actual count `#S` in place of the asymptotically equal predicted count). -/
noncomputable def sampleMean {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ v ∈ S, f v) / (S.card : ℝ)

/-- The prime means of `f` along the samples `S n` tend to `c`. -/
def MeanTendsto {ι : Type*} (S : ℕ → Finset ι) (f : ι → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun n ↦ sampleMean (S n) f) atTop (𝓝 c)

/-- The proportion `#(S ∩ P) / #S` of a finite sample `S` lying in `P`. -/
noncomputable def sampleProportion {ι : Type*} (S : Finset ι) (P : Set ι) : ℝ :=
  sampleMean S (P.indicator fun _ ↦ (1 : ℝ))

/-- The lower natural density of `P` along the samples `S n` is at least `c`:
`liminf_n #(S n ∩ P) / #(S n) ≥ c`, written without `liminf`. -/
def HasLowerDensityAtLeast {ι : Type*} (S : ℕ → Finset ι) (P : Set ι) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, c - ε ≤ sampleProportion (S n) P

/-- The normalized trace `a₁ = x + y` of a unitary symplectic class in torus coordinates. -/
def a1 (x y : ℝ) : ℝ := x + y

/-- The normalized middle coefficient `a₂ = 2 + x y` in torus coordinates. -/
def a2 (x y : ℝ) : ℝ := 2 + x * y

/-- The concatenated coordinates `(a₁, a₂ - 1)` of a list of `r` surfaces with torus
coordinates `x i v, y i v` at the prime `v` (Theorem F, (10.5)): the left summand indexes the
traces, the right summand the middle coefficients minus one. -/
def concatCoord {ι : Type*} {r : ℕ} (x y : Fin r → ι → ℝ) : Fin r ⊕ Fin r → ι → ℝ :=
  Sum.elim (fun i v ↦ a1 (x i v) (y i v)) (fun i v ↦ a2 (x i v) (y i v) - 1)

/-- The reciprocal pairing `α ↔ q/α`, `β ↔ q/β` of the four roots of a symplectic Frobenius
quartic, with the roots numbered `0 ↔ 1` and `2 ↔ 3` (§10.4(c)). -/
def rootPairing : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

end CST
