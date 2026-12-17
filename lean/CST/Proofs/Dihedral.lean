-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CST.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.IntervalCases

/-!
# §10.4(c): the dihedral splitting group

The reciprocal pairing confines the Galois group of one symplectic quartic to the centralizer of
the pairing involution, a dihedral group of order eight, and any transposition with any
four-cycle inside it generates it.
-/

@[expose] public section

open Equiv

namespace CST

private lemma mem_C {k : Perm (Fin 4)} :
    k ∈ Subgroup.centralizer {rootPairing} ↔ k * rootPairing = rootPairing * k :=
  Subgroup.mem_centralizer_singleton_iff

/-- The centralizer of the pairing involution has eight elements. -/
theorem card_centralizer_rootPairing : Nat.card (Subgroup.centralizer {rootPairing}) = 8 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun k => mem_C), Nat.card_eq_fintype_card]
  decide

/-- Finite check: in the centralizer, an element of order four and its square and cube each
move all four roots. -/
private lemma order_four_support :
    ∀ τ : Perm (Fin 4), τ * rootPairing = rootPairing * τ → τ ^ 4 = 1 → τ ^ 2 ≠ 1 →
      τ.support.card = 4 ∧ (τ ^ 2).support.card = 4 ∧ (τ ^ 3).support.card = 4 := by
  unfold rootPairing
  decide

/-- A permutation moving exactly two points is not a power of an element of order four in the
centralizer. -/
private lemma swap_not_power (σ τ : Perm (Fin 4)) (hτ : τ * rootPairing = rootPairing * τ)
    (hs : σ.support.card = 2) (h4 : τ ^ 4 = 1) (h2 : τ ^ 2 ≠ 1) :
    σ ≠ 1 ∧ σ ≠ τ ∧ σ ≠ τ ^ 2 ∧ σ ≠ τ ^ 3 := by
  obtain ⟨c1, c2, c3⟩ := order_four_support τ hτ h4 h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · simp at hs
  · omega
  · omega
  · omega

theorem sec10_4_dihedral_proved :
    Nat.card (Subgroup.centralizer {rootPairing}) = 8 ∧
      ∀ σ τ : Equiv.Perm (Fin 4), σ ∈ Subgroup.centralizer {rootPairing} →
        τ ∈ Subgroup.centralizer {rootPairing} → σ.IsSwap → τ.cycleType = {4} →
        Subgroup.closure {σ, τ} = Subgroup.centralizer {rootPairing} := by
  refine ⟨card_centralizer_rootPairing, fun σ τ hσ hτ hswap hcyc => ?_⟩
  set C := Subgroup.centralizer ({rootPairing} : Set (Perm (Fin 4)))
  set H := Subgroup.closure ({σ, τ} : Set (Perm (Fin 4)))
  have hHC : H ≤ C := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact hσ
    · exact hτ
  have hord : orderOf τ = 4 := by
    rw [← Perm.lcm_cycleType, hcyc]
    simp
  have hτ4 : τ ^ 4 = 1 := by
    have h := pow_orderOf_eq_one τ
    rwa [hord] at h
  have hτ2 : τ ^ 2 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hord] at this
    omega
  obtain ⟨h1, h2, h3, h4⟩ := swap_not_power σ τ (mem_C.mp hτ)
    (Perm.card_support_eq_two.mpr hswap) hτ4 hτ2
  have hσH : σ ∈ H := Subgroup.subset_closure (Set.mem_insert σ {τ})
  have hτH : τ ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem σ rfl)
  have hZH : Subgroup.zpowers τ ≤ H := (Subgroup.zpowers_le).mpr hτH
  have hσZ : σ ∉ Subgroup.zpowers τ := by
    rw [mem_zpowers_iff_mem_range_orderOf, hord]
    simp only [Finset.mem_image, Finset.mem_range]
    rintro ⟨k, hk, hkσ⟩
    interval_cases k
    · exact h1 (by simpa using hkσ.symm)
    · exact h2 (by simpa using hkσ.symm)
    · exact h3 hkσ.symm
    · exact h4 hkσ.symm
  have hZ : Nat.card (Subgroup.zpowers τ) = 4 := by rw [Nat.card_zpowers, hord]
  have hdvd1 : 4 ∣ Nat.card H := by
    have h := Subgroup.card_dvd_of_le hZH
    rwa [hZ] at h
  have hdvd2 : Nat.card H ∣ 8 := by
    have h := Subgroup.card_dvd_of_le hHC
    rwa [card_centralizer_rootPairing] at h
  have hne : Nat.card H ≠ 4 := by
    intro h4H
    have : Subgroup.zpowers τ = H :=
      Subgroup.eq_of_le_of_card_ge hZH (by rw [h4H, hZ])
    exact hσZ (this ▸ hσH)
  have h8 : Nat.card H = 8 := by
    obtain ⟨c, hc⟩ := hdvd1
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hle : Nat.card H ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd2
    interval_cases h : Nat.card H <;> omega
  exact Subgroup.eq_of_le_of_card_ge hHC (by rw [h8, card_centralizer_rootPairing])

end CST
