/-
  Erdős 35 — Challenge (scope scaffold, expansion scan 2026-12-07; NOT a repo).

  Problem (erdosproblems.com/35): if `B ⊆ ℕ` is an additive basis of order `k`
  with `0 ∈ B`, then for every `A ⊆ ℕ`,
    `d_s(A) + d_s(A) * (1 - d_s(A)) / k ≤ d_s(A + B)`,
  where `d_s` is the Schnirelmann density. Ruzsa observed this follows
  immediately from the stronger Plünnecke [Pl70] bound
    `d_s(A) ^ (1 - 1/k) ≤ d_s(A + B)`   (for `d_s(A) > 0`).

  TARGET: the fc variant `erdos_35.variants.plunnecke` — the unlinked sorry in
  `FormalConjectures/ErdosProblems/35.lean` (fc clone, commit 599cfdfc;
  re-verified against upstream main 2026-12-07: both `sorry`s still present,
  main theorem still carries its `formal_proof` link to plby/lean-proofs).

  DO NOT re-prove the main theorem `erdos_35`: it already has a `formal_proof`
  link to a complete proof in plby/lean-proofs (see research/PROOF-PLAN.md).
  The main theorem follows from the variant plus the elementary comparison
  `α + α(1-α)/k ≤ α^(1-1/k)` (already proved by plby as `erdos35_le_rpow`).

  The `IsAddBasisOfOrder` definition below is copied from
  `FormalConjecturesForMathlib/Combinatorics/Additive/Basis.lean`
  (`Set.IsMulBasisOfOrder`, to_additive): `B` is an additive basis of order `k`
  if every `a : ℕ` is a sum of `k` elements of `B`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Schnirelmann

open scoped Pointwise Classical

namespace Erdos35

/-- `B` is an additive basis of order `k`: every natural is a sum of `k`
    elements of `B`. Copied from fc's `Set.IsAddBasisOfOrder`
    (`FormalConjecturesForMathlib/Combinatorics/Additive/Basis.lean`). -/
public def IsAddBasisOfOrder (B : Set ℕ) (k : ℕ) : Prop := ∀ a, a ∈ k • B

/-- TARGET — fc `erdos_35.variants.plunnecke` (research solved, unlinked sorry).
    Plünnecke [Pl70]: if `B` is an additive basis of order `k` with `0 ∈ B`,
    then `d_s(A+B) ≥ d_s(A)^(1-1/k)` for every `A` with `d_s(A) > 0`. -/
public theorem plunnecke (B : Set ℕ) (k : ℕ) (h0 : 0 ∈ B) (hB : IsAddBasisOfOrder B k)
    (A : Set ℕ) (hA : 0 < schnirelmannDensity A) :
    schnirelmannDensity A ^ (1 - (k : ℝ)⁻¹) ≤ schnirelmannDensity (A + B) := by
  sorry

end Erdos35
