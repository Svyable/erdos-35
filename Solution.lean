/-
  Erdős 35 — Solution skeleton (scaffold, sorry-marked TODOs).

  Target: `Challenge.plunnecke`, i.e. fc `erdos_35.variants.plunnecke`:
  if `B` is an additive basis of order `k` with `0 ∈ B`, then for every `A`
  with `d_s(A) > 0`, `d_s(A)^(1-1/k) ≤ d_s(A+B)`.

  NOVELTY: none — this is a formalization of Plünnecke's classical theorem
  [Pl70], not a new result. The proof below is the standard finite
  Plünnecke magnification / min-cut argument, in the truncated-sumset
  setting. It is self-contained elementary combinatorics; no deep theory.

  RELATION TO plby/lean-proofs: the main theorem `erdos_35` (polynomial
  bound) is ALREADY fully proved there
  (`src/latest/ErdosProblems/Erdos35.lean`, no `sorry`), including the
  truncated magnification lemma (`truncated_pluennecke_first_step`, line
  1245) and the interval expansion (`interval_density_expansion`, line
  1726), plus the comparison `erdos35_le_rpow` (line 1783). What is NOT
  in plby is the rpow bound itself: plby's interval lemma proves the
  WEAKER polynomial gain `α + α(1-α)/k`, and `erdos35_le_rpow` shows the
  polynomial gain is ≤ the rpow gain — so the variant does not follow from
  plby's interval lemma. The remaining work is to re-run plby's interval
  argument with the magnification constant `C` chosen as the k-th-root
  ratio (Lemma 2 below) instead of the polynomial gain. The hard step —
  the magnification lemma itself — is already formalized by plby and is
  cited here as the model to adapt (with attribution), not re-derived
  from scratch.

  PROOF ROADMAP (paper sketch; the chaining in Lemma 2/3 is the part that
  still needs a careful on-paper pass before Lean — see research/PROOF-PLAN.md):
    Lemma 1 (magnification) → Lemma 2 (truncated Plünnecke, rpow form)
      → Lemma 3 (interval count bound) → main theorem via
      `le_schnirelmannDensity_iff`.
-/
module

import Challenge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Schnirelmann

open scoped Pointwise Classical
open Finset

namespace Erdos35

/-- Truncated sumset: `(X + B) ∩ [0, n]`. All sums are cut off at `n`, so
    the finite Plünnecke graph argument can be run inside `[0, n]`. -/
def truncAdd (n : ℕ) (X B : Finset ℕ) : Finset ℕ :=
  ((X ×ˢ B).image (fun p => p.1 + p.2)).filter (· ≤ n)

/-- Iterated truncated sumset: `truncIter n X B j` is `X + j•B` truncated
    to `[0, n]` at every step. -/
def truncIter (n : ℕ) (X B : Finset ℕ) : ℕ → Finset ℕ
  | 0 => X.filter (· ≤ n)
  | j + 1 => truncAdd n (truncIter n X B j) B

/-- `1 ∈ A` when the Schnirelmann density is positive. Proved (not a TODO):
    this is the contrapositive of
    `schnirelmannDensity_eq_zero_of_one_notMem`. -/
theorem one_mem_of_pos_density {A : Set ℕ} (hA : 0 < schnirelmannDensity A) :
    1 ∈ A := by
  by_contra h
  rw [schnirelmannDensity_eq_zero_of_one_notMem h] at hA
  exact lt_irrefl 0 hA

/-- LEMMA 1 (first lemma — the core of the argument). Truncated Plünnecke
    magnification, first-step form: if every subset `Z ⊆ X` expands by at
    least `C^h` at the top truncated layer, then the whole of `X` expands
    by at least `C` in the first layer.

    STATUS: already formalized by plby as `truncated_pluennecke_first_step`
    (`plby/lean-proofs`, `src/latest/ErdosProblems/Erdos35.lean`, line
    1245, no `sorry`). TODO here: adapt that proof (min-weight separator /
    min-cut on the layered graph; see research/PROOF-PLAN.md) with
    attribution. Do not claim this as new work. -/
theorem plunnecke_magnification {C : ℝ} {n h : ℕ} {X B : Finset ℕ}
    (hC : 1 ≤ C) (hh : 0 < h)
    (htop : ∀ Z ⊆ X,
      C ^ h * (Z.card : ℝ) ≤ ((truncIter n Z B h).card : ℝ)) :
    C * (X.card : ℝ) ≤ ((truncAdd n X B).card : ℝ) := by
  sorry

/-- LEMMA 2. Truncated Plünnecke inequality, rpow form: the first truncated
    sumset is at least the `(1 - 1/k)`-power of `|X|` times the `1/k`-power
    of the `k`-th truncated sumset.

    TODO: derive from Lemma 1 by choosing a nonempty `X₀ ⊆ X` minimizing
    the ratio `|X₀ +_n kB| / |X₀|` (so the hypothesis of Lemma 1 holds for
    all `Z ⊆ X₀` with `C = (|X₀ +_n kB| / |X₀|)^(1/k)`), following the
    structure of plby's `minPrefixBlock_expansion` / `interval_density_expansion`
    but with `C` the k-th-root ratio instead of the polynomial gain.
    FLAG: the exact chaining (which subset is minimized, how the bound
    transfers back to `X`) needs a careful on-paper pass first — the
    classical untruncated inequality is standard (Nathanson, Thm. 9.2;
    Ruzsa), but the truncated adaptation has not been checked line by
    line. See research/PROOF-PLAN.md. -/
theorem trunc_plunnecke_rpow {n k : ℕ} {X B : Finset ℕ}
    (hk : 0 < k) (hX : X.Nonempty) :
    (X.card : ℝ) ^ (1 - (k : ℝ)⁻¹) * ((truncIter n X B k).card : ℝ) ^ ((k : ℝ)⁻¹)
      ≤ ((truncAdd n X B).card : ℝ) := by
  sorry

/-- LEMMA 3 (path lemma). Every `m ∈ [1, n]` lies in the `k`-th truncated
    iterate, using `1 ∈ X` and that every natural is a sum of `k` elements
    of `B`: write `m = 1 + (m - 1)` with `m - 1 = b₁ + ⋯ + bₖ`, and the
    partial sums `1 + b₁ + ⋯ + bⱼ` stay `≤ m ≤ n`, hence inside the
    truncation at every step.

    TODO: needs a membership characterization of `truncIter`
    (existence of a path staying `≤ n`; cf. plby's
    `mem_truncIter_iff_exists_path`, line 422). -/
theorem mem_truncIter_of_one_mem {n k : ℕ} {X B : Finset ℕ}
    (h1 : 1 ∈ X)
    (hB : ∀ a : ℕ, ∃ f : Fin k → ℕ, (∀ i, f i ∈ B) ∧ ∑ i, f i = a)
    {m : ℕ} (hm : m ∈ Finset.Ioc 0 n) :
    m ∈ truncIter n X B k := by
  sorry

/-- LEMMA 4 (interval count bound). For `A` of Schnirelmann density `α > 0`
    and `B` a basis of order `k`, the count of `A + B` in `[1, n]` is at
    least `α^(1-1/k) * n`.

    TODO: apply Lemma 2 to `X = (Ioc 0 n).filter (· ∈ A)`, using
    `schnirelmannDensity_mul_le_card_filter` for `|X| ≥ α * n`, Lemma 3
    for `|X +_n kB| ≥ n` (the whole interval `[1, n]` is covered), the
    rpow algebra `(αn)^(1-1/k) * n^(1/k) = α^(1-1/k) * n`, and
    `truncAdd n X B ⊆ (Ioc 0 n).filter (· ∈ A + B)` for the final count. -/
theorem interval_count_rpow {B : Set ℕ} (k : ℕ) (hB : IsAddBasisOfOrder B k)
    (A : Set ℕ) (hA : 0 < schnirelmannDensity A) {n : ℕ} (hn : 0 < n) :
    schnirelmannDensity A ^ (1 - (k : ℝ)⁻¹) * n
      ≤ #{a ∈ Finset.Ioc 0 n | a ∈ A + B} := by
  sorry

/-- MAIN THEOREM. Discharges `Challenge.plunnecke` (fc
    `erdos_35.variants.plunnecke`).

    TODO: `rw [le_schnirelmannDensity_iff]` and apply Lemma 4 at each `n`.
    (The `α = 0` case is excluded by hypothesis; the `k = 0` case is
    contradictory since no set is a basis of order `0`.) -/
theorem plunnecke_of_magnification (B : Set ℕ) (k : ℕ) (h0 : 0 ∈ B)
    (hB : IsAddBasisOfOrder B k) (A : Set ℕ)
    (hA : 0 < schnirelmannDensity A) :
    schnirelmannDensity A ^ (1 - (k : ℝ)⁻¹) ≤ schnirelmannDensity (A + B) := by
  sorry

end Erdos35
