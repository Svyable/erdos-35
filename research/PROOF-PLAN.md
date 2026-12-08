# Erdős 35 — proof plan and prior-art record

## Target

fc `erdos_35.variants.plunnecke` (unlinked sorry, verified 2026-12-07):
if `B ⊆ ℕ` is an additive basis of order `k` with `0 ∈ B`, then for every
`A ⊆ ℕ` with `σ(A) > 0`, `σ(A)^(1−1/k) ≤ σ(A+B)`, where `σ` is the
Schnirelmann density.

## Novelty verdict

**Formalization of a known classical result, NOT a new theorem.**
Plünnecke [Pl70] proved this in 1970; Ruzsa noted the Erdős problem
follows immediately from it. Label it as such in any PR/palmar entry.
Nothing here is a new mathematical claim.

## Verification record (2026-12-07, firsthand)

- `erdosproblems.com/35` (fetched 2026-12-07): problem as stated in the
  fc docstring; status "Formalised statement? Yes"; Ruzsa's observation
  recorded on the page; no proof exposition on the page.
- fc clone `~/workspace/erdos-cook/fc-1168-port`, HEAD `356751ee`
  (upstream main `599cfdfc` at scan time; `git fetch` 2026-12-07 shows no
  change to `35.lean`): `FormalConjectures/ErdosProblems/35.lean` has
  exactly two `sorry`s — line 61 (main theorem `erdos_35`) and line 72
  (variant `erdos_35.variants.plunnecke`). Main theorem carries
  `formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/8822f7d.../src/latest/ErdosProblems/Erdos35.lean#L1738"`.
  Do NOT duplicate it.
- `IsAddBasisOfOrder` is defined in
  `FormalConjecturesForMathlib/Combinatorics/Additive/Basis.lean`
  (`Set.IsMulBasisOfOrder`, to_additive): `∀ a, a ∈ k • B`.
  `schnirelmannDensity` and its API (`le_schnirelmannDensity_iff`,
  `schnirelmannDensity_mul_le_card_filter`,
  `schnirelmannDensity_eq_zero_of_one_notMem`) are in Mathlib
  (`Mathlib/Combinatorics/Schnirelmann.lean`).
- plby/lean-proofs `src/latest/ErdosProblems/Erdos35.lean` (77 KB, fetched
  via `gh api` 2026-12-07, **zero `sorry`s**): proves the main theorem
  `erdos_35` in full (line 1738) via `interval_density_expansion`
  (line 1726) and the comparison lemma `erdos35_le_rpow` (line 1783,
  `α + α(1−α)/k ≤ α^(1−1/k)`). Its core is
  `truncated_pluennecke_first_step` (line 1245), the truncated
  magnification lemma, built on a min-weight-separator / min-cut argument
  over a layered graph (`vertexGrid`, `separatorWeight`, `separatorRank`).

## What plby does NOT contain (the remaining gap)

plby's interval lemma proves the **polynomial** gain
`densityGain p k = p + p(1−p)/k`. Since `erdos35_le_rpow` shows the
polynomial gain is ≤ the rpow gain `p^(1−1/k)`, the variant (rpow bound)
does **not** follow from plby's interval lemma — it needs the magnification
run with the constant `C` chosen as the k-th-root ratio
`C = (|X +_n kB| / |X|)^(1/k)` instead of the polynomial gain. The hard
step (the magnification lemma) is already formalized by plby; the
remaining work is the re-run of the interval argument with that choice
of `C`, plus the wiring into the fc statement. Estimated size: a few
hundred lines adapting plby's `truncAdd`/`truncIter` API and block
argument — not a from-scratch 1800-line proof, but not a one-liner either.

## Paper proof sketch (classical)

Let `α = σ(A) > 0` (so `1 ∈ A`), `k ≥ 1`, `n ≥ 1`, `X = A ∩ [1, n]`
(a finset, `|X| ≥ αn`).

1. **Truncated Plünnecke inequality.** For finite `X, B ⊆ ℕ` (sums
   truncated to `[0, n]` at each step),
   `|X +_n B| ≥ |X|^{1−1/k} · |X +_n kB|^{1/k}`.
   Proof: choose nonempty `X₀ ⊆ X` minimizing `|X₀ +_n kB| / |X₀|`;
   then every `Z ⊆ X₀` satisfies `C^k·|Z| ≤ |Z +_n kB|` with
   `C = (|X₀ +_n kB|/|X₀|)^{1/k}`, and the magnification lemma gives
   `|X₀ +_n B| ≥ C·|X₀|`; the bound transfers to `X`.
   **FLAG — not yet checked line by line:** the exact chaining (which
   subset is minimized, how the bound transfers back from `X₀` to `X`,
   and how the block decomposition in plby's `minPrefixBlock_expansion`
   carries the rpow gain) needs a careful on-paper pass before Lean.
   The untruncated inequality is standard (Nathanson, *Additive Number
   Theory: Inverse Problems and the Geometry of Sumsets*, Thm. 9.2;
   Ruzsa, *Sumsets and structure*), but the truncated adaptation has
   not been verified here.
2. **Covering.** `[1, n] ⊆ X +_n kB`: for `m ∈ [1, n]`, write
   `m = 1 + (m−1)` with `m−1 = b₁+⋯+bₖ`, `bᵢ ∈ B` (basis of order `k`);
   the partial sums `1 + b₁ + ⋯ + bⱼ ≤ m ≤ n` stay inside the truncation.
   Hence `|X +_n kB| ≥ n`.
3. **Count.** `|X +_n B| ≥ (αn)^{1−1/k} · n^{1/k} = α^{1−1/k}·n`, and
   `X +_n B ⊆ (A+B) ∩ [1, n]`, so
   `|(A+B) ∩ [1, n]| ≥ α^{1−1/k}·n` for all `n ≥ 1`.
4. **Density.** `le_schnirelmannDensity_iff` turns the count bound into
   `α^{1−1/k} ≤ σ(A+B)`.

The main theorem `erdos_35` then follows from the variant plus
`erdos35_le_rpow` (already in plby) — but the fc main theorem already
has its plby link, so no new claim is needed there.

## Shippable form

fc PR replacing the `sorry` on `erdos_35.variants.plunnecke` only.
Per fc `PROOFS.md` / `AGENTS.md`: a `research solved` variant needs a
`formal_proof` link to a Palomar entry — so the route is Palomar entry
first (importing this package's proof), then the fc PR linking it.
Do NOT touch the main theorem's existing plby link. No submission or PR
without Sven's tap.

## Build status

- Scaffold only; `Solution.lean` is sorry-marked TODOs except
  `one_mem_of_pos_density` (proved). Nothing here is claimed
  Lean-checked until a build runs (see README.md).
- `Challenge.lean` statements mirror the fc file exactly (modulo the
  locally-defined `IsAddBasisOfOrder`, copied from fc's
  `FormalConjecturesForMathlib`).

## References

- [Pl70] Plünnecke, H., *Eine zahlentheoretische Anwendung der
  Graphentheorie*. J. Reine Angew. Math. (1970), 171–183.
- [Er36c] Erdős, P., *On the arithmetical density of the sum of two
  sequences...*. Acta Arith. (1936), 197–200.
- Ruzsa, I., *Sumsets and structure* (Schnirelmann density chapter).
- Nathanson, M., *Additive Number Theory: Inverse Problems and the
  Geometry of Sumsets*, Ch. 9 (Plünnecke's inequality).
- plby/lean-proofs, `src/latest/ErdosProblems/Erdos35.lean`
  (commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e` as cited by fc).
