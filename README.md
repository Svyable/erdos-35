# Erdős 35 — Plünnecke's inequality for Schnirelmann density

## Problem (erdosproblems.com/35)

If `B ⊆ ℕ` is an additive basis of order `k` with `0 ∈ B`, then for every
`A ⊆ ℕ` with Schnirelmann density `σ(A) > 0`,

    σ(A)^(1 − 1/k) ≤ σ(A + B).

## Status: SCAFFOLDED (not proved)

- **Verified firsthand 2026-12-07:** fc `35.lean` (clone HEAD `356751ee`,
  upstream main `599cfdfc`; `git fetch` shows no change to `35.lean`)
  still has both `sorry`s — main theorem line 61, variant
  `erdos_35.variants.plunnecke` line 72. Main theorem keeps its
  `formal_proof` link to plby/lean-proofs — **do not duplicate it**.
- **Novelty verdict:** formalization of a known classical result
  (Plünnecke 1970), NOT a new theorem.
- **Key prior art found:** plby/lean-proofs already proves the main
  theorem `erdos_35` in full (77 KB file, zero `sorry`s), including the
  truncated magnification lemma and the interval expansion — but only
  for the weaker polynomial gain. The rpow variant does **not** follow
  from plby's interval lemma; it needs the magnification re-run with
  `C` = k-th-root ratio. That re-run is the remaining work (see
  `research/PROOF-PLAN.md`).

## What is in this directory

- `Challenge.lean` — the exact fc variant statement (sorry-marked),
  with `IsAddBasisOfOrder` copied from fc's `FormalConjecturesForMathlib`.
- `Solution.lean` — proof skeleton: truncated sumsets (`truncAdd`,
  `truncIter`), Lemma 1 magnification (model: plby's
  `truncated_pluennecke_first_step`), Lemma 2 truncated Plünnecke
  inequality (rpow form), Lemma 3 path/covering lemma, Lemma 4 interval
  count bound, main theorem. All TODOs are `sorry` except
  `one_mem_of_pos_density`, which is proved.
- `research/PROOF-PLAN.md` — paper proof sketch, verification record,
  plby analysis, and the one open flag (Lemma 2 chaining needs an
  on-paper pass before Lean).
- `lakefile.toml`, `lean-toolchain` — Palomar-style package, toolchain
  `v4.35.0-rc2`, Mathlib rev `v4.35.0-rc2` (mirrors the 770 scaffold).

## Build

```bash
lake update
lake exe cache get   # or reuse prebuilt oleans from erdos-514's .lake (same rev)
lake build Challenge Solution
```

Build status (2026-12-08, this cell): **GREEN — both modules build, exit 0.**
- `lake update` OK (Mathlib rev `06535612`, cache decompressed, 8723 files).
- `lake build Challenge`: **GREEN** (only warning is the expected
  `declaration uses sorry`). Two fixes along the way, both one-liners:
  (1) the `^` (rpow) needs `Mathlib.Analysis.SpecialFunctions.Pow.Real`
  imported; (2) in the new module system, `Challenge`'s declarations
  must be marked `public` or importing modules cannot see them
  (`IsAddBasisOfOrder` was unknown in Solution until fixed).
- `lake build Solution`: **GREEN, exit 0** (2043 jobs). Only warnings are
  the 5 expected `declaration uses sorry` TODOs (lines 76, 97, 112, 128,
  140). Notably, `one_mem_of_pos_density` (the one genuinely proved
  lemma) elaborates with no error and no warning.
- Note: wall times were dominated by cell contention (load 8–14, ~13
  concurrent Lean workers); the final rebuild took 163 s + 20 s once
  the cell quieted. Nothing is claimed proved — 6 sorrys remain
  (1 Challenge placeholder + 5 Solution TODOs).

## Shippable form

Palomar entry first, then an fc PR replacing the `sorry` on
`erdos_35.variants.plunnecke` only. No submission or PR without Sven's tap.
