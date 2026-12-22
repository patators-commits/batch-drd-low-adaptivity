# Low-Adaptivity Batch Decision Region Determination: Exact $r$-Round Adaptivity Gap, Helly Non-Conformality, and Tree-Metric Transfer

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization establishing the exact all-$(n, r)$ batch-to-sequential adaptivity gap $\frac{r(2^{n/r}-1)}{n}$, Helly non-conformality in overlapping decision hypergraphs, truncated submodular coverage, and tree-metric approximation transfer.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`BatchDrd.exact_batch_and_sequential_optimum`** — exact optimal expected cost `2 * ((r + n % r) * 2^(n / r) - r)` for `r`-round batch policies vs. `2 * n` for sequential policies.
2. **`BatchDrd.exact_adaptivity_gap`** — lower bound `r * (2^(n/r) - 1) / n` with equality **iff `r ∣ n`** and strict continuous-envelope monotonicity.
3. **`BatchDrd.helly_nonconformal_triangle_gap`** — pairwise compatibility vs. terminal sufficiency gap in non-conformal DRD hypergraphs.
4. **`BatchDrd.truncated_submodular_coverage`** — preservation of monotonicity and submodularity under threshold truncation `min(f(A), θ)`.
5. **`BatchDrd.metric_tree_embedding_transfer`** — `ρ * α` expected-cost transfer across dominating tree-metric distributions.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `BatchDrd/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `BatchDrd/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `BatchDrd.lean` — top-level bridge connecting `BatchDrd/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
