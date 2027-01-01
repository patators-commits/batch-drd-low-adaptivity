# Low-Adaptivity Batch Identification: General-Cost Spine Reduction, `PARTITION` & Smith-Order Obstructions, Dyadic Zero-Penalty Compression, and Width-Capped Randomized Minimax Gap

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of bounded-width, bounded-round adaptive batch identification ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139), Chapter 2).

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`BatchDrd.general_cost_spine_reduction_and_feasibility`** — Constructive `none`-spine extraction `spinePolicy (clean (range n) (path P))` for arbitrary nonnegative item test costs `c` and prior weights `w`, joint `(cap, r)` feasibility `n ≤ r * cap`, and exact ordered-partition block-savings decomposition.
2. **`BatchDrd.dyadic_zero_penalty_width_compression_optimum`** — Exact dyadic `(cap, r)` optimality `IsOptimal n cap r (optimum n r)` (`2 * ((r + n % r) * 2^(n / r) - r)`), proving zero expected-cost penalty when compressing batch width from `n` down to `⌈n / r⌉`.
3. **`BatchDrd.two_round_partition_reduction_and_smith_order_counterexample`** — Exact equivalence of proportional-weight (`c = w = s`, no-defect mass `q ≥ 0`) 2-round adaptive batch testing to `PARTITION` (minimum expected cost `q S + (3/4) S^2`, specializing to `(3/4) S^2` at `q = 0`, achieved iff `tot s A = S / 2`), paired with the 3-item `c_0/w_0 < c_1/w_1 < c_2/w_2` counterexample forcing the non-contiguous first batch `{0, 2}`.
4. **`BatchDrd.randomized_two_batch_search_lower_bound`** — Universal `(3/4) · (load w univ)^2` lower bound on the unnormalized `w`-weighted sum of expected query costs `∑ i, w i * L.expected w i` (and `(3/4) · load w univ` worst-case expected query cost lower bound) across all randomized two-batch partition lotteries `Lottery I K b`.
5. **`BatchDrd.spike_values_and_width_compression_gap`** — Exact 2-round randomized minimax worst-case values over general covering lotteries (`sᶜ ⊆ t`, repeats permitted) on `(2k + 2)`-item heavy-spike cost profiles (`d > 0`, `L = (2k + 1) d ≤ H`): `V(2k + 2) = (W^2 - H L) / W` versus `V(k + 1) = (W^2 - A B) / W`. At `k = 0` (`L = B = d`, `A = H`), the capped and uncapped minimax values coincide (`V(2) = V(1)`), whereas for every `k > 0` compressing batch width from `2k + 2` to `k + 1 = ⌈n / 2⌉` incurs a strict worst-case width-compression gap `V(2k + 2) < V(k + 1)`.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).

