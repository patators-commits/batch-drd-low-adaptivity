module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Low-Adaptivity Batch Identification: Exact `(cap, r)` Feasibility & Optimality, Randomized Minimax Invariance, and Exact `r`-Round Adaptivity Gap

Standalone statement surface formalizing exact joint `(cap, r)` feasibility and minimum expected
cost `2 * ((r + n % r) * 2^(n / r) - r)` for bounded-width, bounded-round adaptive batch
identification versus `2 * n` for sequential identification, invariance of the minimax lower bound
under randomized policy mixtures, and the sharp divisibility-sensitive adaptivity gap
`r * (2^(n / r) - 1) / n`.
-/

namespace BatchDrd

open Finset
open scoped BigOperators

noncomputable def price (i : ℕ) : ℝ := 2 ^ (i + 1)
noncomputable def p (i : ℕ) : ℝ := 1 / price i
noncomputable def tail (i : ℕ) : ℝ := 1 / (2 : ℝ) ^ i
noncomputable def fee (S : Finset ℕ) : ℝ := ∑ i ∈ S, price i
def span (a k : ℕ) : Finset ℕ := Finset.Ico a (a + k)

noncomputable def optimum (n r : ℕ) : ℝ :=
  2 * (((r : ℝ) + ((n % r : ℕ) : ℝ)) * (2 : ℝ) ^ (n / r) - r)

noncomputable def exp2R (x : ℝ) : ℝ := Real.exp (x * Real.log 2)

inductive Policy where
  | stop (answer : Option ℕ)
  | ask (Q : Finset ℕ) (next : Option ℕ → Policy)

def observe (Q : Finset ℕ) : Option ℕ → Option ℕ
  | none => none
  | some i => if i ∈ Q then some i else none

def output : Policy → Option ℕ → Option ℕ
  | .stop y, _ => y
  | .ask Q next, x => output (next (observe Q x)) x

noncomputable def spend : Policy → Option ℕ → ℝ
  | .stop _, _ => 0
  | .ask Q next, x => fee Q + spend (next (observe Q x)) x

def Live (S : Finset ℕ) : Option ℕ → Prop
  | none => True
  | some i => i ∈ S

def Valid (P : Policy) (S : Finset ℕ) : Prop :=
  ∀ x, Live S x → output P x = x

noncomputable def score (n : ℕ) (P : Policy) : ℝ :=
  tail n * spend P none + ∑ i ∈ span 0 n, p i * spend P (some i)

inductive Fits (N cap : ℕ) : ℕ → Policy → Prop where
  | stop {r : ℕ} (y : Option ℕ) : Fits N cap r (.stop y)
  | ask {r : ℕ} {Q : Finset ℕ} {next : Option ℕ → Policy}
      (legal : Q ⊆ Finset.range N) (small : Q.card ≤ cap)
      (kids : ∀ x, Fits N cap r (next x)) :
      Fits N cap (r + 1) (.ask Q next)

def IsOptimal (n cap r : ℕ) (z : ℝ) : Prop :=
  (∃ P : Policy, Fits n cap r P ∧ Valid P (span 0 n) ∧ score n P = z) ∧
  (∀ P : Policy, Fits n cap r P → Valid P (span 0 n) → z ≤ score n P)


/-- **Joint `(cap, r)` Feasibility Cutoff & Exact Batch-Width Compression Optimality**:
(1) a valid `r`-round adaptive policy of batch width `≤ cap` on `n` dyadic tests exists if and
only if `n ≤ r * cap`;
(2) whenever `0 < r` and `n ≤ r * cap` (in particular for minimal width `cap = ⌈n / r⌉` as well
as unconstrained width `cap = n`), the exact optimal expected cost is `optimum n r` (so compressing
batch width from `n` down to `⌈n / r⌉` incurs zero expected-cost penalty); and
(3) `n`-round unit-width sequential testing achieves `IsOptimal n 1 n (2 * n)`, while `r = 1`
gives `optimum n 1 = 2 * (2^n - 1)` and `n ≤ r` collapses `optimum n r = 2 * n`. -/
theorem joint_capacity_round_feasibility_and_optimum (n cap r : ℕ) :
    ((∃ P : Policy, Fits n cap r P ∧ Valid P (span 0 n)) ↔ n ≤ r * cap) ∧
    (0 < r → n ≤ r * cap → IsOptimal n cap r (optimum n r)) ∧
    IsOptimal n 1 n (2 * (n : ℝ)) ∧
    optimum n 1 = 2 * ((2 : ℝ) ^ n - 1) ∧
    (0 < r → n ≤ r → optimum n r = 2 * (n : ℝ)) := by
  sorry

/-- **Randomized Batch Policy Minimax Invariance**: for every finite probability distribution `w`
over valid `(cap, r)`-bounded adaptive batch policies (`0 < r`, arbitrary batch width `cap`, and
allowing zero-weight invalid branches), the mixture expected cost is at least `optimum n r`;
randomization across batch schedules cannot beat the deterministic balanced `r`-round optimum. -/
theorem randomized_batch_minimax_lower_bound {ι : Type*} [Fintype ι]
    (n cap r : ℕ) (hr : 0 < r) (w : ι → ℝ) (P : ι → Policy)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hvalid : ∀ i, 0 < w i → Fits n cap r (P i) ∧ Valid (P i) (span 0 n)) :
    optimum n r ≤ ∑ i, w i * score n (P i) := by
  sorry

/-- **Exact Finite-`n`, `r`-Round Adaptivity Ratio & Divisibility Characterization**:
for all `n, r > 0`, the batch-to-sequential optimal expected cost ratio `optimum n r / (2 * n)` is
bounded below by `r * (2^(n / r) - 1) / n`, with equality if and only if `r ∣ n`, and the
continuous round-tradeoff envelope `s ↦ s * (2^(n / s) - 1)` is strictly decreasing on `(0, ∞)`. -/
theorem exact_adaptivity_gap (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    (r : ℝ) * (exp2R ((n : ℝ) / r) - 1) / n ≤ optimum n r / (2 * (n : ℝ)) ∧
    (optimum n r / (2 * (n : ℝ)) = (r : ℝ) * (exp2R ((n : ℝ) / r) - 1) / n ↔ r ∣ n) ∧
    (∀ s : ℝ, (r : ℝ) < s → s * (exp2R ((n : ℝ) / s) - 1) < (r : ℝ) * (exp2R ((n : ℝ) / r) - 1)) := by
  sorry

end BatchDrd
