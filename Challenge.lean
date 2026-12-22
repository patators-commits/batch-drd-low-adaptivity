module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Low-Adaptivity Batch Decision Region Determination: Exact `r`-Round Gap, Helly Non-Conformality, and Tree-Metric Transfer

Standalone statement surface formalizing exact finite-round adaptivity lower and upper bounds,
Helly non-conformality in overlapping decision hypergraphs, truncated submodular coverage, and
probabilistic tree-metric approximation transfer for batch testing.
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

def Terminal {H : Type*} (D : Set (Set H)) (S : Set H) : Prop :=
  ∃ U ∈ D, S ⊆ U

def PairwiseCompatible {H : Type*} (D : Set (Set H)) (S : Set H) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ U ∈ D, x ∈ U ∧ y ∈ U

def triangleRegions : Set (Set (Fin 3)) :=
  {U | ∃ z : Fin 3, U = {x | x ≠ z}}

def MonoSet {ι : Type*} (f : Finset ι → ℝ) : Prop :=
  ∀ A B, A ⊆ B → f A ≤ f B

def Diminishing {ι : Type*} [DecidableEq ι] (f : Finset ι → ℝ) : Prop :=
  ∀ A B, A ⊆ B → ∀ e, e ∉ B → f (insert e B) - f B ≤ f (insert e A) - f A

def truncated {ι : Type*} (f : Finset ι → ℝ) (θ : ℝ) (A : Finset ι) : ℝ :=
  min (f A) θ

noncomputable def metricCost {P E : Type*} [Fintype E] (use : P → E → ℝ) (d : E → ℝ) (π : P) : ℝ :=
  ∑ e, use π e * d e

noncomputable def metricMean {T : Type*} [Fintype T] (w : T → ℝ) (f : T → ℝ) : ℝ :=
  ∑ t, w t * f t


/-- Exact optimal expected cost of `r`-round batch identification (`optimum n r`) versus
`n`-round sequential identification (`2 * n`) on the `n`-level dyadic pricing family. -/
theorem exact_batch_and_sequential_optimum (n r : ℕ) (hr : 0 < r) :
    IsOptimal n n r (optimum n r) ∧ IsOptimal n 1 n (2 * (n : ℝ)) := by
  sorry

/-- Exact finite-`n`, `r`-round adaptivity ratio lower bound `r * (2^(n/r) - 1) / n`, with
equality if and only if `r ∣ n`, and strict monotonicity of the continuous envelope `r * (2^(n/r) - 1)`. -/
theorem exact_adaptivity_gap (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    (r : ℝ) * (exp2R ((n : ℝ) / r) - 1) / n ≤ optimum n r / (2 * (n : ℝ)) ∧
    (optimum n r / (2 * (n : ℝ)) = (r : ℝ) * (exp2R ((n : ℝ) / r) - 1) / n ↔ r ∣ n) ∧
    (∀ s : ℝ, (r : ℝ) < s → s * (exp2R ((n : ℝ) / s) - 1) < (r : ℝ) * (exp2R ((n : ℝ) / r) - 1)) := by
  sorry

/-- Helly non-conformality in DRD: terminal region coverage implies pairwise compatibility,
whereas the 3-point triangle region family is pairwise compatible on `Set.univ` yet not terminal. -/
theorem helly_nonconformal_triangle_gap :
    (∀ (H : Type) (D : Set (Set H)) (S : Set H), Terminal D S → PairwiseCompatible D S) ∧
    PairwiseCompatible triangleRegions Set.univ ∧
    ¬ Terminal triangleRegions Set.univ := by
  sorry

/-- Truncation at threshold `θ` preserves monotonicity and diminishing returns (submodularity)
and saturates once `θ ≤ f A`. -/
theorem truncated_submodular_coverage {ι : Type*} [DecidableEq ι]
    (f : Finset ι → ℝ) (hm : MonoSet f) (hd : Diminishing f) (θ : ℝ) :
    MonoSet (truncated f θ) ∧
    Diminishing (truncated f θ) ∧
    (∀ A B : Finset ι, A ⊆ B → θ ≤ f A → truncated f θ A = truncated f θ B) := by
  sorry

/-- Probabilistic dominating tree-metric embedding transfer: a `ρ`-approximate policy family
on dominating metrics `D t` with expected edge stretch `≤ alpha` achieves expected `d`-cost
at most `ρ * alpha` times any baseline policy `πd`. -/
theorem metric_tree_embedding_transfer {T E P : Type*} [Fintype T] [Fintype E]
    (w : T → ℝ) (d : E → ℝ) (D : T → E → ℝ) (alpha : ℝ)
    (hw : ∀ t, 0 ≤ w t) (hsum : ∑ t, w t = 1) (ha : 0 ≤ alpha)
    (hd0 : ∀ e, 0 ≤ d e) (hdom : ∀ t e, d e ≤ D t e)
    (hstretch : ∀ e, (∑ t, w t * D t e) ≤ alpha * d e)
    (use : P → E → ℝ) (hu : ∀ π e, 0 ≤ use π e)
    (πd : P) (πT alg : T → P) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hopt : ∀ t π, metricCost use (D t) (πT t) ≤ metricCost use (D t) π)
    (halg : ∀ t, metricCost use (D t) (alg t) ≤ ρ * metricCost use (D t) (πT t)) :
    metricMean w (fun t => metricCost use d (alg t)) ≤ ρ * alpha * metricCost use d πd := by
  sorry

end BatchDrd
