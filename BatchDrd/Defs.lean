module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace BatchDrd

abbrev Batch := Finset ℕ

/-- Sum of item weights/costs `f` over a finite batch `S`. -/
def tot (f : ℕ → ℝ) (S : Batch) : ℝ := ∑ i ∈ S, f i

/-- Adaptive batch testing policy tree (`stop answer` or `ask Q next`). -/
inductive Policy where
  | stop (answer : Option ℕ)
  | ask (Q : Batch) (next : Option ℕ → Policy)

/-- Batch probe observation: returns `some i` if active defect `i ∈ Q`, else `none`. -/
def observe (Q : Batch) : Option ℕ → Option ℕ
  | none => none
  | some i => if i ∈ Q then some i else none

/-- Terminal diagnosis produced by policy `P` on hidden state `x`. -/
def output : Policy → Option ℕ → Option ℕ
  | .stop y, _ => y
  | .ask Q next, x => output (next (observe Q x)) x

/-- Cumulative query expenditure of policy `P` on hidden state `x` under general item cost `c`. -/
def genSpend (c : ℕ → ℝ) : Policy → Option ℕ → ℝ
  | .stop _, _ => 0
  | .ask Q next, x => tot c Q + genSpend c (next (observe Q x)) x

/-- Hidden-state domain `none` (no defect) or `some i` with `i ∈ S`. -/
def Live (S : Batch) : Option ℕ → Prop
  | none => True
  | some i => i ∈ S

/-- Exact identification validity over `{none} ∪ {some i | i ∈ S}`. -/
def Valid (P : Policy) (S : Batch) : Prop :=
  ∀ x, Live S x → output P x = x

/-- Joint universe (`Q ⊆ range N`), batch-width (`|Q| ≤ cap`), and round (`≤ r`) admissibility. -/
inductive Fits (N cap : ℕ) : ℕ → Policy → Prop where
  | stop {r : ℕ} (y : Option ℕ) : Fits N cap r (.stop y)
  | ask {r : ℕ} {Q : Batch} {next : Option ℕ → Policy}
      (legal : Q ⊆ range N) (small : Q.card ≤ cap)
      (kids : ∀ x, Fits N cap r (next x)) :
      Fits N cap (r + 1) (.ask Q next)

/-- General-prior expected expenditure on active candidate pool `S` with no-defect mass `q`. -/
def E (c w : ℕ → ℝ) (q : ℝ) (S : Batch) (P : Policy) : ℝ :=
  q * genSpend c P none + ∑ i ∈ S, w i * genSpend c P (some i)

/-- General-cost, general-prior expected identification cost over `range n`. -/
def genScore (c w : ℕ → ℝ) (q : ℝ) (n : ℕ) (P : Policy) : ℝ :=
  E c w q (range n) P

/-- Operational `none`-spine policy executing a list of batches sequentially until a positive hit
(immediately terminating upon `some i`) or exhaustion. -/
def spinePolicy : List Batch → Policy
  | [] => .stop none
  | B :: L => .ask B (fun x =>
      match x with
      | none => spinePolicy L
      | some i => .stop (some i))

/-- Extracts the `none`-branch batch sequence queried by an arbitrary adaptive policy `P`. -/
def path : Policy → List Batch
  | .stop _ => []
  | .ask Q next => Q :: path (next none)

/-- Deduplicates and restricts a batch sequence `L` to disjoint residual subsets of `S`. -/
def clean : Batch → List Batch → List Batch
  | _, [] => []
  | S, B :: L => (B ∩ S) :: clean (S \ B) L

/-- Exact ordered partition chain of `S`. -/
def Chain : Batch → List Batch → Prop
  | S, [] => S = ∅
  | S, B :: L => B ⊆ S ∧ Chain (S \ B) L

/-- Length (`≤ r`), universe (`⊆ range n`), and width (`≤ b`) admissibility of a batch list. -/
def Good (n b r : ℕ) (L : List Batch) : Prop :=
  L.length ≤ r ∧ ∀ B ∈ L, B ⊆ range n ∧ B.card ≤ b

/-- Union of all batches in `L`. -/
def cover (L : List Batch) : Batch := L.foldr (· ∪ ·) ∅

/-- Pairwise disjoint `r`-block ordered partition of `S`. -/
def Blocks {r : ℕ} (S : Batch) (B : Fin r → Batch) : Prop :=
  (∀ j, B j ⊆ S) ∧
  (∀ i ∈ S, ∃ j, i ∈ B j) ∧
  (∀ j l, j ≠ l → Disjoint (B j) (B l))

/-- Dyadic item cost `2^(i + 1)`. -/
def price (i : ℕ) : ℝ := 2 ^ (i + 1)
/-- Dyadic defect prior probability `2^(-(i + 1))`. -/
def p (i : ℕ) : ℝ := 1 / price i
/-- Dyadic no-defect residual probability `2^(-i)`. -/
def tail (i : ℕ) : ℝ := 1 / (2 : ℝ) ^ i
/-- Dyadic batch fee `∑_{i ∈ S} 2^(i + 1)`. -/
def fee (S : Batch) : ℝ := tot price S
/-- Contiguous index interval `[a, a + k)`. -/
def span (a k : ℕ) : Batch := Ico a (a + k)
/-- Dyadic cumulative expenditure `genSpend price`. -/
def spend := genSpend price

/-- Dyadic expected policy expenditure on `n` items. -/
def score (n : ℕ) (P : Policy) : ℝ :=
  tail n * spend P none + ∑ i ∈ span 0 n, p i * spend P (some i)

/-- Closed-form balanced `r`-round dyadic minimum expected cost `2 * ((r + n % r) * 2^(n / r) - r)`. -/
def optimum (n r : ℕ) : ℝ :=
  2 * (((r : ℝ) + ((n % r : ℕ) : ℝ)) * (2 : ℝ) ^ (n / r) - r)

/-- Exact optimality predicate for `(n, cap, r)` dyadic batch identification. -/
def IsOptimal (n cap r : ℕ) (z : ℝ) : Prop :=
  (∃ P : Policy, Fits n cap r P ∧ Valid P (span 0 n) ∧ score n P = z) ∧
  (∀ P : Policy, Fits n cap r P → Valid P (span 0 n) → z ≤ score n P)

/-- Root batch queried in round 1 by policy `P`. -/
def firstBatch : Policy → Batch
  | .stop _ => ∅
  | .ask B _ => B

/-- Exact 2-round optimality predicate under general costs `c`, weights `w`, and no-defect mass `q`. -/
def MinCost (c w : ℕ → ℝ) (q : ℝ) (n : ℕ) (z : ℝ) : Prop :=
  (∃ P, Fits n n 2 P ∧ Valid P (range n) ∧ genScore c w q n P = z) ∧
  (∀ P, Fits n n 2 P → Valid P (range n) → z ≤ genScore c w q n P)

/-- Equal-cost/weight (`c = w = s`) 2-round partition savings `tot s A * (tot s (range n) - tot s A)`. -/
def partGain (s : ℕ → ℝ) (n : ℕ) (A : Batch) : ℝ :=
  tot s A * (tot s (range n) - tot s A)

/-- Maximum 2-way subset-sum product `M` over `A ⊆ range n`. -/
def MaxPartition (s : ℕ → ℝ) (n : ℕ) (M : ℝ) : Prop :=
  (∃ A ⊆ range n, partGain s n A = M) ∧
  ∀ A ⊆ range n, partGain s n A ≤ M

/-- Concrete 3-item counterexample cost vector `(3, 12, 5)` with strictly increasing `c_i / w_i`. -/
def smithC (i : ℕ) : ℝ := if i = 0 then 3 else if i = 1 then 12 else 5
/-- Concrete 3-item counterexample prior-weight vector `(6, 12, 4)` (`c_0/w_0 = 1/2 < 1 < 5/4`). -/
def smithW (i : ℕ) : ℝ := if i = 0 then 6 else if i = 1 then 12 else 4

/-- Total load `∑_{i ∈ s} w i` of a subset `s : Finset I` over an ordered field `K`. -/
def load {I K : Type} [AddCommMonoid K] (w : I → K) (s : Finset I) : K := ∑ i ∈ s, w i

/-- Two-round obligatory-hit query charge: querying `s` first and `t` on a miss costs `load w s`
if `i ∈ s`, and `load w s + load w t` otherwise. -/
def charge {I K : Type} [DecidableEq I] [AddCommMonoid K]
    (w : I → K) (s t : Finset I) (i : I) : K :=
  if i ∈ s then load w s else load w s + load w t

/-- Finite probability distribution over width-`b` complementary two-batch schedules `(s, sᶜ)`. -/
structure Lottery (I K : Type) [Fintype I] [DecidableEq I]
    [Field K] [LinearOrder K] (b : ℕ) where
  mass : Finset I → K
  nonneg : ∀ s, 0 ≤ mass s
  normalized : ∑ s : Finset I, mass s = 1
  legal : ∀ s, mass s ≠ 0 → s.card ≤ b ∧ sᶜ.card ≤ b

/-- Expected two-round query cost incurred by lottery `L` when target `i` is active. -/
def Lottery.expected {I K : Type} [Fintype I] [DecidableEq I]
    [Field K] [LinearOrder K] {b : ℕ} (L : Lottery I K b)
    (w : I → K) (i : I) : K :=
  ∑ s : Finset I, L.mass s * charge w s sᶜ i

namespace SpikeMinimax

/-- General finite-support randomized 2-round covering lottery (`sᶜ ⊆ t`, `|s| ≤ b`, `|t| ≤ b`,
allowing overlapping second-round queries). -/
structure CoveringLottery (I K : Type) [Fintype I] [DecidableEq I]
    [Field K] [LinearOrder K] (b : ℕ) where
  coin : Type
  supp : Finset coin
  p : coin → K
  s : coin → Finset I
  t : coin → Finset I
  nonneg : ∀ j, 0 ≤ p j
  mass : ∑ j ∈ supp, p j = 1
  legal : ∀ j, (s j).card ≤ b ∧ (t j).card ≤ b ∧ (s j)ᶜ ⊆ t j

/-- Worst-case expected query budget `z` achievable by some width-`b` randomized 2-round lottery. -/
def Affordable {I K : Type} [Fintype I] [DecidableEq I]
    [Field K] [LinearOrder K] (w : I → K) (b : ℕ) (z : K) : Prop :=
  ∃ M : CoveringLottery I K b, ∀ i,
    (∑ j ∈ M.supp, M.p j * BatchDrd.charge w (M.s j) (M.t j) i) ≤ z

/-- Exact randomized minimax 2-round worst-case expected query cost under batch-width cap `b`. -/
def V {I K : Type} [Fintype I] [DecidableEq I]
    [Field K] [ConditionallyCompleteLinearOrder K] (w : I → K) (b : ℕ) : K :=
  sInf {z : K | Affordable w b z}

/-- Heavy-spike item cost family assigning cost `H` to item `h` and `d` to all remaining items. -/
def spike {I K : Type} [DecidableEq I] (h : I) (H d : K) (i : I) : K :=
  if i = h then H else d

end SpikeMinimax

end BatchDrd
end
