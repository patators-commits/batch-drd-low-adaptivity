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

/-!
# Low-Adaptivity Batch Identification: General-Cost Spine Reduction, `PARTITION` & Non-Contiguous Smith Counterexample, Dyadic Zero-Penalty Compression, and Exact Width-Capped Randomized Minimax Gap

Standalone operational formalization of bounded-width, bounded-round adaptive batch identification:
1. Constructive `none`-spine reduction (`spinePolicy (clean (range n) (path P))`) for **arbitrary**
   nonnegative item costs `c` and prior weights `w`, joint `(cap, r)` feasibility `n ≤ r * cap`,
   and exact ordered-partition savings identity;
2. Exact dyadic `(cap, r)` optimality `IsOptimal n cap r (optimum n r)` (`2 * ((r + n % r) * 2^(n / r) - r)`),
   proving zero expected-cost penalty under batch-width compression from `n` down to `⌈n / r⌉`;
3. Exact 2-round reduction of proportional-weight (`c = w = s`, no-defect mass `q ≥ 0`) batch
   identification to `PARTITION` (`q S + (3/4) S^2` lower bound, specializing to `(3/4) S^2` at
   `q = 0`, achieved iff an equal-weight split exists) paired with an explicit 3-item
   `c_i / w_i`-ordered counterexample (`smithC`, `smithW`) where every optimal 2-round policy must
   query the non-contiguous first batch `{0, 2}`;
4. Universal `(3/4) W^2` lower bound on the unnormalized `w`-weighted sum of expected query costs
   (and `(3/4) W` worst-case expected query cost lower bound) across all randomized 2-batch
   partition lotteries; and
5. Exact randomized minimax worst-case values on `(2k + 2)`-item heavy-spike profiles (`SpikeMinimax.V`),
   proving `V(2k + 2) = (W^2 - H L) / W` versus `V(k + 1) = (W^2 - A B) / W`: at `k = 0` (`L = B = d`,
   `A = H`) the capped and uncapped minimax values coincide (`V(2) = V(1)`), whereas for every `k > 0`
   compressing width from `2k + 2` to `k + 1 = ⌈n / 2⌉` incurs a strict worst-case width-compression
   gap `V(2k + 2) < V(k + 1)`.
-/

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

/-- **General-Cost Spine Reduction, Joint `(cap, r)` Feasibility & Block-Savings Decomposition**:
for arbitrary nonnegative item test costs `c`, defect weights `w`, and no-defect mass `q`:
(1) a valid `(cap, r)`-bounded policy over `range n` exists if and only if `n ≤ r * cap`;
(2) for every valid `(cap, r)`-bounded adaptive policy `P`, the explicit `none`-spine extraction
`spinePolicy (clean (range n) (path P))` preserves `(cap, r)` admissibility and validity while
weakly reducing expected cost `genScore c w q n`; and
(3) for every `r`-block ordered partition `B : Fin r → Batch` of `range n`, `genScore` equals
`(q + tot w (range n)) * tot c (range n) - ∑_{l < j} tot w (B l) * tot c (B j)`. -/
theorem general_cost_spine_reduction_and_feasibility
    (c w : ℕ → ℝ) (q : ℝ) (n cap r : ℕ)
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i) (hq : 0 ≤ q) :
    ((∃ P : Policy, Fits n cap r P ∧ Valid P (range n)) ↔ n ≤ r * cap) ∧
    (∀ P, Fits n cap r P → Valid P (range n) →
      Good n cap r (path P) ∧ range n ⊆ cover (path P) ∧
      Good n cap r (clean (range n) (path P)) ∧
      Chain (range n) (clean (range n) (path P)) ∧
      Fits n cap r (spinePolicy (clean (range n) (path P))) ∧
      Valid (spinePolicy (clean (range n) (path P))) (range n) ∧
      genScore c w q n (spinePolicy (clean (range n) (path P))) ≤
        genScore c w q n P) ∧
    (∀ B : Fin r → Batch, Blocks (range n) B →
      genScore c w q n (spinePolicy (List.ofFn B)) =
        (q + tot w (range n)) * tot c (range n) -
          ∑ j : Fin r, ∑ l : Fin r,
            if l < j then tot w (B l) * tot c (B j) else 0) := by
  sorry

/-- **Dyadic Zero-Penalty Batch-Width Compression Optimum**: whenever `0 < r` and `n ≤ r * cap`,
the exact minimum expected dyadic identification cost over all valid `(cap, r)`-bounded adaptive
policies is `optimum n r = 2 * ((r + n % r) * 2^(n / r) - r)`, independent of `cap ≥ ⌈n / r⌉`. -/
theorem dyadic_zero_penalty_width_compression_optimum
    (n cap r : ℕ) (hr : 0 < r) (hn : n ≤ r * cap) :
    IsOptimal n cap r (optimum n r) := by
  sorry

/-- **Two-Round `PARTITION` Equivalence & Non-Contiguous Smith-Ratio Counterexample**:
(1) for every nonnegative proportional instance `c = w = s` (`q ≥ 0`), the minimum 2-round expected
cost equals `(q + S) S - M` where `M` is the maximum subset-sum product `MaxPartition s n M`,
attaining `q S + (3/4) S^2` if and only if `range n` admits an exact half-weight partition
`tot s A = S / 2`; and
(2) on the 3-item instance `(smithC, smithW)` with strictly increasing Smith ratios
`c_0 / w_0 < c_1 / w_1 < c_2 / w_2`, the exact 2-round optimum is `340` and **every** optimal
policy must query the non-contiguous first batch `{0, 2}` (`340 < genScore` whenever `firstBatch P ≠ {0, 2}`). -/
theorem two_round_partition_reduction_and_smith_order_counterexample
    (s : ℕ → ℝ) (q : ℝ) (n : ℕ) (hs : ∀ i, 0 ≤ s i) (hq : 0 ≤ q) :
    (∃ M : ℝ, MaxPartition s n M ∧
      MinCost s s q n ((q + tot s (range n)) * tot s (range n) - M) ∧
      (M = (tot s (range n)) ^ 2 / 4 ↔
        ∃ A ⊆ range n, tot s A = tot s (range n) / 2) ∧
      (MinCost s s q n
        (q * tot s (range n) + 3 * (tot s (range n)) ^ 2 / 4) ↔
        ∃ A ⊆ range n, tot s A = tot s (range n) / 2)) ∧
    (smithC 0 / smithW 0 < smithC 1 / smithW 1 ∧
     smithC 1 / smithW 1 < smithC 2 / smithW 2 ∧
     MinCost smithC smithW 1 3 340 ∧
     (∀ P, Fits 3 3 2 P → Valid P (range 3) →
       genScore smithC smithW 1 3 P = 340 → firstBatch P = {0, 2}) ∧
     (∀ P, Fits 3 3 2 P → Valid P (range 3) →
       firstBatch P ≠ {0, 2} → 340 < genScore smithC smithW 1 3 P)) := by
  sorry

/-- **Universal `(3/4) W` Randomized Two-Batch Search Lower Bound**: for every width-`b` randomized
two-batch partition lottery `L : Lottery I K b` over a nonempty finite universe `I` and arbitrary
nonnegative item costs `w : I → K`, the unnormalized `w`-weighted sum of expected query costs
`∑ i, w i * L.expected w i` is at least `(3/4) (load w univ)^2` (so the normalized `w`-weighted
average is at least `(3/4) * load w univ` whenever `load w univ > 0`) and some item incurs expected
cost at least `(3/4) * load w univ`. -/
theorem randomized_two_batch_search_lower_bound
    {I K : Type} [Fintype I] [DecidableEq I]
    [Field K] [ConditionallyCompleteLinearOrder K] [IsStrictOrderedRing K]
    [Nonempty I] {b : ℕ}
    (L : Lottery I K b) (w : I → K) (hw : ∀ i, 0 ≤ w i) :
    (∑ i : I, w i * L.expected w i) =
      ∑ s : Finset I, L.mass s *
        (load w s ^ 2 + load w s * load w sᶜ + load w sᶜ ^ 2) ∧
    (3 / 4 : K) * load w univ ^ 2 ≤ ∑ i : I, w i * L.expected w i ∧
    ∃ i, (3 / 4 : K) * load w univ ≤ L.expected w i := by
  sorry

/-- **Exact Randomized Minimax Values & Width-Compression Gap on Heavy-Spike Profiles**:
on any `(2k + 2)`-item universe `I` with heavy-spike costs `spike h H d` (`d > 0`, `L = (2k + 1) d ≤ H`,
`W = H + L`, `A = H + k d`, `B = (k + 1) d`), the uncapped 2-round randomized minimax expected cost
over all covering lotteries (`sᶜ ⊆ t`, overlapping repeats permitted) is
`V(2k + 2) = (W^2 - H L) / W`, and at the balanced width cap `b = k + 1 = ⌈n / 2⌉` the exact
randomized minimax cost is `V(k + 1) = (W^2 - A B) / W`, with
`r * V(2k + 2) < V(k + 1) ↔ r * (W^2 - H L) < W^2 - A B` (at `k = 0`, `L = B = d` and `A = H` so
`V(2) = V(1)` coincide; for `k > 0`, `A * B < H * L` gives a strict gap `V(2k + 2) < V(k + 1)`). -/
theorem spike_values_and_width_compression_gap
    {I K : Type} [Fintype I] [DecidableEq I]
    [Field K] [ConditionallyCompleteLinearOrder K] [IsStrictOrderedRing K]
    (h : I) (k : ℕ) (H d L A B W r : K)
    (hn : Fintype.card I = 2 * k + 2)
    (hd : 0 < d)
    (hl : L = (2 * (k : K) + 1) * d)
    (ha : A = H + (k : K) * d)
    (hb : B = ((k : K) + 1) * d)
    (he : W = H + L)
    (hdom : L ≤ H) :
    SpikeMinimax.V (SpikeMinimax.spike h H d) (2 * k + 2) = (W ^ 2 - H * L) / W ∧
    SpikeMinimax.V (SpikeMinimax.spike h H d) (k + 1) = (W ^ 2 - A * B) / W ∧
    (r * SpikeMinimax.V (SpikeMinimax.spike h H d) (2 * k + 2) <
        SpikeMinimax.V (SpikeMinimax.spike h H d) (k + 1) ↔
      r * (W ^ 2 - H * L) < W ^ 2 - A * B) := by
  sorry

end BatchDrd
end
