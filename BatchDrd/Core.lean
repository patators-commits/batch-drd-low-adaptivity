module

public import Mathlib

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace BatchDrd.Core
/-!
  Dyadic Batch-DRD.
  Tests are indexed by natural numbers.
  `none` represents the residual hypothesis.
  `some i` represents the hypothesis detected by test i.
-/

def price (i : ℕ) : ℝ := 2 ^ (i + 1)

def p (i : ℕ) : ℝ := 1 / price i

def tail (i : ℕ) : ℝ := 1 / (2 : ℝ) ^ i

def fee (S : Finset ℕ) : ℝ := ∑ i ∈ S, price i

def prob (S : Finset ℕ) : ℝ := ∑ i ∈ S, p i

def span (a k : ℕ) : Finset ℕ := Ico a (a + k)

def V (k : ℕ) : ℝ := 2 * ((2 : ℝ) ^ k - 1)

def line (q r k : ℕ) : ℝ :=
  2 * (((k : ℝ) + r - (r : ℝ) * q) * (2 : ℝ) ^ q - r)

def optimum (n r : ℕ) : ℝ :=
  2 * (((r : ℝ) + ((n % r : ℕ) : ℝ)) *
    (2 : ℝ) ^ (n / r) - r)

lemma price_pos (i : ℕ) : 0 < price i := by
  unfold price
  positivity

lemma p_pos (i : ℕ) : 0 < p i := by
  unfold p
  exact one_div_pos.mpr (price_pos i)

lemma tail_pos (i : ℕ) : 0 < tail i := by
  unfold tail
  positivity

lemma price_mono {i j : ℕ} (h : i ≤ j) :
    price i ≤ price j := by
  unfold price
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.add_le_add_right h 1)

lemma price_strict {i j : ℕ} (h : i < j) :
    price i < price j := by
  have h₁ := price_mono (show i + 1 ≤ j by omega)
  have h₂ : price (i + 1) = 2 * price i := by
    unfold price
    rw [pow_succ (2 : ℝ) (i + 1)]
    ring
  linarith [price_pos i]

lemma p_anti {i j : ℕ} (h : i ≤ j) :
    p j ≤ p i := by
  unfold p
  exact one_div_le_one_div_of_le (price_pos i) (price_mono h)

lemma p_strict {i j : ℕ} (h : i < j) :
    p j < p i := by
  unfold p
  exact one_div_lt_one_div_of_lt (price_pos i) (price_strict h)

lemma price_times_p (i : ℕ) : price i * p i = 1 := by
  unfold p
  exact mul_one_div_cancel (price_pos i).ne'

lemma price_times_tail (i : ℕ) : price i * tail i = 2 := by
  have hn : (2 : ℝ) ^ i ≠ 0 := by positivity
  unfold price tail
  rw [pow_succ, mul_comm ((2 : ℝ) ^ i) 2, mul_assoc,
    mul_one_div_cancel hn, mul_one]

lemma tail_step (i : ℕ) : tail i = p i + tail (i + 1) := by
  have h₁ : (2 : ℝ) ^ i ≠ 0 := by positivity
  have h₂ : (2 : ℝ) ^ (i + 1) ≠ 0 := by positivity
  unfold tail p price
  rw [← add_div, div_eq_div_iff h₁ h₂, pow_succ]
  ring

lemma fee_nonneg (S : Finset ℕ) : 0 ≤ fee S := by
  unfold fee
  exact sum_nonneg fun i _ => (price_pos i).le

lemma prob_nonneg (S : Finset ℕ) : 0 ≤ prob S := by
  unfold prob
  exact sum_nonneg fun i _ => (p_pos i).le

lemma fee_mono {A B : Finset ℕ} (h : A ⊆ B) :
    fee A ≤ fee B := by
  unfold fee
  exact sum_le_sum_of_subset_of_nonneg h
    (fun i _ _ => (price_pos i).le)

lemma fee_union {A B : Finset ℕ} (h : Disjoint A B) :
    fee (A ∪ B) = fee A + fee B := by
  unfold fee
  exact sum_union h

lemma prob_union {A B : Finset ℕ} (h : Disjoint A B) :
    prob (A ∪ B) = prob A + prob B := by
  unfold prob
  exact sum_union h

lemma fee_insert {a : ℕ} {S : Finset ℕ} (h : a ∉ S) :
    fee (insert a S) = price a + fee S := by
  unfold fee
  exact sum_insert h

lemma prob_insert {a : ℕ} {S : Finset ℕ} (h : a ∉ S) :
    prob (insert a S) = p a + prob S := by
  unfold prob
  exact sum_insert h

@[simp] lemma span_zero (a : ℕ) : span a 0 = ∅ := by
  simp [span]

@[simp] lemma span_card (a k : ℕ) : (span a k).card = k := by
  unfold span
  rw [Nat.card_Ico]
  omega

lemma span_succ (a k : ℕ) :
    span a (k + 1) = insert a (span (a + 1) k) := by
  ext i
  simp only [span, Finset.mem_Ico, Finset.mem_insert]
  omega

lemma span_split (a b k : ℕ) :
    span a (b + k) = span a b ∪ span (a + b) k := by
  ext i
  simp only [span, Finset.mem_Ico, Finset.mem_union]
  omega

lemma span_disjoint (a b k : ℕ) :
    Disjoint (span a b) (span (a + b) k) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [span, Finset.mem_Ico] at hi hj
  omega

lemma span_min (a k : ℕ) :
    ∀ i ∈ span (a + 1) k, a < i := by
  intro i hi
  simp only [span, Finset.mem_Ico] at hi
  omega

lemma span_not_mem (a k : ℕ) : a ∉ span (a + 1) k := by
  intro h
  exact (Nat.lt_irrefl a) (span_min a k a h)

lemma fee_span (a k : ℕ) :
    fee (span a k) = (2 : ℝ) ^ a * V k := by
  induction k generalizing a with
  | zero =>
      simp [fee, V]
  | succ k ih =>
      rw [span_succ, fee_insert (span_not_mem a k), ih]
      unfold V price
      simp only [pow_succ]
      ring

/-! Algebraic exchange for two positions of an arbitrary chain. -/

def segment
    (ca cb wa wb middle earlyPrice latePrice lateMass : ℝ) : ℝ :=
  wa * (ca + earlyPrice) +
  middle * lateMass +
  (wb + lateMass) * (cb + latePrice)

theorem exchange_identity
    (ca cb wa wb middle ci cj pi pj : ℝ) :
    segment ca cb wa wb middle cj ci pi -
      segment ca cb wa wb middle ci cj pj =
    (cj - ci) * (wa - (wb + pi)) +
      (pi - pj) * (middle + cb + cj) := by
  unfold segment
  ring

theorem exchange_strict
    {ca cb wa wb middle ci cj pi pj : ℝ}
    (hc : ci < cj)
    (hp : pj < pi)
    (hw : wb + pi < wa)
    (hm : 0 ≤ middle)
    (hb : 0 ≤ cb)
    (hj : 0 ≤ cj) :
    segment ca cb wa wb middle ci cj pj <
      segment ca cb wa wb middle cj ci pi := by
  have h₁ : 0 < (cj - ci) * (wa - (wb + pi)) :=
    mul_pos (sub_pos.mpr hc) (sub_pos.mpr hw)
  have h₂ : 0 ≤ (pi - pj) * (middle + cb + cj) :=
    mul_nonneg (sub_nonneg.mpr hp.le)
      (add_nonneg (add_nonneg hm hb) hj)
  have h := exchange_identity ca cb wa wb middle ci cj pi pj
  linarith only [h, h₁, h₂]

theorem dyadic_exchange
    {i j : ℕ} (hij : i < j)
    {ca cb wa wb middle : ℝ}
    (hw : wb + p i < wa)
    (hm : 0 ≤ middle)
    (hb : 0 ≤ cb) :
    segment ca cb wa wb middle (price i) (price j) (p j) <
      segment ca cb wa wb middle (price j) (price i) (p i) := by
  exact exchange_strict (price_strict hij) (p_strict hij)
    hw hm hb (price_pos j).le

/-! The sequential potential. -/

def kernel (i j : ℕ) : ℝ :=
  if i ≤ j then price i * p j else 0

def rect (A B : Finset ℕ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, kernel i j

def cross (A B : Finset ℕ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, (kernel i j + kernel j i)

def base (d : ℝ) (S : Finset ℕ) : ℝ :=
  d * fee S + rect S S

@[simp] lemma base_empty (d : ℝ) : base d ∅ = 0 := by
  simp [base, fee, rect]

lemma base_split (d : ℝ) {A B : Finset ℕ}
    (hd : Disjoint A B) :
    base d (A ∪ B) = base d A + base d B + cross A B := by
  have hx : cross A B = rect A B + rect B A := by
    unfold cross rect
    simp only [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hx]
  unfold base rect fee
  simp only [Finset.sum_union hd, Finset.sum_add_distrib]
  ring

lemma kernel_pair_le {i j : ℕ} (hne : i ≠ j) :
    kernel i j + kernel j i ≤ price i * p j := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp [kernel, h.le, Nat.not_le.mpr h]
  · have hmul : price j * p i ≤ price i * p j :=
      mul_le_mul (price_mono h.le) (p_anti h.le)
        (p_pos i).le (price_pos i).le
    simpa [kernel, h.le, Nat.not_le.mpr h] using hmul

lemma cross_le {A B : Finset ℕ} (hd : Disjoint A B) :
    cross A B ≤ fee A * prob B := by
  unfold cross fee prob
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  apply kernel_pair_le
  intro he
  subst j
  exact Finset.disjoint_left.mp hd hi hj

lemma base_insert_min (d : ℝ) {a : ℕ} {S : Finset ℕ}
    (h : ∀ i ∈ S, a < i) :
    base d (insert a S) =
      price a * (d + p a + prob S) + base d S := by
  have ha : a ∉ S := by
    intro hm
    exact (Nat.lt_irrefl a) (h a hm)
  have hd : Disjoint ({a} : Finset ℕ) S := by
    simp [ha]
  have hx : cross {a} S = price a * prob S := by
    unfold cross prob
    rw [Finset.sum_singleton, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hai := h i hi
    simp [kernel, hai.le, Nat.not_le.mpr hai]
  rw [show insert a S = ({a} : Finset ℕ) ∪ S by simp]
  rw [base_split d hd, hx]
  have hs : base d {a} = d * price a + price a * p a := by
    simp [base, fee, rect, kernel]
  rw [hs]
  ring

lemma span_stats (a k : ℕ) :
    tail (a + k) + prob (span a k) = tail a ∧
    base (tail (a + k)) (span a k) = 2 * (k : ℝ) := by
  induction k generalizing a with
  | zero =>
      simp [prob]
  | succ k ih =>
      obtain ⟨hp, hb⟩ := ih (a + 1)
      rw [span_succ, show a + (k + 1) = a + 1 + k by omega]
      rw [prob_insert (span_not_mem a k),
        base_insert_min _ (span_min a k)]
      constructor
      · linarith only [hp, tail_step a]
      · rw [hb]
        have he :
            tail (a + 1 + k) + p a + prob (span (a + 1) k) =
              tail a := by
          linarith only [hp, tail_step a]
        rw [he, price_times_tail]
        push_cast
        ring

theorem prior_normalized (n : ℕ) :
    tail n + prob (span 0 n) = 1 := by
  simpa [tail] using (span_stats 0 n).1

theorem sequential_potential (n : ℕ) :
    base (tail n) (span 0 n) = 2 * (n : ℝ) := by
  simpa using (span_stats 0 n).2

/-! Minimum-element decomposition of an arbitrary finite batch. -/

lemma take_min {S : Finset ℕ} {k : ℕ}
    (hk : S.card = k + 1) :
    ∃ (a : ℕ) (T : Finset ℕ), S = insert a T ∧ T.card = k ∧
      ∀ i ∈ T, a < i := by
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hs
  have ha : a ∈ S := S.min'_mem hs
  refine ⟨a, S.erase a, (Finset.insert_erase ha).symm, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem ha]
    omega
  · intro i hi
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    have hle : a ≤ i := S.min'_le i hm
    omega

lemma fee_lower_aux (k : ℕ) :
    ∀ (S : Finset ℕ) (a : ℕ), S.card = k →
      (∀ i ∈ S, a ≤ i) →
      (2 : ℝ) ^ a * V k ≤ fee S := by
  induction k with
  | zero =>
      intro S a hk _
      have he := Finset.card_eq_zero.mp hk
      subst S
      simp [V, fee]
  | succ k ih =>
      intro S a hk ha
      obtain ⟨b, T, he, ht, hmin⟩ := take_min hk
      subst S
      have hab : a ≤ b := ha b (by simp)
      have hbt : b ∉ T := by
        intro h
        exact (Nat.lt_irrefl b) (hmin b h)
      have hnext : ∀ i ∈ T, a + 1 ≤ i := by
        intro i hi
        have hh := hmin i hi
        omega
      have h₁ := ih T (a + 1) ht hnext
      have h₂ := price_mono hab
      rw [fee_insert hbt]
      calc
        (2 : ℝ) ^ a * V (k + 1) =
            price a + (2 : ℝ) ^ (a + 1) * V k := by
              unfold V price
              simp only [pow_succ]
              ring
        _ ≤ price b + fee T := add_le_add h₂ h₁

lemma fee_lower (S : Finset ℕ) (a : ℕ)
    (ha : ∀ i ∈ S, a ≤ i) :
    (2 : ℝ) ^ a * V S.card ≤ fee S :=
  fee_lower_aux S.card S a rfl ha

/-! The internal loss of an arbitrary batch. -/

lemma internal_aux (d : ℝ) (k : ℕ) :
    ∀ S : Finset ℕ, S.card = k →
      base d S + V k - 2 * (k : ℝ) ≤
        (d + prob S) * fee S := by
  induction k with
  | zero =>
      intro S hk
      have he := Finset.card_eq_zero.mp hk
      subst S
      simp [V, prob, fee]
  | succ k ih =>
      intro S hk
      obtain ⟨a, T, he, ht, hmin⟩ := take_min hk
      subst S
      have ha : a ∉ T := by
        intro h
        exact (Nat.lt_irrefl a) (hmin a h)
      have h₁ := ih T ht
      have h₂ := fee_lower_aux k T (a + 1) ht
        (fun i hi => hmin i hi)
      have h₃ : V k ≤ p a * fee T := by
        have hh := mul_le_mul_of_nonneg_left h₂ (p_pos a).le
        calc
          V k = p a * ((2 : ℝ) ^ (a + 1) * V k) := by
            change V k = p a * (price a * V k)
            rw [← mul_assoc, mul_comm (p a), price_times_p, one_mul]
          _ ≤ p a * fee T := hh
      have hv : V (k + 1) = 2 * V k + 2 := by
        unfold V
        rw [pow_succ]
        ring
      rw [base_insert_min d hmin, prob_insert ha, fee_insert ha, hv]
      push_cast
      linarith only [h₁, h₃]

theorem internal_loss (d : ℝ) (S : Finset ℕ) :
    base d S + V S.card - 2 * (S.card : ℝ) ≤
      (d + prob S) * fee S :=
  internal_aux d S.card S rfl

theorem batch_step (d : ℝ) {A B : Finset ℕ}
    (hd : Disjoint A B) :
    base d (A ∪ B) + V A.card - 2 * (A.card : ℝ) ≤
      (d + prob (A ∪ B)) * fee A + base d B := by
  have h₁ := internal_loss d A
  have h₂ := cross_le hd
  rw [base_split d hd, prob_union hd]
  linarith only [h₁, h₂]

/-! Discrete supporting line and exact balancing. -/

lemma two_pow_linear (k : ℕ) :
    (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      push_cast
      have hk : 0 ≤ (k : ℝ) := by positivity
      linarith only [ih, hk]

theorem dyadic_support (q b : ℕ) :
    ((b : ℝ) + 1 - q) * (2 : ℝ) ^ q ≤ (2 : ℝ) ^ b := by
  by_cases h : q ≤ b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    push_cast
    have hh := mul_le_mul_of_nonneg_left (two_pow_linear k)
      (show 0 ≤ (2 : ℝ) ^ q by positivity)
    linarith only [hh]
  · have hh : (b : ℝ) + 1 ≤ q := by
      exact_mod_cast (show b + 1 ≤ q by omega)
    have h₁ : (b : ℝ) + 1 - q ≤ 0 := by
      linarith only [hh]
    exact le_trans
      (mul_nonpos_of_nonpos_of_nonneg h₁ (by positivity))
      (by positivity)

lemma line_one_le (q b : ℕ) : line q 1 b ≤ V b := by
  unfold line V
  push_cast
  linarith only [dyadic_support q b]

lemma line_at_q (q : ℕ) : line q 1 q = V q := by
  unfold line V
  push_cast
  ring

lemma line_at_succ (q : ℕ) : line q 1 (q + 1) = V (q + 1) := by
  unfold line V
  rw [pow_succ]
  push_cast
  ring

lemma line_add (q r b k : ℕ) :
    line q (r + 1) (b + k) = line q 1 b + line q r k := by
  unfold line
  push_cast
  ring

lemma line_zero_slope (r k : ℕ) :
    line 0 r k = 2 * (k : ℝ) := by
  simp only [line, Nat.cast_zero, pow_zero]
  ring

lemma line_nonpositive_empty (q r : ℕ) : line q r 0 ≤ 0 := by
  have h := line_one_le q 0
  have h₀ : line q 1 0 ≤ 0 := by
    simpa [V] using h
  have he : line q r 0 = (r : ℝ) * line q 1 0 := by
    unfold line
    push_cast
    ring
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h₀

lemma quotient_line (n r : ℕ) :
    line (n / r) r n = optimum n r := by
  have h :
      (n : ℝ) =
        (r : ℝ) * ((n / r : ℕ) : ℝ) + ((n % r : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n r).symm
  unfold line optimum
  rw [h]
  ring

/-!
  Adaptive policies.
  A batch is paid before its observation is available.
  Repeated tests and continued execution after a positive answer
  are allowed in the original policy.
-/

inductive Policy where
  | stop (answer : Option ℕ)
  | ask (Q : Finset ℕ) (next : Option ℕ → Policy)

def observe (Q : Finset ℕ) : Option ℕ → Option ℕ
  | none => none
  | some i => if i ∈ Q then some i else none

def output : Policy → Option ℕ → Option ℕ
  | .stop y, _ => y
  | .ask Q next, x => output (next (observe Q x)) x

def spend : Policy → Option ℕ → ℝ
  | .stop _, _ => 0
  | .ask Q next, x => fee Q + spend (next (observe Q x)) x

def Live (S : Finset ℕ) : Option ℕ → Prop
  | none => True
  | some i => i ∈ S

def Valid (P : Policy) (S : Finset ℕ) : Prop :=
  ∀ x, Live S x → output P x = x

def avg (d : ℝ) (S : Finset ℕ) (P : Policy) : ℝ :=
  d * spend P none + ∑ i ∈ S, p i * spend P (some i)

def score (n : ℕ) (P : Policy) : ℝ :=
  avg (tail n) (span 0 n) P

inductive Fits (N cap : ℕ) : ℕ → Policy → Prop where
  | stop {r : ℕ} (y : Option ℕ) :
      Fits N cap r (.stop y)
  | ask {r : ℕ} {Q : Finset ℕ} {next : Option ℕ → Policy}
      (legal : Q ⊆ range N)
      (small : Q.card ≤ cap)
      (kids : ∀ x, Fits N cap r (next x)) :
      Fits N cap (r + 1) (.ask Q next)

def node (A : Finset ℕ) (P : Policy) : Policy :=
  .ask A (fun x =>
    match x with
    | none => P
    | some i => .stop (some i))

inductive Chain : ℕ → Finset ℕ → Policy → Prop where
  | done (r : ℕ) : Chain r ∅ (.stop none)
  | step {r : ℕ} {A B : Finset ℕ} {P : Policy}
      (disj : Disjoint A B)
      (rest : Chain r B P) :
      Chain (r + 1) (A ∪ B) (node A P)

lemma spend_nonneg (P : Policy) (x : Option ℕ) :
    0 ≤ spend P x := by
  induction P generalizing x with
  | stop y => simp [spend]
  | ask Q next ih =>
      rw [spend]
      exact add_nonneg (fee_nonneg Q) (ih (observe Q x) x)

lemma chain_valid {r : ℕ} {S : Finset ℕ} {P : Policy}
    (h : Chain r S P) : Valid P S := by
  induction h with
  | done r =>
      intro x hx
      cases x with
      | none => rfl
      | some i => simp [Live] at hx
  | @step r A B P hd hr ih =>
      intro x hx
      cases x with
      | none =>
          simpa [node, output, observe] using ih none True.intro
      | some i =>
          change i ∈ A ∪ B at hx
          by_cases hi : i ∈ A
          · simp [node, output, observe, hi]
          · have hb : i ∈ B := (Finset.mem_union.mp hx).resolve_left hi
            simpa [node, output, observe, hi] using ih (some i) hb

/-!
  Reduction of an arbitrary adaptive policy.
  One chain works simultaneously for every live hypothesis.
-/

theorem valid_policy_chain_le
    {N cap r : ℕ} {P : Policy}
    (hf : Fits N cap r P) :
    ∀ S : Finset ℕ, Valid P S →
      ∃ U : Policy, Chain r S U ∧
        ∀ x, Live S x → spend U x ≤ spend P x := by
  induction hf with
  | @stop r y =>
      intro S hv
      have hy : y = none := hv none True.intro
      have hs : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hh : y = some i := hv (some i) hi
        rw [hy] at hh
        contradiction
      subst S
      refine ⟨.stop none, Chain.done r, ?_⟩
      intro x _
      simp [spend]
  | @ask r Q next legal small kids ih =>
      intro S hv
      let A := S ∩ Q
      let B := S \ Q
      have hd : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hi hj
        have hiq := (Finset.mem_inter.mp hi).2
        exact (Finset.mem_sdiff.mp hj).2 hiq
      have he : A ∪ B = S := by
        ext i
        simp only [A, B, Finset.mem_union, Finset.mem_inter,
          Finset.mem_sdiff]
        tauto
      have hab : A ⊆ Q := by
        intro i hi
        exact (Finset.mem_inter.mp hi).2
      have hcost := fee_mono hab
      have hv' : Valid (next none) B := by
        intro x hx
        cases x with
        | none =>
            simpa [output, observe] using hv none True.intro
        | some i =>
            change i ∈ B at hx
            obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hx
            simpa [output, observe, hn] using hv (some i) hs
      obtain ⟨U, hu, hle⟩ := ih none B hv'
      refine ⟨node A U, ?_, ?_⟩
      · rw [← he]
        exact Chain.step hd hu
      · intro x hx
        cases x with
        | none =>
            have hh := hle none True.intro
            simp only [node, spend, observe]
            exact add_le_add hcost hh
        | some i =>
            change i ∈ S at hx
            by_cases hq : i ∈ Q
            · have ha : i ∈ A := Finset.mem_inter.mpr ⟨hx, hq⟩
              have hn := spend_nonneg (next (some i)) (some i)
              simp [node, spend, observe, ha, hq]
              linarith only [hcost, hn]
            · have ha : i ∉ A := fun hi => hq (hab hi)
              have hb : i ∈ B := Finset.mem_sdiff.mpr ⟨hx, hq⟩
              have hh := hle (some i) hb
              simp [node, spend, observe, ha, hq]
              exact add_le_add hcost hh

lemma avg_mono {d : ℝ} (hd : 0 ≤ d)
    {S : Finset ℕ} {P U : Policy}
    (h : ∀ x, Live S x → spend U x ≤ spend P x) :
    avg d S U ≤ avg d S P := by
  unfold avg
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (h none True.intro) hd
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (h (some i) hi) (p_pos i).le

lemma avg_node (d : ℝ) {A B : Finset ℕ} (P : Policy)
    (hd : Disjoint A B) :
    avg d (A ∪ B) (node A P) =
      (d + prob (A ∪ B)) * fee A + avg d B P := by
  have ha :
      (∑ i ∈ A, p i * spend (node A P) (some i)) =
        prob A * fee A := by
    unfold prob
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp [node, spend, observe, hi]
  have hb :
      (∑ i ∈ B, p i * spend (node A P) (some i)) =
        prob B * fee A + ∑ i ∈ B, p i * spend P (some i) := by
    unfold prob
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hn : i ∉ A := fun hh => Finset.disjoint_left.mp hd hh hi
    simp [node, spend, observe, hn, mul_add]
  unfold avg
  rw [Finset.sum_union hd, ha, hb, prob_union hd]
  have he : spend (node A P) none = fee A + spend P none := by
    rfl
  rw [he]
  ring

/-! Lower bound for arbitrary chains and adaptive policies. -/

theorem chain_lower (d : ℝ) (q : ℕ)
    {r : ℕ} {S : Finset ℕ} {P : Policy}
    (hc : Chain r S P) :
    base d S + line q r S.card - 2 * (S.card : ℝ) ≤ avg d S P := by
  induction hc with
  | done r =>
      simpa [avg, spend] using line_nonpositive_empty q r
  | @step r A B P hd hr ih =>
      have hs := batch_step d hd
      have hl := line_one_le q A.card
      rw [avg_node d P hd, Finset.card_union_of_disjoint hd, line_add]
      push_cast
      linarith only [hs, hl, ih]

theorem policy_lower
    {n cap r : ℕ} {P : Policy}
    (hf : Fits n cap r P)
    (hv : Valid P (span 0 n))
    (q : ℕ) :
    line q r n ≤ score n P := by
  obtain ⟨U, hc, hle⟩ := valid_policy_chain_le hf (span 0 n) hv
  have h₁ := chain_lower (tail n) q hc
  rw [sequential_potential, span_card] at h₁
  have h₂ := avg_mono (tail_pos n).le hle
  unfold score
  linarith only [h₁, h₂]

theorem every_policy_ge_seq
    {n cap r : ℕ} {P : Policy}
    (hf : Fits n cap r P)
    (hv : Valid P (span 0 n)) :
    2 * (n : ℝ) ≤ score n P := by
  simpa only [line_zero_slope] using policy_lower hf hv 0

theorem every_policy_ge_optimum
    {n cap r : ℕ} {P : Policy}
    (hf : Fits n cap r P)
    (hv : Valid P (span 0 n)) :
    optimum n r ≤ score n P := by
  simpa only [quotient_line] using policy_lower hf hv (n / r)

/-!
  Constructive attainment.
  The policy consists of consecutive batches of length q or q+1.
  Empty batches are permitted.
-/

lemma balanced_exists (N cap q r : ℕ) :
    ∀ a n t : ℕ,
      n = r * q + t →
      t ≤ r →
      a + n ≤ N →
      q ≤ cap →
      (0 < t → q + 1 ≤ cap) →
      ∃ P : Policy,
        Fits N cap r P ∧
        Chain r (span a n) P ∧
        avg (tail (a + n)) (span a n) P = line q r n := by
  induction r with
  | zero =>
      intro a n t he ht _ _ _
      have ht0 : t = 0 := by omega
      have hn0 : n = 0 := by
        simpa only [Nat.zero_mul, Nat.zero_add, ht0] using he
      rw [hn0, span_zero]
      refine ⟨.stop none, Fits.stop none, Chain.done 0, ?_⟩
      simp [avg, spend, line]
  | succ r ih =>
      intro a n t he ht hn hq hqt
      rw [Nat.succ_mul] at he
      obtain ⟨b, u, hu, hbn, hbc, hbl, hut⟩ :
          ∃ b u : ℕ,
            u ≤ r ∧
            n = b + (r * q + u) ∧
            b ≤ cap ∧
            line q 1 b = V b ∧
            (0 < u → q + 1 ≤ cap) := by
        by_cases hz : t = 0
        · refine ⟨q, 0, by omega, by omega, hq, line_at_q q, ?_⟩
          intro h
          omega
        · refine ⟨q + 1, t - 1, by omega, by omega,
            hqt (by omega), line_at_succ q, ?_⟩
          intro _
          exact hqt (by omega)
      let k := r * q + u
      have hnk : n = b + k := hbn
      have hrest : a + b + k ≤ N := by omega
      obtain ⟨P, hf, hc, hv⟩ :=
        ih (a + b) k u rfl hu hrest hq hut
      let A := span a b
      let B := span (a + b) k
      have hd : Disjoint A B := span_disjoint a b k
      have hjoin : span a n = A ∪ B := by
        rw [hnk]
        exact span_split a b k
      have hlegal : A ⊆ range N := by
        intro i hi
        simp only [A, span, Finset.mem_Ico] at hi
        rw [Finset.mem_range]
        omega
      have hsmall : A.card ≤ cap := by
        simpa [A] using hbc
      have hmass : tail (a + n) + prob (A ∪ B) = tail a := by
        rw [← hjoin]
        exact (span_stats a n).1
      have hbatch : (tail (a + n) + prob (A ∪ B)) * fee A = V b := by
        rw [hmass]
        unfold A
        rw [fee_span]
        unfold tail
        have hpow : (2 : ℝ) ^ a ≠ 0 := by positivity
        rw [← mul_assoc, one_div, inv_mul_cancel₀ hpow, one_mul]
      have hlast : tail (a + n) = tail (a + b + k) := by
        rw [hnk, Nat.add_assoc]
      refine ⟨node A P, ?_, ?_, ?_⟩
      · unfold node
        apply Fits.ask hlegal hsmall
        intro x
        cases x with
        | none => exact hf
        | some i => exact Fits.stop (some i)
      · rw [hjoin]
        exact Chain.step hd hc
      · rw [hjoin, avg_node _ P hd, hbatch, hlast]
        change V b + avg (tail (a + b + k)) (span (a + b) k) P =
          line q (r + 1) n
        rw [hv, hnk, line_add, hbl]

def IsOptimal (n cap r : ℕ) (z : ℝ) : Prop :=
  (∃ P : Policy,
    Fits n cap r P ∧ Valid P (span 0 n) ∧ score n P = z) ∧
  (∀ P : Policy,
    Fits n cap r P → Valid P (span 0 n) → z ≤ score n P)

theorem exact_batch (n r : ℕ) (hr : 0 < r) :
    IsOptimal n n r (optimum n r) := by
  have he : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
  have ht := Nat.mod_lt n hr
  have hmul : n / r ≤ r * (n / r) := by
    calc
      n / r = 1 * (n / r) := (Nat.one_mul _).symm
      _ ≤ r * (n / r) := Nat.mul_le_mul_right _ hr
  have hq : n / r ≤ n := by omega
  have hqt : 0 < n % r → n / r + 1 ≤ n := by
    intro h
    omega
  obtain ⟨P, hf, hc, hv⟩ :=
    balanced_exists n n (n / r) r 0 n (n % r)
      he ht.le (by omega) hq hqt
  constructor
  · refine ⟨P, hf, chain_valid hc, ?_⟩
    unfold score
    simpa only [Nat.zero_add, quotient_line] using hv
  · intro U hu hvu
    exact every_policy_ge_optimum hu hvu

theorem exact_sequential (n : ℕ) :
    IsOptimal n 1 n (2 * (n : ℝ)) := by
  obtain ⟨P, hf, hc, hv⟩ :=
    balanced_exists n 1 1 n 0 n 0
      (by simp) (by omega) (by omega) (by omega)
      (by intro h; omega)
  constructor
  · refine ⟨P, hf, chain_valid hc, ?_⟩
    have hl : line 1 n n = 2 * (n : ℝ) := by
      simp only [line, Nat.cast_one, pow_one]
      ring
    unfold score
    simpa only [Nat.zero_add, hl] using hv
  · intro U hu hvu
    exact every_policy_ge_seq hu hvu

theorem excess_rounds (n r : ℕ) (h : n < r) :
    optimum n r = 2 * (n : ℝ) := by
  unfold optimum
  rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  norm_num

theorem one_round (n : ℕ) : optimum n 1 = V n := by
  have hm : n % 1 = 0 := by
    have ht : n % 1 < 1 := Nat.mod_lt n (by decide)
    omega
  unfold optimum V
  rw [hm, Nat.div_one]
  simp

/-! Finite mixtures, including zero-weight invalid policies. -/

theorem mixture_lower
    {ι : Type*} [Fintype ι]
    {n r : ℕ}
    (w : ι → ℝ) (P : ι → Policy)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1)
    (hgood : ∀ i, 0 < w i →
      Fits n n r (P i) ∧ Valid (P i) (span 0 n)) :
    optimum n r ≤ ∑ i, w i * score n (P i) := by
  calc
    optimum n r = ∑ i, w i * optimum n r := by
      rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ i, w i * score n (P i) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hz : w i = 0
      · simp [hz]
      · have hp := lt_of_le_of_ne (hw i) (Ne.symm hz)
        obtain ⟨hf, hv⟩ := hgood i hp
        exact mul_le_mul_of_nonneg_left
          (every_policy_ge_optimum hf hv) (hw i)

/-!
  Real exponential, tangent inequality, AM-GM,
  exact equality condition and strict monotonicity.
-/

def E (x : ℝ) : ℝ := Real.exp (x * Real.log 2)

def tangent (u x : ℝ) : ℝ :=
  E u * ((x - u) * Real.log 2 + 1)

lemma E_nat (k : ℕ) : E (k : ℝ) = (2 : ℝ) ^ k := by
  unfold E
  rw [Real.exp_natCast_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]

@[simp] lemma E_zero : E 0 = 1 := by
  simp [E]

lemma E_succ (k : ℕ) :
    E ((k : ℝ) + 1) = (2 : ℝ) ^ k * 2 := by
  simpa only [Nat.cast_add, Nat.cast_one, pow_succ]
    using E_nat (k + 1)

lemma tangent_le (u x : ℝ) : tangent u x ≤ E x := by
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp ((x - u) * Real.log 2))
    (Real.exp_pos (u * Real.log 2)).le
  have he :
      u * Real.log 2 + (x - u) * Real.log 2 =
        x * Real.log 2 := by
    ring
  rw [← Real.exp_add, he] at h
  exact h

lemma exp_strict_aux {y : ℝ} (hy : y ≠ 0) :
    y + 1 < Real.exp y := by
  have hn : Real.exp (y / 2) ≠ 1 := by
    intro h
    have he : Real.exp (y / 2) = Real.exp 0 := by
      simpa using h
    have hz := Real.exp_injective he
    apply hy
    linarith only [hz]
  have hs : 0 < (Real.exp (y / 2) - 1) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  have he : Real.exp y =
      Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  nlinarith only [hs, Real.add_one_le_exp (y / 2)]

lemma tangent_lt {u x : ℝ} (hne : x ≠ u) :
    tangent u x < E x := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : (x - u) * Real.log 2 ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hne) hlog.ne'
  have h := mul_lt_mul_of_pos_left
    (exp_strict_aux hn) (Real.exp_pos (u * Real.log 2))
  have he :
      u * Real.log 2 + (x - u) * Real.log 2 =
        x * Real.log 2 := by
    ring
  rw [← Real.exp_add, he] at h
  exact h

theorem amgm_dyadic
    {ι : Type*} (S : Finset ι) (b : ι → ℕ)
    (u : ℝ)
    (hs : (∑ i ∈ S, (b i : ℝ)) = (S.card : ℝ) * u) :
    (S.card : ℝ) * E u ≤ ∑ i ∈ S, (2 : ℝ) ^ (b i) := by
  calc
    (S.card : ℝ) * E u =
        ∑ i ∈ S, tangent u (b i : ℝ) := by
      unfold tangent
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_mul, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hs]
      ring
    _ ≤ ∑ i ∈ S, (2 : ℝ) ^ (b i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← E_nat]
      exact tangent_le _ _

lemma tangent_balance (q r t u : ℝ)
    (hu : r * u = r * q + t) :
    (r - t) * tangent u q + t * tangent u (q + 1) =
      r * E u := by
  unfold tangent
  linear_combination -E u * Real.log 2 * hu

theorem balanced_amgm (q : ℕ) (r t u : ℝ)
    (ht : 0 ≤ t) (htr : t < r)
    (hu : r * u = r * (q : ℝ) + t) :
    r * E u ≤ (r + t) * (2 : ℝ) ^ q ∧
    (r * E u = (r + t) * (2 : ℝ) ^ q ↔ t = 0) := by
  have hr : 0 < r := lt_of_le_of_lt ht htr
  have hb := tangent_balance (q : ℝ) r t u hu
  have h₁ := mul_le_mul_of_nonneg_left
    (tangent_le u (q : ℝ)) (sub_nonneg.mpr htr.le)
  have h₂ := mul_le_mul_of_nonneg_left
    (tangent_le u ((q : ℝ) + 1)) ht
  rw [E_nat] at h₁
  rw [E_succ] at h₂
  constructor
  · linarith only [hb, h₁, h₂]
  · constructor
    · intro he
      by_contra hn
      have hne : (q : ℝ) ≠ u := by
        intro h
        rw [h] at hu
        exact hn (by linarith only [hu])
      have hs := mul_lt_mul_of_pos_left
        (tangent_lt hne) (sub_pos.mpr htr)
      rw [E_nat] at hs
      linarith only [hb, hs, h₂, he]
    · intro hz
      subst t
      have he : u = (q : ℝ) := by
        apply mul_left_cancel₀ hr.ne'
        linarith only [hu]
      rw [he, E_nat]
      ring

theorem exact_gap (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    (r : ℝ) * (E ((n : ℝ) / r) - 1) / n ≤
      optimum n r / (2 * (n : ℝ)) ∧
    (optimum n r / (2 * (n : ℝ)) =
      (r : ℝ) * (E ((n : ℝ) / r) - 1) / n ↔ r ∣ n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht : (((n % r : ℕ) : ℝ)) < r := by
    exact_mod_cast Nat.mod_lt n hr
  have hdiv :
      (n : ℝ) =
        (r : ℝ) * ((n / r : ℕ) : ℝ) + ((n % r : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n r).symm
  have hu :
      (r : ℝ) * ((n : ℝ) / r) =
        (r : ℝ) * ((n / r : ℕ) : ℝ) + ((n % r : ℕ) : ℝ) := by
    rw [mul_div_cancel₀ _ hr'.ne']
    exact hdiv
  obtain ⟨ha, he⟩ := balanced_amgm (n / r)
    (r : ℝ) ((n % r : ℕ) : ℝ) ((n : ℝ) / r)
    (by positivity) ht hu
  have hopt :
      optimum n r / (2 * (n : ℝ)) =
        (((r : ℝ) + ((n % r : ℕ) : ℝ)) *
          (2 : ℝ) ^ (n / r) - r) / n := by
    unfold optimum
    field_simp
  rw [hopt]
  constructor
  · apply (div_le_div_iff_of_pos_right hn').mpr
    linarith only [ha]
  · constructor
    · intro h
      have hh := congrArg (fun z : ℝ => z * (n : ℝ)) h
      simp only [div_mul_cancel₀ _ hn'.ne'] at hh
      have hz := he.mp (by linarith only [hh])
      apply Nat.dvd_of_mod_eq_zero
      exact_mod_cast hz
    · intro h
      have hz : ((n % r : ℕ) : ℝ) = 0 := by
        exact_mod_cast Nat.mod_eq_zero_of_dvd h
      have hh := he.mpr hz
      congr 1
      linarith only [hh]

def continuousBound (n r : ℝ) : ℝ :=
  r * (E (n / r) - 1)

theorem continuousBound_strict
    {n r s : ℝ} (hn : 0 < n) (hr : 0 < r) (hrs : r < s) :
    continuousBound n s < continuousBound n r := by
  have hs : 0 < s := lt_trans hr hrs
  let u := n / s
  let x := n / r
  have hu : s * u = n := by
    unfold u
    exact mul_div_cancel₀ _ hs.ne'
  have hx : r * x = n := by
    unfold x
    exact mul_div_cancel₀ _ hr.ne'
  have hu0 : 0 < u := div_pos hn hs
  have h₁ := mul_le_mul_of_nonneg_left (tangent_le u x) hr.le
  have h₂ := mul_lt_mul_of_pos_left
    (tangent_lt (show (0 : ℝ) ≠ u from hu0.ne))
    (sub_pos.mpr hrs)
  rw [E_zero] at h₂
  have hb :
      r * tangent u x + (s - r) * tangent u 0 = s * E u := by
    unfold tangent
    linear_combination E u * Real.log 2 * (hx - hu)
  change s * (E u - 1) < r * (E x - 1)
  linarith only [h₁, h₂, hb]

/-! Exact certified numerical counterexamples. -/

theorem smith_counterexample :
    (206 : ℚ) / 19 < 215 / 19 := by
  norm_num

theorem equal_ratio_counterexample :
    (43 : ℚ) / 5 < 53 / 5 := by
  norm_num

theorem m12_r2 : optimum 11 2 = 188 := by
  norm_num [optimum]

theorem m12_r3 : optimum 11 3 = 74 := by
  norm_num [optimum]

theorem m2_all_rounds (r : ℕ) (hr : 0 < r) :
    optimum 1 r = 2 := by
  by_cases h : r = 1
  · subst r
    norm_num [optimum]
  · have hh : 1 < r := by omega
    rw [excess_rounds 1 r hh]
    norm_num

/-!
  DRD terminal cells and pairwise compatibility.
-/

namespace DRD

abbrev Region (H : Type*) := Set H

def Terminal {H : Type*} (D : Set (Region H)) (S : Set H) : Prop :=
  ∃ U ∈ D, S ⊆ U

def PairwiseCompatible {H : Type*}
    (D : Set (Region H)) (S : Set H) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ U ∈ D, x ∈ U ∧ y ∈ U

def Conformal {H : Type*} (D : Set (Region H)) : Prop :=
  ∀ S : Set H, PairwiseCompatible D S → Terminal D S

theorem terminal_implies_pairs {H : Type*}
    {D : Set (Region H)} {S : Set H}
    (h : Terminal D S) : PairwiseCompatible D S := by
  obtain ⟨U, hU, hs⟩ := h
  intro x hx y hy
  exact ⟨U, hU, hs hx, hs hy⟩

theorem conformal_iff {H : Type*}
    {D : Set (Region H)} (hc : Conformal D) (S : Set H) :
    Terminal D S ↔ PairwiseCompatible D S :=
  ⟨terminal_implies_pairs, hc S⟩

def triangle : Set (Region (Fin 3)) :=
  {U | ∃ z : Fin 3, U = {x | x ≠ z}}

theorem triangle_pairwise :
    PairwiseCompatible triangle Set.univ := by
  intro x _ y _
  have hz : ∃ z : Fin 3, x ≠ z ∧ y ≠ z := by
    fin_cases x <;> fin_cases y <;> decide
  obtain ⟨z, hx, hy⟩ := hz
  exact ⟨{i | i ≠ z}, ⟨z, rfl⟩, hx, hy⟩

theorem triangle_not_terminal :
    ¬ Terminal triangle Set.univ := by
  rintro ⟨U, ⟨z, rfl⟩, hs⟩
  have hz := hs (Set.mem_univ z)
  exact hz rfl

theorem triangle_counterexample :
    PairwiseCompatible triangle Set.univ ∧
    ¬ Terminal triangle Set.univ :=
  ⟨triangle_pairwise, triangle_not_terminal⟩

theorem whole_region_terminal {H : Type*} (S : Set H) :
    Terminal ({Set.univ} : Set (Region H)) S := by
  exact ⟨Set.univ, rfl, Set.subset_univ S⟩

end DRD

/-!
  Truncation of a monotone submodular function.
  Submodularity is stated in diminishing-returns form.
-/

namespace Coverage

def MonoSet {ι : Type*} (f : Finset ι → ℝ) : Prop :=
  ∀ A B, A ⊆ B → f A ≤ f B

def Diminishing {ι : Type*} [DecidableEq ι]
    (f : Finset ι → ℝ) : Prop :=
  ∀ A B, A ⊆ B → ∀ e, e ∉ B →
    f (insert e B) - f B ≤ f (insert e A) - f A

def truncated {ι : Type*} (f : Finset ι → ℝ) (θ : ℝ)
    (A : Finset ι) : ℝ :=
  min (f A) θ

theorem truncated_mono {ι : Type*}
    {f : Finset ι → ℝ} (hm : MonoSet f) (θ : ℝ) :
    MonoSet (truncated f θ) := by
  intro A B h
  exact min_le_min (hm A B h) le_rfl

lemma truncated_gain {a b θ : ℝ} (h : a ≤ b) :
    min b θ - min a θ = min (b - a) (max 0 (θ - a)) := by
  rcases le_total a θ with ha | ha
  · rw [min_eq_left ha, max_eq_right (sub_nonneg.mpr ha)]
    rcases le_total b θ with hb | hb
    · have hsub : b - a ≤ θ - a := by
        linarith only [hb]
      rw [min_eq_left hb, min_eq_left hsub]
    · have hsub : θ - a ≤ b - a := by
        linarith only [hb]
      rw [min_eq_right hb, min_eq_right hsub]
  · have hb : θ ≤ b := le_trans ha h
    have h₁ : θ - a ≤ 0 := sub_nonpos.mpr ha
    have h₂ : 0 ≤ b - a := sub_nonneg.mpr h
    rw [min_eq_right ha, min_eq_right hb,
      max_eq_left h₁, min_eq_right h₂, sub_self]

theorem truncated_diminishing
    {ι : Type*} [DecidableEq ι]
    {f : Finset ι → ℝ} (hm : MonoSet f)
    (hd : Diminishing f) (θ : ℝ) :
    Diminishing (truncated f θ) := by
  intro A B hab e he
  unfold truncated
  rw [truncated_gain (hm B (insert e B) (Finset.subset_insert e B)),
      truncated_gain (hm A (insert e A) (Finset.subset_insert e A))]
  apply min_le_min (hd A B hab e he)
  exact max_le_max le_rfl (sub_le_sub_left (hm A B hab) θ)

theorem saturation {ι : Type*}
    {f : Finset ι → ℝ} (hm : MonoSet f)
    {A B : Finset ι} (hab : A ⊆ B)
    {θ : ℝ} (hθ : θ ≤ f A) :
    truncated f θ A = truncated f θ B := by
  unfold truncated
  rw [min_eq_right hθ, min_eq_right (le_trans hθ (hm A B hab))]

end Coverage

/-!
  Metric reduction over a fixed policy class.

  E indexes elementary distances.
  use π e is the expected multiplicity of elementary distance e
  under a fixed policy π, including its fixed tour orders.

  The embedding distribution is external input.
-/

namespace Metric

variable {T E P : Type*} [Fintype T] [Fintype E]

def cost (use : P → E → ℝ) (d : E → ℝ) (π : P) : ℝ :=
  ∑ e, use π e * d e

def mean (w : T → ℝ) (f : T → ℝ) : ℝ :=
  ∑ t, w t * f t

structure Embedding (T E : Type*) [Fintype T] where
  w : T → ℝ
  d : E → ℝ
  D : T → E → ℝ
  alpha : ℝ
  weight_nonneg : ∀ t, 0 ≤ w t
  weight_sum : ∑ t, w t = 1
  alpha_nonneg : 0 ≤ alpha
  nonnegative : ∀ e, 0 ≤ d e
  dominates : ∀ t e, d e ≤ D t e
  stretch : ∀ e, (∑ t, w t * D t e) ≤ alpha * d e

lemma cost_mono
    (use : P → E → ℝ)
    (hu : ∀ π e, 0 ≤ use π e)
    (π : P) {d D : E → ℝ} (h : ∀ e, d e ≤ D e) :
    cost use d π ≤ cost use D π := by
  unfold cost
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_left (h e) (hu π e)

lemma mean_mono
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    {f g : T → ℝ} (h : ∀ t, f t ≤ g t) :
    mean w f ≤ mean w g := by
  unfold mean
  apply Finset.sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (h t) (hw t)

theorem fixed_policy_stretch
    (F : Embedding T E)
    (use : P → E → ℝ) (hu : ∀ π e, 0 ≤ use π e)
    (π : P) :
    mean F.w (fun t => cost use (F.D t) π) ≤
      F.alpha * cost use F.d π := by
  calc
    mean F.w (fun t => cost use (F.D t) π) =
        ∑ e, use π e * (∑ t, F.w t * F.D t e) := by
      unfold mean cost
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ ∑ e, use π e * (F.alpha * F.d e) := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (F.stretch e) (hu π e)
    _ = F.alpha * cost use F.d π := by
      unfold cost
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring

theorem expected_optimum
    (F : Embedding T E)
    (use : P → E → ℝ) (hu : ∀ π e, 0 ≤ use π e)
    (πd : P) (πT : T → P)
    (hopt : ∀ t π, cost use (F.D t) (πT t) ≤
      cost use (F.D t) π) :
    mean F.w (fun t => cost use (F.D t) (πT t)) ≤
      F.alpha * cost use F.d πd := by
  exact le_trans
    (mean_mono F.w F.weight_nonneg (fun t => hopt t πd))
    (fixed_policy_stretch F use hu πd)

theorem algorithm_transfer
    (F : Embedding T E)
    (use : P → E → ℝ) (hu : ∀ π e, 0 ≤ use π e)
    (πd : P) (πT alg : T → P)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hopt : ∀ t π, cost use (F.D t) (πT t) ≤
      cost use (F.D t) π)
    (halg : ∀ t, cost use (F.D t) (alg t) ≤
      ρ * cost use (F.D t) (πT t)) :
    mean F.w (fun t => cost use F.d (alg t)) ≤
      ρ * F.alpha * cost use F.d πd := by
  calc
    mean F.w (fun t => cost use F.d (alg t)) ≤
        mean F.w (fun t => cost use (F.D t) (alg t)) := by
      apply mean_mono F.w F.weight_nonneg
      intro t
      exact cost_mono use hu (alg t) (F.dominates t)
    _ ≤ mean F.w (fun t => ρ * cost use (F.D t) (πT t)) :=
      mean_mono F.w F.weight_nonneg halg
    _ = ρ * mean F.w (fun t => cost use (F.D t) (πT t)) := by
      unfold mean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ ρ * F.alpha * cost use F.d πd := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (expected_optimum F use hu πd πT hopt) hρ

end Metric

/-!
  Closed tree tours in a recursive terminal-order model.

  A pruned rooted binary tree contains precisely the branches
  needed to reach its terminals. Unary and higher-degree nodes
  can be represented using zero-length connecting edges.

  At a split, a Boolean word encodes the interleaving of the
  two terminal orders. Each maximal run in a child contributes
  one entry and one exit across that child's connecting edge.
-/

namespace TreeTour

abbrev Length := {x : ℝ // 0 ≤ x}

inductive T where
  | leaf
  | fork (l r : Length) (a b : T)

def weight : T → ℝ
  | .leaf => 0
  | .fork l r a b => weight a + weight b + l.val + r.val

def extra : T → ℕ
  | .leaf => 0
  | .fork _ _ a b => extra a + extra b + 1

def visits (b : Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => (if x = b then 1 else 0) + visits b xs

def runs (b : Bool) : Bool → List Bool → ℕ
  | _, [] => 0
  | prev, x :: xs =>
      (if x = b ∧ prev ≠ b then 1 else 0) + runs b x xs

lemma runs_positive (b : Bool) (xs : List Bool)
    (h : 0 < visits b xs) :
    1 ≤ runs b (!b) xs := by
  induction xs with
  | nil => simp [visits] at h
  | cons x xs ih =>
      by_cases hx : x = b
      · subst x
        cases b <;> simp [runs]
      · have hv : 0 < visits b xs := by
          simpa [visits, hx] using h
        have he : x = !b := by
          cases x <;> cases b <;> simp_all
        rw [runs]
        have hh := ih hv
        rw [he]
        omega

lemma visits_block (b x : Bool) (n : ℕ) (xs : List Bool) :
    visits b (List.replicate n x ++ xs) =
      (if x = b then n else 0) + visits b xs := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append, visits, ih]
      split_ifs <;> omega

lemma runs_block (b prev x : Bool) (n : ℕ) (xs : List Bool) :
    runs b prev (List.replicate (n + 1) x ++ xs) =
      (if x = b ∧ prev ≠ b then 1 else 0) + runs b x xs := by
  induction n generalizing prev with
  | zero =>
      simp [runs]
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append, runs, ih x]
      simp

def depthFirst (a b : T) : List Bool :=
  List.replicate (extra a + 1) true ++
  List.replicate (extra b + 1) false

lemma dfs_visits_left (a b : T) :
    visits true (depthFirst a b) = extra a + 1 := by
  unfold depthFirst
  rw [visits_block]
  have h :
      visits true (List.replicate (extra b + 1) false) = 0 := by
    simpa [visits] using visits_block true false (extra b + 1) []
  simp [h]

lemma dfs_visits_right (a b : T) :
    visits false (depthFirst a b) = extra b + 1 := by
  unfold depthFirst
  rw [visits_block]
  have h :
      visits false (List.replicate (extra b + 1) false) =
        extra b + 1 := by
    simpa [visits] using visits_block false false (extra b + 1) []
  simp [h]

lemma dfs_runs_left (a b : T) :
    runs true false (depthFirst a b) = 1 := by
  unfold depthFirst
  rw [runs_block]
  have h :
      runs true true (List.replicate (extra b + 1) false) = 0 := by
    simpa [runs] using runs_block true true false (extra b) []
  simp [h]

lemma dfs_runs_right (a b : T) :
    runs false true (depthFirst a b) = 1 := by
  unfold depthFirst
  rw [runs_block]
  have h :
      runs false true (List.replicate (extra b + 1) false) = 1 := by
    simpa [runs] using runs_block false true false (extra b) []
  simp [h]

inductive Tour : T → ℝ → Prop where
  | leaf : Tour .leaf 0
  | fork {a b : T} {u v : ℝ}
      (l r : Length) (xs : List Bool)
      (ha : Tour a u) (hb : Tour b v)
      (hl : visits true xs = extra a + 1)
      (hr : visits false xs = extra b + 1) :
      Tour (.fork l r a b)
        (u + v + 2 *
          (l.val * (runs true false xs : ℝ) +
           r.val * (runs false true xs : ℝ)))

theorem tour_lower {t : T} {z : ℝ} (h : Tour t z) :
    2 * weight t ≤ z := by
  induction h with
  | leaf => simp [weight]
  | @fork a b u v l r xs ha hb hl hr iha ihb =>
      have h₁ : 1 ≤ runs true false xs := by
        apply runs_positive true xs
        omega
      have h₂ : 1 ≤ runs false true xs := by
        apply runs_positive false xs
        omega
      have h₃ : (1 : ℝ) ≤ (runs true false xs : ℝ) := by
        exact_mod_cast h₁
      have h₄ : (1 : ℝ) ≤ (runs false true xs : ℝ) := by
        exact_mod_cast h₂
      have h₅ := mul_le_mul_of_nonneg_left h₃ l.property
      have h₆ := mul_le_mul_of_nonneg_left h₄ r.property
      rw [weight]
      linarith only [iha, ihb, h₅, h₆]

theorem dfs_attains (t : T) : Tour t (2 * weight t) := by
  induction t with
  | leaf =>
      simpa [weight] using Tour.leaf
  | fork l r a b iha ihb =>
      have h := Tour.fork l r (depthFirst a b) iha ihb
        (dfs_visits_left a b) (dfs_visits_right a b)
      rw [dfs_runs_left, dfs_runs_right] at h
      rw [weight]
      convert h using 1
      push_cast
      ring

theorem tree_tsp_exact (t : T) :
    Tour t (2 * weight t) ∧
    ∀ z : ℝ, Tour t z → 2 * weight t ≤ z := by
  exact ⟨dfs_attains t, fun _ h => tour_lower h⟩

end TreeTour

end BatchDrd.Core
end
