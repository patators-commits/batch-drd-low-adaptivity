module

public import BatchDrd.Defs
public import BatchDrd.Core

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace BatchDrd

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000






theorem splitTot (f : ℕ → ℝ) {A S : Batch} (h : A ⊆ S) :
    tot f S = tot f A + tot f (S \ A) := by
  unfold tot
  rw [add_comm, Finset.sum_sdiff h]

theorem tot_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (S : Batch) :
    0 ≤ tot f S := Finset.sum_nonneg fun i _ => hf i

theorem spend_nonneg {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    (P : Policy) (x : Option ℕ) : 0 ≤ genSpend c P x := by
  induction P with
  | stop => simp [genSpend]
  | ask Q next ih =>
    exact add_nonneg (tot_nonneg hc Q) (ih (observe Q x))

theorem path_good {n b r : ℕ} {P : Policy} (h : Fits n b r P) :
    Good n b r (path P) := by
  induction h with
  | stop => simp [path, Good]
  | @ask r Q next legal small kids ih =>
    obtain ⟨hl, hb⟩ := ih none
    constructor
    · simp only [path, List.length_cons]
      omega
    · intro B hB
      rcases List.mem_cons.mp hB with e | e
      · subst B
        exact ⟨legal, small⟩
      · exact hb B e

theorem path_cover {P : Policy} {S : Batch} (h : Valid P S) :
    S ⊆ cover (path P) := by
  induction P generalizing S with
  | stop y =>
    intro i hi
    have e := h none trivial
    have f := h (some i) hi
    simp [output] at e f
    exact False.elim (by rw [e] at f; contradiction)
  | ask Q next ih =>
    have hv : Valid (next none) (S \ Q) := by
      intro x hx
      cases x with
      | none => simpa [output, observe] using h none trivial
      | some i =>
        obtain ⟨hi, hn⟩ := mem_sdiff.mp hx
        simpa [output, observe, hn] using h (some i) hi
    intro i hi
    by_cases hq : i ∈ Q
    · exact mem_union.mpr (Or.inl hq)
    · exact mem_union.mpr (Or.inr
        (ih none hv (mem_sdiff.mpr ⟨hi, hq⟩)))

theorem clean_good {n b r : ℕ} {L : List Batch}
    (h : Good n b r L) (S : Batch) :
    Good n b r (clean S L) := by
  induction L generalizing S r with
  | nil => simp [Good, clean]
  | cons B L ih =>
    obtain ⟨hl, hb⟩ := h
    have hB := hb B (by simp)
    have ht : Good n b L.length L := by
      exact ⟨le_rfl, fun C hC => hb C (by simp [hC])⟩
    obtain ⟨htl, htb⟩ := ih ht (S \ B)
    constructor
    · simp only [clean, List.length_cons] at *
      omega
    · intro C hC
      rcases List.mem_cons.mp hC with e | e
      · subst C
        exact ⟨Subset.trans inter_subset_left hB.1,
          (card_le_card inter_subset_left).trans hB.2⟩
      · exact htb C e

theorem clean_chain {S : Batch} {L : List Batch}
    (h : S ⊆ cover L) : Chain S (clean S L) := by
  induction L generalizing S with
  | nil =>
    simpa [clean, Chain, cover] using h
  | cons B L ih =>
    have hs : S \ B ⊆ cover L := by
      intro i hi
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (h hi)).resolve_left hn
    have e : S \ (B ∩ S) = S \ B := by
      ext i
      simp only [mem_sdiff, mem_inter]
      constructor
      · rintro ⟨hs, hn⟩
        exact ⟨hs, fun hb => hn ⟨hb, hs⟩⟩
      · rintro ⟨hs, hn⟩
        exact ⟨hs, fun h => hn h.1⟩
    simp only [clean, Chain, e]
    exact ⟨inter_subset_right, ih hs⟩

theorem spine_fits {n b r : ℕ} {L : List Batch}
    (h : Good n b r L) : Fits n b r (spinePolicy L) := by
  induction L generalizing r with
  | nil => exact Fits.stop _
  | cons B L ih =>
    obtain ⟨hl, hb⟩ := h
    have hB := hb B (by simp)
    cases r with
    | zero => simp at hl
    | succ r =>
      refine Fits.ask hB.1 hB.2 ?_
      intro x
      cases x with
      | some i => exact Fits.stop _
      | none =>
        apply ih
        exact ⟨by simpa using hl, fun C hC => hb C (by simp [hC])⟩

theorem spine_valid {S : Batch} {L : List Batch}
    (h : Chain S L) : Valid (spinePolicy L) S := by
  induction L generalizing S with
  | nil =>
    change S = ∅ at h
    subst S
    intro x hx
    cases x <;> simp_all [Live, spinePolicy, output]
  | cons B L ih =>
    obtain ⟨_, ht⟩ := h
    intro x hx
    cases x with
    | none =>
      simpa [spinePolicy, output, observe] using ih ht none trivial
    | some i =>
      by_cases hi : i ∈ B
      · simp [spinePolicy, output, observe, hi]
      · simpa [spinePolicy, output, observe, hi] using
          ih ht (some i) (mem_sdiff.mpr ⟨hx, hi⟩)

theorem clean_spend {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    (P : Policy) (S : Batch) (x : Option ℕ) (hx : Live S x) :
    genSpend c (spinePolicy (clean S (path P))) x ≤ genSpend c P x := by
  induction P generalizing S x with
  | stop => simp [path, clean, spinePolicy, genSpend]
  | ask Q next ih =>
    have hq : tot c (Q ∩ S) ≤ tot c Q :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left (fun i _ _ => hc i)
    cases x with
    | none =>
      simpa [path, clean, spinePolicy, genSpend, observe] using
        add_le_add hq (ih none (S \ Q) none trivial)
    | some i =>
      change i ∈ S at hx
      by_cases hi : i ∈ Q
      · simpa [path, clean, spinePolicy, genSpend, observe, hi, hx] using
          add_le_add hq (spend_nonneg hc (next (some i)) (some i))
      · simpa [path, clean, spinePolicy, genSpend, observe, hi] using
          add_le_add hq (ih none (S \ Q) (some i)
            (mem_sdiff.mpr ⟨hx, hi⟩))

theorem reduction {c w : ℕ → ℝ} {q : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i) (hq : 0 ≤ q)
    {n b r : ℕ} {P : Policy} (hf : Fits n b r P)
    (hv : Valid P (range n)) :
    Good n b r (path P) ∧ range n ⊆ cover (path P) ∧
    Good n b r (clean (range n) (path P)) ∧
    Chain (range n) (clean (range n) (path P)) ∧
    Fits n b r (spinePolicy (clean (range n) (path P))) ∧
    Valid (spinePolicy (clean (range n) (path P))) (range n) ∧
    genScore c w q n (spinePolicy (clean (range n) (path P))) ≤
      genScore c w q n P := by
  have hg := path_good hf
  have hcov := path_cover hv
  have hg' := clean_good hg (range n)
  have hh := clean_chain hcov
  refine ⟨hg, hcov, hg', hh, spine_fits hg', spine_valid hh, ?_⟩
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (clean_spend hc P (range n) none trivial) hq
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (clean_spend hc P (range n) (some i) hi) (hw i)

theorem capacity {n b r : ℕ} {L : List Batch} (h : Good n b r L) :
    (cover L).card ≤ r * b := by
  induction L generalizing r with
  | nil => simp [cover]
  | cons B L ih =>
    obtain ⟨hl, hb⟩ := h
    cases r with
    | zero => simp at hl
    | succ r =>
      have ht : Good n b r L :=
        ⟨by simpa using hl, fun C hC => hb C (by simp [hC])⟩
      have hB := (hb B (by simp)).2
      change (B ∪ cover L).card ≤ (r + 1) * b
      rw [Nat.succ_mul]
      exact (card_union_le _ _).trans
        (by have := ih ht; omega)

theorem E_step (c w : ℕ → ℝ) (q : ℝ) (S B : Batch) (L : List Batch) :
    E c w q S (spinePolicy (B :: L)) =
      (q + tot w S) * tot c B + E c w q (S \ B) (spinePolicy L) := by
  have hs (i : ℕ) :
      genSpend c (spinePolicy (B :: L)) (some i) =
        tot c B + if i ∉ B then genSpend c (spinePolicy L) (some i) else 0 := by
    by_cases hi : i ∈ B <;> simp [spinePolicy, genSpend, observe, hi]
  have hn : genSpend c (spinePolicy (B :: L)) none =
      tot c B + genSpend c (spinePolicy L) none := rfl
  have hf : S.filter (fun i => i ∉ B) = S \ B := by
    ext i
    simp
  unfold E
  simp only [hn, hs, mul_add, mul_ite, mul_zero, sum_add_distrib]
  rw [← sum_filter, hf, ← sum_mul]
  unfold tot
  ring

theorem E_nil (c w : ℕ → ℝ) (q : ℝ) (S : Batch) :
    E c w q S (spinePolicy []) = 0 := by
  simp [E, spinePolicy, genSpend]

def savings {r : ℕ} (c w : ℕ → ℝ) (B : Fin r → Batch) : ℝ :=
  ∑ j : Fin r, ∑ l : Fin r,
    if l < j then tot w (B l) * tot c (B j) else 0

theorem block_identity (c w : ℕ → ℝ) (q : ℝ) {r : ℕ}
    (S : Batch) (B : Fin r → Batch) (h : Blocks S B) :
    (∑ j, tot c (B j)) = tot c S ∧
    Chain S (List.ofFn B) ∧
    E c w q S (spinePolicy (List.ofFn B)) =
      (q + tot w S) * tot c S - savings c w B := by
  induction r generalizing S with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨j, _⟩ := h.2.1 i hi
      exact Fin.elim0 j
    subst S
    simp [savings, tot, Chain, E_nil]
  | succ r ih =>
    let D : Fin r → Batch := fun j => B j.succ
    have hD : Blocks (S \ B 0) D := by
      refine ⟨?_, ?_, ?_⟩
      · intro j i hi
        exact mem_sdiff.mpr ⟨h.1 j.succ hi,
          fun hn => Finset.disjoint_left.mp
            (h.2.2 j.succ 0 (Fin.succ_ne_zero j)) hi hn⟩
      · intro i hi
        obtain ⟨hs, hn⟩ := mem_sdiff.mp hi
        obtain ⟨j, hj⟩ := h.2.1 i hs
        revert hj
        refine Fin.cases
          (motive := fun j => i ∈ B j → ∃ k : Fin r, i ∈ D k)
          ?_ ?_ j
        · exact fun hk => False.elim (hn hk)
        · intro k hk
          exact ⟨k, hk⟩
      · intro j l hj
        exact h.2.2 _ _ (fun e => hj (Fin.succ_injective _ e))
    obtain ⟨ht, hch, he⟩ := ih (S \ B 0) D hD
    have hs :
        savings c w B = tot w (B 0) * tot c (S \ B 0) + savings c w D := by
      rw [← ht]
      simp [savings, Fin.sum_univ_succ, D, Finset.sum_add_distrib,
        Finset.mul_sum]
    have hc := splitTot c (h.1 0)
    have hw := splitTot w (h.1 0)
    constructor
    · rw [Fin.sum_univ_succ]
      exact (congrArg (fun x => tot c (B 0) + x) ht).trans hc.symm
    rw [List.ofFn_succ]
    refine ⟨⟨h.1 0, hch⟩, ?_⟩
    change E c w q S (spinePolicy (B 0 :: List.ofFn D)) = _
    rw [E_step, he, hs, hc, hw]
    ring

theorem span_zero (n : ℕ) : span 0 n = range n := by
  ext i
  simp [span]

theorem score_eq (n : ℕ) (P : Policy) :
    score n P = genScore price p (tail n) n P := by
  simp [score, spend, genScore, E, span_zero]

theorem price_pos (i : ℕ) : 0 < price i := by
  unfold price
  positivity

theorem p_pos (i : ℕ) : 0 < p i := by
  exact div_pos zero_lt_one (price_pos i)

theorem tail_pos (i : ℕ) : 0 < tail i := by
  unfold tail
  positivity

theorem fee_prefix (a : ℕ) :
    tot price (range a) = 2 * ((2 : ℝ) ^ a - 1) := by
  induction a with
  | zero => simp [tot]
  | succ a ih =>
    unfold tot at *
    rw [sum_range_succ, ih, price, pow_succ]
    ring

theorem weight_prefix (a : ℕ) :
    tail a + tot p (range a) = 1 := by
  induction a with
  | zero => simp [tot, tail]
  | succ a ih =>
    have h : tail (a + 1) + p a = tail a := by
      unfold tail p price
      rw [pow_succ]
      have hn : (2 : ℝ) ^ a ≠ 0 := by positivity
      field_simp
      <;> ring
    unfold tot at *
    rw [sum_range_succ]
    linarith

theorem cheapest_prefix (f : ℕ → ℝ) (hf : Monotone f)
    (A : Batch) (a : ℕ) (ha : A.card = a) :
    tot f (range a) ≤ tot f A := by
  let U := range a
  let T := U ∩ A
  have hU : T ⊆ U := inter_subset_left
  have hA : T ⊆ A := inter_subset_right
  have hc : (U \ T).card = (A \ T).card := by
    rw [card_sdiff_of_subset hU, card_sdiff_of_subset hA, ha]
    simp [U]
  have hlo : tot f (U \ T) ≤ ∑ _i ∈ U \ T, f a := by
    exact sum_le_sum fun i hi =>
      hf (Nat.le_of_lt (mem_range.mp (mem_sdiff.mp hi).1))
  have hhi : (∑ _i ∈ A \ T, f a) ≤ tot f (A \ T) := by
    apply sum_le_sum
    intro i hi
    apply hf
    by_contra h
    have hu : i ∈ U := mem_range.mpr (by omega)
    exact (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨hu, (mem_sdiff.mp hi).1⟩)
  have he : (∑ _i ∈ U \ T, f a) = ∑ _i ∈ A \ T, f a := by
    simp only [sum_const, hc]
  change tot f U ≤ tot f A
  rw [splitTot f hU, splitTot f hA]
  exact add_le_add le_rfl (hlo.trans (he.le.trans hhi))

theorem prefix_bounds (A : Batch) (a : ℕ) (ha : A.card = a) :
    tot price (range a) ≤ tot price A ∧ tot p A ≤ tot p (range a) := by
  have hm : Monotone price := by
    intro i j hij
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.succ_le_succ hij)
  have hp : Monotone (fun i => -p i) := by
    intro i j hij
    exact neg_le_neg (one_div_le_one_div_of_le (price_pos i) (hm hij))
  refine ⟨cheapest_prefix price hm A a ha, ?_⟩
  have hh := cheapest_prefix (fun i => -p i) hp A a ha
  simpa [tot, sum_neg_distrib] using hh

def unitCost (k : ℕ) : ℝ := 2 * ((2 : ℝ) ^ k - 1)

def plane (m k r : ℕ) : ℝ :=
  2 * ((((r : ℝ) + k - (r : ℝ) * m) * (2 : ℝ) ^ m) - r)

theorem plane_step (m k t r : ℕ) :
    plane m (k + t) (r + 1) = plane m k 1 + plane m t r := by
  unfold plane
  push_cast
  ring

theorem plane_tangent (m k : ℕ) : plane m k 1 ≤ unitCost k := by
  have hg (t : ℕ) : 1 + (t : ℝ) ≤ (2 : ℝ) ^ t := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ]
      push_cast
      have ht : 0 ≤ (t : ℝ) := by positivity
      linarith
  unfold plane unitCost
  push_cast
  by_cases h : m ≤ k
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    push_cast
    have hp := mul_le_mul_of_nonneg_left (hg t)
      (show 0 ≤ (2 : ℝ) ^ m by positivity)
    linarith
  · have hk : (k : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show k + 1 ≤ m by omega)
    have ht : (1 + (k : ℝ) - m) * (2 : ℝ) ^ m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hp : 0 ≤ (2 : ℝ) ^ k := by positivity
    linarith

theorem plane_exact (m k : ℕ) (h : k = m ∨ k = m + 1) :
    plane m k 1 = unitCost k := by
  rcases h with h | h
  · subst k
    unfold plane unitCost
    push_cast
    ring
  · subst k
    unfold plane unitCost
    rw [pow_succ]
    push_cast
    ring

theorem segment_fee (a k : ℕ) :
    tail a * (tot price (range (a + k)) - tot price (range a)) =
      unitCost k := by
  rw [fee_prefix, fee_prefix, pow_add]
  unfold tail unitCost
  have hn : (2 : ℝ) ^ a ≠ 0 := by positivity
  field_simp
  <;> ring

def debt (n a : ℕ) (S : Batch) : ℝ :=
  tot price (range n) - tot price S - tot price (range a)

def remWeight (n : ℕ) (S : Batch) : ℝ := tail n + tot p S

theorem state_bounds {n a : ℕ} {S : Batch}
    (hs : S ⊆ range n) (ha : a + S.card = n) :
    0 ≤ debt n a S ∧ tail a ≤ remWeight n S := by
  have hc : (range n \ S).card = a := by
    rw [card_sdiff_of_subset hs, card_range]
    omega
  obtain ⟨h₁, h₂⟩ := prefix_bounds _ a hc
  have e₁ := splitTot price hs
  have e₂ := splitTot p hs
  unfold debt remWeight
  constructor
  · linarith
  · linarith [weight_prefix a, weight_prefix n]

theorem dyadic_lower (n m : ℕ) {L : List Batch} {S : Batch}
    (h : Chain S L) (hs : S ⊆ range n)
    (r a : ℕ) (hl : L.length ≤ r) (ha : a + S.card = n) :
    plane m S.card r ≤ E price p (tail n) S (spinePolicy L) +
      remWeight n S * debt n a S := by
  induction L generalizing S r a with
  | nil =>
    change S = ∅ at h
    subst S
    simp only [card_empty, Nat.add_zero] at ha
    subst a
    have hp := plane_tangent m 0
    have hu : plane m 0 1 ≤ 0 := by simpa [unitCost] using hp
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (r : ℝ) by positivity) hu
    rw [E_nil]
    have hd : debt n n ∅ = 0 := by simp [debt, tot]
    rw [hd, mul_zero, add_zero, card_empty]
    unfold plane at *
    push_cast at *
    linarith
  | cons B L ih =>
    obtain ⟨hb, ht⟩ := h
    cases r with
    | zero => simp at hl
    | succ r =>
      let T := S \ B
      have hT : T ⊆ range n := Subset.trans sdiff_subset hs
      have hcard : B.card + T.card = S.card := by
        dsimp [T]
        rw [card_sdiff_of_subset hb]
        have := card_le_card hb
        omega
      have ha' : a + B.card + T.card = n := by omega
      have hi := ih ht hT r (a + B.card) (by simpa using hl) ha'
      have hD := (state_bounds hT ha').1
      have hM := (state_bounds hs ha).2
      have hW : remWeight n T ≤ remWeight n S := by
        unfold remWeight
        exact add_le_add le_rfl
          (sum_le_sum_of_subset_of_nonneg sdiff_subset
            (fun i _ _ => (p_pos i).le))
      have hdelta :
          0 ≤ tot price (range (a + B.card)) - tot price (range a) := by
        apply sub_nonneg.mpr
        exact sum_le_sum_of_subset_of_nonneg
          (range_mono (by omega)) (fun i _ _ => (price_pos i).le)
      have he :
          debt n (a + B.card) T =
          debt n a S + tot price B -
            (tot price (range (a + B.card)) - tot price (range a)) := by
        unfold debt
        have e : tot price S = tot price B + tot price T := splitTot price hb
        rw [e]
        ring
      have h₁ := mul_le_mul_of_nonneg_right hM hdelta
      rw [segment_fee] at h₁
      have h₂ := mul_le_mul_of_nonneg_right hW hD
      have h₃ := plane_tangent m B.card
      have he' := congrArg (fun x => remWeight n S * x) he
      rw [← hcard, plane_step, E_step]
      change plane m B.card 1 + plane m T.card r ≤
        remWeight n S * tot price B +
          E price p (tail n) T (spinePolicy L) +
          remWeight n S * debt n a S
      linarith only [hi, h₁, h₂, h₃, he']

theorem balanced_build (n b m r a e : ℕ)
    (he : e ≤ r) (hm : m ≤ b) (hb : 0 < e → m < b)
    (hn : a + r * m + e = n) :
    ∃ L : List Batch, Good n b r L ∧ Chain (range n \ range a) L ∧
      E price p (tail n) (range n \ range a) (spinePolicy L) =
        plane m (r * m + e) r := by
  induction r generalizing a e with
  | zero =>
    have he' : e = 0 := by omega
    subst e
    simp only [zero_mul, Nat.add_zero] at hn
    subst a
    refine ⟨[], ?_, ?_, ?_⟩
    · simp [Good]
    · simp [Chain]
    · simp [E_nil, plane]
  | succ r ih =>
    let k := m + min e 1
    let B := range (a + k) \ range a
    let S := range n \ range a
    have hk : k = m ∨ k = m + 1 := by dsimp [k]; omega
    have hkb : k ≤ b := by
      dsimp [k]
      by_cases h : 0 < e
      · have := hb h
        omega
      · omega
    have hsplit : k + (r * m + (e - 1)) = (r + 1) * m + e := by
      dsimp [k]
      rw [Nat.succ_mul]
      omega
    have hn' : a + k + r * m + (e - 1) = n := by omega
    have hak : a + k ≤ n := by omega
    have ha : a ≤ n := by omega
    have hB : B ⊆ S := by
      intro i hi
      simp only [B, S, mem_sdiff, mem_range] at *
      omega
    have hC : B.card = k := by
      dsimp [B]
      rw [card_sdiff_of_subset (range_mono (by omega)), card_range, card_range]
      omega
    have hT : S \ B = range n \ range (a + k) := by
      ext i
      simp only [S, B, mem_sdiff, mem_range]
      omega
    obtain ⟨L, hg, hh, hcost⟩ :=
      ih (a + k) (e - 1) (by omega) (fun h => hb (by omega)) hn'
    have hw : tail n + tot p S = tail a := by
      have hx : tot p (range n) = tot p (range a) + tot p S :=
        splitTot p (range_mono ha)
      linarith [weight_prefix n, weight_prefix a]
    have hf : tot price B =
        tot price (range (a + k)) - tot price (range a) := by
      have hx : tot price (range (a + k)) =
          tot price (range a) + tot price B :=
        splitTot price (range_mono (by omega))
      linarith
    refine ⟨B :: L, ?_, ?_, ?_⟩
    · constructor
      · simpa using Nat.succ_le_succ hg.1
      · intro C hC'
        rcases List.mem_cons.mp hC' with h | h
        · subst C
          exact ⟨Subset.trans hB sdiff_subset, hC.le.trans hkb⟩
        · exact hg.2 C h
    · change B ⊆ S ∧ Chain (S \ B) L
      exact ⟨hB, hT.symm ▸ hh⟩
    · change E price p (tail n) S (spinePolicy (B :: L)) = _
      rw [E_step, hw, hf, segment_fee, hT, hcost, ← hsplit,
        plane_step, plane_exact m k hk]

theorem balanced_parameters {n b r : ℕ} (hr : 0 < r) (hn : n ≤ r * b) :
    n / r ≤ b ∧ (0 < n % r → n / r < b) := by
  have he := Nat.mod_add_div n r
  constructor
  · by_contra h
    have hlt := Nat.mul_lt_mul_of_pos_left (show b < n / r by omega) hr
    omega
  · intro hp
    by_contra h
    have hle := Nat.mul_le_mul_left r (show b ≤ n / r by omega)
    omega

theorem balanced_witness {n b r : ℕ} (hr : 0 < r) (hn : n ≤ r * b) :
    ∃ L : List Batch, Good n b r L ∧ Chain (range n) L ∧
      genScore price p (tail n) n (spinePolicy L) = optimum n r := by
  obtain ⟨hm, hb⟩ := balanced_parameters hr hn
  have he := Nat.mod_add_div n r
  obtain ⟨L, hg, hh, hc⟩ := balanced_build n b (n / r) r 0 (n % r)
    (Nat.mod_lt n hr).le hm hb (by omega)
  simp only [range_zero, sdiff_empty] at hh hc
  refine ⟨L, hg, hh, ?_⟩
  unfold genScore
  rw [hc]
  unfold plane optimum
  push_cast
  ring

theorem feasibility (n b r : ℕ) :
    (∃ P : Policy, Fits n b r P ∧ Valid P (range n)) ↔ n ≤ r * b := by
  constructor
  · rintro ⟨P, hf, hv⟩
    have h := (card_le_card (path_cover hv)).trans (capacity (path_good hf))
    simpa using h
  · intro hn
    by_cases hr : 0 < r
    · obtain ⟨L, hg, hh, _⟩ := balanced_witness hr hn
      exact ⟨_, spine_fits hg, spine_valid hh⟩
    · have hz : r = 0 := by omega
      subst r
      simp at hn
      subst n
      refine ⟨.stop none, Fits.stop _, ?_⟩
      intro x hx
      cases x <;> simp_all [Live, output]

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
  exact ⟨feasibility n cap r, fun _ hf hv => reduction hc hw hq hf hv,
    fun B h => (block_identity c w q _ B h).2.2⟩

theorem dyadic_zero_penalty_width_compression_optimum
    (n cap r : ℕ) (hr : 0 < r) (hn : n ≤ r * cap) :
    IsOptimal n cap r (optimum n r) := by
  obtain ⟨L, hg, hh, he⟩ := balanced_witness hr hn
  constructor
  · refine ⟨spinePolicy L, spine_fits hg, ?_, ?_⟩
    · rw [span_zero]
      exact spine_valid hh
    · rw [score_eq]
      exact he
  · intro P hf hv
    rw [span_zero] at hv
    rw [score_eq]
    obtain ⟨_, _, hG, hC, _, _, hle⟩ :=
      reduction (fun i => (price_pos i).le) (fun i => (p_pos i).le)
        (tail_pos n).le hf hv
    apply le_trans _ hle
    have h := dyadic_lower n (n / r) hC (Subset.refl _) r 0 hG.1
      (by simp)
    have hd : debt n 0 (range n) = 0 := by simp [debt, tot]
    rw [hd, mul_zero, add_zero, card_range] at h
    have heq : plane (n / r) n r = optimum n r := by
      have hx : (n : ℝ) = (n % r : ℕ) + (r : ℝ) * (n / r : ℕ) := by
        exact_mod_cast (Nat.mod_add_div n r).symm
      unfold plane optimum
      rw [hx]
      ring
    rw [heq] at h
    exact h

def gain (c w : ℕ → ℝ) (S A : Batch) : ℝ :=
  tot w A * (tot c S - tot c A)

def trial (n : ℕ) (A : Batch) : Policy :=
  spinePolicy [A, range n \ A]

theorem one_cost (c w : ℕ → ℝ) (q : ℝ) {S : Batch} {L : List Batch}
    (hh : Chain S L) (hl : L.length ≤ 1) :
    E c w q S (spinePolicy L) = (q + tot w S) * tot c S := by
  cases L with
  | nil =>
    change S = ∅ at hh
    subst S
    simp [E_nil, tot]
  | cons B L =>
    have hz : L = [] := by
      cases L <;> simp_all
    subst L
    obtain ⟨hb, ht⟩ := hh
    change S \ B = ∅ at ht
    have he : S = B := Subset.antisymm (sdiff_eq_empty_iff_subset.mp ht) hb
    subst B
    rw [E_step, E_nil, add_zero]

theorem two_cost (c w : ℕ → ℝ) (q : ℝ) {S : Batch} {L : List Batch}
    (hh : Chain S L) (hl : L.length ≤ 2) :
    E c w q S (spinePolicy L) =
      (q + tot w S) * tot c S - gain c w S (L.headD ∅) := by
  cases L with
  | nil =>
    change S = ∅ at hh
    subst S
    simp [E_nil, gain, tot]
  | cons B L =>
    obtain ⟨hb, ht⟩ := hh
    have he := one_cost c w q ht (by simpa using hl)
    rw [E_step, he]
    change _ = (q + tot w S) * tot c S - gain c w S B
    unfold gain
    rw [splitTot c hb, splitTot w hb]
    ring

theorem trial_spec (c w : ℕ → ℝ) (q : ℝ) {n : ℕ} {A : Batch}
    (ha : A ⊆ range n) :
    Fits n n 2 (trial n A) ∧ Valid (trial n A) (range n) ∧
    genScore c w q n (trial n A) =
      (q + tot w (range n)) * tot c (range n) - gain c w (range n) A := by
  have hh : Chain (range n) [A, range n \ A] := by
    simp [Chain, ha]
  have hg : Good n n 2 [A, range n \ A] := by
    constructor
    · simp
    · intro B hB
      have hb : B ⊆ range n := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact ha
        · exact sdiff_subset
      exact ⟨hb, by simpa using card_le_card hb⟩
  exact ⟨spine_fits hg, spine_valid hh, two_cost c w q hh (by simp)⟩

theorem first_lower {c w : ℕ → ℝ} {q : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i) (hq : 0 ≤ q)
    {n : ℕ} {P : Policy} (hf : Fits n n 2 P) (hv : Valid P (range n)) :
    firstBatch P ⊆ range n ∧
    (q + tot w (range n)) * tot c (range n) -
      gain c w (range n) (firstBatch P) ≤ genScore c w q n P := by
  obtain ⟨hg, _, hg', hh, _, _, hle⟩ := reduction hc hw hq hf hv
  have hA : firstBatch P ⊆ range n := by
    cases P with
    | stop => simp [firstBatch]
    | ask B next => exact (hg.2 B (by simp [path])).1
  have he : (clean (range n) (path P)).headD ∅ = firstBatch P := by
    cases P with
    | stop => rfl
    | ask B next =>
      change B ⊆ range n at hA
      change B ∩ range n = B
      exact inter_eq_left.mpr hA
  refine ⟨hA, le_trans ?_ hle⟩
  unfold genScore
  rw [two_cost c w q hh hg'.1, he]

theorem partition_optimum (s : ℕ → ℝ) (q : ℝ) (n : ℕ)
    (hs : ∀ i, 0 ≤ s i) (hq : 0 ≤ q) :
    ∃ M : ℝ, MaxPartition s n M ∧
      MinCost s s q n ((q + tot s (range n)) * tot s (range n) - M) ∧
      (M = (tot s (range n)) ^ 2 / 4 ↔
        ∃ A ⊆ range n, tot s A = tot s (range n) / 2) ∧
      (MinCost s s q n
        (q * tot s (range n) + 3 * (tot s (range n)) ^ 2 / 4) ↔
        ∃ A ⊆ range n, tot s A = tot s (range n) / 2) := by
  obtain ⟨A, hA, hmax⟩ := exists_max_image
    (range n).powerset (partGain s n) ⟨∅, by simp⟩
  have ha := mem_powerset.mp hA
  let S := tot s (range n)
  let M := partGain s n A
  have hm (B : Batch) (hb : B ⊆ range n) : partGain s n B ≤ M :=
    hmax B (mem_powerset.mpr hb)
  have hopt : MinCost s s q n ((q + S) * S - M) := by
    constructor
    · obtain ⟨hf, hv, he⟩ := trial_spec s s q ha
      exact ⟨_, hf, hv, he⟩
    · intro P hf hv
      obtain ⟨hp, hl⟩ := first_lower hs hs hq hf hv
      exact (sub_le_sub_left (hm _ hp) ((q + S) * S)).trans hl
  have hhalf : M = S ^ 2 / 4 ↔ ∃ B ⊆ range n, tot s B = S / 2 := by
    constructor
    · intro he
      refine ⟨A, ha, ?_⟩
      change tot s A * (S - tot s A) = S ^ 2 / 4 at he
      have hz : (tot s A - S / 2) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · rintro ⟨B, hb, he⟩
      have hl := hm B hb
      change tot s B * (S - tot s B) ≤ M at hl
      rw [he] at hl
      have hu : M ≤ S ^ 2 / 4 := by
        change tot s A * (S - tot s A) ≤ S ^ 2 / 4
        nlinarith [sq_nonneg (tot s A - S / 2)]
      linarith
  refine ⟨M, ⟨⟨A, ha, rfl⟩, hm⟩, hopt, hhalf, ?_⟩
  change MinCost s s q n (q * S + 3 * S ^ 2 / 4) ↔
    ∃ B ⊆ range n, tot s B = S / 2
  rw [← hhalf]
  constructor
  · intro h
    obtain ⟨P, hf, hv, he⟩ := h.1
    obtain ⟨Q, hF, hV, hE⟩ := hopt.1
    have h₁ := hopt.2 P hf hv
    have h₂ := h.2 Q hF hV
    linarith
  · intro he
    have hx : q * S + 3 * S ^ 2 / 4 = (q + S) * S - M := by
      rw [he]
      ring
    rw [hx]
    exact hopt

theorem smith_ranges : range 3 = ({0, 1, 2} : Batch) := by
  ext i
  simp
  omega

theorem smith_enum (A : Batch) (ha : A ⊆ range 3) :
    gain smithC smithW (range 3) A ≤ 120 ∧
    (gain smithC smithW (range 3) A = 120 → A = {0, 2}) := by
  have he : A = (range 3).filter (fun i => i ∈ A) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨ha h, h⟩, fun h => h.2⟩
  rw [he, smith_ranges]
  by_cases h₀ : 0 ∈ A <;> by_cases h₁ : 1 ∈ A <;>
    by_cases h₂ : 2 ∈ A <;>
    norm_num [filter_insert, filter_singleton, sum_singleton, h₀, h₁, h₂,
      gain, tot, smithC, smithW]

theorem smith_counterexample :
    smithC 0 / smithW 0 < smithC 1 / smithW 1 ∧
    smithC 1 / smithW 1 < smithC 2 / smithW 2 ∧
    MinCost smithC smithW 1 3 340 ∧
    (∀ P, Fits 3 3 2 P → Valid P (range 3) →
      genScore smithC smithW 1 3 P = 340 → firstBatch P = {0, 2}) ∧
    (∀ P, Fits 3 3 2 P → Valid P (range 3) →
      firstBatch P ≠ {0, 2} → 340 < genScore smithC smithW 1 3 P) := by
  have hc (i : ℕ) : 0 ≤ smithC i := by
    unfold smithC
    split <;> norm_num
    <;> split <;> norm_num
  have hw (i : ℕ) : 0 ≤ smithW i := by
    unfold smithW
    split <;> norm_num
    <;> split <;> norm_num
  have base : (1 + tot smithW (range 3)) * tot smithC (range 3) = 460 := by
    rw [smith_ranges]
    norm_num [tot, smithC, smithW]
  have lower (P : Policy) (hf : Fits 3 3 2 P) (hv : Valid P (range 3)) :
      340 ≤ genScore smithC smithW 1 3 P ∧
      (genScore smithC smithW 1 3 P = 340 → firstBatch P = {0, 2}) := by
    obtain ⟨ha, hl⟩ := first_lower hc hw (by norm_num : (0 : ℝ) ≤ 1) hf hv
    rw [base] at hl
    obtain ⟨hu, he⟩ := smith_enum _ ha
    constructor
    · linarith
    · intro hx
      exact he (by linarith)
  refine ⟨by norm_num [smithC, smithW], by norm_num [smithC, smithW],
    ⟨?_, fun P hf hv => (lower P hf hv).1⟩,
    fun P hf hv => (lower P hf hv).2, ?_⟩
  · have ha : ({0, 2} : Batch) ⊆ range 3 := by
      rw [smith_ranges]
      simp
    obtain ⟨hf, hv, he⟩ := trial_spec smithC smithW 1 ha
    refine ⟨_, hf, hv, ?_⟩
    rw [he, base, smith_ranges]
    norm_num [gain, tot, smithC, smithW]
  · intro P hf hv hn
    obtain ⟨hl, he⟩ := lower P hf hv
    exact lt_of_le_of_ne hl (fun h => hn (he h.symm))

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
       firstBatch P ≠ {0, 2} → 340 < genScore smithC smithW 1 3 P)) :=
  ⟨partition_optimum s q n hs hq, smith_counterexample⟩

section Search

variable {I K : Type} [Fintype I] [DecidableEq I]
variable [Field K] [ConditionallyCompleteLinearOrder K]
variable [IsStrictOrderedRing K]

theorem charge_weighted_identity (w : I → K) (s : Finset I) :
    (∑ i : I, w i * charge w s sᶜ i) =
      load w s ^ 2 + load w s * load w sᶜ + load w sᶜ ^ 2 := by
  have hsplit :
      (∑ i : I, w i * charge w s sᶜ i) =
        (∑ i ∈ s, w i * charge w s sᶜ i) +
        ∑ i ∈ sᶜ, w i * charge w s sᶜ i := by
    exact (Finset.sum_add_sum_compl s
      (fun i => w i * charge w s sᶜ i)).symm
  have hfirst :
      (∑ i ∈ s, w i * charge w s sᶜ i) = load w s * load w s := by
    unfold load
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp [charge, hi, load]
  have hsecond :
      (∑ i ∈ sᶜ, w i * charge w s sᶜ i) =
        load w sᶜ * (load w s + load w sᶜ) := by
    unfold load
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hn : i ∉ s := Finset.mem_compl.mp hi
    simp [charge, hn, load]
  rw [hsplit, hfirst, hsecond]
  ring

theorem load_split (w : I → K) (s : Finset I) :
    load w s + load w sᶜ = load w univ := by
  unfold load
  exact Finset.sum_add_sum_compl s w

theorem expected_weighted_identity {b : ℕ} (L : Lottery I K b) (w : I → K) :
    (∑ i : I, w i * L.expected w i) =
      ∑ s : Finset I, L.mass s *
        (load w s ^ 2 + load w s * load w sᶜ + load w sᶜ ^ 2) := by
  unfold Lottery.expected
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← charge_weighted_identity w s, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem expected_average_lower {b : ℕ} (L : Lottery I K b) (w : I → K) :
    (3 / 4 : K) * load w univ ^ 2 ≤ ∑ i : I, w i * L.expected w i := by
  rw [expected_weighted_identity]
  calc (3 / 4 : K) * load w univ ^ 2
        = ∑ s : Finset I, L.mass s * ((3 / 4 : K) * load w univ ^ 2) := by
          rw [← Finset.sum_mul, L.normalized, one_mul]
    _ ≤ _ := by
          apply Finset.sum_le_sum
          intro s _
          refine mul_le_mul_of_nonneg_left ?_ (L.nonneg s)
          rw [← load_split w s]
          nlinarith [sq_nonneg (load w s - load w sᶜ)]

theorem expected_nonneg {b : ℕ} (L : Lottery I K b) (w : I → K)
    (hw : ∀ i, 0 ≤ w i) (j : I) : 0 ≤ L.expected w j := by
  unfold Lottery.expected
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (L.nonneg s)
  unfold charge load
  split_ifs
  · exact Finset.sum_nonneg fun i _ => hw i
  · exact add_nonneg (Finset.sum_nonneg fun i _ => hw i)
      (Finset.sum_nonneg fun i _ => hw i)

theorem randomized_three_quarters_lower [Nonempty I] {b : ℕ}
    (L : Lottery I K b) (w : I → K) (hw : ∀ i, 0 ≤ w i) :
    ∃ i, (3 / 4 : K) * load w univ ≤ L.expected w i := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image (univ : Finset I) (L.expected w) univ_nonempty
  refine ⟨j, ?_⟩
  have hW : 0 ≤ load w univ := Finset.sum_nonneg fun i _ => hw i
  have hup : (∑ i : I, w i * L.expected w i) ≤
      load w univ * L.expected w j := by
    unfold load
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hj i (mem_univ i)) (hw i)
  have hlow := expected_average_lower L w
  have hej := expected_nonneg L w hw j
  rcases hW.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]
    simpa using hej

theorem randomized_two_batch_search_lower_bound [Nonempty I] {b : ℕ}
    (L : Lottery I K b) (w : I → K) (hw : ∀ i, 0 ≤ w i) :
    (∑ i : I, w i * L.expected w i) =
      ∑ s : Finset I, L.mass s *
        (load w s ^ 2 + load w s * load w sᶜ + load w sᶜ ^ 2) ∧
    (3 / 4 : K) * load w univ ^ 2 ≤ ∑ i : I, w i * L.expected w i ∧
    ∃ i, (3 / 4 : K) * load w univ ≤ L.expected w i :=
  ⟨expected_weighted_identity L w, expected_average_lower L w,
    randomized_three_quarters_lower L w hw⟩

end Search

namespace SpikeMinimax

section SearchSpike
variable {I K : Type} [Fintype I] [DecidableEq I]
variable [Field K] [ConditionallyCompleteLinearOrder K]
variable [IsStrictOrderedRing K]

theorem weighted_lower
    {w : I → K} {b : ℕ} {W G z : K}
    (hw : ∀ i, 0 ≤ w i)
    (hW : BatchDrd.load w univ = W)
    (cert : ∀ s : Finset I, s.card ≤ b → sᶜ.card ≤ b →
      G ≤ W ^ 2 - BatchDrd.load w s * (W - BatchDrd.load w s))
    (hz : Affordable w b z) :
    G ≤ W * z := by
  obtain ⟨M, hM⟩ := hz
  have one (j : M.coin) :
      G ≤ ∑ i, w i * BatchDrd.charge w (M.s j) (M.t j) i := by
    let s := M.s j
    let t := M.t j
    obtain ⟨hs, ht, hc⟩ := M.legal j
    have hsub : BatchDrd.load w sᶜ ≤ BatchDrd.load w t := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hc
        (fun i _ _ => hw i)
    have hsum : BatchDrd.load w s + BatchDrd.load w sᶜ = W :=
      (Finset.sum_add_sum_compl s w).trans hW
    have hcov : W ≤ BatchDrd.load w s + BatchDrd.load w t := by
      exact hsum.symm.le.trans (add_le_add le_rfl hsub)
    have hf : (univ.filter fun i => i ∈ s) = s := by
      ext i
      simp
    change G ≤ ∑ i, w i * BatchDrd.charge w s t i
    calc
      G ≤ W ^ 2 - BatchDrd.load w s * (W - BatchDrd.load w s) :=
        cert s hs ((Finset.card_le_card hc).trans ht)
      _ = ∑ i, (w i * W -
          if i ∈ s then w i * (W - BatchDrd.load w s) else 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hf,
          ← Finset.sum_mul, ← Finset.sum_mul]
        change W ^ 2 - BatchDrd.load w s * (W - BatchDrd.load w s) =
          BatchDrd.load w univ * W - BatchDrd.load w s * (W - BatchDrd.load w s)
        rw [hW]
        ring
      _ ≤ ∑ i, w i * BatchDrd.charge w s t i := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ s
        · simp only [charge, if_pos hi]
          exact le_of_eq (by ring)
        · simp only [charge, if_neg hi, sub_zero]
          exact mul_le_mul_of_nonneg_left hcov (hw i)
  calc
    G = ∑ j ∈ M.supp, M.p j * G := by
      rw [← Finset.sum_mul, M.mass, one_mul]
    _ ≤ ∑ j ∈ M.supp, M.p j *
        (∑ i, w i * BatchDrd.charge w (M.s j) (M.t j) i) := by
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (one j) (M.nonneg j)
    _ = ∑ i, w i *
        (∑ j ∈ M.supp, M.p j * BatchDrd.charge w (M.s j) (M.t j) i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i, w i * z := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hM i) (hw i)
    _ = W * z := by
      rw [← Finset.sum_mul]
      exact congrArg (fun x => x * z) hW

/-- Matching lower and upper certificates. The upper lottery has two
    atoms, corresponding to the two orders of the complementary blocks. -/
theorem minimax_bounds
    {w : I → K} {b : ℕ} {W G : K}
    (hw : ∀ i, 0 ≤ w i)
    (hW : BatchDrd.load w univ = W)
    (hp : 0 < W)
    (cert : ∀ u : Finset I, u.card ≤ b → uᶜ.card ≤ b →
      G ≤ W ^ 2 - BatchDrd.load w u * (W - BatchDrd.load w u))
    (s : Finset I) (hs : s.card ≤ b) (ht : sᶜ.card ≤ b) :
    G / W ≤ V w b ∧
    V w b ≤ (W ^ 2 - BatchDrd.load w s * BatchDrd.load w sᶜ) / W := by
  let A := BatchDrd.load w s
  let B := BatchDrd.load w sᶜ
  have he : A + B = W :=
    (Finset.sum_add_sum_compl s w).trans hW
  have ha : 0 ≤ A := Finset.sum_nonneg fun i _ => hw i
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => hw i
  let M : CoveringLottery I K b :=
    { coin := Bool
      supp := {true, false}
      p := fun j => if j = true then A / W else B / W
      s := fun j => if j = true then s else sᶜ
      t := fun j => if j = true then sᶜ else s
      nonneg := by
        intro j
        split
        · exact div_nonneg ha hp.le
        · exact div_nonneg hb hp.le
      mass := by
        simp only [Finset.sum_insert, Finset.mem_singleton,
          Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true,
          Finset.sum_singleton, if_true, if_false]
        rw [← add_div, he, div_self hp.ne']
      legal := by
        intro j
        cases j <;> simp [hs, ht] }
  have top : Affordable w b ((W ^ 2 - A * B) / W) := by
    refine ⟨M, ?_⟩
    intro i
    apply le_of_eq
    have he' : BatchDrd.load w s + BatchDrd.load w sᶜ = W := he
    by_cases hi : i ∈ s
    · simp [M, charge, hi, A, B]
      field_simp [hp.ne']
      rw [← he']
      ring
    · simp [M, charge, hi, A, B]
      field_simp [hp.ne']
      rw [← he']
      ring
  have low : ∀ z ∈ {z : K | Affordable w b z}, G / W ≤ z := by
    intro z hz
    apply (div_le_iff₀ hp).mpr
    rw [mul_comm]
    exact weighted_lower hw hW cert hz
  unfold V
  exact ⟨le_csInf ⟨_, top⟩ low, csInf_le ⟨_, low⟩ top⟩

/-- Exact free and compressed minimax values of the one-heavy family. -/
theorem spike_values
    (h : I) (k : ℕ) (H d L A B W : K)
    (hn : Fintype.card I = 2 * k + 2)
    (hd : 0 < d)
    (hl : L = (2 * (k : K) + 1) * d)
    (ha : A = H + (k : K) * d)
    (hb : B = ((k : K) + 1) * d)
    (he : W = H + L)
    (hdom : L ≤ H) :
    V (spike h H d) (2 * k + 2) = (W ^ 2 - H * L) / W ∧
    V (spike h H d) (k + 1) = (W ^ 2 - A * B) / W := by
  let w := spike h H d
  have lp : 0 < L := by rw [hl]; positivity
  have hp : 0 < H := lt_of_lt_of_le lp hdom
  have wp : 0 < W := by rw [he]; exact add_pos hp lp
  have hw (i : I) : 0 ≤ w i := by
    dsimp only [w, spike]
    split
    · exact hp.le
    · exact hd.le
  have form (s : Finset I) :
      BatchDrd.load w s = (s.card : K) * d +
        (if h ∈ s then H - d else 0) := by
    calc
      BatchDrd.load w s = ∑ i ∈ s, (d + if i = h then H - d else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = h <;>
          simp [w, spike, hi] <;> ring
      _ = _ := by
        simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have total : BatchDrd.load w univ = W := by
    rw [form, Finset.card_univ, hn, if_pos (mem_univ h), he, hl]
    push_cast
    ring
  have complement (s : Finset I) :
      BatchDrd.load w s + BatchDrd.load w sᶜ = W :=
    (Finset.sum_add_sum_compl s w).trans total
  have big (s : Finset I) (hs : h ∈ s) : H ≤ BatchDrd.load w s := by
    calc
      H = w h := by simp [w, spike]
      _ ≤ BatchDrd.load w s :=
        Finset.single_le_sum  (fun i _ => hw i) hs
  have freeCert (s : Finset I)
      (_ : s.card ≤ 2 * k + 2) (_ : sᶜ.card ≤ 2 * k + 2) :
      W ^ 2 - H * L ≤ W ^ 2 - BatchDrd.load w s * (W - BatchDrd.load w s) := by
    have nonneg :
        0 ≤ (BatchDrd.load w s - H) * (BatchDrd.load w s - L) := by
      by_cases hs : h ∈ s
      · have hh := big s hs
        exact mul_nonneg (sub_nonneg.mpr hh)
          (sub_nonneg.mpr (hdom.trans hh))
      · have hh := big sᶜ (by simpa using hs)
        have hu : BatchDrd.load w s ≤ L := by
          linarith only [complement s, hh, he]
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hu.trans hdom)) (sub_nonpos.mpr hu)
    rw [he]
    nlinarith only [nonneg]
  have cappedCert (s : Finset I)
      (hs : s.card ≤ k + 1) (ht : sᶜ.card ≤ k + 1) :
      W ^ 2 - A * B = W ^ 2 - BatchDrd.load w s * (W - BatchDrd.load w s) := by
    have sc : s.card = k + 1 := by
      rw [Finset.card_compl, hn] at ht
      omega
    rw [form, sc, he, hl, ha, hb]
    push_cast
    split <;> ring
  have first : BatchDrd.load w {h} = H := by simp [load, w, spike]
  have rest : BatchDrd.load w ({h} : Finset I)ᶜ = L := by
    have e := complement ({h} : Finset I)
    rw [first, he] at e
    exact add_left_cancel e
  have free := minimax_bounds hw total wp freeCert {h}
    (by rw [Finset.card_singleton]; omega)
    (by rw [Finset.card_compl, hn]; omega)
  rw [first, rest] at free
  obtain ⟨s, _, hs⟩ : ∃ t ⊆ (univ : Finset I), t.card = k + 1 := by
    have hk : k + 1 ≤ (univ : Finset I).card := by
      rw [Finset.card_univ, hn]
      omega
    first
      | exact Finset.exists_subset_card_eq hk
      | exact Finset.exists_smaller_set _ _ hk
      | (obtain ⟨t, htm⟩ : (powersetCard (k + 1) (univ : Finset I)).Nonempty := by
            rw [← Finset.card_pos, Finset.card_powersetCard]
            exact Nat.choose_pos hk
         exact ⟨t, Finset.mem_powersetCard.mp htm⟩)
  have ht : sᶜ.card ≤ k + 1 := by
    rw [Finset.card_compl, hn, hs]
    omega
  have cap := minimax_bounds hw total wp
    (fun u hu hv => (cappedCert u hu hv).le) s hs.le ht
  have eq : W ^ 2 - BatchDrd.load w s * BatchDrd.load w sᶜ = W ^ 2 - A * B := by
    have ec : W - BatchDrd.load w s = BatchDrd.load w sᶜ := by
      linarith only [complement s]
    have e := cappedCert s hs.le ht
    rw [ec] at e
    exact e.symm
  rw [eq] at cap
  exact ⟨le_antisymm free.2 free.1, le_antisymm cap.2 cap.1⟩

end SearchSpike

section RecordSpike

variable {I K : Type} [Fintype I] [DecidableEq I]
variable [Field K] [ConditionallyCompleteLinearOrder K]
variable [IsStrictOrderedRing K]

/-- An exact polynomial criterion, with no approximation of the
    benchmark and no assumption on the sign of the benchmark. -/
theorem spike_comparison
    (h : I) (k : ℕ) (H d L A B W r : K)
    (hn : Fintype.card I = 2 * k + 2)
    (hd : 0 < d)
    (hl : L = (2 * (k : K) + 1) * d)
    (ha : A = H + (k : K) * d)
    (hb : B = ((k : K) + 1) * d)
    (he : W = H + L)
    (hdom : L ≤ H) :
    r * V (spike h H d) (2 * k + 2) <
        V (spike h H d) (k + 1) ↔
      r * (W ^ 2 - H * L) < W ^ 2 - A * B := by
  have lp : 0 < L := by
    rw [hl]
    positivity
  have hp : 0 < H := lt_of_lt_of_le lp hdom
  have wp : 0 < W := by
    rw [he]
    exact add_pos hp lp
  obtain ⟨hf, hc⟩ :=
    spike_values h k H d L A B W hn hd hl ha hb he hdom
  rw [hf, hc, ← mul_div_assoc]
  exact div_lt_div_iff_of_pos_right wp

end RecordSpike

end SpikeMinimax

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
  obtain ⟨h1, h2⟩ := SpikeMinimax.spike_values h k H d L A B W hn hd hl ha hb he hdom
  exact ⟨h1, h2, SpikeMinimax.spike_comparison h k H d L A B W r hn hd hl ha hb he hdom⟩

end BatchDrd
end
