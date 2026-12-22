module

public import BatchDrd.Defs
public import BatchDrd.Core

@[expose] public section

namespace BatchDrd

open Finset
open scoped BigOperators

private def toCorePolicy : Policy → Core.Policy
  | .stop y => .stop y
  | .ask Q next => .ask Q (fun x => toCorePolicy (next x))

private def ofCorePolicy : Core.Policy → Policy
  | .stop y => .stop y
  | .ask Q next => .ask Q (fun x => ofCorePolicy (next x))

private lemma toCore_output (P : Policy) (x : Option ℕ) :
    Core.output (toCorePolicy P) x = output P x := by
  induction P with
  | stop y => rfl
  | ask Q next ih => exact ih (observe Q x)

private lemma ofCore_output (P : Core.Policy) (x : Option ℕ) :
    output (ofCorePolicy P) x = Core.output P x := by
  induction P with
  | stop y => rfl
  | ask Q next ih => exact ih (Core.observe Q x)

private lemma toCore_spend (P : Policy) (x : Option ℕ) :
    Core.spend (toCorePolicy P) x = spend P x := by
  induction P with
  | stop y => rfl
  | ask Q next ih =>
      show Core.fee Q + Core.spend (toCorePolicy (next (observe Q x))) x =
        fee Q + spend (next (observe Q x)) x
      rw [ih (observe Q x)]
      rfl

private lemma ofCore_spend (P : Core.Policy) (x : Option ℕ) :
    spend (ofCorePolicy P) x = Core.spend P x := by
  induction P with
  | stop y => rfl
  | ask Q next ih =>
      show fee Q + spend (ofCorePolicy (next (Core.observe Q x))) x =
        Core.fee Q + Core.spend (next (Core.observe Q x)) x
      rw [ih (Core.observe Q x)]
      rfl

private lemma toCore_fits {N cap r : ℕ} {P : Policy} (h : Fits N cap r P) :
    Core.Fits N cap r (toCorePolicy P) := by
  induction h with
  | stop y => exact .stop y
  | ask legal small _ ih => exact .ask legal small ih

private lemma ofCore_fits {N cap r : ℕ} {P : Core.Policy} (h : Core.Fits N cap r P) :
    Fits N cap r (ofCorePolicy P) := by
  induction h with
  | stop y => exact .stop y
  | ask legal small _ ih => exact .ask legal small ih

private lemma score_toCore (n : ℕ) (P : Policy) :
    Core.score n (toCorePolicy P) = score n P := by
  unfold Core.score Core.avg score
  have htail : Core.tail = tail := rfl
  have hspan : Core.span = span := rfl
  have hp : Core.p = p := rfl
  simp [toCore_spend, htail, hspan, hp]

private lemma score_ofCore (n : ℕ) (P : Core.Policy) :
    score n (ofCorePolicy P) = Core.score n P := by
  unfold Core.score Core.avg score
  have htail : Core.tail = tail := rfl
  have hspan : Core.span = span := rfl
  have hp : Core.p = p := rfl
  simp [ofCore_spend, htail, hspan, hp]

private lemma card_le_of_fits_valid {N cap r : ℕ} {P : Policy}
    (hf : Fits N cap r P) :
    ∀ S : Finset ℕ, Valid P S → S.card ≤ r * cap := by
  induction hf with
  | @stop r y =>
      intro S hv
      have hy : y = none := hv none True.intro
      have hsem : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hi_eq : y = some i := hv (some i) hi
        rw [hy] at hi_eq
        cases hi_eq
      subst hsem
      simp
  | @ask r Q next _ small _ ih =>
      intro S hv
      let B : Finset ℕ := S \ Q
      have hvB : Valid (next none) B := by
        intro x hx
        cases x with
        | none =>
            have h0 := hv none True.intro
            simpa [output, observe] using h0
        | some i =>
            obtain ⟨hiS, hiQ⟩ := Finset.mem_sdiff.mp hx
            have h1 := hv (some i) hiS
            simpa [output, observe, hiQ] using h1
      have hB : B.card ≤ r * cap := ih none B hvB
      have hsub : S ⊆ Q ∪ B := by
        intro i hi
        by_cases hiQ : i ∈ Q
        · exact Finset.mem_union_left B hiQ
        · exact Finset.mem_union_right Q (Finset.mem_sdiff.mpr ⟨hi, hiQ⟩)
      have hcard1 : S.card ≤ (Q ∪ B).card := Finset.card_le_card hsub
      have hcard2 : (Q ∪ B).card ≤ Q.card + B.card := Finset.card_union_le Q B
      calc
        S.card ≤ Q.card + B.card := le_trans hcard1 hcard2
        _ ≤ cap + r * cap := Nat.add_le_add small hB
        _ = (r + 1) * cap := by ring

private lemma joint_optimal_core (n cap r : ℕ) (hr : 0 < r) (hcap : n ≤ r * cap) :
    IsOptimal n cap r (optimum n r) := by
  have he : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
  have ht : n % r < r := Nat.mod_lt n hr
  have hq : n / r ≤ cap := by
    by_contra hgt
    have h1 : cap + 1 ≤ n / r := by omega
    have h2 : r * (cap + 1) ≤ r * (n / r) := Nat.mul_le_mul_left r h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have hqt : 0 < n % r → n / r + 1 ≤ cap := by
    intro hrem
    by_contra hgt
    have h1 : cap ≤ n / r := by omega
    have h2 : r * cap ≤ r * (n / r) := Nat.mul_le_mul_left r h1
    omega
  obtain ⟨Pc, hfc, hcc, hvc⟩ :=
    Core.balanced_exists n cap (n / r) r 0 n (n % r)
      he ht.le (by omega) hq hqt
  have hval_c : Core.Valid Pc (Core.span 0 n) := Core.chain_valid hcc
  constructor
  · refine ⟨ofCorePolicy Pc, ofCore_fits hfc, ?_, ?_⟩
    · intro x hx
      rw [ofCore_output]
      exact hval_c x hx
    · rw [score_ofCore]
      unfold Core.score
      have hopt_eq : Core.optimum n r = optimum n r := rfl
      rw [← hopt_eq]
      simpa only [Nat.zero_add, Core.quotient_line] using hvc
  · intro P hf hv
    have hv_c : Core.Valid (toCorePolicy P) (Core.span 0 n) := by
      intro x hx
      rw [toCore_output]
      exact hv x hx
    have hle := Core.every_policy_ge_optimum (toCore_fits hf) hv_c
    rw [score_toCore] at hle
    exact hle

theorem joint_capacity_round_feasibility_and_optimum (n cap r : ℕ) :
    ((∃ P : Policy, Fits n cap r P ∧ Valid P (span 0 n)) ↔ n ≤ r * cap) ∧
    (0 < r → n ≤ r * cap → IsOptimal n cap r (optimum n r)) ∧
    IsOptimal n 1 n (2 * (n : ℝ)) ∧
    optimum n 1 = 2 * ((2 : ℝ) ^ n - 1) ∧
    (0 < r → n ≤ r → optimum n r = 2 * (n : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨P, hf, hv⟩
      have hc := card_le_of_fits_valid hf (span 0 n) hv
      have hspan_card : (span 0 n).card = n := by
        simp [span]
      rwa [hspan_card] at hc
    · intro hle
      by_cases hr : 0 < r
      · obtain ⟨⟨P, hf, hv, _⟩, _⟩ := joint_optimal_core n cap r hr hle
        exact ⟨P, hf, hv⟩
      · have hr0 : r = 0 := by omega
        subst hr0
        have hn0 : n = 0 := by simpa using hle
        subst hn0
        refine ⟨.stop none, .stop none, ?_⟩
        intro x hx
        cases x with
        | none => rfl
        | some i => simp [Live, span] at hx
  · exact joint_optimal_core n cap r
  · have hs := Core.exact_sequential n
    rcases hs with ⟨⟨Pc, hfc, hvc, hsc⟩, hlow⟩
    refine ⟨⟨ofCorePolicy Pc, ofCore_fits hfc, ?_, ?_⟩, ?_⟩
    · intro x hx
      rw [ofCore_output]
      exact hvc x hx
    · rw [score_ofCore]
      exact hsc
    · intro P hf hv
      have hle := hlow (toCorePolicy P) (toCore_fits hf) (by
        intro x hx
        rw [toCore_output]
        exact hv x hx)
      rwa [score_toCore] at hle
  · exact Core.one_round n
  · intro hr hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact Core.excess_rounds n r hlt
    · unfold optimum
      rw [Nat.mod_self, Nat.div_self hr]
      push_cast
      ring

theorem randomized_batch_minimax_lower_bound {ι : Type*} [Fintype ι]
    (n cap r : ℕ) (_hr : 0 < r) (w : ι → ℝ) (P : ι → Policy)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hvalid : ∀ i, 0 < w i → Fits n cap r (P i) ∧ Valid (P i) (span 0 n)) :
    optimum n r ≤ ∑ i, w i * score n (P i) := by
  calc
    optimum n r = ∑ i, w i * optimum n r := by
      rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i, w i * score n (P i) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hz : w i = 0
      · simp [hz]
      · have hpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hz)
        obtain ⟨hf, hv⟩ := hvalid i hpos
        have hvc : Core.Valid (toCorePolicy (P i)) (Core.span 0 n) := by
          intro x hx
          rw [toCore_output]
          exact hv x hx
        have hle : optimum n r ≤ score n (P i) := by
          have hc := Core.every_policy_ge_optimum (toCore_fits hf) hvc
          rwa [score_toCore] at hc
        exact mul_le_mul_of_nonneg_left hle (hw i)

theorem exact_adaptivity_gap (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    (r : ℝ) * (exp2R ((n : ℝ) / r) - 1) / n ≤ optimum n r / (2 * (n : ℝ)) ∧
    (optimum n r / (2 * (n : ℝ)) = (r : ℝ) * (exp2R ((n : ℝ) / r) - 1) / n ↔ r ∣ n) ∧
    (∀ s : ℝ, (r : ℝ) < s → s * (exp2R ((n : ℝ) / s) - 1) < (r : ℝ) * (exp2R ((n : ℝ) / r) - 1)) := by
  have hg := Core.exact_gap n r hn hr
  refine ⟨hg.1, hg.2, ?_⟩
  intro s hrs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  exact Core.continuousBound_strict hn' hr' hrs

end BatchDrd
