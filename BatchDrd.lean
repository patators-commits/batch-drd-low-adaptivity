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

theorem exact_batch_and_sequential_optimum (n r : ℕ) (hr : 0 < r) :
    IsOptimal n n r (optimum n r) ∧ IsOptimal n 1 n (2 * (n : ℝ)) := by
  have hb := Core.exact_batch n r hr
  have hs := Core.exact_sequential n
  have htail : Core.tail = tail := rfl
  have hspan : Core.span = span := rfl
  have hp : Core.p = p := rfl
  constructor
  · rcases hb with ⟨⟨Pc, hfc, hvc, hsc⟩, hlow⟩
    refine ⟨⟨ofCorePolicy Pc, ofCore_fits hfc, ?_, ?_⟩, ?_⟩
    · intro x hx; rw [ofCore_output]; exact hvc x hx
    · unfold score; unfold Core.score Core.avg at hsc
      simpa [ofCore_spend, optimum, Core.optimum, htail, hspan, hp] using hsc
    · intro P hf hv
      have hle := hlow (toCorePolicy P) (toCore_fits hf) (by
        intro x hx; rw [toCore_output]; exact hv x hx)
      unfold score; unfold Core.score Core.avg at hle
      simpa [toCore_spend, optimum, Core.optimum, htail, hspan, hp] using hle
  · rcases hs with ⟨⟨Pc, hfc, hvc, hsc⟩, hlow⟩
    refine ⟨⟨ofCorePolicy Pc, ofCore_fits hfc, ?_, ?_⟩, ?_⟩
    · intro x hx; rw [ofCore_output]; exact hvc x hx
    · unfold score; unfold Core.score Core.avg at hsc
      simpa [ofCore_spend, htail, hspan, hp] using hsc
    · intro P hf hv
      have hle := hlow (toCorePolicy P) (toCore_fits hf) (by
        intro x hx; rw [toCore_output]; exact hv x hx)
      unfold score; unfold Core.score Core.avg at hle
      simpa [toCore_spend, htail, hspan, hp] using hle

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

theorem helly_nonconformal_triangle_gap :
    (∀ (H : Type) (D : Set (Set H)) (S : Set H), Terminal D S → PairwiseCompatible D S) ∧
    PairwiseCompatible triangleRegions Set.univ ∧
    ¬ Terminal triangleRegions Set.univ :=
  ⟨fun _ _ _ h => Core.DRD.terminal_implies_pairs h,
   Core.DRD.triangle_pairwise,
   Core.DRD.triangle_not_terminal⟩

theorem truncated_submodular_coverage {ι : Type*} [DecidableEq ι]
    (f : Finset ι → ℝ) (hm : MonoSet f) (hd : Diminishing f) (θ : ℝ) :
    MonoSet (truncated f θ) ∧
    Diminishing (truncated f θ) ∧
    (∀ A B : Finset ι, A ⊆ B → θ ≤ f A → truncated f θ A = truncated f θ B) :=
  ⟨Core.Coverage.truncated_mono hm θ,
   Core.Coverage.truncated_diminishing hm hd θ,
   fun _ _ hab hθ => Core.Coverage.saturation hm hab hθ⟩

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
  let F : Core.Metric.Embedding T E :=
    ⟨w, d, D, alpha, hw, hsum, ha, hd0, hdom, hstretch⟩
  exact Core.Metric.algorithm_transfer F use hu πd πT alg ρ hρ hopt halg

end BatchDrd
