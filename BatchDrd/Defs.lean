module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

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

end BatchDrd
