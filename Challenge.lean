module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card

/-!
# Challenge Interface for OEIS A125696 (Almost All Finite Categories Are Monoids)

Self-contained public definitions and theorem statements (`sorry` placeholders) for the
unconditional proof of the Cruttwell-Leblanc conjecture (OEIS A125696) and its labelled and
unlabelled quantitative super-exponential decay rates, judged against `Solution.lean` via
`comparator`.
-/

@[expose] public section

namespace OeisA125696

/-- An arrow table for a category whose `n` morphisms are labelled by `Fin n`.
The source and target of an arrow are the identity arrows of its endpoints.
The table order in `compose f g` means first `f`, then `g`. -/
structure ArrowTable (n : ℕ) where
  source : Fin n → Fin n
  target : Fin n → Fin n
  compose : Fin n → Fin n → Option (Fin n)
  composable : ∀ f g, (∃ h, compose f g = some h) ↔ target f = source g
  endpoints : ∀ f g h, compose f g = some h → source h = source f ∧ target h = target g
  sourceIdentity : ∀ f, compose (source f) f = some f
  targetIdentity : ∀ f, compose f (target f) = some f
  associative : ∀ f g h,
    (compose f g).bind (fun fg => compose fg h) =
      (compose g h).bind (fun gh => compose f gh)

/-- Two tables represent isomorphic categories when a relabelling preserves the category
operations. -/
def Isomorphic {n : ℕ} (C D : ArrowTable n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ f, σ (C.source f) = D.source (σ f)) ∧
    (∀ f, σ (C.target f) = D.target (σ f)) ∧
    (∀ f g, Option.map σ (C.compose f g) = D.compose (σ f) (σ g))

/-- A category with one object, represented by its sole identity arrow. -/
def HasOneObject {n : ℕ} (C : ArrowTable n) : Prop :=
  ∃ e, ∀ f, C.source f = e ∧ C.target f = e

/-- The number of category isomorphism classes with `n` morphisms (OEIS A125696). -/
noncomputable def categoryCount (n : ℕ) : ℕ :=
  Nat.card (Quot (Isomorphic (n := n)))

/-- The number of monoid isomorphism classes with `n` elements (OEIS A058129). -/
noncomputable def monoidCount (n : ℕ) : ℕ :=
  Nat.card (Quot (fun C D : {C : ArrowTable n // HasOneObject C} => Isomorphic C.val D.val))

/-- The number of labelled category structures on `Fin n`. -/
noncomputable def labelledCategoryCount (n : ℕ) : ℕ :=
  Nat.card (ArrowTable n)

/-- The number of labelled one-object category (monoid) structures on `Fin n`. -/
noncomputable def labelledMonoidCount (n : ℕ) : ℕ :=
  Nat.card {C : ArrowTable n // HasOneObject C}

/-- Quantitative super-exponential decay of labelled multi-object categories on `Fin n`: for all
sufficiently large `n`, the ratio of labelled non-monoid categories to labelled monoids is at most
`exp (-(7 / 5) * n * log n)`. -/
theorem labelled_multiObject_ratio_superexp_decay :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((labelledCategoryCount n - labelledMonoidCount n : ℕ) : ℝ) /
        (labelledMonoidCount n : ℝ) ≤
        Real.exp (-(7 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  sorry

/-- Quantitative super-exponential decay of unlabelled multi-object category isomorphism classes:
for all sufficiently large `n`, the ratio `(categoryCount n - monoidCount n) / monoidCount n` is
at most `exp (-(2 / 5) * n * log n)`. -/
theorem multiObject_ratio_superexp_decay :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((categoryCount n - monoidCount n : ℕ) : ℝ) / (monoidCount n : ℝ) ≤
        Real.exp (-(2 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  sorry

/-- **OEIS A125696 (Cruttwell-Leblanc Conjecture, 2014)**: almost all finite categories are
monoids; the proportion `monoidCount n / categoryCount n` of one-object isomorphism classes among
all finite category isomorphism classes with `n` morphisms tends to `1` as `n -> infinity`. -/
theorem oeis_a125696 :
    Filter.Tendsto (fun n : ℕ => (monoidCount n : ℝ) / (categoryCount n : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

/-- Labelled Cruttwell-Leblanc theorem: the proportion of labelled one-object categories among all
labelled categories on `Fin n` tends to `1` as `n -> infinity`. -/
theorem labelled_monoid_proportion_tendsto_one :
    Filter.Tendsto (fun n : ℕ => (labelledMonoidCount n : ℝ) / (labelledCategoryCount n : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OeisA125696
