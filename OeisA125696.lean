module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost All Finite Categories Are Monoids (OEIS A125696)

We prove unconditionally the conjecture of Geoff S. H. Cruttwell and Rejean Leblanc (2014),
recorded in OEIS A125696, that the proportion of monoids (one-object categories, OEIS A058129)
among isomorphism classes of finite categories with `n` morphisms tends to `1` as `n -> infinity`.

We also establish a quantitative super-exponential decay rate `exp (-(2 / 5) * n * log n)` for the
ratio of multi-object to one-object category isomorphism classes, together with the sharper
labelled decay rate `exp (-(7 / 5) * n * log n)` on `Fin n`, combining a 3-nilpotent monoid
lower bound with a categorical Kleitman-Rothschild-Spencer upper bound for `r >= 2` objects.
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

/-! ## Section 1: Logarithmic and Counting Estimates -/
section
open Real
open Nat (choose factorial ceil floor)
open Finset (univ range Icc)
open scoped Finset
private abbrev At (n : ℕ) := ArrowTable n
private abbrev HO {n : ℕ} := @HasOneObject n
private abbrev Is {n : ℕ} := @Isomorphic n
private abbrev Fs := Finset
private abbrev DE := DecidableEq
private abbrev EP := Equiv.Perm
private abbrev fI {α β : Type*} [Fintype α] [DE β] (f : α → β) : Fs β := Finset.univ.image f
private abbrev mF {α : Type*} {p : α → Prop} [DecidablePred p] {s : Fs α} {a : α} :=
  (Finset.mem_filter (p := p) (s := s) (a := a)).1
private abbrev mU {α : Type*} [DE α] {a : α} {s t : Fs α} :=
  (Finset.mem_union (a := a) (s := s) (t := t)).1
private abbrev mS {α : Type*} [DE α] {s t : Fs α} {a : α} :=
  (Finset.mem_sdiff (s := s) (t := t) (a := a)).1
private abbrev mP {α β : Type*} {s : Fs α} {t : Fs β} {p : α × β} :=
  (Finset.mem_product (s := s) (t := t) (p := p)).1
private abbrev Op := Option
private abbrev oL {a b : Prop} := @Or.inl a b
private abbrev oR {a b : Prop} := @Or.inr a b
private alias cS := Classical.choose_spec
private abbrev pF {α : Type*} [DE α] [Fintype α] {β : α → Type*} :=
  @Fintype.piFinset α _ _ β
private alias aa := le_trans
private alias ad := Finset.mem_union
private alias ae := Finset.mem_filter
private alias ag := Finset.sdiff_subset
private alias ah := Nat.cast_nonneg
private alias ai := Finset.card_le_card
private alias ak := mul_le_mul_of_nonneg_left
private alias al := mul_nonneg
private alias am := mul_le_mul_of_nonneg_right
private alias ao := pow_pos
private alias ap := mul_pos
private alias av := mul_le_mul
private alias aw := Finset.card_union_le
private alias ax := log_mul
private alias ay := Finset.mem_product
private alias az := Finset.mem_sdiff
private alias aB := Finset.filter_subset
private alias aD := log_pow
private alias aF := sq_nonneg
private alias aH := log_le_log
private alias aI := div_le_iff₀
private alias aJ := congr_arg
private alias aK := le_div_iff₀
private alias aN := Finset.mem_image
private alias aO := Finset.card_sdiff_of_subset
private alias aP := Finset.card_product
private alias aU := Nat.cast_le
private alias aW := Nat.cast_mul
private alias aX := congr_fun
private alias aY := Finset.sum_le_sum
private alias a0 := dif_pos
private alias a2 := Nat.cast_pos
private alias a3 := exp_pos
private alias a4 := Finset.mem_singleton
private alias a5 := div_nonneg
private alias a6 := Finset.mem_powerset
private alias a7 := Nat.cast_sub
private alias a8 := lt_of_not_ge
private alias ba := Nat.mul_le_mul_left
private alias bb := log_nonneg
private alias bc := Finset.mem_insert
private alias bd := mul_assoc
private alias bh := le_rfl
private alias bi := Finset.card_image_of_injective
private alias bk := Nat.sub_le
private alias bm := mul_comm
private alias bn := Option.some_injective
private alias bo := pow_le_pow_left₀
private alias bq := Finset.card_pos
private alias br := div_le_div_iff₀
private alias bs := Nat.cast_zero
private alias bv := log_exp
private alias bw := Nat.pow_le_pow_left
private alias bx := Finset.card_empty
private alias bz := pow_nonneg
private alias bA := Finset.mem_biUnion
private alias bB := Option.bind_some
private alias bC := lt_of_lt_of_le
private alias bD := Fintype.mem_piFinset
private alias bF := Finset.prod_const
private alias bG := Finset.card_univ
private alias bJ := Finset.not_nonempty_iff_eq_empty
private alias bK := Nat.mul_le_mul_right
private alias bL := Finset.mem_univ
private alias bM := Nat.cast_ofNat
private alias bN := Nat.succ_pos
private alias bO := exp_nat_mul
private alias bP := Finset.card_insert_le
private alias bR := log_le_sub_one_of_pos
private alias bX := if_neg
private alias b0 := Finset.mem_image_of_mem
private alias cb := Finset.mem_powersetCard
private alias cc := Fintype.card_fin
private alias ce := Nat.cast_pow
private alias cg := log_div
private alias ci := Fintype.card_piFinset
private alias cj := Finset.erase_subset
private alias ck := Finset.prod_nonneg
private alias cm := exp_nonneg
private alias cn := if_pos
private alias co := Finset.disjoint_left
private alias cs := le_of_eq
private alias ct := exp_add
private alias cv := Finset.card_biUnion_le
private alias cw := Finset.card_filter_le
private alias cx := Nat.ceil_lt_add_one
private alias cy := Finset.union_subset
private alias cz := Nat.one_le_cast
private alias cA := Nat.mul_le_mul
private alias cE := Finset.mem_compl
private alias cF := Finset.mem_inter
private alias cG := Real.exp_le_exp
private alias cI := add_one_le_exp
private alias cJ := log_le_log_iff
private alias cN := mul_pow
private alias cO := Finset.card_singleton
private alias cV := Finset.mem_range
private alias cX := le_of_not_gt
private alias cZ := pow_add
private alias c8 := Finset.filter_congr
private alias c9 := Finset.card_filter
private alias da := Classical.not_not
private alias db := Fintype.card_coe
private alias df := Finset.mul_sum
private alias dj := Finset.card_sdiff_add_card_eq_card
private alias dk := Finset.inter_subset_right
private alias dl := Nat.pow_le_pow_right
private alias dm := Nat.add_le_add_right
private alias dr := Nat.cast_one
private alias ds := Nat.cast_add
private alias dt := exp_ne_zero
private alias du := div_pos
private alias dv := Finset.mem_cons_self
private alias dw := Finset.card_image_le
private alias dx := Finset.card_powerset
private alias dy := Finset.card_biUnion
private alias dA := pow_le_pow_right₀
private alias dE := Nat.add_le_add
private alias dG := Nat.le_ceil
private alias dH := mul_zero
private alias dI := pow_mul
private alias dK := Nat.add_le_add_left
private alias dO := Finset.sum_const
private alias dR := Finset.mem_Icc
private alias dS := Nat.zero_le
private alias dU := le_of_lt
private alias dV := Finset.card_filter_add_card_filter_not
private alias dW := Finset.product_subset_product
private alias d0 := Nat.le_mul_of_pos_right
private alias d6 := Finset.cons_induction
private alias d7 := Finset.sum_product
private alias ea := Nat.succ_le_succ
private alias eb := mul_div_assoc
private alias ed := div_lt_iff₀
private alias ef := div_le_one
private alias ej := Finset.card_union_of_disjoint
private alias ek := div_le_div_of_nonneg_left
private alias el := Nat.le_div_iff_mul_le
private alias en := Nat.eq_zero_or_pos
private alias ep := log_le_iff_le_exp
private alias et := Finset.sum_comm
private alias eu := Nat.choose_pos
private alias ev := le_max_left
private alias ew := lt_div_iff₀
private alias ex := zero_le_one
private alias ey := add_le_add
private alias eA := zero_mul
private alias eD := Finset.eq_empty_iff_forall_notMem
private alias eE := Finset.card_le_card_of_injOn
private alias eF := div_le_div_of_nonneg_right
private alias eH := Finset.card_powersetCard
private alias eI := Nat.card_eq_fintype_card
private alias eJ := Finset.subset_union_left
private alias eK := Finset.disjoint_sdiff
private alias eP := Nat.lt_succ_of_le
private alias eQ := Finset.prod_cons
private alias eT := Finset.mem_cons
private alias eV := Nat.mul_div_le
private alias eX := Nat.le_succ
private alias eY := one_le_pow₀
private alias eZ := pow_succ'
private alias e1 := Finset.exists_subset_card_eq
private alias e3 := Finset.union_sdiff_of_subset
private alias e4 := div_le_div_iff_of_pos_right
private alias e5 := Finset.inter_subset_left
private alias fa := Finset.notMem_empty
private alias fb := Finset.empty_subset
private alias fc := Nat.div_mul_le_self
private alias fe := Nat.factorial_pos
private alias ff := Finset.card_compl
private alias fh := Finset.prod_union
private alias fi := Finset.prod_sdiff
private alias fj := Nat.lt_succ_iff
private alias fk := mul_div_cancel₀
private alias fn := mul_left_comm
private alias fq := le_of_not_ge
private alias fs := Nat.add_mul
private alias ft := add_nonneg
private alias fv := Finset.card_sdiff_add_card_inter
private alias fz := Finset.sum_le_sum_of_subset
private alias fE := Finset.subset_union_right
private alias fH := Finset.card_erase_of_mem
private alias fK := Finset.prod_mul_distrib
private alias fL := Nat.add_sub_cancel_left
private alias fV := Finset.mem_cons_of_mem
private alias f0 := pow_le_pow_of_le_one
private alias f1 := Finset.card_eq_zero
private alias f3 := Nat.sub_add_cancel
private alias f4 := Finset.image_congr
private alias f7 := Nat.add_sub_of_le
private alias gb := Finset.fold_cons
private alias gc := Nat.le_add_right
private alias gd := Finset.sum_congr
private alias gf := Finset.mem_erase
private alias gk := Nat.floor_le
private alias gn := Finset.sdiff_eq_empty_iff_subset
private alias go := Finset.pred_card_le_card_erase
private alias gq := Finset.filter_subset_filter
private alias gw := Finset.sdiff_subset_sdiff
private alias gK := Finset.sum_range_succ
private alias gM := Nat.choose_zero_right
private alias gN := Finset.univ_eq_attach
private alias gT := Finset.add_sum_erase
private alias g2 := Nat.pos_of_ne_zero
private alias hH := Finset.card_range
private lemma eh {d : Type*} {s : Fs d} {f g : d → ℝ}
 (c : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
 induction s using d6 with
 | empty => simp
 | cons a s ha ih =>
  rw [eQ, eQ]
  exact av (h1 a (dv a s)) (ih (fun i b => c i (fV b)) (fun i b => h1 i (fV b)))
   (ck (fun i b => c i (fV b)))
   (aa (c a (dv a s)) (h1 a (dv a s)))
private lemma ch {b : Type*} {s : Fs b} {f g : b → ℕ}
 (h1 : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
 induction s using d6 with
 | empty => simp
 | cons a s ha ih => rw [eQ, eQ]; exact cA (h1 a (dv a s)) (ih (fun i c => h1 i (fV c)))
private def aG (m : ℕ) : Prop := (10 ^ 24 : ℝ) ≤ log m
private lemma aT {m : ℕ} (b : aG m) : (10 ^ 8 : ℝ) ≤ log m :=
 aa (by norm_num) b
private lemma iM : ∀ᶠ m : ℕ in Filter.atTop, aG m := by
 have h : Filter.Tendsto (fun m : ℕ => log m) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 exact h.eventually (Filter.eventually_ge_atTop (10 ^ 24 : ℝ))
private lemma ar {m : ℕ} (b : aG m) : 0 < log m := by unfold aG at b; linarith
private lemma aV (m : ℕ) (c : aG m) : (0 : ℝ) < m := by
 by_contra h
 have b : m = 0 := by have : (m : ℝ) ≤ 0 := cX h; exact_mod_cast le_antisymm this (ah m)
 subst b; have := ar c; simp at this
private lemma bE {m : ℕ} (q : aG m) (k : ℕ) (v : k ≤ 10) :
 log m ^ k ≤ (m : ℝ) := by
 have b : (0 : ℝ) < m := aV m q; have hL : (10 ^ 8 : ℝ) ≤ log m := aT q
 have j : 0 ≤ log m := by linarith
 have d : log m ^ 11 / (factorial 11 : ℝ) ≤ exp (log m) := pow_div_factorial_le_exp (log m) j 11
 rw [exp_log b] at d; have hfac : (factorial 11 : ℝ) ≤ log m := by
  have : (factorial 11 : ℝ) = 39916800 := by norm_num [factorial]
  linarith
 have l : log m ^ 10 ≤ m := by
  have o : 0 < (factorial 11 : ℝ) := by positivity
  have c : log m ^ 10 * (factorial 11 : ℝ) ≤ log m ^ 11 := by
   rw [pow_succ]; exact ak hfac (by positivity)
  exact aa ((aK o).2 c) d
 have i : 1 ≤ log m := by linarith
 exact aa (dA i v) l
private lemma dZ {m : ℕ} (c : aG m) :
 (10 ^ 16 : ℝ) * log m ^ 7 ≤ m := by
 have h9 : log m ^ 9 ≤ m := bE c 9 (by omega); have i : (10 ^ 8 : ℝ) ≤ log m := aT c
 have b : (10 ^ 16 : ℝ) ≤ log m ^ 2 := by nlinarith only [i]
 have d : 0 ≤ log m ^ 7 := by positivity
 calc (10 ^ 16 : ℝ) * log m ^ 7
      ≤ log m ^ 2 * log m ^ 7 := am b d
  _ = log m ^ 9 := by ring
  _ ≤ (m : ℝ) := h9
private lemma be {m : ℕ} (b : aG m) : 10 ^ 16 ≤ m := by
 have h1 := bE b 2 (by omega); have c : (10 ^ 8 : ℝ) ≤ log m := aT b
 have : (10 ^ 16 : ℝ) ≤ m := by nlinarith only [h1, c]
 exact_mod_cast this
private lemma eS {m : ℕ} (c : aG m) :
 log (log m) ≤ log m / 10 ^ 11 := by
 set L := log m; have hL : (10 ^ 24 : ℝ) ≤ L := c; have b : 0 ≤ log L := bb (by linarith)
 have d := pow_div_factorial_le_exp (log L) b 2
 rw [exp_log (by linarith : (0 : ℝ) < L), show (factorial 2 : ℝ) = 2 by norm_num [factorial]] at d
 nlinarith
private lemma c7 {m : ℕ} (b : aG m) :
 log (log m) ≤ log m / 5000 :=
 aa (eS b) (by have := ar b; linarith)
private lemma ca {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ b := aU.2 h
private lemma aE (k : ℕ) : (0 : ℝ) < ↑(k + 1) := a2.2 (bN k)
private lemma bY {m : ℕ} (b : aG m) :
 (10 ^ 12 : ℝ) * log m ≤ m := by
 have h1 : (10 ^ 24 : ℝ) ≤ log m := b; have c := bE b 2 (by omega); nlinarith only [h1, c]
private lemma cP {m : ℕ} (b : aG m) :
 0 < log (log m) := by
 apply log_pos
 unfold aG at b; linarith
private lemma eo {v : ℝ} (b : 0 ≤ v) : 1 + v + v ^ 2 / 2 ≤ exp v := by
 have h := sum_le_exp_of_nonneg b 3; simp [Finset.sum_range_succ, factorial] at h; linarith
private lemma f8 : exp 1 < 3 := by
 have h1 : (5 / 6 : ℝ) ≤ exp (-(1 / 6)) := by linarith [cI (-(1 / 6))]
 have d : exp (1 / 6) ≤ 6 / 5 := by
  rw [exp_neg] at h1; have := ak h1 (a3 (1 / 6)).le; rw [mul_inv_cancel₀ (a3 (1 / 6)).ne'] at this
  linarith
 have c : exp (1 / 6) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 := bo (a3 _).le d 6; rw [← bO] at c
 have b : ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 := by norm_num
 rw [b] at c; linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]
private lemma bf : (2 / 3 : ℝ) < log 2 ∧ log 2 < 7 / 10 := by
 constructor
 · rw [lt_log_iff_exp_lt (by norm_num)]; have h1 : (14 / 15 : ℝ) ≤ exp (-(1 / 15)) := by
    linarith [cI (-(1 / 15))]
   have d : exp (1 / 15) ≤ 15 / 14 := by
    rw [exp_neg] at h1; have := ak h1 (a3 (1 / 15)).le
    rw [mul_inv_cancel₀ (a3 (1 / 15)).ne'] at this; linarith
   have c : exp (1 / 15) ^ 10 ≤ (15 / 14 : ℝ) ^ 10 := bo (a3 _).le d 10; rw [← bO] at c
   have b : ((10 : ℕ) : ℝ) * (1 / 15 : ℝ) = 2 / 3 := by norm_num
   rw [b] at c; linarith [show (15 / 14 : ℝ) ^ 10 < 2 by norm_num]
 · rw [log_lt_iff_lt_exp (by norm_num)]
   have h := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 4
   simp [Finset.sum_range_succ, factorial] at h; linarith
private lemma d3 (N : ℕ) : ∀ e : ℕ, choose N e * factorial e ≤ N ^ e
 | 0 => by simp
 | e + 1 => by
  by_cases he : e < N
  · have ih := d3 (N - 1) e; have h1 : choose N (e + 1) * (e + 1) = N * choose (N - 1) e := by
     rcases N with _ | N'
     · omega
     · have h := Nat.add_one_mul_choose_eq N' e
       dsimp; linarith
    calc choose N (e + 1) * factorial (e + 1)
         = (choose N (e + 1) * (e + 1)) * factorial e := by rw [Nat.factorial_succ]; ring
     _ = N * (choose (N - 1) e * factorial e) := by rw [h1]; ring
     _ ≤ N * (N - 1) ^ e := ba N ih
     _ ≤ N * N ^ e := ba N (bw (bk N 1) e)
     _ = N ^ (e + 1) := by rw [eZ]
  · rw [Nat.choose_eq_zero_of_lt (by omega), eA]; exact dS _
private lemma iX {x : ℝ} (hx : 1 ≤ x) :
 log x ≤ x - 1 - (x - 1) ^ 2 / (2 * x) := by
 set u := x - 1; have hu : 0 ≤ u := by linarith
 have c : 0 < x := by linarith
 have i : 1 + u = x := by dsimp [u]; ring
 set v := x - 1 - (x - 1) ^ 2 / (2 * x); have b : v = u * (2 + u) / (2 * (1 + u)) := by
  have : 2 * x ≠ 0 := by positivity
  rw [i]; dsimp [v, u]; field_simp; ring
 have o : 0 ≤ v := by rw [b]; positivity
 have d : x ≤ 1 + v + v ^ 2 / 2 := by
  have k : 0 < 1 + u := by linarith
  have l : 1 + v + v ^ 2 / 2 - x = u ^ 4 / (8 * (1 + u) ^ 2) := by rw [b, ← i]; field_simp; ring
  have : 0 ≤ u ^ 4 / (8 * (1 + u) ^ 2) := by positivity
  linarith
 have j : x ≤ exp v := aa d (eo o); exact (ep c).2 j
private lemma ja {w : ℝ} (i : 0 ≤ w) (d : w < 1) :
 log (1 - w) ≤ -w - w ^ 2 / 4 := by
 have h1 : 0 < 1 - w := by linarith
 have j : 0 < 1 - w / 2 := by linarith
 have b : 0 < (1 - w / 2) ^ 2 := by positivity
 have k : 0 < (1 - w) / (1 - w / 2) ^ 2 := by positivity
 have c : log (1 - w) = 2 * log (1 - w / 2) + log ((1 - w) / (1 - w / 2) ^ 2) := by
  rw [cg h1.ne' b.ne', aD]
  push_cast; ring
 have ha : log (1 - w / 2) ≤ -w / 2 := by linarith [bR j]
 have hb : log ((1 - w) / (1 - w / 2) ^ 2) ≤ -(w ^ 2 / 4 / (1 - w / 2) ^ 2) := by
  have uS : (1 - w) / (1 - w / 2) ^ 2 - 1 = -(w ^ 2 / 4 / (1 - w / 2) ^ 2) := by
   rw [div_sub_one b.ne', ← neg_div]; congr 1; ring
  linarith [bR k]
 have hc : w ^ 2 / 4 ≤ w ^ 2 / 4 / (1 - w / 2) ^ 2 := by
  rw [aK b]; have hle : (1 - w / 2) ^ 2 ≤ 1 := by nlinarith
  nlinarith [aF w]
 linarith
private lemma f2 {s : ℝ} (o : 0 < s) :
 log s - 2 * s ≤ -log 2 - 1 - if s ≤ 1 / 2 then (s - 1 / 2) ^ 2 else (s - 1 / 2) ^ 2 / s := by
 have j : log s = log (2 * s) - log 2 := by rw [ax (by norm_num) o.ne']; ring
 split_ifs with hle
 · have c : 0 ≤ 1 - 2 * s := by linarith
   have b : 1 - 2 * s < 1 := by linarith
   have k := ja c b; have i : 1 - (1 - 2 * s) = 2 * s := by ring
   rw [i] at k; have q : (1 - 2 * s) ^ 2 / 4 = (s - 1 / 2) ^ 2 := by ring
   linarith
 · have l : 1 ≤ 2 * s := by linarith
   have k := iX l; have d : (2 * s - 1) ^ 2 / (2 * (2 * s)) = (s - 1 / 2) ^ 2 / s := by field_simp
   linarith
private lemma iY (N e : ℕ) (he : 1 ≤ e) :
 (choose N e : ℝ) ≤ (N * exp 1 / (e : ℝ)) ^ e := by
 have b : (0 : ℝ) < e := by positivity
 have h1 : (choose N e : ℝ) * (factorial e : ℝ) ≤ (N : ℝ) ^ e := by exact_mod_cast d3 N e
 have c : 0 < (factorial e : ℝ) := by positivity
 have j : (e : ℝ) ^ e / (factorial e : ℝ) ≤ exp (e : ℝ) := pow_div_factorial_le_exp (e : ℝ) b.le e
 have i : (e : ℝ) ^ e ≤ exp 1 ^ e * (factorial e : ℝ) := by rw [← bO, mul_one]; exact (aI c).1 j
 rw [div_pow, cN, aK (ao b e)]
 have d : (choose N e : ℝ) * e ^ e ≤ (choose N e : ℝ) * (exp 1 ^ e * (factorial e : ℝ)) :=
  ak i (ah _)
 calc (choose N e : ℝ) * e ^ e
      ≤ ((choose N e : ℝ) * (factorial e : ℝ)) * exp 1 ^ e := by linarith
  _ ≤ (N : ℝ) ^ e * exp 1 ^ e := am h1 (by positivity)
private lemma f5 (N K e E : ℕ) (w : e ≤ E) (hE : 1 ≤ E) (q : E ≤ N * K) :
 (choose N e : ℝ) * K ^ e ≤ ((N : ℝ) * K * exp 1 / (E : ℝ)) ^ E := by
 have c : (0 : ℝ) < E := by positivity
 have d : 1 ≤ (N : ℝ) * K * exp 1 / (E : ℝ) := by
  rw [one_le_div c]; have o : (E : ℝ) ≤ (N : ℝ) * K := by exact_mod_cast q
  have v : 1 ≤ exp 1 := one_le_exp (by norm_num); nlinarith
 rcases en e with rfl | he_pos
 · simp only [gM, dr, pow_zero, mul_one]
   exact eY d
 · have x := iY N e he_pos; have l : (0 : ℝ) < e := by positivity
   have k : (choose N e : ℝ) * K ^ e ≤ ((N : ℝ) * K * exp 1 / (e : ℝ)) ^ e := by
    calc (choose N e : ℝ) * K ^ e
         ≤ (N * exp 1 / (e : ℝ)) ^ e * (K : ℝ) ^ e := am x (by positivity)
     _ = ((N : ℝ) * K * exp 1 / (e : ℝ)) ^ e := by
       rw [← cN]; congr 1
       ring
   have y : (N : ℝ) * K * exp 1 / (E : ℝ) * ((E : ℝ) / e) = (N : ℝ) * K * exp 1 / (e : ℝ) := by
    field_simp
   have j : ((E : ℝ) / e) ^ e ≤ exp ((E : ℝ) - (e : ℝ)) := by
    have h1 : (E : ℝ) / e ≤ exp ((E : ℝ) / e - 1) := by linarith [cI ((E : ℝ) / e - 1)]
    have z : ((E : ℝ) / e) ^ e ≤ exp ((E : ℝ) / e - 1) ^ e := bo (by positivity) h1 e
    rw [← bO] at z; have B : (e : ℝ) * ((E : ℝ) / e - 1) = (E : ℝ) - (e : ℝ) := by field_simp
    rwa [B] at z
   have b : exp 1 ≤ (N : ℝ) * K * exp 1 / (E : ℝ) := by
    rw [aK c]; have o : (E : ℝ) ≤ (N : ℝ) * K := by exact_mod_cast q
    have v : 0 < exp 1 := a3 1; nlinarith
   have i : exp ((E : ℝ) - (e : ℝ)) ≤ ((N : ℝ) * K * exp 1 / (E : ℝ)) ^ (E - e) := by
    have uS : (E : ℝ) - (e : ℝ) = ↑(E - e) := by rw [a7 w]
    rw [uS, show (↑(E - e) : ℝ) = (↑(E - e) : ℝ) * 1 by ring, bO]; exact bo (a3 1).le b (E - e)
   calc (choose N e : ℝ) * K ^ e
        ≤ ((N : ℝ) * K * exp 1 / (e : ℝ)) ^ e := k
    _ = ((N : ℝ) * K * exp 1 / (E : ℝ)) ^ e * ((E : ℝ) / e) ^ e := by rw [← y, cN]
    _ ≤ ((N : ℝ) * K * exp 1 / (E : ℝ)) ^ e *
      ((N : ℝ) * K * exp 1 / (E : ℝ)) ^ (E - e) :=
      ak (aa j i) (by positivity)
    _ = ((N : ℝ) * K * exp 1 / (E : ℝ)) ^ E := by rw [← cZ, f7 w]
private lemma gU {p : ℝ} (i : 0 ≤ p) (j : p ≤ 1) :
 ∀ k : ℕ, (1 - p) ^ k ≤ 1 - (k : ℝ) * p + k ^ 2 * p ^ 2 / 2
 | 0 => by simp
 | k + 1 => by
  have ih := gU i j k; by_cases l : 1 ≤ (k : ℝ) * p
  · have h1 : (1 - p) ^ (k + 1) ≤ (1 - p) ^ k := f0 (by linarith) (by linarith) (eX k)
    have d : 1 - (k : ℝ) * p + k ^ 2 * p ^ 2 / 2 ≤
     1 - (↑(k + 1) : ℝ) * p + (↑(k + 1) : ℝ) ^ 2 * p ^ 2 / 2 := by
     push_cast
     nlinarith [aF p]
    exact aa h1 (aa ih d)
  · have o : (k : ℝ) * p < 1 := a8 l; rw [pow_succ]
    have c : (1 - p) ^ k * (1 - p) ≤ (1 - (k : ℝ) * p + k ^ 2 * p ^ 2 / 2) * (1 - p) :=
     am ih (by linarith)
    have b : (1 - (k : ℝ) * p + k ^ 2 * p ^ 2 / 2) * (1 - p) ≤
     1 - (↑(k + 1) : ℝ) * p + (↑(k + 1) : ℝ) ^ 2 * p ^ 2 / 2 := by
     push_cast
     have h3 : 0 ≤ (k : ℝ) ^ 2 * p ^ 3 := by positivity
     nlinarith [aF p]
    exact aa c b
private def au (M : ℕ) : ℕ := (Icc 1 M).fold max 1 (fun t => t ^ (M - t) ^ 2)
private lemma js (M : ℕ) : 1 ≤ au M := by
 unfold au
 induction (Icc 1 M) using d6 with
 | empty => simp
 | cons a s ha ih => rw [gb]; exact le_max_of_le_right ih
private lemma bT (M : ℕ) : 0 < (au M : ℝ) := by
 exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (js M)
private lemma gZ {α : Type*} (s : Fs α) (b : ℕ) (f : α → ℕ) {x : α}
 (d : x ∈ s) : f x ≤ s.fold max b f := by
 classical
 induction s using d6 with
 | empty => exact (fa _ d).elim
 | cons a t ha ih =>
  rw [gb]; rcases eT.1 d with rfl | c
  · exact ev _ _
  · exact le_max_of_le_right (ih c)
private lemma g0 {α : Type*} (s : Fs α) (b : ℕ) (f : α → ℕ) :
 s.fold max b f = b ∨ ∃ x ∈ s, s.fold max b f = f x := by
 classical
 induction s using d6 with
 | empty => left; simp
 | cons a t ha ih =>
  rw [gb]; by_cases h : t.fold max b f ≤ f a
  · right; exact ⟨a, dv a t, max_eq_left h⟩
  · rw [max_eq_right (fq h)]; rcases ih with hb | ⟨x, hxt, hx⟩
    · left; exact hb
    · right; exact ⟨x, eT.2 (oR hxt), hx⟩
private lemma jt {M t : ℕ} (c : 1 ≤ t) (b : t ≤ M) :
 t ^ (M - t) ^ 2 ≤ au M :=
 gZ (Icc 1 M) 1 (fun s => s ^ (M - s) ^ 2) (dR.2 ⟨c, b⟩)
private lemma fN {M t : ℕ} (d : 1 ≤ t) (i : t ≤ M) :
 ↑(M - t) ^ 2 * log t ≤ log (au M : ℝ) := by
 have h := jt d i; have j : ((t : ℝ) ^ (M - t) ^ 2) ≤ (au M : ℝ) := by exact_mod_cast h
 have b : (0 : ℝ) < t := by positivity
 have c := aH (ao b _) j; rwa [aD, ce] at c
private lemma dD {M : ℕ} (o : aG M) :
 (M : ℝ) ^ 2 * (log M - log (log M) - log 2 - 1 - 4 * log (log M) / log M) ≤ log (au M : ℝ) := by
 set L := log M; set b := log L; have hL : (10 ^ 8 : ℝ) ≤ L := aT o; have T : 0 < b := cP o
 have V : b ≤ L / 5000 := c7 o; have hML : (10 ^ 16 : ℝ) * L ^ 7 ≤ (M : ℝ) := dZ o
 have d : (0 : ℝ) < M := aV M o; set t : ℕ := floor ((M : ℝ) / (2 * L))
 have ab : (10 ^ 8 : ℝ) ≤ (M : ℝ) / (2 * L) := by
  rw [aK (by linarith)]; have W : L ^ 3 ≤ (M : ℝ) := bE o 3 (by omega); nlinarith [aF L]
 have b1 : (t : ℝ) ≤ (M : ℝ) / (2 * L) := gk (by positivity)
 have Y : (M : ℝ) / (2 * L) - 1 < (t : ℝ) := Nat.sub_one_lt_floor _; have aS : 1 ≤ t := by
  have : (2 : ℝ) ≤ t := by linarith
  exact_mod_cast (by linarith : (1 : ℝ) ≤ t)
 have K : t ≤ M := by
  have : (t : ℝ) ≤ M := by have : (M : ℝ) / (2 * L) ≤ M := div_le_self d.le (by linarith); linarith
  exact_mod_cast this
 have z := fN aS K; have c : (0 : ℝ) < 1 - 1 / L := by
  have : 1 / L < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith
 have B : (M : ℝ) / (2 * L) * (1 - 1 / L) ≤ t := by
  have : 1 ≤ (M : ℝ) / (2 * L) * (1 / L) := by
   have b3 : (M : ℝ) / (2 * L) * (1 / L) = (M : ℝ) / (2 * L ^ 2) := by ring
   rw [b3, aK (by positivity)]; have W : L ^ 3 ≤ (M : ℝ) := bE o 3 (by omega); nlinarith [aF L]
  nlinarith
 have v : L - b - log 2 - 2 / L ≤ log t := by
  have h1 : log ((M : ℝ) / (2 * L) * (1 - 1 / L)) ≤ log t := aH (by positivity) B
  have h2 : log ((M : ℝ) / (2 * L) * (1 - 1 / L)) =
   L - log 2 - b + log (1 - 1 / L) := by
   rw [ax (by positivity) c.ne', cg d.ne' (by positivity), ax (by norm_num) (ar o).ne']; ring
  have W : -2 / L ≤ log (1 - 1 / L) := by
   have hw1 : 1 / L ≤ 1 / 2 := by rw [br (ar o) (by norm_num)]; linarith
   have J : log ((1 - 1 / L)⁻¹) ≤ (1 - 1 / L)⁻¹ - 1 := bR (inv_pos.2 c); rw [log_inv] at J
   have b4 : (1 - 1 / L)⁻¹ - 1 ≤ 2 / L := by
    rw [sub_le_iff_le_add, inv_eq_one_div, aI c]
    have hid : (1 + 2 / L) * (1 - 1 / L) - 1 = (1 / L) * (1 - 2 / L) := by ring
    have hpos : (0 : ℝ) ≤ (1 / L) * (1 - 2 / L) := al (by positivity) (by linarith); linarith
   have I : -2 / L ≤ log (1 - 1 / L) := by
    have : -2 / L = -(2 / L) := by ring
    linarith
   exact I
  have : L - b - log 2 - 2 / L = L - log 2 - b + (-2 / L) := by ring
  linarith
 have i : (↑(M - t) : ℝ) = (M : ℝ) - (t : ℝ) := a7 K
 have k : (M : ℝ) * (1 - 1 / (2 * L)) ≤ (↑(M - t) : ℝ) := by
  rw [i]; have : (M : ℝ) * (1 - 1 / (2 * L)) = (M : ℝ) - (M : ℝ) / (2 * L) := by ring
  linarith
 have x : (M : ℝ) ^ 2 * (1 - 1 / L) ≤ (↑(M - t) : ℝ) ^ 2 := by
  have X : 0 ≤ (M : ℝ) * (1 - 1 / (2 * L)) := by
   apply al d.le
   have : 1 / (2 * L) ≤ 1 := by rw [ef (by linarith)]; linarith
   linarith
  have h1 : ((M : ℝ) * (1 - 1 / (2 * L))) ^ 2 ≤ (↑(M - t) : ℝ) ^ 2 := bo X k 2
  have h2 : (M : ℝ) ^ 2 * (1 - 1 / L) ≤ ((M : ℝ) * (1 - 1 / (2 * L))) ^ 2 := by
   have : ((M : ℝ) * (1 - 1 / (2 * L))) ^ 2 - (M : ℝ) ^ 2 * (1 - 1 / L) =
    (M : ℝ) ^ 2 / (4 * L ^ 2) := by ring
   have : 0 ≤ (M : ℝ) ^ 2 / (4 * L ^ 2) := by positivity
   linarith
  exact aa h2 h1
 have b2 : log 2 ≤ 1 := by linarith only [bf.2]
 have j : 0 ≤ L - b - log 2 - 2 / L := by
  have : 2 / L ≤ 1 := by rw [ef (ar o)]; linarith
  linarith
 have F : (M : ℝ) ^ 2 * (1 - 1 / L) * (L - b - log 2 - 2 / L) ≤ ↑(M - t) ^ 2 * log t :=
  av x v j (by positivity)
 have w : L - b - log 2 - 1 - 4 * b / L ≤ (1 - 1 / L) * (L - b - log 2 - 2 / L) := by
  have O : (1 - 1 / L) * (L - b - log 2 - 2 / L) =
   L - b - log 2 - 1 + (b + log 2 - 2 + 2 / L) / L := by
   field_simp; ring
  rw [O]; have U : (10 : ℝ) ≤ b := by
   have : exp 10 ≤ L := by
    have W : exp 1 ≤ 3 := f8.le; have b5 : exp 10 = exp 1 ^ 10 := by rw [← bO]; norm_num
    rw [b5]; have : (exp 1) ^ 10 ≤ (3 : ℝ) ^ 10 := bo (a3 1).le W 10
    linarith [show (3 : ℝ) ^ 10 ≤ (10 ^ 8 : ℝ) by norm_num]
   exact (le_log_iff_exp_le (by linarith)).2 this
  have G : 0 ≤ log 2 := bb (by norm_num); have h2L : 0 ≤ 2 / L := by positivity
  have N : -(4 * b) ≤ b + log 2 - 2 + 2 / L := by linarith
  have : -(4 * b) / L ≤ (b + log 2 - 2 + 2 / L) / L := eF N (by linarith)
  have y : L - b - log 2 - 1 - 4 * b / L =
   L - b - log 2 - 1 + (-(4 * b) / L) := by ring
  linarith
 have l : (M : ℝ) ^ 2 * (L - b - log 2 - 1 - 4 * b / L) ≤
  (M : ℝ) ^ 2 * ((1 - 1 / L) * (L - b - log 2 - 2 / L)) :=
  ak w (by positivity)
 have q : (M : ℝ) ^ 2 * ((1 - 1 / L) * (L - b - log 2 - 2 / L)) =
  (M : ℝ) ^ 2 * (1 - 1 / L) * (L - b - log 2 - 2 / L) := by ring
 rw [q] at l; exact aa l (aa F z)
private lemma fW {M : ℕ} (d : aG M) :
 (99 / 100 : ℝ) * M ^ 2 * log M ≤ log (au M : ℝ) := by
 have h := dD d; set L := log M; set b := log L; have hL : (10 ^ 8 : ℝ) ≤ L := aT d
 have k : b ≤ L / 5000 := c7 d; have j : 0 < b := cP d
 have i : log 2 ≤ 1 := by linarith only [bf.2]
 have h4 : 4 * b / L ≤ 1 := by rw [ef (ar d)]; linarith
 have c : (99 / 100 : ℝ) * L ≤ L - b - log 2 - 1 - 4 * b / L := by linarith
 have : (M : ℝ) ^ 2 * ((99 / 100 : ℝ) * L) ≤ (M : ℝ) ^ 2 * (L - b - log 2 - 1 - 4 * b / L) :=
  ak c (by positivity)
 linarith
private lemma ji {m M : ℕ} (o : aG m) (w : m < M)
 (x : 9 * M ≤ 10 * m) :
 log (au m : ℝ) + (↑(M - m) : ℝ) * (↑(M + m) : ℝ) * 99 / 100 * log M ≤ log (au M : ℝ) := by
 have c6 : 1 ≤ m := aa (by norm_num) (be o)
 obtain ⟨t, z, K⟩ : ∃ t ∈ Icc 1 m, au m = t ^ (m - t) ^ 2 := by
  unfold au; rcases g0 (Icc 1 m) 1 (fun s => s ^ (m - s) ^ 2) with h1 | ⟨t, ht, hfeq⟩
  · exact ⟨m, dR.2 ⟨c6, bh⟩, by simp [h1]⟩
  · exact ⟨t, ht, hfeq⟩
 rcases dR.1 z with ⟨ht1, htm⟩; set L := log m; set c := log L; have hL : (10 ^ 8 : ℝ) ≤ L := aT o
 have hLL : c ≤ L / 5000 := c7 o; have e2 : 0 < c := cP o; have b : (0 : ℝ) < m := aV m o
 have c3 : log 2 ≤ 1 := by linarith only [bf.2]
 have y : (0 : ℝ) < t := by positivity
 have j : log (au m : ℝ) = ↑(m - t) ^ 2 * log t := by rw [K, ce, aD, ce]
 have b3 := dD o; have V : (t : ℝ) ≤ 2 * (m : ℝ) / L := by
  by_contra dp
  have b1 : 2 * (m : ℝ) / L < t := a8 dp; by_cases l : 10 * t ≤ m
  · set s := (t : ℝ) * L / m; have b6 : 2 < s := by
     dsimp [s]
     rw [ew b]; have := (ed (by linarith : (0 : ℝ) < L)).1 b1; linarith
    have c5 : s ≤ L / 10 := by
     dsimp [s]
     rw [br b (by norm_num)]; have : (10 : ℝ) * t ≤ m := by exact_mod_cast l
     nlinarith
    have k : log t = L - c + log s := by
     have b7 : (t : ℝ) = s * (m : ℝ) / L := by dsimp [s]; field_simp
     rw [b7, cg (by positivity) (by linarith), ax (by linarith) b.ne']; ring
    have uS : (↑(m - t) : ℝ) = (m : ℝ) * (1 - s / L) := by rw [a7 htm]; dsimp [s]; field_simp
    have dQ : ↑(m - t) ^ 2 * log t ≤ (m : ℝ) ^ 2 * (L - c + log s - (17 / 10 : ℝ) * s) := by
     rw [uS, k, cN, bd]; apply ak _ (by positivity)
     have ab : 0 < s / L := by positivity
     have b4 : s / L ≤ 1 / 10 := by rw [br (ar o) (by norm_num)]; linarith
     have X : 0 ≤ log s := bb (by linarith); have W : (1 - s / L) ^ 2 * log s ≤ log s := by
      have : (1 - s / L) ^ 2 ≤ 1 := by nlinarith only [ab, b4]
      nlinarith
     have h1 : (1 - s / L) ^ 2 * L = L - 2 * s + s * (s / L) := by field_simp; ring
     have h2 : -(1 - s / L) ^ 2 * c ≤ -c + 2 * s * (c / L) := by
      have : (0 : ℝ) ≤ (s / L) ^ 2 * c := by positivity
      have : -(1 - s / L) ^ 2 * c = -c + 2 * s * (c / L) - (s / L) ^ 2 * c := by field_simp; ring
      linarith
     have b8 : 2 * s * (c / L) ≤ (1 / 10 : ℝ) * s := by
      have : c / L ≤ 1 / 5000 := by rw [br (ar o) (by norm_num)]; linarith
      nlinarith
     have b5 : s * (s / L) ≤ (1 / 10 : ℝ) * s := by nlinarith
     nlinarith
    have d1 : log s - (17 / 10 : ℝ) * s ≤ -2 := by
     have T : (s : ℝ) ≠ 0 := by linarith
     have h1 : log (s / 2) ≤ s / 2 - 1 := bR (by linarith)
     have h2 : log s = log (s / 2) + log 2 := by rw [cg T (by norm_num)]; ring
     linarith [bf.2]
    have dP : 4 * c / L ≤ 1 / 100 := by rw [br (ar o) (by norm_num)]; linarith
    have : L - c - 2 < L - c - log 2 - 1 - 4 * c / L := by linarith [bf.2]
    have : (m : ℝ) ^ 2 * (L - c + log s - (17 / 10 : ℝ) * s) <
     (m : ℝ) ^ 2 * (L - c - log 2 - 1 - 4 * c / L) :=
     mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  · have c2 : (↑(m - t) : ℝ) ≤ (9 / 10 : ℝ) * m := by
     rw [a7 htm]; have : (m : ℝ) < (10 : ℝ) * t := by exact_mod_cast a8 l
     linarith
    have k : log t ≤ L := aH y (by exact_mod_cast htm)
    have hub : ↑(m - t) ^ 2 * log t ≤ (81 / 100 : ℝ) * m ^ 2 * L := by
     have O : (↑(m - t) : ℝ) ^ 2 ≤ (81 / 100 : ℝ) * m ^ 2 := by have := bo (ah _) c2 2; linarith
     exact aa (am O (bb (by exact_mod_cast ht1))) (ak k (by positivity))
    have hc := fW o; have : 0 < (m : ℝ) ^ 2 * L := by positivity
    linarith
 have N := fN ht1 (aa htm w.le)
 have I : (↑(M - t) : ℝ) ^ 2 - (↑(m - t) : ℝ) ^ 2 =
  (↑(M - m) : ℝ) * ((↑(M + m) : ℝ) - 2 * (t : ℝ)) := by
  rw [a7 (aa htm w.le), a7 htm, a7 w.le, ds]; ring
 have B : log M ≤ L + 1 := by
  have cR : (M : ℝ) ≤ (10 / 9 : ℝ) * m := by
   have : (9 : ℝ) * M ≤ (10 : ℝ) * m := by exact_mod_cast x
   linarith
  have F : (0 : ℝ) < M := bC b (by exact_mod_cast w.le); have h1 := aH F cR
  rw [ax (by norm_num) b.ne'] at h1; have dq : log (10 / 9 : ℝ) ≤ 1 := by
   linarith [bR (by norm_num : (0 : ℝ) < 10 / 9)]
  linarith
 have q : 199 / 200 * log M ≤ log t := by
  have v : L - c - 3 ≤ log t := by
   have O : (↑(m - t) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := bo (ah _) (by exact_mod_cast bk m t) 2
   have G : 0 ≤ log t := bb (by exact_mod_cast ht1)
   have h1 : (m : ℝ) ^ 2 * (L - c - log 2 - 1 - 4 * c / L) ≤
    m ^ 2 * log t := by
    rw [j] at b3; exact aa b3 (am O G)
   have h2 := le_of_mul_le_mul_left h1 (show 0 < (m : ℝ) ^ 2 by positivity)
   have h4 : 4 * c / L ≤ 1 := by rw [ef (ar o)]; linarith
   linarith
  calc 199 / 200 * log M
       ≤ (199 / 200 : ℝ) * (L + 1) := ak B (by norm_num)
   _ ≤ L - c - 3 := by linarith
   _ ≤ log t := v
 have i : (199 / 200 : ℝ) * ↑(M + m) ≤ (↑(M + m) : ℝ) - 2 * (t : ℝ) := by
  have h4 : 2 * (t : ℝ) ≤ (4 / L) * (m : ℝ) := by
   have : 2 * (2 * (m : ℝ) / L) = (4 / L) * (m : ℝ) := by ring
   linarith
  have h4' : (4 / L) * (m : ℝ) ≤ (1 / 200 : ℝ) * m := by
   refine am ?_ b.le
   rw [br (ar o) (by norm_num)]; linarith
  have eM : (m : ℝ) ≤ ↑(M + m) := by exact_mod_cast Nat.le_add_left m M
  linarith
 have U : (↑(M + m) : ℝ) * 99 / 100 * log M ≤ ((↑(M + m) : ℝ) - 2 * (t : ℝ)) * log t := by
  have d : 0 < log M := bC (ar o) (aH b (by exact_mod_cast w.le))
  have Y : 0 ≤ 199 / 200 * log M := al (by norm_num) d.le
  have b2 : 0 ≤ (↑(M + m) : ℝ) - 2 * (t : ℝ) := aa (al (by norm_num) (ah _)) i
  have aS := av i q Y b2
  have c4 : (↑(M + m) : ℝ) * 99 / 100 * log M ≤
   ((199 / 200 : ℝ) * ↑(M + m)) * (199 / 200 * log M) := by
   have G : (0 : ℝ) ≤ ↑(M + m) * log M := al (ah _) d.le
   have hc : (99 / 100 : ℝ) ≤ (199 / 200 : ℝ) * (199 / 200 : ℝ) := by norm_num
   calc (↑(M + m) : ℝ) * 99 / 100 * log M
        = (99 / 100 : ℝ) * (↑(M + m) * log M) := by ring
    _ ≤ ((199 / 200 : ℝ) * (199 / 200 : ℝ)) * (↑(M + m) * log M) := am hc G
    _ = _ := by ring
  exact aa c4 aS
 have J : (↑(M - m) : ℝ) * ((↑(M + m) : ℝ) * 99 / 100 * log M) ≤
  (↑(M - m) : ℝ) * (((↑(M + m) : ℝ) - 2 * (t : ℝ)) * log t) :=
  ak U (ah _)
 calc log (au m : ℝ) +
       (↑(M - m) : ℝ) * (↑(M + m) : ℝ) * 99 / 100 * log M
      = ↑(m - t) ^ 2 * log t +
        (↑(M - m) : ℝ) * ((↑(M + m) : ℝ) * 99 / 100 * log M) := by
        rw [j]; ring
  _ ≤ ↑(m - t) ^ 2 * log t +
    (↑(M - m) : ℝ) * (((↑(M + m) : ℝ) - 2 * (t : ℝ)) * log t) :=
    add_le_add_right J _
  _ = ↑(M - t) ^ 2 * log t := by
    have c1 : (↑(M - m) : ℝ) * (((↑(M + m) : ℝ) - 2 * (t : ℝ)) * log t) =
     ((↑(M - t) : ℝ) ^ 2 - (↑(m - t) : ℝ) ^ 2) * log t := by
     rw [I]; ring
    rw [c1]; ring
  _ ≤ log (au M : ℝ) := N
private lemma bS {α j : Type*} [DE j]
 (S : Fs α) (T : Fs j) (c : α → j) (K : ℕ)
 (i : ∀ a ∈ S, c a ∈ T)
 (d : ∀ b ∈ T, #(S.filter fun a => c a = b) ≤ K) :
 #S ≤ #T * K := by
 classical
 have uS : S ⊆ T.biUnion (fun b => S.filter fun a => c a = b) :=
  fun a k => bA.2 ⟨c a, i a k, ae.2 ⟨k, rfl⟩⟩
 calc #S ≤ #(T.biUnion fun b => S.filter fun a => c a = b) :=
       ai uS
  _ ≤ ∑ b ∈ T, #(S.filter fun a => c a = b) := cv
  _ ≤ ∑ _b ∈ T, K := aY d
  _ = #T * K := by simp
private lemma d4 {α z y : Type*}
 (S : Fs α) (P : Fs z) (c : α → z → y) (b : z → Fs y)
 (v : ∀ a ∈ S, ∀ i ∈ P, c a i ∈ b i)
 (q : ∀ d ∈ S, ∀ j ∈ S, (∀ i ∈ P, c d i = c j i) → d = j) :
 #S ≤ ∏ i ∈ P, #(b i) := by
 classical
 let k : α → ∀ i : P, y := fun a i => c a i.1; let w : Fs (∀ i : P, y) := pF (fun i : P => b i.1)
 have h1 : #S ≤ #w := by
  refine eE k (fun a F => ?_) (fun d l j o B => ?_)
  · exact bD.2 (fun i => v a F i.1 i.2)
  · exact q d l j o (fun i G => aX B ⟨i, G⟩)
 have h2 : #w = ∏ i : P, #(b i.1) := ci _; have h3 : (∏ i : P, #(b i.1)) = ∏ i ∈ P, #(b i) := by
  rw [gN]; exact Finset.prod_attach P (fun x => #(b x))
 omega
private lemma eN {α o q : Type*}
 (S : Fs α) (P : Fs o) (c : α → o → q) (b : o → Fs q) (K : ℕ)
 (l : ∀ a ∈ S, ∀ i ∈ P, c a i ∈ b i)
 (cD : ∀ i ∈ P, #(b i) ≤ K)
 (k : ∀ d ∈ S, ∀ j ∈ S, (∀ i ∈ P, c d i = c j i) → d = j) :
 #S ≤ K ^ #P := by
 classical
 calc #S ≤ ∏ i ∈ P, #(b i) := d4 S P c b l k
  _ ≤ ∏ _i ∈ P, K := ch (fun i v => cD i v)
  _ = K ^ #P := by simp
private lemma e9 {α : Type*} (U : Fs α) (k : ℕ) :
 #(U.powerset.filter fun s => #s ≤ k) ≤ (#U + 1) ^ k := by
 classical
 induction k with
 | zero =>
  have uS : U.powerset.filter (fun s => #s ≤ 0) ⊆ {∅} := by
   intro s l; simp only [ae, a4, Nat.le_zero, f1] at l ⊢; exact l.2
  exact aa (ai uS) (by simp)
 | succ k ih =>
  have b : U.powerset.filter (fun s => #s ≤ k + 1) =
   U.powerset.filter (fun s => #s ≤ k) ∪ U.powersetCard (k + 1) := by
   ext s
   simp only [ad, ae, a6, cb]
   constructor
   · rintro ⟨h1, c⟩
     rcases Nat.lt_or_eq_of_le c with d | j
     · exact oL ⟨h1, fj.1 d⟩
     · exact oR ⟨h1, j⟩
   · rintro (⟨h1, c⟩ | ⟨h1, c⟩) <;> exact ⟨h1, by omega⟩
  rw [b]; have i : #(U.powersetCard (k + 1)) ≤ #U ^ (k + 1) := by
   rw [eH]; have h1 := d3 #U (k + 1); have c : 1 ≤ factorial (k + 1) := fe _; exact aa (d0 _ c) h1
  calc #(U.powerset.filter (fun s => #s ≤ k) ∪ U.powersetCard (k + 1))
       ≤ #(U.powerset.filter fun s => #s ≤ k) + #(U.powersetCard (k + 1)) := aw _ _
   _ ≤ (#U + 1) ^ k + #U ^ (k + 1) := ey ih i
   _ ≤ (#U + 1) ^ k + #U * (#U + 1) ^ k := by
     rw [eZ]; exact add_le_add_right (ba _ (bw (eX _) k)) _
   _ = (#U + 1) ^ (k + 1) := by ring
private lemma jF {α F G : Type*} [DE G]
 (S : Fs α) (P : Fs F) (b : α → F → G) (g : F → G)
 (o : F → Fs G) (K e : ℕ)
 (z : ∀ a ∈ S, ∀ i ∈ P, b a i ≠ g i → b a i ∈ o i)
 (cD : ∀ i ∈ P, #(o i) ≤ K)
 (v : ∀ a ∈ S, #(P.filter fun i => b a i ≠ g i) = e)
 (B : ∀ d ∈ S, ∀ c ∈ S, (∀ i ∈ P, b d i = b c i) → d = c) :
 #S ≤ choose #P e * K ^ e := by
 classical
 have h := bS S (P.powersetCard e) (fun a => P.filter fun i => b a i ≠ g i) (K ^ e)
  (fun a y => cb.2 ⟨aB _ P, v a y⟩)
  (fun D M => ?_)
 · simpa [Finset.card_powersetCard] using h
 · rcases cb.1 M with ⟨hDP, hDcard⟩; rw [← hDcard]
   refine eN _ D b o K (fun a y i w => ?_)
    (fun i w => cD i (hDP w)) (fun d l c k I => ?_)
   · rw [ae] at y; have J : i ∈ P.filter (fun j => b a j ≠ g j) := y.2 ▸ w
     exact z a y.1 i (hDP w) (mF J).2
   · rw [ae] at l k
     refine B d l.1 c k.1 (fun i w => ?_)
     by_cases x : i ∈ D
     · exact I i x
     · have h1 : b d i = g i := by
        by_contra q
        exact x (l.2 ▸ ae.2 ⟨w, q⟩)
       have L : b c i = g i := by
        by_contra q
        exact x (k.2 ▸ ae.2 ⟨w, q⟩)
       exact h1.trans L.symm
/-! ## Section 2: Arrow Tables and Monoid Lower Bound -/
private lemma fl {n : ℕ} {C D : At n}
 (hs : C.source = D.source) (ht : C.target = D.target) (hc : C.compose = D.compose) :
 C = D := by
 cases C; cases D; simp_all
private lemma dM (n : ℕ) : Finite (At n) := Finite.of_injective
  (fun C : At n => (C.source, C.target, C.compose))
  (fun _ _ h => by
   simp only [Prod.mk.injEq] at h
   exact fl h.1 h.2.1 h.2.2)
private lemma jw {n : ℕ} (C : At n) (f : Fin n) :
 C.source (C.source f) = C.source f :=
 (C.endpoints (C.source f) f f (C.sourceIdentity f)).1.symm
private lemma jx {n : ℕ} (C : At n) (f : Fin n) :
 C.target (C.source f) = C.source f :=
 (C.composable (C.source f) f).1 ⟨f, C.sourceIdentity f⟩
private lemma ie {n : ℕ} (C : At n) (f : Fin n) :
 C.source (C.target f) = C.target f :=
 ((C.composable f (C.target f)).1 ⟨f, C.targetIdentity f⟩).symm
private def a9 {n : ℕ} (C : At n) : Fs (Fin n) :=
 Finset.univ.filter (fun e => C.source e = e)
private lemma dh {n : ℕ} {C : At n} {e : Fin n} :
 e ∈ a9 C ↔ C.source e = e := by
 simp [a9]
private lemma d9 {n : ℕ} (C : At n) (f : Fin n) :
 C.source f ∈ a9 C :=
 dh.2 (jw C f)
private lemma hJ {n : ℕ} (C : At n) (f : Fin n) :
 C.target f ∈ a9 C :=
 dh.2 (ie C f)
private lemma e6 {n : ℕ} {C : At n} {e : Fin n} (c : e ∈ a9 C) :
 C.target e = e := by
 have b : C.source e = e := dh.1 c
 calc C.target e = C.target (C.source e) := by rw [b]
  _ = C.source e := jx C e
  _ = e := b
private lemma em {n : ℕ} (C : At n) (f g : Fin n) :
 C.compose f g = none ↔ C.target f ≠ C.source g := by
 rw [ne_eq, ← C.composable f g]
 cases C.compose f g <;> simp
private lemma dn {n : ℕ} {C : At n} {e : Fin n} (b : e ∈ a9 C)
 (f : Fin n) :
 C.compose e f = if C.source f = e then some f else none := by
 split_ifs with h
 · rw [← h]; exact C.sourceIdentity f
 · rw [em, e6 b]; exact Ne.symm h
private lemma er {n : ℕ} {C : At n} {e : Fin n} (b : e ∈ a9 C)
 (f : Fin n) :
 C.compose f e = if C.target f = e then some f else none := by
 split_ifs with h
 · rw [← h]; exact C.targetIdentity f
 · rw [em, dh.1 b]; exact h
private lemma io {n : ℕ} {C : At n} {f g h : Fin n}
 (d : C.compose f g = some h) (c : h ∈ a9 C) :
 h = C.source f ∧ h = C.target g := by
 have b := C.endpoints f g h d; exact ⟨(dh.1 c).symm.trans b.1, (e6 c).symm.trans b.2⟩
private lemma gi {n : ℕ} (hn : 1 ≤ n) (C : At n) :
 1 ≤ #(a9 C) :=
 bq.2 ⟨C.source ⟨0, hn⟩, d9 C ⟨0, hn⟩⟩
private lemma fy {n : ℕ} (C : At n) :
 HO C ↔ #(a9 C) = 1 := by
 constructor
 · rintro ⟨e, b⟩
   rw [Finset.card_eq_one]
   refine ⟨e, ?_⟩
   ext x
   simp only [dh, a4]
   exact ⟨fun c => c.symm.trans (b x).1, fun c => c ▸ (b e).1⟩
 · rw [Finset.card_eq_one]
   rintro ⟨e, b⟩
   refine ⟨e, fun f => ?_⟩
   have d : C.source f ∈ ({e} : Fs (Fin n)) := b ▸ d9 C f
   have i : C.target f ∈ ({e} : Fs (Fin n)) := b ▸ hJ C f
   exact ⟨a4.1 d, a4.1 i⟩
private def aZ {n : ℕ} (C : At n) : At n where
 source := C.target
 target := C.source
 compose f g := C.compose g f
 composable f g := (C.composable g f).trans eq_comm
 endpoints f g h hc := (C.endpoints g f h hc).symm
 sourceIdentity := C.targetIdentity
 targetIdentity := C.sourceIdentity
 associative f g h := (C.associative h g f).symm
private lemma hO {n : ℕ} (C : At n) : aZ (aZ C) = C :=
 fl rfl rfl rfl
private lemma jj (n : ℕ) : Function.Injective (aZ (n := n)) := Function.LeftInverse.injective hO
private lemma jy {n : ℕ} (C : At n) : a9 (aZ C) = a9 C := by
 ext e
 simp only [dh, aZ]
 refine ⟨fun h => ?_, fun h => e6 (dh.2 h)⟩
 calc C.source e = C.source (C.target e) := by rw [h]
  _ = C.target e := ie C e
  _ = e := h
private def dg {n : ℕ} (b : EP (Fin n)) (C : At n) : At n where
 source f := b (C.source (b.symm f))
 target f := b (C.target (b.symm f))
 compose f g := Option.map b (C.compose (b.symm f) (b.symm g))
 composable f g := by
  simp only [Option.map_eq_some_iff, b.injective.eq_iff]
  constructor
  · rintro ⟨_, ⟨a, c, rfl⟩⟩
    exact (C.composable _ _).1 ⟨a, c⟩
  · intro h; obtain ⟨a, c⟩ := (C.composable _ _).2 h; exact ⟨b a, a, c, rfl⟩
 endpoints f g h hc := by
  simp only [Option.map_eq_some_iff] at hc; rcases hc with ⟨a, c, rfl⟩
  simp only [Equiv.symm_apply_apply, b.injective.eq_iff]
  exact C.endpoints _ _ a c
 sourceIdentity f := by simp [C.sourceIdentity]
 targetIdentity f := by simp [C.targetIdentity]
 associative f g h := by
  cases h1 : C.compose (b.symm f) (b.symm g) <;>
   cases h2 : C.compose (b.symm g) (b.symm h)
  · simp
  · have := C.associative (b.symm f) (b.symm g) (b.symm h); rw [h1, h2] at this
    simpa using aJ (Option.map b) this
  · have := C.associative (b.symm f) (b.symm g) (b.symm h); rw [h1, h2] at this
    simpa using aJ (Option.map b) this
  · have := C.associative (b.symm f) (b.symm g) (b.symm h); rw [h1, h2] at this
    simpa using aJ (Option.map b) this
private lemma je {n : ℕ} (b : EP (Fin n)) (C : At n) :
 Is C (dg b C) :=
 ⟨b, fun f => by simp [dg], fun f => by simp [dg], fun f g => by simp [dg]⟩
private lemma jz {n : ℕ} (b : EP (Fin n)) (C : At n) :
 a9 (dg b C) = (a9 C).image b := by
 ext x
 simp only [dh, dg, aN]
 constructor
 · intro c
   refine ⟨b.symm x, b.injective ?_, b.apply_symm_apply x⟩
   simpa using c
 · rintro ⟨e, d, rfl⟩
   simp [d]
private lemma gg {n : ℕ} {C D : At n} (h : Is C D) :
 Is D C := by
 rcases h with ⟨b, hs, ht, hc⟩
 refine ⟨b.symm, fun f => ?_, fun f => ?_, fun f g => ?_⟩
 · apply b.injective; simpa using (hs (b.symm f)).symm
 · apply b.injective; simpa using (ht (b.symm f)).symm
 · have := aJ (Option.map b.symm) (hc (b.symm f) (b.symm g)).symm
   simpa [Option.map_map] using this
private lemma iv {n : ℕ} {C D : At n} (h : Is C D) :
 #(a9 C) = #(a9 D) := by
 rcases h with ⟨b, hs, _, _⟩; have c : (a9 C).image b = a9 D := by
  ext x
  simp only [aN, dh]
  constructor
  · rintro ⟨e, i, rfl⟩
    rw [← hs e, i]
  · intro d
    refine ⟨b.symm x, b.injective (by rw [hs, b.apply_symm_apply, d]), b.apply_symm_apply x⟩
 rw [← c, bi _ b.injective]
private lemma fA {n : ℕ} {C D : At n} (h : Is C D) :
 HO C → HO D := by
 simp only [fy, iv h, imp_self]
private noncomputable def cW (n : ℕ) : ℕ :=
 Nat.card (Quot (fun C D : {C : At n // ¬ HO C} => Is C.val D.val))
private lemma gO (n : ℕ) :
 categoryCount n = monoidCount n + cW n := by
 classical
 let o := Quot (Is (n := n)); let b := Quot (fun C D : {C : At n // HO C} => Is C.val D.val)
 let c := Quot (fun C D : {C : At n // ¬ HO C} => Is C.val D.val)
 let toFun : o → b ⊕ c := Quot.lift (fun C => if h : HO C then Sum.inl (Quot.mk _ ⟨C, h⟩)
    else Sum.inr (Quot.mk _ ⟨C, h⟩))
   (fun C D d => by
    by_cases l : HO C
    · have i : HO D := fA d l; simp only [a0 l, a0 i, Sum.inl.injEq]
      exact Quot.sound d
    · have i : ¬ HO D := fun i => l (fA (gg d) i); simp only [dif_neg l, dif_neg i, Sum.inr.injEq]
      exact Quot.sound d)
 let invFun : b ⊕ c → o :=
  Sum.elim (Quot.lift (fun C => Quot.mk _ C.val) (fun _ _ h => Quot.sound h))
   (Quot.lift (fun C => Quot.mk _ C.val) (fun _ _ h => Quot.sound h))
 have e : o ≃ b ⊕ c :=
  { toFun := toFun
    invFun := invFun
    left_inv := Quot.ind (fun C => by
     by_cases h : HO C <;> simp [toFun, invFun, h])
    right_inv := fun x => by
     rcases x with k | j
     · rcases Quot.exists_rep k with ⟨C, rfl⟩; simp [toFun, invFun, C.2]
     · rcases Quot.exists_rep j with ⟨C, rfl⟩
       simp [toFun, invFun, C.2] }
 let _ : Fintype (At n) := @Fintype.ofFinite _ (dM n)
 have _ : Finite b := Finite.of_surjective (Quot.mk _) Quot.exists_rep
 have _ : Finite c := Finite.of_surjective (Quot.mk _) Quot.exists_rep
 unfold categoryCount monoidCount cW; rw [Nat.card_congr e, Nat.card_sum]
private def di (n r : ℕ) : Fs (Fin n) := Finset.univ.filter fun i : Fin n => i.val < r
private lemma fo {n r : ℕ} (hr : r ≤ n) : #(di n r) = r := by
 have b : di n r = (univ : Fs (Fin r)).image (Fin.castLE hr) := by
  ext i
  simp only [di, ae, bL, true_and, aN]
  exact ⟨fun c => ⟨⟨i.val, c⟩, rfl⟩, fun ⟨j, d⟩ => d ▸ j.2⟩
 rw [b, bi _ (Fin.castLE_injective hr), Finset.card_fin]
private lemma iN {n : ℕ} (S T : Fs (Fin n)) (h : #S = #T) :
 ∃ l : EP (Fin n), S.image l = T := by
 classical
 have o : Sᶜ.card = Tᶜ.card := by rw [ff, ff, h]
 have b : ↥S ≃ ↥T := Fintype.equivOfCardEq (by rw [db, db, h])
 have c : ↥(Sᶜ) ≃ ↥(Tᶜ) := Fintype.equivOfCardEq (by rw [db, db, o])
 let d : Fin n → Fin n := fun x => if j : x ∈ S then (b ⟨x, j⟩).1 else (c ⟨x, cE.2 j⟩).1
 let i : Fin n → Fin n := fun y => if k : y ∈ T then (b.symm ⟨y, k⟩).1 else (c.symm ⟨y, cE.2 k⟩).1
 let l : EP (Fin n) :=
  { toFun := d
    invFun := i
    left_inv := fun x => by
     by_cases j : x ∈ S
     · have k : (b ⟨x, j⟩).1 ∈ T := (b ⟨x, j⟩).2; simp [d, i, j, k]
     · have k : (c ⟨x, cE.2 j⟩).1 ∉ T := cE.1 (c ⟨x, cE.2 j⟩).2; simp [d, i, j, k]
    right_inv := fun y => by
     by_cases k : y ∈ T
     · have j : (b.symm ⟨y, k⟩).1 ∈ S := (b.symm ⟨y, k⟩).2; simp [d, i, k, j]
     · have j : (c.symm ⟨y, cE.2 k⟩).1 ∉ S := cE.1 (c.symm ⟨y, cE.2 k⟩).2
       simp [d, i, k, j] }
 refine ⟨l, ?_⟩
 ext y
 simp only [aN]
 constructor
 · rintro ⟨x, j, rfl⟩
   change d x ∈ T; simp only [d, a0 j]
   exact (b ⟨x, j⟩).2
 · intro k; let x := b.symm ⟨y, k⟩
   refine ⟨x.1, x.2, ?_⟩
   change d x.1 = y; simp [d, x.2, x]
private noncomputable def aq {n : ℕ} (E : Fs (Fin n))
 (sr tg : Fin n → Fin n) : Fs (At n) :=
 let _ : Fintype (At n) := @Fintype.ofFinite _ (dM n)
 Finset.univ.filter (fun C => a9 C = E ∧ C.source = sr ∧ C.target = tg)
private lemma bp {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {C : At n} :
 C ∈ aq E sr tg ↔ a9 C = E ∧ C.source = sr ∧ C.target = tg := by
 simp [aq]
private lemma d8 {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {b l : At n} (v : b ∈ aq E sr tg) (w : l ∈ aq E sr tg)
 (q : ∀ f ∈ Eᶜ, ∀ g ∈ Eᶜ, b.compose f g = l.compose f g) :
 b = l := by
 rcases bp.1 v with ⟨j, i, k⟩; rcases bp.1 w with ⟨c, d, o⟩
 refine fl (i.trans d.symm) (k.trans o.symm) ?_
 funext f g; by_cases x : f ∈ E
 · rw [dn (j.symm ▸ x), dn (c.symm ▸ x), i, d]
 · by_cases y : g ∈ E
   · rw [er (j.symm ▸ y), er (c.symm ▸ y), k, o]
   · exact q f (cE.2 x) g (cE.2 y)
private lemma dY {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {C : At n} (j : C ∈ aq E sr tg) (f g : Fin n) :
 C.compose f g ∈ (Eᶜ.image some : Fs (Op (Fin n))) ∪
  if tg f = sr g then {some (sr f)} else {none} := by
 rcases bp.1 j with ⟨hE, hs, ht⟩; by_cases b : tg f = sr g
 · rw [cn b]; obtain ⟨h, i⟩ := (C.composable f g).2 (by rw [ht, hs]; exact b); rw [i, ad, aN, a4]
   by_cases d : h ∈ E
   · right; have := (io i (hE.symm ▸ d)).1; rw [this, hs]
   · left; exact ⟨h, cE.2 d, rfl⟩
 · rw [bX b]; have c : C.compose f g = none := (em C f g).2 (by rw [ht, hs]; exact b); simp [c]
private lemma iO {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n) :
 #(aq E sr tg) ≤ (Eᶜ.card + 1) ^ (Eᶜ.card ^ 2) := by
 let A := Eᶜ; let b : Fin n × Fin n → Fs (Op (Fin n)) := fun p =>
  A.image some ∪ if tg p.1 = sr p.2 then {some (sr p.1)} else {none}
 have h := eN (aq E sr tg) (A ×ˢ A) (fun C p => C.compose p.1 p.2) b (#A + 1)
  (fun C q p _ => dY q p.1 p.2)
  (fun p _ => by
   calc #(b p)
        ≤ #(A.image some) + #(if tg p.1 = sr p.2 then ({some (sr p.1)} : Fs _) else {none}) :=
          aw _ _
    _ ≤ #A + 1 := by
      rw [bi _ (bn _)]
      split_ifs <;> simp)
  (fun j c k d i => d8 c d (fun f l g o => i (f, g) (ay.2 ⟨l, o⟩)))
 simpa [Finset.card_product, sq, A] using h
private lemma gu {n : ℕ} (all : Fs (At n)) (E : Fs (Fin n))
 (B : ℕ) (G : ∀ sr tg : Fin n → Fin n, #(aq E sr tg) ≤ B) :
 #(all.filter fun C => a9 C = E) ≤ #E ^ (2 * Eᶜ.card) * B := by
 let S := all.filter (fun C => a9 C = E); let A := Eᶜ; by_cases o : E.Nonempty
 · obtain ⟨y, w⟩ := o; let l : Fs ((∀ _ : A, E) × (∀ _ : A, E)) := univ
   let b : (Fin n → Fin n) → ∀ _ : A, E := fun g a => if h : g a.1 ∈ E then ⟨g a.1, h⟩ else ⟨y, w⟩
   let c : (∀ _ : A, E) → Fin n → Fin n := fun g f => if k : f ∈ A then (g ⟨f, k⟩).1 else f
   have d : #l = #E ^ (2 * #A) := by simp [l, Fintype.card_prod, Fintype.card_pi, two_mul, pow_add]
   rw [← d]
   refine bS S l (fun C => (b C.source, b C.target)) B (fun _ _ => bL _) (fun z _ => ?_)
   have uS : S.filter (fun C => (b C.source, b C.target) = z) ⊆
    aq E (c z.1) (c z.2) := by
    intro C I; rcases mF I with ⟨hCS, hst⟩; have j : a9 C = E := (mF hCS).2
    have J : b C.source = z.1 := aJ Prod.fst hst; have K : b C.target = z.2 := aJ Prod.snd hst
    refine bp.2 ⟨j, ?_, ?_⟩
    · funext f; by_cases k : f ∈ A
      · have h1 := aJ (fun p : ∀ _ : A, E => (p ⟨f, k⟩).1) J; have q : C.source f ∈ E := j ▸ d9 C f
        simpa [b, c, k, q] using h1
      · have v : f ∈ E := Finset.notMem_compl.1 k; simpa [c, k] using dh.1 (j.symm ▸ v)
    · funext f; by_cases k : f ∈ A
      · have h1 := aJ (fun p : ∀ _ : A, E => (p ⟨f, k⟩).1) K; have q : C.target f ∈ E := j ▸ hJ C f
        simpa [b, c, k, q] using h1
      · have v : f ∈ E := Finset.notMem_compl.1 k; simpa [c, k] using e6 (j.symm ▸ v)
   exact aa (ai uS) (G _ _)
 · have F : E = ∅ := bJ.1 o; subst F; rcases en n with rfl | hn
   · simp only [bx, Finset.compl_empty, bG, cc, dH, pow_zero, one_mul]
     have uS : S ⊆ aq ∅ Fin.elim0 Fin.elim0 := by
      intro C _
      refine bp.2 ⟨Finset.eq_empty_of_isEmpty _, ?_, ?_⟩ <;> (funext i; exact Fin.elim0 i)
     exact aa (ai uS) (G _ _)
   · have x : S = ∅ := by
      ext C
      simp only [ae, fa, iff_false, S]
      rintro ⟨_, h⟩
      have := gi hn C; rw [h, bx] at this; omega
     change #S ≤ _; rw [x, bx]; exact dS _
private lemma i6 {n : ℕ} (hn : 1 ≤ n) (bound : ℕ → ℕ)
 (l : ∀ r ∈ Icc 2 n, ∀ sr tg : Fin n → Fin n, #(aq (di n r) sr tg) ≤ bound r) :
 cW n ≤ ∑ r ∈ Icc 2 n, r ^ (2 * (n - r)) * bound r := by
 classical
 let _ : Fintype (At n) := @Fintype.ofFinite _ (dM n)
 let j := Quot (fun C D : {C : At n // ¬ HO C} => Is C.val D.val)
 let b : Fs (At n) := (Icc 2 n).biUnion (fun r => Finset.univ.filter fun C => a9 C = di n r)
 have G : ∀ q : j, ∃ C ∈ b, ∃ w : ¬ HO C, Quot.mk _ ⟨C, w⟩ = q := by
  refine Quot.ind (fun ⟨C, w⟩ => ?_)
  set r := #(a9 C); have O : 1 ≤ r := gi hn C; have J : r ≠ 1 := fun h1 => w ((fy C).2 h1)
  have I : 2 ≤ r := by omega
  have i : r ≤ n := aa (Finset.card_le_univ _) (by simp)
  obtain ⟨L, K⟩ := iN (a9 C) (di n r) (by rw [fo i]); let D := dg L C; have z : Is C D := je L C
  have M : ¬ HO D := fun h => w (fA (gg z) h); have x : a9 D = di n r := (jz L C).trans K
  have o : D ∈ b := bA.2 ⟨r, dR.2 ⟨I, i⟩, ae.2 ⟨bL _, x⟩⟩
  have v : (Quot.mk (fun A B : {C : At n // ¬ HO C} => Is A.val B.val)
   ⟨D, M⟩) = Quot.mk _ ⟨C, w⟩ :=
   (Quot.sound (r := fun A B : {C : At n // ¬ HO C} => Is A.val B.val)
    z).symm
  exact ⟨D, o, M, v⟩
 choose f hf_mem hf_not hf_eq using G; have F : Function.Injective f := fun d c h => by
  have h1 := hf_eq d; have N := hf_eq c
  have uS : (⟨f d, hf_not d⟩ : {C : At n // ¬ HO C}) =
   ⟨f c, hf_not c⟩ := Subtype.ext h
  rw [← h1, ← N, uS]
 have _ : Fintype j := Fintype.ofFinite j; have y : cW n ≤ #b := by
  unfold cW; rw [eI, ← bG]; exact eE f (fun q _ => hf_mem q) (fun _ _ _ _ h => F h)
 calc cW n
      ≤ #b := y
  _ ≤ ∑ r ∈ Icc 2 n,
    #(Finset.univ.filter fun C : At n => a9 C = di n r) :=
    cv
  _ ≤ ∑ r ∈ Icc 2 n, r ^ (2 * (n - r)) * bound r := by
    refine aY (fun r hr => ?_)
    have i : r ≤ n := (dR.1 hr).2; have h := gu univ (di n r) (bound r) (l r hr)
    have k : (di n r)ᶜ.card = n - r := by rw [ff, cc, fo i]
    rwa [fo i, k] at h
private lemma iL {n : ℕ} (hn : 1 ≤ n) (bound : ℕ → ℕ)
 (c : ∀ E : Fs (Fin n), 2 ≤ #E → ∀ sr tg : Fin n → Fin n, #(aq E sr tg) ≤ bound #E) :
 labelledCategoryCount n - labelledMonoidCount n ≤
  ∑ r ∈ Icc 2 n, choose n r * r ^ (2 * (n - r)) * bound r := by
 classical
 let _ : Fintype (At n) := @Fintype.ofFinite _ (dM n)
 have d : labelledCategoryCount n = #(univ : Fs (At n)) := by
  simp [labelledCategoryCount, Nat.card_eq_fintype_card]
 have hmon : labelledMonoidCount n = #(Finset.univ.filter fun C : At n => HO C) := by
  unfold labelledMonoidCount; rw [eI, Fintype.card_subtype]
 have uS : labelledCategoryCount n - labelledMonoidCount n =
  #(Finset.univ.filter fun C : At n => ¬ HO C) := by
  rw [d, hmon]; have := dV (s := univ) (p := fun C : At n => HO C); omega
 rw [uS]
 have i : Finset.univ.filter (fun C : At n => ¬ HO C) ⊆ (Icc 2 n).biUnion (fun r =>
   ((univ : Fs (Fin n)).powersetCard r).biUnion
    (fun E => Finset.univ.filter fun C : At n => a9 C = E)) := by
  intro C q; rw [ae] at q; have v : 1 ≤ #(a9 C) := gi hn C
  have l : #(a9 C) ≠ 1 := fun h => q.2 ((fy C).2 h)
  have j : #(a9 C) ≤ n := aa (Finset.card_le_univ _) (by simp)
  refine bA.2 ⟨#(a9 C), dR.2 ⟨by omega, j⟩, ?_⟩
  exact bA.2 ⟨a9 C, cb.2 ⟨Finset.subset_univ _, rfl⟩, ae.2 ⟨bL _, rfl⟩⟩
 calc #(Finset.univ.filter fun C : At n => ¬ HO C)
      ≤ _ := ai i
  _ ≤ ∑ r ∈ Icc 2 n,
    #(((univ : Fs (Fin n)).powersetCard r).biUnion
     (fun E => Finset.univ.filter fun C : At n => a9 C = E)) :=
    cv
  _ ≤ ∑ r ∈ Icc 2 n, choose n r * r ^ (2 * (n - r)) * bound r := by
    refine aY (fun r hr => ?_)
    have k : 2 ≤ r := (dR.1 hr).1
    calc _ ≤ ∑ E ∈ (univ : Fs (Fin n)).powersetCard r,
          #(Finset.univ.filter fun C : At n => a9 C = E) :=
          cv
     _ ≤ ∑ _E ∈ (univ : Fs (Fin n)).powersetCard r,
       (r ^ (2 * (n - r)) * bound r) := by
       refine aY (fun E w => ?_)
       have b : #E = r := (cb.1 w).2; have h := gu univ E (bound r) (b ▸ c E (b ▸ k))
       have o : Eᶜ.card = n - r := by rw [ff, cc, b]
       rwa [b, o] at h
     _ = choose n r * r ^ (2 * (n - r)) * bound r := by simp [Finset.card_powersetCard, mul_assoc]
private def gj {n t : ℕ} (o : 1 ≤ t) (I : t ≤ n - 1)
 (F : {i : Fin n // t < i.val} → {i : Fin n // t < i.val} →
  {i : Fin n // 1 ≤ i.val ∧ i.val ≤ t}) : At n :=
 let hn : 2 ≤ n := by omega
 let e : Fin n := ⟨0, by omega⟩; let z : Fin n := ⟨1, by omega⟩
 let mul : Fin n → Fin n → Fin n := fun f g => if f.val = 0 then g else if g.val = 0 then f
  else if hf : t < f.val then
   if hg : t < g.val then (F ⟨f, hf⟩ ⟨g, hg⟩).1 else z
  else z
 { source := fun _ => e
   target := fun _ => e
   compose := fun f g => some (mul f g)
   composable := fun _ _ => by simp
   endpoints := fun _ _ _ _ => ⟨rfl, rfl⟩
   sourceIdentity := fun f => by simp [mul, e]
   targetIdentity := fun f => by
    simp only [mul, e, Option.some.injEq]
    split_ifs with h
    · exact Fin.ext h.symm
    · rfl
   associative := fun f g h => by
    simp only [bB, Option.some.injEq]
    by_cases k : f.val = 0
    · simp [mul, k]
    · by_cases l : g.val = 0
      · simp [mul, k, l]
      · by_cases q : h.val = 0
        · have d : (mul f g).val ≠ 0 := by
           simp only [mul, k, l, ↓reduceIte]
           split_ifs with v j
           · have := (F ⟨f, v⟩ ⟨g, j⟩).2.1; omega
           · exact Nat.one_ne_zero
           · exact Nat.one_ne_zero
          have c : mul (mul f g) h = mul f g := by simp [mul, d, q]
          have b : mul f (mul g h) = mul f g := by
           have x : mul g h = g := by simp [mul, l, q]
           rw [x]
          rw [c, b]
        · have G : 1 ≤ (mul f g).val ∧ (mul f g).val ≤ t := by
           simp only [mul, k, l, ↓reduceIte]
           split_ifs with v j
           · exact (F ⟨f, v⟩ ⟨g, j⟩).2
           · exact ⟨bh, o⟩
           · exact ⟨bh, o⟩
          have x : 1 ≤ (mul g h).val ∧ (mul g h).val ≤ t := by
           simp only [mul, l, q, ↓reduceIte]
           split_ifs with j hht
           · exact (F ⟨g, j⟩ ⟨h, hht⟩).2
           · exact ⟨bh, o⟩
           · exact ⟨bh, o⟩
          have d : (mul f g).val ≠ 0 := by omega
          have w : ¬ t < (mul f g).val := by omega
          have B : (mul g h).val ≠ 0 := by omega
          have y : ¬ t < (mul g h).val := by omega
          have c : mul (mul f g) h = z := by simp [mul, d, q, w]
          have b : mul f (mul g h) = z := by
           simp only [mul, k, B, ↓reduceIte, y, dite_false]
           split_ifs <;> rfl
          rw [c, b] }
private lemma fw {n : ℕ} (hn : 2 ≤ n) :
 au (n - 1) ≤ labelledMonoidCount n := by
 let _ : Fintype (At n) := @Fintype.ofFinite _ (dM n)
 have o : ∀ s : Fs ℕ, s ⊆ Icc 1 (n - 1) →
  s.fold max 1 (fun t => t ^ (n - 1 - t) ^ 2) ≤ labelledMonoidCount n := by
  classical
  intro s J
  induction s using d6 with
  | empty =>
   simp only [Finset.fold_empty]
   have k : 1 ≤ 1 := bh; have l : 1 ≤ n - 1 := by omega
   let c := gj k l (fun _ _ => ⟨⟨1, by omega⟩, bh, bh⟩)
   have h1 : HO c := ⟨⟨0, by omega⟩, fun _ => ⟨rfl, rfl⟩⟩; unfold labelledMonoidCount
   exact Nat.card_pos_iff.2 ⟨⟨⟨c, h1⟩⟩, inferInstance⟩
  | cons t s' hts ih =>
   rw [gb]
   refine max_le ?_ (ih (aa (Finset.subset_cons _) J))
   have O : t ∈ Icc 1 (n - 1) := J (dv t s'); rcases dR.1 O with ⟨k, l⟩
   let B := {i : Fin n // t < i.val}
   let q := {i : Fin n // 1 ≤ i.val ∧ i.val ≤ t}
   have M : Fintype.card B = n - 1 - t := by
    have e : Fin (n - 1 - t) ≃ B :=
     { toFun := fun j => ⟨⟨t + 1 + j.val, by have := j.2; omega⟩, by dsimp; omega⟩
       invFun := fun b => ⟨b.1.val - (t + 1), by have := b.1.2; have := b.2; omega⟩
       left_inv := fun j => Fin.ext (by dsimp; omega)
       right_inv := fun b => Subtype.ext (Fin.ext (by dsimp; have := b.2; omega)) }
    exact (Fintype.card_congr e).symm.trans (cc _)
   have N : Fintype.card q = t := by
    have e : Fin t ≃ q :=
     { toFun := fun j =>
        ⟨⟨j.val + 1, by have := j.2; omega⟩, by dsimp; omega, by dsimp; have := j.2; omega⟩
       invFun := fun z => ⟨z.1.val - 1, by have := z.2; omega⟩
       left_inv := fun j => Fin.ext (by dsimp)
       right_inv := fun z => Subtype.ext (Fin.ext (by dsimp; have := z.2; omega)) }
    exact (Fintype.card_congr e).symm.trans (cc _)
   let d : (B → B → q) → {C : At n // HO C} := fun L =>
    ⟨gj k l L, ⟨⟨0, by omega⟩, fun _ => ⟨rfl, rfl⟩⟩⟩
   have w : Function.Injective d := by
    intro F y heq; funext a b; have K := aJ (fun x => x.1.compose a.1 b.1) heq
    have G : a.1.val ≠ 0 := by have := a.2; omega
    have I : b.1.val ≠ 0 := by have := b.2; omega
    simp only [d, gj, G, I, ↓reduceIte, a.2, b.2, ↓reduceDIte, Option.some.injEq] at K
    exact Subtype.ext K
   have cD : Fintype.card (B → B → q) ≤ labelledMonoidCount n := by
    unfold labelledMonoidCount; rw [eI]; exact Fintype.card_le_of_injective d w
   have v : Fintype.card (B → B → q) = t ^ (n - 1 - t) ^ 2 := by
    simp [Fintype.card_pi, M, N, ← pow_mul, sq]
   rwa [← v]
 exact o (Icc 1 (n - 1)) (Finset.Subset.refl _)
private lemma ij (n : ℕ) :
 labelledMonoidCount n ≤ factorial n * monoidCount n := by
 classical
 let _ : Fintype (At n) := @Fintype.ofFinite _ (dM n); let M := {C : At n // HO C}
 let k := Quot (fun C D : M => Is C.val D.val); let _ : Fintype k := Fintype.ofFinite k
 have Y : ∀ q : k, ∃ C : M, Quot.mk _ C = q := Quot.exists_rep; choose N hrep_eq using Y
 have hle : #(univ : Fs M) ≤ #(univ : Fs k) * factorial n := by
  refine bS univ univ (Quot.mk _) (factorial n) (fun _ _ => bL _) (fun q _ => ?_)
  have o : ∀ A B : M, Relation.EqvGen (fun A B : M => Is A.val B.val) A B → Is A.val B.val := by
   intro A B W
   induction W with
   | rel _ _ h => exact h
   | refl _ => exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => by simp⟩
   | symm _ _ _ ih => exact gg ih
   | trans X _ _ _ _ z y =>
    rcases z with ⟨G, I, T, O⟩; rcases y with ⟨L, x, K, J⟩
    refine ⟨G.trans L, fun f => ?_, fun f => ?_, fun f g => ?_⟩
    · simp [I, x]
    · simp [T, K]
    · simp only [Equiv.trans_apply]
      rw [← J, ← O]
      cases X.val.compose f g <;> rfl
  have V : ∀ D : M, Quot.mk _ D = q → Is (N q).val D.val :=
   fun D hD => o (N q) D (Quot.eqvGen_exact ((hrep_eq q).trans hD.symm))
  let F := (univ : Fs M).filter (fun D => Quot.mk _ D = q)
  have w : ∀ D ∈ F, ∃ σ : EP (Fin n), dg σ (N q).val = D.val := by
   intro D hD; rcases V D (mF hD).2 with ⟨σ, hs, ht, hc⟩
   refine ⟨σ, fl ?_ ?_ ?_⟩
   · funext f; simp [dg, hs]
   · funext f; simp [dg, ht]
   · funext f g; simp [dg, hc]
  choose i v using w; have b : #(univ : Fs (EP (Fin n))) = factorial n := by
   rw [bG, Fintype.card_perm, cc]
  rw [← b]
  refine eE (fun D => if h : D ∈ F then i D h else Equiv.refl _) (fun _ _ => bL _)
   (fun d l c j b1 => ?_)
  have b3 : (if h : d ∈ F then i d h else Equiv.refl _) = i d l := a0 l
  have ab : (if h : c ∈ F then i c h else Equiv.refl _) = i c j := a0 j
  have U : i d l = i c j := b3.symm.trans (b1.trans ab); apply Subtype.ext
  rw [← v d l, ← v c j, U]
 unfold labelledMonoidCount monoidCount; rw [eI, eI, ← bG, ← bG, bm]; exact hle
private lemma ik {n : ℕ} (hn : 2 ≤ n) :
 au (n - 1) ≤ factorial n * monoidCount n :=
 aa (fw hn) (ij n)
private lemma hV {n : ℕ} (hn : 1 ≤ n) : 0 < monoidCount n := by
 let e : Fin n := ⟨0, hn⟩; let b : At n :=
  { source := fun _ => e
    target := fun _ => e
    compose := fun f g => some (if f.val = 0 then g else f)
    composable := fun _ _ => by simp
    endpoints := fun _ _ _ _ => ⟨rfl, rfl⟩
    sourceIdentity := fun f => by simp [e]
    targetIdentity := fun f => by
     simp only [e, Option.some.injEq]
     split_ifs with h
     · exact Fin.ext h.symm
     · rfl
    associative := fun f g h => by
     by_cases c : f.val = 0 <;> simp [c] }
 let _ : Fintype (At n) := @Fintype.ofFinite _ (dM n)
 have _ : Finite (Quot (fun C D : {C : At n // HO C} => Is C.val D.val)) :=
  Finite.of_surjective (Quot.mk _) Quot.exists_rep
 exact Nat.card_pos_iff.2 ⟨⟨Quot.mk _ ⟨b, ⟨e, fun _ => ⟨rfl, rfl⟩⟩⟩⟩, inferInstance⟩
/-! ## Section 3: Coarse Block Cover and Reducibility -/
private def aC {n : ℕ} (E : Fs (Fin n)) (C : At n)
 (X M : Fs (Fin n)) : Fs (Fin n) :=
 (Eᶜ \ M).filter (fun y => ∃ x ∈ X, ∃ z ∈ M, C.compose x z = some y)
private lemma c0 {n : ℕ} (E : Fs (Fin n)) (C : At n)
 (X M : Fs (Fin n)) : aC E C X M ⊆ Eᶜ \ M :=
 aB _ _
private lemma iP {n : ℕ} (E : Fs (Fin n)) {b c : At n}
 (X M : Fs (Fin n)) (h : ∀ x ∈ X, ∀ z ∈ M, b.compose x z = c.compose x z) :
 aC E b X M = aC E c X M := by
 ext y
 simp only [aC, ae]
 refine and_congr_right (fun _ => exists_congr (fun x => and_congr_right (fun d =>
  exists_congr (fun z => and_congr_right (fun i => by rw [h x d z i])))))
private lemma eG {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {b c : At n} (F : b ∈ aq E sr tg) (G : c ∈ aq E sr tg)
 {x z y w : Fin n} (j : b.compose x z = some y) (k : c.compose x z = some y)
 (I : b.compose z w = c.compose z w)
 (J : ∀ v ∈ Eᶜ, b.compose z w = some v → b.compose x v = c.compose x v) :
 b.compose y w = c.compose y w := by
 have d := b.associative x z w; have i := c.associative x z w; rw [j, bB] at d
 rw [k, bB, ← I] at i; rw [d, i]
 cases h : b.compose z w with
 | none => rfl
 | some v =>
  simp only [bB]
  by_cases K : v ∈ E
  · rcases bp.1 F with ⟨o, _, q⟩; rcases bp.1 G with ⟨l, _, B⟩
    rw [er (o.symm ▸ K), er (l.symm ▸ K), q, B]
  · exact J v (cE.2 K) h
private lemma iA {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {b c : At n} (B : b ∈ aq E sr tg) (F : c ∈ aq E sr tg)
 {u x z y : Fin n} (j : b.compose x z = some y) (k : c.compose x z = some y)
 (G : b.compose u x = c.compose u x)
 (J : ∀ v ∈ Eᶜ, b.compose u x = some v → b.compose v z = c.compose v z) :
 b.compose u y = c.compose u y := by
 have d := (b.associative u x z).symm; have i := (c.associative u x z).symm; rw [j, bB] at d
 rw [k, bB, ← G] at i; rw [d, i]
 cases h : b.compose u x with
 | none => rfl
 | some v =>
  simp only [bB]
  by_cases I : v ∈ E
  · rcases bp.1 B with ⟨w, q, _⟩; rcases bp.1 F with ⟨l, o, _⟩
    rw [dn (w.symm ▸ I), dn (l.symm ▸ I), q, o]
  · exact J v (cE.2 I) h
private lemma gE {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {d c : At n} (q : d ∈ aq E sr tg) (o : c ∈ aq E sr tg)
 (X M : Fs (Fin n)) (V : M ⊆ Eᶜ)
 (j : ∀ x ∈ X, ∀ a ∈ Eᶜ, d.compose x a = c.compose x a)
 (aS : ∀ a ∈ Eᶜ, ∀ x ∈ X, d.compose a x = c.compose a x)
 (K : ∀ u ∈ Eᶜ \ aC E d X M, ∀ w ∈ Eᶜ \ aC E d X M, d.compose u w = c.compose u w) :
 d = c := by
 set A := Eᶜ; set Y := aC E d X M; set U := A \ Y
 have hY : aC E c X M = Y := (iP E X M (fun x F z l => j x F z (V l))).symm; have G : M ⊆ U := by
  intro z l
  refine az.2 ⟨V l, fun b4 => ?_⟩
  exact (mS (c0 E d X M b4)).2 l
 have O : ∀ y ∈ Y, ∀ u ∈ U, d.compose y u = c.compose y u := by
  intro y hy u hu; obtain ⟨_, x, F, z, l, b⟩ := mF hy
  have i : c.compose x z = some y := (j x F z (V l)).symm.trans b
  exact eG q o b i (K z (G l) u hu) (fun v hv _ => j x F v hv)
 have T : ∀ u ∈ U, ∀ y ∈ Y, d.compose u y = c.compose u y := by
  intro u hu y hy; obtain ⟨_, x, F, z, l, b⟩ := mF hy
  have i : c.compose x z = some y := (j x F z (V l)).symm.trans b
  refine iA q o b i (aS u (ag hu) x F) (fun v hv _ => ?_)
  by_cases W : v ∈ Y
  · exact O v W z (G l)
  · exact K v (az.2 ⟨hv, W⟩) z (G l)
 have b1 : ∀ k ∈ Y, ∀ B ∈ Y, d.compose k B = c.compose k B := by
  intro k N B L; obtain ⟨_, x, F, z, l, b⟩ := mF N
  have i : c.compose x z = some k := (j x F z (V l)).symm.trans b
  exact eG q o b i (T z (G l) B L) (fun v hv _ => j x F v hv)
 refine d8 q o (fun f hf g hg => ?_)
 by_cases I : f ∈ Y <;> by_cases J : g ∈ Y
 · exact b1 f I g J
 · exact O f I g (az.2 ⟨hg, J⟩)
 · exact T f (az.2 ⟨hf, I⟩) g J
 · exact K f (az.2 ⟨hf, I⟩) g (az.2 ⟨hg, J⟩)
private lemma gx {n : ℕ} (E : Fs (Fin n)) (C : At n)
 (M : Fs (Fin n)) (k : ℕ) (V : 1 ≤ k) :
 ∃ X ⊆ Eᶜ, #X * k ≤ #(aC E C X M) ∧ ∀ u ∈ Eᶜ, #(aC E C {u} M \ aC E C X M) < k := by
 classical
 have q : ∀ c : ℕ, ∀ X : Fs (Fin n), X ⊆ Eᶜ → #X * k ≤ #(aC E C X M) →
  Eᶜ.card - #(aC E C X M) ≤ c →
  ∃ X' ⊆ Eᶜ, #X' * k ≤ #(aC E C X' M) ∧ ∀ u ∈ Eᶜ, #(aC E C {u} M \ aC E C X' M) < k := by
  intro c
  induction c with
  | zero =>
   intro X I cD F; have v : aC E C X M = Eᶜ := by
    refine Finset.eq_of_subset_of_card_le (aa (c0 E C X M) ag) ?_
    omega
   refine ⟨X, I, cD, fun u _ => ?_⟩
   have uS : aC E C {u} M \ aC E C X M = ∅ := by rw [v, gn]; exact aa (c0 E C {u} M) ag
   rw [uS, bx]; exact V
  | succ c ih =>
   intro X I cD F; by_cases G : ∃ u ∈ Eᶜ, k ≤ #(aC E C {u} M \ aC E C X M)
   · obtain ⟨u, O, W⟩ := G; have K : u ∉ X := by
      intro B; have uS : aC E C {u} M ⊆ aC E C X M := by
       intro y i; simp only [aC, ae, a4] at i ⊢; rcases i with ⟨hyM, x, rfl, z, l, hxz⟩
       exact ⟨hyM, x, B, z, l, hxz⟩
      have : #(aC E C {u} M \ aC E C X M) = 0 := by rw [gn.2 uS, bx]
      omega
     let b := insert u X; have o : b ⊆ Eᶜ := Finset.insert_subset_iff.2 ⟨O, I⟩
     have j : aC E C b M = aC E C X M ∪ aC E C {u} M := by
      ext y
      simp only [aC, b, ae, bc, ad, a4]
      constructor
      · rintro ⟨i, x, T, z, l, w⟩
        rcases T with rfl | N
        · exact oR ⟨i, x, rfl, z, l, w⟩
        · exact oL ⟨i, x, N, z, l, w⟩
      · rintro (⟨i, x, N, z, l, w⟩ | ⟨i, x, rfl, z, l, w⟩)
        · exact ⟨i, x, oR N, z, l, w⟩
        · exact ⟨i, x, oL rfl, z, l, w⟩
     have U : #(aC E C X M) + k ≤ #(aC E C b M) := by
      rw [j, ← Finset.union_sdiff_self_eq_union, ej eK]; omega
     have d : #b * k ≤ #(aC E C b M) := by
      rw [Finset.card_insert_of_notMem K, add_mul, one_mul]; omega
     have J : #(aC E C b M) ≤ Eᶜ.card := ai (aa (c0 E C b M) ag); exact ih b o d (by omega)
   · refine ⟨X, I, cD, fun u O => ?_⟩
     by_contra L
     exact G ⟨u, O, cX L⟩
 exact q Eᶜ.card ∅ (fb _) (by simp) (by simp)
private lemma iE {α : Type*} (A : Fs α)
 {L : ℕ} (y : 1 ≤ L) :
 ∃ M : Fin L → Fs α, (∀ j, M j ⊆ A) ∧ (∀ j, #(M j) ≤ #A / L + 1) ∧ (∀ a ∈ A, ∃ j, a ∈ M j) := by
 classical
 have x : Nonempty (Fin #A ≃ ↥(A : Set α)) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
 obtain ⟨e⟩ := x; let M : Fin L → Fs α := fun j =>
  (Finset.univ.filter fun i : Fin #A => i.val % L = j.val).image (fun i => (e i).1)
 refine ⟨M, fun j a w => ?_, fun j => ?_, fun a w => ?_⟩
 · rcases aN.1 w with ⟨i, _, rfl⟩; exact Finset.mem_coe.1 (e i).2
 · calc #(M j)
    ≤ #(Finset.univ.filter fun i : Fin #A => i.val % L = j.val) := dw
    _ ≤ #(range (#A / L + 1)) := by
      refine eE (fun i => i.val / L) (fun i _ => cV.2 (eP (Nat.div_le_div_right (dU i.2))))
       (fun b q c v o => ?_)
      have d : b.val % L = j.val := (mF q).2; have l : c.val % L = j.val := (mF v).2
      have k : b.val / L = c.val / L := o; have h1 := (Nat.div_add_mod b.val L).symm
      rw [k, d, ← l, Nat.div_add_mod] at h1; exact Fin.ext h1
    _ = #A / L + 1 := hH _
 · let i := e.symm ⟨a, Finset.mem_coe.2 w⟩
   refine ⟨⟨i.val % L, Nat.mod_lt _ y⟩, aN.2 ⟨i, ?_, by simp [i]⟩⟩
   exact ae.2 ⟨bL _, rfl⟩
private lemma i7 {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 {L k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) (M : Fin L → Fs (Fin n))
 (h3 : ∀ j, M j ⊆ Eᶜ) (hc : ∀ j, #(M j) ≤ Eᶜ.card / L + 1)
 (e2 : ∀ a ∈ Eᶜ, ∃ j, a ∈ M j)
 (l : At n → Fin L → Fs (Fin n))
 (hj : ∀ C, ∀ j, l C j ⊆ Eᶜ)
 (he : ∀ C, ∀ j, #(l C j) * k ≤ #(aC E C (l C j) (M j)))
 (fB : ∀ C, ∀ j, ∀ u ∈ Eᶜ, #(aC E C {u} (M j) \ aC E C (l C j) (M j)) < k)
 (q : ℕ) :
 let m := Eᶜ.card
 let S := (aq E sr tg).filter (fun C => (∃ j, #(aC E C (l C j) (M j)) = q) ∧
   (∀ j, #(aC E C (l C j) (M j)) ≤ q));
 #S ≤ L * 2 ^ m * (m + 2) ^ (2 * (q / k) * m) * (m + 1) ^ (q * L) *
  (m + 1) ^ (k * m * L) * (q + (m / L + 1) + k) ^ ((m - q) ^ 2) := by
 classical
 intro m S; let A := Eᶜ; have dQ : #A = m := rfl; let q' := q + (m / L + 1) + k
 have N : ∀ C ∈ S, ∃ j : Fin L, #(aC E C (l C j) (M j)) = q := fun C hC => (mF hC).2.1
 let W : At n → Fin L := fun C => if h : C ∈ S then Classical.choose (N C h) else ⟨0, hL⟩
 let dp := 2 ^ m * (m + 2) ^ (2 * (q / k) * m) * (m + 1) ^ (q * L) *
  (m + 1) ^ (k * m * L) * q' ^ ((m - q) ^ 2)
 suffices hper_j : ∀ b : Fin L, #(S.filter fun C => W C = b) ≤ dp by
  have h := bS S univ W dp (fun _ _ => bL _) (fun b _ => hper_j b); rw [bG, cc] at h
  calc #S ≤ L * dp := h
   _ = _ := by dsimp [dp, q']; ring
 intro b; let T := S.filter (fun C => W C = b); have B : ∀ C ∈ T, #(aC E C (l C b) (M b)) = q := by
  intro C hC; rcases mF hC with ⟨gR, rfl⟩; simpa [W, gR] using cS (N C gR)
 let hd := (m + 2) ^ (2 * (q / k) * m) * ((m + 1) ^ (q * L) *
  ((m + 1) ^ (k * m * L) * q' ^ ((m - q) ^ 2)))
 suffices hper_X : ∀ X ∈ A.powerset, #(T.filter fun C => l C b = X) ≤ hd by
  have h := bS T A.powerset (fun C => l C b) hd (fun C _ => a6.2 (hj C b)) hper_X; rw [dx, dQ] at h
  calc #T ≤ 2 ^ m * hd := h
   _ = dp := by dsimp [hd, dp]; ring
 intro X _; let V := T.filter (fun C => l C b = X); by_cases fQ : V.Nonempty
 · obtain ⟨hg, hi⟩ := fQ; have h2 : #X ≤ q / k := by
    rcases mF hi with ⟨dq, rfl⟩; exact (el hk).2 (B hg dq ▸ he hg b)
   let b3 : Fs (Fin n × Fin n) := X ×ˢ A ∪ A ×ˢ X; have h7 : #b3 ≤ 2 * (q / k) * m := by
    calc #b3 ≤ #(X ×ˢ A) + #(A ×ˢ X) := aw _ _
     _ = 2 * #X * m := by rw [aP, aP, dQ]; ring
     _ ≤ 2 * (q / k) * m := bK m (ba 2 h2)
   let hY : Fs (Op (Fin n)) := A.image some ∪ {none}
   let I : ∀ _ : b3, Fs (Op (Fin n)) := fun p => A.image some ∪ {some (sr p.1.1), none}
   let c6 : Fs (∀ _ : b3, Op (Fin n)) := pF I; have hB : #c6 ≤ (m + 2) ^ (2 * (q / k) * m) := by
    rw [ci]
    calc (∏ p : b3, #(I p))
         ≤ ∏ _p : b3, (m + 2) := ch (fun p _ => by
           calc #(I p)
                ≤ #(A.image some) + #({some (sr p.1.1), none} : Fs _) :=
                  aw _ _
            _ ≤ m + 2 := by
              rw [bi _ (bn _), dQ]; have hN := bP (some (sr p.1.1)) ({none} : Fs _)
              rw [cO] at hN
              exact dK hN m)
     _ = (m + 2) ^ #b3 := by simp
     _ ≤ (m + 2) ^ (2 * (q / k) * m) := dl (by omega) h7
   let G : At n → ∀ _ : b3, Op (Fin n) := fun C p => C.compose p.1.1 p.1.2
   let b4 := (m + 1) ^ (q * L) * ((m + 1) ^ (k * m * L) * q' ^ ((m - q) ^ 2))
   have hs : ∀ C ∈ V, G C ∈ c6 := by
    intro C hC; have ht : C ∈ aq E sr tg := (mF (mF (mF hC).1).1).1; rw [bD]; intro p
    have hm := dY ht p.1.1 p.1.2; simp only [I, ad, bc, a4] at hm ⊢; rcases hm with h | h
    · exact oL h
    · split_ifs at h
      · exact oR (oL (a4.1 h))
      · exact oR (oR (a4.1 h))
   suffices hper_tab : ∀ τ ∈ c6, #(V.filter fun C => G C = τ) ≤ b4 by
    exact aa (bS V c6 G b4 hs hper_tab) (bK b4 hB)
   intro τ _; let c3 := V.filter (fun C => G C = τ); let fX := A.powerset.filter fun s => #s ≤ q
   let c5 : Fs (Fin L → Fs (Fin n)) := pF (fun _ => fX); have hh : #c5 ≤ (m + 1) ^ (q * L) := by
    rw [ci, bF, bG, cc, dI]; exact bw (dQ ▸ e9 A q) L
   let F : At n → Fin L → Fs (Fin n) := fun C j => aC E C (l C j) (M j)
   have hl : ∀ C ∈ c3, F C ∈ c5 := by
    intro C hC; have gR : C ∈ S := (mF (mF (mF hC).1).1).1; rw [bD]; intro j
    refine ae.2 ⟨a6.2 (aa (c0 E C _ _) ag), ?_⟩
    exact (mF gR).2.2 j
   let hD := (m + 1) ^ (k * m * L) * q' ^ ((m - q) ^ 2)
   suffices hper_Y : ∀ J ∈ c5, #(c3.filter fun C => F C = J) ≤ hD by
    exact aa (bS c3 c5 F hD hl hper_Y) (bK hD hh)
   intro J _; let c4 := c3.filter (fun C => F C = J); let Y := A.powerset.filter fun s => #s ≤ k
   let b1 : Fs ((∀ _ : A, Fin L → Fs (Fin n))) := pF (fun _ => pF fun _ => Y)
   have ho : #b1 ≤ (m + 1) ^ (k * m * L) := by
    simp only [b1, ci, bF, bG, cc, db, dQ]
    have h1 : #Y ≤ (m + 1) ^ k := e9 A k
    calc (#Y ^ L) ^ m ≤ (((m + 1) ^ k) ^ L) ^ m :=
          bw (bw h1 L) m
     _ = (m + 1) ^ (k * m * L) := by rw [← dI, ← dI]; ring_nf
   let O : At n → ∀ _ : A, Fin L → Fs (Fin n) := fun C u j => aC E C {u.1} (M j) \ J j
   have hv : ∀ C ∈ c4, O C ∈ b1 := by
    intro C hC; have b6 : F C = J := (mF hC).2; rw [bD]; intro u; rw [bD]; intro j
    refine ae.2 ⟨a6.2 (aa ag (aa (c0 E C _ _) ag)), ?_⟩
    have := fB C j u.1 u.2; have hq : aC E C (l C j) (M j) = J j := aX b6 j; rw [hq] at this
    exact dU this
   suffices hper_E : ∀ Es ∈ b1, #(c4.filter fun C => O C = Es) ≤ q' ^ ((m - q) ^ 2) by
    exact aa (bS c4 b1 O (q' ^ ((m - q) ^ 2)) hv hper_E) (bK _ ho)
   intro Es hEs; let K := c4.filter (fun C => O C = Es); by_cases eM : K.Nonempty
   · obtain ⟨c, d⟩ := eM; have v : ∀ C ∈ K, aC E C X (M b) = J b := by
      intro C hC; have b6 : F C = J := (mF (mF hC).1).2
      have fx : l C b = X := (mF (mF (mF (mF hC).1).1).1).2; rw [← fx]; exact aX b6 b
     have b2 : #(J b) = q := by
      have cR : c ∈ T := (mF (mF (mF (mF d).1).1).1).1
      have fx : l c b = X := (mF (mF (mF (mF d).1).1).1).2; rw [← v c d, ← fx]; exact B c cR
     have c1 : J b ⊆ A := by rw [← v c d]; exact aa (c0 E c X (M b)) ag
     let U := A \ J b; have d1 : #U = m - q := by rw [aO c1, dQ, b2]
     let hf : ∀ z : Fin n, z ∈ A → Fin L := fun z hz => Classical.choose (e2 z hz)
     have hW : ∀ z (hz : z ∈ A), z ∈ M (hf z hz) := fun z hz => cS (e2 z hz)
     let o : Fin n × Fin n → Fs (Op (Fin n)) := fun p => if hp : p.1 ∈ A ∧ p.2 ∈ A then
       let j := hf p.2 hp.2
       ((J j ∪ M j ∪ Es ⟨p.1, hp.1⟩ j).image some) ∪
        if tg p.1 = sr p.2 then {some (sr p.1)} else {none}
      else ∅
     have ab : ∀ p ∈ U ×ˢ U, #(o p) ≤ q' := by
      intro p hp; rcases mP hp with ⟨hp1, hp2⟩; have i : p.1 ∈ A ∧ p.2 ∈ A := ⟨ag hp1, ag hp2⟩
      simp only [o, a0 i]
      set j := hf p.2 i.2; have hq : #(J j) ≤ q := by
       have fY : c ∈ S := (mF (mF (mF (mF (mF d).1).1).1).1).1
       have b6 : F c = J := (mF (mF d).1).2; rw [← aX b6 j]; exact (mF fY).2.2 j
      have h8 : #(M j) ≤ m / L + 1 := hc j; have h0 : #(Es ⟨p.1, i.1⟩ j) ≤ k - 1 := by
       have d2 : O c = Es := (mF d).2; have b6 : F c = J := (mF (mF d).1).2
       have jG := fB c j p.1 i.1; have hS : aC E c (l c j) (M j) = J j := aX b6 j; rw [hS] at jG
       have : Es ⟨p.1, i.1⟩ j = aC E c {p.1} (M j) \ J j :=
        (aX (aX d2 ⟨p.1, i.1⟩) j).symm
       rw [this]; omega
      have h1 : #(J j ∪ M j ∪ Es ⟨p.1, i.1⟩ j) ≤ q + (m / L + 1) + (k - 1) := by
       calc #(J j ∪ M j ∪ Es ⟨p.1, i.1⟩ j)
            ≤ #(J j ∪ M j) + #(Es ⟨p.1, i.1⟩ j) := aw _ _
        _ ≤ #(J j) + #(M j) + #(Es ⟨p.1, i.1⟩ j) := dm (aw _ _) _
        _ ≤ q + (m / L + 1) + (k - 1) := ey (ey hq h8) h0
      have b7 : #(if tg p.1 = sr p.2 then ({some (sr p.1)} : Fs _) else {none}) = 1 := by
       split_ifs <;> simp
      calc _ ≤ #((J j ∪ M j ∪ Es ⟨p.1, i.1⟩ j).image some) + 1 := by
            rw [← b7]; exact aw _ _
       _ = #(J j ∪ M j ∪ Es ⟨p.1, i.1⟩ j) + 1 := by rw [bi _ (bn _)]
       _ ≤ q + (m / L + 1) + k := by omega
     have aS : ∀ C ∈ K, ∀ p ∈ U ×ˢ U, C.compose p.1 p.2 ∈ o p := by
      intro C hC p hp; rcases mP hp with ⟨hp1, hp2⟩; have i : p.1 ∈ A ∧ p.2 ∈ A := ⟨ag hp1, ag hp2⟩
      have ht : C ∈ aq E sr tg := (mF (mF (mF (mF (mF (mF hC).1).1).1).1).1).1
      have hG : O C = Es := (mF hC).2; simp only [o, a0 i]
      set j := hf p.2 i.2; have hE := dY ht p.1 p.2; rcases mU hE with hA | b7
      · rcases aN.1 hA with ⟨y, hyA, hcy⟩; rw [← hcy]
        refine ad.2 (oL (aN.2 ⟨y, ?_, rfl⟩))
        by_cases hQ : y ∈ M j
        · exact ad.2 (oL (ad.2 (oR hQ)))
        · by_cases hX : y ∈ J j
          · exact ad.2 (oL (ad.2 (oL hX)))
          · refine ad.2 (oR ?_)
            rw [← aX (aX hG ⟨p.1, i.1⟩) j]
            refine az.2 ⟨?_, hX⟩
            exact ae.2 ⟨az.2 ⟨hyA, hQ⟩,
             p.1, Finset.mem_singleton_self _, p.2, hW p.2 i.2, hcy.symm⟩
      · exact ad.2 (oR b7)
     have hM : ∀ b5 ∈ K, ∀ dP ∈ K,
      (∀ p ∈ U ×ˢ U, b5.compose p.1 p.2 = dP.compose p.1 p.2) → b5 = dP := by
      intro b5 ha dP hb ih
      have h5 : b5 ∈ aq E sr tg := (mF (mF (mF (mF (mF (mF ha).1).1).1).1).1).1
      have h6 : dP ∈ aq E sr tg := (mF (mF (mF (mF (mF (mF hb).1).1).1).1).1).1
      have hK : G b5 = τ := (mF (mF (mF ha).1).1).2; have hP : G dP = τ := (mF (mF (mF hb).1).1).2
      have hU : G b5 = G dP := hK.trans hP.symm
      refine gE h5 h6 X (M b) (h3 b) (fun x hx a hy => aX hU ⟨(x, a), ad.2 (oL (ay.2 ⟨hx, hy⟩))⟩)
       (fun a hy x hx => aX hU ⟨(a, x), ad.2 (oR (ay.2 ⟨hy, hx⟩))⟩)
       (fun u hu w hw => ?_)
      rw [v b5 ha] at hu hw; exact ih (u, w) (ay.2 ⟨hu, hw⟩)
     have h := eN K (U ×ˢ U) (fun C p => C.compose p.1 p.2) o q' aS ab hM
     simpa [Finset.card_product, d1, sq] using h
   · change #K ≤ _; rw [bJ.1 eM]; simp
 · change #V ≤ _; rw [bJ.1 fQ]; simp
private def ac {n : ℕ} (E : Fs (Fin n)) (C : At n) : Fs (Fin n) :=
 Eᶜ.filter (fun h => ∃ x ∈ Eᶜ, ∃ y ∈ Eᶜ, x ≠ h ∧ y ≠ h ∧ C.compose x y = some h)
private lemma eU {n : ℕ} (E : Fs (Fin n)) (C : At n) :
 ac E C ⊆ Eᶜ :=
 aB _ _
private lemma dB {n : ℕ} (E : Fs (Fin n)) (C : At n) :
 ac E (aZ C) = ac E C := by
 ext h
 simp only [ac, ae, cE]
 constructor
 · rintro ⟨k, x, i, y, d, c, b, j⟩
   exact ⟨k, y, d, x, i, b, c, j⟩
 · rintro ⟨k, x, i, y, d, c, b, j⟩
   exact ⟨k, y, d, x, i, b, c, j⟩
private lemma fO {α : Type*} (S : Fs α)
 (a b : α → α) (ha : ∀ z ∈ S, a z ≠ z) (hb : ∀ z ∈ S, b z ≠ z) :
 ∃ W ⊆ S, #S ≤ 5 * #W ∧ ∀ z ∈ W, a z ∉ W ∧ b z ∉ W := by
 classical
 suffices hrec : ∀ y : ℕ, ∀ T : Fs α, #T ≤ y → (∀ z ∈ T, a z ≠ z) → (∀ z ∈ T, b z ≠ z) →
  ∃ W ⊆ T, #T ≤ 5 * #W ∧ ∀ z ∈ W, a z ∉ W ∧ b z ∉ W from
  hrec #S S bh ha hb
 intro y
 induction y with
 | zero => intro T hT _ _; exact ⟨∅, fb _, by omega, fun _ h => (fa _ h).elim⟩
 | succ y ih =>
  intro T hT b1 V; by_cases X : T.Nonempty
  · let d : α → ℕ := fun z => #(T.filter fun u => a u = z) + #(T.filter fun u => b u = z)
    have b7 : ∑ z ∈ T, d z ≤ 2 * #T := by
     rw [Finset.sum_add_distrib]; have h1 : ∑ z ∈ T, #(T.filter fun u => a u = z) ≤ #T := by
      rw [← dy]
      · exact ai (Finset.biUnion_subset.2 (fun _ _ => aB _ _))
      · intro U _ N _ B; exact co.2 (fun u x v => B ((mF x).2.symm.trans (mF v).2))
     have h2 : ∑ z ∈ T, #(T.filter fun u => b u = z) ≤ #T := by
      rw [← dy]
      · exact ai (Finset.biUnion_subset.2 (fun _ _ => aB _ _))
      · intro U _ N _ B; exact co.2 (fun u x v => B ((mF x).2.symm.trans (mF v).2))
     omega
    obtain ⟨c, l, hle⟩ : ∃ c ∈ T, d c ≤ 2 := by
     by_contra ab
     have h3 : ∀ z ∈ T, 3 ≤ d z := fun z J => by by_contra hlt; exact ab ⟨z, J, by omega⟩
     have : 3 * #T ≤ ∑ z ∈ T, d z := by
      calc 3 * #T = ∑ _z ∈ T, 3 := by simp [mul_comm]
       _ ≤ ∑ z ∈ T, d z := aY h3
     have hpos : 1 ≤ #T := bq.2 X; omega
    let i : Fs α :=
     ({c, a c, b c} : Fs α) ∪ T.filter (fun u => a u = c) ∪ T.filter (fun u => b u = c)
    have M : #i ≤ 5 := by
     have h3 : #({c, a c, b c} : Fs α) ≤ 3 := by
      calc #({c, a c, b c} : Fs α)
           ≤ 1 + #({a c, b c} : Fs α) := by have := bP c ({a c, b c} : Fs α); omega
       _ ≤ 1 + (1 + 1) := by have := bP (a c) ({b c} : Fs α); simp at this; omega
       _ = 3 := rfl
     calc #i
          ≤ #(({c, a c, b c} : Fs α) ∪ T.filter fun u => a u = c) +
            #(T.filter fun u => b u = c) := aw _ _
      _ ≤ #({c, a c, b c} : Fs α) + d c := by
        have := aw ({c, a c, b c} : Fs α)
         (T.filter fun u => a u = c)
        dsimp [d]; omega
      _ ≤ 5 := by omega
    let O := T \ i; have k : c ∈ i := by simp [i]
    have b2 : #O < #T := Finset.card_lt_card ⟨ag, fun uS => (mS (uS l)).2 k⟩
    have b3 : #T ≤ #O + 5 := by
     have := fv T i; have b4 : #(T ∩ i) ≤ #i := ai dk; dsimp only [O] at *; omega
    obtain ⟨W', o, b6, I⟩ := ih O (by omega) (fun z J => b1 z (ag J)) (fun z J => V z (ag J))
    refine ⟨insert c W', Finset.insert_subset_iff.2 ⟨l, aa o ag⟩, ?_, ?_⟩
    · have F : c ∉ W' := fun h => (mS (o h)).2 k; rw [Finset.card_insert_of_notMem F]; omega
    · intro z J; rcases bc.1 J with Y | L
      · rw [Y]; constructor
        · intro j; rcases bc.1 j with w | K
          · exact b1 c l w
          · exact (mS (o K)).2 (by simp [i])
        · intro j; rcases bc.1 j with w | K
          · exact V c l w
          · exact (mS (o K)).2 (by simp [i])
      · have G : z ∈ O := o L; have aS : z ∈ T := ag G; have q : z ∉ i := (mS G).2; constructor
        · intro j; rcases bc.1 j with w | K
          · exact q (by simp [i, aS, w])
          · exact (I z L).1 K
        · intro j; rcases bc.1 j with w | K
          · exact q (by simp [i, aS, w])
          · exact (I z L).2 K
  · rw [bJ.1 X]; exact ⟨∅, fb _, by simp, fun _ h => (fa _ h).elim⟩
private lemma iw {α : Type*} (S : Fs α)
 (a b : α → α) (v : ∀ z ∈ S, a z ≠ z) (q : ∀ z ∈ S, b z ≠ z)
 (w : ℕ) (hw : 5 * w ≤ #S) :
 ∃ W ⊆ S, #W = w ∧ ∀ z ∈ W, a z ∉ W ∧ b z ∉ W := by
 classical
 obtain ⟨j, i, k, d⟩ := fO S a b v q; obtain ⟨W, c, l⟩ := e1 (show w ≤ #j by omega)
 exact ⟨W, aa c i, l, fun z o => ⟨fun h => (d z (c o)).1 (c h), fun h => (d z (c o)).2 (c h)⟩⟩
private lemma iq {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 {L k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) (M : Fin L → Fs (Fin n))
 (kI : ∀ j, M j ⊆ Eᶜ) (jM : ∀ j, #(M j) ≤ Eᶜ.card / L + 1)
 (hX : ∀ a ∈ Eᶜ, ∃ j, a ∈ M j)
 (G : At n → Fin L → Fs (Fin n))
 (jV : ∀ C, ∀ j, G C j ⊆ Eᶜ)
 (jN : ∀ C, ∀ j, #(G C j) * k ≤ #(aC E C (G C j) (M j)))
 (h0 : ∀ C, ∀ j, ∀ u ∈ Eᶜ, #(aC E C {u} (M j) \ aC E C (G C j) (M j)) < k)
 (q w : ℕ) :
 let m := Eᶜ.card
 let S := (aq E sr tg).filter (fun C => (∃ j, #(aC E C (G C j) (M j)) = q) ∧
   (∀ j, #(aC E C (G C j) (M j)) ≤ q) ∧
   q + 5 * w ≤ #(ac E C));
 #S ≤ L * 4 ^ m * (m + 2) ^ (2 * (q / k) * m) * (m + 1) ^ (q * L) *
  (m + 1) ^ (k * m * L) * (m + 1) ^ (2 * w) * (m + 2) ^ (2 * q * m) *
  (q + (m / L + 1) + k) ^ ((m - q - w) * (m - q)) := by
 classical
 intro m S; let A := Eᶜ; have dp : #A = m := rfl; have ky : 1 ≤ m + 1 := bN m
 let q' := q + (m / L + 1) + k
 have hP : ∀ C ∈ S, ∃ j : Fin L, #(aC E C (G C j) (M j)) = q := fun C hC => (mF hC).2.1
 let d1 : At n → Fin L := fun C => if h : C ∈ S then Classical.choose (hP C h) else ⟨0, hL⟩
 let ih := 2 ^ m * (2 ^ m * ((m + 2) ^ (2 * (q / k) * m) * ((m + 1) ^ (q * L) *
  ((m + 1) ^ (k * m * L) * ((m + 1) ^ (2 * w) *
   ((m + 2) ^ (2 * q * m) * q' ^ ((m - q - w) * (m - q))))))))
 suffices hper_j : ∀ c : Fin L, #(S.filter fun C => d1 C = c) ≤ ih by
  have h := bS S univ d1 ih (fun _ _ => bL _) (fun c _ => hper_j c); rw [bG, cc] at h
  have h4 : (2 : ℕ) ^ m * 2 ^ m = 4 ^ m := by rw [← cN]; norm_num
  calc #S ≤ L * ih := h
   _ = _ := by
     dsimp only [ih, q']
     have : L * (2 ^ m * (2 ^ m * ((m + 2) ^ (2 * (q / k) * m) * ((m + 1) ^ (q * L) *
      ((m + 1) ^ (k * m * L) * ((m + 1) ^ (2 * w) * ((m + 2) ^ (2 * q * m) *
      (q + (m / L + 1) + k) ^ ((m - q - w) * (m - q))))))))) =
      L * (2 ^ m * 2 ^ m) * (m + 2) ^ (2 * (q / k) * m) * (m + 1) ^ (q * L) *
       (m + 1) ^ (k * m * L) * (m + 1) ^ (2 * w) * (m + 2) ^ (2 * q * m) *
       (q + (m / L + 1) + k) ^ ((m - q - w) * (m - q)) := by ring
     rw [this, h4]
 intro c; let J := S.filter fun C => d1 C = c
 have c2 : ∀ C ∈ J, #(aC E C (G C c) (M c)) = q := by
  intro C hC; rcases mF hC with ⟨hD, rfl⟩; simpa [d1, hD] using cS (hP C hD)
 have I : ∀ C ∈ J, ∃ W ⊆ A \ aC E C (G C c) (M c),
  #W = w ∧ ∀ z ∈ W, ∃ a ∈ A \ W, ∃ b ∈ A \ W, C.compose a b = some z := by
  intro C hC; have hD : C ∈ S := (mF hC).1; have kw : q + 5 * w ≤ #(ac E C) := (mF hD).2.2.2
  let B := aC E C (G C c) (M c); let T := ac E C \ B; have kJ : 5 * w ≤ #T := by
   have := fv (ac E C) B; have kx : #(ac E C ∩ B) ≤ q := c2 C hC ▸ ai dk; dsimp only [T]; omega
  have fB : ∀ z : Fin n, z ∈ T → ∃ ab : Fin n × Fin n, ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 ≠ z ∧ ab.2 ≠ z ∧
    C.compose ab.1 ab.2 = some z := by
   intro z hz; obtain ⟨_, x, hx, y, hy, kD, kK, hc⟩ := mF (ag hz)
   exact ⟨(x, y), hx, hy, kD, kK, hc⟩
  let j0 : Fin n → Fin n := fun z => if hz : z ∈ T then (Classical.choose (fB z hz)).1 else z
  let j3 : Fin n → Fin n := fun z => if hz : z ∈ T then (Classical.choose (fB z hz)).2 else z
  obtain ⟨W, kc, h8, kA⟩ := iw T j0 j3
   (fun z hz => by simp only [j0, a0 hz]; exact (cS (fB z hz)).2.2.1)
   (fun z hz => by simp only [j3, a0 hz]; exact (cS (fB z hz)).2.2.2.1)
   w kJ
  refine ⟨W, aa kc (gw (eU E C) (Finset.Subset.refl _)), h8, fun z hz => ?_⟩
  have kj : z ∈ T := kc hz; have gR := cS (fB z kj); have hd := kA z hz
  simp only [j0, j3, a0 kj] at hd; exact ⟨_, az.2 ⟨gR.1, hd.1⟩, _, az.2 ⟨gR.2.1, hd.2⟩, gR.2.2.2.2⟩
 let hi : At n → Fs (Fin n) := fun C => if h : C ∈ J then Classical.choose (I C h) else ∅
 let fY := (m + 2) ^ (2 * (q / k) * m) * ((m + 1) ^ (q * L) *
  ((m + 1) ^ (k * m * L) * ((m + 1) ^ (2 * w) *
   ((m + 2) ^ (2 * q * m) * q' ^ ((m - q - w) * (m - q))))))
 change #J ≤ 2 ^ m * (2 ^ m * fY)
 rw [show 2 ^ m * (2 ^ m * fY) = #A.powerset * (2 ^ m * fY) by
  rw [dx, dp]]
 refine bS J A.powerset (fun C => G C c) (2 ^ m * fY) (fun C _ => a6.2 (jV C c)) (fun X _ => ?_)
 let h2 := J.filter (fun C => G C c = X); change #h2 ≤ 2 ^ m * fY
 rw [show 2 ^ m * fY = #A.powerset * fY by rw [dx, dp]]
 refine bS h2 A.powerset hi fY
  (fun C hC => by
   have i : C ∈ J := (mF hC).1; simp only [hi, a0 i, a6]
   exact aa (cS (I C i)).1 ag)
  (fun W _ => ?_)
 let b4 := h2.filter (fun C => hi C = W); by_cases hF : b4.Nonempty
 · obtain ⟨dq, hh⟩ := hF; have b2 : dq ∈ J := (mF (mF hh).1).1; have kC : #X ≤ q / k := by
    have c5 : G dq c = X := (mF (mF hh).1).2; rw [← c5]; exact (el hk).2 (c2 dq b2 ▸ jN dq c)
   have h8 : #W = w := by
    have fX : hi dq = W := (mF hh).2; rw [← fX]; simp only [hi, a0 b2]
    exact (cS (I dq b2)).2.1
   let hf : Fs (Fin n × Fin n) := X ×ˢ A ∪ A ×ˢ X; have kN : #hf ≤ 2 * (q / k) * m := by
    calc #hf ≤ #(X ×ˢ A) + #(A ×ˢ X) := aw _ _
     _ = 2 * #X * m := by rw [aP, aP, dp]; ring
     _ ≤ 2 * (q / k) * m := bK m (ba 2 kC)
   let b8 : ∀ _ : hf, Fs (Op (Fin n)) := fun p => A.image some ∪ {some (sr p.1.1), none}
   let hU : Fs (∀ _ : hf, Op (Fin n)) := pF b8; have j2 : #hU ≤ (m + 2) ^ (2 * (q / k) * m) := by
    rw [ci]
    calc (∏ p : hf, #(b8 p))
         ≤ ∏ _p : hf, (m + 2) := ch (fun p _ => by
           calc #(b8 p)
                ≤ #(A.image some) + #({some (sr p.1.1), none} : Fs _) :=
                  aw _ _
            _ ≤ m + 2 := by
              rw [bi _ (bn _), dp]; have hT := bP (some (sr p.1.1)) ({none} : Fs _)
              rw [cO] at hT
              exact dK hT m)
     _ = (m + 2) ^ #hf := by simp
     _ ≤ (m + 2) ^ (2 * (q / k) * m) := dl (by omega) kN
   let fx : At n → ∀ _ : hf, Op (Fin n) := fun C p => C.compose p.1.1 p.1.2
   have jY : ∀ C ∈ b4, fx C ∈ hU := by
    intro C hC; have hW : C ∈ aq E sr tg := (mF (mF (mF (mF hC).1).1).1).1; rw [bD]; intro p
    have hm := dY hW p.1.1 p.1.2; simp only [b8, ad, bc, a4] at hm ⊢; rcases hm with h | h
    · exact oL h
    · split_ifs at h
      · exact oR (oL (a4.1 h))
      · exact oR (oR (a4.1 h))
   let j7 := (m + 1) ^ (q * L) * ((m + 1) ^ (k * m * L) * ((m + 1) ^ (2 * w) *
    ((m + 2) ^ (2 * q * m) * q' ^ ((m - q - w) * (m - q)))))
   refine aa (bS b4 hU fx j7 jY (fun τ _ => ?_))
    (bK j7 j2)
   let fQ := b4.filter (fun C => fx C = τ); let jG := A.powerset.filter fun s => #s ≤ q
   let hR : Fs (Fin L → Fs (Fin n)) := pF (fun _ => jG); have jS : #hR ≤ (m + 1) ^ (q * L) := by
    rw [ci, bF, bG, cc, dI]; exact bw (dp ▸ e9 A q) L
   let dP : At n → Fin L → Fs (Fin n) := fun C j => aC E C (G C j) (M j)
   have jW : ∀ C ∈ fQ, dP C ∈ hR := by
    intro C hC; have hD : C ∈ S := (mF (mF (mF (mF hC).1).1).1).1; rw [bD]; intro j
    exact ae.2 ⟨a6.2 (aa (c0 E C _ _) ag), (mF hD).2.2.1 j⟩
   let j8 := (m + 1) ^ (k * m * L) * ((m + 1) ^ (2 * w) *
    ((m + 2) ^ (2 * q * m) * q' ^ ((m - q - w) * (m - q))))
   refine aa (bS fQ hR dP j8 jW (fun Ys _ => ?_))
    (bK j8 jS)
   let c1 := fQ.filter (fun C => dP C = Ys); let ht := A.powerset.filter fun s => #s ≤ k
   let ho : Fs (∀ _ : A, Fin L → Fs (Fin n)) := pF (fun _ => pF fun _ => ht)
   have jX : #ho ≤ (m + 1) ^ (k * m * L) := by
    simp only [ho, ci, bF, bG, cc, db, dp]
    calc (#ht ^ L) ^ m ≤ (((m + 1) ^ k) ^ L) ^ m :=
          bw (bw (e9 A k) L) m
     _ = (m + 1) ^ (k * m * L) := by rw [← dI, ← dI]; ring_nf
   let e2 : At n → ∀ _ : A, Fin L → Fs (Fin n) := fun C u j => aC E C {u.1} (M j) \ Ys j
   have jZ : ∀ C ∈ c1, e2 C ∈ ho := by
    intro C hC; have hE : dP C = Ys := (mF hC).2; rw [bD]; intro u; rw [bD]; intro j
    refine ae.2 ⟨a6.2 (aa ag (aa (c0 E C _ _) ag)), ?_⟩
    have := h0 C j u.1 u.2; have kf : aC E C (G C j) (M j) = Ys j := aX hE j; rw [kf] at this
    exact dU this
   let j9 := (m + 1) ^ (2 * w) * ((m + 2) ^ (2 * q * m) * q' ^ ((m - q - w) * (m - q)))
   refine aa (bS c1 ho e2 j9 jZ (fun Es _ => ?_))
    (bK j9 jX)
   let aS := c1.filter fun C => e2 C = Es
   have b3 : ∀ C ∈ aS, ∀ z : W, ∃ ab : Fin n × Fin n,
    ab.1 ∈ A \ W ∧ ab.2 ∈ A \ W ∧ C.compose ab.1 ab.2 = some z.1 := by
    intro C hC z; have hZ : C ∈ b4 := (mF (mF (mF hC).1).1).1; have i : C ∈ J := (mF (mF hZ).1).1
    have fX : hi C = W := (mF hZ).2; have gR := (cS (I C i)).2.2
    have jP : Classical.choose (I C i) = W := (a0 i).symm.trans fX
    have kO : z.1 ∈ Classical.choose (I C i) := jP.symm ▸ z.2
    obtain ⟨a, ha, b, hb, hc⟩ := gR z.1 kO; rw [jP] at ha hb; exact ⟨(a, b), ha, hb, hc⟩
   let d2 : Fs (∀ _ : W, Fin n × Fin n) := pF (fun _ => (A \ W) ×ˢ (A \ W))
   have hK : #d2 ≤ (m + 1) ^ (2 * w) := by
    rw [ci, bF, bG, db, h8, aP, dI, ← sq]; have : #(A \ W) ≤ m + 1 := aa (ai ag) (eX m)
    exact bw (bw this 2) w
   let K : At n → ∀ _ : W, Fin n × Fin n := fun C z =>
    if h : C ∈ aS then Classical.choose (b3 C h z) else (z.1, z.1)
   have h3 : ∀ C ∈ aS, K C ∈ d2 := by
    intro C hC; rw [bD]; intro z; simp only [K, a0 hC]
    have gR := cS (b3 C hC z); exact ay.2 ⟨gR.1, gR.2.1⟩
   let ka := (m + 2) ^ (2 * q * m) * q' ^ ((m - q - w) * (m - q))
   refine aa (bS aS d2 K ka h3 (fun jU _ => ?_))
    (bK ka hK)
   let b5 := aS.filter (fun C => K C = jU); by_cases hN : b5.Nonempty
   · obtain ⟨d, i⟩ := hN; let B := Ys c; let U := A \ B
     have N : ∀ C ∈ b5, aC E C X (M c) = B := by
      intro C hC; have hQ : C ∈ c1 := (mF (mF hC).1).1; have hE : dP C = Ys := (mF hQ).2
      have c5 : G C c = X := (mF (mF (mF (mF hQ).1).1).1).2; rw [← c5]; exact aX hE c
     have c6 : B ⊆ A := by rw [← N d i]; exact aa (c0 E d X (M c)) ag
     have c4 : #B = q := by
      have o : d ∈ c1 := (mF (mF i).1).1; have l : d ∈ b4 := (mF (mF o).1).1
      have F : d ∈ J := (mF (mF l).1).1; have c5 : G d c = X := (mF (mF l).1).2
      rw [← N d i, ← c5]; exact c2 d F
     have kL : W ⊆ U := by
      have o : d ∈ c1 := (mF (mF i).1).1; have l : d ∈ b4 := (mF (mF o).1).1
      have F : d ∈ J := (mF (mF l).1).1; have fX : hi d = W := (mF l).2
      have c5 : G d c = X := (mF (mF l).1).2; have uS := (cS (I d F)).1
      have : W = Classical.choose (I d F) := fX.symm.trans (a0 F); rw [this]
      simpa [U, c5, N d i] using uS
     let gL : Fs (Fin n × Fin n) := A ×ˢ B ∪ B ×ˢ U; have kH : #gL ≤ 2 * q * m := by
      calc #gL ≤ #(A ×ˢ B) + #(B ×ˢ U) := aw _ _
       _ = m * q + q * (m - q) := by rw [aP, aP, dp, c4, aO c6, dp, c4]
       _ ≤ m * q + q * m := dK (ba q (bk m q)) _
       _ = 2 * q * m := by ring
     let cR : ∀ _ : gL, Fs (Op (Fin n)) := fun p => A.image some ∪ {some (sr p.1.1), none}
     let hl : Fs (∀ _ : gL, Op (Fin n)) := pF cR; have jH : #hl ≤ (m + 2) ^ (2 * q * m) := by
      rw [ci]
      calc (∏ p : gL, #(cR p))
           ≤ ∏ _p : gL, (m + 2) := ch (fun p _ => by
             calc #(cR p)
                  ≤ #(A.image some) + #({some (sr p.1.1), none} : Fs _) :=
                    aw _ _
              _ ≤ m + 2 := by
                rw [bi _ (bn _), dp]; have hT := bP (some (sr p.1.1)) ({none} : Fs _)
                rw [cO] at hT
                exact dK hT m)
       _ = (m + 2) ^ #gL := by simp
       _ ≤ (m + 2) ^ (2 * q * m) := dl (by omega) kH
     let c3 : At n → ∀ _ : gL, Op (Fin n) := fun C p => C.compose p.1.1 p.1.2
     have jL : ∀ C ∈ b5, c3 C ∈ hl := by
      intro C hC
      have hW : C ∈ aq E sr tg := (mF (mF (mF (mF (mF (mF (mF (mF hC).1).1).1).1).1).1).1).1
      rw [bD]; intro p; have hm := dY hW p.1.1 p.1.2; simp only [cR, ad, bc, a4] at hm ⊢
      rcases hm with h | h
      · exact oL h
      · split_ifs at h
        · exact oR (oL (a4.1 h))
        · exact oR (oR (a4.1 h))
     refine aa (bS b5 hl c3 (q' ^ ((m - q - w) * (m - q))) jL (fun p9 _ => ?_)) (bK _ jH)
     let hq := b5.filter fun C => c3 C = p9
     let jO : ∀ z : Fin n, z ∈ A → Fin L := fun z hz => Classical.choose (hX z hz)
     have kt : ∀ z (hz : z ∈ A), z ∈ M (jO z hz) := fun z hz => cS (hX z hz)
     let Y : Fin n × Fin n → Fs (Op (Fin n)) := fun p => if hp : p.1 ∈ A ∧ p.2 ∈ A then
       let j := jO p.2 hp.2
       ((Ys j ∪ M j ∪ Es ⟨p.1, hp.1⟩ j).image some) ∪
        if tg p.1 = sr p.2 then {some (sr p.1)} else {none}
      else ∅
     have hG : #((U \ W) ×ˢ U) = (m - q - w) * (m - q) := by rw [aP, aO kL, aO c6, dp, c4, h8]
     have hB : ∀ p ∈ (U \ W) ×ˢ U, #(Y p) ≤ q' := by
      intro p hp; rcases mP hp with ⟨hp1, hp2⟩; have V : p.1 ∈ A ∧ p.2 ∈ A := ⟨ag (ag hp1), ag hp2⟩
      simp only [Y, a0 V]
      set j := jO p.2 V.2; have dQ : d ∈ aS := (mF i).1; have o : d ∈ c1 := (mF dQ).1
      have hE : dP d = Ys := (mF o).2; have hM : e2 d = Es := (mF dQ).2
      have jJ : d ∈ S := (mF (mF (mF (mF (mF o).1).1).1).1).1; have kf : #(Ys j) ≤ q := by
       rw [← aX hE j]; exact (mF jJ).2.2.1 j
      have hEj : #(Es ⟨p.1, V.1⟩ j) ≤ k - 1 := by
       have kP := h0 d j p.1 V.1; have kl : aC E d (G d j) (M j) = Ys j := aX hE j; rw [kl] at kP
       have ks : Es ⟨p.1, V.1⟩ j = aC E d {p.1} (M j) \ Ys j :=
        (aX (aX hM ⟨p.1, V.1⟩) j).symm
       rw [ks]; omega
      have hj :
       #(if tg p.1 = sr p.2 then ({some (sr p.1)} : Fs _) else {none}) = 1 := by
       split_ifs <;> simp
      calc _ ≤ #((Ys j ∪ M j ∪ Es ⟨p.1, V.1⟩ j).image some) + 1 := by
            rw [← hj]; exact aw _ _
       _ = #(Ys j ∪ M j ∪ Es ⟨p.1, V.1⟩ j) + 1 := by rw [bi _ (bn _)]
       _ ≤ #(Ys j ∪ M j) + #(Es ⟨p.1, V.1⟩ j) + 1 := ea (aw _ _)
       _ ≤ #(Ys j) + #(M j) + #(Es ⟨p.1, V.1⟩ j) + 1 := ea (dm (aw _ _) _)
       _ ≤ q + (m / L + 1) + k := by have hMc : #(M j) ≤ m / L + 1 := jM j; omega
     have hw : ∀ C ∈ hq, ∀ p ∈ (U \ W) ×ˢ U, C.compose p.1 p.2 ∈ Y p := by
      intro C hC p hp; rcases mP hp with ⟨hp1, hp2⟩
      have V : p.1 ∈ A ∧ p.2 ∈ A := ⟨ag (ag hp1), ag hp2⟩; have hS : C ∈ aS := (mF (mF hC).1).1
      have hM : e2 C = Es := (mF hS).2
      have hW : C ∈ aq E sr tg := (mF (mF (mF (mF (mF (mF (mF hS).1).1).1).1).1).1).1
      simp only [Y, a0 V]
      set j := jO p.2 V.2; rcases mU (dY hW p.1 p.2) with hA | hj
      · rcases aN.1 hA with ⟨y, hyA, hcy⟩; rw [← hcy]
        refine ad.2 (oL (aN.2 ⟨y, ?_, rfl⟩))
        by_cases kk : y ∈ M j
        · exact ad.2 (oL (ad.2 (oR kk)))
        · by_cases ku : y ∈ Ys j
          · exact ad.2 (oL (ad.2 (oL ku)))
          · refine ad.2 (oR ?_)
            rw [← aX (aX hM ⟨p.1, V.1⟩) j]
            exact az.2 ⟨ae.2 ⟨az.2 ⟨hyA, kk⟩,
             p.1, Finset.mem_singleton_self _, p.2, kt p.2 V.2, hcy.symm⟩, ku⟩
      · exact ad.2 (oR hj)
     have kd : ∀ O ∈ hq, ∀ b1 ∈ hq,
      (∀ p ∈ (U \ W) ×ˢ U, O.compose p.1 p.2 = b1.compose p.1 p.2) → O = b1 := by
      intro O ha b1 hb kv; have jT : O ∈ b5 := (mF ha).1; have kg : b1 ∈ b5 := (mF hb).1
      have jK : O ∈ aS := (mF jT).1; have jI : b1 ∈ aS := (mF kg).1
      have ke : O ∈ fQ := (mF (mF jK).1).1; have kn : b1 ∈ fQ := (mF (mF jI).1).1
      have kh : O ∈ aq E sr tg := (mF (mF (mF (mF (mF ke).1).1).1).1).1
      have ki : b1 ∈ aq E sr tg := (mF (mF (mF (mF (mF kn).1).1).1).1).1
      have kq : fx O = fx b1 := (mF ke).2.trans (mF kn).2.symm
      have kb : c3 O = c3 b1 := (mF ha).2.trans (mF hb).2.symm
      have he : ∀ x ∈ A \ W, ∀ u ∈ U, O.compose x u = b1.compose x u := by
       intro x hx u hu; rcases mS hx with ⟨hxA, hxW⟩; by_cases ko : x ∈ B
       · exact aX kb ⟨(x, u), ad.2 (oR (ay.2 ⟨ko, hu⟩))⟩
       · exact kv (x, u) (ay.2 ⟨az.2 ⟨az.2 ⟨hxA, ko⟩, hxW⟩, hu⟩)
      have hY : ∀ x ∈ A \ W, ∀ v ∈ A, O.compose x v = b1.compose x v := by
       intro x hx v hv; by_cases kr : v ∈ B
       · exact aX kb ⟨(x, v), ad.2 (oL (ay.2 ⟨ag hx, kr⟩))⟩
       · exact he x hx v (az.2 ⟨hv, kr⟩)
      have j4 : ∀ z ∈ U, ∀ u ∈ U, O.compose z u = b1.compose z u := by
       intro z hz u hu; by_cases eM : z ∈ W
       · have kE : Classical.choose (b3 O jK ⟨z, eM⟩) = jU ⟨z, eM⟩ := by
          have := aX (mF jT).2 ⟨z, eM⟩; simpa [K, jK] using this
         have kG : Classical.choose (b3 b1 jI ⟨z, eM⟩) = jU ⟨z, eM⟩ := by
          have := aX (mF kg).2 ⟨z, eM⟩; simpa [K, jI] using this
         have hs := cS (b3 O jK ⟨z, eM⟩); have jQ := cS (b3 b1 jI ⟨z, eM⟩)
         rw [kE] at hs; rw [kG] at jQ
         exact eG kh ki hs.2.2 jQ.2.2 (he _ hs.2.1 u hu) (fun v hv _ => hY _ hs.1 v hv)
       · exact kv (z, u) (ay.2 ⟨az.2 ⟨hz, eM⟩, hu⟩)
      refine gE kh ki X (M c) (kI c) (fun x hx a j1 => aX kq ⟨(x, a), ad.2 (oL (ay.2 ⟨hx, j1⟩))⟩)
       (fun a j1 x hx => aX kq ⟨(a, x), ad.2 (oR (ay.2 ⟨j1, hx⟩))⟩)
       (fun z hz u hu => by
        rw [N O jT] at hz hu
        exact j4 z hz u hu)
     rw [← hG]; exact eN hq ((U \ W) ×ˢ U) (fun C p => C.compose p.1 p.2) Y q' hw hB kd
   · change #b5 ≤ _; rw [bJ.1 hN]; simp
 · change #b4 ≤ _; rw [bJ.1 hF]; simp
private lemma iG {m q q' : ℕ} (hm : aG m) (fQ : q ≤ m)
 (z : 0 < (q' : ℝ))
 (L : (q' : ℝ) ≤ q + 2 * (m : ℝ) / log m ^ 3)
 (wI : ¬ ((9 / 20 : ℝ) * m / log m ≤ q ∧ (q : ℝ) ≤ (11 / 20 : ℝ) * m / log m))
 (U : (q : ℝ) < (m : ℝ) / 10)
 (y : ¬ (q : ℝ) ≤ (1 / 10 : ℝ) * m / log m)
 (l : (3 : ℝ) * q * m / log m ≤ (1 / 10000 : ℝ) * m ^ 2) :
 ((3 : ℝ) * q * m / log m + (m : ℝ) ^ 2 / log m ^ 2) +
  ↑(m - q) ^ 2 * log q' + (m : ℝ) ^ 2 / log m ^ 2 ≤
  log (au m : ℝ) := by
 set c := log m; set j := log c; have w : (10 ^ 8 : ℝ) ≤ c := aT hm
 have b : (0 : ℝ) < c := by linarith only [w]
 have b7 : j ≤ c / 5000 := c7 hm; have c5 : j ≤ c / 10 ^ 11 := eS hm; have B : 0 < j := cP hm
 have d : (0 : ℝ) < m := aV m hm; have fx := dD hm; have b8 : 4 * j / c ≤ 1 / 1000 := by
  have h1 : 4 * j ≤ (4 / 5000 : ℝ) * c := by linarith only [b7]
  rw [br b (by norm_num)]; linarith only [h1, w]
 have X : (m : ℝ) ^ 2 / c ^ 2 ≤ (1 / 10000 : ℝ) * m ^ 2 := (aI
  (ao b 2)).2 (by
   have h1 : (10000 : ℝ) ≤ c ^ 2 := by nlinarith only [w]
   nlinarith only [h1, aF (m : ℝ)])
 set s := (q : ℝ) * c / m; have b5 : (1 / 10 : ℝ) * m / c ≤ q := fq y; have i : 1 / 10 < s := by
  dsimp only [s]; rw [ew d]; have := (ed b).1 (a8 y); linarith only [this]
 have W : s < c / 10 := by
  dsimp only [s]; rw [div_lt_div_iff₀ d (by norm_num)]
  have := mul_lt_mul_of_pos_right U b; linarith only [this]
 have J : s < 9 / 20 ∨ 11 / 20 < s := by
  by_cases h1 : (9 / 20 : ℝ) * m / c ≤ q
  · right; dsimp only [s]; rw [ew d]
    have := (ed b).1 (a8 (fun h => wI ⟨h1, h⟩)); linarith only [this]
  · left; dsimp only [s]; rw [ed d]; have := (ew b).1 (a8 h1); linarith only [this]
 have G : log q' ≤ c - j + log s + 1 / 10000 := by
  have F : 2 * (m : ℝ) / c ^ 3 ≤ (1 / 100000 : ℝ) * m / c := by
   rw [br (ao b 3) b]; have e2 : (200000 : ℝ) ≤ c * c := by nlinarith only [w]
   have d1 : (200000 : ℝ) * c ≤ c ^ 3 := by
    simpa only [show c * c * c = c ^ 3 by ring] using am e2 b.le
   have := ak d1 d.le; linarith only [this]
  have h1 : (q' : ℝ) ≤ (q : ℝ) * (1 + 1 / 10000) := by
   have N := ak b5 (show (0 : ℝ) ≤ 1 / 10000 by norm_num)
   have d2 : (1 / 10000 : ℝ) * ((1 / 10 : ℝ) * m / c) = (1 / 100000 : ℝ) * m / c := by ring
   linarith only [L, F, N, d2]
  have I : (0 : ℝ) < q := bC (du (by positivity) b) b5; have h2 := aH z h1
  rw [ax I.ne' (by norm_num)] at h2; have M : 0 < s := by linarith only [i]
  have h3 : log q = c - j + log s := by
   have dQ : (q : ℝ) = s * (m : ℝ) / c := by dsimp only [s]; field_simp
   rw [dQ, cg (ap M d).ne' b.ne', ax M.ne' d.ne']; ring
  have h4 := bR (show (0 : ℝ) < 1 + 1 / 10000 by norm_num); linarith only [h2, h3, h4]
 have Y : ↑(m - q) ^ 2 * log q' ≤ (m : ℝ) ^ 2 * (c - j - log 2 - 1 - 1 / 600) := by
  have K : (↑(m - q) : ℝ) = (m : ℝ) * (1 - s / c) := by rw [a7 fQ]; dsimp only [s]; field_simp
  rw [K, cN, bd]
  refine aa (ak (ak G (aF _)) (aF _)) (ak ?_ (aF _))
  by_cases o : s ≤ 2
  · have b6 : log s - 2 * s ≤ -log 2 - 1 - 1 / 400 := by
     have h := f2 (show (0 : ℝ) < s by linarith only [i]); rcases J with c4 | b1
     · rw [cn (by linarith only [c4] : s ≤ 1 / 2)] at h; nlinarith only [h, c4]
     · rw [bX (by linarith only [b1] : ¬ s ≤ 1 / 2)] at h
       have uS : (1 / 400 : ℝ) ≤ (s - 1 / 2) ^ 2 / s := by
        rw [br (by norm_num) (by linarith only [b1])]; nlinarith only [b1, o]
       linarith only [h, uS]
    have x : -3 ≤ log s := by
     have h1 := aH (by norm_num) i.le; rw [one_div, log_inv] at h1; have fB : 10 ≤ exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, bO]; have c6 : (5 / 2 : ℝ) ≤ exp 1 := by
       linarith [eo ex]
      exact aa (by norm_num : (10 : ℝ) ≤ (5 / 2) ^ 3) (bo (by norm_num) c6 3)
     have b4 : log 10 ≤ 3 := (ep (by norm_num)).2 fB; linarith only [h1, b4]
    have v : log s ≤ 1 := by
     have h' := bR (show (0 : ℝ) < s by linarith only [i]); linarith only [h', o]
    have c3 : (1 - s / c) ^ 2 * (c - j + log s + 1 / 10000) = c - j + (log s - 2 * s) + 1 / 10000 +
      (2 * s * j - 2 * s * log s - s / 5000 + s ^ 2) / c +
      (-s ^ 2 * j + s ^ 2 * log s + s ^ 2 / 10000) / c ^ 2 := by field_simp; ring
    have O : (2 * s * j - 2 * s * log s - s / 5000 + s ^ 2) / c ≤ 1 / 10000 := by
     rw [br b (by norm_num)]; have F : s * j ≤ (2 / 10 ^ 11 : ℝ) * c := by
      have h1 := av o c5 B.le (by norm_num); linarith only [h1]
     have N : -2 * s * log s ≤ 12 := by nlinarith only [i, o, x]
     have hc : s ^ 2 ≤ 4 := by nlinarith only [i, o]
     have hd : 0 < s := by linarith only [i]
     linarith only [F, N, hc, hd, w]
    have V : (-s ^ 2 * j + s ^ 2 * log s + s ^ 2 / 10000) / c ^ 2 ≤ 1 / 10000 := by
     rw [br (ao b 2) (by norm_num)]; have F : 0 ≤ s ^ 2 * j := al (aF s) B.le
     have N : s ^ 2 * log s ≤ 4 := by nlinarith only [i, o, v, aF s]
     have hc : s ^ 2 ≤ 4 := by nlinarith only [i, o]
     have hd : (10 ^ 8 : ℝ) ≤ c ^ 2 := by nlinarith only [w]
     linarith only [F, N, hc, hd]
    linarith only [c3, b6, O, V]
  · have k : 2 < s := a8 o; have N : s / c ≤ 1 / 10 := by
     rw [br b (by norm_num)]; linarith only [W]
    have c1 : 0 ≤ s / c := a5 (by linarith only [k]) b.le
    have h1 : (1 - s / c) ^ 2 * (c - j) ≤ c - j - (9 / 5 : ℝ) * s := by
     have hd : c - j - (9 / 5 : ℝ) * s - (1 - s / c) ^ 2 * (c - j) =
      s * (1 / 5 - 2 * (j / c) - (s / c) * (1 - j / c)) := by field_simp; ring
     have F : j / c ≤ 1 / 5000 := by rw [br b (by norm_num)]; linarith only [b7]
     have dP : 0 ≤ j / c := a5 B.le b.le
     have hc : 0 ≤ 1 / 5 - 2 * (j / c) - (s / c) * (1 - j / c) := by nlinarith only [F, dP, N, c1]
     have dq := al (show 0 ≤ s by linarith only [k]) hc; linarith only [hd, dq]
    have h2 : (1 - s / c) ^ 2 * (log s + 1 / 10000) ≤ log s + 1 / 10000 :=
     mul_le_of_le_one_left (ft (bb (by linarith only [k])) (by norm_num))
      (by nlinarith only [N, c1])
    have ab : log s - (9 / 5 : ℝ) * s ≤ -2 := by
     have F := bR (show 0 < s / 2 by linarith only [k])
     have eM : s ≠ 0 := (show (0 : ℝ) < s by linarith only [k]).ne'
     have hc : log s = log (s / 2) + log 2 := by rw [cg eM (by norm_num)]; ring
     have T := bf.2; linarith only [F, hc, k, T]
    have T := bf.2; linarith only [h1, h2, ab, T]
 have c2 : (m : ℝ) ^ 2 * (c - j - log 2 - 1 - 1 / 1000) ≤ log (au m : ℝ) :=
  aa (ak (by linarith only [b8]) (aF _)) fx
 nlinarith only [c2, X, l, Y, aF (m : ℝ)]
private lemma i8 {m q k : ℕ} (o : aG m) (x : q ≤ m)
 (d : (0 : ℝ) < k)
 (y : (k : ℝ) ≤ q + 2 * (m : ℝ) / log m ^ 3)
 (wI : ¬ ((9 / 20 : ℝ) * m / log m ≤ q ∧ (q : ℝ) ≤ (11 / 20 : ℝ) * m / log m)) :
 ((3 : ℝ) * q * m / log m + (m : ℝ) ^ 2 / log m ^ 2) +
  ↑(m - q) ^ 2 * log k + (m : ℝ) ^ 2 / log m ^ 2 ≤
  log (au m : ℝ) := by
 set b := log m; set J := log b; have w : (10 ^ 8 : ℝ) ≤ b := aT o; have X : J ≤ b / 5000 := c7 o
 have W : 0 < J := cP o; have c : (0 : ℝ) < m := aV m o
 have N : log 2 ≤ 1 := by linarith only [bf.2]
 have Y := dD o; have U : 4 * J / b ≤ 1 / 1000 := by rw [br (ar o) (by norm_num)]; linarith
 have M : (m : ℝ) ^ 2 / b ^ 2 ≤ (1 / 10000 : ℝ) * m ^ 2 := by
  rw [aI (by positivity)]; have : (10000 : ℝ) ≤ b ^ 2 := by nlinarith only [w]
  nlinarith [aF (m : ℝ)]
 by_cases I : (m : ℝ) / 10 ≤ (q : ℝ)
 · have L : (↑(m - q) : ℝ) ^ 2 ≤ (81 / 100 : ℝ) * m ^ 2 := by
    have h1 : (↑(m - q) : ℝ) ≤ (9 / 10 : ℝ) * m := by rw [a7 x]; linarith
    have := bo (ah _) h1 2; linarith
   have i : log k ≤ (101 / 100 : ℝ) * b := by
    have T : (k : ℝ) ≤ 2 * (m : ℝ) := by
     have G : (q : ℝ) ≤ m := by exact_mod_cast x
     have : 2 * (m : ℝ) / b ^ 3 ≤ (m : ℝ) := by
      rw [aI (by positivity)]
      have : (2 : ℝ) ≤ b ^ 3 := by nlinarith [show (0 : ℝ) ≤ b ^ 2 by positivity]
      nlinarith
     linarith
    have h1 := aH d T; rw [ax (by norm_num) c.ne'] at h1; linarith
   have F : ↑(m - q) ^ 2 * log k ≤ (85 / 100 : ℝ) * m ^ 2 * b := by
    by_cases l : 0 ≤ log k
    · calc ↑(m - q) ^ 2 * log k
       ≤ ((81 / 100 : ℝ) * m ^ 2) * ((101 / 100 : ℝ) * b) := av L i l (by positivity)
       _ ≤ (85 / 100 : ℝ) * m ^ 2 * b := by nlinarith only [w, aF (m : ℝ)]
    · exact aa (mul_nonpos_of_nonneg_of_nonpos (by positivity) (fq l))
       (by positivity)
   have G : (3 : ℝ) * q * m / b ≤ m ^ 2 := by
    rw [aI (by linarith)]; have K : (q : ℝ) ≤ m := by exact_mod_cast x
    calc (3 : ℝ) * q * m ≤ 3 * (m : ℝ) * m := by nlinarith only [K, c]
     _ = (m : ℝ) ^ 2 * 3 := by ring
     _ ≤ (m : ℝ) ^ 2 * b := ak (by linarith) (aF _)
   have hc := fW o; nlinarith [aF (m : ℝ)]
 · have z : (q : ℝ) < (m : ℝ) / 10 := a8 I
   have j : (3 : ℝ) * q * m / b ≤ (1 / 10000 : ℝ) * m ^ 2 := by
    have h1 : (3 : ℝ) * q * m / b ≤ (3 / 10 : ℝ) * m ^ 2 / b := by rw [e4 (ar o)]; nlinarith
    have h2 : (3 / 10 : ℝ) * m ^ 2 / b ≤ (1 / 10000 : ℝ) * m ^ 2 := by
     rw [aI (by linarith)]; nlinarith only [w, aF (m : ℝ)]
    linarith
   by_cases B : (q : ℝ) ≤ (1 / 10 : ℝ) * m / b
   · have v : (k : ℝ) ≤ (1 / 9 : ℝ) * m / b := by
      have : 2 * (m : ℝ) / b ^ 3 ≤ (1 / 90 : ℝ) * m / b := by
       rw [br (by positivity) (by linarith)]
       calc 2 * (m : ℝ) * b = (m : ℝ) * (2 * b) := by ring
        _ ≤ (m : ℝ) * ((1 / 90 : ℝ) * b ^ 3) := ak (by nlinarith only [w, aF b]) c.le
        _ = (1 / 90 : ℝ) * m * b ^ 3 := by ring
      have : (1 / 10 : ℝ) * m / b + (1 / 90 : ℝ) * m / b = (1 / 9 : ℝ) * m / b := by ring
      linarith
     have i : log k ≤ b - J - 2 := by
      have h1 := aH d v; rw [cg (by positivity) (by linarith), ax (by norm_num) c.ne'] at h1
      have h9 : log (1 / 9 : ℝ) ≤ -2 := by
       rw [one_div, log_inv]; have : exp 2 ≤ 9 := by
        have h3 : exp 1 ≤ 3 := f8.le; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, bO]
        nlinarith [a3 1]
       linarith [(le_log_iff_exp_le (by norm_num : (0 : ℝ) < 9)).2 this]
      linarith
     have F : ↑(m - q) ^ 2 * log k ≤ (m : ℝ) ^ 2 * (b - J - 2) := by
      have O : (↑(m - q) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := bo (ah _) (by exact_mod_cast bk m q) 2
      by_cases l : 0 ≤ log k
      · exact aa (am O l)
         (ak i (by positivity))
      · exact aa (mul_nonpos_of_nonneg_of_nonpos (by positivity) (fq l))
         (al (by positivity) (by linarith))
     have V : log 2 < 7 / 10 := bf.2; nlinarith [aF (m : ℝ)]
   · exact iG o x d y wI z B j
private lemma i9 {m q I w : ℕ} (O : aG m)
 (U : (9 / 20 : ℝ) * m / log m ≤ q)
 (z : (q : ℝ) ≤ (11 / 20 : ℝ) * m / log m)
 (V : (12 / 5 : ℝ) * m / log m ≤ w)
 (ab : (w : ℝ) ≤ (121 / 50 : ℝ) * m / log m)
 (hqw : q + 5 * w ≤ m) (G : q ≤ I)
 (F : (I : ℝ) ≤ q + 2 * (m : ℝ) / log m ^ 3) :
 let b := log m
 ((3 : ℝ) * q * m / b + m ^ 2 / b ^ 2) + m * log 2 + 2 * w * log ↑(m + 1) +
  2 * (q : ℝ) * m * log ↑(m + 2) +
  (↑(m - q - w) : ℝ) * ↑(m - q) * log I +
  log ↑(m + 1) ≤ log (au m : ℝ) := by
 intro b; set B := log b; have k : (10 ^ 8 : ℝ) ≤ b := aT O
 have d : (0 : ℝ) < b := by linarith only [k]
 have L : B ≤ b / 5000 := c7 O; have N : 0 < B := cP O; have c : (0 : ℝ) < m := aV m O
 have c2 := be O; have Y : q ≤ m := by omega
 have y : log ↑(m + 2) ≤ (101 / 100 : ℝ) * b := by
  have h1 : (↑(m + 2) : ℝ) ≤ 2 * (m : ℝ) := by
   have : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
   push_cast; linarith only [this]
  have h2 := aH (aE _) h1; rw [ax (by norm_num) c.ne'] at h2; linarith only [h2, bf.2, k]
 have x : log ↑(m + 1) ≤ (101 / 100 : ℝ) * b := aa (aH (aE _) (by push_cast; linarith)) y
 have M : (q : ℝ) * b ≤ (11 / 20 : ℝ) * m := (aK d).1 z
 have J : ((3 : ℝ) * q * m / b + m ^ 2 / b ^ 2) + m * log 2 + 2 * w * log ↑(m + 1) +
  log ↑(m + 1) ≤ (1 / 100 : ℝ) * m ^ 2 := by
  have h1 : (3 : ℝ) * q * m / b ≤ (1 / 1000 : ℝ) * m ^ 2 := by
   rw [aI d]; have T : (q : ℝ) ≤ (11 / 20 : ℝ) * m :=
    aa (le_mul_of_one_le_right (ah q) (by linarith only [k])) M
   have hb := am T c.le; nlinarith only [hb, k, aF (m : ℝ)]
  have h2 : (m : ℝ) ^ 2 / b ^ 2 ≤ (1 / 1000 : ℝ) * m ^ 2 := (aI (ao d 2)).2 (by
    have h' : (1000 : ℝ) ≤ b ^ 2 := by nlinarith only [k]
    nlinarith only [h', aF (m : ℝ)])
  have h3 : 2 * w * log ↑(m + 1) ≤ 6 * (m : ℝ) := by
   calc 2 * w * log ↑(m + 1)
        ≤ (2 * ((121 / 50 : ℝ) * m / b)) * ((101 / 100 : ℝ) * b) := av (by linarith only [ab]) x
           (bb (cz.2 (bN _))) (by positivity)
    _ ≤ 6 * (m : ℝ) := by field_simp; linarith only [c]
  have h4 : log ↑(m + 1) ≤ 2 * (m : ℝ) := by
   have : b ≤ (m : ℝ) := by simpa using bE O 1 (by omega)
   linarith only [x, this]
  have b5 : (2000 : ℝ) ≤ m := by exact_mod_cast (show 2000 ≤ m by omega)
  have h5 : 9 * (m : ℝ) ≤ (1 / 200 : ℝ) * m ^ 2 := by nlinarith only [b5, c]
  have h6 : m * log 2 ≤ (m : ℝ) := by nlinarith only [bf.2, c]
  linarith only [h1, h2, h3, h4, h5, h6]
 have b7 : 2 * (q : ℝ) * m * log ↑(m + 2) ≤ (112 / 100 : ℝ) * m ^ 2 := by
  have T := am z c.le
  calc 2 * (q : ℝ) * m * log ↑(m + 2)
       ≤ (2 * (((11 / 20 : ℝ) * m / b) * (m : ℝ))) * ((101 / 100 : ℝ) * b) :=
         av (by linarith only [T]) y (bb (cz.2 (bN _))) (by positivity)
   _ = (1111 / 1000 : ℝ) * m ^ 2 := by field_simp; ring
   _ ≤ (112 / 100 : ℝ) * m ^ 2 := by nlinarith only [aF (m : ℝ)]
 set s := (I : ℝ) * b / m; have i : 9 / 20 ≤ s := by
  dsimp only [s]; rw [aK c]; linarith only [(aI d).1 (aa U (aU.2 G))]
 have o : s ≤ 3 / 5 := by
  dsimp only [s]; rw [br c (by norm_num)]; have h1 := am F d.le
  have h2 : ((q : ℝ) + 2 * (m : ℝ) / b ^ 3) * b = (q : ℝ) * b + 2 * (m : ℝ) / b ^ 2 := by
   field_simp
  have h4 : 2 * (m : ℝ) / b ^ 2 ≤ (1 / 100 : ℝ) * m := (aI (ao d 2)).2 (by
    have h' : (200 : ℝ) ≤ b ^ 2 := by nlinarith only [k]
    nlinarith only [h', c])
  linarith only [h1, h2, M, h4]
 have l : log I = b - B + log s := by
  have b8 : 0 < s := by linarith only [i]
  have : (I : ℝ) = s * (m : ℝ) / b := by dsimp only [s]; field_simp
  rw [this, cg (ap b8 c).ne' d.ne', ax b8.ne' c.ne']; ring
 have j : -1 ≤ log s ∧ log s ≤ 0 := by
  refine ⟨(le_log_iff_exp_le (by linarith only [i])).2 ?_,
   log_nonpos (by linarith only [i]) (by linarith only [o])⟩
  rw [exp_neg]; refine aa ((inv_le_comm₀ (a3 1) (by norm_num)).2 ?_) i
  linarith [eo ex]
 have v : (↑(m - q - w) : ℝ) * ↑(m - q) * log I = ↑(m - q) ^ 2 * log I -
   (w : ℝ) * ↑(m - q) * log I := by
  rw [a7 (show w ≤ m - q by omega), a7 Y]; ring
 have W : ↑(m - q) ^ 2 * log I ≤ (m : ℝ) ^ 2 * (b - B - log 2 - 1 + 1 / 100) := by
  have b2 : log s - 2 * s ≤ -log 2 - 1 := by
   have h := f2 (show 0 < s by linarith only [i]); split_ifs at h
   · nlinarith only [h, aF (s - 1 / 2)]
   · linarith [h, a5 (aF (s - 1 / 2)) (show 0 ≤ s by linarith only [i])]
  have c6 : (↑(m - q) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (1 - 2 * s / b + 1 / b ^ 2) := by
   have c3 : (↑(m - q) : ℝ) ≤ (m : ℝ) * (1 - s / b + 2 / b ^ 3) := by
    rw [a7 Y]; have : (m : ℝ) * (s / b - 2 / b ^ 3) = I - 2 * (m : ℝ) / b ^ 3 := by
     dsimp only [s]; field_simp
    linarith only [F, this]
   refine aa (by rw [← cN]; exact bo (ah _) c3 2) (ak ?_ (aF _))
   have hd : (1 - 2 * s / b + 1 / b ^ 2) - (1 - s / b + 2 / b ^ 3) ^ 2 =
    (1 - s ^ 2 - 4 / b + 4 * s / b ^ 2 - 4 / b ^ 4) / b ^ 2 := by field_simp; ring
   have T : s ^ 2 ≤ 9 / 25 := by nlinarith only [i, o]
   have hb : 4 / b ≤ 1 / 10 := by rw [br d (by norm_num)]; linarith only [k]
   have hc : 4 / b ^ 4 ≤ 1 / 10 := (aI (ao d 4)).2
    (by
     have : (40 : ℝ) ≤ b ^ 4 := aa (by norm_num) (bo (by norm_num) k 4)
     linarith only [this])
   have dp : 0 ≤ 4 * s / b ^ 2 := a5 (by linarith only [i]) (aF _)
   have cR := a5 (show 0 ≤ 1 - s ^ 2 - 4 / b + 4 * s / b ^ 2 - 4 / b ^ 4 by
    linarith only [T, hb, hc, dp]) (aF b)
   linarith only [hd, cR]
  refine aa (am c6 (by linarith only [l, L, j.1, k])) ?_
  rw [bd]; refine ak ?_ (aF _)
  rw [l]
  have b6 : (1 - 2 * s / b + 1 / b ^ 2) * (b - B + log s) =
   b - B + (log s - 2 * s) + (2 * s * B - 2 * s * log s + 1) / b +
    (-B + log s) / b ^ 2 := by field_simp; ring
  have c1 : (2 * s * B - 2 * s * log s + 1) / b ≤ 1 / 100 := by
   rw [br d (by norm_num)]; have T : s * B ≤ (3 / 5 : ℝ) * (b / 5000) := av o L N.le (by norm_num)
   have hb : -2 * s * log s ≤ 2 := by nlinarith only [i, o, j.1, j.2]
   linarith only [T, hb, k]
  have dq : (-B + log s) / b ^ 2 ≤ 0 :=
   div_nonpos_of_nonpos_of_nonneg (by linarith only [N, j.2]) (aF _)
  linarith only [b6, b2, c1, dq]
 have X : (2 : ℝ) * m ^ 2 ≤ (w : ℝ) * ↑(m - q) * log I := by
  have K : (9 / 10 : ℝ) * m ≤ ↑(m - q) := by
   rw [a7 Y]; have : (q : ℝ) ≤ (1 / 10 : ℝ) * m := aa z ((aI d).2 (by nlinarith only [k, c]))
   linarith only [this]
  calc (2 : ℝ) * m ^ 2
       ≤ ((12 / 5 : ℝ) * m / b) * ((9 / 10 : ℝ) * m) * ((99 / 100 : ℝ) * b) := by
         have hne : b ≠ 0 := d.ne'; field_simp; nlinarith only [aF (m : ℝ)]
   _ ≤ (w : ℝ) * ↑(m - q) * log I :=
     av (av V K (by positivity) (ah w))
      (by linarith only [l, L, j.1, k]) (by positivity) (by positivity)
 have b3 : 4 * B / b ≤ 1 / 100 := by
  have h1 : 4 * B ≤ (4 / 5000 : ℝ) * b := by linarith only [L]
  rw [br d (by norm_num)]; linarith only [h1, k]
 have b4 : (m : ℝ) ^ 2 * (b - B - log 2 - 1 - 1 / 100) ≤ log (au m : ℝ) :=
  aa (ak (by linarith only [b3]) (aF _)) (dD O)
 nlinarith only [J, b7, v, W, X, b4, aF (m : ℝ)]
private lemma iB {m q k L : ℕ} (K : aG m)
 (Y : q ≤ m) (x : 0 < L)
 (w : (L : ℝ) ≤ 2 * log m ^ 3)
 (y : log m ^ 2 ≤ k)
 (I : (k : ℝ) ≤ 2 * log m ^ 2) :
 let d := log m
 log ((L : ℝ) * (2 : ℝ) ^ m * (↑(m + 2) : ℝ) ^ (2 * (q / k) * m) *
  (↑(m + 1) : ℝ) ^ (q * L) * (↑(m + 1) : ℝ) ^ (k * m * L)) ≤
  (3 : ℝ) * q * m / d + m ^ 2 / d ^ 2 := by
 intro d; have hLm : (10 ^ 8 : ℝ) ≤ d := aT K; have i : (0 : ℝ) < d := by linarith
 have b : (0 : ℝ) < m := aV m K; have V := be K
 have J : log 2 ≤ 1 := dU (lt_trans bf.2 (by norm_num))
 have v : log ↑(m + 2) ≤ (101 / 100 : ℝ) * d := by
  have h1 : (↑(m + 2) : ℝ) ≤ 2 * (m : ℝ) := by
   have : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
   push_cast; linarith
  have h2 := aH (aE _) h1; rw [ax (by norm_num) b.ne'] at h2; linarith
 have o : log ↑(m + 1) ≤ (101 / 100 : ℝ) * d := aa (aH (aE _) (by push_cast; linarith)) v
 have B : log L ≤ d := aH (a2.2 x) (aa w
  (aa (by
   simpa only [show d * d ^ 3 = d ^ 4 by ring] using am (show (2 : ℝ) ≤ d by linarith) (bz i.le 3))
   (bE K 4 (by omega))))
 have U : ((2 * (q / k) * m : ℕ) : ℝ) * log ↑(m + 2) ≤ (3 : ℝ) * q * m / d := by
  have N : (↑(q / k) : ℝ) ≤ (q : ℝ) / d ^ 2 := aa ((aK (bC (ao i 2) y)).2
    (by exact_mod_cast fc q k))
    (ek (ah q) (ao i 2) y)
  have h1 : ((2 * (q / k) * m : ℕ) : ℝ) ≤ 2 * ((q : ℝ) / d ^ 2) * (m : ℝ) := by
   rw [aW, aW, bM]; exact am (ak N (by norm_num)) b.le
  calc ((2 * (q / k) * m : ℕ) : ℝ) * log ↑(m + 2)
       ≤ (2 * ((q : ℝ) / d ^ 2) * (m : ℝ)) * ((101 / 100 : ℝ) * d) :=
         av h1 v (bb (cz.2 (bN _))) (by positivity)
   _ = (202 / 100 : ℝ) * ((q : ℝ) * m / d) := by field_simp; ring
   _ ≤ 3 * ((q : ℝ) * m / d) := am (by norm_num)
     (a5 (al (ah q) b.le) i.le)
   _ = (3 : ℝ) * q * m / d := by ring
 have l : ∀ (c : ℝ) (j : ℕ), 0 ≤ c → c ≤ d → j + 1 ≤ 10 → c * d ^ j ≤ (m : ℝ) :=
  fun c j _ hc hj => aa (by
   simpa only [eZ] using am hc (bz i.le j))
   (bE K (j + 1) hj)
 have T : ↑(q * L) * log ↑(m + 1) ≤ (m : ℝ) ^ 2 / (4 * d ^ 2) := by
  rw [aW, aK (ap (by norm_num) (ao i 2))]
  have h1 := av (av (aU.2 Y) w (ah L) b.le) o (bb (cz.2 (bN _))) (by positivity)
  calc (q : ℝ) * L * log ↑(m + 1) * (4 * d ^ 2)
       ≤ (m : ℝ) * (2 * d ^ 3) * ((101 / 100 : ℝ) * d) * (4 * d ^ 2) := am h1 (by positivity)
   _ = (m : ℝ) * ((202 / 25 : ℝ) * d ^ 6) := by ring
   _ ≤ (m : ℝ) * m := ak
     (l _ 6 (by norm_num) (by linarith) (by omega)) b.le
   _ = (m : ℝ) ^ 2 := (sq _).symm
 have M : ↑(k * m * L) * log ↑(m + 1) ≤ (m : ℝ) ^ 2 / (4 * d ^ 2) := by
  rw [aW, aW, aK (ap (by norm_num) (ao i 2))]
  have h1 := av (av (am I b.le) w (ah L) (by positivity)) o (bb (cz.2 (bN _))) (by positivity)
  calc (k : ℝ) * m * L * log ↑(m + 1) * (4 * d ^ 2)
       ≤ (2 * d ^ 2) * (m : ℝ) * (2 * d ^ 3) * ((101 / 100 : ℝ) * d) * (4 * d ^ 2) :=
         am h1 (by positivity)
   _ = (m : ℝ) * ((404 / 25 : ℝ) * d ^ 8) := by ring
   _ ≤ (m : ℝ) * m := ak
     (l _ 8 (by norm_num) (by linarith) (by omega)) b.le
   _ = (m : ℝ) ^ 2 := (sq _).symm
 have ab : d + m * log 2 ≤ (m : ℝ) ^ 2 / (2 * d ^ 2) := by
  rw [aK (ap (by norm_num) (ao i 2))]; have h1 : d + m * log 2 ≤ 2 * (m : ℝ) := by
   have ha : d ≤ (m : ℝ) := by simpa using bE K 1 (by omega)
   linarith [ak J b.le]
  calc (d + m * log 2) * (2 * d ^ 2)
       ≤ (2 * (m : ℝ)) * (2 * d ^ 2) := am h1 (by positivity)
   _ = (m : ℝ) * (4 * d ^ 2) := by ring
   _ ≤ (m : ℝ) * m := ak
     (l _ 2 (by norm_num) (by linarith) (by omega)) b.le
   _ = (m : ℝ) ^ 2 := (sq _).symm
 have z : (0 : ℝ) < L := a2.2 x; have F : 0 < (2 : ℝ) ^ m := ao (by norm_num) m
 have G : (0 : ℝ) < (↑(m + 2) : ℝ) ^ (2 * (q / k) * m) := ao (aE _) _
 have O : (0 : ℝ) < (↑(m + 1) : ℝ) ^ (q * L) := ao (aE _) _
 have W : (0 : ℝ) < (↑(m + 1) : ℝ) ^ (k * m * L) := ao (aE _) _
 rw [ax (ap (ap (ap z F) G) O).ne' W.ne', ax (ap (ap z F) G).ne' O.ne',
  ax (ap z F).ne' G.ne', ax z.ne' F.ne',
  aD, aD, aD, aD]
 have X : (m : ℝ) ^ 2 / (2 * d ^ 2) + (m : ℝ) ^ 2 / (4 * d ^ 2) +
  (m : ℝ) ^ 2 / (4 * d ^ 2) = (m : ℝ) ^ 2 / d ^ 2 := by ring
 linarith only [B, ab, U, T, M, X]
private lemma i1 {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (T : aG Eᶜ.card) :
 let m := Eᶜ.card
 (#((aq E sr tg).filter (fun C => (13 : ℝ) * m / log m < (#(ac E C) : ℝ))) : ℝ) ≤ (au m : ℝ) := by
 classical
 intro m; set b := log m; set LL := log b; have b1 : (10 ^ 8 : ℝ) ≤ b := aT T
 have hLL : LL ≤ b / 5000 := c7 T; have hs : 0 < LL := cP T; have N : (0 : ℝ) < m := aV m T
 have c6 : 10 ^ 16 ≤ m := be T; have fX : (10 ^ 16 : ℝ) ≤ m := by exact_mod_cast c6
 have ht : (10 ^ 16 : ℝ) * b ^ 7 ≤ (m : ℝ) := dZ T; have hf : log 2 ≤ 1 := by linarith only [bf.2]
 have hlb := dD T; set L : ℕ := ceil (b ^ 3); set k : ℕ := ceil (b ^ 2)
 have b3 : b ^ 3 ≤ (L : ℝ) := dG _; have c1 : (1 : ℝ) ≤ b ^ 3 := eY (aa (by norm_num) (aT T))
 have c4 : (1 : ℝ) ≤ b ^ 2 := eY (aa (by norm_num) (aT T)); have eM : (L : ℝ) ≤ 2 * b ^ 3 := by
  have := (cx (bz (ar T).le 3)).le; linarith
 have cR : b ^ 2 ≤ (k : ℝ) := dG _; have b2 : (k : ℝ) ≤ 2 * b ^ 2 := by
  have := (cx (bz (ar T).le 2)).le; linarith
 have Y : 1 ≤ L := by exact_mod_cast aa c1 b3
 have c2 : 1 ≤ k := by exact_mod_cast aa c4 cR
 obtain ⟨M, fQ, V, b5⟩ := iE Eᶜ Y
 let d : At n → Fin L → Fs (Fin n) := fun C j => Classical.choose (gx E C (M j) k c2)
 have x : ∀ C j, d C j ⊆ Eᶜ ∧ #(d C j) * k ≤ #(aC E C (d C j) (M j)) ∧
  ∀ u ∈ Eᶜ, #(aC E C {u} (M j) \ aC E C (d C j) (M j)) < k :=
  fun C j => cS (gx E C (M j) k c2)
 let G := (aq E sr tg).filter (fun C => (13 : ℝ) * m / b < (#(ac E C) : ℝ))
 let c : At n → ℕ := fun C => (univ : Fs (Fin L)).fold max 0 (fun j => #(aC E C (d C j) (M j)))
 have v : ∀ C : At n, c C ≤ m ∧ (∃ j : Fin L, #(aC E C (d C j) (M j)) = c C) ∧
  (∀ j : Fin L, #(aC E C (d C j) (M j)) ≤ c C) := by
  intro C
  have I : ∀ j : Fin L, #(aC E C (d C j) (M j)) ≤ c C := fun j => gZ (univ : Fs (Fin L)) 0
    (fun i => #(aC E C (d C i) (M i))) (bL j)
  have U : ∃ j : Fin L, #(aC E C (d C j) (M j)) = c C := by
   rcases g0 (univ : Fs (Fin L)) 0 (fun i => #(aC E C (d C i) (M i))) with h0 | ⟨j, _, hj⟩
   · refine ⟨⟨0, Y⟩, ?_⟩
     have h := I ⟨0, Y⟩; have hi : c C = 0 := h0; rw [hi] at h ⊢; exact Nat.eq_zero_of_le_zero h
   · exact ⟨j, hj.symm⟩
  obtain ⟨j, hj⟩ := U; have hle : c C ≤ m := by rw [← hj]; exact ai (aa (c0 E C _ _) ag)
  exact ⟨hle, ⟨j, hj⟩, I⟩
 suffices hper_q : ∀ q ≤ m, ((#(G.filter fun C => c C = q) : ℝ)) ≤ (au m : ℝ) / ↑(m + 1) by
  have gL : #G ≤ ∑ q ∈ range (m + 1), #(G.filter fun C => c C = q) := by
   have dQ : (range (m + 1)).biUnion (fun q => G.filter fun C => c C = q) = G := by
    ext C
    simp only [bA, cV, ae]
    exact ⟨fun ⟨_, _, hC, _⟩ => hC, fun hC => ⟨c C, eP (v C).1, hC, rfl⟩⟩
   calc #G = #((range (m + 1)).biUnion _) := by rw [dQ]
    _ ≤ _ := cv
  calc (#G : ℝ)
       ≤ ∑ q ∈ range (m + 1), (#(G.filter fun C => c C = q) : ℝ) := by exact_mod_cast gL
   _ ≤ ∑ _q ∈ range (m + 1), (au m : ℝ) / ↑(m + 1) := aY (fun q hq => hper_q q (fj.1 (cV.1 hq)))
   _ = (au m : ℝ) := by rw [dO, hH, nsmul_eq_mul, fk]; positivity
 intro q gR; set Sq := G.filter (fun C => c C = q); set q' : ℕ := q + (m / L + 1) + k
 have y : (0 : ℝ) < b := by linarith only [b1]
 have K : 0 < L := bC Nat.zero_lt_one Y; have b4 := iB T gR K eM cR b2
 have W : (q' : ℝ) ≤ q + 2 * (m : ℝ) / b ^ 3 := by
  have b8 : (0 : ℝ) < b ^ 3 := ao y 3
  have hp : (↑(m / L) : ℝ) ≤ (m : ℝ) / b ^ 3 := aa ((aK (a2.2 K)).2 (by exact_mod_cast fc m L))
    (ek N.le b8 b3)
  have fx : (1 : ℝ) + k ≤ (m : ℝ) / b ^ 3 := by
   rw [aK b8]; have hg : 1 + (k : ℝ) ≤ 3 * b ^ 2 := by
    have he : (1 : ℝ) ≤ b ^ 2 := by nlinarith only [b1]
    linarith only [b2, he]
   calc (1 + (k : ℝ)) * b ^ 3 ≤ (3 * b ^ 2) * b ^ 3 :=
         am hg b8.le
    _ = 3 * b ^ 5 := by ring
    _ ≤ b * b ^ 5 := am (by linarith only [b1]) (bz y.le 5)
    _ = b ^ 6 := by ring
    _ ≤ (m : ℝ) := bE T 6 (by omega)
  have dQ : (q' : ℝ) = q + (↑(m / L) : ℝ) + 1 + (k : ℝ) := by dsimp only [q']; push_cast; ring
  have h2 : (m : ℝ) / b ^ 3 + (m : ℝ) / b ^ 3 = 2 * (m : ℝ) / b ^ 3 := by ring
  linarith only [dQ, hp, fx, h2]
 have o : (0 : ℝ) < q' := a2.2 (Nat.add_pos_left (Nat.add_pos_right q (bN _)) k)
 have X : log ↑(m + 1) ≤ (m : ℝ) ^ 2 / b ^ 2 := by
  rw [aK (ao y 2)]; have d1 : log ↑(m + 1) ≤ 2 * b := by
   have hl : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
   simpa [log_pow] using aH (aE _)
    (show (↑(m + 1) : ℝ) ≤ (m : ℝ) ^ 2 by push_cast; nlinarith only [hl])
  calc log ↑(m + 1) * b ^ 2 ≤ (2 * b) * b ^ 2 :=
        am d1 (aF _)
   _ = 2 * b ^ 3 := by ring
   _ ≤ b * b ^ 3 := am (by linarith only [b1]) (bz y.le 3)
   _ = b ^ 4 := by ring
   _ ≤ (m : ℝ) := bE T 4 (by omega)
   _ ≤ (m : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left N.le (by linarith only [fX])
 have J : ∀ B : ℝ, 0 < B → (#Sq : ℝ) ≤ B → log B + log ↑(m + 1) ≤ log (au m : ℝ) →
  (#Sq : ℝ) ≤ (au m : ℝ) / ↑(m + 1) := fun B hB ho d2 => by
  have hmp : (0 : ℝ) < ↑(m + 1) := aE _; rw [aK hmp]
  refine aa (am ho hmp.le) ?_
  rw [← cJ (ap hB hmp) (bT m), ax hB.ne' hmp.ne']; exact d2
 by_cases wI : (9 / 20 : ℝ) * m / b ≤ q ∧ (q : ℝ) ≤ (11 / 20 : ℝ) * m / b
 · rcases wI with ⟨hq_lo, hq_hi⟩; set w : ℕ := ceil ((12 / 5 : ℝ) * m / b)
   have dp : (12 / 5 : ℝ) * m / b ≤ w := dG _; have b6 : (w : ℝ) ≤ (121 / 50 : ℝ) * m / b := by
    have h1 := (cx (show 0 ≤ (12 / 5 : ℝ) * m / b by positivity)).le
    have h2 : 1 ≤ (1 / 50 : ℝ) * m / b := (aK y).2 (by
     have h' := bE T 2 (by omega); nlinarith only [h', b1])
    have h3 : (12 / 5 : ℝ) * m / b + (1 / 50 : ℝ) * m / b = (121 / 50 : ℝ) * m / b := by ring
    linarith only [h1, h2, h3]
   have b7 : (q : ℝ) + 5 * (w : ℝ) ≤ (13 : ℝ) * m / b :=
    calc (q : ℝ) + 5 * (w : ℝ)
         ≤ (11 / 20 : ℝ) * m / b + 5 * ((121 / 50 : ℝ) * m / b) := by linarith only [hq_hi, b6]
     _ = (253 / 20 : ℝ) * ((m : ℝ) / b) := by ring
     _ ≤ 13 * ((m : ℝ) / b) := am (by norm_num)
       (a5 N.le y.le)
     _ = (13 : ℝ) * m / b := by ring
   have hd : q + 5 * w ≤ m := by
    have fY : (↑(q + 5 * w) : ℝ) ≤ (m : ℝ) := by
     push_cast; exact aa b7 ((aI y).2 (by nlinarith only [b1, N]))
    exact aU.1 fY
   have uS : Sq ⊆ (aq E sr tg).filter (fun C => (∃ j, #(aC E C (d C j) (M j)) = q) ∧
     (∀ j, #(aC E C (d C j) (M j)) ≤ q) ∧
     q + 5 * w ≤ #(ac E C)) := fun C hC => by
    rcases mF hC with ⟨hCb, hqC⟩; rcases mF hCb with ⟨hCf, hRc⟩
    obtain ⟨_, U, I⟩ := v C; rw [hqC] at U I
    exact ae.2 ⟨hCf, U, I, by
     exact_mod_cast (show (↑(q + 5 * w) : ℝ) ≤ (#(ac E C) : ℝ) by
      push_cast; linarith only [b7, hRc])⟩
   have hh := aa (ai uS) (iq E sr tg Y c2 M fQ V b5 d (fun C j => (x C j).1)
    (fun C j => (x C j).2.1) (fun C j => (x C j).2.2) q w)
   have z : (0 : ℝ) < ↑(m + 1) := aE _; have O : (0 : ℝ) < ↑(m + 2) := aE _
   have aS : 0 < (2 : ℝ) ^ m := ao (by norm_num) m
   set F : ℝ := (L : ℝ) * (2 : ℝ) ^ m * (↑(m + 2) : ℝ) ^ (2 * (q / k) * m) *
    (↑(m + 1) : ℝ) ^ (q * L) * (↑(m + 1) : ℝ) ^ (k * m * L)
   have l : 0 < F := ap (ap (ap (ap (a2.2 K) aS) (ao O _)) (ao z _)) (ao z _)
   set B : ℝ := F * (2 : ℝ) ^ m * (↑(m + 1) : ℝ) ^ (2 * w) *
    (↑(m + 2) : ℝ) ^ (2 * q * m) * (q' : ℝ) ^ ((m - q - w) * (m - q))
   have hB : 0 < B := ap (ap (ap (ap l aS) (ao z _)) (ao O _)) (ao o _)
   refine J B hB (aa (aU.2 hh) (cs (by
    dsimp only [B, F, q', m]; simp only [aW, ce, bM]
    rw [show (4 : ℝ) ^ Eᶜ.card = (2 : ℝ) ^ Eᶜ.card * (2 : ℝ) ^ Eᶜ.card by
     rw [← cN]; norm_num]; ring))) ?_
   rw [ax (ap (ap (ap l aS) (ao z _)) (ao O _)).ne' (ao o _).ne',
    ax (ap (ap l aS) (ao z _)).ne' (ao O _).ne',
    ax (ap l aS).ne' (ao z _).ne',
    ax l.ne' aS.ne',
    aD, aD, aD, aD]
   have e2 : q ≤ q' := (gc q (m / L + 1)).trans (gc _ k); have c5 := i9 T hq_lo hq_hi dp b6 hd e2 W
   have dq : log F ≤ (3 : ℝ) * q * m / b + m ^ 2 / b ^ 2 := b4
   dsimp only at c5
   simp only [aW, bM]
   linarith only [dq, c5]
 · have uS : Sq ⊆ (aq E sr tg).filter
    (fun C => (∃ j, #(aC E C (d C j) (M j)) = q) ∧
     (∀ j, #(aC E C (d C j) (M j)) ≤ q)) := fun C hC => by
    rcases mF hC with ⟨hCb, hqC⟩; obtain ⟨_, U, I⟩ := v C; rw [hqC] at U I
    exact ae.2 ⟨(mF hCb).1, U, I⟩
   have ab := aa (ai uS) (i7 E sr tg Y c2 M fQ V b5 d (fun C j => (x C j).1)
    (fun C j => (x C j).2.1) (fun C j => (x C j).2.2) q)
   have z : (0 : ℝ) < ↑(m + 1) := aE _; have O : (0 : ℝ) < ↑(m + 2) := aE _
   set F : ℝ := (L : ℝ) * (2 : ℝ) ^ m * (↑(m + 2) : ℝ) ^ (2 * (q / k) * m) *
    (↑(m + 1) : ℝ) ^ (q * L) * (↑(m + 1) : ℝ) ^ (k * m * L)
   have l : 0 < F := ap (ap (ap (ap (a2.2 K) (ao (by norm_num) m)) (ao O _)) (ao z _)) (ao z _)
   set B : ℝ := F * (q' : ℝ) ^ ((m - q) ^ 2)
   refine J B (ap l (ao o _))
    (aa (aU.2 ab) (cs (by
     dsimp only [B, F, q', m]; simp only [aW, ce, bM]))) ?_
   rw [ax l.ne' (ao o _).ne', aD, ce]; have fB := i8 T gR o W wI
   have dq : log F ≤ (3 : ℝ) * q * m / b + m ^ 2 / b ^ 2 := b4; linarith only [dq, X, fB]
/-! ## Section 4: Properly Reducible Regime, Dominant Object, and Hamming-Ball Fibers -/
private lemma iQ {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {C : At n} (k : C ∈ aq E sr tg) {f g : Fin n} (l : f ∈ Eᶜ) (o : g ∈ Eᶜ) :
 C.compose f g ∈ if tg f = sr g then ((ac E C ∪ {f, g}).image some ∪ {some (sr f)})
  else {none} := by
 by_cases b : tg f = sr g
 · rw [cn b]; have c := dY k f g; rw [cn b] at c; rcases mU c with q | j
   · rcases aN.1 q with ⟨h, hhA, hch⟩; rw [← hch]
     refine ad.2 (oL (aN.2 ⟨h, ?_, rfl⟩))
     by_cases d : f = h
     · subst d; simp
     · by_cases i : g = h
       · subst i; simp
       · exact ad.2
          (oL (ae.2 ⟨hhA, f, l, g, o, d, i, hch.symm⟩))
   · exact ad.2 (oR j)
 · rw [bX b, a4, em C f g]; rcases bp.1 k with ⟨_, hs, ht⟩; rwa [hs, ht]
private def a1 {n : ℕ} (sr tg : Fin n → Fin n) (R : Fs (Fin n))
 (p : Fin n × Fin n) : Fs (Op (Fin n)) :=
 if tg p.1 = sr p.2 then ((R ∪ {p.1, p.2}).image some ∪ {some (sr p.1)}) else {none}
private lemma bH {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {C : At n} (i : C ∈ aq E sr tg) {R : Fs (Fin n)}
 (d : ac E C = R) {p : Fin n × Fin n} (c : p.1 ∈ Eᶜ) (b : p.2 ∈ Eᶜ) :
 C.compose p.1 p.2 ∈ a1 sr tg R p := by
 simpa [a1, d] using iQ i c b
private lemma dJ {n : ℕ} (sr tg : Fin n → Fin n) (R : Fs (Fin n))
 (p : Fin n × Fin n) : #(a1 sr tg R p) ≤ #R + 3 := by
 dsimp [a1]
 split_ifs
 · calc #((R ∪ {p.1, p.2}).image some ∪ {some (sr p.1)})
    ≤ #((R ∪ {p.1, p.2}).image some) + 1 := aw _ _
    _ = #(R ∪ {p.1, p.2}) + 1 := by rw [bi _ (bn _)]
    _ ≤ #R + #({p.1, p.2} : Fs _) + 1 := ea (aw _ _)
    _ ≤ #R + 2 + 1 := by have := bP p.1 ({p.2} : Fs _); simp at this; omega
 · simp
private lemma ei {n : ℕ} (sr tg : Fin n → Fin n)
 (R : Fs (Fin n)) {p : Fin n × Fin n} (c : p.2 ∈ R) :
 #(a1 sr tg R p) ≤ #R + 2 := by
 dsimp [a1]
 split_ifs
 · have b : R ∪ {p.1, p.2} = insert p.1 R := by
    ext x; simp only [ad, bc, a4]
    exact ⟨fun h => by rcases h with h | rfl | rfl; exacts [oR h, oL rfl, oR c],
     fun h => by rcases h with rfl | h; exacts [oR (oL rfl), oL h]⟩
   rw [b]
   calc #((insert p.1 R).image some ∪ {some (sr p.1)})
        ≤ #(insert p.1 R) + 1 := by
          have := aw ((insert p.1 R).image some) {some (sr p.1)}
          rwa [bi _ (bn _), cO] at this
    _ ≤ #R + 1 + 1 := ea (bP _ _)
 · simp
private lemma e0 {n : ℕ} (sr tg : Fin n → Fin n)
 (R : Fs (Fin n)) {p : Fin n × Fin n} (c : p.1 ∈ R) :
 #(a1 sr tg R p) ≤ #R + 2 := by
 dsimp [a1]
 split_ifs
 · have b : R ∪ {p.1, p.2} = insert p.2 R := by
    ext x; simp only [ad, bc, a4]
    exact ⟨fun h => by rcases h with h | rfl | rfl; exacts [oR h, oR c, oL rfl],
     fun h => by rcases h with rfl | h; exacts [oR (oR rfl), oL h]⟩
   rw [b]
   calc #((insert p.2 R).image some ∪ {some (sr p.1)})
        ≤ #(insert p.2 R) + 1 := by
          have := aw ((insert p.2 R).image some) {some (sr p.1)}
          rwa [bi _ (bn _), cO] at this
    _ ≤ #R + 1 + 1 := ea (bP _ _)
 · simp
private lemma iD {n : ℕ} (sr tg : Fin n → Fin n) (R : Fs (Fin n))
 {p : Fin n × Fin n} (b : tg p.1 ≠ sr p.2) :
 #(a1 sr tg R p) = 1 := by
 simp [a1, b]
private lemma gy {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (R : Fs (Fin n)) (M : R ⊆ Eᶜ) :
 let I := Eᶜ \ R; let t := #R; let u := #I; let b := #((I ×ˢ I).filter fun p => tg p.1 = sr p.2);
 #((aq E sr tg).filter fun C => ac E C = R) ≤ (t + 3) ^ b * (t + 2) ^ (2 * t * u + t ^ 2) := by
 intro I t u b; let A := Eᶜ; let S := (aq E sr tg).filter (fun C => ac E C = R)
 have h := d4 S (A ×ˢ A) (fun C p => C.compose p.1 p.2) (a1 sr tg R)
  (fun C F p q => bH (mF F).1 (mF F).2 (mP q).1 (mP q).2)
  (fun J y G v B => d8 (mF y).1 (mF v).1 (fun f K g L => B (f, g) (ay.2 ⟨K, L⟩)))
 let c := I ×ˢ I; let d := (A ×ˢ A) \ c; have uS : c ⊆ A ×ˢ A := dW ag ag
 have j : (∏ p ∈ A ×ˢ A, #(a1 sr tg R p)) =
  (∏ p ∈ c, #(a1 sr tg R p)) * (∏ p ∈ d, #(a1 sr tg R p)) := by
  rw [← fh eK, e3 uS]
 have k : (∏ p ∈ c, #(a1 sr tg R p)) ≤ (t + 3) ^ b := by
  rw [← Finset.prod_filter_mul_prod_filter_not c (fun p => tg p.1 = sr p.2)]
  have x : (∏ p ∈ c.filter (fun p => ¬ tg p.1 = sr p.2), #(a1 sr tg R p)) = 1 :=
   Finset.prod_eq_one (fun p q => iD sr tg R (mF q).2)
  rw [x, mul_one]
  calc _ ≤ ∏ _p ∈ c.filter (fun p => tg p.1 = sr p.2), (t + 3) :=
        ch (fun p _ => dJ sr tg R p)
   _ = (t + 3) ^ b := by simp [b, c]
 have i : #d = 2 * t * u + t ^ 2 := by
  have z : #A = u + t := (dj M).symm; rw [aO uS, aP, aP, z]
  change (u + t) * (u + t) - u * u = 2 * t * u + t ^ 2
  have hle : u * u ≤ (u + t) * (u + t) := cA (gc u t) (gc u t)
  zify [hle]; ring
 have l : (∏ p ∈ d, #(a1 sr tg R p)) ≤ (t + 2) ^ (2 * t * u + t ^ 2) := by
  rw [← i]
  calc _ ≤ ∏ _p ∈ d, (t + 2) := ch (fun p q => by
        rcases mS q with ⟨hpA, hpI⟩; rcases mP hpA with ⟨h1, h2⟩; by_cases w : p.1 ∈ R
        · exact e0 sr tg R w
        · have o : p.2 ∈ R := by
           by_contra o
           exact hpI (ay.2 ⟨az.2 ⟨h1, w⟩, az.2 ⟨h2, o⟩⟩)
          exact ei sr tg R o)
   _ = (t + 2) ^ #d := by simp
 exact aa h (j ▸ cA k l)
private lemma iR {n : ℕ} {sr tg : Fin n → Fin n} {I : Fs (Fin n)}
 (N : 99 * #I ^ 2 < 100 * #((I ×ˢ I).filter fun p => tg p.1 = sr p.2)) :
 ∃ b : Fin n, 98 * #I < 100 * #(I.filter fun x => sr x = b ∧ tg x = b) := by
 let u := #I; let c : Fin n → ℕ := fun e => #(I.filter fun x => sr x = e)
 let d : Fin n → ℕ := fun e => #(I.filter fun x => tg x = e); have l : ∑ e : Fin n, c e = u := by
  rw [← dy]
  · congr 1; ext x; simp
  · intro J _ K _ v; exact co.2 (fun x h1 L => v ((mF h1).2.symm.trans (mF L).2))
 have w : ∑ e : Fin n, d e = u := by
  rw [← dy]
  · congr 1; ext x; simp
  · intro J _ K _ v; exact co.2 (fun x h1 L => v ((mF h1).2.symm.trans (mF L).2))
 have j : #((I ×ˢ I).filter fun p => tg p.1 = sr p.2) = ∑ e : Fin n, d e * c e := by
  have T : (I ×ˢ I).filter (fun p => tg p.1 = sr p.2) = Finset.univ.biUnion (fun e : Fin n =>
    (I.filter fun x => tg x = e) ×ˢ (I.filter fun y => sr y = e)) := by
   ext ⟨x, y⟩
   simp only [ae, ay, bA, bL, true_and]
   exact ⟨fun ⟨⟨hx, Y⟩, h⟩ => ⟨tg x, ⟨hx, rfl⟩, ⟨Y, h.symm⟩⟩,
    fun ⟨e, ⟨hx, ab⟩, ⟨Y, X⟩⟩ => ⟨⟨hx, Y⟩, ab.trans X.symm⟩⟩
  rw [T, dy]
  · simp [d, c, Finset.card_product]
  · intro J _ K _ v; exact co.2 (fun p h1 L => v ((mF (mP h1).1).2.symm.trans (mF (mP L).1).2))
 obtain ⟨b, i⟩ : ∃ b : Fin n, 99 * u < 100 * c b := by
  by_contra W
  have hle : ∀ e : Fin n, 100 * c e ≤ 99 * u := fun e => cX (fun h => W ⟨e, h⟩)
  have : 100 * ∑ e : Fin n, d e * c e ≤ 99 * u ^ 2 := by
   rw [df]
   calc ∑ e : Fin n, 100 * (d e * c e)
        = ∑ e : Fin n, d e * (100 * c e) := gd rfl (fun _ _ => by ring)
    _ ≤ ∑ e : Fin n, d e * (99 * u) := aY (fun e _ => ba _ (hle e))
    _ = (∑ e : Fin n, d e) * (99 * u) := (Finset.sum_mul _ _ _).symm
    _ = 99 * u ^ 2 := by rw [w]; ring
  dsimp only [u] at this; rw [j] at N; omega
 have o : 99 * u < 100 * d b := by
  have O : ∑ e ∈ Finset.univ.erase b, c e = u - c b := by
   have h1 := gT univ c (bL b); rw [l] at h1; exact Nat.eq_sub_of_add_eq' h1
  have z : ∑ e : Fin n, d e * c e =
   d b * c b + ∑ e ∈ Finset.univ.erase b, d e * c e :=
   (gT univ (fun e => d e * c e) (bL b)).symm
  have G : ∑ e ∈ Finset.univ.erase b, d e * c e ≤ (u - d b) * (u - c b) := by
   have k : ∀ e ∈ Finset.univ.erase b, d e ≤ u - d b := by
    intro e he; have h1 := gT univ d (bL b)
    have L : d e ≤ ∑ x ∈ Finset.univ.erase b, d x := Finset.single_le_sum (fun _ _ => dS _) he
    omega
   calc ∑ e ∈ Finset.univ.erase b, d e * c e
        ≤ ∑ e ∈ Finset.univ.erase b, (u - d b) * c e := aY (fun e he => bK _ (k e he))
    _ = (u - d b) * (u - c b) := by rw [← df, O]
  have q : c b ≤ u := cw _ _; have k : d b ≤ u := cw _ _
  by_contra V
  have h1 : 100 * d b ≤ 99 * u := cX V; have L : 100 * (u - c b) < u := by omega
  have h3 : 100 * (d b * c b + (u - d b) * (u - c b)) ≤ 99 * u ^ 2 := by
   zify [q, k] at h1 L i ⊢
   nlinarith
  have U : #((I ×ˢ I).filter fun p => tg p.1 = sr p.2) ≤
   d b * c b + (u - d b) * (u - c b) := by
   rw [j, z]; exact dK G _
  dsimp only [u] at h3 U; omega
 refine ⟨b, ?_⟩
 have F : #(I.filter (fun x => sr x = b) ∪ I.filter fun x => tg x = b) ≤ u :=
  ai (cy (aB _ _) (aB _ _))
 have B : I.filter (fun x => sr x = b) ∩ I.filter (fun x => tg x = b) =
  I.filter (fun x => sr x = b ∧ tg x = b) := by
  ext x; simp only [cF, ae]; tauto
 have M := Finset.card_union_add_card_inter (I.filter fun x => sr x = b)
  (I.filter fun x => tg x = b)
 rw [B] at M; dsimp [c, d, u] at i o F M; omega
private lemma iH {n : ℕ} (sr tg : Fin n → Fin n)
 (I : Fs (Fin n)) (j : Fin n) :
 let b := I.filter (fun x => sr x = j ∧ tg x = j); let o := #(I \ b);
 #(((I ×ˢ I) \ (b ×ˢ b)).filter fun p => tg p.1 = sr p.2) ≤
  o * #b + o ^ 2 := by
 intro b o; let c := I \ b; let d := c.filter fun x => sr x = j
 let i := c.filter fun x => tg x = j
 have q : Disjoint d i := co.2 (fun x h1 F => by
  have G : sr x = j := (mF h1).2; have J : tg x = j := (mF F).2; have B := mS (mF h1).1
  exact B.2 (ae.2 ⟨B.1, G, J⟩))
 have v : #d + #i ≤ o := by rw [← ej q]; exact ai (cy (aB _ _) (aB _ _))
 have uS : ((I ×ˢ I) \ (b ×ˢ b)).filter (fun p => tg p.1 = sr p.2) ⊆
  b ×ˢ d ∪ i ×ˢ b ∪ c ×ˢ c := by
  intro ⟨x, y⟩ hp; rcases mF hp with ⟨hdiff, hcomp⟩; rcases mS hdiff with ⟨hII, hnot⟩
  rcases mP hII with ⟨hxI, hyI⟩; by_cases k : x ∈ b
  · have l : y ∉ b := fun h => hnot (ay.2 ⟨k, h⟩); have z : tg x = j := (mF k).2.2
    exact ad.2 (oL (ad.2 (oL (ay.2 ⟨k, ae.2 ⟨az.2 ⟨hyI, l⟩, hcomp.symm.trans z⟩⟩))))
  · by_cases l : y ∈ b
    · have w : sr y = j := (mF l).2.1
      exact ad.2 (oL (ad.2 (oR (ay.2 ⟨ae.2 ⟨az.2 ⟨hxI, k⟩, hcomp.trans w⟩, l⟩))))
    · exact ad.2 (oR (ay.2 ⟨az.2 ⟨hxI, k⟩, az.2 ⟨hyI, l⟩⟩))
 calc _ ≤ #(b ×ˢ d ∪ i ×ˢ b ∪ c ×ˢ c) := ai uS
  _ ≤ #(b ×ˢ d) + #(i ×ˢ b) + #(c ×ˢ c) := by
    have h1 := aw (b ×ˢ d ∪ i ×ˢ b) (c ×ˢ c); have F := aw (b ×ˢ d) (i ×ˢ b); omega
  _ = (#d + #i) * #b + o ^ 2 := by simp only [aP, sq, o, c]; ring
  _ ≤ o * #b + o ^ 2 := dm (bK _ v) _
private lemma dT {m t c : ℕ} (d : aG m) (o : c ≤ 10)
 (l : (t : ℝ) ≤ 13 * (m : ℝ) / log m) : (↑(t + c) : ℝ) ≤ (m : ℝ) := by
 have b := aT d; have hmp := aV m d
 have k : (c : ℝ) ≤ (m : ℝ) / log m := (aK (ar d)).2
  (by
   have q := bE d 2 (by omega); have j : (c : ℝ) ≤ 10 := by exact_mod_cast o
   nlinarith only [q, j, b])
 have i : 14 * ((m : ℝ) / log m) ≤ (m : ℝ) := by rw [← eb, aI (ar d)]; nlinarith only [hmp, b]
 rw [eb] at l; push_cast; linarith only [l, k, i]
private lemma ix {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (q : aG Eᶜ.card) :
 let m := Eᶜ.card; let c := log m
 (#((aq E sr tg).filter (fun C =>
  let R := ac E C; let I := Eᶜ \ R
  (#R : ℝ) ≤ 13 * (m : ℝ) / c ∧ ((#R : ℝ) < (m : ℝ) / (100 * c) ∨
    100 * #((I ×ˢ I).filter fun p => tg p.1 = sr p.2) ≤ 99 * #I ^ 2))) : ℝ) ≤
  (au m : ℝ) := by
 classical
 intro m c; set k := log c; have ab : (10 ^ 8 : ℝ) ≤ c := aT q; have hLL : k ≤ c / 5000 := c7 q
 have c3 : 0 < k := cP q; have b : (0 : ℝ) < m := aV m q
 have y : log 2 ≤ 1 := by linarith only [bf.2]
 let A := Eᶜ; have b6 : #A = m := rfl
 let S := (aq E sr tg).filter (fun C =>
  let R := ac E C; let I := A \ R
  (#R : ℝ) ≤ 13 * (m : ℝ) / c ∧ ((#R : ℝ) < (m : ℝ) / (100 * c) ∨
    100 * #((I ×ˢ I).filter fun p => tg p.1 = sr p.2) ≤ 99 * #I ^ 2))
 suffices hper_R : ∀ R ∈ A.powerset,
  ((#(S.filter fun C => ac E C = R) : ℝ)) ≤ (au m : ℝ) / (2 : ℝ) ^ m by
  have h := bS S A.powerset (ac E) (floor ((au m : ℝ) / (2 : ℝ) ^ m)) (fun C _ => a6.2 (eU E C))
   (fun R V => Nat.le_floor (hper_R R V))
  rw [dx, b6] at h; by_cases b5 : 1 ≤ (au m : ℝ) / (2 : ℝ) ^ m
  · calc (#S : ℝ)
     ≤ (2 : ℝ) ^ m * (floor ((au m : ℝ) / (2 : ℝ) ^ m) : ℝ) := by exact_mod_cast h
     _ ≤ (2 : ℝ) ^ m * ((au m : ℝ) / (2 : ℝ) ^ m) := ak (gk (by positivity)) (by positivity)
     _ = (au m : ℝ) := fk _ (by positivity)
  · have : ∀ R ∈ A.powerset, #(S.filter fun C => ac E C = R) = 0 := by
     intro R V
     have : (#(S.filter fun C => ac E C = R) : ℝ) < 1 := lt_of_le_of_lt (hper_R R V) (a8 b5)
     have hlt : #(S.filter fun C => ac E C = R) < 1 := by exact_mod_cast this
     omega
    have h0 : #S = 0 := by
     have := bS S A.powerset (ac E) 0 (fun C _ => a6.2 (eU E C)) (fun R V => cs (this R V)); omega
    change (#S : ℝ) ≤ _; rw [h0]; exact_mod_cast (bT m).le
 intro R z; let W := S.filter (fun C => ac E C = R); by_cases O : W.Nonempty
 · obtain ⟨cR, L⟩ := O; rcases mF L with ⟨J, F⟩; have w := (mF J).2; simp only [F] at w
   rcases w with ⟨ht_le, htiny | hnonDom⟩
   · set t := #R; set I := A \ R; set u := #I
     have uS : W ⊆ (aq E sr tg).filter (fun C => ac E C = R) := fun C T => ae.2
       ⟨(mF (mF T).1).1, (mF T).2⟩
     have i := aa (ai uS) (gy E sr tg R (a6.1 z))
     have o : #((I ×ˢ I).filter fun p => tg p.1 = sr p.2) ≤ m ^ 2 := by
      calc _ ≤ #(I ×ˢ I) := cw _ _
       _ = u ^ 2 := by rw [aP, sq]
       _ ≤ m ^ 2 := bw (ai ag) 2
     have G : (#W : ℝ) ≤ (↑(t + 3) : ℝ) ^ (m ^ 2) * (↑(t + 2) : ℝ) ^ (2 * t * u + t ^ 2) := by
      have h1 : (t + 3) ^ #((I ×ˢ I).filter fun p => tg p.1 = sr p.2) ≤
       (t + 3) ^ (m ^ 2) := dl (by omega) o
      exact_mod_cast aa i (bK _ h1)
     rw [aK (by positivity)]
     suffices hlog : m ^ 2 * log ↑(t + 3) +
      ((2 * t * u + t ^ 2 : ℕ) : ℝ) * log ↑(t + 2) + m * log 2 ≤
      log (au m : ℝ) by
      have h1 : (↑(t + 3) : ℝ) ^ (m ^ 2) * (↑(t + 2) : ℝ) ^ (2 * t * u + t ^ 2) *
       (2 : ℝ) ^ m ≤ (au m : ℝ) := by
       rw [← cJ (by positivity) (bT m)]
       rw [ax (by positivity) (ao two_pos _).ne']; repeat rw [ax (ao (aE _) _).ne' (ao (aE _)
         _).ne']
       repeat rw [aD]
       simpa [add_assoc] using hlog
      exact aa (am G (by positivity)) h1
     have N : (↑(t + 3) : ℝ) ≤ (1 / 50 : ℝ) * m / c := by
      have b7 : 3 ≤ (1 / 100 : ℝ) * m / c := by
       rw [aK (ar q)]; have h1 := bE q 2 (by omega)
       have h2 : (300 : ℝ) * c ≤ c ^ 2 := by nlinarith only [ab]
       linarith
      have c4 : (t : ℝ) < (1 / 100 : ℝ) * m / c := by
       have : (m : ℝ) / (100 * c) = (1 / 100 : ℝ) * m / c := by ring
       dsimp only [t]; linarith
      have c2 : (1 / 50 : ℝ) * m / c = (1 / 100 : ℝ) * m / c + (1 / 100 : ℝ) * m / c := by ring
      push_cast; linarith
     have B : log ↑(t + 3) ≤ c - k - 3 := by
      have h1 := aH (aE _) N; rw [cg (by positivity) (by linarith), ax (by norm_num) b.ne'] at h1
      have h50 : log (1 / 50 : ℝ) ≤ -3 := by
       rw [one_div, log_inv]; have : exp 3 ≤ 50 := by
        have h3 : exp 1 ≤ 3 := f8.le; have h0 : 0 < exp 1 := a3 1
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, bO]; have : exp 1 ^ 2 ≤ 9 := by nlinarith
        nlinarith
       linarith [(le_log_iff_exp_le (by norm_num : (0 : ℝ) < 50)).2 this]
      linarith
     have X : ((2 * t * u + t ^ 2 : ℕ) : ℝ) * log ↑(t + 2) ≤ (1 / 10 : ℝ) * m ^ 2 := by
      have h1 : ((2 * t * u + t ^ 2 : ℕ) : ℝ) ≤ 3 * (t : ℝ) * m := by
       have M : (u : ℝ) ≤ m := by exact_mod_cast ai ag
       have b4 : (t : ℝ) ≤ m := by exact_mod_cast ai (a6.1 z)
       push_cast; nlinarith
      have h2 : log ↑(t + 2) ≤ c := aH (by positivity) (aa (by push_cast; linarith)
        (aa N (div_le_of_le_mul₀ (by linarith) b.le (by nlinarith))))
      calc ((2 * t * u + t ^ 2 : ℕ) : ℝ) * log ↑(t + 2)
           ≤ (3 * (t : ℝ) * m) * c := av h1 h2 (bb (cz.2 (bN _))) (by positivity)
       _ ≤ (3 * ((m : ℝ) / (100 * c)) * (m : ℝ)) * c := am (am (by linarith) b.le) (by linarith)
       _ = (3 / 100 : ℝ) * m ^ 2 := by field_simp
       _ ≤ (1 / 10 : ℝ) * m ^ 2 := am (by norm_num) (aF _)
     have b2 := dD q; have U : 4 * k / c ≤ 1 / 100 := by rw [br (ar q) (by norm_num)]; linarith
     have b3 : m * log 2 ≤ (1 / 100 : ℝ) * m ^ 2 := by
      have := be q; have c1 : (100 : ℝ) ≤ m := by exact_mod_cast (show 100 ≤ m by omega)
      calc m * log 2 ≤ (m : ℝ) * 1 := ak y b.le
       _ ≤ (m : ℝ) * ((1 / 100 : ℝ) * m) := ak (by linarith) b.le
       _ = (1 / 100 : ℝ) * m ^ 2 := by ring
     have j : c - k - 3 + 11 / 100 ≤ c - k - log 2 - 1 - 4 * k / c := by linarith
     have x := ak j (aF (m : ℝ))
     have K : (m : ℝ) ^ 2 * (c - k - 3 + 11 / 100) =
      (m : ℝ) ^ 2 * (c - k - 3) + (1 / 10 : ℝ) * m ^ 2 + (1 / 100 : ℝ) * m ^ 2 := by ring
     have Y : m ^ 2 * log ↑(t + 3) ≤ (m : ℝ) ^ 2 * (c - k - 3) := ak B (aF _)
     dsimp only [c, k] at x; linarith
   · set t := #R; set I := A \ R; set u := #I
     have uS : W ⊆ (aq E sr tg).filter (fun C => ac E C = R) := fun C T => ae.2
       ⟨(mF (mF T).1).1, (mF T).2⟩
     have i := aa (ai uS) (gy E sr tg R (a6.1 z))
     set d := #((I ×ˢ I).filter fun p => tg p.1 = sr p.2)
     have v : (d : ℝ) ≤ (99 / 100 : ℝ) * m ^ 2 := by
      have h1 : (100 : ℝ) * d ≤ 99 * (u : ℝ) ^ 2 := by exact_mod_cast hnonDom
      have M : (u : ℝ) ≤ m := by exact_mod_cast ai ag
      have hsq : (u : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := bo (ah _) M 2; linarith
     rw [aK (by positivity)]
     suffices hlog : d * log ↑(t + 3) + ((2 * t * u + t ^ 2 : ℕ) : ℝ) * log ↑(t + 2) + m * log 2 ≤
      log (au m : ℝ) by
      have h1 : (↑(t + 3) : ℝ) ^ d * (↑(t + 2) : ℝ) ^ (2 * t * u + t ^ 2) *
       (2 : ℝ) ^ m ≤ (au m : ℝ) := by
       rw [← cJ (by positivity) (bT m)]
       rw [ax (by positivity) (ao two_pos _).ne']; repeat rw [ax (ao (aE _) _).ne' (ao (aE _)
         _).ne']
       repeat rw [aD]
       simpa [add_assoc] using hlog
      exact aa (am (by exact_mod_cast i) (by positivity)) h1
     have l : (↑(t + 3) : ℝ) ≤ (m : ℝ) := dT q (by omega) ht_le
     have h1 : d * log ↑(t + 3) ≤ (99 / 100 : ℝ) * m ^ 2 * c := av v (aH (aE _) l)
       (bb (cz.2 (bN _))) (by positivity)
     have h2 : ((2 * t * u + t ^ 2 : ℕ) : ℝ) * log ↑(t + 2) ≤ 39 * (m : ℝ) ^ 2 := by
      have ha : ((2 * t * u + t ^ 2 : ℕ) : ℝ) ≤ 3 * (t : ℝ) * m := by
       have M : (u : ℝ) ≤ m := by exact_mod_cast ai ag
       have b4 : (t : ℝ) ≤ m := by exact_mod_cast ai (a6.1 z)
       push_cast; nlinarith
      have hb : log ↑(t + 2) ≤ c := aH (by positivity) (aa (by push_cast; linarith) l)
      calc _ ≤ (3 * (t : ℝ) * m) * c :=
            av ha hb (bb (cz.2 (bN _))) (by positivity)
       _ ≤ (3 * (13 * (m : ℝ) / c) * (m : ℝ)) * c := am (am (by linarith) b.le) (by linarith)
       _ = 39 * (m : ℝ) ^ 2 := by field_simp; ring
     have b2 := dD q; have U : 4 * k / c ≤ 1 := by rw [ef (ar q)]; linarith
     have b3 : m * log 2 ≤ (m : ℝ) ^ 2 := by
      have := be q; have aS : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      calc m * log 2 ≤ (m : ℝ) * 1 := ak y b.le
       _ ≤ (m : ℝ) * m := ak aS b.le
       _ = (m : ℝ) ^ 2 := (sq _).symm
     have j : (99 / 100 : ℝ) * c + 40 ≤ c - k - log 2 - 1 - 4 * k / c := by linarith
     have x := ak j (aF (m : ℝ))
     have K : (m : ℝ) ^ 2 * ((99 / 100 : ℝ) * c + 40) =
      (99 / 100 : ℝ) * m ^ 2 * c + 39 * (m : ℝ) ^ 2 + m ^ 2 := by ring
     dsimp only [c, k] at x; linarith
 · change (#W : ℝ) ≤ _; rw [bJ.1 O, bx, bs]; exact a5 (bT m).le (by positivity)
/-! ## Section 5: Two-Sided Hamming Balls, Separating Tuples, and Master Border Reduction -/
private def bl {n : ℕ} (m : ℕ) (b : Fs (Fin n)) (C : At n)
 (c d : Fin n) : Prop :=
 100000 * #(b.filter fun x => C.compose x c ≠ C.compose x d) < m
private def bt {n : ℕ} (m : ℕ) (b : Fs (Fin n)) (C : At n)
 (c d : Fin n) : Prop :=
 100000 * #(b.filter fun w => C.compose c w ≠ C.compose d w) < m
private def jE {n : ℕ} (m : ℕ) (b : Fs (Fin n)) (C : At n)
 (c d : Fin n) : Prop :=
 bl m b C c d ∧ bt m b C c d
private noncomputable def cf {n : ℕ} (m : ℕ) (R b : Fs (Fin n)) (C : At n)
 (c : Fin n) : Fs (Fin n) :=
 open scoped Classical in
 R.filter (fun z => jE m b C z c)
private lemma jf {n : ℕ} {m : ℕ} (i : 1 ≤ m) {R : Fs (Fin n)}
 (c : Fs (Fin n)) (C : At n) {b : Fin n} (d : b ∈ R) :
 b ∈ cf m R c C b := by
 classical
 unfold cf
 refine ae.2 ⟨d, ?_, ?_⟩
 all_goals simp only [bl, bt, ne_eq, not_true_eq_false, Finset.filter_false, bx, dH]; exact i
private noncomputable def cB {n : ℕ} (b : Fs (Fin n)) (f : Fin n → Op (Fin n)) :
 Op (Fin n) :=
 if h : b.Nonempty then
  Classical.choose ((b.image f).exists_max_image
   (fun v => #(b.filter fun z => f z = v)) (h.image f))
 else none
private lemma gz {n : ℕ} (b : Fs (Fin n))
 (f : Fin n → Op (Fin n)) (v : Op (Fin n)) :
 #(b.filter fun z => f z = v) ≤ #(b.filter fun z => f z = cB b f) := by
 by_cases h : b.Nonempty
 · by_cases i : v ∈ b.image f
   · have c := (cS ((b.image f).exists_max_image
      (fun u => #(b.filter fun z => f z = u)) (h.image f))).2 v i
     simpa [cB, dif_pos h] using c
   · have h0 : #(b.filter fun z => f z = v) = 0 := by
      rw [f1, Finset.filter_eq_empty_iff]; intro z j d; exact i (aN.2 ⟨z, j, d⟩)
     omega
 · rw [bJ.1 h]; simp
private lemma fu {n : ℕ} (b : Fs (Fin n))
 (f : Fin n → Op (Fin n)) {v : Op (Fin n)} (i : v ≠ cB b f) :
 2 * #(b.filter fun z => f z = v) ≤ #b := by
 have hle := gz b f v
 have d : Disjoint (b.filter fun z => f z = v) (b.filter fun z => f z = cB b f) :=
  co.2 (fun z h1 j => i ((mF h1).2.symm.trans (mF j).2))
 have c : #(b.filter (fun z => f z = v) ∪ b.filter fun z => f z = cB b f) ≤ #b :=
  ai (cy (aB _ _) (aB _ _))
 rw [ej d] at c; omega
private lemma gV {n : ℕ} {b : Fs (Fin n)} (h : b.Nonempty)
 (f : Fin n → Op (Fin n)) :
 cB b f ∈ b.image f := by
 simp only [cB, a0 h]
 exact (cS ((b.image f).exists_max_image (fun u => #(b.filter fun z => f z = u)) (h.image f))).1
private noncomputable def aA {n : ℕ} (b : Fs (Fin n)) (C : At n)
 (x : Fin n) : Op (Fin n) :=
 cB b (fun z => C.compose x z)
private noncomputable def bu {n : ℕ} (b : Fs (Fin n)) (C : At n)
 (w : Fin n) : Op (Fin n) :=
 cB b (fun z => C.compose z w)
private lemma fd {n : ℕ} {m : ℕ} {c b : Fs (Fin n)}
 (v : b.Nonempty) {C : At n} {d : Fin n}
 (k : ∀ j ∈ b, bl m c C j d) {z : Fin n} (M : bl m c C z d) :
 100000 * #(c.filter fun x => C.compose x z ≠ aA b C x) ≤ 3 * m := by
 let i := c.filter fun x => aA b C x ≠ C.compose x d
 have y : #i * #b ≤ 2 * ∑ j ∈ b, #(c.filter fun x => C.compose x j ≠ C.compose x d) := by
  have h1 : ∀ x ∈ i, #b ≤ 2 * #(b.filter fun j => C.compose x j ≠ C.compose x d) := by
   intro x G; have l : C.compose x d ≠ aA b C x := (mF G).2.symm
   have L := fu b (fun j => C.compose x j) l
   have w := dV (s := b) (p := fun j => C.compose x j = C.compose x d)
   change #(b.filter fun j => C.compose x j = C.compose x d) +
    #(b.filter fun j => C.compose x j ≠ C.compose x d) = #b at w
   omega
  have I : #i * #b ≤ 2 * ∑ x ∈ i, #(b.filter fun j => C.compose x j ≠ C.compose x d) := by
   rw [df]
   calc #i * #b = ∑ _x ∈ i, #b := by simp
    _ ≤ _ := aY h1
  have F : ∑ x ∈ i, #(b.filter fun j => C.compose x j ≠ C.compose x d) ≤
   ∑ j ∈ b, #(c.filter fun x => C.compose x j ≠ C.compose x d) := by
   calc ∑ x ∈ i, #(b.filter fun j => C.compose x j ≠ C.compose x d)
        ≤ ∑ x ∈ c, #(b.filter fun j => C.compose x j ≠ C.compose x d) := fz (aB _ _)
    _ = ∑ j ∈ b, #(c.filter fun x => C.compose x j ≠ C.compose x d) := by
      simp only [c9]
      exact et
  omega
 have B : 100000 * #i ≤ 2 * m := by
  have o : 100000 * ∑ j ∈ b, #(c.filter fun x => C.compose x j ≠ C.compose x d) ≤ #b * m := by
   rw [df]
   calc _ ≤ ∑ _z' ∈ b, m := aY (fun j J => dU (k j J))
    _ = #b * m := by simp
  have K : 0 < #b := bq.2 v; have : (100000 * #i) * #b ≤ (2 * m) * #b := by
   calc (100000 * #i) * #b = 100000 * (#i * #b) := by ring
    _ ≤ 2 * (100000 * ∑ j ∈ b,
      #(c.filter fun x => C.compose x j ≠ C.compose x d)) := by omega
    _ ≤ 2 * (#b * m) := ba 2 o
    _ = (2 * m) * #b := by ring
  exact Nat.le_of_mul_le_mul_right this K
 have q : c.filter (fun x => C.compose x z ≠ aA b C x) ⊆
  c.filter (fun x => C.compose x z ≠ C.compose x d) ∪ i := by
  intro x G; rcases mF G with ⟨hxI, l⟩; by_cases h1 : C.compose x z = C.compose x d
  · exact ad.2 (oR (ae.2 ⟨hxI, fun L => l (h1.trans L.symm)⟩))
  · exact ad.2 (oL (ae.2 ⟨hxI, h1⟩))
 have cD := aa (ai q) (aw _ _); unfold bl at M; omega
private lemma jb {n : ℕ} {m : ℕ} {b c : Fs (Fin n)}
 (j : c.Nonempty) {C : At n} {d : Fin n}
 (i : ∀ z' ∈ c, bt m b C z' d) {z : Fin n} (k : bt m b C z d) :
 100000 * #(b.filter fun w => C.compose z w ≠ bu c C w) ≤ 3 * m := by
 exact fd (C := aZ C) j i k
private def bV {n : ℕ} (m : ℕ) (b : Fs (Fin n)) (C : At n) :
 Fs (Fin n) :=
 b.filter (fun y => m ≤ 200000 * #(b.filter fun x => C.compose x y = some y) ∨
  m ≤ 2 * #(b.filter fun x => C.compose x y = some x))
private def bU {n : ℕ} (m : ℕ) (b : Fs (Fin n)) (C : At n) :
 Fs (Fin n) :=
 b.filter (fun w => m ≤ 200000 * #(b.filter fun y => C.compose w y = some w) ∨
  m ≤ 2 * #(b.filter fun y => C.compose w y = some y))
private lemma gG {n : ℕ} {m : ℕ} (hm : aG m)
 {R b : Fs (Fin n)} (b6 : #R ≤ m) (aS : #b ≤ m) (M : 1 ≤ #b)
 (C : At n) {q0 : ℕ} (c1 : 800000 * log m ≤ q0) :
 ∃ T : Fin q0 → Fin n, (∀ i, T i ∈ b) ∧ ∀ y ∈ b \ bV m b C, ∀ v ∈ R, ∀ q ∈ R, ¬ bl m b C v q →
   ∃ i : Fin q0, C.compose (T i) y ≠ some y ∧ C.compose (T i) v ≠ C.compose (T i) q := by
 classical
 let U := b \ bV m b C; let c := (U ×ˢ (R ×ˢ R)).filter (fun t => ¬ bl m b C t.2.1 t.2.2)
 let j : Fs (Fin q0 → Fin n) := pF (fun _ => b)
 let o : Fin n × (Fin n × Fin n) → Fs (Fin q0 → Fin n) := fun t => pF (fun _ =>
   b.filter (fun x => ¬ (C.compose x t.1 ≠ some t.1 ∧ C.compose x t.2.1 ≠ C.compose x t.2.2)))
 have l : ∀ t ∈ c, (#(o t) : ℝ) ≤ (#j : ℝ) / m ^ 4 := by
  intro t ht; rcases mF ht with ⟨htp, hnotc⟩; have b4 : t.1 ∈ U := (mP htp).1
  have G : 200000 * #(b.filter fun x => C.compose x t.1 = some t.1) < m := a8 (fun h => (mS b4).2
    (ae.2 ⟨(mS b4).1, oL h⟩))
  have V : m ≤ 100000 * #(b.filter fun x => C.compose x t.2.1 ≠ C.compose x t.2.2) := cX hnotc
  let k := b.filter fun x => C.compose x t.1 ≠ some t.1 ∧ C.compose x t.2.1 ≠ C.compose x t.2.2
  have z : m ≤ 200000 * #k := by
   have uS : b.filter (fun x => C.compose x t.2.1 ≠ C.compose x t.2.2) ⊆
    k ∪ b.filter (fun x => C.compose x t.1 = some t.1) := by
    intro x hx; rcases mF hx with ⟨hxI, L⟩; by_cases b1 : C.compose x t.1 = some t.1
    · exact ad.2 (oR (ae.2 ⟨hxI, b1⟩))
    · exact ad.2 (oL (ae.2 ⟨hxI, b1, L⟩))
   have := aa (ai uS) (aw _ _); omega
  let d := b.filter (fun x => ¬ (C.compose x t.1 ≠ some t.1 ∧
   C.compose x t.2.1 ≠ C.compose x t.2.2))
  have b3 : #k + #d = #b := dV _; have B : (#d : ℝ) / #b ≤ exp (-(1 / 200000)) := by
   have h1 : (#d : ℝ) / #b ≤ 1 - 1 / 200000 := by
    have J : (0 : ℝ) < #b := by positivity
    rw [aI J]; have hg : (#b : ℝ) ≤ 200000 * (#k : ℝ) := by exact_mod_cast aa aS z
    have ha : (#k : ℝ) + #d = #b := by exact_mod_cast b3
    linarith
   exact aa h1 (by linarith [cI (-(1 / 200000))])
  have b2 : ((#d : ℝ) / #b) ^ q0 ≤ (1 : ℝ) / m ^ 4 := by
   calc ((#d : ℝ) / #b) ^ q0
        ≤ exp (-(1 / 200000)) ^ q0 := bo (by positivity) B q0
    _ = exp (-(q0 : ℝ) / 200000) := by rw [← bO]; congr 1; ring
    _ ≤ exp (-4 * log m) := cG.2 (by linarith)
    _ = (1 : ℝ) / m ^ 4 := by
      have F := aV m hm
      rw [show -4 * log m = -(((4 : ℕ) : ℝ) * log m) by norm_num, exp_neg, bO, exp_log F, one_div]
  have c3 : #(o t) = #d ^ q0 := by simp [o, d]
  have K : #j = #b ^ q0 := by simp [j]
  rw [c3, K, ce, ce]; have ab : (0 : ℝ) < #b := by exact_mod_cast (show 0 < #b by omega)
  have J : 0 < (#b : ℝ) ^ q0 := ao ab q0; have W : 0 < (m : ℝ) ^ 4 := ao (aV m hm) 4
  rw [div_pow, br J W, one_mul] at b2; rw [aK W]; linarith
 have Y : (#(c.biUnion o) : ℝ) < (#j : ℝ) := by
  have c2 : (#c : ℝ) ≤ m ^ 3 := by
   have : #c ≤ m ^ 3 := by
    calc #c ≤ #(U ×ˢ (R ×ˢ R)) := cw _ _
     _ = #U * (#R * #R) := by simp [Finset.card_product]
     _ ≤ m * (m * m) := cA
       (aa (ai ag) aS)
       (cA b6 b6)
     _ = m ^ 3 := by ring
   exact_mod_cast this
  have I : (1 : ℝ) < m := by have := be hm; exact_mod_cast (show 1 < m by omega)
  have w : (0 : ℝ) < #j := by
   have : 0 < #j := by rw [ci]; simp only [bF, bG, cc]; exact Nat.pow_pos M
   exact_mod_cast this
  calc (#(c.biUnion o) : ℝ)
       ≤ ∑ t ∈ c, (#(o t) : ℝ) := by exact_mod_cast cv
   _ ≤ ∑ _t ∈ c, (#j : ℝ) / m ^ 4 := aY l
   _ = (#c : ℝ) * ((#j : ℝ) / m ^ 4) := by simp
   _ ≤ (m : ℝ) ^ 3 * ((#j : ℝ) / m ^ 4) := am c2 (by positivity)
   _ = (#j : ℝ) / m := by field_simp
   _ < (#j : ℝ) := div_lt_self w I
 have L : (j \ c.biUnion o).Nonempty := by
  refine Finset.nonempty_of_ne_empty (fun X => ?_)
  have hle := ai (gn.1 X); exact not_le_of_gt Y (by exact_mod_cast hle)
 obtain ⟨T, b7⟩ := L; rcases mS b7 with ⟨hmem, hnotbad⟩
 refine ⟨T, fun i => bD.1 hmem i, fun y hy v O q N cR => ?_⟩
 by_contra b5
 refine hnotbad (bA.2 ⟨(y, (v, q)), ae.2 ⟨ay.2 ⟨hy, ay.2 ⟨O, N⟩⟩, cR⟩, bD.2 (fun i => ae.2
   ⟨bD.1 hmem i, fun h => b5 ⟨i, h⟩⟩)⟩)
private lemma iS {n : ℕ} {m : ℕ} (q : aG m)
 {R b : Fs (Fin n)} (l : #R ≤ m) (o : #b ≤ m) (k : 1 ≤ #b)
 (C : At n) {q0 : ℕ} (j : 800000 * log m ≤ q0) :
 ∃ sR : Fin q0 → Fin n, (∀ i, sR i ∈ b) ∧ ∀ w ∈ b \ bU m b C, ∀ c ∈ R, ∀ d ∈ R, ¬ bt m b C c d →
   ∃ i : Fin q0, C.compose w (sR i) ≠ some w ∧ C.compose c (sR i) ≠ C.compose d (sR i) := by
 exact gG q l o k (aZ C) j
private lemma jg {α k i : Type*} [DE i]
 (S : Fs α) (P : Fs k) (c : α → k → i) (b : k → Fs i) (B : ℕ)
 (j : ∀ a ∈ S, ∀ p ∈ P, c a p ∈ b p)
 (d : ∀ l : ∀ _ : P, i, #(S.filter fun a => (fun p : P => c a p.1) = l) ≤ B) :
 #S ≤ (∏ p ∈ P, #(b p)) * B := by
 classical
 let o : Fs (∀ _ : P, i) := pF (fun p : P => b p.1)
 have h := bS S o (fun a (p : P) => c a p.1) B (fun a q => bD.2 (fun p => j a q p.1 p.2))
  (fun l _ => d l)
 rw [ci, gN, P.prod_attach (fun p => #(b p))] at h; exact h
private lemma iT {α w v : Type*} [DE v]
 (S : Fs α) (P : Fs w) (c : α → w → v) (b : w → Fs v) (K B : ℕ)
 (o : ∀ a ∈ S, ∀ p ∈ P, c a p ∈ b p)
 (cD : ∀ p ∈ P, #(b p) ≤ K)
 (i : ∀ d ∈ S, #(S.filter fun a => ∀ p ∈ P, c a p = c d p) ≤ B) :
 #S ≤ K ^ #P * B := by
 classical
 have h1 := jg S P c b B o (fun I => by
  let F := S.filter (fun a => (fun p : P => c a p.1) = I); by_cases l : F.Nonempty
  · obtain ⟨d, k⟩ := l; rcases mF k with ⟨j, x⟩
    refine aa (ai (fun a z => ?_)) (i d j)
    rcases mF z with ⟨haS, q⟩; exact ae.2 ⟨haS, fun p y => aX (q.trans x.symm) ⟨p, y⟩⟩
  · change #F ≤ B; rw [bJ.1 l]; simp)
 have G : (∏ p ∈ P, #(b p)) ≤ K ^ #P := by
  calc (∏ p ∈ P, #(b p)) ≤ ∏ _p ∈ P, K := ch cD
   _ = K ^ #P := by simp
 exact aa h1 (bK B G)
private lemma iu {α z F : Type*} [DE F]
 (S : Fs α) (P : Fs z) (b : α → z → F) (g : z → F)
 (c : z → Fs F) (K e B : ℕ)
 (y : ∀ a ∈ S, ∀ p ∈ P, b a p ≠ g p → b a p ∈ c p)
 (cD : ∀ p ∈ P, #(c p) ≤ K)
 (w : ∀ a ∈ S, #(P.filter fun p => b a p ≠ g p) = e)
 (i : ∀ d ∈ S, #(S.filter fun a => ∀ p ∈ P, b a p = b d p) ≤ B) :
 #S ≤ choose #P e * K ^ e * B := by
 classical
 have h := bS S (P.powersetCard e) (fun a => P.filter fun p => b a p ≠ g p) (K ^ e * B)
  (fun a x => cb.2 ⟨aB _ P, w a x⟩)
  (fun D J => by
   have I : #D = e := (cb.1 J).2; have uS : D ⊆ P := (cb.1 J).1
   let M := S.filter fun a => P.filter (fun p => b a p ≠ g p) = D
   have L := iT M D b c K B
    (fun a x p l => by
     rcases mF x with ⟨haS, hDa⟩; have G : p ∈ P.filter (fun p => b a p ≠ g p) := hDa ▸ l
     exact y a haS p (uS l) (mF G).2)
    (fun p l => cD p (uS l))
    (fun d q => by
     rcases mF q with ⟨k, j⟩
     refine aa (ai (fun a x => ?_)) (i d k)
     rcases mF x with ⟨haS, hag⟩; rcases mF haS with ⟨haS', hDa⟩
     refine ae.2 ⟨haS', fun p l => ?_⟩
     by_cases o : p ∈ D
     · exact hag p o
     · have h1 : b a p = g p := by by_contra v; exact o (hDa ▸ ae.2 ⟨l, v⟩)
       have N : b d p = g p := by by_contra v; exact o (j ▸ ae.2 ⟨l, v⟩)
       exact h1.trans N.symm)
   rwa [I] at L)
 rwa [eH, ← bd] at h
private lemma gr {α y x : Type*} [DE x]
 (S : Fs α) (P : Fs y) (b : α → y → x) (g : y → x)
 (i : y → Fs x) (K E : ℕ) (B : ℝ) (G : 0 ≤ B)
 (w : ∀ a ∈ S, ∀ p ∈ P, b a p ≠ g p → b a p ∈ i p)
 (cD : ∀ p ∈ P, #(i p) ≤ K)
 (l : ∀ a ∈ S, #(P.filter fun p => b a p ≠ g p) ≤ E)
 (j : ∀ c ∈ S, ((#(S.filter fun a => ∀ p ∈ P, b a p = b c p) : ℝ)) ≤ B) :
 (#S : ℝ) ≤ (∑ e ∈ range (E + 1), (choose #P e : ℝ) * K ^ e) * B := by
 classical
 have o : #S ≤ ∑ e ∈ range (E + 1),
  #(S.filter fun a => #(P.filter fun p => b a p ≠ g p) = e) := by
  have F : (range (E + 1)).biUnion
   (fun e => S.filter (fun a => #(P.filter fun p => b a p ≠ g p) = e)) = S := by
   ext a; simp only [bA, cV, ae]
   exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨_, eP (l a h), h, rfl⟩⟩
  calc #S = #((range (E + 1)).biUnion _) := by rw [F]
   _ ≤ _ := cv
 have k : (#S : ℝ) ≤ ∑ e ∈ range (E + 1),
  ((#(S.filter fun a => #(P.filter fun p => b a p ≠ g p) = e) : ℝ)) := by
  exact_mod_cast o
 rw [Finset.sum_mul]
 refine aa k (aY (fun e _ => ?_))
 let z := S.filter (fun a => #(P.filter fun p => b a p ≠ g p) = e); by_cases I : (1 : ℝ) ≤ B
 · have J := iu z P b g i K e (floor B)
    (fun a q => w a (mF q).1) cD
    (fun a q => (mF q).2)
    (fun c d => Nat.le_floor (aa (aU.2 (ai (fun a q => ae.2 ⟨(mF (mF q).1).1,
      (mF q).2⟩))) (j c (mF d).1)))
   calc (#z : ℝ) ≤ ((choose #P e : ℝ) * K ^ e) * (floor B : ℝ) := by
         exact_mod_cast J
    _ ≤ ((choose #P e : ℝ) * K ^ e) * B := ak (gk G) (by positivity)
 · by_cases v : z.Nonempty
   · obtain ⟨c, d⟩ := v
     have h1 : (1 : ℝ) ≤ (#(S.filter fun a => ∀ p ∈ P, b a p = b c p) : ℝ) := by
      exact_mod_cast bq.2 ⟨c, ae.2 ⟨(mF d).1, fun _ _ => rfl⟩⟩
     linarith [j c (mF d).1]
   · change (#z : ℝ) ≤ _; rw [bJ.1 v, bx, bs]; exact al (by positivity) G
private lemma cu {α j : Type*} [DE j]
 (S : Fs α) (T : Fs j) (f : α → j) (B : ℝ) (_hB : 0 ≤ B)
 (d : ∀ a ∈ S, f a ∈ T)
 (c : ∀ b ∈ T, ((#(S.filter fun a => f a = b) : ℝ)) ≤ B) :
 (#S : ℝ) ≤ (#T : ℝ) * B := by
 classical
 have h : #S = ∑ b ∈ T, #(S.filter fun a => f a = b) := by
  rw [← dy]
  · congr 1; ext a; constructor
    · intro i; exact bA.2 ⟨f a, d a i, ae.2 ⟨i, rfl⟩⟩
    · intro i; rcases bA.1 i with ⟨_, _, h'⟩; exact (mF h').1
  · intro o _ l _ k; exact co.2 (fun a h1 q => k ((mF h1).2.symm.trans (mF q).2))
 calc (#S : ℝ) = ∑ b ∈ T, ((#(S.filter fun a => f a = b) : ℝ)) := by exact_mod_cast h
  _ ≤ ∑ _b ∈ T, B := aY c
  _ = (#T : ℝ) * B := by simp
private lemma dX {α x w : Type*} [DE w]
 (S : Fs α) (P : Fs x) (c : α → x → w) (b : x → Fs w) (K : ℕ)
 (B : ℝ) (G : 0 ≤ B)
 (l : ∀ a ∈ S, ∀ p ∈ P, c a p ∈ b p)
 (cD : ∀ p ∈ P, #(b p) ≤ K)
 (i : ∀ d ∈ S, ((#(S.filter fun a => ∀ p ∈ P, c a p = c d p) : ℝ)) ≤ B) :
 (#S : ℝ) ≤ (K : ℝ) ^ #P * B := by
 classical
 let v : Fs (∀ _ : P, w) := pF (fun p : P => b p.1)
 have h1 := cu S v (fun a (p : P) => c a p.1) B G (fun a y => bD.2 (fun p => l a y p.1 p.2))
  (fun L _ => by
   let F := S.filter (fun a => (fun p : P => c a p.1) = L); by_cases q : F.Nonempty
   · obtain ⟨d, k⟩ := q; rcases mF k with ⟨j, z⟩
     refine aa (aU.2 (ai (fun a y => ?_))) (i d j)
     rcases mF y with ⟨haS, o⟩; exact ae.2 ⟨haS, fun p I => aX (o.trans z.symm) ⟨p, I⟩⟩
   · change (#F : ℝ) ≤ B
     rw [bJ.1 q, bx, bs]; exact G)
 have J : #v ≤ K ^ #P := by
  rw [ci, gN, P.prod_attach (fun p => #(b p))]
  calc (∏ p ∈ P, #(b p)) ≤ ∏ _p ∈ P, K := ch cD
   _ = K ^ #P := by simp
 exact aa h1 (am (by exact_mod_cast J) G)
private lemma i2 {α i k β : Type*}
 [DE β]
 (S : Fs α) (X : Fs i) (Y : Fs k) (d : α → i × k → β)
 (j I : i × k → β) (w : i × k → Fs β) (K c : ℕ) (B : ℝ) (hB : 0 ≤ B)
 (hK : 1 ≤ K) (b1 : ∀ a ∈ S, ∀ x ∈ X, ∀ y ∈ Y, d a (x, y) ∈ w (x, y))
 (cD : ∀ x ∈ X, ∀ y ∈ Y, #(w (x, y)) ≤ K)
 (b3 : ∀ a ∈ S, ∀ y ∈ Y, c ≤ #(X.filter fun x => d a (x, y) = j (x, y)) ∨
  c ≤ #(X.filter fun x => d a (x, y) = I (x, y)))
 (z : ∀ l ∈ S, ((#(S.filter fun a => ∀ p ∈ X ×ˢ Y, d a p = d l p) : ℝ)) ≤ B) :
 (#S : ℝ) ≤ ((2 : ℝ) ^ (#X + 1) * (K : ℝ) ^ (#X - c)) ^ #Y * B := by
 classical
 induction Y using d6 generalizing S with
 | empty =>
  by_cases M : S.Nonempty
  · obtain ⟨l, b7⟩ := M; have uS : S ⊆ S.filter (fun a => ∀ p ∈ X ×ˢ (∅ : Fs k), d a p = d l p) :=
     fun a U => ae.2 ⟨U, fun _ hp => by simp at hp⟩
    simpa using aa (aU.2 (ai uS)) (z l b7)
  · rw [bJ.1 M, bx, bs]; positivity
 | cons y Y hy ih =>
  let fx (b : Bool) := if b then j else I
  let q (a : α) : Bool := if c ≤ #(X.filter fun x => d a (x, y) = j (x, y)) then true else false
  let dp (a : α) : Bool × Fs i := (q a, X.filter (fun x => d a (x, y) = fx (q a) (x, y)))
  have b5 := cu S (univ ×ˢ X.powerset) dp ((K : ℝ) ^ (#X - c) *
    (((2 : ℝ) ^ (#X + 1) * (K : ℝ) ^ (#X - c)) ^ #Y * B))
   (by positivity)
   (fun a _ => ay.2 ⟨bL _, a6.2 (aB _ _)⟩)
   (fun ⟨G, F⟩ eM => by
    have fX : F ∈ X.powerset := (mP eM).2; let SF := S.filter fun a => dp a = (G, F)
    by_cases M : SF.Nonempty
    · obtain ⟨v, b8⟩ := M; have hFc : c ≤ #F := by
       rcases mF b8 with ⟨W, hta⟩; have hb1 : q v = G := (Prod.mk.inj hta).1
       have d1 : X.filter (fun x => d v (x, y) = fx (q v) (x, y)) = F := (Prod.mk.inj hta).2
       rw [← d1]; by_cases ab : c ≤ #(X.filter fun x => d v (x, y) = j (x, y))
       · simpa [q, if_pos ab, fx] using ab
       · simpa [q, if_neg ab, fx] using
          (b3 v W y (dv y Y)).resolve_left ab
      have c1 : #(X \ F) ≤ #X - c := by rw [aO (a6.1 fX)]; omega
      have c6 := dX SF (X \ F) (fun a x => d a (x, y)) (fun x => w (x, y)) K
       (((2 : ℝ) ^ (#X + 1) * (K : ℝ) ^ (#X - c)) ^ #Y * B) (by positivity)
       (fun a U x hx => b1 a (mF U).1 x (ag hx) y (dv y Y))
       (fun x hx => cD x (ag hx) y (dv y Y))
       (fun l _ => by
        let e2 := SF.filter fun a => ∀ x ∈ X \ F, d a (x, y) = d l (x, y)
        refine ih e2 (fun a U x hx y' N => b1 a (mF (mF U).1).1 x hx y' (eT.2 (oR N)))
         (fun x hx y' N => cD x hx y' (eT.2 (oR N)))
         (fun a U y' N => b3 a (mF (mF U).1).1 y' (eT.2 (oR N)))
         (fun o J => by
          have aS : o ∈ S := (mF (mF J).1).1
          refine aa (aU.2 (ai (fun a U => ?_)))
           (z o aS)
          rcases mF U with ⟨haSF', hagY⟩; rcases mF haSF' with ⟨haSF, hagX⟩
          rcases mF J with ⟨L, T⟩
          refine ae.2 ⟨(mF haSF).1, fun ⟨O, V⟩ hp => ?_⟩
          rcases mP hp with ⟨hpx, hpy⟩; rcases eT.1 hpy with rfl | c3
          · by_cases b6 : O ∈ F
            · have c2 := Prod.mk.inj (mF haSF).2; have cR := Prod.mk.inj (mF L).2
              have fB : O ∈ X.filter (fun x => d a (x, V) = fx (q a) (x, V)) := c2.2.symm ▸ b6
              have fY : O ∈ X.filter (fun x => d o (x, V) = fx (q o) (x, V)) := cR.2.symm ▸ b6
              have h1 : d a (O, V) = fx G (O, V) := c2.1 ▸ (mF fB).2
              have h2 : d o (O, V) = fx G (O, V) := cR.1 ▸ (mF fY).2; exact h1.trans h2.symm
            · have c4 : O ∈ X \ F := az.2 ⟨hpx, b6⟩; exact (hagX O c4).trans (T O c4).symm
          · exact hagY (O, V) (ay.2 ⟨hpx, c3⟩)))
      have dQ : (1 : ℝ) ≤ K := by exact_mod_cast hK
      exact aa c6 (am (dA dQ c1) (by positivity))
    · change (#SF : ℝ) ≤ _; rw [bJ.1 M, bx, bs]
      positivity)
  have fQ : (#(univ ×ˢ X.powerset : Fs (Bool × Fs i)) : ℝ) = (2 : ℝ) ^ (#X + 1) := by
   rw [aP, bG, Fintype.card_bool, dx, eZ]
   push_cast; rfl
  rw [fQ] at b5; rw [Finset.card_cons hy, eZ]; linarith
private lemma iU {N K E : ℕ} (hK : 2 ≤ K)
 (w : 1 ≤ E) (j : E ≤ N) :
 log (∑ e ∈ range (E + 1), (choose N e : ℝ) * K ^ e) ≤ log ↑(E + 1) +
   (E : ℝ) * (1 + log ((N : ℝ) / E) + log K) := by
 have q : E ≤ N * K := aa j (d0 N (by omega))
 have i : (∑ e ∈ range (E + 1), (choose N e : ℝ) * K ^ e) ≤
  (↑(E + 1) : ℝ) * ((N : ℝ) * K * exp 1 / (E : ℝ)) ^ E := by
  calc _ ≤ ∑ _e ∈ range (E + 1), ((N : ℝ) * K * exp 1 / (E : ℝ)) ^ E :=
        aY (fun e v => f5 N K e E (fj.1 (cV.1 v)) w q)
   _ = _ := by simp
 have b : (0 : ℝ) < ∑ e ∈ range (E + 1), (choose N e : ℝ) * K ^ e := by
  refine Finset.sum_pos' (fun e _ => by positivity) ⟨0, cV.2 (bN E), ?_⟩
  simp
 have l : (0 : ℝ) < N := by exact_mod_cast bC (by omega : 0 < E) j
 have o : (0 : ℝ) < E := by positivity
 have c : (0 : ℝ) < K := by positivity
 have d := aH b i; rw [ax (by positivity) (by positivity), aD] at d
 have k : log ((N : ℝ) * K * exp 1 / (E : ℝ)) = 1 + log ((N : ℝ) / E) + log K := by
  have : (N : ℝ) * K * exp 1 / (E : ℝ) = ((N : ℝ) / E) * K * exp 1 := by ring
  rw [this, ax (by positivity) (dt 1), ax (by positivity) c.ne', bv]; ring
 rwa [k] at d
private lemma gH {N K e E : ℕ} (hK : 2 ≤ K) (k : e ≤ E)
 (o : 1 ≤ E) (b : E ≤ N) :
 log ((choose N e : ℝ) * K ^ e) ≤ (E : ℝ) * (1 + log ((N : ℝ) / E) + log K) := by
 by_cases l : choose N e = 0
 · simp only [l, bs, eA, log_zero]
   have i : 1 ≤ (N : ℝ) / E := (one_le_div (by positivity)).2 (by exact_mod_cast b)
   exact al (ah E) (ft (ft ex (bb i)) (bb (by exact_mod_cast (show 1 ≤ K by omega))))
 · have hpos : 0 < (choose N e : ℝ) * K ^ e := ap (a2.2 (g2 l)) (by positivity)
   have j : E ≤ N * K := aa b (d0 N (by omega)); have h1 := aH hpos (f5 N K e E k o j)
   have d : (0 : ℝ) < N := by exact_mod_cast bC (by omega : 0 < E) b
   have c : log ((N : ℝ) * K * exp 1 / (E : ℝ)) = 1 + log ((N : ℝ) / E) + log K := by
    have : (N : ℝ) * K * exp 1 / (E : ℝ) = ((N : ℝ) / E) * K * exp 1 := by ring
    rw [this, ax (by positivity) (dt 1), ax (by positivity) (by positivity), bv]; ring
   rw [aD, c] at h1; exact h1
private lemma fJ {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {C : At n} (b : C ∈ aq E sr tg) :
 aZ C ∈ aq E tg sr := by
 rcases bp.1 b with ⟨hE, hs, ht⟩; exact bp.2 ⟨(jy C).trans hE, ht, hs⟩
private lemma g3 {n : ℕ} (m : ℕ) (R b : Fs (Fin n)) (C : At n)
 (c : Fin n) : cf m R b (aZ C) c = cf m R b C c := by
 classical
 ext z; constructor
 · intro d; unfold cf at d ⊢; rcases mF d with ⟨h, h1, h2⟩; exact ae.2 ⟨h, h2, h1⟩
 · intro d; unfold cf at d ⊢; rcases mF d with ⟨h, h1, h2⟩; exact ae.2 ⟨h, h2, h1⟩
private noncomputable def ju {n : ℕ} (R : Fs (Fin n))
 (b : Fin n → Fs (Fin n)) (c : R.Nonempty) : Fin n :=
 Classical.choose (R.exists_max_image (fun z => #(b z)) c)
private noncomputable def cL {n : ℕ} (m : ℕ) (R b : Fs (Fin n))
 (C : At n) (c : R.Nonempty) : Fin n :=
 ju R (cf m R b C) c
private noncomputable def aM {n : ℕ} (m : ℕ) (R b : Fs (Fin n))
 (C : At n) (c : R.Nonempty) : Fs (Fin n) :=
 cf m R b C (cL m R b C c)
private lemma f9 {n : ℕ} {m : ℕ} (j : 1 ≤ m) {R : Fs (Fin n)}
 (b : Fs (Fin n)) (C : At n) (i : R.Nonempty) :
 cL m R b C i ∈ R ∧ aM m R b C i ⊆ R ∧ 1 ≤ #(aM m R b C i) ∧
  ∀ d ∈ R, #(cf m R b C d) ≤ #(aM m R b C i) := by
 classical
 have c := cS (R.exists_max_image (fun z => #(cf m R b C z)) i)
 exact ⟨c.1, aB _ _, bq.2 ⟨_, jf j b C c.1⟩, c.2⟩
private lemma gW {n : ℕ} (m : ℕ) (R b : Fs (Fin n))
 (C : At n) (c : R.Nonempty) :
 cL m R b (aZ C) c = cL m R b C c := by
 unfold cL; have : cf m R b (aZ C) = cf m R b C :=
  funext (g3 m R b C)
 rw [this]
private lemma g4 {n : ℕ} (m : ℕ) (R b : Fs (Fin n))
 (C : At n) (c : R.Nonempty) :
 aM m R b (aZ C) c = aM m R b C c := by
 unfold aM; rw [gW, g3]
private noncomputable def cK {n : ℕ} (b c : Fs (Fin n)) (C : At n) : ℕ :=
 #((b ×ˢ c).filter fun p => C.compose p.1 p.2 ≠ aA c C p.1)
private noncomputable def dF {n : ℕ} (b c : Fs (Fin n)) (C : At n) : ℕ :=
 #((c ×ˢ b).filter fun p => C.compose p.1 p.2 ≠ bu c C p.2)
private lemma fZ {n : ℕ} (b c : Fs (Fin n)) (C : At n) :
 cK b c (aZ C) = dF b c C := by
 unfold cK dF
 refine Finset.card_bij (fun p _ => (p.2, p.1))
  (fun p d => by
   rcases mF d with ⟨hp1, hp2⟩; rcases mP hp1 with ⟨ha, hb⟩
   exact ae.2 ⟨ay.2 ⟨hb, ha⟩, hp2⟩)
  (fun j _ i _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  (fun p d => by
   rcases mF d with ⟨hp1, hp2⟩; rcases mP hp1 with ⟨ha, hb⟩
   exact ⟨(p.2, p.1), ae.2 ⟨ay.2 ⟨hb, ha⟩, hp2⟩, rfl⟩)
private lemma i3 {n : ℕ} (b c : Fs (Fin n)) (C : At n) :
 dF b c (aZ C) = cK b c C := by
 have h := fZ b c (aZ C); rw [hO] at h; exact h.symm
private lemma ia {n : ℕ} {m : ℕ} {c b : Fs (Fin n)}
 (i : b.Nonempty) {C : At n} {j : Fin n}
 (d : ∀ z' ∈ b, bl m c C z' j) :
 100000 * cK c b C ≤ 3 * m * #b := by
 have k : cK c b C = ∑ z ∈ b, #(c.filter fun x => C.compose x z ≠ aA b C x) := by
  unfold cK; simp only [c9, d7]
  exact et
 rw [k, df]
 calc _ ≤ ∑ _z ∈ b, 3 * m :=
       aY (fun z l => fd i d (d z l))
  _ = 3 * m * #b := by simp [mul_comm]
private lemma jp {n : ℕ} {m : ℕ} {b c : Fs (Fin n)}
 (i : c.Nonempty) {C : At n} {j : Fin n}
 (d : ∀ z' ∈ c, bt m b C z' j) :
 100000 * dF b c C ≤ 3 * m * #c := by
 rw [← fZ]; exact ia (C := aZ C) i d
private def aj {n : ℕ} (sr tg : Fin n → Fin n) (I : Fs (Fin n)) (b : Fin n) :
 Fs (Fin n) :=
 I.filter (fun x => sr x = b ∧ tg x = b)
private lemma ec {n : ℕ} (sr tg : Fin n → Fin n) (I : Fs (Fin n)) (b : Fin n) :
 aj tg sr I b = aj sr tg I b := by
 ext x; simp only [aj, ae, and_comm (a := tg x = b)]
private def af {α : Type*} [DE α] (U : Fs α) : Fs (α × α) :=
 (U ×ˢ U).filter (fun p => p.1 ≠ p.2)
private lemma cl {α : Type*} [DE α] (U : Fs α) :
 #(af U) = #U * (#U - 1) := by
 have c := dV (s := U ×ˢ U) (p := fun p => p.1 = p.2)
 have d : #((U ×ˢ U).filter fun p => p.1 = p.2) = #U := by
  refine Finset.card_bij (fun p _ => p.1) (fun p x => (mP (mF x).1).1) (fun w i v l j => Prod.ext j
    ((mF i).2.symm.trans (j.trans (mF l).2)))
   (fun u o => ⟨(u, u), ae.2 ⟨ay.2 ⟨o, o⟩, rfl⟩, rfl⟩)
 rw [d, aP] at c; have b : #U + #(af U) = #U * #U := c; rcases en #U with q | hpos
 · rw [q, zero_add, dH] at b; rw [q, eA, b]
 · have : #U * #U = #U + #U * (#U - 1) := by
    cases hc : #U with
    | zero => omega
    | succ k => simp [Nat.mul_succ, Nat.add_comm]
   omega
private lemma ip {n : ℕ} (sr tg : Fin n → Fin n)
 (R : Fs (Fin n)) (u : Fin n) :
 #(a1 sr tg R (u, u)) ≤ #R + 2 := by
 dsimp [a1]
 split_ifs
 · have : R ∪ ({u, u} : Fs _) = insert u R := by ext x; simp only [ad, bc, a4]; tauto
   rw [this]; have h1 := aw ((insert u R).image some) {some (sr u)}
   rw [bi _ (bn _), cO] at h1; exact aa h1 (ea (bP u R))
 · simp
private structure Si where
 k : ℕ
 u : ℕ
 v : ℕ
 w : ℕ
 e : ℕ
 f : ℕ
 a : ℕ
 b : ℕ
private def Si.d (b : Si) : ℕ := b.u + b.v + b.w
private def Si.V (m t : ℕ) (c : Si) : Prop := 1 ≤ c.k ∧ c.k + c.d = t ∧
  100000 * c.e ≤ 3 * m * c.k ∧
  100000 * c.f ≤ 3 * m * c.k ∧
  c.a ≤ m ∧ c.b ≤ m
private noncomputable def bg {n : ℕ} (m : ℕ) (R c : Fs (Fin n))
 (j : R.Nonempty) (C : At n) : Si :=
 open scoped Classical in
 let i := cL m R c C j; let d := aM m R c C j
 { k := #d
   u := #((R \ d).filter fun z => ¬ bl m c C z i ∧ bt m c C z i)
   v := #((R \ d).filter fun z => bl m c C z i ∧ ¬ bt m c C z i)
   w := #((R \ d).filter fun z => ¬ bl m c C z i ∧ ¬ bt m c C z i)
   e := cK c d C
   f := dF c d C
   a := #(bV m c C)
   b := #(bU m c C) }
private lemma jq {n : ℕ} {m : ℕ} (U : 1 ≤ m) {R b : Fs (Fin n)}
 (J : #b ≤ m) (N : R.Nonempty) (C : At n) :
 (bg m R b N C).V m #R := by
 classical
 obtain ⟨_, T, I, _⟩ := f9 U b C N; set i := cL m R b C N; set c := aM m R b C N
 have v : c.Nonempty := bq.1 I
 have B : #(R \ c) = #((R \ c).filter fun z => ¬ bl m b C z i ∧ bt m b C z i) +
  #((R \ c).filter fun z => bl m b C z i ∧ ¬ bt m b C z i) +
  #((R \ c).filter fun z => ¬ bl m b C z i ∧ ¬ bt m b C z i) := by
  let k := (R \ c).filter (fun z => ¬ bl m b C z i ∧ bt m b C z i)
  let j := (R \ c).filter (fun z => bl m b C z i ∧ ¬ bt m b C z i)
  let o := (R \ c).filter (fun z => ¬ bl m b C z i ∧ ¬ bt m b C z i)
  have W : k ∪ j ∪ o = R \ c := by
   ext z; constructor
   · intro F; rcases mU F with y | O
     · rcases mU y with h1 | K
       · exact (mF h1).1
       · exact (mF K).1
     · exact (mF O).1
   · intro F; rcases mS F with ⟨hzR, hzK⟩
     by_cases M : bl m b C z i <;> by_cases q : bt m b C z i
     · exfalso; have w : z ∈ c := by dsimp only [c, aM, i]; unfold cf; exact ae.2 ⟨hzR, M, q⟩
       exact hzK w
     · exact ad.2 (oL (ad.2 (oR (ae.2 ⟨F, M, q⟩))))
     · exact ad.2 (oL (ad.2 (oL (ae.2 ⟨F, M, q⟩))))
     · exact ad.2 (oR (ae.2 ⟨F, M, q⟩))
  have G : Disjoint k j := co.2 (fun z h1 K => (mF h1).2.1 (mF K).2.1)
  have x : Disjoint (k ∪ j) o := co.2 (fun z y O => by
   rcases mU y with h1 | K
   · exact (mF O).2.2 (mF h1).2.2
   · exact (mF O).2.1 (mF K).2.1)
  calc #(R \ c) = #(k ∪ j ∪ o) := by rw [W]
   _ = #k + #j + #o := by rw [ej x, ej G]
 have L : #c + #(R \ c) = #R := by rw [add_comm]; exact dj T
 refine ⟨I, ?_, ?_, ?_, aa (cw _ _) J, aa (cw _ _) J⟩
 · dsimp only [bg, Si.d, i, c] at B L ⊢; omega
 · exact ia v (fun X l => by
    dsimp only [c, aM] at l; unfold cf at l
    exact (mF l).2.1)
 · exact jp v (fun X l => by
    dsimp only [c, aM] at l; unfold cf at l
    exact (mF l).2.2)
private lemma eB (E N a : ℕ) : (0 : ℝ) < ∑ e ∈ range (E + 1), (choose N e : ℝ) * a ^ e :=
 Finset.sum_pos' (fun _ _ => al (ah _) (bz (ah _) _)) ⟨0, cV.2 (bN E), by simp⟩
private noncomputable def eW (m t : ℕ) : Fs Si := open scoped Classical in
 let b := range (m + 1); let c := range (m * m + 1)
 ((b ×ˢ b ×ˢ b ×ˢ b ×ˢ c ×ˢ c ×ˢ b ×ˢ b).map
  ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
   x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩,
   fun _ _ h => by
    injection h with h1 h2 h3 h4 h5 h6 h7 h8
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4
     (Prod.ext h5 (Prod.ext h6 (Prod.ext h7 h8))))))⟩).filter (Si.V m t)
private lemma jr {m t : ℕ} (o : t ≤ m) {c : Si}
 (q : c.V m t) : c ∈ eW m t := by
 classical
 rcases q with ⟨hk1, hsum, heL, heR, haL, haR⟩; have x := hsum; unfold Si.d at x
 have i : c.k ≤ m := by omega
 have j : c.e ≤ m * m := by
  have : 3 * m * c.k ≤ 3 * (m * m) := by rw [bd]; exact ba 3 (ba m i)
  omega
 have l : c.f ≤ m * m := by
  have : 3 * m * c.k ≤ 3 * (m * m) := by rw [bd]; exact ba 3 (ba m i)
  omega
 refine ae.2 ⟨Finset.mem_map.2 ⟨(c.k, c.u, c.v, c.w, c.e, c.f, c.a, c.b), ?_, rfl⟩,
  ⟨hk1, hsum, heL, heR, haL, haR⟩⟩
 simp only [ay, cV]
 omega
private lemma jc (m t : ℕ) : #(eW m t) ≤ (m + 1) ^ 10 := by
 classical
 have b : m * m + 1 ≤ (m + 1) ^ 2 := by ring_nf; omega
 calc #(eW m t)
      ≤ #(range (m + 1)) ^ 6 * #(range (m * m + 1)) ^ 2 := by
        refine aa (cw _ _) ?_
        simp only [Finset.card_map, aP, hH]; ring_nf; exact bh
  _ = (m + 1) ^ 6 * (m * m + 1) ^ 2 := by simp
  _ ≤ (m + 1) ^ 6 * ((m + 1) ^ 2) ^ 2 := ba _ (bw b 2)
  _ = (m + 1) ^ 10 := by ring
private noncomputable def bI (m t u i0 q0 : ℕ) (c : Si) (pS pP : ℕ) (y z : ℝ) : ℝ :=
 let B := u - i0; let q := (c.w + 4) / 5; let i := (m + 199999) / 200000
 let l := if c.a ≤ m / 400000 then i - c.a else 0; let o := 3 * c.v * m / 100000
 let x := 3 * c.u * m / 100000; let b := i0 - pS; let j := b - pP
 (32 : ℝ) ^ t * (↑(m + 1) : ℝ) ^ (2 * c.w + 2 * q0) * (4 : ℝ) ^ m *
  (↑(t + 2) : ℝ) ^ (2 * B * t + (c.u + c.v + 2 * c.w - q) * i0 + (c.d + c.w) * t + j) *
  y * z *
  (∑ e ∈ range (o + 1), (choose (i0 * c.v) e : ℝ) * (↑(t + 2) : ℝ) ^ e) *
  (∑ e ∈ range (x + 1), (choose (c.u * i0) e : ℝ) * (↑(t + 2) : ℝ) ^ e) *
  ((choose (i0 * c.k) c.e : ℝ) * (↑(t + 2) : ℝ) ^ c.e) *
  ((choose (c.k * i0) c.f : ℝ) * (↑(t + 2) : ℝ) ^ c.f) *
  (↑(t + 3) : ℝ) ^ (B * i0 + B ^ 2) *
  ((2 : ℝ) ^ (m + 1) * (↑(t + 3) : ℝ) ^ (i0 - i)) ^ c.a *
  ((2 : ℝ) ^ (m + 1) * (↑(t + 3) : ℝ) ^ (i0 - c.a - l)) ^ (pS - c.a) *
  (↑(t + 3) : ℝ) ^ (i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a)) *
  (↑(t + 3) : ℝ) ^ (b ^ 2 - j ^ 2)
private lemma jk {α : Type*} [DE α] (c SL sQ : Fs α)
 (z : SL ⊆ c) (F : sQ ⊆ c) :
 let d := SL ∪ sQ; let b := #(c \ d);
 #(((c ×ˢ c) \ ((c \ d) ×ˢ (c \ d))) \ (c ×ˢ SL ∪ (sQ \ SL) ×ˢ (c \ SL))) =
  #c ^ 2 - b ^ 2 - #SL * #c - (#d - #SL) * (#c - #SL) := by
 intro d b; have hS : d ⊆ c := cy z F; let w := (c ×ˢ c) \ ((c \ d) ×ˢ (c \ d)); let j := c ×ˢ SL
 let i := (sQ \ SL) ×ˢ (c \ SL); have uS : j ∪ i ⊆ w := by
  intro ⟨x, y⟩ hp; rcases mU hp with h1 | k
  · rcases mP h1 with ⟨hx, hy⟩
    exact az.2 ⟨ay.2 ⟨hx, z hy⟩, fun h => (mS (mP h).2).2 (Finset.mem_union_left _ hy)⟩
  · rcases mP k with ⟨hx, hy⟩
    exact az.2 ⟨ay.2 ⟨F (ag hx), ag hy⟩, fun h => (mS (mP h).1).2
      (Finset.mem_union_right _ (ag hx))⟩
 have q : Disjoint j i := co.2 (fun ⟨x, y⟩ h1 k => (mS (mP k).2).2 (mP h1).2)
 have v : #w = #c ^ 2 - b ^ 2 := by rw [aO (dW ag ag), aP, aP, ← sq, ← sq]
 have l : #j = #SL * #c := by rw [aP, bm]
 have B : sQ \ SL = d \ SL := by
  ext x; simp only [d, az, ad]
  exact ⟨fun ⟨h1, k⟩ => ⟨oR h1, k⟩, fun ⟨h1, k⟩ => ⟨h1.resolve_left k, k⟩⟩
 have o : #i = (#d - #SL) * (#c - #SL) := by rw [aP, B, aO eJ, aO z]
 rw [aO uS, ej q, v, l, o]; omega
private lemma cp {α : Type*} (s t : Fs α) (p q : α → Prop)
 {c : DecidablePred p} {b : DecidablePred q} (h : ∀ x ∈ s, p x → x ∈ t ∧ q x) :
 #(@Finset.filter α p c s) ≤ #(@Finset.filter α q b t) :=
 ai (fun x d => by
  rcases (@ae α p c s x).1 d with ⟨h1, h2⟩
  exact (@ae α q b t x).2 (h x h1 h2))
private lemma gD {n : ℕ} {sr tg : Fin n → Fin n}
 {R : Fs (Fin n)} (Dom : Fs (Fin n × Fin n)) (g : Fin n × Fin n → Op (Fin n))
 (e : ℕ) (c : Fs (At n)) (P b : ℝ) (K : 0 < P) (o : 0 ≤ b)
 (k : ∀ C ∈ c, #(Dom.filter fun p => C.compose p.1 p.2 ≠ g p) = e)
 (y : ∀ C ∈ c, ∀ p ∈ Dom, C.compose p.1 p.2 ∈ a1 sr tg R p)
 (z : ∀ p ∈ Dom, #(a1 sr tg R p) ≤ #R + 2)
 (q : ∀ d ∈ c, open scoped Classical in
  (P * ((choose #Dom e : ℝ) * ↑(#R + 2) ^ e)) *
   ((#(c.filter fun C => ∀ p ∈ Dom, C.compose p.1 p.2 = d.compose p.1 p.2) : ℝ)) ≤
   b) :
 P * (#c : ℝ) ≤ b := by
 classical
 by_cases B : c.Nonempty; swap
 · rw [bJ.1 B, bx, bs, dH]; exact o
 rcases B with ⟨Cr, hCr⟩; have hle : e ≤ #Dom := k Cr hCr ▸ cw _ _
 set x : ℝ := (choose #Dom e : ℝ) * ↑(#R + 2) ^ e
 have F : 0 < x := ap (a2.2 (eu hle)) (by positivity); have l : 0 < P * x := ap K F
 have h := cu c (Dom.powersetCard e) (fun C => Dom.filter fun p => C.compose p.1 p.2 ≠ g p)
  ((↑(#R + 2) : ℝ) ^ e * (b / (P * x)))
  (al (by positivity) (a5 o l.le))
  (fun C I => cb.2 ⟨aB _ _, k C I⟩)
  (fun D O => by
   rcases cb.1 O with ⟨hDsub, hDc⟩
   let M := c.filter fun C => Dom.filter (fun p => C.compose p.1 p.2 ≠ g p) = D
   have L := dX M D (fun C p => C.compose p.1 p.2) (a1 sr tg R) (#R + 2) (b / (P * x)) (a5 o l.le)
    (fun C I p w => y C (mF I).1 p (hDsub w))
    (fun p w => z p (hDsub w))
    (fun d j => (aK l).2 (by
     rw [bm]
     exact aa (ak (aU.2
      (cp _ _ _ _ (fun C G J => by
       refine ⟨(mF G).1, fun p w => ?_⟩
       by_cases v : p ∈ D
       · exact J p v
       · have h1 : C.compose p.1 p.2 = g p := da.1 (fun hn => v ((mF G).2 ▸ ae.2 ⟨w, hn⟩))
         have N : d.compose p.1 p.2 = g p := da.1 (fun hn => v ((mF j).2 ▸ ae.2 ⟨w, hn⟩))
         exact h1.trans N.symm))) l.le)
      (q d (mF j).1)))
   rwa [hDc] at L)
 rw [eH, ← bd] at h; have i : x * (b / (P * x)) = b / P := by field_simp
 rw [bm]; exact (aK K).1 (aa h (cs i))
private noncomputable def ez {n q0 : ℕ} (d : ℕ) (R : Fs (Fin n))
 (c j : Fin q0 → Fin n) (b : At n) (p : Fin n × Fin n) : Fs (Fin n) :=
 open scoped Classical in
 if d = 0 then R
 else R.filter (fun k => (∀ i, b.compose (c i) p.1 ≠ some p.1 →
   b.compose (c i) k = (b.compose (c i) p.1).bind (fun v => b.compose v p.2)) ∧
  (∀ i, b.compose p.2 (j i) ≠ some p.2 →
   b.compose k (j i) = (b.compose p.2 (j i)).bind (fun v => b.compose p.1 v)))
private lemma jA {n q0 : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 (fB : 1 ≤ Eᶜ.card) {R b3 IM : Fs (Fin n)} {j : Fin n} (c3 : R.Nonempty)
 {k₀ d : ℕ} (htd : k₀ + d = #R) (d2 : #b3 = k₀)
 (iJ : IM ⊆ Eᶜ \ R)
 (F G : Fin q0 → Fin n) (c : At n)
 (B : c ∈ aq E sr tg) (Y : ac E c = R)
 (c1 : aM Eᶜ.card R (aj sr tg (Eᶜ \ R) j) c c3 = b3)
 (l : ∀ u ∈ IM, u ∈ aj sr tg (Eᶜ \ R) j ∧ u ∉ bV Eᶜ.card (aj sr tg (Eᶜ \ R) j) c ∧
  u ∉ bU Eᶜ.card (aj sr tg (Eᶜ \ R) j) c)
 (ab : (∀ i, F i ∈ aj sr tg (Eᶜ \ R) j) ∧ (d ≠ 0 →
   ∀ y ∈ aj sr tg (Eᶜ \ R) j \ bV Eᶜ.card (aj sr tg (Eᶜ \ R) j) c, ∀ o ∈ R, ∀ x ∈ R,
     ¬ bl Eᶜ.card (aj sr tg (Eᶜ \ R) j) c o x →
     ∃ i, c.compose (F i) y ≠ some y ∧ c.compose (F i) o ≠ c.compose (F i) x))
 (W : (∀ i, G i ∈ aj sr tg (Eᶜ \ R) j) ∧ (d ≠ 0 →
   ∀ w ∈ aj sr tg (Eᶜ \ R) j \ bU Eᶜ.card (aj sr tg (Eᶜ \ R) j) c, ∀ o ∈ R, ∀ x ∈ R,
     ¬ bt Eᶜ.card (aj sr tg (Eᶜ \ R) j) c o x →
     ∃ i, c.compose w (G i) ≠ some w ∧ c.compose o (G i) ≠ c.compose x (G i)))
 (N : ∀ i, F i ∉ IM) (O : ∀ i, G i ∉ IM) :
 (∀ p ∈ af IM, ez d R F G c p ⊆ R ∧ #(ez d R F G c p) ≤ k₀) ∧
  (∀ C : At n, C ∈ aq E sr tg → ac E C = R →
   (∀ p ∈ ((Eᶜ \ R) ×ˢ R) ∪ (R ×ˢ (Eᶜ \ R)) ∪ ((R \ b3) ×ˢ R) ∪
    (((Eᶜ \ R) ×ˢ (Eᶜ \ R)) \ af IM), C.compose p.1 p.2 = c.compose p.1 p.2) →
   ∀ p ∈ af IM, ∀ z ∈ R, C.compose p.1 p.2 = some z →
    z ∈ ez d R F G c p) := by
 classical
 set m := Eᶜ.card; set I := Eᶜ \ R; set k := aj sr tg I j; constructor
 · intro p hp; unfold ez; by_cases T : d = 0
   · simp only [cn T]; exact ⟨Finset.Subset.refl R, by omega⟩
   · simp only [bX T]; refine ⟨aB _ _, ?_⟩
     rcases mP (mF hp).1 with ⟨hp1, hp2⟩
     have c4 : p.1 ∈ k \ bV m k c := az.2 ⟨(l p.1 hp1).1, (l p.1 hp1).2.1⟩
     have c5 : p.2 ∈ k \ bU m k c := az.2 ⟨(l p.2 hp2).1, (l p.2 hp2).2.2⟩
     set S := R.filter (fun z' => (∀ i, c.compose (F i) p.1 ≠ some p.1 →
       c.compose (F i) z' = (c.compose (F i) p.1).bind (fun v => c.compose v p.2)) ∧
      (∀ i, c.compose p.2 (G i) ≠ some p.2 →
       c.compose z' (G i) = (c.compose p.2 (G i)).bind (fun v => c.compose p.1 v)))
     by_cases aS : S.Nonempty
     · rcases aS with ⟨o, dq⟩; rcases mF dq with ⟨L, b7, b4⟩
       have uS : S ⊆ cf m R k c o := fun x dp => by
        rcases mF dp with ⟨J, cR, b1⟩
        refine ae.2 ⟨J, ?_, ?_⟩
        · by_contra c6
          rcases ab.2 T p.1 c4 x J o L c6 with ⟨i, hne1, hne2⟩
          exact hne2 ((cR i hne1).trans (b7 i hne1).symm)
        · by_contra c6
          rcases W.2 T p.2 c5 x J o L c6 with ⟨i, hne1, hne2⟩
          exact hne2 ((b1 i hne1).trans (b4 i hne1).symm)
       have c2 := (f9 fB k c c3).2.2.2 o L; rw [c1, d2] at c2
       exact aa (cp _ _ _ _ (fun _ ha hb =>
        let h := uS (ae.2 ⟨ha, hb⟩)
        ⟨(mF h).1, (mF h).2⟩)) c2
     · rw [bJ.1 aS, bx]; exact dS _
 · intro C dQ hCR b5 p hp z b8 dP; unfold ez; by_cases T : d = 0
   · simp only [cn T]; exact b8
   · simp only [bX T]
     rcases mP (mF hp).1 with ⟨hp1, hp2⟩; have U := iJ hp1; have X := iJ hp2
     have V : ∀ a ∈ I, ∀ b ∈ I, (a, b) ∉ af IM → C.compose a b = c.compose a b :=
      fun a ha b hb hn => b5 (a, b) (ad.2 (oR (az.2 ⟨ay.2 ⟨ha, hb⟩, hn⟩)))
     refine ae.2 ⟨b8, fun i aS => ?_, fun i aS => ?_⟩
     · have K : F i ∈ I := (mF (ab.1 i)).1
       have h1 : C.compose (F i) p.1 = c.compose (F i) p.1 := V _ K _ U
        (fun h => N i (mP (mF h).1).1)
       have h2 : C.compose (F i) z = c.compose (F i) z := b5 (F i, z) (ad.2 (oL (ad.2 (oL
         (ad.2 (oL (ay.2 ⟨K, b8⟩)))))))
       have ha := (C.associative (F i) p.1 p.2).symm; rw [dP, bB, h2, h1] at ha; rw [ha]
       cases hv0 : c.compose (F i) p.1 with
       | none => rfl
       | some v =>
        simp only [bB]
        have q := bH (p := (F i, p.1)) B Y (ag K) (ag U)
        rw [hv0] at q; dsimp only [a1] at q; split_ifs at q
        · simp only [ad, aN, bc, a4, Option.some.injEq] at q
          rcases q with ⟨u', hu' | (rfl | rfl), rfl⟩ | rfl
          · exact b5 (u', p.2) (ad.2 (oL (ad.2 (oL (ad.2 (oR (ay.2 ⟨hu', X⟩)))))))
          · exact V _ K _ X
             (fun h => N i (mP (mF h).1).1)
          · exact (aS hv0).elim
          · have b2 := bp.1 dQ; have M := bp.1 B
            have he : sr (F i) ∈ E := M.1 ▸ aX M.2.1 (F i) ▸ d9 c (F i)
            rw [dn (b2.1.symm ▸ he), dn (M.1.symm ▸ he), b2.2.1, M.2.1]
        · simp at q
     · have K : G i ∈ I := (mF (W.1 i)).1
       have h1 : C.compose p.2 (G i) = c.compose p.2 (G i) := V _ X _ K
        (fun h => O i (mP (mF h).1).2)
       have h2 : C.compose z (G i) = c.compose z (G i) := b5 (z, G i) (ad.2 (oL (ad.2 (oL
         (ad.2 (oR (ay.2 ⟨b8, K⟩)))))))
       have ha := C.associative p.1 p.2 (G i); rw [dP, bB, h2, h1] at ha; rw [ha]
       cases hv0 : c.compose p.2 (G i) with
       | none => rfl
       | some v =>
        simp only [bB]
        have q := bH (p := (p.2, G i)) B Y (ag X) (ag K)
        rw [hv0] at q; dsimp only [a1] at q; split_ifs at q
        · simp only [ad, aN, bc, a4, Option.some.injEq] at q
          rcases q with ⟨u', hu' | (rfl | rfl), rfl⟩ | rfl
          · exact b5 (p.1, u') (ad.2 (oL (ad.2 (oL (ad.2 (oL (ay.2 ⟨U, hu'⟩)))))))
          · exact (aS hv0).elim
          · exact V _ U _ K
             (fun h => O i (mP (mF h).1).2)
          · have b2 := bp.1 dQ; have M := bp.1 B
            have he : sr p.2 ∈ E := M.1 ▸ aX M.2.1 p.2 ▸ d9 c p.2
            rw [er (b2.1.symm ▸ he), er (M.1.symm ▸ he), b2.2.2, M.2.2]
        · simp at q
private lemma gA {n : ℕ} (i : Fs (At n))
 (X Y : Fs (Fin n)) (d : At n → Fin n × Fin n → Op (Fin n))
 (q v : Fin n × Fin n → Op (Fin n))
 (j : Fin n × Fin n → Fs (Op (Fin n)))
 (m K c a k : ℕ) (P b : ℝ) (hP : 0 < P) (G : 0 ≤ b) (w : 1 ≤ K)
 (W : #X ≤ m) (O : #X = k) (ab : #Y ≤ a)
 (I : ∀ C ∈ i, ∀ x ∈ X, ∀ y ∈ Y, d C (x, y) ∈ j (x, y))
 (L : ∀ x ∈ X, ∀ y ∈ Y, #(j (x, y)) ≤ K)
 (J : ∀ C ∈ i, ∀ y ∈ Y, c ≤ #(X.filter fun x => d C (x, y) = q (x, y)) ∨
   c ≤ #(X.filter fun x => d C (x, y) = v (x, y)))
 (z : ∀ l ∈ i, open scoped Classical in
  (P * (((2 : ℝ) ^ (m + 1) * (K : ℝ) ^ (k - c)) ^ a)) *
   ((#(i.filter fun C => ∀ p ∈ X ×ˢ Y, d C p = d l p) : ℝ)) ≤ b) :
 P * (#i : ℝ) ≤ b := by
 classical
 set F : ℝ := ((2 : ℝ) ^ (m + 1) * (K : ℝ) ^ (k - c)) ^ a
 have T : 0 < F := ao (ap (ao (by norm_num) _) (ao (a2.2 (bC Nat.zero_lt_one w)) _)) _
 have o : 0 < P * F := ap hP T
 have hs := i2 i X Y d q v j K c (b / (P * F))
  (a5 G o.le) w I L J (fun l B => (aK o).2 (by
   rw [bm]
   exact aa (ak (aU.2 (cp _ _ _ _ (fun _ ha hb => ⟨ha, hb⟩))) o.le) (z l B)))
 have N : ((2 : ℝ) ^ (#X + 1) * (K : ℝ) ^ (#X - c)) ^ #Y ≤ F := by
  rw [O]; have U : 1 ≤ (2 : ℝ) ^ (m + 1) * (K : ℝ) ^ (k - c) :=
   one_le_mul_of_one_le_of_one_le (eY (by norm_num)) (eY (by exact_mod_cast w))
  exact aa (bo (by positivity) (am (dA (by norm_num) (ea (O ▸ W))) (by positivity)) _) (dA U ab)
 have M := aa hs (am N (a5 G o.le)); have V : F * (b / (P * F)) = b / P := by field_simp
 rw [bm]; exact (aK hP).1 (aa M (cs V))
private lemma gI {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (hm : aG Eᶜ.card) (R : Fs (Fin n)) (hj : R ⊆ Eᶜ) (aS : R.Nonempty)
 (dp : Fin n) (l2 : 1 ≤ #(aj sr tg (Eᶜ \ R) dp))
 (l : Si) (hv : l.V Eᶜ.card #R)
 (S : Fs (At n))
 (hS : ∀ C ∈ S, C ∈ aq E sr tg ∧ ac E C = R ∧ bg Eᶜ.card R (aj sr tg (Eᶜ \ R) dp) aS C = l)
 (kq kI : ℝ) (ko : 0 ≤ kq) (ku : 0 ≤ kI)
 (mA : ∀ j : Fs (Fin n), j ⊆ R → #j = l.k → ∀ SK : Fs (At n),
  (∀ C ∈ SK, C ∈ S ∧ aM Eᶜ.card R (aj sr tg (Eᶜ \ R) dp) C aS = j) →
  (#(SK.image fun C (x : aj sr tg (Eᶜ \ R) dp) => aA j C x.1) : ℝ) ≤ kq)
 (mx : ∀ j : Fs (Fin n), j ⊆ R → #j = l.k → ∀ SK : Fs (At n),
  (∀ C ∈ SK, C ∈ S ∧ aM Eᶜ.card R (aj sr tg (Eᶜ \ R) dp) C aS = j) →
  (#(SK.image fun C (w : aj sr tg (Eᶜ \ R) dp) => bu j C w.1) : ℝ) ≤ kI)
 (o : ℝ) (mB : 0 < o)
 (mq : ∀ (j SL sQ IM : Fs (Fin n)) (pP : ℕ) (F : Fin n × Fin n → Fs (Fin n)) (sF : Fs (At n)),
  let m := Eᶜ.card; let I := Eᶜ \ R; let c := aj sr tg I dp
  let q0 := if l.d = 0 then 0 else ceil (800000 * log m); let pS := #(SL ∪ sQ)
  sF ⊆ S → sF.Nonempty →
  j ⊆ R → #j = l.k →
  SL ⊆ c → sQ ⊆ c → #SL = l.a → #sQ = l.b →
  IM ⊆ c \ (SL ∪ sQ) →
  pP ≤ 2 * q0 + 2 * l.w →
  pP = #((c \ (SL ∪ sQ)) \ IM) →
  #IM = (#c - pS) - pP →
  (∀ C ∈ sF, aM m R c C aS = j ∧ bV m c C = SL ∧ bU m c C = sQ) →
  (∀ nl ∈ sF, ∀ hU ∈ sF, (∀ p ∈ (I ×ˢ R) ∪ (R ×ˢ I) ∪ ((R \ j) ×ˢ R) ∪ ((I ×ˢ I) \ af IM),
    nl.compose p.1 p.2 = hU.compose p.1 p.2)) →
  (∀ p ∈ af IM, F p ⊆ R ∧ #(F p) ≤ l.k) →
  (∀ C ∈ sF, ∀ p ∈ af IM, ∀ z ∈ R, C.compose p.1 p.2 = some z → z ∈ F p) →
  bI m #R #I #c q0 l pS pP kq kI * (#sF : ℝ) ≤ o) :
 (#S : ℝ) ≤ o := by
 classical
 let A := Eᶜ; let m := #A; let t := #R; let I := A \ R; let u := #I; let c := aj sr tg I dp
 let i0 := #c; let ρ := u - i0; let q0 : ℕ := if l.d = 0 then 0 else ceil (800000 * log m)
 let M : ℕ := (l.w + 4) / 5; let hN : ℕ := (m + 199999) / 200000
 let jM : ℕ := if l.a ≤ m / 400000 then hN - l.a else 0; let kP : ℕ := 3 * l.v * m / 100000
 let kZ : ℕ := 3 * l.u * m / 100000; have nn : 1 ≤ m := aa (by norm_num) (be hm)
 have mz : c ⊆ I := aB _ _; have b2 : c ⊆ A := aa mz ag; have lm : i0 ≤ m := ai b2
 have ng : t ≤ m := ai hj; have ke : #(I \ c) = ρ := aO mz; let c6 (C : At n) :=
  let ih := cL m R c C aS
  (R \ aM m R c C aS).filter (fun z => ¬ bl m c C z ih ∧ bt m c C z ih)
 let dq (C : At n) :=
  let ih := cL m R c C aS
  (R \ aM m R c C aS).filter (fun z => bl m c C z ih ∧ ¬ bt m c C z ih)
 let Y (C : At n) :=
  let ih := cL m R c C aS
  (R \ aM m R c C aS).filter (fun z => ¬ bl m c C z ih ∧ ¬ bt m c C z ih)
 have h6 : ∀ C ∈ S, ∃ W ⊆ Y C, #W = M ∧
  ∀ z ∈ W, ∃ ab : Fin n × Fin n, ab.1 ∈ A \ W ∧ ab.2 ∈ A \ W ∧ C.compose ab.1 ab.2 = some z := by
  intro C N; rcases hS C N with ⟨_, hRC, hidx⟩; have he : Y C ⊆ ac E C := hRC.symm ▸ aa (aB _ _) ag
  have ma : #(Y C) = l.w := aJ Si.w hidx
  have hw : ∀ z, z ∈ Y C → ∃ ab : Fin n × Fin n,
   ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 ≠ z ∧ ab.2 ≠ z ∧ C.compose ab.1 ab.2 = some z := fun z hz => by
   obtain ⟨_, x, hx, y, hy, n3, od, hc⟩ := mF (he hz); exact ⟨(x, y), hx, hy, n3, od, hc⟩
  obtain ⟨nq, ka, nM, mc⟩ := fO (Y C)
   (fun z => if hz : z ∈ Y C then (Classical.choose (hw z hz)).1 else z)
   (fun z => if hz : z ∈ Y C then (Classical.choose (hw z hz)).2 else z)
   (fun z hz => by rw [a0 hz]; exact (cS (hw z hz)).2.2.1)
   (fun z hz => by rw [a0 hz]; exact (cS (hw z hz)).2.2.2.1)
  obtain ⟨W, hA, kN⟩ := e1 (show M ≤ #nq by omega)
  refine ⟨W, aa hA ka, kN, fun z hz => ?_⟩
  have lq : z ∈ Y C := ka (hA hz); have kF := cS (hw z lq); have hd := mc z (hA hz)
  simp only [a0 lq] at hd
  exact ⟨_, az.2 ⟨kF.1, fun h => hd.1 (hA h)⟩, az.2 ⟨kF.2.1, fun h => hd.2 (hA h)⟩, kF.2.2.2.2⟩
 have jH : ∀ C ∈ S, ∃ sL : Fin q0 → Fin n, (∀ i, sL i ∈ c) ∧
  (l.d ≠ 0 → ∀ y ∈ c \ bV m c C, ∀ fx ∈ R, ∀ fB ∈ R, ¬ bl m c C fx fB →
   ∃ i, C.compose (sL i) y ≠ some y ∧ C.compose (sL i) fx ≠ C.compose (sL i) fB) := by
  intro C _; by_cases kj : l.d = 0
  · refine ⟨fun i => Fin.elim0 (by simpa [q0, kj] using i),
     fun i => Fin.elim0 (by simpa [q0, kj] using i), fun h => (h kj).elim⟩
  · have kU : 800000 * log m ≤ q0 := by simp only [q0, bX kj]; exact dG _
    obtain ⟨sL, h1, X⟩ := gG hm ng lm l2 C kU; exact ⟨sL, h1, fun _ => X⟩
 have jK : ∀ C ∈ S, ∃ sR : Fin q0 → Fin n, (∀ i, sR i ∈ c) ∧
  (l.d ≠ 0 → ∀ w ∈ c \ bU m c C, ∀ fx ∈ R, ∀ fB ∈ R, ¬ bt m c C fx fB →
   ∃ i, C.compose w (sR i) ≠ some w ∧ C.compose fx (sR i) ≠ C.compose fB (sR i)) := by
  intro C _; by_cases kj : l.d = 0
  · refine ⟨fun i => Fin.elim0 (by simpa [q0, kj] using i),
     fun i => Fin.elim0 (by simpa [q0, kj] using i), fun h => (h kj).elim⟩
  · have kU : 800000 * log m ≤ q0 := by simp only [q0, bX kj]; exact dG _
    obtain ⟨sR, h1, X⟩ := iS hm ng lm l2 C kU; exact ⟨sR, h1, fun _ => X⟩
 let R5 := R.powerset ×ˢ R.powerset ×ˢ R.powerset ×ˢ R.powerset ×ˢ R.powerset
 have nA : (#R5 : ℝ) = (32 : ℝ) ^ t := by
  have : #R5 = 32 ^ t := by
   simp only [R5, aP, dx]
   change 2 ^ t * (2 ^ t * (2 ^ t * (2 ^ t * 2 ^ t))) = 32 ^ t; simp only [← cN]; norm_num
  exact_mod_cast this
 let kJ (C : At n) : Fs (Fin n) := if h : C ∈ S then Classical.choose (h6 C h) else ∅
 have L : 0 ≤ o := mB.le
 have b8 : ∀ {P Q9 : ℝ} {T : Fs (At n)}, 0 < P → 0 ≤ Q9 →
  ((#T : ℝ) ≤ Q9 * (o / (P * Q9))) → P * (#T : ℝ) ≤ o := by
  intro P Q9 T hP hQ hle; by_cases ns : Q9 = 0
  · subst ns; rw [eA] at hle; have h0 : (#T : ℝ) = 0 := le_antisymm hle (ah _); rw [h0, dH]; exact L
  · have n4 : 0 < Q9 := lt_of_le_of_ne hQ (Ne.symm ns)
    calc P * (#T : ℝ) ≤ P * (Q9 * (o / (P * Q9))) := ak hle hP.le
     _ = (P * Q9) * (o / (P * Q9)) := by ring
     _ = o := fk o (ap hP n4).ne'
 have ln : ∀ {β : Type} [DE β] {P : ℝ} (T : Fs (At n))
  (Box : Fs β) (f : At n → β), 0 < P → (#Box : ℝ) ≤ P →
  (∀ C ∈ T, f C ∈ Box) →
  (∀ b ∈ Box, P * ((#(T.filter fun C => f C = b) : ℝ)) ≤ o) →
  (#T : ℝ) ≤ o := by
  intro β _ P T Box f hP hBc lz lD
  calc (#T : ℝ)
       ≤ (#Box : ℝ) * (o / P) := cu T Box f (o / P)
         (by positivity) lz (fun b hb => (aK hP).2 (by linarith [lD b hb]))
   _ ≤ P * (o / P) := am hBc (by positivity)
   _ = o := fk o hP.ne'
 have fX : ∀ {P : ℝ} (T : Fs (At n)) (Dom : Fs (Fin n × Fin n))
  (K e : ℕ), 0 < P → 1 ≤ K → #Dom ≤ e →
  (∀ C ∈ T, ∀ p ∈ Dom, C.compose p.1 p.2 ∈ a1 sr tg R p) →
  (∀ p ∈ Dom, #(a1 sr tg R p) ≤ K) →
  (∀ J ∈ T, (P * (K : ℝ) ^ e) *
   ((#(T.filter fun C => ∀ p ∈ Dom, C.compose p.1 p.2 = J.compose p.1 p.2) : ℝ)) ≤ o) →
  P * (#T : ℝ) ≤ o := by
  intro P T Dom K e hP oi oo lz cD lD
  have mO : 0 < (K : ℝ) ^ e := ao (by exact_mod_cast (show 0 < K by omega)) e
  have hle := dX T Dom (fun C p => C.compose p.1 p.2)
   (a1 sr tg R) K (o / (P * (K : ℝ) ^ e)) (by positivity) lz cD
   (fun J c3 => (aK (ap hP mO)).2 (by
    rw [bm]; exact aa (ak (aU.2 (cp _ _ _ _ (fun _ ha hb => ⟨ha, hb⟩))) (ap hP mO).le) (lD J c3)))
  have np : (K : ℝ) ^ #Dom ≤ (K : ℝ) ^ e := dA (by exact_mod_cast oi) oo
  exact b8 hP mO.le (aa hle (am np (by positivity)))
 refine ln S R5 (fun C => (aM m R c C aS, c6 C, dq C, Y C, kJ C))
  (P := (32 : ℝ) ^ t) (by positivity) (cs nA)
  (fun C N => by
   have mH : kJ C ⊆ R := by dsimp only [kJ]; rw [a0 N]; exact aa (cS (h6 C N)).1 (aa (aB _ _) ag)
   exact ay.2 ⟨a6.2 (f9 nn c C aS).2.1, ay.2 ⟨a6.2 (aa (aB _ _) ag), ay.2 ⟨a6.2 (aa (aB _ _) ag),
    ay.2 ⟨a6.2 (aa (aB _ _) ag),
    a6.2 mH⟩⟩⟩⟩) ?_
 rintro ⟨j, q, G, O, W⟩ h5
 let kc := S.filter fun C => (aM m R c C aS, c6 C, dq C, Y C, kJ C) = (j, q, G, O, W)
 by_cases lB : kc.Nonempty; swap
 · change _ * (#kc : ℝ) ≤ _; rw [bJ.1 lB, bx, bs, dH]; exact L
 obtain ⟨U, lf⟩ := lB; have j6 : j ⊆ R := a6.1 (mP h5).1; have b1 := (mF lf).2
 have hT : U ∈ S := (mF lf).1; have fQ := (hS U hT).2.2; have jV : #j = l.k := by
  have : aM m R c U aS = j := aJ Prod.fst b1; rw [← this]; exact aJ Si.k fQ
 have kH : #q = l.u := by have : c6 U = q := aJ (fun x => x.2.1) b1; rw [← this]; exact aJ Si.u fQ
 have kE : #G = l.v := by
  have : dq U = G := aJ (fun x => x.2.2.1) b1; rw [← this]; exact aJ Si.v fQ
 have ma : #O = l.w := by
  have : Y U = O := aJ (fun x => x.2.2.2.1) b1; rw [← this]; exact aJ Si.w fQ
 have kN : #W = M := by
  have j9 : kJ U = W := aJ (fun x => x.2.2.2.2) b1; rw [← j9]; simp only [kJ, a0 hT]
  exact (cS (h6 U hT)).2.1
 have kw : W ⊆ O := by
  have j9 : kJ U = W := aJ (fun x => x.2.2.2.2) b1; have kC : Y U = O := aJ (fun x => x.2.2.2.1) b1
  rw [← j9, ← kC]; simp only [kJ, a0 hT]
  exact (cS (h6 U hT)).1
 have hG : q ∪ G ∪ O = R \ j := by
  have h0 : aM m R c U aS = j := aJ Prod.fst b1; have h1 : c6 U = q := aJ (fun x => x.2.1) b1
  have X : dq U = G := aJ (fun x => x.2.2.1) b1; have h3 : Y U = O := aJ (fun x => x.2.2.2.1) b1
  rw [← h0, ← h1, ← X, ← h3]; ext z; simp only [c6, dq, Y, ad, ae, az]
  refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun ⟨kK, j5⟩ => ?_⟩
  by_cases hL : bl m c U z (cL m R c U aS) <;>
   by_cases kW : bt m c U z (cL m R c U aS)
  · exact (j5 (ae.2 ⟨kK, hL, kW⟩)).elim
  · exact oL (oR ⟨⟨kK, j5⟩, hL, kW⟩)
  · exact oL (oL ⟨⟨kK, j5⟩, hL, kW⟩)
  · exact oR ⟨⟨kK, j5⟩, hL, kW⟩
 let lO (C : At n) : Fin q0 → Fin n := if h : C ∈ S then Classical.choose (jH C h) else fun _ => dp
 let lM (C : At n) : Fin q0 → Fin n := if h : C ∈ S then Classical.choose (jK C h) else fun _ => dp
 have hk : ∀ C ∈ kc, ∀ z : W, ∃ ab : Fin n × Fin n,
  ab.1 ∈ A \ W ∧ ab.2 ∈ A \ W ∧ C.compose ab.1 ab.2 = some z.1 := by
  intro C N z; rcases mF N with ⟨j7, ho⟩
  have j9 : Classical.choose (h6 C j7) = W := (a0 j7).symm.trans (aJ (fun x => x.2.2.2.2) ho)
  have kF := (cS (h6 C j7)).2.2 z.1 (j9.symm ▸ z.2); rwa [j9] at kF
 let jS (C : At n) : ∀ _ : W, Fin n × Fin n := fun z =>
  if h : C ∈ kc then Classical.choose (hk C h z) else (dp, dp)
 let hK := (pF fun _ : W => (A \ W) ×ˢ (A \ W)) ×ˢ (pF fun _ : Fin q0 => c) ×ˢ
  (pF fun _ : Fin q0 => c) ×ˢ
  (c.powerset ×ˢ c.powerset)
 have mj : (#hK : ℝ) ≤ (↑(m + 1) : ℝ) ^ (2 * l.w + 2 * q0) * (4 : ℝ) ^ m := by
  have l7 : M ≤ l.w := by dsimp [M]; have := kN; have := ai kw; omega
  have h1 : #(pF fun _ : W => (A \ W) ×ˢ (A \ W)) ≤ (m + 1) ^ (2 * l.w) := by
   rw [ci, bF, bG, db, kN, aP, ← sq]
   calc (#(A \ W) ^ 2) ^ M ≤ ((m + 1) ^ 2) ^ M := bw
         (bw (aa (ai ag) (eX m)) 2) _
    _ = (m + 1) ^ (2 * M) := (dI _ _ _).symm
    _ ≤ (m + 1) ^ (2 * l.w) := dl (bN m) (by omega)
  have X : #(pF fun _ : Fin q0 => c) ≤ (m + 1) ^ q0 := by
   rw [ci, bF, bG, cc]; exact bw (aa lm (eX m)) q0
  have h3 : #(c.powerset ×ˢ c.powerset) ≤ 4 ^ m := by rw [aP, dx, ← cN]; exact dl (by norm_num) lm
  have m9 : #hK ≤ (m + 1) ^ (2 * l.w + 2 * q0) * 4 ^ m := by
   dsimp only [hK]; rw [aP, aP, aP]
   refine aa (cA h1 (cA X (cA X h3))) (cs (by rw [cZ, show 2 * q0 = q0 + q0 by ring, cZ]; ring))
  exact_mod_cast m9
 let lw : ℝ := (32 : ℝ) ^ t; let j8 : ℝ := lw * ((↑(m + 1) : ℝ) ^ (2 * l.w + 2 * q0) * (4 : ℝ) ^ m)
 have lv : 0 < lw := ao (by norm_num) t
 have lJ : (0 : ℝ) < (↑(m + 1) : ℝ) ^ (2 * l.w + 2 * q0) * (4 : ℝ) ^ m :=
  ap (ao (a2.2 (bN m)) _) (ao (by norm_num) m)
 have j0 : 0 < j8 := ap lv lJ
 refine b8 lv lJ.le (aa (cu kc hK (fun C => (jS C, lO C, lM C, bV m c C, bU m c C))
   (o / j8) (a5 L j0.le)
   (fun C N => by
    have j7 : C ∈ S := (mF N).1; simp only [hK, ay, bD, a6, jS, a0 N, lO, lM, a0 j7]
    exact ⟨fun z => ⟨(cS (hk C N z)).1, (cS (hk C N z)).2.1⟩, (cS (jH C j7)).1, (cS (jK C j7)).1,
     aB _ _, aB _ _⟩)
   ?_)
   (am mj (a5 L j0.le)))
 rintro ⟨hi, sL, sR, SL, sQ⟩ _
 rw [aK j0, bm]
 let eM := kc.filter fun C => (jS C, lO C, lM C, bV m c C, bU m c C) = (hi, sL, sR, SL, sQ)
 by_cases lI : eM.Nonempty; swap
 · change j8 * (#eM : ℝ) ≤ o; rw [bJ.1 lI, bx, bs, dH]; exact L
 obtain ⟨hU, lW⟩ := lI; have li : hU ∈ S := (mF (mF lW).1).1; have jL := (mF lW).2
 have cR : SL ⊆ c := by rw [← show bV m c hU = SL from aJ (fun x => x.2.2.2.1) jL]; exact aB _ _
 have d2 : sQ ⊆ c := by rw [← show bU m c hU = sQ from aJ (fun x => x.2.2.2.2) jL]; exact aB _ _
 have kz : #SL = l.a := by
  rw [← show bV m c hU = SL from aJ (fun x => x.2.2.2.1) jL]; exact aJ Si.a (hS hU li).2.2
 have ny : #sQ = l.b := by
  rw [← show bU m c hU = sQ from aJ (fun x => x.2.2.2.2) jL]; exact aJ Si.b (hS hU li).2.2
 let jN := SL ∪ sQ; let pS := #jN; let e2 := c \ jN; let b := #e2
 have l5 : b = i0 - pS := aO (cy cR d2)
 let hf : Fs (Fin n) := fI (fun z : W => (hi z).1) ∪ fI (fun z : W => (hi z).2)
 let jP : Fs (Fin n) := (fI fun z : W => (hi z).1) ∩ R
 let k0 : Fs (Fin n) := (fI sL ∪ fI sR ∪ hf) ∩ e2; let pP := #k0; let IM := e2 \ k0; let h7 := #IM
 have kf : h7 = b - pP := aO dk; have l7 : M ≤ l.w := by have := ai kw; omega
 have kR : pP ≤ 2 * q0 + 2 * l.w := by
  calc pP ≤ #(fI sL ∪ fI sR ∪ hf) :=
        ai e5
   _ ≤ #(fI sL) + #(fI sR) +
     (#(fI fun z : W => (hi z).1) + #(fI fun z : W => (hi z).2)) := by
     have h1 := aw (fI sL ∪ fI sR) hf; have X := aw (fI sL) (fI sR)
     have h3 := aw (fI fun z : W => (hi z).1) (fI fun z : W => (hi z).2); exact aa h1 (dE X h3)
   _ ≤ q0 + q0 + (M + M) := by
     have ha : #(fI sL) ≤ q0 := aa dw (by simp only [bG, cc, bh])
     have hb : #(fI sR) ≤ q0 := aa dw (by simp only [bG, cc, bh])
     have hc : #(fI fun z : W => (hi z).1) ≤ M := aa dw (by simp only [bG, db, kN, bh])
     have hd : #(fI fun z : W => (hi z).2) ≤ M := aa dw (by simp only [bG, db, kN, bh]); omega
   _ ≤ 2 * q0 + 2 * l.w := by omega
 have lo : #jP ≤ l.w := by
  have hc : #(fI fun z : W => (hi z).1) ≤ M := aa dw (by simp only [bG, db, kN, bh])
  exact aa (ai e5) (aa hc l7)
 let b6 : Fs (Fin n × Fin n) := ((I \ c) ×ˢ R) ∪ ((R \ W) ×ˢ (I \ c)) ∪
  (c ×ˢ (q ∪ O)) ∪ ((G ∪ (O \ W)) ×ˢ c) ∪
  ((R \ j) ×ˢ R) ∪ (jP ×ˢ R) ∪
  (IM.image fun y => (y, y))
 let h8 : ℕ := 2 * ρ * t + (l.u + l.v + 2 * l.w - M) * i0 + (l.d + l.w) * t + h7
 have lu : #b6 ≤ h8 := by
  have nT : #((I \ c) ×ˢ R) ≤ ρ * t := by rw [aP, ke]
  have os : #((R \ W) ×ˢ (I \ c)) ≤ ρ * t := by rw [aP, ke, bm]; exact ba ρ (ai ag)
  have oe : #(c ×ˢ (q ∪ O)) ≤ (l.u + l.w) * i0 := by
   rw [aP, bm]; exact bK i0 (by have := aw q O; omega)
  have nR : #((G ∪ (O \ W)) ×ˢ c) ≤ (l.v + (l.w - M)) * i0 := by
   rw [aP]
   exact bK i0 (by
    have := aw G (O \ W)
    rw [aO kw] at this; omega)
  have op : #((R \ j) ×ˢ R) = l.d * t := by
   rw [aP, aO j6]; have := hv.2.1; exact aJ (· * t) (by omega)
  have oc : #(jP ×ˢ R) ≤ l.w * t := by rw [aP]; exact bK t lo
  have n8 : #(IM.image fun y => (y, y)) ≤ h7 := dw
  have ni : (l.u + l.w) * i0 + (l.v + (l.w - M)) * i0 = (l.u + l.v + 2 * l.w - M) * i0 := by
   rw [← fs]; congr 1; omega
  dsimp only [h8]
  have u1 := aw (((I \ c) ×ˢ R) ∪ ((R \ W) ×ˢ (I \ c)) ∪
   (c ×ˢ (q ∪ O)) ∪ ((G ∪ (O \ W)) ×ˢ c) ∪ ((R \ j) ×ˢ R) ∪ (jP ×ˢ R))
   (IM.image fun y => (y, y))
  have u2 := aw (((I \ c) ×ˢ R) ∪ ((R \ W) ×ˢ (I \ c)) ∪
   (c ×ˢ (q ∪ O)) ∪ ((G ∪ (O \ W)) ×ˢ c) ∪ ((R \ j) ×ˢ R)) (jP ×ˢ R)
  have u3 := aw (((I \ c) ×ˢ R) ∪ ((R \ W) ×ˢ (I \ c)) ∪
   (c ×ˢ (q ∪ O)) ∪ ((G ∪ (O \ W)) ×ˢ c)) ((R \ j) ×ˢ R)
  have u4 := aw (((I \ c) ×ˢ R) ∪ ((R \ W) ×ˢ (I \ c)) ∪ (c ×ˢ (q ∪ O))) ((G ∪ (O \ W)) ×ˢ c)
  have u5 := aw (((I \ c) ×ˢ R) ∪ ((R \ W) ×ˢ (I \ c))) (c ×ˢ (q ∪ O))
  have u6 := aw ((I \ c) ×ˢ R) ((R \ W) ×ˢ (I \ c))
  have mm : l.d * t + l.w * t = (l.d + l.w) * t := (fs _ _ _).symm
  have nm : ρ * t + ρ * t = 2 * ρ * t := (two_mul ρ ▸ (fs ρ ρ t).symm)
  calc #b6 ≤ (ρ * t + ρ * t) + ((l.u + l.w) * i0 +
        (l.v + (l.w - M)) * i0) + (l.d * t + l.w * t) + h7 :=
        by linarith only [u1, u2, u3, u4, u5, u6, nT, os, oe, nR, op, oc, n8]
   _ = h8 := by rw [nm, ni, mm]
 have hF : q ⊆ R := fun z hz => ag (hG ▸ ad.2 (oL (ad.2 (oL hz))))
 have hE : G ⊆ R := fun z hz => ag (hG ▸ ad.2 (oL (ad.2 (oR hz))))
 have he : O ⊆ R := fun z hz => ag (hG ▸ ad.2 (oR hz))
 have hq : ∀ p ∈ b6, p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 ∈ R ∨ p.2 ∈ R ∨ p.1 = p.2) := by
  intro p hp; simp only [b6, ad, ay, aN] at hp
  rcases hp with (((((⟨h1, X⟩ | ⟨h1, X⟩) | ⟨h1, X | X⟩) | ⟨h1 | h1, X⟩) | ⟨h1, X⟩) |
   ⟨h1, X⟩) | ⟨y, hy, rfl⟩
  · exact ⟨ag (ag h1), hj X, oR (oL X)⟩
  · exact ⟨hj (ag h1), ag (ag X), oL (ag h1)⟩
  · exact ⟨b2 h1, hj (hF X), oR (oL (hF X))⟩
  · exact ⟨b2 h1, hj (he X), oR (oL (he X))⟩
  · exact ⟨hj (hE h1), b2 X, oL (hE h1)⟩
  · exact ⟨hj (he (ag h1)), b2 X, oL (he (ag h1))⟩
  · exact ⟨hj (ag h1), hj X, oR (oL X)⟩
  · exact ⟨hj (dk h1), hj X, oR (oL X)⟩
  · have nz : y ∈ A := b2 (ag (ag hy)); exact ⟨nz, nz, oR (oR rfl)⟩
 have B : ∀ C ∈ eM, C ∈ aq E sr tg ∧ ac E C = R := fun C N => by
  have j7 := (mF (mF N).1).1; exact ⟨(hS C j7).1, (hS C j7).2.1⟩
 have kn : 0 < j8 * (↑(t + 2) : ℝ) ^ h8 := ap j0 (ao (aE _) h8)
 refine fX eM b6 (t + 2) h8 j0 (by omega) lu (fun C N p hp => bH (B C N).1 (B C N).2
   (hq p hp).1 (hq p hp).2.1)
  (fun p hp => by
   rcases (hq p hp).2.2 with h1 | X | ho
   · exact e0 sr tg R h1
   · exact ei sr tg R X
   · cases p; dsimp at ho; subst ho; exact ip sr tg R _) ?_
 intro nI mI; let k6 := j8 * (↑(t + 2) : ℝ) ^ h8
 let kA := eM.filter (fun C => ∀ p ∈ b6, C.compose p.1 p.2 = nI.compose p.1 p.2); let SK := kA
 have jJ : kA ⊆ SK := fun _ N => N; have k8 : ∀ C ∈ SK, C ∈ S ∧ aM m R c C aS = j := fun C N => by
  have b7 := (mF (mF N).1).1; exact ⟨(mF b7).1, aJ Prod.fst (mF b7).2⟩
 let lZ := SK.image (fun C (x : c) => aA j C x.1); let lS := SK.image fun C (w : c) => bu j C w.1
 refine b8 kn ko (aa (cu kA lZ (fun C (x : c) => aA j C x.1) (o / (k6 * kq)) (a5 L (al kn.le ko))
   (fun C N => b0 _ (jJ N)) (fun gL _ => ?_))
   (am (mA j j6 jV SK k8) (a5 L (al kn.le ko))))
 have mX : 0 < kq := by
  by_cases h0 : kq = 0
  · exfalso; have : 1 ≤ #lZ := bq.2 ⟨_, b0 _ (jJ (ae.2 ⟨mI, fun _ _ => rfl⟩))⟩
    have hle := mA j j6 jV SK k8; rw [h0] at hle; exact not_lt_of_ge hle (by exact_mod_cast this)
  · exact lt_of_le_of_ne ko (Ne.symm h0)
 have hg : 0 < k6 * kq := ap kn mX; rw [aK hg, bm]; let kr := k6 * kq
 let km := kA.filter fun C => (fun x : c => aA j C x.1) = gL
 refine b8 hg ku (aa (cu km lS (fun C (w : c) => bu j C w.1) (o / (kr * kI)) (a5 L (al hg.le ku))
   (fun C N => b0 _ (jJ (mF N).1))
   (fun gR _ => ?_))
   (am (mx j j6 jV SK k8) (a5 L (al hg.le ku))))
 by_cases lj : km.Nonempty; swap
 · have : #(km.filter fun C => (fun w : c => bu j C w.1) = gR) = 0 := by
    rw [f1, eD]; exact fun C N => lj ⟨C, (mF N).1⟩
   rw [this, bs]; exact a5 L (al hg.le ku)
 have mL : 0 < kI := by
  obtain ⟨Ca, og⟩ := lj; have h1 : (1 : ℝ) ≤ #lS := by exact_mod_cast bq.2 ⟨_, b0 _ (jJ (mF og).1)⟩
  exact bC zero_lt_one (aa h1 (mx j j6 jV SK k8))
 have kV : 0 < kr * kI := ap hg mL; rw [aK kV, bm]; let lH := kr * kI
 let lh := km.filter fun C => (fun w : c => bu j C w.1) = gR
 let hB (x : Fin n) : Op (Fin n) := if hx : x ∈ c then gL ⟨x, hx⟩ else none
 let hD (w : Fin n) : Op (Fin n) := if hw : w ∈ c then gR ⟨w, hw⟩ else none
 have my : j.Nonempty := bq.1 (jV ▸ hv.1)
 let k3 : ℝ := ∑ e ∈ range (kP + 1), (choose (i0 * l.v) e : ℝ) * (↑(t + 2) : ℝ) ^ e
 let ld : ℝ := ∑ e ∈ range (kZ + 1), (choose (l.u * i0) e : ℝ) * (↑(t + 2) : ℝ) ^ e
 have k2 : 0 < k3 := eB _ _ _; have k5 : 0 < ld := eB _ _ _
 have kt : #(c ×ˢ G) = i0 * l.v := by rw [aP, kE]
 let jX := lH * k3; have hW : 0 < jX := ap kV k2
 suffices hst5a : ∀ jY ∈ lh, jX * ((#(lh.filter (fun C => ∀ p ∈ c ×ˢ G, C.compose p.1 p.2 =
   jY.compose p.1 p.2)) : ℝ)) ≤ o by
  refine b8 kV k2.le (by
   have hb := gr lh (c ×ˢ G) (fun C p => C.compose p.1 p.2)
    (fun p => hB p.1) (a1 sr tg R) (t + 2) kP (o / (lH * k3)) (a5 L hW.le)
    (fun C N p hp _ => by
     have X := B C (mF (mF (mF N).1).1).1
     exact bH X.1 X.2 (b2 (mP hp).1) (hj (hE (mP hp).2)))
    (fun p hp => ei sr tg R (hE (mP hp).2))
    (fun C N => by
     have mn := (mF N).1; have l1 := (mF mn).2; have b7 := (mF (mF (mF mn).1).1).1
     have kD := (mF b7).2; have jW : aM m R c C aS = j := aJ Prod.fst kD
     have kC : dq C = G := aJ (fun x => x.2.2.1) kD
     have lV : #((c ×ˢ G).filter fun p => C.compose p.1 p.2 ≠ hB p.1) =
      ∑ z ∈ G, #(c.filter fun x => C.compose x z ≠ aA j C x) := by
      have dP : (c ×ˢ G).filter (fun p => C.compose p.1 p.2 ≠ hB p.1) =
       (c ×ˢ G).filter (fun p => C.compose p.1 p.2 ≠ aA j C p.1) :=
       c8 (fun p hp => by
        have hx : p.1 ∈ c := (mP hp).1
        simp only [hB, a0 hx, ← aX l1 ⟨p.1, hx⟩])
      rw [dP]; simp only [c9, d7]; exact et
     have m6 : 100000 * #((c ×ˢ G).filter
      (fun p => C.compose p.1 p.2 ≠ hB p.1)) ≤ 3 * l.v * m := by
      rw [lV, df]
      calc _ ≤ ∑ _z ∈ G, 3 * m := aY (fun z hz =>
            fd my (fun z' mD => (mF (jW ▸ mD)).2.1) (mF (kC ▸ hz)).2.1)
       _ = 3 * l.v * m := by rw [dO, kE, smul_eq_mul]; ring
     exact (el (by norm_num)).2 (by linarith))
    (fun jY md => (aK hW).2 (by
     rw [bm]
     exact aa (ak (aU.2 (cp _ _ _ _ (fun _ ha hb => ⟨ha, hb⟩))) hW.le) (hst5a jY md)))
   rwa [kt] at hb)
 intro jY _; let jO := lh.filter fun C => ∀ p ∈ c ×ˢ G, C.compose p.1 p.2 = jY.compose p.1 p.2
 have kl : #(q ×ˢ c) = l.u * i0 := by rw [aP, kH]
 let hZ := jX * ld; have hM : 0 < hZ := ap hW k5
 suffices hst5b : ∀ jR ∈ jO, hZ * ((#(jO.filter (fun C => ∀ p ∈ q ×ˢ c, C.compose p.1 p.2 =
   jR.compose p.1 p.2)) : ℝ)) ≤ o by
  refine b8 hW k5.le (by
   have hb := gr jO (q ×ˢ c) (fun C p => C.compose p.1 p.2)
    (fun p => hD p.2) (a1 sr tg R) (t + 2) kZ (o / (jX * ld)) (a5 L hM.le)
    (fun C N p hp _ => by
     have X := B C (mF (mF (mF (mF N).1).1).1).1
     exact bH X.1 X.2 (hj (hF (mP hp).1)) (b2 (mP hp).2))
    (fun p hp => e0 sr tg R (hF (mP hp).1))
    (fun C N => by
     have h4 := (mF N).1; have l6 := (mF h4).2; have b7 := (mF (mF (mF (mF h4).1).1).1).1
     have kD := (mF b7).2; have jW : aM m R c C aS = j := aJ Prod.fst kD
     have kC : c6 C = q := aJ (fun x => x.2.1) kD
     have lV : #((q ×ˢ c).filter fun p => C.compose p.1 p.2 ≠ hD p.2) =
      ∑ z ∈ q, #(c.filter fun w => C.compose z w ≠ bu j C w) := by
      have dP : (q ×ˢ c).filter (fun p => C.compose p.1 p.2 ≠ hD p.2) =
       (q ×ˢ c).filter (fun p => C.compose p.1 p.2 ≠ bu j C p.2) :=
       c8 (fun p hp => by
        have hw : p.2 ∈ c := (mP hp).2
        simp only [hD, a0 hw, ← aX l6 ⟨p.2, hw⟩])
      rw [dP]; simp only [c9, d7]
     have m6 : 100000 * #((q ×ˢ c).filter
      (fun p => C.compose p.1 p.2 ≠ hD p.2)) ≤ 3 * l.u * m := by
      rw [lV, df]
      calc _ ≤ ∑ _z ∈ q, 3 * m := aY (fun z hz =>
            jb my (fun z' mD => (mF (jW ▸ mD)).2.2) (mF (kC ▸ hz)).2.2)
       _ = 3 * l.u * m := by rw [dO, kH, smul_eq_mul]; ring
     exact (el (by norm_num)).2 (by linarith))
    (fun jR mb => (aK hM).2 (by
     rw [bm]
     exact aa (ak (aU.2 (cp _ _ _ _ (fun _ ha hb => ⟨ha, hb⟩))) hM.le) (hst5b jR mb)))
   rwa [kl] at hb)
 intro jR _; let hh := jO.filter fun C => ∀ p ∈ q ×ˢ c, C.compose p.1 p.2 = jR.compose p.1 p.2
 let lN : ℝ := (choose (i0 * l.k) l.e : ℝ) * (↑(t + 2) : ℝ) ^ l.e
 let lR : ℝ := (choose (l.k * i0) l.f : ℝ) * (↑(t + 2) : ℝ) ^ l.f
 have c5 : ∀ C ∈ hh, C ∈ eM := fun C N => (mF (mF (mF (mF (mF N).1).1).1).1).1
 have k4 : ∀ C ∈ hh, #((c ×ˢ j).filter fun p => C.compose p.1 p.2 ≠ hB p.1) =
  l.e := fun C N => by
  have mn := (mF (mF (mF N).1).1).1; have l1 := (mF mn).2; have b7 := (mF (c5 C N)).1
  have jW : aM m R c C aS = j := aJ Prod.fst (mF b7).2
  have dP : (c ×ˢ j).filter (fun p => C.compose p.1 p.2 ≠ hB p.1) =
   (c ×ˢ j).filter (fun p => C.compose p.1 p.2 ≠ aA j C p.1) :=
   c8 (fun p hp => by
    have hx : p.1 ∈ c := (mP hp).1
    simp only [hB, a0 hx, ← aX l1 ⟨p.1, hx⟩])
  rw [dP]; have ho := aJ Si.e (hS C (mF b7).1).2.2; dsimp only [bg] at ho; rw [jW] at ho; exact ho
 by_cases lc : hh.Nonempty; swap
 · change hZ * (#hh : ℝ) ≤ o; rw [bJ.1 lc, bx, bs, dH]; exact L
 have mu : 0 < lN := by
  obtain ⟨Cb, om⟩ := lc; have hle : l.e ≤ i0 * l.k := by
   rw [← jV, ← aP (s := c) (t := j), ← k4 Cb om]; exact cw _ _
  exact ap (a2.2 (eu hle)) (ao (aE _) _)
 let ki := hZ * lN; have k1 : 0 < ki := ap hM mu
 refine gD (sr := sr) (tg := tg) (R := R) (c ×ˢ j) (fun p => hB p.1) l.e hh hZ o hM L k4
  (fun C N p hp => by
   have X := B C (c5 C N); rcases mP hp with ⟨h1, hY⟩
   exact bH X.1 X.2 (b2 h1) (hj (j6 hY)))
  (fun p hp => ei sr tg R (j6 (mP hp).2))
  (fun kX ml => ?_)
 rw [aP, jV]; let jT := hh.filter fun C => ∀ p ∈ c ×ˢ j, C.compose p.1 p.2 = kX.compose p.1 p.2
 have lk : ∀ C ∈ jT, #((j ×ˢ c).filter fun p => C.compose p.1 p.2 ≠ hD p.2) =
  l.f := fun C N => by
  have h4 := (mF (mF (mF N).1).1).1; have l6 := (mF h4).2; have b7 := (mF (c5 C (mF N).1)).1
  have jW : aM m R c C aS = j := aJ Prod.fst (mF b7).2
  have dP : (j ×ˢ c).filter (fun p => C.compose p.1 p.2 ≠ hD p.2) =
   (j ×ˢ c).filter (fun p => C.compose p.1 p.2 ≠ bu j C p.2) :=
   c8 (fun p hp => by
    have hw : p.2 ∈ c := (mP hp).2
    simp only [hD, a0 hw, ← aX l6 ⟨p.2, hw⟩])
  rw [dP]; have ho := aJ Si.f (hS C (mF b7).1).2.2; dsimp only [bg] at ho; rw [jW] at ho; exact ho
 have mo : 0 < lR := by
  have mf : kX ∈ jT := ae.2 ⟨ml, fun _ _ => rfl⟩; have hle : l.f ≤ l.k * i0 := by
   rw [← jV, ← aP (s := j) (t := c), ← lk kX mf]; exact cw _ _
  exact ap (a2.2 (eu hle)) (ao (aE _) _)
 let lb := ki * lR; have ls : 0 < lb := ap k1 mo
 refine gD (sr := sr) (tg := tg) (R := R) (j ×ˢ c) (fun p => hD p.2) l.f jT ki o k1 L lk
  (fun C N p hp => by
   have X := B C (c5 C (mF N).1); rcases mP hp with ⟨h1, hY⟩
   exact bH X.1 X.2 (hj (j6 h1)) (b2 hY))
  (fun p hp => e0 sr tg R (j6 (mP hp).1))
  (fun nk _ => ?_)
 rw [aP, jV]; let k7 := jT.filter fun C => ∀ p ∈ j ×ˢ c, C.compose p.1 p.2 = nk.compose p.1 p.2
 have kd : ∀ C ∈ k7, C ∈ eM := fun C N => c5 C (mF (mF N).1).1
 let jI := ((I ×ˢ I) \ (c ×ˢ c)).filter (fun p => tg p.1 = sr p.2)
 have kO : #jI ≤ ρ * i0 + ρ ^ 2 := by
  have h := iH sr tg I dp
  dsimp only at h
  rw [aO (aB _ _)] at h; exact aa (cp _ _ _ _ (fun _ ha hb => ⟨ha, hb⟩)) h
 have lG : 0 < lb * (↑(t + 3) : ℝ) ^ (ρ * i0 + ρ ^ 2) := ap ls (ao (aE _) _)
 refine fX k7 jI (t + 3) (ρ * i0 + ρ ^ 2) ls (by omega) kO
  (fun C N p hp => by
   have X := B C (kd C N); rcases mP (ag (mF hp).1) with ⟨h1, hY⟩
   exact bH X.1 X.2 (ag h1) (ag hY))
  (fun p _ => dJ sr tg R p) ?_
 intro nw _; let l8 := lb * (↑(t + 3) : ℝ) ^ (ρ * i0 + ρ ^ 2)
 let la := k7.filter fun C => ∀ p ∈ jI, C.compose p.1 p.2 = nw.compose p.1 p.2
 have fY : ∀ C ∈ la, C ∈ eM := fun C N => kd C (mF N).1
 let l4 : ℝ := ((2 : ℝ) ^ (m + 1) * (↑(t + 3) : ℝ) ^ (i0 - hN)) ^ l.a; let kp := l8 * l4
 have lg : 0 < kp := ap lG (ao (ap (ao (by norm_num) _) (ao (aE _) _)) _); have nd := be hm
 refine gA la c SL (fun C p => C.compose p.1 p.2)
  (fun p => some p.2) (fun p => some p.1) (a1 sr tg R) m (t + 3) hN l.a i0
  l8 o lG L (by omega) lm rfl kz.le
  (fun C N x hx y hy => bH (B C (fY C N)).1 (B C (fY C N)).2 (b2 hx) (b2 (cR hy)))
  (fun x _ y _ => dJ sr tg R (x, y))
  (fun C N y hy => by
   have jQ : bV m c C = SL := aJ (fun x => x.2.2.2.1) (mF (fY C N)).2
   rcases (mF (jQ ▸ hy)).2 with h1 | X
   · exact oL (by dsimp only [hN]; omega)
   · exact oR (by dsimp only [hN]; omega))
  (fun mJ _ => ?_)
 let kk := la.filter fun C => ∀ p ∈ c ×ˢ SL, C.compose p.1 p.2 = mJ.compose p.1 p.2
 have d1 : ∀ C ∈ kk, C ∈ eM := fun C N => fY C (mF N).1
 let lP : ℝ := ((2 : ℝ) ^ (m + 1) * (↑(t + 3) : ℝ) ^ (i0 - l.a - jM)) ^ (pS - l.a)
 let kh := kp * lP; have k9 : 0 < kh := ap lg (ao (ap (ao (by norm_num) _) (ao (aE _) _)) _)
 refine gA kk (c \ SL) (sQ \ SL)
  (fun C p => C.compose p.2 p.1) (fun p => some p.2) (fun p => some p.1)
  (fun p => a1 sr tg R (p.2, p.1)) m (t + 3) jM (pS - l.a) (i0 - l.a)
  kp o lg L (by omega)
  (aa (ai ag) lm)
  (by rw [aO cR, kz])
  (by
   have : sQ \ SL = jN \ SL := by
    ext x; simp only [jN, az, ad]
    exact ⟨fun ⟨h1, X⟩ => ⟨oR h1, X⟩, fun ⟨h1, X⟩ => ⟨h1.resolve_left X, X⟩⟩
   rw [this, aO eJ, kz])
  (fun C N x hx y hy => bH (B C (d1 C N)).1 (B C (d1 C N)).2 (b2 (d2 (ag hy))) (b2 (ag hx)))
  (fun x _ y _ => dJ sr tg R (y, x))
  (fun C N w hw => by
   have jQ : bU m c C = sQ := aJ (fun x => x.2.2.2.2) (mF (d1 C N)).2
   have kG : ∀ f : Fin n → Fin n, hN ≤ #(c.filter fun x => C.compose w x = some (f x)) →
    jM ≤ #((c \ SL).filter (fun x => C.compose w x = some (f x))) :=
    fun f hge => by
     have nZ : c.filter (fun x => C.compose w x = some (f x)) ⊆
      (c \ SL).filter (fun x => C.compose w x = some (f x)) ∪ SL := fun x hx => by
      rcases mF hx with ⟨mT, hfx⟩; by_cases nx : x ∈ SL
      · exact ad.2 (oR nx)
      · exact ad.2 (oL (ae.2 ⟨az.2 ⟨mT, nx⟩, hfx⟩))
     have := aa (ai nZ) (aw _ _)
     dsimp only [jM]; split_ifs <;> omega
   rcases (mF (jQ ▸ ag hw)).2 with h1 | X
   · exact oL (kG (fun _ => w) (by dsimp only [hN]; omega))
   · exact oR (kG (fun x => x) (by dsimp only [hN]; omega)))
  (fun mY _ => ?_)
 let kg := kk.filter fun C => ∀ p ∈ (c \ SL) ×ˢ (sQ \ SL), C.compose p.2 p.1 = mY.compose p.2 p.1
 have jZ : ∀ C ∈ kg, C ∈ eM := fun C N => d1 C (mF N).1
 let c1 := ((c ×ˢ c) \ (e2 ×ˢ e2)) \ (c ×ˢ SL ∪ (sQ \ SL) ×ˢ (c \ SL))
 let b3 := i0 ^ 2 - b ^ 2 - l.a * i0 - (pS - l.a) * (i0 - l.a); have kT : #c1 ≤ b3 := by
  have := jk c SL sQ cR d2; dsimp only [c1, b3, e2, jN, b, i0, pS]; rw [← kz]; exact cs this
 have me : 0 < kh * (↑(t + 3) : ℝ) ^ b3 := ap k9 (ao (aE _) _)
 refine fX kg c1 (t + 3) b3 k9 (by omega) kT
  (fun C N p hp => by
   have X := B C (jZ C N); rcases mP (ag (ag hp)) with ⟨h1, hY⟩
   exact bH X.1 X.2 (b2 h1) (b2 hY))
  (fun p _ => dJ sr tg R p) ?_
 intro mM _; let lE := kh * (↑(t + 3) : ℝ) ^ b3
 let ks := kg.filter fun C => ∀ p ∈ c1, C.compose p.1 p.2 = mM.compose p.1 p.2
 have jU : ∀ C ∈ ks, C ∈ eM := fun C N => jZ C (mF N).1; let jG := (e2 ×ˢ e2) \ (IM ×ˢ IM)
 have mt : #jG ≤ b ^ 2 - h7 ^ 2 := by rw [aO (dW ag ag), aP, aP, sq, sq]
 refine fX ks jG (t + 3) (b ^ 2 - h7 ^ 2) me (by omega) mt
  (fun C N p hp => by
   have X := B C (jU C N); rcases mP (ag hp) with ⟨h1, hY⟩
   exact bH X.1 X.2 (b2 (ag h1)) (b2 (ag hY)))
  (fun p _ => dJ sr tg R p) ?_
 intro nH n0; let sF := ks.filter fun C => ∀ p ∈ jG, C.compose p.1 p.2 = nH.compose p.1 p.2
 by_cases lF : sF.Nonempty; swap
 · change _ * (#sF : ℝ) ≤ o; rw [bJ.1 lF, bx, bs, dH]; exact L
 have c4 : ∀ C ∈ sF, C ∈ eM := fun C N => jU C (mF N).1
 have c2 : sF ⊆ S := fun C N => (mF (mF (c4 C N)).1).1
 have ll : ∀ C_a ∈ sF, ∀ C_b ∈ sF, (∀ p ∈ I ×ˢ R, C_a.compose p.1 p.2 = C_b.compose p.1 p.2) ∧
  (∀ p ∈ (R \ W) ×ˢ I, C_a.compose p.1 p.2 = C_b.compose p.1 p.2) ∧
  (∀ p ∈ ((R \ j) ×ˢ R) ∪ (jP ×ˢ R), C_a.compose p.1 p.2 = C_b.compose p.1 p.2) ∧
  (∀ p ∈ (I ×ˢ I) \ af IM, C_a.compose p.1 p.2 = C_b.compose p.1 p.2) := by
  intro C_a ha C_b hb
  have dQ : ∀ {Dom : Fs (Fin n × Fin n)} {J : At n},
   (∀ C ∈ sF, ∀ p ∈ Dom, C.compose p.1 p.2 = J.compose p.1 p.2) →
   ∀ p ∈ Dom, C_a.compose p.1 p.2 = C_b.compose p.1 p.2 :=
   fun h p hp => (h C_a ha p hp).trans (h C_b hb p hp).symm
  have m8 := dQ (Dom := jG) (fun _ h => (mF h).2)
  have nj : ∀ C ∈ sF, C ∈ ks := fun _ h => (mF h).1
  have lx := dQ (Dom := c1) (fun C h => (mF (nj C h)).2)
  have mW : ∀ C ∈ sF, C ∈ kg := fun C h => (mF (nj C h)).1
  have mC : ∀ p ∈ (sQ \ SL) ×ˢ (c \ SL), C_a.compose p.1 p.2 = C_b.compose p.1 p.2 :=
   fun p hp => by
    rcases mP hp with ⟨h1, X⟩; have kF : (p.2, p.1) ∈ (c \ SL) ×ˢ (sQ \ SL) := ay.2 ⟨X, h1⟩
    exact ((mF (mW C_a ha)).2 _ kF).trans ((mF (mW C_b hb)).2 _ kF).symm
  have no : ∀ C ∈ sF, C ∈ kk := fun C h => (mF (mW C h)).1
  have mR := dQ (Dom := c ×ˢ SL) (fun C h => (mF (no C h)).2)
  have s7 : ∀ C ∈ sF, C ∈ la := fun C h => (mF (no C h)).1
  have m5 := dQ (Dom := jI) (fun C h => (mF (s7 C h)).2)
  have s6 : ∀ C ∈ sF, C ∈ k7 := fun C h => (mF (s7 C h)).1
  have nY := dQ (Dom := j ×ˢ c) (fun C h => (mF (s6 C h)).2)
  have nG : ∀ C ∈ sF, C ∈ jT := fun C h => (mF (s6 C h)).1
  have ok := dQ (Dom := c ×ˢ j) (fun C h => (mF (nG C h)).2)
  have nu : ∀ C ∈ sF, C ∈ hh := fun C h => (mF (nG C h)).1
  have lA := dQ (Dom := q ×ˢ c) (fun C h => (mF (nu C h)).2)
  have na : ∀ C ∈ sF, C ∈ jO := fun C h => (mF (nu C h)).1
  have lX := dQ (Dom := c ×ˢ G) (fun C h => (mF (na C h)).2)
  have s3 : ∀ C ∈ sF, C ∈ kA := fun C h => (mF (mF (mF (na C h)).1).1).1
  have nW := dQ (Dom := b6) (fun C h => (mF (s3 C h)).2)
  have hR : ∀ p ∈ b6, C_a.compose p.1 p.2 = C_b.compose p.1 p.2 := nW
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rcases mP hp with ⟨hx, hz⟩; by_cases lY : p.1 ∈ c
    · by_cases j5 : p.2 ∈ j
      · exact ok p (ay.2 ⟨lY, j5⟩)
      · have lq : p.2 ∈ q ∪ G ∪ O := hG.symm ▸ az.2 ⟨hz, j5⟩; rcases mU lq with lT | hY
        · rcases mU lT with h1 | mZ
          · exact hR p (by simp [b6, lY, h1])
          · exact lX p (ay.2 ⟨lY, mZ⟩)
        · exact hR p (by simp [b6, lY, hY])
    · have nV : p.1 ∈ I \ c := az.2 ⟨hx, lY⟩; exact hR p (by simp [b6, nV, hz])
  · rcases mP hp with ⟨hz, hy⟩; by_cases l0 : p.2 ∈ c
    · have kK : p.1 ∈ R := ag hz; have hX : p.1 ∉ W := (mS hz).2; by_cases j5 : p.1 ∈ j
      · exact nY p (ay.2 ⟨j5, l0⟩)
      · have lq : p.1 ∈ q ∪ G ∪ O := hG.symm ▸ az.2 ⟨kK, j5⟩; rcases mU lq with lT | hY
        · rcases mU lT with h1 | mZ
          · exact lA p (ay.2 ⟨h1, l0⟩)
          · exact hR p (by simp [b6, mZ, l0])
        · have nX : p.1 ∈ O \ W := az.2 ⟨hY, hX⟩; exact hR p (by simp [b6, nX, l0])
    · have oq : p.2 ∈ I \ c := az.2 ⟨hy, l0⟩; exact hR p (by simp [b6, hz, oq])
  · rcases mU hp with h1 | X
    · exact hR p (by simp [b6, h1])
    · exact hR p (by simp [b6, X])
  · rcases mS hp with ⟨mg, hnot⟩; by_cases m7 : p ∈ c ×ˢ c
    · by_cases nb : p ∈ e2 ×ˢ e2
      · by_cases lK : p ∈ IM ×ˢ IM
        · have ho : p.1 = p.2 := by by_contra n7; exact hnot (ae.2 ⟨lK, n7⟩)
          have h1 : p.1 ∈ IM := (mP lK).1
          exact hR p (by cases p; dsimp at ho h1; subst ho; simp [b6, h1])
        · exact m8 p (az.2 ⟨nb, lK⟩)
      · by_cases hL : p ∈ c ×ˢ SL
        · exact mR p hL
        · by_cases kW : p ∈ (sQ \ SL) ×ˢ (c \ SL)
          · exact mC p kW
          · exact lx p (az.2 ⟨az.2 ⟨m7, nb⟩, fun hu => (mU hu).elim hL kW⟩)
    · by_cases hc : tg p.1 = sr p.2
      · exact m5 p (ae.2 ⟨az.2 ⟨mg, m7⟩, hc⟩)
      · have oh := (hS C_a (c2 ha)).1; have n5 := (hS C_b (c2 hb)).1
        have n9 : C_a.compose p.1 p.2 = none := (em C_a _ _).2 (by
         rcases bp.1 oh with ⟨_, hs, ht⟩; rwa [hs, ht])
        have ol : C_b.compose p.1 p.2 = none := (em C_b _ _).2 (by
         rcases bp.1 n5 with ⟨_, hs, ht⟩; rwa [hs, ht])
        exact n9.trans ol.symm
 have kb : ∀ C_a ∈ sF, ∀ C_b ∈ sF, ∀ p ∈ (I ×ˢ R) ∪ (R ×ˢ I) ∪ ((R \ j) ×ˢ R) ∪ ((I ×ˢ I) \ af IM),
   C_a.compose p.1 p.2 = C_b.compose p.1 p.2 := by
  intro C_a ha C_b hb p hp; obtain ⟨nf, lQ, nh, mg⟩ := ll C_a ha C_b hb
  have lL : ∀ x ∈ hf, x ∈ I → ∀ y ∈ I, C_a.compose x y = C_b.compose x y := by
   intro x n2 mT y l3
   refine mg (x, y) (az.2 ⟨ay.2 ⟨mT, l3⟩, fun n1 => ?_⟩)
   have mV : x ∈ IM := (mP (mF n1).1).1; rcases mS mV with ⟨hxns, hnotpre⟩
   exact hnotpre (cF.2 ⟨ad.2 (oR n2), hxns⟩)
  rcases mU hp with nt | h4
  · rcases mU nt with lT | h3
    · rcases mU lT with h1 | X
      · exact nf p h1
      · rcases mP X with ⟨kK, l3⟩; by_cases hX : p.1 ∈ W
        · have nD := c4 C_a ha; have nE := c4 C_b hb; have mK := (mF nD).1; have mN := (mF nE).1
          have oa : Classical.choose (hk C_a mK ⟨p.1, hX⟩) = hi ⟨p.1, hX⟩ := by
           have := aX (aJ Prod.fst (mF nD).2) ⟨p.1, hX⟩; simpa [jS, dif_pos mK] using this
          have ot : Classical.choose (hk C_b mN ⟨p.1, hX⟩) = hi ⟨p.1, hX⟩ := by
           have := aX (aJ Prod.fst (mF nE).2) ⟨p.1, hX⟩; simpa [jS, dif_pos mN] using this
          have ky := oa ▸ cS (hk C_a mK ⟨p.1, hX⟩); have nB := ot ▸ cS (hk C_b mN ⟨p.1, hX⟩)
          set a := (hi ⟨p.1, hX⟩).1; set b' := (hi ⟨p.1, hX⟩).2
          have mi : a ∈ hf := ad.2 (oL (b0 _ (bL _))); have mv : b' ∈ hf := ad.2 (oR (b0 _ (bL _)))
          have ob : C_a.compose b' p.2 = C_b.compose b' p.2 := by
           by_cases nc : b' ∈ R
           · exact lQ (b', p.2) (ay.2 ⟨az.2 ⟨nc, (mS ky.2.1).2⟩, l3⟩)
           · exact lL b' mv
              (az.2 ⟨ag ky.2.1, nc⟩) p.2 l3
          exact eG (hS C_a (c2 ha)).1 (hS C_b (c2 hb)).1
           ky.2.2 nB.2.2 ob (fun v hv _ => by
            by_cases mE : a ∈ R
            · by_cases lU : v ∈ R
              · have nr : a ∈ jP := cF.2
                 ⟨b0 _ (bL _), mE⟩
                exact nh (a, v) (ad.2 (oR (ay.2 ⟨nr, lU⟩)))
              · exact lQ (a, v) (ay.2 ⟨az.2 ⟨mE, (mS ky.1).2⟩, az.2 ⟨hv, lU⟩⟩)
            · have nv : a ∈ I := az.2 ⟨ag ky.1, mE⟩; by_cases lU : v ∈ R
              · exact nf (a, v) (ay.2 ⟨nv, lU⟩)
              · exact lL a mi nv v (az.2 ⟨hv, lU⟩))
        · exact lQ p (ay.2 ⟨az.2 ⟨kK, hX⟩, l3⟩)
    · exact nh p (ad.2 (oL h3))
  · exact mg p h4
 obtain ⟨J, c3⟩ := lF; let F : Fin n × Fin n → Fs (Fin n) := ez l.d R sL sR J; have b5 := c2 c3
 have kv : ∀ C ∈ sF, aM m R c C aS = j ∧ bV m c C = SL ∧ bU m c C = sQ := fun C N => by
  have X := c4 C N
  exact ⟨aJ Prod.fst (mF (mF X).1).2, aJ (fun x => x.2.2.2.1) (mF X).2,
   aJ (fun x => x.2.2.2.2) (mF X).2⟩
 have mw : (∀ i, sL i ∈ c) ∧ (l.d ≠ 0 → ∀ y ∈ c \ bV m c J, ∀ fx ∈ R, ∀ fB ∈ R, ¬ bl m c J fx fB →
  ∃ i, J.compose (sL i) y ≠ some y ∧ J.compose (sL i) fx ≠ J.compose (sL i) fB) := by
  have h1 := cS (jH J b5); have X : Classical.choose (jH J b5) = sL :=
   (a0 b5).symm.trans (aJ (fun x => x.2.1) (mF (c4 J c3)).2)
  rwa [X] at h1
 have ms : (∀ i, sR i ∈ c) ∧ (l.d ≠ 0 → ∀ w ∈ c \ bU m c J, ∀ fx ∈ R, ∀ fB ∈ R, ¬ bt m c J fx fB →
  ∃ i, J.compose w (sR i) ≠ some w ∧ J.compose fx (sR i) ≠ J.compose fB (sR i)) := by
  have h1 := cS (jK J b5); have X : Classical.choose (jK J b5) = sR :=
   (a0 b5).symm.trans (aJ (fun x => x.2.2.1) (mF (c4 J c3)).2)
  rwa [X] at h1
 obtain ⟨lC, ly⟩ := jA nn aS hv.2.1 jV (aa ag (aa ag (aB _ _)))
  sL sR J (hS J b5).1 (hS J b5).2.1 (kv J c3).1
  (fun u hu => by
   rcases mS (ag hu) with ⟨hu0, huns⟩; rw [(kv J c3).2.1, (kv J c3).2.2]
   exact ⟨hu0, fun h => huns (Finset.mem_union_left _ h),
    fun h => huns (Finset.mem_union_right _ h)⟩)
  mw ms
  (fun i h => (mS h).2 (cF.2 ⟨ad.2 (oL (ad.2 (oL (b0 _ (bL _))))), ag h⟩))
  (fun i h => (mS h).2 (cF.2 ⟨ad.2 (oL (ad.2 (oR (b0 _ (bL _))))), ag h⟩))
 have mr : ∀ C ∈ sF, ∀ p ∈ af IM, ∀ z ∈ R, C.compose p.1 p.2 = some z → z ∈ F p :=
  fun C N => ly C (hS C (c2 N)).1 (hS C (c2 N)).2.1 (kb C N J c3)
 have kQ : pP = #(e2 \ IM) := by have : e2 \ IM = k0 := Finset.sdiff_sdiff_eq_self dk; rw [this]
 have nQ := mq j SL sQ IM pP F sF c2 ⟨J, c3⟩ j6 jV cR d2 kz ny ag kR kQ (l5 ▸ kf) kv kb lC mr
 have lp : lE * (↑(t + 3) : ℝ) ^ (b ^ 2 - h7 ^ 2) =
  bI m t u i0 q0 l pS pP kq kI := by
  simp only [bI, lE, kh, kp, l8, lb, ki, hZ, jX, lH, kr, k6, j8, lw,
   k3, ld, lN, lR, l4, lP, h8, b3, ρ, M, hN, jM,
   kP, kZ, b, h7, l5, kf]
  ring
 rwa [lp]
private lemma fF {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {R b c : Fs (Fin n)} (q : R ⊆ Eᶜ) (F : b ⊆ R) (_hIA : c ⊆ Eᶜ \ R)
 (sF : Fs (At n))
 (x : ∀ C ∈ sF, C ∈ aq E sr tg ∧ ac E C = R)
 (_hag : ∀ w ∈ sF, ∀ v ∈ sF,
  ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (af c ∪ (b ×ˢ R)), w.compose p.1 p.2 = v.compose p.1 p.2)
 (d : Fs (Fin n) → ℝ) (I : ∀ U, 0 ≤ d U)
 (j : ∀ U ∈ b.powerset,
  let SU := sF.filter fun C => b.filter (fun z => ¬ ∃ p ∈ af c, C.compose p.1 p.2 = some z) = U
  ∀ i ∈ SU, ((#(SU.filter fun C => ∀ p ∈ U ×ˢ R, C.compose p.1 p.2 = i.compose p.1 p.2) : ℝ)) ≤
    d U) :
 (#sF : ℝ) ≤ ∑ U ∈ b.powerset, (↑(#R + 2) : ℝ) ^ (#U * #R) * d U := by
 classical
 let k (C : At n) := b.filter fun z => ¬ ∃ p ∈ af c, C.compose p.1 p.2 = some z
 have o : #sF = ∑ U ∈ b.powerset, #(sF.filter fun C => k C = U) := by
  rw [← dy]
  · congr 1; ext C; constructor
    · intro h; exact bA.2 ⟨k C, a6.2 (aB _ _), ae.2 ⟨h, rfl⟩⟩
    · intro h; rcases bA.1 h with ⟨_, _, y⟩; exact (mF y).1
  · intro L _ J _ G; exact co.2 (fun C h1 O => G ((mF h1).2.symm.trans (mF O).2))
 calc (#sF : ℝ)
      = ∑ U ∈ b.powerset, ((#(sF.filter fun C => k C = U) : ℝ)) := by exact_mod_cast o
  _ ≤ ∑ U ∈ b.powerset, (↑(#R + 2) : ℝ) ^ (#U * #R) * d U :=
    aY (fun U K => by
     let SU := sF.filter fun C => k C = U
     have h := dX SU (U ×ˢ R) (fun C p => C.compose p.1 p.2) (a1 sr tg R) (#R + 2) (d U) (I U)
      (fun C y p B => bH (x C (mF y).1).1 (x C (mF y).1).2 (q (F (a6.1 K (mP B).1))) (q (mP B).2))
      (fun p B => ei sr tg R (mP B).2)
      (fun i l => aa (aU.2 (cp _ _ _ _ (fun _ M N => ⟨M, N⟩))) (j U K i l))
     rwa [aP] at h)
private lemma fC {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {R j d U : Fs (Fin n)} (J : j ⊆ R) (N : d ⊆ Eᶜ \ R)
 {b i : At n} (F : b ∈ aq E sr tg) (B : i ∈ aq E sr tg)
 (G : ac E b = R)
 (I : j.filter (fun z => ¬ ∃ p ∈ af d, b.compose p.1 p.2 = some z) = U)
 (X : ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (af d ∪ (j ×ˢ R)), b.compose p.1 p.2 = i.compose p.1 p.2)
 (V : ∀ p ∈ U ×ˢ R, b.compose p.1 p.2 = i.compose p.1 p.2)
 (K : ∀ p ∈ af d, b.compose p.1 p.2 = i.compose p.1 p.2) :
 b = i := by
 have c : ∀ x ∈ Eᶜ, ∀ y ∈ Eᶜ, ¬ (x ∈ j ∧ y ∈ R) → b.compose x y = i.compose x y := by
  intro x T y O L; by_cases h : (x, y) ∈ af d
  · exact K (x, y) h
  · exact X (x, y) (az.2 ⟨ay.2 ⟨T, O⟩, fun hu => (mU hu).elim h (fun l => L (mP l))⟩)
 refine d8 F B (fun x T y O => ?_)
 by_cases l : x ∈ j ∧ y ∈ R
 · rcases l with ⟨hxK, hyR⟩; by_cases M : x ∈ U
   · exact V (x, y) (ay.2 ⟨M, hyR⟩)
   · have Y : ∃ p ∈ af d, b.compose p.1 p.2 = some x := by by_contra W; exact M (I ▸ ae.2 ⟨hxK, W⟩)
     obtain ⟨p, hp, k⟩ := Y; have o : i.compose p.1 p.2 = some x := (K p hp).symm.trans k
     rcases mP (mF hp).1 with ⟨hp1, hp2⟩; have q : p.1 ∈ Eᶜ \ R := N hp1
     have w : p.2 ∈ Eᶜ \ R := N hp2; have _ := G
     exact eG F B k o (c p.2 (ag w) y O (fun h => (mS w).2 (J h.1)))
      (fun v hv _ => c p.1 (ag q) v hv (fun h => (mS q).2 (J h.1)))
 · exact c x T y O l
private lemma fP {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 (hm : aG Eᶜ.card) {R j b : Fs (Fin n)} {k₀ kB d cT : ℕ}
 (dp : R ⊆ Eᶜ) (aS : j ⊆ R) (hd : #j = k₀) (hu : k₀ + d = #R)
 (ha : kB ≤ k₀) (dQ : b ⊆ Eᶜ \ R)
 (cR : (#R : ℝ) ≤ 13 * (Eᶜ.card : ℝ) / log (Eᶜ.card : ℝ))
 (ht : (k₀ : ℝ) ≤ (31 / 50 : ℝ) * (Eᶜ.card : ℝ) / log (Eᶜ.card : ℝ))
 (hs : cT ≤ 3)
 (sF : Fs (At n))
 (b3 : ∀ C ∈ sF, C ∈ aq E sr tg ∧ ac E C = R)
 (fB : ∀ x ∈ sF, ∀ L ∈ sF,
  ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (af b ∪ (j ×ˢ R)), x.compose p.1 p.2 = L.compose p.1 p.2)
 (k : Fin n × Fin n → Fs (Fin n))
 (i : Fin n × Fin n → ℕ)
 (G : Fs (Fin n × Fin n)) (l : G ⊆ af b)
 (hx : (Eᶜ.card : ℝ) ^ 2 / 5 ≤ (#G : ℝ))
 (dq : ∀ p ∈ G, i p = kB)
 (J : Fin n × Fin n → Fs (Op (Fin n)))
 (q : ∀ p ∈ af b, k p ⊆ R ∧ #(k p) ≤ i p)
 (M : ∀ p ∈ af b, #(J p) ≤ cT)
 (fx : ∀ C ∈ sF, ∀ p ∈ af b, C.compose p.1 p.2 ∈ (k p).image some ∪ J p) :
 (#sF : ℝ) ≤ (2 : ℝ) ^ Eᶜ.card * exp (26 * ((d + (k₀ - kB) : ℕ) : ℝ) * (Eᶜ.card : ℝ)) *
   (∏ p ∈ af b, (↑(i p + cT) : ℝ)) := by
 classical
 set m := Eᶜ.card; set o := log m; have hLm : (10 ^ 8 : ℝ) ≤ o := aT hm
 have K : (0 : ℝ) < m := aV m hm
 have c6 := fF dp aS dQ sF b3 fB (fun U => ∏ p ∈ af b, ((#(k p \ U) + cT : ℕ) : ℝ))
  (fun _ => ck (fun _ _ => ah _))
  (fun U _ eM _ => by
   let SU := sF.filter fun C => j.filter (fun z => ¬ ∃ p ∈ af b, C.compose p.1 p.2 = some z) = U
   let ho := SU.filter fun C => ∀ p ∈ U ×ˢ R, C.compose p.1 p.2 = eM.compose p.1 p.2
   let X (p : Fin n × Fin n) := (k p \ U).image some ∪ J p
   have h1 := d4 ho (af b) (fun C p => C.compose p.1 p.2) X
    (fun C hC p F => by
     rcases mF (mF hC).1 with ⟨hCS, hUC⟩; rcases mU (fx C hCS p F) with hF | he
     · rcases aN.1 hF with ⟨z, hzF, hcz⟩
       refine ad.2 (oL (aN.2 ⟨z, az.2 ⟨hzF, fun hj => by
         have e2 : z ∈ j.filter (fun z => ¬ ∃ p ∈ af b, C.compose p.1 p.2 = some z) := hUC ▸ hj
         exact (mF e2).2 ⟨p, F, hcz.symm⟩⟩, hcz⟩))
     · exact ad.2 (oR he))
    (fun x gL L d2 hw => by
     rcases mF gL with ⟨c3, c5⟩; rcases mF d2 with ⟨c4, c1⟩; rcases mF c3 with ⟨I, b7⟩
     have N := (mF c4).1
     exact fC aS dQ (b3 x I).1 (b3 L N).1 (b3 x I).2
      b7 (fB x I L N) (fun p F => (c5 p F).trans (c1 p F).symm) hw)
   have h2 : (∏ p ∈ af b, #(X p)) ≤ ∏ p ∈ af b, (#(k p \ U) + cT) := ch (fun p F => by
     have := aw ((k p \ U).image some) (J p); rw [bi _ (bn _)] at this
     exact aa this (dK (M p F) _))
   exact_mod_cast aa h1 h2)
 set c : ℝ := ∏ p ∈ af b, (↑(i p + cT) : ℝ); set D := d + (k₀ - kB)
 have ab : log ↑(#R + 2) ≤ o := by
  refine aH (by positivity) ?_
  have h2 : 2 ≤ (m : ℝ) / o := by rw [aK (ar hm)]; linarith only [bY hm, aT hm]
  have h14 : 13 * (m : ℝ) / o + (m : ℝ) / o ≤ m := by
   rw [← add_div, aI (by linarith)]
   calc 13 * (m : ℝ) + m = (m : ℝ) * 14 := by ring
    _ ≤ (m : ℝ) * o := ak (by linarith) K.le
  push_cast; linarith
 have b5 : #R * log ↑(#R + 2) ≤ 13 * (m : ℝ) := by
  calc #R * log ↑(#R + 2)
       ≤ (13 * (m : ℝ) / o) * o := av cR ab (bb (cz.2 (bN _))) (by positivity)
   _ = 13 * (m : ℝ) := div_mul_cancel₀ _ (by linarith)
 have c2 : ∀ U ∈ j.powerset, (↑(#R + 2) : ℝ) ^ (#U * #R) *
   (∏ p ∈ af b, ((#(k p \ U) + cT : ℕ) : ℝ)) ≤
  exp (26 * (D : ℝ) * m) * c := by
  intro U hU; set s := #U; have hg : U ⊆ R := aa (a6.1 hU) aS
  have y : (↑(#R + 2) : ℝ) ^ (s * #R) ≤ exp (13 * (s : ℝ) * m) := by
   rw [← cJ (by positivity) (a3 _), aD, bv, aW, bd]
   calc (s : ℝ) * (#R * log ↑(#R + 2))
        ≤ (s : ℝ) * (13 * (m : ℝ)) := ak b5 (ah s)
    _ = 13 * (s : ℝ) * m := by ring
  by_cases dP : s ≤ 2 * D
  · have fQ : (13 : ℝ) * s * m ≤ 26 * (D : ℝ) * m := by
     have : (s : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast dP
     nlinarith
    have hq : (∏ p ∈ af b, (#(k p \ U) + cT)) ≤ ∏ p ∈ af b, (i p + cT) := ch (fun p F => dm
      (aa (ai ag) (q p F).2) cT)
    have d1 : (∏ p ∈ af b, ((#(k p \ U) + cT : ℕ) : ℝ)) ≤ c := by dsimp only [c]; exact_mod_cast hq
    exact av (aa y (cG.2 fQ)) d1 (ck (fun _ _ => ah _)) (a3 _).le
  · have T : 2 * D < s := a8 dP; have hsk : s ≤ k₀ := hd ▸ ai (a6.1 hU)
    have w : 0 < kB + cT := by dsimp [D] at T; omega
    have b8 : ∀ p ∈ G, ((#(k p \ U) + cT : ℕ) : ℝ) ≤ exp (-((s : ℝ) / (2 * (↑(kB + cT) : ℝ)))) *
      (↑(i p + cT) : ℝ) := fun p F => by
     have hz : #(k p \ U) ≤ k₀ + d - s := by
      have hc := ai (gw (q p (l F)).1 (Finset.Subset.refl U)); rwa [aO hg, ← hu] at hc
     have hf : ((#(k p \ U) + cT : ℕ) : ℝ) ≤ (↑(kB + cT) : ℝ) - (s : ℝ) / 2 := by
      have : 2 * (#(k p \ U) + cT) + s ≤ 2 * (kB + cT) := by dsimp [D] at T; omega
      have hr : (2 : ℝ) * ((#(k p \ U) + cT : ℕ) : ℝ) + s ≤
       2 * (↑(kB + cT) : ℝ) := by exact_mod_cast this
      linarith
     have hy : (0 : ℝ) < ↑(kB + cT) := by exact_mod_cast w
     rw [dq p F]
     calc ((#(k p \ U) + cT : ℕ) : ℝ)
          ≤ (1 - (s : ℝ) / (2 * (↑(kB + cT) : ℝ))) * (↑(kB + cT) : ℝ) := by
            have : (1 - (s : ℝ) / (2 * (↑(kB + cT) : ℝ))) * (↑(kB + cT) : ℝ) =
             (↑(kB + cT) : ℝ) - (s : ℝ) / 2 := by field_simp
            linarith
      _ ≤ exp (-((s : ℝ) / (2 * (↑(kB + cT) : ℝ)))) *
        (↑(kB + cT) : ℝ) :=
        am (by linarith [cI (-((s : ℝ) / (2 * (↑(kB + cT) : ℝ))))]) hy.le
    set r := exp (-((s : ℝ) / (2 * (↑(kB + cT) : ℝ))))
    have B := (fh (eK (s := G) (t := af b)) (f := fun p => ((#(k p \ U) + cT : ℕ) : ℝ))).symm
    rw [e3 l] at B; have v := (fh (eK (s := G) (t := af b)) (f := fun p => (↑(i p + cT) : ℝ))).symm
    rw [e3 l] at v
    have b1 : (∏ p ∈ G, ((#(k p \ U) + cT : ℕ) : ℝ)) ≤ r ^ #G * ∏ p ∈ G, (↑(i p + cT) : ℝ) := by
     have fX : (∏ p ∈ G, (r * (↑(i p + cT) : ℝ))) = r ^ #G * ∏ p ∈ G, (↑(i p + cT) : ℝ) := by
      rw [fK, bF]
     rw [← fX]
     have Y : ∀ H : Fs (Fin n × Fin n), H ⊆ G → (∏ p ∈ H, ((#(k p \ U) + cT : ℕ) : ℝ)) ≤
       ∏ p ∈ H, (r * (↑(i p + cT) : ℝ)) := fun H => by
      induction H using d6 with
      | empty => intro _; simp
      | cons p H F ih =>
       intro fY; rw [eQ, eQ]
       exact av (b8 p (fY (dv p H))) (ih (aa (Finset.subset_cons F) fY))
        (ck (fun _ _ => ah _)) (by positivity)
     exact Y G (Finset.Subset.refl G)
    have b6 : (∏ p ∈ af b \ G, ((#(k p \ U) + cT : ℕ) : ℝ)) ≤
     ∏ p ∈ af b \ G, (↑(i p + cT) : ℝ) := by
     exact_mod_cast ch (fun p F => dm (aa (ai ag) (q p (ag F)).2) cT)
    have V : (∏ p ∈ af b, ((#(k p \ U) + cT : ℕ) : ℝ)) ≤
     r ^ #G * c := by
     have hl : (∏ p ∈ af b, ((#(k p \ U) + cT : ℕ) : ℝ)) = (∏ p ∈ G, ((#(k p \ U) + cT : ℕ) : ℝ)) *
       (∏ p ∈ af b \ G, ((#(k p \ U) + cT : ℕ) : ℝ)) := by
      rw [← fh eK, e3 l]
     have hr : c = (∏ p ∈ G, (↑(i p + cT) : ℝ)) * (∏ p ∈ af b \ G, (↑(i p + cT) : ℝ)) := by
      dsimp only [c]; rw [← fh eK, e3 l]
     rw [hl, hr, ← bd]; exact av b1 b6 (ck (fun _ _ => ah _)) (by positivity)
    have O : exp (13 * (s : ℝ) * m) * r ^ #G ≤ 1 := by
     dsimp only [r]; rw [← bO, ← ct, exp_le_one_iff]
     have b2 : (2 : ℝ) * ↑(kB + cT) ≤ (4 / 3 : ℝ) * m / o := by
      have hk : (kB : ℝ) ≤ k₀ := by exact_mod_cast ha
      have hi : (cT : ℝ) ≤ (1 / 100 : ℝ) * m / o := by
       have h3 : (cT : ℝ) ≤ 3 := by exact_mod_cast hs
       rw [aK (ar hm)]; nlinarith only [h3, bY hm, aT hm]
      have gR : (2 : ℝ) * ((31 / 50 : ℝ) * m / o + (1 / 100 : ℝ) * m / o) ≤
       (4 / 3 : ℝ) * m / o := by
       have : (2 : ℝ) * ((31 / 50 : ℝ) * m / o + (1 / 100 : ℝ) * m / o) =
        (63 / 50 : ℝ) * m / o := by ring
       rw [this, e4 (ar hm)]; linarith
      push_cast; linarith
     have hv : (1 / 7 : ℝ) * s * m * o ≤ (#G : ℝ) * ((s : ℝ) / (2 * (↑(kB + cT) : ℝ))) := by
      have W : (0 : ℝ) ≤ s := ah s
      have h1 : (s : ℝ) / ((4 / 3 : ℝ) * m / o) ≤ (s : ℝ) / (2 * (↑(kB + cT) : ℝ)) := ek W
        (by exact_mod_cast Nat.mul_pos (by norm_num) w) b2
      calc (1 / 7 : ℝ) * s * m * o
           ≤ ((m : ℝ) ^ 2 / 5) * ((s : ℝ) / ((4 / 3 : ℝ) * m / o)) := by
             field_simp; linarith only [al W K.le]
       _ ≤ (#G : ℝ) * ((s : ℝ) / (2 * (↑(kB + cT) : ℝ))) :=
         av hx h1 (by positivity) (by positivity)
     have h13 : 13 * (s : ℝ) * m ≤ (1 / 7 : ℝ) * s * m * o := by
      have : 0 ≤ (s : ℝ) * m := by positivity
      nlinarith
     linarith
    calc (↑(#R + 2) : ℝ) ^ (s * #R) *
          (∏ p ∈ af b, ((#(k p \ U) + cT : ℕ) : ℝ))
         ≤ (exp (13 * (s : ℝ) * m) * r ^ #G) * c := by
           rw [bd]; exact av y V (ck (fun _ _ => ah _)) (a3 _).le
     _ ≤ 1 * c := am O
       (ck (fun _ _ => ah _))
     _ ≤ exp (26 * (D : ℝ) * m) * c := am (one_le_exp (by positivity)) (ck (fun _ _ => ah _))
 calc (#sF : ℝ)
      ≤ ∑ _U ∈ j.powerset, exp (26 * (D : ℝ) * m) * c := aa c6 (aY c2)
  _ = (#j.powerset : ℝ) * (exp (26 * (D : ℝ) * m) * c) := by simp
  _ ≤ (2 : ℝ) ^ m * exp (26 * (D : ℝ) * m) * c := by
    rw [dx, ce, bM, ← bd]; have hh : (2 : ℝ) ^ #j ≤ (2 : ℝ) ^ m := dA (by norm_num) (ai (aa aS dp))
    have hb : 0 ≤ exp (26 * (D : ℝ) * m) * c := al (a3 _).le (ck (fun _ _ => ah _))
    linarith [am hh hb]
private lemma fG {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {R c : Fs (Fin n)} (o : R ⊆ Eᶜ) (y : c ⊆ R)
 (Dom : Fs (Fin n × Fin n)) (b : ℝ) (x : 0 ≤ b)
 (sF : Fs (At n))
 (l : ∀ C ∈ sF, C ∈ aq E sr tg ∧ ac E C = R)
 (w : ∀ j ∈ sF, ∀ q ∈ sF,
  ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (Dom ∪ (c ×ˢ R)), j.compose p.1 p.2 = q.compose p.1 p.2)
 (k : ∀ d ∈ sF,
  ((#(sF.filter fun C => ∀ p ∈ c ×ˢ R, C.compose p.1 p.2 = d.compose p.1 p.2) : ℝ)) ≤ b) :
 (#sF : ℝ) ≤ (↑(#R + 2) : ℝ) ^ (#c * #R) * b := by
 have _ := w
 have h := dX sF (c ×ˢ R) (fun C p => C.compose p.1 p.2) (a1 sr tg R) (#R + 2) b x
  (fun C z p v => bH (l C z).1 (l C z).2 (o (y (mP v).1)) (o (mP v).2))
  (fun p v => ei sr tg R (mP v).2)
  (fun d i => by simpa using k d i)
 rwa [aP] at h
private lemma gJ {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {R b d : Fs (Fin n)} (w : R ⊆ Eᶜ) (y : b ⊆ Eᶜ) (j : d ⊆ R)
 (i : d.Nonempty) (q : Fs (At n))
 (k : ∀ C ∈ q, C ∈ aq E sr tg ∧ ac E C = R) :
 (#(q.image fun C (x : b) => aA d C x.1) : ℝ) ≤ (↑(#R + 3) : ℝ) ^ #b := by
 classical
 let c (x : b) : Fs (Op (Fin n)) := (insert x.1 R).image some ∪ {some (sr x.1), none}
 let l : Fs (∀ x : b, Op (Fin n)) := pF c
 have uS : q.image (fun C (x : b) => aA d C x.1) ⊆ l := fun g F => by
  rcases aN.1 F with ⟨C, hC, rfl⟩
  refine bD.2 (fun x => ?_)
  rcases aN.1 (gV i (fun z => C.compose x.1 z)) with ⟨z, hzK, hcz⟩; rw [aA, ← hcz]
  have o := bH (p := (x.1, z)) (k C hC).1 (k C hC).2 (y x.2) (w (j hzK))
  dsimp only [a1] at o; split_ifs at o
  · rcases mU o with h1 | B
    · rcases aN.1 h1 with ⟨u, hu, hcu⟩
      rw [← hcu]; refine ad.2 (oL (b0 _ ?_))
      simp only [ad, bc, a4] at hu ⊢; rcases hu with h | h
      · exact oR h
      · rcases h with rfl | rfl; exacts [oL rfl, oR (j hzK)]
    · exact ad.2 (oR (bc.2 (oL (a4.1 B))))
  · exact ad.2 (oR (bc.2 (oR o)))
 have v : #l ≤ (#R + 3) ^ #b := by
  rw [ci]
  calc (∏ x : b, #(c x)) ≤ ∏ _x : b, (#R + 3) := ch (fun x _ => by
        have h1 := aw ((insert x.1 R).image some) {some (sr x.1), none}
        rw [bi _ (bn _)] at h1; have B := bP x.1 R; have G := bP (some (sr x.1)) ({none} : Fs _)
        rw [cO] at G; dsimp only [c]; omega)
   _ = (#R + 3) ^ #b := by simp
 exact_mod_cast aa (ai uS) v
private lemma iV {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {R b c : Fs (Fin n)} (o : R ⊆ Eᶜ) (j : b ⊆ Eᶜ) (l : c ⊆ R)
 (d : c.Nonempty) (k : Fs (At n))
 (i : ∀ C ∈ k, C ∈ aq E sr tg ∧ ac E C = R) :
 (#(k.image fun C (w : b) => bu c C w.1) : ℝ) ≤ (↑(#R + 3) : ℝ) ^ #b := by
 classical
 have h := gJ (E := E) (sr := tg) (tg := sr) o j l d
  (k.image aZ) (fun D q => by
   rcases aN.1 q with ⟨C, hC, rfl⟩
   exact ⟨fJ (i C hC).1, (dB E C).trans (i C hC).2⟩)
 rwa [Finset.image_image] at h
private lemma iI {m t i0 b N : ℕ} (V : aG m)
 (i : (↑(t + 3) : ℝ) ≤ (m : ℝ)) (q : (97 / 100 : ℝ) * m ≤ i0)
 (c : (i0 : ℝ) ≤ m) (B : b ≤ m) (hN : N = i0 * b) :
 log (∑ e ∈ range (3 * b * m / 100000 + 1), (choose N e : ℝ) * ↑(t + 2) ^ e) ≤
  (1 / 1000 : ℝ) * b * m * log m := by
 set o := log m; have F : (10 ^ 8 : ℝ) ≤ o := aT V; have j : (0 : ℝ) < m := aV m V; have Y := be V
 have x : log 2 ≤ 1 := by linarith only [bf.2]
 set E := 3 * b * m / 100000; rcases en E with U | k
 · simp only [U, zero_add, Finset.range_one, Finset.sum_singleton, gM,
    pow_zero, dr, mul_one, log_one]; positivity
 · have z : 1 ≤ b := by by_contra h0; simp [show b = 0 by omega, E] at k
   have w : E ≤ N := by
    rw [hN]; have h97 : 97 * m ≤ 100 * i0 := by
     exact_mod_cast (show (97 : ℝ) * m ≤ 100 * (i0 : ℝ) by linarith only [q])
    have O : 100000 * E ≤ 3 * (b * m) := by rw [← bd]; exact eV _ _
    have M : 3 * (b * m) ≤ 100000 * (i0 * b) := by
     calc 3 * (b * m) = b * (3 * m) := by ring
      _ ≤ b * (100000 * i0) := ba b (by omega)
      _ = 100000 * (i0 * b) := by ring
    exact Nat.le_of_mul_le_mul_left (aa O M) (by norm_num)
   have hl := iU (show 2 ≤ t + 2 by omega) k w; have L : (E : ℝ) ≤ (3 / 100000 : ℝ) * b * m := by
    have : (100000 : ℝ) * E ≤ 3 * (b : ℝ) * m := by exact_mod_cast eV (3 * b * m) 100000
    linarith only [this]
   have y : (b : ℝ) * m / 100000 ≤ (E : ℝ) := (aI (by norm_num)).2 (by
     have b3 : 3 * (b * m) < 100000 * (E + 1) := by rw [← bd]; dsimp only [E]; omega
     have l : 100000 ≤ b * m := aa (by omega) (Nat.le_mul_of_pos_left m z)
     exact_mod_cast (by omega : b * m ≤ E * 100000))
   have aS : log ((N : ℝ) / E) ≤ 100000 := by
    have X : (N : ℝ) ≤ (b : ℝ) * m := by rw [hN, aW, bm]; exact ak c (ah _)
    have J : (N : ℝ) / E ≤ 100000 := (aI (by positivity)).2 (by
     have := (aI (by norm_num : (0 : ℝ) < 100000)).1 y
     linarith only [X, this])
    have ab : (0 : ℝ) < N := a2.2 (bC k w); have W := bR (du ab (a2.2 k)); linarith only [W, J]
   have G : log ↑(t + 2) ≤ o := aH (by positivity) (by push_cast at i ⊢; linarith only [i])
   have K : log ↑(E + 1) ≤ 2 * o := by
    have d : (b : ℝ) ≤ m := by exact_mod_cast B
    have l : (10 : ℝ) ≤ m := by exact_mod_cast (show 10 ≤ m by omega)
    have h1 : (b : ℝ) * m ≤ m ^ 2 := by nlinarith only [d, j]
    simpa [log_pow] using aH (aE _)
     (show (↑(E + 1) : ℝ) ≤ (m : ℝ) ^ 2 by push_cast; nlinarith only [L, h1, l])
   have h1 : (E : ℝ) * (1 + log ((N : ℝ) / E) + log ↑(t + 2)) ≤
    (9 / 10000 : ℝ) * ((b : ℝ) * m) * o := by
    have I : 1 + log ((N : ℝ) / E) + log ↑(t + 2) ≤ 100001 + o := by linarith only [aS, G]
    have T : 0 ≤ 1 + log ((N : ℝ) / E) + log ↑(t + 2) :=
     ft (ft ex (bb ((one_le_div (by positivity)).2
      (by exact_mod_cast w)))) (bb (by exact_mod_cast (by omega : 1 ≤ t + 2)))
    have b1 := av L I T (by positivity); have v : 0 ≤ (b : ℝ) * m := by positivity
    nlinarith only [b1, v, F]
   have h2 : (2 : ℝ) * o ≤ (1 / 10000 : ℝ) * ((b : ℝ) * m) * o := by
    have d : (1 : ℝ) ≤ b := by exact_mod_cast z
    have b2 : (20000 : ℝ) ≤ m := by exact_mod_cast (show 20000 ≤ m by omega)
    have v : 20000 ≤ (b : ℝ) * m := by nlinarith only [d, b2]
    nlinarith only [v, F]
   linarith only [hl, h1, K, h2, x]
private lemma iK {m t u i0 q0 pS pP : ℕ} (hm : aG m)
 {c : Si} (hv : c.V m t) (hk : c.a ≤ pS)
 (c3 : (↑(t + 3) : ℝ) ≤ (m : ℝ)) (ho : t ≤ m)
 (c1 : (97 / 100 : ℝ) * m ≤ i0) (O : (i0 : ℝ) ≤ m)
 {BgL BgR LR δ : ℝ} (W : 0 < BgL) (b8 : 0 < BgR)
 (b1 : c.e ≤ i0 * c.k) (b4 : c.f ≤ c.k * i0)
 (c2 : log ↑(t + 3) ≤ LR + δ)
 (cR : log ↑(t + 2) ≤ LR + δ) :
 let Lm := log m; let U := u - i0; let q := (c.w + 4) / 5; let l := (m + 199999) / 200000
 let j := if c.a ≤ m / 400000 then l - c.a else 0; let b := i0 - pS; let o := i0 - pS - pP
 log (bI m t u i0 q0 c pS pP BgL BgR) ≤ (t * log 32 + ((2 * c.w + 2 * q0 : ℕ) : ℝ) * log ↑(m + 1) +
   m * log 4) +
  (((2 * U * t + (c.u + c.v + 2 * c.w - q) * i0 + (c.d + c.w) * t + o : ℕ) : ℝ) * (LR + δ)) +
  log BgL + log BgR +
  (1 / 1000 : ℝ) * ↑(c.v + c.u) * (m : ℝ) * Lm +
  log ((choose (i0 * c.k) c.e : ℝ) * (↑(t + 2) : ℝ) ^ c.e) +
  log ((choose (c.k * i0) c.f : ℝ) * (↑(t + 2) : ℝ) ^ c.f) +
  (↑(U * i0 + U ^ 2) : ℝ) * (LR + δ) +
  ((pS : ℝ) * m + ((c.a * (i0 - l) + (pS - c.a) * (i0 - c.a - j) +
    (i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a)) : ℕ) : ℝ) *
    log ↑(t + 3)) +
  (↑(b ^ 2 - o ^ 2) : ℝ) * (LR + δ) := by
 intro Lm U q l j b o; have hi := be hm
 have d2 : ∀ G N : ℕ, G ≤ t → N = i0 * G → log (∑ e ∈ range (3 * G * m / 100000 + 1),
   (choose N e : ℝ) * ↑(t + 2) ^ e) ≤
  (1 / 1000 : ℝ) * G * m * Lm :=
  fun G _ fx hN => iI hm c3 c1 O (aa fx ho) hN
 have B : (0 : ℝ) < (choose (i0 * c.k) c.e : ℝ) * (↑(t + 2) : ℝ) ^ c.e :=
  ap (a2.2 (eu b1)) (by positivity)
 have M : (0 : ℝ) < (choose (c.k * i0) c.f : ℝ) * (↑(t + 2) : ℝ) ^ c.f :=
  ap (a2.2 (eu b4)) (by positivity)
 have z : (0 : ℝ) < ∑ e ∈ range (3 * c.v * m / 100000 + 1),
  (choose (i0 * c.v) e : ℝ) * (↑(t + 2) : ℝ) ^ e :=
  eB _ _ _
 have L : (0 : ℝ) < ∑ e ∈ range (3 * c.u * m / 100000 + 1),
  (choose (c.u * i0) e : ℝ) * (↑(t + 2) : ℝ) ^ e :=
  eB _ _ _
 have I : ↑(m + 1) * log 2 ≤ (m : ℝ) := by
  have fY : (10 : ℝ) ≤ m := by exact_mod_cast (show 10 ≤ m by omega)
  have c4 := bf.2
  push_cast; nlinarith only [fY, c4]
 have X : log (bI m t u i0 q0 c pS pP BgL BgR) ≤
  (t * log 32 + ((2 * c.w + 2 * q0 : ℕ) : ℝ) * log ↑(m + 1) + m * log 4) +
  (((2 * U * t + (c.u + c.v + 2 * c.w - q) * i0 + (c.d + c.w) * t + o : ℕ) : ℝ) * (LR + δ)) +
  log BgL + log BgR +
  (1 / 1000 : ℝ) * ↑(c.v + c.u) * (m : ℝ) * Lm +
  log ((choose (i0 * c.k) c.e : ℝ) * (↑(t + 2) : ℝ) ^ c.e) +
  log ((choose (c.k * i0) c.f : ℝ) * (↑(t + 2) : ℝ) ^ c.f) +
  (↑(U * i0 + U ^ 2) : ℝ) * (LR + δ) +
  ((pS : ℝ) * m + ((c.a * (i0 - l) + (pS - c.a) * (i0 - c.a - j) +
    (i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a)) : ℕ) : ℝ) *
    log ↑(t + 3)) +
  (↑(b ^ 2 - o ^ 2) : ℝ) * (LR + δ) := by
  unfold bI; have hh : (0 : ℝ) < ↑(t + 2) := aE _; have F : (0 : ℝ) < ↑(t + 3) := aE _
  have b6 : 0 < (2 : ℝ) ^ (m + 1) := ao (by norm_num) _
  have p1 : 0 < (32 : ℝ) ^ t := ao (by norm_num) _
  have p2 : (0 : ℝ) < (↑(m + 1) : ℝ) ^ (2 * c.w + 2 * q0) := ao (aE _) _
  have p3 : 0 < (4 : ℝ) ^ m := ao (by norm_num) _
  have i : ∀ {x y a b : ℝ}, 0 < x → 0 < y →
   log x ≤ a → log y ≤ b → log (x * y) ≤ a + b := fun hx hy ha hb => by
   rw [ax hx.ne' hy.ne']; exact ey ha hb
  have J : 0 < (2 : ℝ) ^ (m + 1) * (↑(t + 3) : ℝ) ^ (i0 - l) := ap b6 (ao F _)
  have Y : 0 < (2 : ℝ) ^ (m + 1) * (↑(t + 3) : ℝ) ^ (i0 - c.a - j) := ap b6 (ao F _)
  have d1 := d2 c.v (i0 * c.v) (by have := hv.2.1; unfold Si.d at this; omega) rfl
  have hd := d2 c.u (c.u * i0) (by have := hv.2.1; unfold Si.d at this; omega) (bm _ _)
  have gL : ∀ e : ℕ, log ((↑(t + 2) : ℝ) ^ e) ≤ (e : ℝ) * (LR + δ) := fun e => by
   rw [aD]; exact ak cR (ah e)
  have b7 : ∀ e : ℕ, log ((↑(t + 3) : ℝ) ^ e) ≤ (e : ℝ) * (LR + δ) := fun e => by
   rw [aD]; exact ak c2 (ah e)
  have dQ := i (ap p1 p2) p3 (i p1 p2 (by rw [aD]) (by rw [aD])) (by rw [aD])
  let e2 := 2 * U * t + (c.u + c.v + 2 * c.w - q) * i0 + (c.d + c.w) * t + o; have p4 := ao hh e2
  have q4 := ap (ap (ap p1 p2) p3) p4; have fB := i (ap (ap p1 p2) p3) p4 dQ (gL e2)
  have fX := i (ap q4 W) b8 (i q4 W fB bh) bh; have q6 := ap (ap q4 W) b8
  have dq := i (ap q6 z) L (i q6 z fX d1) hd; have q8 := ap (ap q6 z) L
  have eM := i (ap q8 B) M (i q8 B dq bh) bh; have gR := ap (ap q8 B) M
  have fQ := ao F (U * i0 + U ^ 2); have hc := i gR fQ eM (b7 (U * i0 + U ^ 2))
  have b2 := ap gR fQ
  have c6 : log (((2 : ℝ) ^ (m + 1) * (↑(t + 3) : ℝ) ^ (i0 - l)) ^ c.a) ≤
   (c.a : ℝ) * ((m : ℝ) + ↑(i0 - l) * log ↑(t + 3)) := by
   rw [aD, ax b6.ne' (ao F _).ne', aD, aD]; exact ak (ey I bh) (ah _)
  have c5 : log (((2 : ℝ) ^ (m + 1) * (↑(t + 3) : ℝ) ^ (i0 - c.a - j)) ^ (pS - c.a)) ≤
   (↑(pS - c.a) : ℝ) * ((m : ℝ) + ↑(i0 - c.a - j) * log ↑(t + 3)) := by
   rw [aD, ax b6.ne' (ao F _).ne', aD, aD]; exact ak (ey I bh) (ah _)
  let K := i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a)
  have b5 : log ((↑(t + 3) : ℝ) ^ K) =
   K * log ↑(t + 3) := aD _ _
  have dp := i (ap (ap b2 (ao J c.a)) (ao Y (pS - c.a))) (ao F K)
   (i (ap b2 (ao J c.a)) (ao Y (pS - c.a)) (i b2 (ao J c.a) hc c6) c5) b5.le
  have hl := ap (ap (ap b2 (ao J c.a)) (ao Y (pS - c.a))) (ao F K)
  have dP := i hl (ao F (b ^ 2 - o ^ 2)) dp (b7 (b ^ 2 - o ^ 2))
  refine dP.trans_eq ?_
  have T : (c.a : ℝ) + ↑(pS - c.a) = (pS : ℝ) := by rw [a7 hk]; ring
  have aS : (c.a : ℝ) * ((m : ℝ) + ↑(i0 - l) * log ↑(t + 3)) + (↑(pS - c.a) : ℝ) *
    ((m : ℝ) + ↑(i0 - c.a - j) * log ↑(t + 3)) +
   ((i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a) : ℕ) : ℝ) * log ↑(t + 3) =
   (pS : ℝ) * m + ((c.a * (i0 - l) + (pS - c.a) * (i0 - c.a - j) +
     (i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a)) : ℕ) : ℝ) *
     log ↑(t + 3) := by
   push_cast; rw [← T]; ring
  have b3 : (1 / 1000 : ℝ) * c.v * m * Lm + (1 / 1000 : ℝ) * c.u * m * Lm =
   (1 / 1000 : ℝ) * ↑(c.v + c.u) * (m : ℝ) * Lm := by push_cast; ring
  rw [← aS, ← b3]; ring
 exact X
private lemma iW {m t u i0 : ℕ} (hm : aG m)
 (b1 : (t : ℝ) ≤ 13 * (m : ℝ) / log m) (M : i0 ≤ u)
 (X : (97 / 100 : ℝ) * m ≤ i0) (F : (i0 : ℝ) ≤ m)
 {b : Si} (N : m - b.k = u + b.d)
 {LR J : ℝ} (K : 99 / 100 * log m ≤ LR)
 (G : LR ≤ 101 / 100 * log m) (O : 0 ≤ J)
 (l : J ≤ (101 / 100 : ℝ) * (log m / 10 ^ 11)) :
 let j := log m; let c := (b.w + 4) / 5
 (((b.u + b.v + 2 * b.w - c) * i0 + (b.d + b.w) * t : ℕ) : ℝ) * (LR + J) +
  (1 / 1000 : ℝ) * ↑(b.v + b.u) * (m : ℝ) * j +
  (b.d : ℝ) * m + 4 * (b.w : ℝ) * m * J ≤
  ((↑(m - b.k) : ℝ) ^ 2 - (↑(u ^ 2) : ℝ)) * LR - (1 / 6 : ℝ) * b.d * m * j := by
 intro j c; have x : (10 ^ 8 : ℝ) ≤ j := aT hm; have i : (0 : ℝ) < m := aV m hm
 have o : 0 ≤ LR := by linarith only [K, x]
 have Y : (((b.u + b.v + 2 * b.w - c) * i0 + (b.d + b.w) * t : ℕ) : ℝ) * (LR + J) +
  (1 / 1000 : ℝ) * ↑(b.v + b.u) * (m : ℝ) * j +
  (b.d : ℝ) * m + 4 * (b.w : ℝ) * m * J ≤
  ((↑(m - b.k) : ℝ) ^ 2 - (↑(u ^ 2) : ℝ)) * LR - (1 / 6 : ℝ) * b.d * m * j := by
  have b7 : (↑(b.u + b.v + 2 * b.w - c) : ℝ) ≤ (9 / 5 : ℝ) * b.d := by
   have c2 : 5 * (b.u + b.v + 2 * b.w - c) ≤ 9 * b.d := by unfold Si.d; dsimp only [c]; omega
   have hr : (5 : ℝ) * ↑(b.u + b.v + 2 * b.w - c) ≤ 9 * (b.d : ℝ) := by exact_mod_cast c2
   linarith only [hr]
  have I : (2 * (b.d : ℝ) * i0) * LR ≤ ((↑(m - b.k) : ℝ) ^ 2 - (↑(u ^ 2) : ℝ)) * LR := by
   refine am ?_ o
   rw [N]; push_cast
   have b6 : (i0 : ℝ) ≤ u := by exact_mod_cast M
   have ab : 0 ≤ (b.d : ℝ) := ah b.d; nlinarith only [b6, ab, aF (b.d : ℝ)]
  have q : (((b.u + b.v + 2 * b.w - c) * i0 : ℕ) : ℝ) * LR -
   (2 * (b.d : ℝ) * i0) * LR ≤ -(19 / 100 : ℝ) * b.d * m * j := by
   rw [aW]
   have h1 : ((↑(b.u + b.v + 2 * b.w - c) : ℝ) - 2 * (b.d : ℝ)) *
    ((i0 : ℝ) * LR) ≤ (-(1 / 5 : ℝ) * b.d) * ((i0 : ℝ) * LR) :=
    am (by linarith only [b7]) (al (ah _) o)
   have T : 0 ≤ j := by linarith only [x]
   have y : 0 < j := by linarith only [x]
   have B : (0 : ℝ) ≤ b.d := ah b.d
   have h2 : ((97 / 100 : ℝ) * m) * ((99 / 100 : ℝ) * j) ≤ (i0 : ℝ) * LR :=
    av X K (al (by norm_num) T) (ah _)
   have h3 := mul_le_mul_of_nonpos_left h2 (show -(1 / 5 : ℝ) * b.d ≤ 0 by linarith only [B])
   have b5 : 0 ≤ (b.d : ℝ) * m * j := al (al B i.le) T; linarith only [h1, h3, b5]
  have y : 0 < j := by linarith only [x]
  have B : (0 : ℝ) ≤ b.d := ah b.d
  have V : (((b.d + b.w) * t : ℕ) : ℝ) * (LR + J) ≤ (1 / 1000 : ℝ) * b.d * m * j := by
   have b8 : b.d + b.w ≤ 2 * b.d := by unfold Si.d; omega
   have W : (↑(b.d + b.w) : ℝ) ≤ 2 * (b.d : ℝ) := by simpa only [aW, bM] using (aU (α := ℝ)).2 b8
   have c1 : LR + J ≤ 2 * j := by linarith only [G, l, x]
   rw [aW]; have U : 0 ≤ 2 * (b.d : ℝ) := al (by norm_num) B
   have b2 : 0 ≤ 13 * (m : ℝ) / j := a5 (al (by norm_num) i.le) y.le
   calc (↑(b.d + b.w) : ℝ) * t * (LR + J)
        ≤ (2 * (b.d : ℝ)) * (13 * (m : ℝ) / j) * (2 * j) := av (av W b1 (ah t) U)
           c1 (by linarith only [o, O]) (al U b2)
    _ = 52 * ((b.d : ℝ) * m) := by field_simp; ring
    _ ≤ (1 / 1000 : ℝ) * b.d * m * j := by have z := al (ah b.d) i.le; nlinarith only [z, x]
  have L : (((b.u + b.v + 2 * b.w - c) * i0 : ℕ) : ℝ) * J +
   4 * (b.w : ℝ) * m * J ≤ (1 / 1000 : ℝ) * b.d * m * j := by
   rw [aW]; have W : (b.w : ℝ) ≤ b.d := aU.2 (by unfold Si.d; omega); have z := al B i.le
   have h1 : (↑(b.u + b.v + 2 * b.w - c) : ℝ) * i0 + 4 * (b.w : ℝ) * m ≤ 6 * (b.d : ℝ) * m := by
    have c3 := av b7 F (ah _) (al (by norm_num) B); have c4 := am W i.le; linarith only [c3, z, c4]
   rw [← add_mul]
   calc _ ≤ (6 * (b.d : ℝ) * m) * ((101 / 100 : ℝ) * (j / 10 ^ 11)) :=
         av h1 l O (by linarith only [z])
    _ ≤ (1 / 1000 : ℝ) * b.d * m * j := by nlinarith only [z, x]
  have aS : (↑(b.v + b.u) : ℝ) ≤ (b.d : ℝ) := aU.2 (by unfold Si.d; omega)
  have b3 : 0 ≤ (b.d : ℝ) * m * j := al (al B i.le) y.le; have h1 := am aS (al i.le (ar hm).le)
  have b4 : (b.d : ℝ) * m ≤ (1 / 1000 : ℝ) * b.d * m * j := by
   have z := al (ah b.d) i.le; nlinarith only [z, x]
  push_cast at V L q I h1 ⊢
  linarith only [I, q, V, L, h1, b4, b3]
 exact Y
private lemma gF {m t u i0 q0 : ℕ} (hm : aG m)
 (K : (t : ℝ) ≤ 13 * (m : ℝ) / log m)
 (hu : u = m - t) (c4 : 98 * u < 100 * i0) (I : i0 ≤ u)
 {c : Si} (hv : c.V m t)
 (hk : q0 = if c.d = 0 then 0 else ceil (800000 * log m))
 {pS pP : ℕ} (hd : c.a ≤ pS) (hpR : c.b ≤ pS)
 (_hp_sum : pS ≤ c.a + c.b) (b7 : pS ≤ i0)
 (pL : pP ≤ 2 * q0 + 2 * c.w) (h0 : pP ≤ i0 - pS)
 {hf hq : ℝ} (hK : 0 < hf) (hL : 0 < hq)
 (c3 : c.e ≤ i0 * c.k) (dp : c.f ≤ c.k * i0)
 {LR G : ℝ} (O : 99 / 100 * log m ≤ LR)
 (b3 : LR ≤ 101 / 100 * log m)
 (L : 0 ≤ G) (hY : G ≤ log (log m) + 40)
 (ab : log ↑(t + 3) ≤ LR + G) :
 let l := i0 - pS - pP; let q := log m
 log (bI m t u i0 q0 c pS pP hf hq) + ((l * (l - 1) : ℕ) : ℝ) * LR ≤
  (↑(m - c.k) : ℝ) ^ 2 * LR + log hf + log hq +
   log ((choose (i0 * c.k) c.e : ℝ) * (↑(t + 2) : ℝ) ^ c.e) +
   log ((choose (c.k * i0) c.f : ℝ) * (↑(t + 2) : ℝ) ^ c.f) -
   (1 / 6 : ℝ) * c.d * m * q -
   (1 / 10 ^ 12 : ℝ) * ↑(c.a + c.b) * (m : ℝ) * q +
   4 * (q0 : ℝ) * m * G + (m : ℝ) * G + 4 * (m : ℝ) := by
 intro l q; have ha : (10 ^ 24 : ℝ) ≤ q := hm; have y : (10 ^ 8 : ℝ) ≤ q := aT hm
 have : 0 < q := bC (by norm_num) y; have hLL : log q ≤ q / 10 ^ 11 := eS hm
 have o : (0 : ℝ) < m := aV m hm; have h6 := be hm
 have x : G ≤ (101 / 100 : ℝ) * (q / 10 ^ 11) := by linarith
 have ih : log 2 ≤ 1 := by linarith only [bf.2]
 have Y : (↑(t + 3) : ℝ) ≤ (m : ℝ) := dT hm (by omega) K; have hz : t ≤ m := by
  have : (t : ℝ) ≤ m := aa (by push_cast; linarith) Y; exact_mod_cast this
 have hZ : log ↑(t + 3) ≤ q := aH (aE _) Y
 have ho : log ↑(t + 2) ≤ LR + G := aa (aH (aE _) (by push_cast; linarith)) ab
 have hw : 0 ≤ log ↑(t + 3) := bb (by push_cast; linarith)
 have hx : 0 ≤ log ↑(t + 2) := bb (by push_cast; linarith); have b8 : (97 / 100 : ℝ) * m ≤ i0 := by
  have jY : (u : ℝ) = m - (t : ℝ) := by rw [hu]; exact a7 hz
  have ht : (t : ℝ) ≤ (1 / 1000 : ℝ) * m := aa K ((aI (by linarith)).2
    (by calc 13 * (m : ℝ) = (m : ℝ) * 13 := by ring
     _ ≤ (m : ℝ) * ((1 / 1000 : ℝ) * q) := ak (by linarith) o.le
     _ = _ := by ring))
  have h98 : (98 : ℝ) * u ≤ 100 * (i0 : ℝ) := by exact_mod_cast c4.le
  linarith
 have v : (i0 : ℝ) ≤ m := by exact_mod_cast aa I (hu ▸ bk m t)
 set J := u - i0; set jM := (c.w + 4) / 5; set j := (m + 199999) / 200000
 set i := if c.a ≤ m / 400000 then j - c.a else 0; set b := i0 - pS
 have T := iK (u := u) (q0 := q0) (pP := pP) hm hv hd Y hz b8 v hK hL c3 dp ab ho
 have c5 : m - c.k = u + c.d := by have := hv.2.1; omega
 have b1 : u = i0 + J := by omega
 have fQ : i0 = b + pS := by omega
 have eM : b = l + pP := by omega
 have e2 : 0 ≤ LR := by linarith
 have fX : t * log 32 + ((2 * c.w + 2 * q0 : ℕ) : ℝ) * log ↑(m + 1) + m * log 4 ≤
  4 * (m : ℝ) + c.d * (m : ℝ) := by
  have N : log ↑(m + 1) ≤ 2 * q := by
   have hB : (10 : ℝ) ≤ m := by exact_mod_cast (show 10 ≤ m by omega)
   simpa [log_pow] using aH (aE _)
    (show (↑(m + 1) : ℝ) ≤ (m : ℝ) ^ 2 by push_cast; nlinarith only [hB])
  have hG : t * log 32 ≤ (m : ℝ) := by
   have jL : log 32 ≤ 5 := by rw [show (32 : ℝ) = 2 ^ 5 by norm_num, aD]; norm_num; linarith [bf.2]
   calc t * log 32 ≤ (13 * (m : ℝ) / q) * 5 :=
         av K jL (bb (by norm_num)) (by positivity)
    _ = 65 * (m : ℝ) / q := by ring
    _ ≤ (m : ℝ) := (aI (ar hm)).2 (by nlinarith only [y, o])
  have jK : m * log 4 ≤ 2 * (m : ℝ) := by
   have h4 : log 4 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, aD]; norm_num; linarith [bf.2]
   linarith [ak h4 o.le]
  have X : (2 * (q0 : ℝ)) * log ↑(m + 1) ≤ m := by
   have hs : (q0 : ℝ) ≤ 800001 * q := by
    rw [hk]; split_ifs
    · rw [bs]; positivity
    · have h1 := (cx (al (by norm_num : (0 : ℝ) ≤ 800000) (ar hm).le)).le; linarith only [h1, y]
   have W : 0 ≤ log ↑(m + 1) := bb (by push_cast; norm_num)
   calc (2 * (q0 : ℝ)) * log ↑(m + 1)
        ≤ (2 * (800001 * q)) * (2 * q) := av (by linarith only [hs]) N W (by positivity)
    _ = 3200004 * q ^ 2 := by ring
    _ ≤ q ^ 3 := by nlinarith only [y, aF q]
    _ ≤ (m : ℝ) := bE hm 3 (by omega)
  have aS : (2 * (c.w : ℝ)) * log ↑(m + 1) ≤ (c.d : ℝ) * m := by
   have hN : (c.w : ℝ) ≤ c.d := by exact_mod_cast (by unfold Si.d; omega)
   have hC : 4 * q ≤ (m : ℝ) := by have h2 := bE hm 2 (by omega); nlinarith only [h2, y]
   have W : 0 ≤ log ↑(m + 1) := bb (by push_cast; norm_num)
   calc (2 * (c.w : ℝ)) * log ↑(m + 1)
        ≤ (2 * (c.d : ℝ)) * (2 * q) := av (by linarith only [hN]) N W (by positivity)
    _ = (c.d : ℝ) * (4 * q) := by ring
    _ ≤ (c.d : ℝ) * m := ak hC (ah _)
  have dq : ((2 * c.w + 2 * q0 : ℕ) : ℝ) * log ↑(m + 1) = (2 * (c.w : ℝ)) * log ↑(m + 1) +
    (2 * (q0 : ℝ)) * log ↑(m + 1) := by push_cast; ring
  linarith only [dq, hG, jK, X, aS]
 have gL : ((2 * J * t : ℕ) : ℝ) * (LR + G) + (↑(J * i0 + J ^ 2) : ℝ) * (LR + G) ≤
  ((↑(u ^ 2) : ℝ) - (↑(i0 ^ 2) : ℝ)) * LR := by
  have hb : (↑(u ^ 2) : ℝ) - (↑(i0 ^ 2) : ℝ) = 2 * (J : ℝ) * i0 + (J : ℝ) ^ 2 := by
   rw [b1]; push_cast; ring
  rw [hb]; push_cast
  suffices h : (2 * (t : ℝ) + i0 + (J : ℝ)) * (LR + G) ≤ (2 * (i0 : ℝ) + (J : ℝ)) * LR by
   have hE := ak h (ah J)
   have hD : (J : ℝ) * ((2 * (t : ℝ) + i0 + (J : ℝ)) * (LR + G)) =
    2 * (J : ℝ) * t * (LR + G) + ((J : ℝ) * i0 + (J : ℝ) ^ 2) * (LR + G) :=
    by ring
   have hP : (J : ℝ) * ((2 * (i0 : ℝ) + (J : ℝ)) * LR) =
    (2 * (J : ℝ) * i0 + (J : ℝ) ^ 2) * LR := by ring
   linarith only [hE, hD, hP]
  have hp : 2 * (t : ℝ) ≤ (1 / 100 : ℝ) * m :=
   calc 2 * (t : ℝ) ≤ 2 * (13 * (m : ℝ) / q) := by linarith only [K]
    _ = 26 * (m : ℝ) / q := by ring
    _ ≤ (1 / 100 : ℝ) * m := (aI (ar hm)).2 (by nlinarith only [y, o])
  have h8 : (i0 : ℝ) + (J : ℝ) ≤ m := by
   have : u ≤ m := hu ▸ bk m t; have : (i0 : ℝ) + (J : ℝ) = u := by exact_mod_cast b1.symm
   linarith [show (u : ℝ) ≤ m by exact_mod_cast ‹u ≤ m›]
  have h1 : (2 * (t : ℝ) - (i0 : ℝ)) * LR ≤ -(9 / 10 : ℝ) * m * q := by
   have : 2 * (t : ℝ) - (i0 : ℝ) ≤ -(95 / 100 : ℝ) * m := by linarith
   calc (2 * (t : ℝ) - (i0 : ℝ)) * LR
        ≤ (-(95 / 100 : ℝ) * m) * LR := am this e2
    _ ≤ (-(95 / 100 : ℝ) * m) * ((99 / 100 : ℝ) * q) := mul_le_mul_of_nonpos_left O (by linarith)
    _ ≤ -(9 / 10 : ℝ) * m * q := by nlinarith only [o, y]
  have h2 : (2 * (t : ℝ) + i0 + (J : ℝ)) * G ≤ (1 / 10 : ℝ) * m * q := by
   calc _ ≤ (2 * (m : ℝ)) * ((1 / 100 : ℝ) * q) :=
         av (by linarith only [hp, h8, o]) (by linarith only [x, y]) L (by positivity)
    _ ≤ (1 / 10 : ℝ) * m * q := by nlinarith only [o, y]
  have hQ : (2 * (t : ℝ) + i0 + (J : ℝ)) * (LR + G) - (2 * (i0 : ℝ) + (J : ℝ)) * LR =
   (2 * (t : ℝ) - (i0 : ℝ)) * LR + (2 * (t : ℝ) + i0 + (J : ℝ)) * G := by ring
  have jX : 0 ≤ (m : ℝ) * q := al o.le (by linarith only [y]); linarith only [hQ, h1, h2, jX]
 have fY : (pS : ℝ) * m + ((c.a * (i0 - j) + (pS - c.a) * (i0 - c.a - i) +
   (i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a)) : ℕ) : ℝ) *
   log ↑(t + 3) ≤
  ((↑(i0 ^ 2) : ℝ) - (↑(b ^ 2) : ℝ)) * LR - (1 / 10 ^ 12 : ℝ) * ↑(c.a + c.b) * (m : ℝ) * q := by
  have hh : j ≤ i0 := by
   have : (97 : ℝ) * m ≤ 100 * (i0 : ℝ) := by linarith
   have : 97 * m ≤ 100 * i0 := by exact_mod_cast this
   dsimp only [j]; omega
  have d2 : i ≤ i0 - c.a := by dsimp only [i]; split_ifs <;> omega
  have c1 : c.a * i0 + (pS - c.a) * (i0 - c.a) ≤ i0 ^ 2 - b ^ 2 := by
   have h1 : b ^ 2 + c.a * i0 + (pS - c.a) * (i0 - c.a) ≤ i0 ^ 2 := by
    have jO : b ≤ i0 - c.a := by omega
    calc b ^ 2 + c.a * i0 + (pS - c.a) * (i0 - c.a)
         = b * b + (pS - c.a) * (i0 - c.a) + c.a * i0 := by ring
     _ ≤ b * (i0 - c.a) + (pS - c.a) * (i0 - c.a) + c.a * i0 := dm (dm (ba b jO) _) _
     _ = (i0 - c.a) * (i0 - c.a) + c.a * i0 := by
       rw [← fs, show b + (pS - c.a) = i0 - c.a by omega]
     _ ≤ (i0 - c.a) * i0 + c.a * i0 := dm (ba _ (bk _ _)) _
     _ = i0 ^ 2 := by rw [← fs, f3 (aa hd b7), sq]
   omega
  have U : ((c.a * (i0 - j) + (pS - c.a) * (i0 - c.a - i) +
   (i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a)) : ℕ) : ℝ) =
   ((↑(i0 ^ 2) : ℝ) - (↑(b ^ 2) : ℝ)) - ((c.a : ℝ) * j + ↑(pS - c.a) * (i : ℝ)) := by
   have he : b ^ 2 ≤ i0 ^ 2 := bw (bk _ _) 2; have h1 : c.a * (i0 - j) + c.a * j = c.a * i0 := by
    rw [← Nat.mul_add, f3 hh]
   have h2 : (pS - c.a) * (i0 - c.a - i) + (pS - c.a) * i = (pS - c.a) * (i0 - c.a) := by
    rw [← Nat.mul_add, f3 d2]
   have hnat : (c.a * (i0 - j) + (pS - c.a) * (i0 - c.a - i) +
    (i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a))) +
    (c.a * j + (pS - c.a) * i) + b ^ 2 = i0 ^ 2 := by
    have jW : c.a * (i0 - j) + (pS - c.a) * (i0 - c.a - i) + (c.a * j + (pS - c.a) * i) =
     c.a * i0 + (pS - c.a) * (i0 - c.a) := by
     calc _ = (c.a * (i0 - j) + c.a * j) +
           ((pS - c.a) * (i0 - c.a - i) + (pS - c.a) * i) := by ring
      _ = _ := by rw [h1, h2]
    have hA : c.a * i0 + (pS - c.a) * (i0 - c.a) ≤ i0 ^ 2 - b ^ 2 := c1
    calc (c.a * (i0 - j) + (pS - c.a) * (i0 - c.a - i) +
          (i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a))) +
          (c.a * j + (pS - c.a) * i) + b ^ 2
         = (c.a * (i0 - j) + (pS - c.a) * (i0 - c.a - i) +
           (c.a * j + (pS - c.a) * i)) +
           (i0 ^ 2 - b ^ 2 - (c.a * i0 + (pS - c.a) * (i0 - c.a))) + b ^ 2 := by
           rw [Nat.sub_sub (i0 ^ 2 - b ^ 2)]; ring
     _ = i0 ^ 2 - b ^ 2 + b ^ 2 := by rw [jW, f7 hA]
     _ = i0 ^ 2 := f3 he
   have hr : ((c.a * (i0 - j) + (pS - c.a) * (i0 - c.a - i) +
    (i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a)) : ℕ) : ℝ) +
    ((c.a : ℝ) * j + ↑(pS - c.a) * (i : ℝ)) +
    (↑(b ^ 2) : ℝ) = (↑(i0 ^ 2) : ℝ) := by exact_mod_cast hnat
   linarith only [hr]
  have B : 0 ≤ (c.a : ℝ) * j + ↑(pS - c.a) * (i : ℝ) := by positivity
  have b4 : 0 ≤ ((↑(i0 ^ 2) : ℝ) - (↑(b ^ 2) : ℝ)) - ((c.a : ℝ) * j + ↑(pS - c.a) * (i : ℝ)) := by
   rw [← U]; positivity
  have b2 : ((c.a * (i0 - j) + (pS - c.a) * (i0 - c.a - i) +
   (i0 ^ 2 - b ^ 2 - c.a * i0 - (pS - c.a) * (i0 - c.a)) : ℕ) : ℝ) * log ↑(t + 3) ≤
   ((↑(i0 ^ 2) : ℝ) - (↑(b ^ 2) : ℝ)) * LR + ((↑(i0 ^ 2) : ℝ) - (↑(b ^ 2) : ℝ)) * G -
    ((c.a : ℝ) * j + ↑(pS - c.a) * (i : ℝ)) * LR := by
   rw [U]; have jN := ak ab b4; have jU := al B L; linarith only [jN, jU]
  have b6 : (m : ℝ) / 200000 ≤ (j : ℝ) := by
   rw [aI (by norm_num)]; exact_mod_cast (show m ≤ (m + 199999) / 200000 * 200000 by omega)
  by_cases d1 : c.a ≤ m / 400000
  · have dQ : (m : ℝ) / 400000 ≤ (i : ℝ) := by
     have : m ≤ 400000 * (j - c.a) := by dsimp only [j]; omega
     simp only [i, cn d1]; rw [aI (by norm_num)]
     exact_mod_cast (by linarith : m ≤ (j - c.a) * 400000)
    have z : ((pS : ℝ) * ((m : ℝ) / 400000)) * ((99 / 100 : ℝ) * q) ≤
     ((c.a : ℝ) * j + ↑(pS - c.a) * (i : ℝ)) * LR := by
     have h1 : (pS : ℝ) * ((m : ℝ) / 400000) ≤ (c.a : ℝ) * j + ↑(pS - c.a) * (i : ℝ) := by
      have hj : (m : ℝ) / 400000 ≤ (m : ℝ) / 200000 := by linarith only [o]
      have jP := ak (aa hj b6) (ah c.a); have jT := ak dQ (ah (pS - c.a))
      have hl : (pS : ℝ) * ((m : ℝ) / 400000) = (c.a : ℝ) * ((m : ℝ) / 400000) +
        (↑(pS - c.a) : ℝ) * ((m : ℝ) / 400000) := by
       rw [← add_mul, a7 hd]; ring
      linarith only [jP, jT, hl]
     exact av h1 O (by positivity) B
    have F : ((↑(i0 ^ 2) : ℝ) - (↑(b ^ 2) : ℝ)) * G ≤
     (2 * (pS : ℝ) * m) * ((101 / 100 : ℝ) * (q / 10 ^ 11)) := by
     have h1 : (↑(i0 ^ 2) : ℝ) - (↑(b ^ 2) : ℝ) ≤ 2 * (pS : ℝ) * m := by
      have : i0 ^ 2 - b ^ 2 ≤ 2 * pS * i0 := by rw [fQ]; ring_nf; omega
      have h2 : i0 ^ 2 - b ^ 2 ≤ 2 * pS * m := aa this (ba _ (aa I (hu ▸ bk m t)))
      have he : b ^ 2 ≤ i0 ^ 2 := bw (bk _ _) 2; rw [← a7 he]; exact_mod_cast h2
     exact av h1 x L (by positivity)
    have hy : (↑(c.a + c.b) : ℝ) ≤ 2 * (pS : ℝ) := by exact_mod_cast (by omega)
    have hU : 0 ≤ (pS : ℝ) * m := by positivity
    have hF : 0 ≤ (pS : ℝ) * m * q := by positivity
    have hS : (pS : ℝ) * m + (2 * (pS : ℝ) * m) * ((101 / 100 : ℝ) * (q / 10 ^ 11)) +
     (1 / 10 ^ 12 : ℝ) * (2 * (pS : ℝ)) * (m : ℝ) * q ≤
     ((pS : ℝ) * ((m : ℝ) / 400000)) * ((99 / 100 : ℝ) * q) := by
     nlinarith only [hU, hF, y]
    have hmon : (1 / 10 ^ 12 : ℝ) * ↑(c.a + c.b) * (m : ℝ) * q ≤
     (1 / 10 ^ 12 : ℝ) * (2 * (pS : ℝ)) * (m : ℝ) * q := by
     have h' : 0 ≤ (m : ℝ) * q := by positivity
     nlinarith only [hy, h']
    linarith only [b2, z, F, hS, show (1 / 10 ^ 12 : ℝ) * ↑(c.a + c.b) * (m : ℝ) * q ≤
      (1 / 10 ^ 12 : ℝ) * (2 * (pS : ℝ)) * (m : ℝ) * q from by
      nlinarith only [hy, al o.le (show (0 : ℝ) ≤ q by linarith only [y])]]
  · have fx : (m : ℝ) / 400000 ≤ (c.a : ℝ) := by
     have jJ : m ≤ c.a * 400000 := by omega
     rw [aI (by norm_num)]; exact_mod_cast jJ
    have z : ((99 / 100 : ℝ) / (8 * 10 ^ 10)) * (m : ℝ) ^ 2 * q ≤
     ((c.a : ℝ) * j + ↑(pS - c.a) * (i : ℝ)) * LR := by
     have h1 : (m : ℝ) ^ 2 / (8 * 10 ^ 10) ≤ (c.a : ℝ) * j + ↑(pS - c.a) * (i : ℝ) := by
      have jG := av fx b6 (by positivity) (ah _)
      have h3 : (0 : ℝ) ≤ (↑(pS - c.a) : ℝ) * i := by positivity
      have jV : ((m : ℝ) / 400000) * ((m : ℝ) / 200000) = (m : ℝ) ^ 2 / (8 * 10 ^ 10) := by ring
      linarith only [jG, h3, jV]
     calc ((99 / 100 : ℝ) / (8 * 10 ^ 10)) * (m : ℝ) ^ 2 * q
          = ((m : ℝ) ^ 2 / (8 * 10 ^ 10)) * ((99 / 100 : ℝ) * q) := by ring
      _ ≤ _ := av h1 O (by positivity) B
    have F : ((↑(i0 ^ 2) : ℝ) - (↑(b ^ 2) : ℝ)) * G ≤
     (m : ℝ) ^ 2 * ((101 / 100 : ℝ) * (q / 10 ^ 11)) := by
     have h1 : (↑(i0 ^ 2) : ℝ) - (↑(b ^ 2) : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h5 : (i0 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := bo (ah _) v 2; have jH : (0 : ℝ) ≤ ↑(b ^ 2) := ah _
      rw [ce i0 2]; linarith only [h5, jH]
     exact av h1 x L (aF _)
    have jR : (pS : ℝ) * m ≤ m ^ 2 := by
     have hM : (pS : ℝ) ≤ m := aa (by exact_mod_cast b7) v
     calc (pS : ℝ) * m ≤ (m : ℝ) * m :=
           am hM o.le
      _ = (m : ℝ) ^ 2 := (sq _).symm
    have c6 : (↑(c.a + c.b) : ℝ) * m ≤ 2 * (m : ℝ) ^ 2 := by
     have h' : (↑(c.a + c.b) : ℝ) ≤ 2 * (m : ℝ) := by
      have := hv.2.2.2.2; exact_mod_cast (show c.a + c.b ≤ 2 * m by omega)
     nlinarith only [h', o]
    have jS : (1 / 10 ^ 12 : ℝ) * ↑(c.a + c.b) * (m : ℝ) * q ≤
     (2 / 10 ^ 12 : ℝ) * m ^ 2 * q := by nlinarith only [c6, y]
    have hX : (m : ℝ) ^ 2 ≤ (1 / 10 ^ 20 : ℝ) * ((m : ℝ) ^ 2 * q) := by
     nlinarith only [ha, aF (m : ℝ)]
    have hg : 0 ≤ (m : ℝ) ^ 2 * q := al (aF (m : ℝ)) (by linarith only [y])
    have gR : (m : ℝ) ^ 2 * ((101 / 100 : ℝ) * (q / 10 ^ 11)) =
     ((101 / 100 : ℝ) / 10 ^ 11) * ((m : ℝ) ^ 2 * q) := by ring
    have hi : ((99 / 100 : ℝ) / (8 * 10 ^ 10)) * (m : ℝ) ^ 2 * q =
     ((99 / 100 : ℝ) / (8 * 10 ^ 10)) * ((m : ℝ) ^ 2 * q) := by ring
    have fB : (2 / 10 ^ 12 : ℝ) * m ^ 2 * q = (2 / 10 ^ 12 : ℝ) * ((m : ℝ) ^ 2 * q) := by ring
    linarith only [b2, z, hi, F, gR, jR, jS, fB, hX, hg]
 have M : (↑(b ^ 2 - l ^ 2) : ℝ) * (LR + G) + (l : ℝ) * (LR + G) + ((l * (l - 1) : ℕ) : ℝ) * LR ≤
  (↑(b ^ 2) : ℝ) * LR + 4 * (q0 : ℝ) * m * G + 4 * (c.w : ℝ) * m * G + (m : ℝ) * G := by
  have hR : l ^ 2 ≤ b ^ 2 := bw (bk _ _) 2
  have hc : ((l : ℝ) + ((l * (l - 1) : ℕ) : ℝ)) * LR = (↑(l ^ 2) : ℝ) * LR := by
   congr 1
   have : l + l * (l - 1) = l ^ 2 := by
    cases h : l with | zero => simp | succ k => simp [sq, Nat.mul_succ, Nat.add_comm]
   exact_mod_cast this
  have dP : (↑(b ^ 2 - l ^ 2) : ℝ) ≤ (4 * (q0 : ℝ) + 4 * (c.w : ℝ)) * (m : ℝ) := by
   have h1 : b ^ 2 - l ^ 2 ≤ 2 * pP * b := by rw [eM]; ring_nf; omega
   have jQ : b ≤ m := aa (bk _ _) (aa I (hu ▸ bk m t))
   have h2 : b ^ 2 - l ^ 2 ≤ (4 * q0 + 4 * c.w) * m := aa h1 (cA (by omega) jQ); exact_mod_cast h2
  have hW : (l : ℝ) ≤ m := aa (by exact_mod_cast (show l ≤ i0 by omega)) v; have h1 := am dP L
  have h2 := am hW L; rw [a7 hR] at h1 ⊢; linarith only [hc, h1, h2]
 have c2 := iW hm K I b8 v c5 O b3 L x
 push_cast at T fX gL fY M c2 ⊢
 linarith only [T, fX, gL, fY, M, c2]
private lemma gB {m t u i0 q0 : ℕ} (x : aG m)
 (B : (t : ℝ) ≤ 13 * (m : ℝ) / log m)
 (hu : u = m - t) (I : 98 * u < 100 * i0) (J : i0 ≤ u)
 {c : Si} (hv : c.V m t)
 (q : (2 / 5 : ℝ) * m / log m ≤ c.k)
 (o : q0 = if c.d = 0 then 0 else ceil (800000 * log m))
 {pS pP : ℕ} (cR : c.a ≤ pS) (b7 : c.b ≤ pS)
 (K : pS ≤ c.a + c.b) (U : pS ≤ i0)
 (pL : pP ≤ 2 * q0 + 2 * c.w) (L : pP ≤ i0 - pS)
 {O Y : ℝ} (b1 : 0 < O) (b2 : 0 < Y)
 (G : c.e ≤ i0 * c.k) (M : c.f ≤ c.k * i0) :
 let F := i0 - pS - pP; let i := log m
 log (bI m t u i0 q0 c pS pP O Y) + ((F * (F - 1) : ℕ) : ℝ) * log c.k ≤
  log (au m : ℝ) + log O + log Y + log ((choose (i0 * c.k) c.e : ℝ) * (↑(t + 2) : ℝ) ^ c.e) +
   log ((choose (c.k * i0) c.f : ℝ) * (↑(t + 2) : ℝ) ^ c.f) -
   (1 / 7 : ℝ) * c.d * m * i -
   (1 / 10 ^ 12 : ℝ) * ↑(c.a + c.b) * (m : ℝ) * i +
   5 * (m : ℝ) := by
 intro F i; have hLm : (10 ^ 8 : ℝ) ≤ i := aT x; have hLL : log i ≤ i / 5000 := c7 x
 have v : (0 : ℝ) < m := aV m x; have j : (0 : ℝ) < c.k := by exact_mod_cast hv.1
 have aS : c.k ≤ m := by
  have c3 : (t : ℝ) ≤ m := aa B ((aI (by linarith)).2
   (by calc 13 * (m : ℝ) = (m : ℝ) * 13 := by ring
    _ ≤ (m : ℝ) * i := ak (by linarith) v.le))
  have : t ≤ m := by exact_mod_cast c3
  have := hv.2.1; omega
 set y := (↑(c.d + 3) : ℝ) / c.k; have X : (99 / 100 : ℝ) * i ≤ log c.k := by
  have h1 := aH (by positivity) q
  rw [cg (by positivity) (by linarith), ax (by norm_num) v.ne'] at h1
  have h25 : -1 ≤ log (2 / 5 : ℝ) := by
   have : exp (-1) ≤ 2 / 5 := by rw [exp_neg, inv_le_comm₀ (a3 1) (by norm_num)]; linarith [eo ex]
   exact (le_log_iff_exp_le (by norm_num)).2 this
  linarith
 have W : log ↑(t + 3) ≤ log c.k + y := by
  have h1 : (↑(t + 3) : ℝ) = (c.k : ℝ) * (1 + y) := by
   dsimp [y]; rw [← hv.2.1]; field_simp; push_cast; ring
  rw [h1, ax j.ne' (by positivity)]; linarith [bR (show 0 < 1 + y by positivity)]
 have N : y ≤ log i + 40 := by
  have T : (↑(c.d + 3) : ℝ) ≤ 14 * (m : ℝ) / i := by
   have h3 : 3 ≤ (m : ℝ) / i := (aK (ar x)).2 (by linarith only [bY x, aT x])
   have : (c.d : ℝ) ≤ t := by exact_mod_cast (by have := hv.2.1; omega)
   have : 13 * (m : ℝ) / i + (m : ℝ) / i = 14 * (m : ℝ) / i := by ring
   push_cast; linarith
  have h35 : y ≤ 35 := by
   dsimp [y]; rw [aI j]
   calc (↑(c.d + 3) : ℝ) ≤ 14 * (m : ℝ) / i := T
    _ = ((2 / 5 : ℝ) * m / i) * 35 := by ring
    _ ≤ (c.k : ℝ) * 35 := am q (by norm_num)
    _ = 35 * (c.k : ℝ) := bm _ _
  linarith [cP x]
 have z : log c.k ≤ (101 / 100 : ℝ) * i := aa (aH j (aU.2 aS)) (by linarith)
 have c2 := gF x B hu I J hv o cR b7 K U pL L b1 b2 G M X z (by positivity) N W
 have b8 := fN hv.1 aS; have l : (m : ℝ) / c.k ≤ (5 / 2 : ℝ) * i := by
  rw [aI j]; have := (aI (ar x)).1 q; linarith
 have c5 : 4 * (q0 : ℝ) * m * y ≤ (c.d : ℝ) * m := by
  rcases en c.d with c1 | b3
  · simp [o, c1]
  · have c4 : (q0 : ℝ) ≤ 800001 * i := by
     rw [o, bX b3.ne']; have := (cx (al (by norm_num : (0 : ℝ) ≤ 800000) (ar x).le)).le; linarith
    have b5 : (↑(c.d + 3) : ℝ) ≤ 4 * (c.d : ℝ) := by
     have : (1 : ℝ) ≤ c.d := by exact_mod_cast b3
     push_cast; linarith
    calc 4 * (q0 : ℝ) * m * y
         = 4 * (q0 : ℝ) * ↑(c.d + 3) * ((m : ℝ) / c.k) := by dsimp [y]; ring
     _ ≤ 4 * (800001 * i) * (4 * (c.d : ℝ)) * ((5 / 2 : ℝ) * i) :=
       av (av (by linarith) b5 (by positivity) (by positivity)) l (by positivity) (by positivity)
     _ = (c.d : ℝ) * (32000040 * i ^ 2) := by ring
     _ ≤ (c.d : ℝ) * m := ak
       (aa (by nlinarith [show (0 : ℝ) ≤ i ^ 2 by positivity]) (bE x 3 (by omega))) (ah _)
 have c6 : (m : ℝ) * y ≤ (c.d : ℝ) * m + m := by
  have b6 : 8 * i ≤ (m : ℝ) := by linarith only [bY x, aT x]
  calc (m : ℝ) * y = (↑(c.d + 3) : ℝ) * ((m : ℝ) / c.k) := by dsimp [y]; ring
   _ ≤ ((c.d : ℝ) + 3) * ((5 / 2 : ℝ) * i) := by push_cast; exact ak l (by positivity)
   _ = (c.d : ℝ) * ((5 / 2 : ℝ) * i) + (15 / 2 : ℝ) * i := by ring
   _ ≤ (c.d : ℝ) * m + m := ey
     (ak (by linarith) (ah _)) (by linarith)
 have b4 : 2 * (c.d : ℝ) * m ≤ ((1 / 6 : ℝ) - (1 / 7 : ℝ)) * (c.d : ℝ) * m * i := by
  have : 0 ≤ (c.d : ℝ) * m := by positivity
  nlinarith
 linarith
private lemma f6 {m N K e E : ℕ} (x : aG m)
 (j : 2 ≤ K) (k : (K : ℝ) ≤ m) (o : (N : ℝ) ≤ m ^ 2)
 (l : e ≤ E) (d : 1 ≤ E) (c : E ≤ N) (i : (m : ℝ) / 25 ≤ (E : ℝ)) :
 log ((choose N e : ℝ) * K ^ e) ≤ (201 / 100 : ℝ) * E * log m := by
 have B : (10 ^ 8 : ℝ) ≤ log m := aT x; have b : (0 : ℝ) < m := aV m x; have h1 := gH j l d c
 have v : (0 : ℝ) < N := a2.2 (bC d c); have z : log ((N : ℝ) / E) ≤ log m + 4 := by
  have q : (N : ℝ) / E ≤ 25 * (m : ℝ) := by
   rw [aI (by positivity)]
   calc (N : ℝ) ≤ m ^ 2 := o
    _ = 25 * (m : ℝ) * ((m : ℝ) / 25) := by ring
    _ ≤ 25 * (m : ℝ) * E := ak i (by positivity)
  have y := aH (du v (by positivity)) q; rw [ax (by norm_num) b.ne'] at y; have : log 25 ≤ 4 := by
   have : 25 ≤ exp 4 := by
    have w : (5 / 2 : ℝ) ≤ exp 1 := by linarith [eo ex]
    have h2 : (25 / 4 : ℝ) ≤ exp 1 ^ 2 := by nlinarith
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, bO]; nlinarith
   exact (ep (by norm_num)).2 this
  linarith
 have F : log K ≤ log m := aH (by positivity) k
 calc log ((choose N e : ℝ) * K ^ e)
      ≤ (E : ℝ) * (1 + (log m + 4) + log m) := aa h1 (ak (by linarith) (ah E))
  _ ≤ (E : ℝ) * (201 / 100 * log m) := ak (by linarith) (ah E)
  _ = (201 / 100 : ℝ) * E * log m := by ring
private def bW {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (R : Fs (Fin n)) : Prop :=
 let m := Eᶜ.card; let b := log m; let I := Eᶜ \ R
 R ⊆ Eᶜ ∧ (m : ℝ) / (100 * b) ≤ #R ∧ (#R : ℝ) ≤ 13 * (m : ℝ) / b ∧
  99 * #I ^ 2 < 100 * #((I ×ˢ I).filter fun p => tg p.1 = sr p.2)
private lemma fr {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 (o : aG Eᶜ.card) {R : Fs (Fin n)} (v : bW E sr tg R) :
 R.Nonempty ∧ #R ≤ Eᶜ.card ∧ ∃ b : Fin n, 98 * #(Eᶜ \ R) < 100 * #(aj sr tg (Eᶜ \ R) b) ∧
   1 ≤ #(aj sr tg (Eᶜ \ R) b) := by
 set m := Eᶜ.card; set q := log m; have w : (10 ^ 8 : ℝ) ≤ q := aT o
 have d : (0 : ℝ) < m := aV m o; rcases v with ⟨hRA, ht_lo, ht_hi, hdom⟩
 have i : R.Nonempty := bq.1 (by
  have : (0 : ℝ) < #R := bC (by positivity) ht_lo
  exact_mod_cast this)
 obtain ⟨b, c⟩ := iR hdom; have k : #R < m := by
  have : (#R : ℝ) < m := lt_of_le_of_lt ht_hi
   ((ed (by linarith)).2 (by
    calc 13 * (m : ℝ) = (m : ℝ) * 13 := by ring
     _ < (m : ℝ) * q := mul_lt_mul_of_pos_left (by linarith) d))
  exact_mod_cast this
 have j : 1 ≤ #(Eᶜ \ R) := by rw [aO hRA]; omega
 have l : 1 ≤ #(aj sr tg (Eᶜ \ R) b) := by
  have : 98 * #(Eᶜ \ R) < 100 * #(aj sr tg (Eᶜ \ R) b) := c; omega
 exact ⟨i, dU k, b, c, l⟩
private lemma e7 {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (G : aG Eᶜ.card) (P : At n → Prop)
 (B : ℝ) (hB : 0 < B)
 (o : ∀ (R : Fs (Fin n)) (_ : bW E sr tg R) (c : R.Nonempty) (b : Fin n),
  98 * #(Eᶜ \ R) < 100 * #(aj sr tg (Eᶜ \ R) b) →
  1 ≤ #(aj sr tg (Eᶜ \ R) b) →
  ∀ i : Si, i.V Eᶜ.card #R →
  ∀ S_str : Fs (At n), (∀ C ∈ S_str, C ∈ aq E sr tg ∧ P C ∧ ac E C = R ∧
    bg Eᶜ.card R (aj sr tg (Eᶜ \ R) b) c C = i) →
   (#S_str : ℝ) ≤ B / ((2 : ℝ) ^ Eᶜ.card * (↑(Eᶜ.card + 1) : ℝ) ^ 10)) :
 open scoped Classical in
 ((#((aq E sr tg).filter (fun C => bW E sr tg (ac E C) ∧ P C)) : ℝ)) ≤
  B := by
 classical
 set m := Eᶜ.card; have z : 1 ≤ m := aa (by norm_num) (be G)
 let k := (aq E sr tg).filter (fun C => bW E sr tg (ac E C) ∧ P C)
 have h1 := cu k Eᶜ.powerset (ac E) (B / (2 : ℝ) ^ m) (by positivity) (fun C _ => a6.2 (eU E C))
  (fun R _ => by
   let q := k.filter (fun C => ac E C = R); by_cases y : bW E sr tg R
   · obtain ⟨c, F, b, l, w⟩ := fr G y; let d := aj sr tg (Eᶜ \ R) b
     have x : #d ≤ m := ai (aa (aB _ _) ag)
     have K := cu q (eW m #R)
      (bg m R d c) (B / ((2 : ℝ) ^ m * (↑(m + 1) : ℝ) ^ 10)) (by positivity)
      (fun C _ => jr F (jq z x c C))
      (fun i j => by
       have J : i.V m #R := by unfold eW at j; exact (mF j).2
       refine o R y c b l w i J _ (fun C v => ?_)
       rcases mF v with ⟨hCR, hci⟩; rcases mF hCR with ⟨hCt, hcR⟩; rcases mF hCt with ⟨hCf, _, hP⟩
       exact ⟨hCf, hP, hcR, hci⟩)
     calc (#q : ℝ)
          ≤ (↑(m + 1) : ℝ) ^ 10 * (B / ((2 : ℝ) ^ m * (↑(m + 1) : ℝ) ^ 10)) := aa K (am
             (by exact_mod_cast jc m #R) (by positivity))
      _ = B / (2 : ℝ) ^ m := by field_simp
   · have I : q = ∅ := eD.2 (fun C v => by
      rcases mF v with ⟨hCt, hcR⟩
      exact y (hcR ▸ (mF hCt).2.1))
     change (#q : ℝ) ≤ _; rw [I, bx, bs]; positivity)
 rw [dx, ce, bM] at h1; exact aa h1 (cs (fk B (by positivity)))
private lemma dz {n : ℕ} {E : Fs (Fin n)} {R b IM : Fs (Fin n)}
 {j k : At n}
 (d : ∀ p ∈ ((Eᶜ \ R) ×ˢ R) ∪ (R ×ˢ (Eᶜ \ R)) ∪ ((R \ b) ×ˢ R) ∪
  (((Eᶜ \ R) ×ˢ (Eᶜ \ R)) \ af IM), j.compose p.1 p.2 = k.compose p.1 p.2) :
 ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (af IM ∪ (b ×ˢ R)), j.compose p.1 p.2 = k.compose p.1 p.2 := by
 intro p o; rcases mS o with ⟨hpA, hnot⟩; rcases mP hpA with ⟨h1, h2⟩
 by_cases i : p.1 ∈ R <;> by_cases c : p.2 ∈ R
 · have l : p.1 ∉ b := fun h => hnot (ad.2 (oR (ay.2 ⟨h, c⟩)))
   exact d p (ad.2 (oL (ad.2 (oR (ay.2 ⟨az.2 ⟨i, l⟩, c⟩)))))
 · exact d p (ad.2 (oL (ad.2 (oL (ad.2 (oR (ay.2 ⟨i, az.2 ⟨h2, c⟩⟩)))))))
 · exact d p (ad.2 (oL (ad.2 (oL (ad.2 (oL (ay.2 ⟨az.2 ⟨h1, i⟩, c⟩)))))))
 · exact d p (ad.2 (oR (az.2 ⟨ay.2 ⟨az.2 ⟨h1, i⟩, az.2 ⟨h2, c⟩⟩, fun h => hnot (ad.2 (oL h))⟩)))
private def bj {n : ℕ} (b : Fin n) (p : Fin n × Fin n) : Fs (Op (Fin n)) :=
 {some p.1, some p.2, some b}
private lemma dc {n : ℕ} (b : Fin n) (p : Fin n × Fin n) :
 #(bj b p) ≤ 3 := by
 have h1 := bP (some p.1) ({some p.2, some b} : Fs _)
 have c := bP (some p.2) ({some b} : Fs _)
 rw [cO] at c; dsimp [bj]; omega
private lemma cU {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {R : Fs (Fin n)} {b : Fin n} {C : At n}
 (v : C ∈ aq E sr tg) (c : ac E C = R)
 {p : Fin n × Fin n} (i : p.1 ∈ aj sr tg (Eᶜ \ R) b)
 (d : p.2 ∈ aj sr tg (Eᶜ \ R) b) {l : Fs (Fin n)}
 (o : ∀ z ∈ R, C.compose p.1 p.2 = some z → z ∈ l) :
 C.compose p.1 p.2 ∈ l.image some ∪ bj b p := by
 rcases mF i with ⟨h1I, hs1, ht1⟩; rcases mF d with ⟨h2I, hs2, _⟩
 have k := bH v c (ag h1I) (ag h2I); simp only [a1, ht1.trans hs2.symm, ↓reduceIte, hs1] at k
 rcases mU k with h1 | q
 · rcases aN.1 h1 with ⟨z, hz, hcz⟩; simp only [ad, bc, a4] at hz; rcases hz with j | rfl | rfl
   · exact ad.2 (oL (aN.2 ⟨z, o z j hcz.symm, hcz⟩))
   · rw [← hcz]; simp [bj]
   · rw [← hcz]; simp [bj]
 · rw [a4.1 q]; simp [bj]
private lemma gP {m k₀ N : ℕ} (j : aG m) (l : N ≤ m ^ 2)
 (c : (2 / 5 : ℝ) * m / log m ≤ k₀) :
 N * log ↑(k₀ + 3) ≤ N * log k₀ + (15 / 2 : ℝ) * m * log m := by
 have o : (10 ^ 8 : ℝ) ≤ log m := aT j; have d : (0 : ℝ) < m := aV m j
 have b : (0 : ℝ) < k₀ := bC (by positivity) c
 have h1 : log ↑(k₀ + 3) ≤ log k₀ + 3 / (k₀ : ℝ) := by
  have : (↑(k₀ + 3) : ℝ) = (k₀ : ℝ) * (1 + 3 / (k₀ : ℝ)) := by field_simp; push_cast; ring
  rw [this, ax b.ne' (by positivity)]; linarith [bR (show 0 < 1 + 3 / (k₀ : ℝ) by positivity)]
 have h2 : (N : ℝ) * (3 / (k₀ : ℝ)) ≤ (15 / 2 : ℝ) * m * log m := by
  have i : (N : ℝ) ≤ m ^ 2 := by exact_mod_cast l
  have k : 3 / (k₀ : ℝ) ≤ 15 / 2 * log m / (m : ℝ) := by rw [br b d]; linarith [(aI (ar j)).1 c]
  calc (N : ℝ) * (3 / (k₀ : ℝ))
       ≤ (m : ℝ) ^ 2 * (15 / 2 * log m / (m : ℝ)) := av i k (by positivity) (aF _)
   _ = (15 / 2 : ℝ) * m * log m := by field_simp
 linarith [ak h1 (ah N)]
private def b9 (m k₀ : ℕ) : Prop :=
 let b := log m
 (2 / 5 : ℝ) * m / b ≤ k₀ ∧ (k₀ : ℝ) ≤ (31 / 50 : ℝ) * m / b
private lemma d5 {m : ℕ} (i : aG m) {b c : ℝ}
 (v : 0 < b) (o : 0 < c)
 (w : log b + log c + 2 * (m : ℝ) ≤ log (au m : ℝ)) :
 b * c ≤ (au m : ℝ) / ((2 : ℝ) ^ m * (↑(m + 1) : ℝ) ^ 10) := by
 have x : (10 ^ 8 : ℝ) ≤ log m := aT i; have j := be i
 have q : log ((2 : ℝ) ^ m * (↑(m + 1) : ℝ) ^ 10) ≤ 2 * (m : ℝ) := by
  rw [ax (by positivity) (by positivity), aD, aD]; have k : log 2 < 7 / 10 := bf.2
  have d : log ↑(m + 1) ≤ 2 * log m := by
   have : (↑(m + 1) : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (10 : ℝ) ≤ m := by exact_mod_cast (show 10 ≤ m by omega)
    push_cast; nlinarith
   simpa [log_pow] using aH (by positivity) this
  have y : 20 * log m ≤ (3 / 10 : ℝ) * m := by linarith only [bY i, aT i]
  have l : (0 : ℝ) < m := aV m i
  have h7 : m * log 2 ≤ (7 / 10 : ℝ) * m := by nlinarith only [l, bf.2]
  push_cast at d ⊢; linarith
 rw [aK (by positivity), ← cJ (by positivity) (bT m),
  ax (ap v o).ne' (by positivity), ax v.ne' o.ne']
 linarith
private lemma fm {m t u i0 q0 : ℕ} {b : Si} {pS pP : ℕ}
 {c d : ℝ} (l : 0 < c) (o : 0 < d)
 (j : b.e ≤ i0 * b.k) (i : b.f ≤ b.k * i0) :
 0 < bI m t u i0 q0 b pS pP c d := by
 unfold bI; have h1 : (0 : ℝ) < choose (i0 * b.k) b.e := a2.2 (eu j)
 have h2 : (0 : ℝ) < choose (b.k * i0) b.f := a2.2 (eu i)
 have h3 : (0 : ℝ) < ∑ e ∈ range (3 * b.v * m / 100000 + 1),
  (choose (i0 * b.v) e : ℝ) * (↑(t + 2) : ℝ) ^ e :=
  eB _ _ _
 have h4 : (0 : ℝ) < ∑ e ∈ range (3 * b.u * m / 100000 + 1),
  (choose (b.u * i0) e : ℝ) * (↑(t + 2) : ℝ) ^ e :=
  eB _ _ _
 positivity
private lemma e8 {n : ℕ} {m : ℕ} {R b d : Fs (Fin n)}
 (j : R.Nonempty) {c : Si} (l : #d = c.k)
 {C : At n} (i : bg m R b j C = c)
 (v : aM m R b C j = d) :
 c.e ≤ #b * c.k ∧ c.f ≤ c.k * #b := by
 have q : c.e = cK b d C := by rw [← v]; exact (aJ Si.e i).symm
 have o : c.f = dF b d C := by rw [← v]; exact (aJ Si.f i).symm
 exact ⟨by rw [q, ← l, ← aP]; exact cw _ _, by rw [o, ← l, ← aP]; exact cw _ _⟩
private lemma g5 {m t k₀ N e : ℕ} (B : aG m)
 (q : (↑(t + 2) : ℝ) ≤ (m : ℝ))
 (d : (k₀ : ℝ) ≤ 13 * (m : ℝ) / log m)
 (F : N ≤ m * k₀) (L : 100000 * e ≤ 3 * m * k₀) :
 log ((choose N e : ℝ) * ↑(t + 2) ^ e) ≤ (1 / 1000 : ℝ) * m ^ 2 := by
 set c := log m; have J : (10 ^ 8 : ℝ) ≤ c := aT B; have b : (0 : ℝ) < m := aV m B
 by_cases I : e = 0
 · subst I; simp only [gM, pow_zero, dr, mul_one, log_one]
   positivity
 · by_cases j : choose N e = 0
   · simp only [j, bs, eA, log_zero]; positivity
   · have y : e ≤ N := by by_contra h; exact j (Nat.choose_eq_zero_of_lt (by omega))
     have l : (0 : ℝ) < N := a2.2 (by omega); have i : (0 : ℝ) < e := a2.2 (by omega)
     have h1 := gH (show 2 ≤ t + 2 by omega) bh (by omega) y
     have z : log ↑(t + 2) ≤ c := aH (aE _) q; by_cases k : (e : ℝ) ≤ m ^ 2 / (10000 * c)
     · have w : log ((N : ℝ) / e) ≤ 2 * c := by
        have : (N : ℝ) / e ≤ m ^ 2 :=
         aa (div_le_self (ah N) (by exact_mod_cast (show 1 ≤ e by omega)))
          (by
           have o : (k₀ : ℝ) ≤ m := aa d ((aI (by linarith)).2
            (by calc 13 * (m : ℝ) = (m : ℝ) * 13 := by ring
             _ ≤ (m : ℝ) * c := ak (by linarith) b.le))
           calc (N : ℝ) ≤ (m : ℝ) * k₀ := by exact_mod_cast F
            _ ≤ (m : ℝ) * m := ak o b.le
            _ = (m : ℝ) ^ 2 := (sq _).symm)
        simpa [log_pow] using aH (du l i) this
       calc _ ≤ (e : ℝ) * (1 + 2 * c + c) :=
             aa h1 (ak (by linarith) (ah e))
        _ ≤ ((m : ℝ) ^ 2 / (10000 * c)) * (4 * c) :=
          av k (by linarith) (by positivity) (by positivity)
        _ = (4 / 10000 : ℝ) * m ^ 2 := by field_simp
        _ ≤ (1 / 1000 : ℝ) * m ^ 2 := by linarith only [aF (m : ℝ)]
     · have x : (m : ℝ) ^ 2 / (10000 * c) < (e : ℝ) := a8 k
       have w : log ((N : ℝ) / e) ≤ 130000 := by
        have : (N : ℝ) / e ≤ 130000 := by
         rw [aI i]
         calc (N : ℝ) ≤ (m : ℝ) * k₀ := by exact_mod_cast F
          _ ≤ (m : ℝ) * (13 * (m : ℝ) / c) := ak d b.le
          _ = 130000 * ((m : ℝ) ^ 2 / (10000 * c)) := by ring
          _ ≤ 130000 * (e : ℝ) := ak x.le (by norm_num)
        exact aa (bR (du l i)) (by linarith)
       have v : (e : ℝ) ≤ (39 / 100000 : ℝ) * m ^ 2 / c := by
        have K : (100000 : ℝ) * e ≤ 3 * (m : ℝ) * k₀ := by exact_mod_cast L
        have G := ak d (show 0 ≤ 3 * (m : ℝ) by positivity)
        calc (e : ℝ) ≤ (3 / 100000 : ℝ) * (3 * (m : ℝ) * k₀) / 3 := by linarith
         _ ≤ (3 / 100000 : ℝ) * ((3 * (m : ℝ)) * (13 * (m : ℝ) / c)) / 3 := by linarith
         _ = (39 / 100000 : ℝ) * m ^ 2 / c := by ring
       calc _ ≤ (e : ℝ) * (1 + 130000 + c) :=
             aa h1 (ak (by linarith) (ah e))
        _ ≤ ((39 / 100000 : ℝ) * m ^ 2 / c) * ((101 / 100 : ℝ) * c) :=
          av v (by linarith) (by positivity) (by positivity)
        _ = (3939 / 10000000 : ℝ) * m ^ 2 := by field_simp; ring
        _ ≤ (1 / 1000 : ℝ) * m ^ 2 := by linarith only [aF (m : ℝ)]
private lemma gX {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {R b IM : Fs (Fin n)} {d : Fin n} {k₀ c : ℕ}
 (I : R ⊆ Eᶜ) (G : b ⊆ R) (w : IM ⊆ aj sr tg (Eᶜ \ R) d)
 (hk : k₀ + 3 ≤ c) {F : Fin n × Fin n → Fs (Fin n)}
 (J : ∀ p ∈ af IM, F p ⊆ R ∧ #(F p) ≤ k₀)
 (sF : Fs (At n))
 (i : ∀ C ∈ sF, C ∈ aq E sr tg ∧ ac E C = R)
 (v : ∀ q ∈ sF, ∀ l ∈ sF,
  ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (af IM ∪ (b ×ˢ R)), q.compose p.1 p.2 = l.compose p.1 p.2)
 (L : ∀ C ∈ sF, ∀ p ∈ af IM, ∀ z ∈ R, C.compose p.1 p.2 = some z → z ∈ F p) :
 (#sF : ℝ) ≤ (↑(#R + 2) : ℝ) ^ (#b * #R) * (c : ℝ) ^ (#IM * (#IM - 1)) :=
 fG I G (af IM) _ (by positivity) sF i v (fun o _ => by
  have h := eN (sF.filter fun C => ∀ p ∈ b ×ˢ R, C.compose p.1 p.2 = o.compose p.1 p.2)
   (af IM) (fun C p => C.compose p.1 p.2)
   (fun p => (F p).image some ∪ bj d p) c
   (fun C V p B => by
    have k := (mF V).1; rcases mP (mF B).1 with ⟨h1, h2⟩
    exact cU (i C k).1 (i C k).2 (w h1) (w h2) (L C k p B))
   (fun p B => by
    have h1 := aw ((F p).image some) (bj d p); rw [bi _ (bn _)] at h1
    have := (J p B).2; have := dc d p; omega)
   (fun M T O W K => by
    rcases mF T with ⟨haS, haK⟩; rcases mF W with ⟨hbS, hbK⟩
    exact d8 (i M haS).1 (i O hbS).1 (fun x X y U => by
     by_cases N : (x, y) ∈ af IM
     · exact K _ N
     · by_cases j : (x, y) ∈ b ×ˢ R
       · exact (haK _ j).trans (hbK _ j).symm
       · exact v M haS O hbS (x, y)
          (az.2 ⟨ay.2 ⟨X, U⟩, fun Y => (mU Y).elim N j⟩)))
  rw [cl] at h; exact_mod_cast h)
private lemma fD {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (Y : aG Eᶜ.card) (R : Fs (Fin n)) (B : R ⊆ Eᶜ) (q : R.Nonempty)
 (i : Fin n) (J : 1 ≤ #(aj sr tg (Eᶜ \ R) i))
 (j : Si) (W : j.V Eᶜ.card #R)
 (S : Fs (At n))
 (U : ∀ C ∈ S, C ∈ aq E sr tg ∧ ac E C = R ∧ bg Eᶜ.card R (aj sr tg (Eᶜ \ R) i) q C = j)
 (o : ℝ) (G : 0 < o)
 (v : ∀ (l SL sQ IM : Fs (Fin n)) (pP : ℕ) (F : Fin n × Fin n → Fs (Fin n)) (sF : Fs (At n)),
  let m := Eᶜ.card; let I := Eᶜ \ R; let c := aj sr tg I i
  let q0 := if j.d = 0 then 0 else ceil (800000 * log m)
  let pS := #(SL ∪ sQ); let X := (↑(#R + 3) : ℝ) ^ #c
  sF ⊆ S → sF.Nonempty → l ⊆ R → #l = j.k →
  SL ⊆ c → sQ ⊆ c → #SL = j.a → #sQ = j.b →
  IM ⊆ c \ (SL ∪ sQ) → pP ≤ 2 * q0 + 2 * j.w →
  pP = #((c \ (SL ∪ sQ)) \ IM) →
  #IM = (#c - pS) - pP →
  (∀ C ∈ sF, aM m R c C q = l ∧ bV m c C = SL ∧ bU m c C = sQ) →
  (∀ M ∈ sF, ∀ L ∈ sF, ∀ p ∈ (I ×ˢ R) ∪ (R ×ˢ I) ∪ ((R \ l) ×ˢ R) ∪ ((I ×ˢ I) \ af IM),
    M.compose p.1 p.2 = L.compose p.1 p.2) →
  (∀ p ∈ af IM, F p ⊆ R ∧ #(F p) ≤ j.k) →
  (∀ C ∈ sF, ∀ p ∈ af IM, ∀ z ∈ R, C.compose p.1 p.2 = some z → z ∈ F p) →
  bI m #R #I #c q0 j pS pP X X * (#sF : ℝ) ≤ o) :
 (#S : ℝ) ≤ o := by
 have N : aj sr tg (Eᶜ \ R) i ⊆ Eᶜ := aa (aB _ _) ag
 exact gI E sr tg Y R B q i J j W S U ((↑(#R + 3) : ℝ) ^ #(aj sr tg (Eᶜ \ R) i))
  ((↑(#R + 3) : ℝ) ^ #(aj sr tg (Eᶜ \ R) i)) (by positivity) (by positivity)
  (fun l x y T K => gJ B N x (bq.1 (y ▸ W.1)) T
   (fun C O => let ⟨hf, hr, _⟩ := U C (K C O).1; ⟨hf, hr⟩))
  (fun l x y T K => iV B N x (bq.1 (y ▸ W.1)) T
   (fun C O => let ⟨hf, hr, _⟩ := U C (K C O).1; ⟨hf, hr⟩))
  o G v
private lemma jcR {m : ℕ} (o : aG m) {s : ℝ} (K : 1 / 9 < s) (O : s ≤ 13)
 (eM : s < 2 / 5 ∨ 31 / 50 < s) (hN : 10 ≤ exp 3) (fY : 4 * log (log m) / log m ≤ 1 / 10000) :
 (1 - s / log m) ^ 2 * (log m - log (log m) + log s + 1 / 10000) ≤
  log m - log (log m) - log 2 - 1 - 4 * log (log m) / log m - 9 / 1000 := by
 set j := log m; set B := log j; have G : (10 ^ 8 : ℝ) ≤ j := aT o
 have cR : 0 < s := by linarith only [K]
 have hQ : log s - 2 * s ≤ -log 2 - 1 - 1 / 100 := by
  have h := f2 cR; rcases eM with h7 | fQ
  · rw [cn (by linarith only [h7] : s ≤ 1 / 2)] at h; nlinarith only [h, h7]
  · rw [bX (by linarith only [fQ] : ¬ s ≤ 1 / 2)] at h
    have hc : (1 / 100 : ℝ) ≤ (s - 1 / 2) ^ 2 / s := by
     rw [br (by norm_num) cR]; linarith only [aF (s - 31 / 50), fQ]
    linarith only [h, hc]
 have hi : (exp 3)⁻¹ ≤ 1 / 10 := by rw [one_div]; exact inv_anti₀ (by norm_num) hN
 have U1 : -3 ≤ log s := (le_log_iff_exp_le cR).2 (by rw [exp_neg]; linarith only [hi, K])
 have U2 : log s ≤ 13 := by have hl := bR cR; linarith only [hl, O]
 have hK : (1 - s / j) ^ 2 * (j - B + log s + 1 / 10000) = j - B + log s - 2 * s + 1 / 10000 +
  (s ^ 2 + 2 * s * B - 2 * s * log s - 2 * s / 10000 +
   s ^ 2 * (-B + log s + 1 / 10000) / j) / j := by field_simp; ring
 have ho : (s ^ 2 + 2 * s * B - 2 * s * log s - 2 * s / 10000 +
  s ^ 2 * (-B + log s + 1 / 10000) / j) / j ≤ 1 / 10000 := by
  rw [br (ar o) (by norm_num)]; have b4 : s ^ 2 ≤ 169 := by nlinarith only [K, O]
  have h1 : s ^ 2 * (-B + log s + 1 / 10000) / j ≤ 1 := (ef (ar o)).2 (by
   have hF := cP o; nlinarith only [b4, U2, hF, G, aF s])
  have h2 : s * B ≤ 13 * (j / 10 ^ 11) := av O (eS o) (cP o).le (by norm_num)
  have h3 : -2 * s * log s ≤ 78 := by nlinarith only [K, O, U1]
  linarith only [b4, h1, h2, h3, K, G]
 linarith only [hK, hQ, ho, fY]
private lemma jC {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (o : aG Eᶜ.card) :
 open scoped Classical in
 let m := Eᶜ.card
 (#((aq E sr tg).filter (fun C => bW E sr tg (ac E C) ∧ ∀ hR : (ac E C).Nonempty, ∀ M : Fin n,
    98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) M) →
    ¬ b9 m #(aM m (ac E C) (aj sr tg (Eᶜ \ ac E C) M) C hR))) : ℝ) ≤
  (au m : ℝ) := by
 classical
 intro m; set j := log m; set B := log j; have G : (10 ^ 8 : ℝ) ≤ j := aT o
 have he : B ≤ j / 5000 := c7 o; have b8 : B ≤ j / 10 ^ 11 := eS o; have c : (0 : ℝ) < m := aV m o
 let hP (C : At n) : Prop := ∀ hR' : (ac E C).Nonempty, ∀ c6 : Fin n,
  98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) c6) →
  ¬ b9 m #(aM m (ac E C) (aj sr tg (Eᶜ \ ac E C) c6) C hR')
 refine aa (aU.2 (cp (aq E sr tg) (aq E sr tg) _ _ (fun _ a b => ⟨a, b⟩)))
  (e7 E sr tg o hP (au m : ℝ) (bT m) (fun R hR b2 M c3 jQ i hv dQ x => ?_))
 set t := #R; set I := Eᶜ \ R; set u := #I; set y := aj sr tg I M; set i0 := #y
 by_cases wI : b9 m i.k
 · rw [show dQ = ∅ from eD.2 (fun C hC => by
    rcases x C hC with ⟨_, hall, hRC, hidx⟩; subst hRC
    have hk : #(aM m (ac E C) y C b2) = i.k := aJ Si.k hidx
    exact hall b2 M c3 (hk.symm ▸ wI)),
    bx, bs]; positivity
 have hb : R ⊆ Eᶜ := hR.1; have L : (t : ℝ) ≤ 13 * (m : ℝ) / j := hR.2.2.1
 have jK : y ⊆ Eᶜ := aa (aB _ _) ag; set Bg : ℝ := (↑(t + 3) : ℝ) ^ i0
 refine fD E sr tg o R hb b2 M jQ i hv dQ (fun C hC => let ⟨hf, _, hr, hi⟩ := x C hC; ⟨hf, hr, hi⟩)
  _ (du (bT m) (ap (ao two_pos _) (ao (aE _) _)))
  (fun j1 SL sQ IM pP F sF hSf hSfib hKR hKc yL yQ haL haR hI pL _ aQ hmeta hag hFc hFm => ?_)
 set q : ℕ := max (i.k + 3) (ceil ((m : ℝ) / (10 * j))); set v := #IM
 have c4 : (#sF : ℝ) ≤ (↑(t + 2) : ℝ) ^ (i.k * t) * (q : ℝ) ^ (v * (v - 1)) := by
  rw [← hKc]
  exact gX hb hKR (aa hI ag) (ev _ _) hFc sF
   (fun C hC => let ⟨hf, _, hr, _⟩ := x _ (hSf hC); ⟨hf, hr⟩)
   (fun h6 ih hZ hM => dz (hag h6 ih hZ hM)) hFm
 obtain ⟨j0, gR⟩ := hSfib; obtain ⟨c5, c2⟩ := e8 b2 hKc (x _ (hSf gR)).2.2.2 (hmeta j0 gR).1
 set pS := #(SL ∪ sQ); set q0 := if i.d = 0 then 0 else ceil (800000 * j)
 have b5 : 0 < Bg := ao (aE _) i0
 have W := fm (m := m) (t := t) (u := u) (i0 := i0) (q0 := q0) (pS := pS) (pP := pP) b5 b5 c5 c2
 set gL := (↑(t + 2) : ℝ) ^ (i.k * t) * (q : ℝ) ^ (v * (v - 1))
 have l : (0 : ℝ) < q := bC (aE _) (ca (ev _ _))
 refine aa (ak c4 W.le) (d5 o W (ap (ao (aE _) _) (ao l _)) ?_)
 set LR := log q; set δ := max 0 (log ↑(t + 3) - LR); clear x hSf hmeta hag hFc hFm
 have V : 0 < j := ar o; have d1 : 0 < 10 * j := ap (by norm_num) V
 have aS : (m : ℝ) / (10 * j) ≤ q := aa (dG _) (ca (le_max_right (i.k + 3) _))
 have hN : 10 ≤ exp 3 := by
  have jV : (5 / 2 : ℝ) ≤ exp 1 := by have := eo ex; linarith only [this]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, bO]
  exact aa (by norm_num) (bo (by norm_num) jV 3)
 have z : j - B - 3 ≤ LR := by
  have h1 := aH (du c d1) aS; rw [cg c.ne' d1.ne', ax (by norm_num) V.ne'] at h1
  have jL := (ep (by norm_num : (0 : ℝ) < 10)).2 hN; linarith only [h1, jL]
 have ab : (↑(t + 3) : ℝ) ≤ (m : ℝ) := dT o (by omega) L
 have b3 : log ↑(t + 3) ≤ j := aH (aE _) ab
 have b1 : δ ≤ B + 40 := max_le (by have h := cP o; linarith only [h]) (by linarith only [b3, z])
 have hj : pS ≤ i0 := ai (cy yL yQ); have b7 : LR ≤ (101 / 100 : ℝ) * j := by
  have hE : (q : ℝ) ≤ m := by
   have hY : (↑(i.k + 3) : ℝ) ≤ (m : ℝ) := aa
    (ca (dm (show i.k ≤ t by have := hv.2.1; omega) 3)) ab
   rw [Nat.cast_max]; refine max_le hY ?_
   have h1 := (cx (a5 c.le d1.le)).le
   have h2 : (m : ℝ) / (10 * j) ≤ (m : ℝ) / 2 := ek c.le (by norm_num) (by linarith only [G])
   have jM : (2 : ℝ) ≤ m := by have := be o; exact_mod_cast (show 2 ≤ m by omega)
   linarith only [h1, h2, jM]
  exact aa (aH l hE) (by linarith only [G])
 have T := gF o L (aO hb) c3 (ai (aB _ _)) hv rfl (haL ▸ ai eJ) (haR ▸ ai fE)
  (haL ▸ haR ▸ aw SL sQ) hj pL
  (by
   have ht : pP = #((y \ (SL ∪ sQ)) \ IM) := by assumption
   rw [ht, ← aO (cy yL yQ)]
   exact ai ag)
  b5 b5 c5 c2 (by linarith only [z, he, G]) b7 (ev _ _) b1
  (by have h := le_max_right (0 : ℝ) (log ↑(t + 3) - LR); linarith only [h])
 dsimp only at T; rw [← aQ] at T
 have b6 : log gL = ↑(i.k * t) * log ↑(t + 2) + ((v * (v - 1) : ℕ) : ℝ) * LR := by
  dsimp only [gL, LR]; rw [ax (ao (aE _) _).ne' (ao l _).ne', aD, aD]
 rw [b6]; have w : (i.k : ℝ) ≤ 13 * (m : ℝ) / j :=
  aa (by exact_mod_cast (show i.k ≤ t by have := hv.2.1; omega)) L
 have Y : (↑(t + 2) : ℝ) ≤ (m : ℝ) := dT o (by omega) L; have X : i0 ≤ m := ai jK
 have dq := g5 o Y w (bK i.k X) hv.2.2.1; have dP := g5 o Y w (bm i.k m ▸ ba i.k X) hv.2.2.2.1
 have hG : 2 * log Bg + ↑(i.k * t) * log ↑(t + 2) +
  4 * (q0 : ℝ) * m * δ + (m : ℝ) * δ + 6 * (m : ℝ) ≤ (1 / 1000 : ℝ) * m ^ 2 := by
  have hd : log Bg ≤ (m : ℝ) * j := by
   dsimp [Bg]; rw [aD]; exact av (by exact_mod_cast X) b3 (bb (cz.2 (bN _))) c.le
  have hw : ↑(i.k * t) * log ↑(t + 2) ≤ 169 * (m : ℝ) ^ 2 / j := by
   rw [aW]
   calc (i.k : ℝ) * t * log ↑(t + 2)
        ≤ (13 * (m : ℝ) / j) * (13 * (m : ℝ) / j) * j := av (av w L (ah _) (by positivity))
          (aH (aE _) Y)
          (bb (cz.2 (bN _))) (by positivity)
    _ = 169 * (m : ℝ) ^ 2 / j := by field_simp; ring
  have hB : 169 * (m : ℝ) ^ 2 / j ≤ (1 / 10000 : ℝ) * m ^ 2 := by
   rw [aI (by linarith)]; nlinarith only [G, aF (m : ℝ)]
  have hz : (q0 : ℝ) ≤ 800001 * j := by
   dsimp [q0]; split_ifs
   · rw [bs]; positivity
   · have := (cx (al (by norm_num : (0 : ℝ) ≤ 800000) (ar o).le)).le; linarith
  have hT : (4 * (q0 : ℝ) + 1) * (m : ℝ) * δ ≤ (m : ℝ) * (4000000 * j ^ 2) := by
   have hU : δ ≤ j := by linarith only [b1, he, G]
   calc (4 * (q0 : ℝ) + 1) * (m : ℝ) * δ = (m : ℝ) * ((4 * (q0 : ℝ) + 1) * δ) := by ring
    _ ≤ (m : ℝ) * ((3200005 * j) * j) := ak
      (av (by linarith only [hz, G]) hU (ev _ _) (al (by norm_num) (ar o).le)) c.le
    _ ≤ (m : ℝ) * (4000000 * j ^ 2) := by nlinarith only [c, G]
  have fx : 10000 * (4000000 * j ^ 2 + 2 * j + 6) ≤ (m : ℝ) := by
   have h4 := bE o 4 (by omega); have h2 : (10 ^ 16 : ℝ) ≤ j ^ 2 := by nlinarith only [G]
   have hq : j ^ 4 = j ^ 2 * j ^ 2 := by ring
   nlinarith only [h4, h2, hq, G]
  have jY : 10000 * ((m : ℝ) * (4000000 * j ^ 2) + 2 * ((m : ℝ) * j) + 6 * (m : ℝ)) ≤ (m : ℝ) ^ 2
    := by
   have h := ak fx c.le; linarith only [h]
  have h5 : 4 * (q0 : ℝ) * m * δ + (m : ℝ) * δ = (4 * (q0 : ℝ) + 1) * (m : ℝ) * δ := by ring
  linarith only [hd, hw, hB, hT, h5, jY, aF (m : ℝ)]
 have hh : (↑(m - i.k) : ℝ) ^ 2 * LR ≤ log (au m : ℝ) - (9 / 1000 : ℝ) * m ^ 2 := by
  have hS := dD o; have fY : 4 * B / j ≤ 1 / 10000 := by
   rw [br V (by norm_num)]; have h := b8; norm_num1 at h ⊢; linarith only [h, V]
  have jH : i.k ≤ m := by
   have h1 : t + 3 ≤ m := by exact_mod_cast ab
   have := hv.2.1; omega
  by_cases J : (i.k : ℝ) ≤ (1 / 9 : ℝ) * m / j
  · have e2 : (q : ℝ) ≤ (1 / 8 : ℝ) * m / j := by
     have h3 : 3 ≤ (1 / 100 : ℝ) * m / j := (aK (ar o)).2 (by linarith only [bY o, aT o])
     have hc : (ceil ((m : ℝ) / (10 * j)) : ℝ) ≤ (1 / 8 : ℝ) * m / j := by
      have jZ := (cx (a5 (aV _ o).le (al (by norm_num : (0 : ℝ) ≤ 10) (ar o).le))).le
      have : (m : ℝ) / (10 * j) + (1 / 100 : ℝ) * m / j ≤ (1 / 8 : ℝ) * m / j := by
       rw [show (m : ℝ) / (10 * j) = (1 / 10 : ℝ) * m / j by ring,
        ← add_div, e4 (ar o)]; linarith only [c]
      linarith only [this, jZ, h3]
     have jI : (↑(i.k + 3) : ℝ) ≤ (1 / 8 : ℝ) * m / j := by
      have : (1 / 9 : ℝ) * m / j + (1 / 100 : ℝ) * m / j ≤ (1 / 8 : ℝ) * m / j := by
       rw [← add_div, e4 (ar o)]; linarith only [c]
      rw [ds, bM]; linarith only [this, J, h3]
     rw [Nat.cast_max]; exact max_le jI hc
    have hu : LR ≤ j - B - 2 := by
     have h1 := aH l e2
     rw [cg (ap (by norm_num : (0 : ℝ) < 1 / 8) c).ne' (ar o).ne', ax (by norm_num) c.ne'] at h1
     have h8 : log (1 / 8 : ℝ) ≤ -2 := by
      rw [one_div, log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, aD]; norm_num; linarith only [bf.1]
     linarith only [h1, h8]
    have jS : (↑(m - i.k) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := bo (ah _) (by exact_mod_cast bk m i.k) 2
    have jO : 0 ≤ LR := by linarith only [z, he, G]
    have jW := aa (am jS jO) (ak hu (aF _)); have jN := ak fY (aF (m : ℝ))
    have hD := ak bf.2.le (aF (m : ℝ))
    have hx : (m : ℝ) ^ 2 * (j - B - 2) + (m : ℝ) ^ 2 - m ^ 2 * log 2 - (m : ℝ) ^ 2 * (4 * B / j) =
     (m : ℝ) ^ 2 * (j - B - log 2 - 1 - 4 * B / j) := by ring
    linarith only [hS, hx, jN, hD, jW, aF (m : ℝ)]
  · have fB : q = i.k + 3 := max_eq_left (by
     have h1 := (cx (a5 c.le (al (by norm_num : (0 : ℝ) ≤ 10) (ar o).le))).le
     have h2 : (m : ℝ) / (10 * j) ≤ (1 / 9 : ℝ) * m / j := by
      rw [show (m : ℝ) / (10 * j) = (1 / 10 : ℝ) * m / j by ring]
      exact eF (by linarith only [c]) (ar o).le
     have fQ := a8 J
     exact_mod_cast (show (⌈(m : ℝ) / (10 * j)⌉₊ : ℝ) ≤ (↑(i.k + 3) : ℝ) by
      rw [ds, bM]; linarith only [h1, h2, fQ]))
    set s := (i.k : ℝ) * j / m
    have K : 1 / 9 < s := (ew c).2 (by have h := (ed (ar o)).1 (a8 J); linarith only [h])
    have cR : 0 < s := by linarith only [K]
    have O : s ≤ 13 := (aI c).2 (by have h := (aK (ar o)).1 w; linarith only [h])
    have eM : s < 2 / 5 ∨ 31 / 50 < s := by
     by_cases h1 : (2 / 5 : ℝ) * m / j ≤ i.k
     · right; exact (ew c).2 (by
        have h := (ed (ar o)).1 (a8 (fun h2 => wI ⟨h1, h2⟩))
        linarith only [h])
     · left; exact (ed c).2 (by have h := (ew V).1 (a8 h1); linarith only [h])
    have hL : LR ≤ j - B + log s + 1 / 10000 := by
     have N : (0 : ℝ) < i.k := a2.2 hv.1; have jX : (3 : ℝ) / i.k ≤ 1 / 10000 := by
      rw [br N (by norm_num)]
      have h := (aK (ar o)).2 (show 30000 * j ≤ (1 / 9 : ℝ) * m by linarith only [bY o, G])
      have hg := a8 J; linarith only [h, hg]
     have h1 : (q : ℝ) = (i.k : ℝ) * (1 + 3 / (i.k : ℝ)) := by rw [fB, ds, bM]; field_simp
     have h0 : 0 < 1 + (3 : ℝ) / i.k := add_pos_of_pos_of_nonneg zero_lt_one (a5 (by norm_num) N.le)
     have h2 : LR ≤ log i.k + 1 / 10000 := by
      dsimp only [LR]; rw [h1, ax N.ne' h0.ne']; have hl := bR h0; linarith only [hl, jX]
     have h3 : log i.k = j - B + log s := by
      have jJ : (i.k : ℝ) = s * (m : ℝ) / j := by dsimp only [s]; field_simp
      rw [jJ, cg (ap cR c).ne' (ar o).ne', ax cR.ne' c.ne']; ring
     linarith only [h2, h3]
    have jP : (↑(m - i.k) : ℝ) = (m : ℝ) * (1 - s / j) := by rw [a7 jH]; dsimp [s]; field_simp
    have hp := jcR (m := m) o K O eM hN fY
    have hX := ak (aa (ak hL (aF _)) hp) (aF (m : ℝ))
    rw [jP, cN, bd]
    refine aa hX ?_; rw [mul_sub, bm _ (9 / 1000 : ℝ)]; exact sub_le_sub_right hS _
 have ha := al c.le (ar o).le; have hs : 0 ≤ (1 / 6 : ℝ) * i.d * m * j := by
  rw [bd (_ * _)]; exact al (al (by norm_num) (ah _)) ha
 have hy : 0 ≤ (1 / 10 ^ 12 : ℝ) * ↑(i.a + i.b) * (m : ℝ) * j := by
  rw [bd (_ * _)]; exact al (al (by norm_num) (ah _)) ha
 change log (bI m t u i0 q0 i pS pP Bg Bg) + ((v * (v - 1) : ℕ) : ℝ) * LR ≤
  (↑(m - i.k) : ℝ) ^ 2 * LR + log Bg + log Bg +
   log ((choose (i0 * i.k) i.e : ℝ) * (↑(t + 2) : ℝ) ^ i.e) +
   log ((choose (i.k * i0) i.f : ℝ) * (↑(t + 2) : ℝ) ^ i.f) -
   (1 / 6 : ℝ) * i.d * m * j -
   (1 / 10 ^ 12 : ℝ) * ↑(i.a + i.b) * (m : ℝ) * j +
   4 * (q0 : ℝ) * m * δ + (m : ℝ) * δ + 4 * (m : ℝ) at T
 change log (bI m t u i0 q0 i pS pP Bg Bg) +
  (↑(i.k * t) * log ↑(t + 2) + ((v * (v - 1) : ℕ) : ℝ) * LR) +
  2 * (m : ℝ) ≤ log (au m : ℝ)
 linarith only [T, dq, dP, hG, hh, hs, hy, aF (m : ℝ)]
private lemma gQ {m t u i0 q0 pS pP : ℕ} (L : aG m)
 (o : (t : ℝ) ≤ 13 * (m : ℝ) / log m)
 (U : u = m - t) (q : 98 * u < 100 * i0) (l : i0 ≤ u)
 {c : Si} (hv : c.V m t) (wI : b9 m c.k)
 (F : q0 = if c.d = 0 then 0 else ceil (800000 * log m))
 (W : c.a ≤ pS) (O : c.b ≤ pS)
 (v : pS ≤ c.a + c.b) (z : pS ≤ i0)
 (pL : pP ≤ 2 * q0 + 2 * c.w) (x : pP ≤ i0 - pS)
 (J : c.e ≤ i0 * c.k) (I : c.f ≤ c.k * i0) :
 let j := i0 - pS - pP; let y := log m; let G := (↑(t + 3) : ℝ) ^ i0
 log (bI m t u i0 q0 c pS pP G G) + ((j * (j - 1) : ℕ) : ℝ) * log ↑(c.k + 3) +
  2 * (m : ℝ) + m * log 2 + 26 * (c.d : ℝ) * m ≤
  log (au m : ℝ) + (10 : ℝ) * m * y + log ((choose (i0 * c.k) c.e : ℝ) * (↑(t + 2) : ℝ) ^ c.e) +
   log ((choose (c.k * i0) c.f : ℝ) * (↑(t + 2) : ℝ) ^ c.f) -
   (1 / 8 : ℝ) * c.d * m * y -
   (1 / 10 ^ 12 : ℝ) * ↑(c.a + c.b) * (m : ℝ) * y := by
 intro j y G; have M : (10 ^ 8 : ℝ) ≤ y := aT L; have i : (0 : ℝ) < m := aV m L
 have hw := gB L o U q l hv wI.1 F W O v
  z pL x (show 0 < G by positivity) (show 0 < G by positivity) J I
 have B : j * (j - 1) ≤ m ^ 2 := by
  have ha : j ≤ m := aa (by omega : j ≤ u) (U ▸ bk m t); rw [sq]; exact cA ha (aa (bk _ _) ha)
 have T := gP L B wI.1; have hBg : log G ≤ (m : ℝ) * y := by
  dsimp [G]; rw [aD]; have N : (↑(t + 3) : ℝ) ≤ (m : ℝ) := dT L (by omega) o
  have X : (i0 : ℝ) ≤ m := by exact_mod_cast aa l (U ▸ bk m t)
  exact av X (aH (aE _) N) (bb (cz.2 (bN _))) i.le
 have h8m : 8 * (m : ℝ) ≤ (1 / 2 : ℝ) * m * y := by nlinarith only [i, M]
 have Y : 26 * (c.d : ℝ) * m ≤ ((1 / 7 : ℝ) - (1 / 8 : ℝ)) * (c.d : ℝ) * m * y := by
  nlinarith only [M, al (ah c.d) i.le]
 have K : log 2 < 1 := by linarith [bf.2]
 linarith [ak K.le i.le]
private lemma es {m t i0 k₀ e : ℕ} (d : aG m)
 (k : (t : ℝ) ≤ 13 * (m : ℝ) / log m) (x : i0 ≤ m)
 (l : (2 / 5 : ℝ) * m / log m ≤ k₀)
 (i : (k₀ : ℝ) ≤ (31 / 50 : ℝ) * m / log m)
 (c : (97 / 100 : ℝ) * m ≤ i0)
 (he : (e : ℝ) ≤ (m : ℝ) / 20) :
 log ((choose (i0 * k₀) e : ℝ) * (↑(t + 2) : ℝ) ^ e) ≤ (11 / 100 : ℝ) * m * log m := by
 set o := log m; have I : (10 ^ 8 : ℝ) ≤ o := aT d; have b : (0 : ℝ) < m := aV m d; have B := be d
 set E := m / 20
 have K : e ≤ E := (el (by norm_num)).2 (by
  have : (e : ℝ) * 20 ≤ (m : ℝ) := by linarith
  exact_mod_cast this)
 have y : 1 ≤ E := by dsimp [E]; omega
 have w : (E : ℝ) ≤ (m : ℝ) / 20 := (aK (by norm_num)).2 (by exact_mod_cast fc m 20)
 have v : (m : ℝ) / 25 ≤ (E : ℝ) := by
  have : (20 : ℝ) * ((E : ℝ) + 1) ≥ (m : ℝ) := by exact_mod_cast (show m ≤ 20 * (E + 1) by omega)
  have : (1000 : ℝ) ≤ m := by exact_mod_cast (show 1000 ≤ m by omega)
  linarith
 have G : E ≤ i0 * k₀ := by
  have J : 2 ≤ k₀ := by
   have : (2 : ℝ) ≤ k₀ := aa ((aK (by linarith)).2 (by linarith only [bY d, aT d])) l
   exact_mod_cast this
  have : (E : ℝ) ≤ (i0 : ℝ) * k₀ := by
   have q : (2 : ℝ) ≤ k₀ := by exact_mod_cast J
   calc (E : ℝ) ≤ (m : ℝ) / 20 := w
    _ ≤ (97 / 100 : ℝ) * m * 2 := by linarith
    _ ≤ (i0 : ℝ) * k₀ := av c q (by norm_num) (ah _)
  exact_mod_cast this
 have j : (↑(t + 2) : ℝ) ≤ (m : ℝ) := dT d (by omega) k
 have F : (↑(i0 * k₀) : ℝ) ≤ (m : ℝ) ^ 2 := by
  rw [aW, sq]
  have z : (k₀ : ℝ) ≤ m := aa i ((aI (by linarith)).2
   (by calc (31 / 50 : ℝ) * m = (m : ℝ) * (31 / 50) := by ring
    _ ≤ (m : ℝ) * o := ak (by linarith) b.le))
  exact av (by exact_mod_cast x) z (ah _) b.le
 calc _ ≤ (201 / 100 : ℝ) * E * o :=
       f6 d (by omega) j F K y G v
  _ ≤ (201 / 100 : ℝ) * ((m : ℝ) / 20) * o := am (ak w (by norm_num)) (by linarith)
  _ ≤ (11 / 100 : ℝ) * m * o := by nlinarith only [b, I]
private lemma jd {n : ℕ} {m : ℕ} (hm1 : 1 ≤ m) {l d b : Fs (Fin n)}
 (uS : d ⊆ l) (W : #d ≤ m) (c1 : m ≤ 2 * #d)
 {C : At n} {ab : Fin n} (X : b.Nonempty)
 (G : ∀ z' ∈ b, bl m l C z' ab)
 {eL : ℕ} (cR : eL ≤ 2 * ∑ a ∈ d, #(b.filter fun z => C.compose a z ≠ aA b C a)) :
 ∃ k : Fin 10000 → Fin n, (∀ i, k i ∈ d) ∧
  #(b.filter fun z => ∀ i, C.compose (k i) z = aA b C (k i)) ≤
   #b - ceil (3000 * (eL : ℝ) / m) := by
 classical
 have b1 : ((10000 : ℕ) : ℝ) = 10000 := by norm_num
 generalize (10000 : ℕ) = q at b1 ⊢
 have O : 1 ≤ #d := by omega
 let j : Fs (Fin q → Fin n) := pF (fun _ => d); let v (z : Fin n) : Fs (Fin q → Fin n) :=
  pF (fun _ => d.filter fun a => C.compose a z = aA b C a)
 have w : (#j : ℝ) = (#d : ℝ) ^ q := by dsimp only [j]; rw [Fintype.card_piFinset_const, ce]
 have o : (0 : ℝ) < #j := w ▸ ao (a2.2 O) q
 have x : ∀ z ∈ b, (#(v z) : ℝ) ≤ (#j : ℝ) *
  (1 - 7000 * (#(d.filter fun a => C.compose a z ≠ aA b C a) : ℝ) / (#d : ℝ)) := fun z hz => by
  set B := #(d.filter fun a => C.compose a z ≠ aA b C a)
  set y := #(d.filter fun a => C.compose a z = aA b C a); have Y : y + B = #d := dV _
  have M : 100000 * B ≤ 6 * #d := by
   have h1 := fd X G (G z hz)
   have h2 : B ≤ #(l.filter fun a => C.compose a z ≠ aA b C a) := ai (gq _ uS); omega
  set p : ℝ := (B : ℝ) / #d; have V : 0 ≤ p := by positivity
  have K : p ≤ 6 / 100000 := (aI (by positivity)).2 (by
   have : (100000 : ℝ) * B ≤ 6 * (#d : ℝ) := by exact_mod_cast M
   linarith)
  have b3 : (y : ℝ) / #d = 1 - p := by
   have hr : (y : ℝ) + B = #d := by exact_mod_cast Y
   dsimp only [p]; rw [eq_sub_iff_add_eq, ← add_div, hr, div_self (a2.2 O).ne']
  have F := gU V (by linarith only [K]) q; rw [b1] at F
  have U : 1 - (10000 : ℝ) * p + ((10000 : ℝ) * p) ^ 2 / 2 ≤ 1 - 7000 * p := by nlinarith only [V,
    K]
  have J : ((y : ℝ) / #d) ^ q ≤ 1 - 7000 * p := by rw [b3]; exact aa (by simpa only [cN] using F) U
  rw [div_pow, aI (ao (a2.2 O) q)] at J
  rw [show (#(v z) : ℝ) = (y : ℝ) ^ q by
   dsimp only [v, y]; rw [Fintype.card_piFinset_const, ce], w]
  dsimp only [p] at J; rw [eb]; linarith only [J]
 have c2 : (∑ k ∈ j, (#(b.filter fun z => ∀ i, C.compose (k i) z = aA b C (k i)) : ℝ)) ≤
  (#j : ℝ) * ((#b : ℝ) - 3000 * (eL : ℝ) / m) := by
  have T : (∑ k ∈ j, #(b.filter fun z => ∀ i, C.compose (k i) z = aA b C (k i))) =
   ∑ z ∈ b, #(v z) := by
   simp only [c9]
   rw [et]
   refine gd rfl (fun z _ => ?_)
   rw [← c9]; congr 1; ext k
   simp only [j, v, ae, bD]
   exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have L : (eL : ℝ) / 2 ≤ ∑ z ∈ b, (#(d.filter fun a => C.compose a z ≠ aA b C a) : ℝ) := by
   have hs : (∑ z ∈ b, #(d.filter fun a => C.compose a z ≠ aA b C a)) =
    ∑ a ∈ d, #(b.filter fun z => C.compose a z ≠ aA b C a) := by
    simp only [c9]; exact et
   have hr : (eL : ℝ) ≤ 2 * (∑ z ∈ b, (#(d.filter fun a => C.compose a z ≠ aA b C a) : ℝ)) := by
    exact_mod_cast (hs.symm ▸ cR)
   linarith
  have N : (0 : ℝ) < m := by exact_mod_cast bC O W
  calc _ = ∑ z ∈ b, (#(v z) : ℝ) := by exact_mod_cast T
   _ ≤ ∑ z ∈ b, (#j : ℝ) *
     (1 - 7000 * (#(d.filter fun a => C.compose a z ≠ aA b C a) : ℝ) / (#d : ℝ)) := aY x
   _ = (#j : ℝ) * ((#b : ℝ) - (7000 / (#d : ℝ)) *
     ∑ z ∈ b, (#(d.filter fun a => C.compose a z ≠ aA b C a) : ℝ)) := by
     rw [← df, Finset.sum_sub_distrib, dO, nsmul_eq_mul, mul_one]; congr 2
     rw [df]; refine gd rfl (fun _ _ => by ring)
   _ ≤ (#j : ℝ) * ((#b : ℝ) - 3000 * (eL : ℝ) / m) := by
     refine ak ?_ o.le
     have h1 : 3000 * (eL : ℝ) / m ≤ (7000 / (#d : ℝ)) * ((eL : ℝ) / 2) := by
      have : (#d : ℝ) ≤ m := by exact_mod_cast W
      rw [show (7000 / (#d : ℝ)) * ((eL : ℝ) / 2) = 3500 * (eL : ℝ) / #d by ring]
      exact aa (eF (by linarith) N.le) (ek (by positivity) (by positivity) this)
     have h2 := ak L (show 0 ≤ 7000 / (#d : ℝ) by positivity); linarith
 obtain ⟨k, I, b2⟩ : ∃ k ∈ j, (#(b.filter fun z => ∀ i, C.compose (k i) z = aA b C (k i)) : ℝ) ≤
   (#b : ℝ) - 3000 * (eL : ℝ) / m := by
  by_contra aS
  have b8 : ∀ k ∈ j, (#b : ℝ) - 3000 * (eL : ℝ) / m <
   (#(b.filter fun z => ∀ i, C.compose (k i) z = aA b C (k i)) : ℝ) :=
   fun k hs => a8 (fun h => aS ⟨k, hs, h⟩)
  have b6 : j.Nonempty := bq.1 (by exact_mod_cast o); have := Finset.sum_lt_sum_of_nonempty b6 b8
  rw [dO, nsmul_eq_mul] at this; linarith
 refine ⟨k, bD.1 I, ?_⟩
 set c := #(b.filter fun z => ∀ i, C.compose (k i) z = aA b C (k i))
 have b4 : ceil (3000 * (eL : ℝ) / m) ≤ #b - c := Nat.ceil_le.2 (by rw [a7 (cw _ _)]; linarith)
 have := cw (s := b) (p := fun z => ∀ i, C.compose (k i) z = aA b C (k i)); omega
private lemma eC {α : Type*} (s : Fs α) (p : α → Prop) {b c : DecidablePred p} :
 (#(@Finset.filter α p b s) : ℝ) ≤ (#(@Finset.filter α p c s) : ℝ) :=
 ca (ai (fun _ h => (@ae _ _ c _ _).2 ((@ae _ _ b _ _).1 h)))
private lemma jv {n : ℕ} {E R I IM L : Fs (Fin n)}
 {sr tg : Fin n → Fin n} (hm : aG Eᶜ.card) {U : Fin n} {c : Si}
 (hv : c.V Eᶜ.card #R) (wI : b9 Eᶜ.card c.k) (hB : R ⊆ Eᶜ)
 (cR : IM ⊆ aj sr tg (Eᶜ \ R) U) (jL : I ⊆ R) (fX : #I = c.k)
 (dP : (#R : ℝ) ≤ 13 * (Eᶜ.card : ℝ) / log (Eᶜ.card : ℝ))
 (hL : (↑(#R + 2) : ℝ) ≤ (Eᶜ.card : ℝ))
 (b5 : (17 / 20 : ℝ) * (Eᶜ.card : ℝ) ≤ #IM)
 (jR : (7 / 10 : ℝ) * (Eᶜ.card : ℝ) ^ 2 ≤ (#(af IM) : ℝ))
 (hg : (c.e : ℝ) ≤ (3 / 100000 : ℝ) * (Eᶜ.card : ℝ) * c.k)
 (hR : (c.d : ℝ) < 1800 * (c.e : ℝ) / (Eᶜ.card : ℝ))
 (F : Fin n × Fin n → Fs (Fin n)) (sF : Fs (At n)) (X : At n)
 (B : ∀ C ∈ sF, C ∈ aq E sr tg ∧ ac E C = R)
 (jO : ∀ o ∈ sF, ∀ e2 ∈ sF,
  ∀ p ∈ ((Eᶜ \ R) ×ˢ R ∪ R ×ˢ (Eᶜ \ R) ∪ (R \ I) ×ˢ R) ∪ ((Eᶜ \ R) ×ˢ (Eᶜ \ R) \ af IM),
   o.compose p.1 p.2 = e2.compose p.1 p.2)
 (j4 : ∀ p ∈ af IM, F p ⊆ R ∧ #(F p) ≤ c.k)
 (kd : ∀ C ∈ sF, ∀ p ∈ af IM, ∀ z ∈ R, C.compose p.1 p.2 = some z → z ∈ F p)
 (dp : ∀ C ∈ sF, ∀ a ∈ aj sr tg (Eᶜ \ R) U, ∀ z ∈ I,
  C.compose a z = X.compose a z ∧ aA I C a = aA I X a)
 (ab : L ⊆ aj sr tg (Eᶜ \ R) U)
 (hf : ∀ a ∈ L, c.k < 3 * #(I.filter fun z => X.compose a z ≠ aA I X a))
 (dN : ∀ C ∈ sF, ∃ i ∈ L, 3 * #(IM.filter fun y => C.compose i y = some y) ≤ 2 * #IM) :
 (#sF : ℝ) ≤ exp (-(1 / 50) * (Eᶜ.card : ℝ) ^ 2) * (↑(c.k + 3) : ℝ) ^ (#IM * (#IM - 1)) := by
 classical
 let m := Eᶜ.card; let t := #R; let G := #IM; set Lm := log m
 have b3 : aj sr tg (Eᶜ \ R) U ⊆ Eᶜ := aa (aB _ _) ag; have hl : (10 ^ 8 : ℝ) ≤ Lm := aT hm
 have K : (0 : ℝ) < m := aV m hm; have kj : 10 ^ 16 ≤ m := be hm; have j1 : 1 ≤ m := by omega
 let ih (a : Fin n) : ℕ := #(I.filter fun z => X.compose a z ≠ aA I X a)
 refine aa (cu sF L (fun C => if h : C ∈ sF then Classical.choose (dN C h) else U)
  ((↑(t + 2) : ℝ) ^ (c.k * t) * exp (-(1 / 40) * m ^ 2) * (↑(c.k + 3) : ℝ) ^ (G * (G - 1)))
  (al (al (bz (ah _) _) (cm _)) (bz (ah _) _))
  (fun C hC => by simp only [a0 hC]; exact (cS (dN C hC)).1)
  (fun i b8 => ?_)) ?_
 · let Sa := sF.filter (fun C => (if h : C ∈ sF then Classical.choose (dN C h) else U) = i)
   have M : Sa ⊆ sF := fun C hC => (mF hC).1; rw [bd, ← fX]
   refine fG hB jL (af IM) _ (al (cm _) (bz (ah _) _)) Sa (fun C hC => B C (M hC))
    (fun o jQ e2 jH => dz (jO o (M jQ) e2 (M jH)))
    (fun Ck _ => ?_)
   let jN := Sa.filter fun C => ∀ p ∈ I ×ˢ R, C.compose p.1 p.2 = Ck.compose p.1 p.2
   let b := IM.erase i; let N := af IM \ af b
   have W : af b ⊆ af IM := fun p hp => ae.2 ⟨dW (cj _ _) (cj _ _) (mF hp).1, (mF hp).2⟩
   have b6 : #N ≤ 2 * G := by
    rw [aO W, cl, cl]; change G * (G - 1) - #b * (#b - 1) ≤ 2 * G; have jK : G - 1 ≤ #b := go
    rcases h0 : G with _ | _ | j
    · omega
    · omega
    · rw [h0] at jK; have h2 : (j + 1) * j ≤ #b * (#b - 1) := cA jK (by omega)
      have h3 : (j + 2) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by ring
      change (j + 2) * (j + 1) - #b * (#b - 1) ≤ 2 * (j + 2); omega
   refine aa (dX jN N (fun C p => C.compose p.1 p.2) (a1 sr tg R) (t + 3)
    (((4 * (c.k + 3) / 5 : ℕ) : ℝ) ^ ((m ^ 2) / 5) * (↑(c.k + 3) : ℝ) ^ (#(af b) - (m ^ 2) / 5))
    (al (bz (ah _) _) (bz (ah _) _))
    (fun C hC p hp => by
     have b4 := M (mF hC).1; rcases mP (mF (ag hp)).1 with ⟨h1, h2⟩
     exact bH (B C b4).1 (B C b4).2 (b3 (cR h1)) (b3 (cR h2)))
    (fun p _ => dJ sr tg R p)
    (fun o aS => ?_)) ?_
   · let T := jN.filter (fun C => ∀ p ∈ N, C.compose p.1 p.2 = o.compose p.1 p.2)
     have b1 : o ∈ sF := (mF (mF aS).1).1; have hF : Classical.choose (dN o b1) = i := by
      have := (mF (mF aS).1).2; rwa [a0 b1] at this
     have jS : 3 * #(IM.filter fun y => o.compose i y = some y) ≤ 2 * G := hF ▸ (cS (dN o b1)).2
     let J := b.filter (fun y => o.compose i y ≠ some y); let l := (af b).filter (fun p => p.1 ∈ J)
     have hK : m ^ 2 / 5 ≤ #l := by
      have hYg : G / 3 - 1 ≤ #J := by
       have h1 : G - 1 ≤ #b := go; have b7 := dV (s := b) (p := fun y => o.compose i y = some y)
       have hle : #(b.filter fun y => o.compose i y = some y) ≤
        #(IM.filter fun y => o.compose i y = some y) :=
        ai (gq _ (cj _ _))
       change _ + #J = #b at b7; omega
      have h4 : #l = #J * (#b - 1) := by
       have : l = J.biUnion (fun y => (b.erase y).image (fun w => (y, w))) := by
        ext ⟨y, w⟩
        simp only [l, af, ae, ay, bA, aN, gf, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, hw⟩, fB⟩, hy⟩; exact ⟨y, hy, w, ⟨fB.symm, hw⟩, rfl, rfl⟩
        · rintro ⟨y', h8, w', ⟨fB, hw⟩, rfl, rfl⟩
          exact ⟨⟨⟨aB _ _ h8, hw⟩, fB.symm⟩, h8⟩
       rw [this, dy (fun ki _ kk _ fB => co.2
        (fun p h1 h2 => by
         rcases aN.1 h1 with ⟨_, _, rfl⟩; rcases aN.1 h2 with ⟨_, _, heq⟩
         exact fB (Prod.mk.inj heq).1.symm))]
       have gR : ∀ y ∈ J, #((b.erase y).image (fun w => (y, w))) = #b - 1 := fun y hy => by
        rw [bi _ (fun _ _ h => (Prod.mk.inj h).2), fH (aB _ _ hy)]
       rw [gd rfl gR, dO, smul_eq_mul]
      have hX : G - 1 ≤ #b := go
      have Y : (1000 : ℝ) ≤ m := by exact_mod_cast (show 1000 ≤ m by omega)
      have j2 : (28 / 100 : ℝ) * m ≤ #J := by
       have : (G : ℝ) / 3 - 2 ≤ (#J : ℝ) := by
        have : G ≤ 3 * (#J + 2) := by omega
        have hr : (G : ℝ) ≤ 3 * ((#J : ℝ) + 2) := by exact_mod_cast this
        linarith only [hr]
       linarith only [this, b5, Y]
      have j9 : (84 / 100 : ℝ) * m ≤ ↑(#b - 1) := by
       have : G ≤ #b - 1 + 2 := by
        have : 2 ≤ G := by exact_mod_cast (show (2 : ℝ) ≤ G by linarith only [b5, Y])
        omega
       have hr : (G : ℝ) ≤ ↑(#b - 1) + 2 := by exact_mod_cast this
       linarith only [hr, b5, Y]
      have j8 : (m : ℝ) ^ 2 / 5 ≤ (#l : ℝ) := by
       rw [h4, aW]
       calc (m : ℝ) ^ 2 / 5 ≤ ((28 / 100 : ℝ) * m) * ((84 / 100 : ℝ) * m) := by
             linarith only [aF (m : ℝ)]
        _ ≤ _ := av j2 j9 (al (by norm_num) K.le) (ah _)
      let q5 : ℕ := m ^ 2 / 5
      have hj : (q5 : ℝ) ≤ m ^ 2 / 5 := (aK (by norm_num)).2
       (by have h := ca (fc (m ^ 2) 5); dsimp only [q5]; push_cast at h; exact h)
      exact_mod_cast aa hj j8
     let O (p : Fin n × Fin n) : Fs (Op (Fin n)) := if p ∈ l then
       ((R.filter (fun z => o.compose i z =
        (o.compose i p.1).bind (fun v => o.compose v p.2))).image some) ∪ bj U p
      else (F p).image some ∪ bj U p
     have eM : ∀ p ∈ l, #(O p) ≤ 4 * (c.k + 3) / 5 := fun p hp => by
      simp only [O, cn hp]
      set val := (o.compose i p.1).bind (fun v => o.compose v p.2)
      have j3 : #(I.filter fun z => o.compose i z = val) ≤ 2 * c.k / 3 := by
       have jG : I.filter (fun z => o.compose i z = val) =
        I.filter (fun z => X.compose i z = val) := c8 (fun z hz => by
        rw [(dp o (M (mF aS).1) i (ab b8) z hz).1])
       rw [jG]; have hpl := gz I (fun z => X.compose i z) val
       have b7 := dV (s := I) (p := fun z => X.compose i z = aA I X i)
       have hd : c.k < 3 * ih i := (hf i b8)
       change _ + ih i = #I at b7; rw [fX] at b7; unfold aA at b7; omega
      have jZ : #(R.filter fun z => o.compose i z = val) ≤ 2 * c.k / 3 + c.d := by
       have hs : R.filter (fun z => o.compose i z = val) ⊆
        I.filter (fun z => o.compose i z = val) ∪ (R \ I) := fun z hz => by
        rcases mF hz with ⟨hi, hzv⟩; by_cases jI : z ∈ I
        · exact ad.2 (oL (ae.2 ⟨jI, hzv⟩))
        · exact ad.2 (oR (az.2 ⟨hi, jI⟩))
       have kf := aa (ai hs) (aw _ _); rw [aO jL, fX] at kf; have := hv.2.1; omega
      have jT : 100 * c.d ≤ 6 * c.k := by
       have h6 : 1800 * (c.e : ℝ) / m ≤ (6 / 100 : ℝ) * c.k := (aI K).2 (by linarith only [hg])
       exact_mod_cast (show (100 : ℝ) * c.d ≤ 6 * c.k by linarith only [hR, h6])
      have j7 : 100 ≤ c.k := by
       exact_mod_cast (show (100 : ℝ) ≤ c.k from aa ((aK (ar hm)).2
        (by linarith only [bY hm, hl])) wI.1)
      have hG := aw ((R.filter fun z => o.compose i z = val).image some) (bj U p)
      rw [bi _ (bn _)] at hG; have := dc U p; omega
     have dq : ∀ Ca ∈ T, ∀ Cb ∈ T, ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ af b,
      Ca.compose p.1 p.2 = Cb.compose p.1 p.2 := fun Ca ha Cb hb p hp => by
      rcases mF ha with ⟨hak, haD⟩; rcases mF hb with ⟨hbk, hbD⟩; rcases mF hak with ⟨haS, haK⟩
      rcases mF hbk with ⟨hbS, hbK⟩; by_cases hd : p ∈ N
      · exact (haD p hd).trans (hbD p hd).symm
      · by_cases hk : p ∈ I ×ˢ R
        · exact (haK p hk).trans (hbK p hk).symm
        · rcases mS hp with ⟨hpA, hns⟩
          exact dz (jO Ca (M haS) Cb (M hbS)) p (az.2 ⟨hpA, fun hu => (mU hu).elim
            (fun jV => hd (az.2 ⟨jV, hns⟩)) hk⟩)
     have h1 := d4 T (af b) (fun C p => C.compose p.1 p.2) O
      (fun C hC p hp => by
       have b4 := M (mF (mF hC).1).1; have fx := M (mF aS).1; rcases mP (mF hp).1 with ⟨hp1, hp2⟩
       have c1 := cR (cj _ _ hp1); have c3 := cR (cj _ _ hp2); by_cases hD : p ∈ l
       · simp only [O, cn hD]
         have j6 : o.compose i p.1 ≠ some p.1 := (mF (mF hD).2).2
         have ht := dq C hC o (ae.2 ⟨aS, fun _ _ => rfl⟩); have jP : i ∈ Eᶜ := b3 (ab b8)
         have dQ : ∀ q ∈ Eᶜ, C.compose i q = o.compose i q := fun q hq =>
          ht (i, q) (az.2 ⟨ay.2 ⟨jP, hq⟩, fun ho => (gf.1 (mP (mF ho).1).1).1 rfl⟩)
         refine cU (B C b4).1 (B C b4).2 c1 c3 (fun z hi jW => ae.2 ⟨hi, ?_⟩)
         have c2 := (C.associative i p.1 p.2).symm; rw [jW, bB, dQ z (hB hi), dQ p.1 (b3 c1)] at c2
         rw [c2]
         cases hv1 : o.compose i p.1 with
         | none => rfl
         | some v =>
          simp only [bB]
          have c5 := bH (p := (i, p.1)) (B o fx).1 (B o fx).2 jP (b3 c1)
          rw [hv1] at c5; dsimp [a1] at c5; split_ifs at c5
          · simp only [ad, aN, bc, a4, Option.some.injEq] at c5
            rcases c5 with ⟨u', hu' | rfl | rfl, rfl⟩ | rfl
            · exact ht (u', p.2) (az.2
               ⟨ay.2 ⟨hB hu', b3 c3⟩, fun ho => (mS (aB _ _ (cR (cj _ _
                 (mP (mF ho).1).1)))).2 hu'⟩)
            · exact dQ p.2 (b3 c3)
            · exact (j6 hv1).elim
            · have jM := bp.1 (B C b4).1; have gL := bp.1 (B o fx).1
              have he : sr i ∈ E := gL.1 ▸ aX gL.2.1 i ▸ d9 o i
              rw [dn (jM.1.symm ▸ he), dn (gL.1.symm ▸ he), jM.2.1, gL.2.1]
          · simp at c5
       · simp only [O, bX hD]
         exact cU (B C b4).1 (B C b4).2 c1 c3 (kd C b4 p (W hp)))
      (fun Ca ha Cb hb kh => d8 (B Ca (M (mF (mF ha).1).1)).1 (B Cb (M (mF (mF hb).1).1)).1
       (fun x hx y hy => by
        by_cases ho : (x, y) ∈ af b
        · exact kh _ ho
        · exact dq Ca ha Cb hb (x, y)
           (az.2 ⟨ay.2 ⟨hx, hy⟩, ho⟩)))
     have b2 : l ⊆ af b := aB _ _
     have h2 : (∏ p ∈ af b, #(O p)) ≤ (4 * (c.k + 3) / 5) ^ (m ^ 2 / 5) *
       (c.k + 3) ^ (#(af b) - m ^ 2 / 5) := by
      rw [← fi b2, bm]; have ha : (∏ p ∈ l, #(O p)) ≤ (4 * (c.k + 3) / 5) ^ #l := by
       calc _ ≤ ∏ _p ∈ l, (4 * (c.k + 3) / 5) := ch eM
        _ = _ := by simp
      have hb : (∏ p ∈ af b \ l, #(O p)) ≤ (c.k + 3) ^ #(af b \ l) := by
       calc _ ≤ ∏ _p ∈ af b \ l, (c.k + 3) := ch (fun p hp => by
             rcases mS hp with ⟨hpo, hn⟩; simp only [O, bX hn]
             have hG := aw ((F p).image some) (bj U p); rw [bi _ (bn _)] at hG
             have := (j4 p (W hpo)).2; have := dc U p; omega)
        _ = _ := by simp
      rw [aO b2] at hb
      calc _ ≤ (4 * (c.k + 3) / 5) ^ #l *
            (c.k + 3) ^ (#(af b) - #l) := cA ha hb
       _ = (4 * (c.k + 3) / 5) ^ (m ^ 2 / 5) *
         (4 * (c.k + 3) / 5) ^ (#l - m ^ 2 / 5) *
         (c.k + 3) ^ (#(af b) - #l) := by
         rw [← Nat.pow_add, f7 hK]
       _ ≤ (4 * (c.k + 3) / 5) ^ (m ^ 2 / 5) *
         (c.k + 3) ^ (#l - m ^ 2 / 5) *
         (c.k + 3) ^ (#(af b) - #l) :=
         bK _ (ba _ (bw (by omega) _))
       _ = _ := by rw [bd, ← Nat.pow_add]; have := ai b2; congr 2; omega
     have hr := ca (aa h1 h2); rw [aW, ce, ce] at hr; exact aa (eC _ _) hr
   · have kb : ((4 * (c.k + 3) / 5 : ℕ) : ℝ) ^ (m ^ 2 / 5) ≤
      exp (-(1 / 30) * m ^ 2) * (↑(c.k + 3) : ℝ) ^ (m ^ 2 / 5) := by
      have h1 : ((4 * (c.k + 3) / 5 : ℕ) : ℝ) ≤ exp (-(1 / 5)) * (↑(c.k + 3) : ℝ) := by
       have hle : ((4 * (c.k + 3) / 5 : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * ↑(c.k + 3) := by
        have : (5 : ℝ) * ((4 * (c.k + 3) / 5 : ℕ) : ℝ) ≤
         4 * (↑(c.k + 3) : ℝ) := by exact_mod_cast eV _ 5
        linarith
       have jX : (4 / 5 : ℝ) ≤ exp (-(1 / 5)) := by linarith [cI (-(1 / 5))]
       exact aa hle (am jX (ah (c.k + 3)))
      have h2 : ((4 * (c.k + 3) / 5 : ℕ) : ℝ) ^ (m ^ 2 / 5) ≤
       exp (-(1 / 5)) ^ (m ^ 2 / 5) * (↑(c.k + 3) : ℝ) ^ (m ^ 2 / 5) := by
       rw [← cN]; exact bo (ah _) h1 _
      refine aa h2 (am ?_ (bz (ah (c.k + 3)) _))
      rw [← bO]; apply cG.2
      let q5 : ℕ := m ^ 2 / 5; have hj : (m : ℝ) ^ 2 / 5 - 1 ≤ (q5 : ℝ) := by
       have hr := ca (show m ^ 2 ≤ 5 * (q5 + 1) by dsimp only [q5]; omega)
       push_cast at hr; linarith only [hr]
      dsimp only [q5] at hj; have j5 : 1000 ≤ (m : ℝ) ^ 2 := by
       have h := ca (show 100 ≤ m by omega); norm_num1 at h; nlinarith only [h]
      linarith only [hj, j5]
     have hh : (↑(t + 3) : ℝ) ^ #N ≤ exp ((1 / 200) * m ^ 2) * (↑(c.k + 3) : ℝ) ^ #N := by
      have hM : (↑(t + 3) : ℝ) ≤ (m : ℝ) := dT hm (by omega) dP
      have h1 : (↑(t + 3) : ℝ) ^ #N ≤ exp ((1 / 200) * m ^ 2) := by
       rw [← cJ (ao (aE (t + 2)) _) (a3 _), aD, bv]; have hd : (#N : ℝ) ≤ 2 * (m : ℝ) := by
        have h := ca (aa b6 (ba 2 (ai (aa cR b3)))); rwa [aW, bM] at h
       calc #N * log ↑(t + 3)
            ≤ (2 * (m : ℝ)) * Lm := av hd (aH (aE (t + 2)) hM)
              (bb (cz.2 (bN _))) (al (by norm_num) K.le)
        _ ≤ (1 / 200 : ℝ) * m ^ 2 := by have h := bY hm; nlinarith only [h, hl, K]
      exact aa h1 (le_mul_of_one_le_right (cm _) (eY (by push_cast; linarith)))
     have fY : m ^ 2 / 5 ≤ #(af b) := by
      have : (m : ℝ) ^ 2 / 5 ≤ (#(af b) : ℝ) := by
       have hc := dj W; have : (#N : ℝ) ≤ 2 * (m : ℝ) := by
        have h := ca (aa b6 (ba 2 (ai (aa cR b3)))); rwa [aW, bM] at h
       have hr : (#N : ℝ) + (#(af b) : ℝ) = (#(af IM) : ℝ) := by exact_mod_cast hc
       have Y : (100 : ℝ) ≤ m := by exact_mod_cast (show 100 ≤ m by omega)
       have hP := am Y (ah m); rw [← sq] at hP; linarith
      let q5 : ℕ := m ^ 2 / 5
      have h1 : (q5 : ℝ) ≤ m ^ 2 / 5 := (aK (by norm_num)).2
       (by have h := ca (fc (m ^ 2) 5); dsimp only [q5]; push_cast at h; exact h)
      exact_mod_cast aa h1 this
     have jJ : (0 : ℝ) ≤ (↑(c.k + 3) : ℝ) ^ (#(af b) - m ^ 2 / 5) := bz (ah _) _
     have hA := av hh (am kb jJ) (al (bz (ah _) _) jJ) (al (cm _) (bz (ah _) _))
     have hQ : (exp ((1 / 200) * m ^ 2) * (↑(c.k + 3) : ℝ) ^ #N) *
      (exp (-(1 / 30) * m ^ 2) * (↑(c.k + 3) : ℝ) ^ (m ^ 2 / 5) *
       (↑(c.k + 3) : ℝ) ^ (#(af b) - m ^ 2 / 5)) =
      exp (((1 / 200 : ℝ) - (1 / 30 : ℝ)) * (m : ℝ) ^ 2) * (↑(c.k + 3) : ℝ) ^ (G * (G - 1)) := by
      have kg : m ^ 2 / 5 + (#(af b) - m ^ 2 / 5) = #(af b) := f7 fY
      have j0 : #N + #(af b) = G * (G - 1) := cl IM ▸ dj W
      have : exp ((1 / 200) * m ^ 2) * exp (-(1 / 30) * m ^ 2) =
       exp (((1 / 200 : ℝ) - (1 / 30 : ℝ)) * (m : ℝ) ^ 2) := by
       rw [← ct]; congr 1; ring
      calc _ = (exp ((1 / 200) * m ^ 2) *
            exp (-(1 / 30) * m ^ 2)) *
            ((↑(c.k + 3) : ℝ) ^ #N * ((↑(c.k + 3) : ℝ) ^ (m ^ 2 / 5) *
              (↑(c.k + 3) : ℝ) ^ (#(af b) - m ^ 2 / 5))) := by ring
       _ = _ := by rw [this, ← cZ, kg, ← cZ, j0]
     rw [hQ] at hA; rw [fX]
     exact aa hA (am (cG.2 (by linarith only [aF (m : ℝ)])) (bz (ah (c.k + 3)) _))
 · have h1 : (#L : ℝ) * ↑(t + 2) ^ (c.k * t) *
    exp (-(1 / 40) * m ^ 2) ≤ exp (-(1 / 50) * m ^ 2) := by
    have h5 : (#L : ℝ) ≤ m := by exact_mod_cast ai (aa ab b3)
    have h7 : log ((m : ℝ) * ↑(t + 2) ^ (c.k * t)) ≤ (1 / 200 : ℝ) * m ^ 2 := by
     rw [ax K.ne' (ao (aE (t + 1)) _).ne', aD, aW]
     have hkt : (c.k : ℝ) * t * log ↑(t + 2) ≤ (1 / 400 : ℝ) * m ^ 2 := by
      calc _ ≤ ((31 / 50 : ℝ) * m / Lm) * (13 * (m : ℝ) / Lm) * Lm := av
            (av wI.2 dP (ah _) (a5 (al (by norm_num : (0 : ℝ) ≤ 31 / 50) K.le) (ar hm).le))
            (aH (aE _) hL)
            (bb (cz.2 (bN _))) (al (a5 (al (by norm_num : (0 : ℝ) ≤ 31 / 50) K.le) (ar hm).le) (a5
              (al (by norm_num : (0 : ℝ) ≤ 13) K.le) (ar hm).le))
       _ = (403 / 50 : ℝ) * m ^ 2 / Lm := by field_simp; ring
       _ ≤ (1 / 400 : ℝ) * m ^ 2 := (aI (ar hm)).2 (by nlinarith only [hl, aF (m : ℝ)])
     have : Lm ≤ (1 / 400 : ℝ) * m ^ 2 := by
      have h1 := bY hm; have h2 := ca j1; norm_num1 at h2; nlinarith only [h1, h2, hl]
     linarith
    have kc : (m : ℝ) * ↑(t + 2) ^ (c.k * t) ≤
     exp ((1 / 200) * m ^ 2) :=
     (ep (ap K (ao (aE (t + 1)) _))).1 h7
    calc _ ≤ exp ((1 / 200) * m ^ 2) *
          exp (-(1 / 40) * m ^ 2) :=
          am (aa (am h5 (bz (ah _) _)) kc) (cm _)
     _ = exp (((1 / 200 : ℝ) - (1 / 40 : ℝ)) * (m : ℝ) ^ 2) := by rw [← ct]; congr 1; ring
     _ ≤ exp (-(1 / 50) * m ^ 2) := cG.2 (by linarith only [aF (m : ℝ)])
   calc _ = ((#L : ℝ) * ↑(t + 2) ^ (c.k * t) *
         exp (-(1 / 40) * m ^ 2)) *
         (↑(c.k + 3) : ℝ) ^ (G * (G - 1)) := by ring
    _ ≤ _ := am h1 (bz (ah (c.k + 3)) _)
private lemma gaK (a s : ℕ) : a * (a - 1) - (a - s) * (a - s - 1) ≤ 2 * s * a := by
 rcases le_or_gt s a with hle | k1
 · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hle
   rw [Nat.add_sub_cancel]
   rcases en c with rfl | lq
   · rw [Nat.zero_add, Nat.zero_mul, Nat.sub_zero]
     exact aa (ba s (bk s 1)) (by rw [Nat.mul_assoc]; omega)
   · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero lq.ne'
     rw [show k + 1 + s - 1 = k + s by omega, Nat.succ_sub_one, show (k + 1 + s) * (k + s) =
      (k + 1) * k + s * (2 * k + s + 1) by ring, fL, Nat.mul_assoc, Nat.mul_left_comm 2 s]
     exact ba s (by omega)
 · rw [Nat.sub_eq_zero_of_le k1.le, Nat.zero_mul, Nat.sub_zero]
   exact aa (ba a (bk a 1)) (by rw [Nat.mul_comm a]; exact bK _ (by omega))
private lemma gaR {m t jk je kB cN cG : ℕ} (U : aG m) (aS : (t : ℝ) ≤ 13 * m / log m)
 (wI : b9 m jk) (heL : (m : ℝ) / 20 < je) (hZ : kB ≤ jk) (d1 : cN ≤ 20000 * m)
 (jX : 1200 * (je : ℝ) / m ≤ ↑(jk - kB)) (jO : (65 / 100 : ℝ) * m ^ 2 ≤ cG)
 (hΔ : (↑(jk - kB) : ℝ) ≤ 3000 * (je : ℝ) / m + 1) :
 (cG : ℝ) * log ↑(kB + 3) ≤ cG * log ↑(jk + 3) - 1000 * je * log m ∧
 (cN : ℝ) * log ↑(t + 3) ≤ cN * log ↑(jk + 3) + 100 * je * log m ∧
 26 * (↑(jk - kB) : ℝ) * m ≤ 100 * je * log m := by
 set V := log m; have b3 : (10 ^ 8 : ℝ) ≤ V := aT U
 have l : (0 : ℝ) < m := aV m U
 have c3 : (0 : ℝ) ≤ je := ah _
 refine ⟨?_, ?_, ?_⟩
 · have h1 : log ↑(kB + 3) ≤ log ↑(jk + 3) - (↑(jk - kB) : ℝ) / ↑(jk + 3) := by
    have hpos : (0 : ℝ) < ↑(jk + 3) := aE _
    have kg : (0 : ℝ) < ↑(kB + 3) := aE _
    have ht : (↑(kB + 3) : ℝ) = ↑(jk + 3) * (1 - (↑(jk - kB) : ℝ) / ↑(jk + 3)) := by
     field_simp; rw [a7 hZ]; push_cast; ring
    have k0 := bR (du kg hpos)
    rw [cg kg.ne' hpos.ne', ht, mul_div_cancel_left₀ _ hpos.ne', ← ht] at k0
    linarith only [k0]
   have j8 : (↑(jk + 3) : ℝ) ≤ (63 / 100 : ℝ) * m / V := by
    have lA := (aK (ar U)).2 (show 3 * V ≤ (1 / 100 : ℝ) * m by linarith only [bY U, b3])
    have lC : (31 / 50 : ℝ) * m / V + (1 / 100 : ℝ) * m / V = (63 / 100 : ℝ) * m / V := by ring
    rw [ds, bM]
    linarith only [wI.2, lA, lC]
   have kv : (1200 * (je : ℝ) / m) / ((63 / 100 : ℝ) * m / V) ≤ (↑(jk - kB) : ℝ) / ↑(jk + 3) :=
    aa (ek (a5 (al (by norm_num) c3) l.le) (aE (jk + 2)) j8) (eF jX (aE (jk + 2)).le)
   have ls : 0 ≤ (1200 * (je : ℝ) / m) / ((63 / 100 : ℝ) * m / V) :=
    a5 (a5 (al (by norm_num) c3) l.le) (a5 (al (by norm_num) l.le) (ar U).le)
   have hL : 1000 * (je : ℝ) * V ≤ (cG : ℝ) * ((↑(jk - kB) : ℝ) / ↑(jk + 3)) := by
    calc 1000 * (je : ℝ) * V
         ≤ ((65 / 100 : ℝ) * m ^ 2) * ((1200 * (je : ℝ) / m) / ((63 / 100 : ℝ) * m / V)) := by
           field_simp; linarith only [al c3 (ar U).le]
     _ ≤ _ := av jO kv ls (ah _)
   linarith only [ak h1 (ah cG), hL]
 · have h1 : (↑(t + 3) : ℝ) ≤ 40 * ↑(jk + 3) := by
    have h3 : 3 ≤ (m : ℝ) / V := (aK (ar U)).2 (by linarith only [bY U, b3])
    have h4 : 13 * (m : ℝ) / V + m / V ≤ 40 * ((2 / 5 : ℝ) * m / V) := by
     rw [← add_div, ← eb, e4 (ar U)]; linarith
    push_cast
    linarith only [aS, h3, h4, wI.1]
   have hl := aH (aE (t + 2)) h1
   rw [ax (by norm_num) (aE (jk + 2)).ne'] at hl
   have h4 := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
   have he1 : (13 / 5 : ℝ) ≤ exp 1 := by simp [Finset.sum_range_succ, factorial] at h4; linarith
   have h40 : log 40 ≤ 4 := (ep (by norm_num)).2 (by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, bO]
    exact aa (by norm_num) (bo (by norm_num) he1 4))
   have ly : (cN : ℝ) ≤ 20000 * m := by exact_mod_cast d1
   have lM := am heL.le (ar U).le
   have fQ := ak (show log ↑(t + 3) ≤ log ↑(jk + 3) + 4 by linarith only [hl, h40]) (ah cN)
   nlinarith only [fQ, ly, lM, b3, l]
 · have fQ := am hΔ l.le
   have ht : (3000 * (je : ℝ) / m + 1) * m = 3000 * je + m := by field_simp
   have h3 := am heL.le (ar U).le
   nlinarith only [fQ, ht, h3, b3, l, c3]
private lemma ga {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (U : aG Eᶜ.card) :
 open scoped Classical in
 let m := Eᶜ.card
 (#((aq E sr tg).filter (fun C => bW E sr tg (ac E C) ∧ ∀ hR : (ac E C).Nonempty, ∀ b2 : Fin n,
    let B := aj sr tg (Eᶜ \ ac E C) b2
    98 * #(Eᶜ \ ac E C) < 100 * #B →
    let j := bg m (ac E C) B hR C
    b9 m j.k ∧ (((m : ℝ) / 20 < (j.e : ℝ) ∧ j.f ≤ j.e) ∨
     ((j.e : ℝ) ≤ (m : ℝ) / 20 ∧ (j.f : ℝ) ≤ (m : ℝ) / 20 ∧
      (100 ≤ j.d ∨ 10 ^ 14 ≤ j.a + j.b))))) : ℝ) ≤
  (au m : ℝ) := by
 classical
 intro m; set V := log m; have kn : (10 ^ 24 : ℝ) ≤ V := U; have b3 : (10 ^ 8 : ℝ) ≤ V := aT U
 have : 0 < V := bC (by norm_num) b3; have l : (0 : ℝ) < m := aV m U; have kq := be U
 have ln : 1 ≤ m := aa (by norm_num) kq
 let k8 (C : At n) : Prop := ∀ hR : (ac E C).Nonempty, ∀ b2 : Fin n,
  98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) b2) →
  let j := bg m (ac E C) (aj sr tg (Eᶜ \ ac E C) b2) hR C
  b9 m j.k ∧ (((m : ℝ) / 20 < (j.e : ℝ) ∧ j.f ≤ j.e) ∨
   ((j.e : ℝ) ≤ (m : ℝ) / 20 ∧ (j.f : ℝ) ≤ (m : ℝ) / 20 ∧ (100 ≤ j.d ∨ 10 ^ 14 ≤ j.a + j.b)))
 refine aa (aU.2 (cp (aq E sr tg) (aq E sr tg) _ _ (fun _ ha hb => ⟨ha, hb⟩)))
  (e7 E sr tg U k8 (au m : ℝ) (bT m) (fun R hR hS b2 hG lx j hv j4 b6 => ?_))
 set t := #R; set I := Eᶜ \ R; set u := #I; set B := aj sr tg I b2; set i0 := #B
 by_cases j2 : b9 m j.k ∧ (((m : ℝ) / 20 < (j.e : ℝ) ∧ j.f ≤ j.e) ∨
  ((j.e : ℝ) ≤ (m : ℝ) / 20 ∧ (j.f : ℝ) ≤ (m : ℝ) / 20 ∧ (100 ≤ j.d ∨ 10 ^ 14 ≤ j.a + j.b))); swap
 · rw [show j4 = ∅ from eD.2 (fun C hC => by
    rcases b6 C hC with ⟨_, d2, hRC, hidx⟩
    subst hRC; exact j2 (hidx ▸ d2 hS b2 hG)),
    bx, bs]; positivity
 rcases j2 with ⟨wI, bQ⟩; have : 0 < V := bC (by norm_num) b3
 have fB : R ⊆ Eᶜ := hR.1; have aS : (t : ℝ) ≤ 13 * (m : ℝ) / V := hR.2.2.1
 have dp : B ⊆ Eᶜ := aa (aB _ _) ag; set Bg : ℝ := (↑(t + 3) : ℝ) ^ i0
 refine fD E sr tg U R fB hS b2 lx j hv j4
  (fun C hC => let ⟨hf, _, hr, hi⟩ := b6 C hC; ⟨hf, hr, hi⟩)
  _ (du (bT m) (ap (ao two_pos _) (ao (aE _) _)))
  (fun x SL sQ IM pP F sF hSf hSfib hKR hKc yL yQ haL haR hI pL hp_eq aQ hmeta hag hFc hFm => ?_)
 set M := #IM; set pS := #(SL ∪ sQ); set q0 := if j.d = 0 then 0 else ceil (800000 * V)
 have c2 : IM ⊆ B := aa hI ag; obtain ⟨L, c1⟩ := hSfib
 have K : ∀ C ∈ sF, C ∈ aq E sr tg ∧ ac E C = R := fun C hC => by
  rcases b6 _ (hSf hC) with ⟨hf, _, hr, _⟩; exact ⟨hf, hr⟩
 obtain ⟨hg, jJ⟩ := e8 hS hKc (b6 _ (hSf c1)).2.2.2 (hmeta L c1).1
 have kl : 0 < Bg := ao (aE _) i0
 have W := fm (m := m) (t := t) (u := u) (i0 := i0) (q0 := q0) (pS := pS) (pP := pP) kl kl hg jJ
 have hY : pP ≤ i0 - pS := by rw [hp_eq, ← aO (cy yL yQ)]; exact ai ag
 have hw := gQ U aS (aO fB) hG (ai (aB _ _)) hv wI rfl (haL ▸ ai eJ) (haR ▸ ai fE)
  (haL ▸ haR ▸ aw SL sQ)
  (ai (cy yL yQ)) pL hY hg jJ
 rw [← aQ] at hw; have hh : (↑(t + 2) : ℝ) ≤ (m : ℝ) := dT U (by omega) aS
 have kW : (↑(i0 * j.k) : ℝ) ≤ (m : ℝ) ^ 2 := by
  rw [aW, sq]; have lj : (j.k : ℝ) ≤ m := aa wI.2 ((aI (ar U)).2 (by nlinarith only [b3, l]))
  exact av (by exact_mod_cast ai dp) lj (ah _) l.le
 have dQ : (97 / 100 : ℝ) * m ≤ i0 := by
  have kY : (u : ℝ) = m - (t : ℝ) := (by dsimp only [u, I, m, t]; rw [aO fB, a7 (ai fB)])
  have lo : (t : ℝ) ≤ (1 / 1000 : ℝ) * m := aa aS ((aI (ar U)).2 (by nlinarith only [l, b3]))
  have k4 : (98 : ℝ) * u ≤ 100 * (i0 : ℝ) := by exact_mod_cast hG.le
  linarith only [kY, lo, k4, l]
 set eM : ℝ := max (j.e : ℝ) ((m : ℝ) / 20)
 have X : log ((choose (i0 * j.k) j.e : ℝ) * (↑(t + 2) : ℝ) ^ j.e) +
  log ((choose (j.k * i0) j.f : ℝ) * (↑(t + 2) : ℝ) ^ j.f) +
  10 * (m : ℝ) * V ≤ 205 * eM * V := by
  rcases bQ with ⟨heL_gt, heR_le⟩ | ⟨heL_sm, heR_sm, _⟩
  · rw [show eM = (j.e : ℝ) from max_eq_left (by linarith only [heL_gt, l])]
    have ki : 1 ≤ j.e := by
     have lv : (20 : ℝ) ≤ m := by exact_mod_cast (show 20 ≤ m by omega)
     exact_mod_cast (show (1 : ℝ) ≤ j.e by linarith only [heL_gt, lv])
    have h1 := f6 U (by omega) hh kW bh ki hg (by linarith only [heL_gt, l])
    have h2 := bm j.k i0 ▸ f6 U (by omega) hh kW heR_le ki hg (by linarith only [heL_gt, l])
    nlinarith only [h1, h2, heL_gt, b3]
  · rw [show eM = (m : ℝ) / 20 from max_eq_right heL_sm]
    have h1 := es U aS (ai dp) wI.1 wI.2 dQ heL_sm
    have h2 := bm j.k i0 ▸ es U aS (ai dp) wI.1 wI.2 dQ heR_sm; nlinarith only [h1, h2, l, b3]
 have b8 : eM ≤ (3 / 100000 : ℝ) * m * j.k := max_le
  (by
   have h : (100000 : ℝ) * j.e ≤ 3 * (m : ℝ) * j.k := by exact_mod_cast hv.2.2.1
   linarith only [h])
  (by
   have hk : (100000 : ℝ) ≤ j.k := aa ((aK (ar U)).2 (by linarith only [bY U, b3])) wI.1
   nlinarith only [hk, l])
 by_cases fY : (m : ℝ) / 10 ≤ (↑(j.a + j.b) : ℝ)
 · have hU : (#sF : ℝ) ≤ (↑(t + 2) : ℝ) ^ (j.k * t) * (↑(j.k + 3) : ℝ) ^ (M * (M - 1)) := by
    exact hKc ▸ gX fB hKR c2 bh hFc sF K (fun J hE j3 hA => dz (hag J hE j3 hA)) hFm
   refine aa (ak hU W.le) (d5 U W (ap (ao (aE _) _) (ao (aE _) _)) ?_)
   rw [ax (ao (aE _) _).ne' (ao (aE _) _).ne', aD, aD]
   have lF : ↑(j.k * t) * log ↑(t + 2) ≤ (m : ℝ) ^ 2 := by
    rw [aW]
    calc (j.k : ℝ) * t * log ↑(t + 2)
         ≤ ((31 / 50 : ℝ) * m / V) * (13 * (m : ℝ) / V) * V := av
           (av wI.2 aS (ah _) (a5 (al (by norm_num : (0 : ℝ) ≤ 31 / 50) l.le) (ar U).le))
           (aH (aE _) hh)
           (bb (cz.2 (bN _))) (al (a5 (al (by norm_num : (0 : ℝ) ≤ 31 / 50) l.le) (ar U).le) (a5
             (al (by norm_num : (0 : ℝ) ≤ 13) l.le) (ar U).le))
     _ = (403 / 50 : ℝ) * m ^ 2 / V := by field_simp; ring
     _ ≤ (m : ℝ) ^ 2 := (aI (ar U)).2 (by nlinarith only [b3, aF (m : ℝ)])
   have gR : 205 * eM * V ≤ (m : ℝ) ^ 2 := by
    have h0 := ak wI.2 (al (by norm_num : (0 : ℝ) ≤ 3 / 100000) l.le)
    have h1 : eM ≤ (93 / 5000000 : ℝ) * m ^ 2 / V := by
     calc eM ≤ (3 / 100000 : ℝ) * m * ((31 / 50 : ℝ) * m / V) := by linarith only [b8, h0]
      _ = _ := by ring
    have h2 := (aK (ar U)).1 h1; nlinarith only [h2, aF (m : ℝ)]
   have hL : 2 * (m : ℝ) ^ 2 ≤ (1 / 10 ^ 12 : ℝ) * ↑(j.a + j.b) * (m : ℝ) * V := by
    have h := am fY (al l.le (ar U).le)
    have lI : (10 ^ 24 : ℝ) ≤ V := U; nlinarith only [h, lI, aF (m : ℝ)]
   have hM := al (al (ah j.d) l.le) (ar U).le; have lE := al l.le (bb one_le_two)
   have lm := al (ah j.d) l.le; linarith only [hw, X, lF, gR, hL, hM, lE, lm]
 have cR : (17 / 20 : ℝ) * m ≤ M := by
  have la := dQ
  have lO : (pS : ℝ) ≤ (m : ℝ) / 10 := aa (by exact_mod_cast (haL ▸ haR ▸ aw SL sQ)) (fq fY)
  have ld : (pP : ℝ) ≤ (1 / 100 : ℝ) * m := by
   have kF : (q0 : ℝ) ≤ 800001 * V := by
    dsimp [q0]; split_ifs
    · rw [bs]; positivity
    · have h := (cx (al (by norm_num : (0 : ℝ) ≤ 800000) (ar U).le)).le; linarith only [h, b3]
   have ko : (j.w : ℝ) ≤ 13 * (m : ℝ) / V := aa
    (by exact_mod_cast (show j.w ≤ t by have := hv.2.1; unfold Si.d at this; omega))
    aS
   have h1 : (pP : ℝ) ≤ 2 * (q0 : ℝ) + 2 * (j.w : ℝ) := by exact_mod_cast pL
   have h2 : 2 * (800001 * V) ≤ (1 / 200 : ℝ) * m := by linarith only [bY U, b3]
   have h3 : 2 * (13 * (m : ℝ) / V) ≤ (1 / 200 : ℝ) * m := by
    rw [← eb, aI (ar U)]; nlinarith only [b3, l]
   linarith only [h1, kF, ko, h2, h3]
  have : (M : ℝ) = i0 - (pS : ℝ) - (pP : ℝ) := by rw [aQ, a7 hY, a7 (ai (cy yL yQ))]
  linarith
 have dP : (7 / 10 : ℝ) * m ^ 2 ≤ (#(af IM) : ℝ) := by
  rw [cl, aW]; have jK : (100 : ℝ) ≤ m := by exact_mod_cast (show 100 ≤ m by omega)
  rw [a7 (show 1 ≤ M by exact_mod_cast (show (1 : ℝ) ≤ M by linarith only [cR, jK])), dr]
  calc (7 / 10 : ℝ) * m ^ 2
       ≤ ((17 / 20 : ℝ) * m) * ((84 / 100 : ℝ) * m) := by linarith only [aF (m : ℝ)]
   _ ≤ (M : ℝ) * ((M : ℝ) - 1) := av cR (by linarith only [cR, jK])
     (by linarith only [l]) (ah _)
 by_cases b1 : 1800 * eM / (m : ℝ) ≤ j.d ∨ 210 * eM ≤ (1 / 10 ^ 12 : ℝ) * ↑(j.a + j.b) * (m : ℝ)
 · have hU := fP U fB hKR hKc hv.2.1 (kB := j.k) bh
    (aa c2 (aB _ _)) aS wI.2 (cT := 3) bh sF K
    (fun J hE j3 hA => dz (hag J hE j3 hA))
    F (fun _ => j.k) (af IM) (Finset.Subset.refl _)
    (by linarith only [dP, aF (m : ℝ)]) (fun _ _ => rfl) (bj b2) hFc
    (fun p _ => dc b2 p) (fun C hC p hp => by
     rcases mP (mF hp).1 with ⟨h1, h2⟩
     exact cU (K C hC).1 (K C hC).2 (c2 h1) (c2 h2) (hFm C hC p hp))
   simp only [Nat.sub_self, add_zero, bF, cl] at hU
   have j0 : 0 < (2 : ℝ) ^ m := ao (by norm_num) m
   have kZ : (0 : ℝ) < (↑(j.k + 3) : ℝ) ^ (M * (M - 1)) := ao (aE _) _
   have c5 := al l.le (ar U).le
   refine aa (ak hU W.le) (d5 U W (ap (ap j0 (a3 _)) kZ) ?_)
   rw [ax (ap j0 (a3 _)).ne' kZ.ne', ax j0.ne' (dt _), aD, bv, aD]
   dsimp only at hw
   rcases b1 with j7 | har_ok
   · have jQ : 205 * eM * V ≤ (1 / 8 : ℝ) * j.d * m * V := by
      have h2 := am ((aI l).1 j7) (ar U).le
      have jH := al (aa (ah j.e) (ev (j.e : ℝ) ((m : ℝ) / 20))) (ar U).le; linarith only [h2, jH]
     have hy : 0 ≤ (1 / 10 ^ 12 : ℝ) * ↑(j.a + j.b) * (m : ℝ) * V := by
      rw [bd (_ * _)]; exact al (al (by norm_num) (ah _)) c5
     linarith only [hw, X, jQ, hy]
   · have kz := am har_ok (ar U).le
     have jH := al (aa (ah j.e) (ev (j.e : ℝ) ((m : ℝ) / 20))) (ar U).le
     have hM : 0 ≤ (1 / 8 : ℝ) * j.d * m * V := by
      rw [bd (_ * _)]; exact al (al (by norm_num) (ah _)) c5
     linarith only [hw, X, kz, jH, hM]
 rcases bQ with ⟨heL_gt, _⟩ | ⟨heL_sm, _, hda⟩; swap
 · exfalso; have ht : eM = (m : ℝ) / 20 := max_eq_right heL_sm; rcases hda with lB | k3
   · exact b1 (oL (by
      rw [ht, show 1800 * ((m : ℝ) / 20) / (m : ℝ) = 90 from (div_eq_iff l.ne').2 (by ring)]
      exact_mod_cast (by omega : 90 ≤ j.d)))
   · exact b1 (oR (by
      have hr : (10 ^ 14 : ℝ) ≤ ↑(j.a + j.b) := by exact_mod_cast k3
      nlinarith only [ht, hr, l]))
 have kf : eM = (j.e : ℝ) := max_eq_left (by linarith only [heL_gt, l]); rw [kf] at X b8 b1
 have kE : (j.d : ℝ) < 1800 * (j.e : ℝ) / m := a8 (b1 ∘ oL)
 have lb : (1 / 10 ^ 12 : ℝ) * ↑(j.a + j.b) * (m : ℝ) < 210 * (j.e : ℝ) := a8 (b1 ∘ oR)
 let c6 (a : Fin n) : ℕ := #(x.filter fun z => L.compose a z ≠ aA x L a)
 have b5 : ∀ C ∈ sF, ∀ a ∈ B, ∀ z ∈ x,
  C.compose a z = L.compose a z ∧ aA x C a = aA x L a := fun C hC a ha z hz => by
  have d2 : ∀ z' ∈ x, C.compose a z' = L.compose a z' := fun z' hx =>
   hag C hC L c1 (a, z') (ad.2 (oL (ad.2 (oL (ad.2 (oL (ay.2 ⟨aB _ _ ha, hKR hx⟩)))))))
  refine ⟨d2 z hz, ?_⟩
  have kN : x.image (fun z' => C.compose a z') = x.image (fun z' => L.compose a z') :=
   f4 (fun z' hx => d2 z' hx)
  have k6 : ∀ v, x.filter (fun z' => C.compose a z' = v) =
   x.filter (fun z' => L.compose a z' = v) :=
   fun v => c8 (fun z' hx => by rw [d2 z' hx])
  simp only [aA, cB, a0 (bq.1 (hKc ▸ hv.1)), kN, k6]
 let o := B.filter (fun a => j.k < 3 * c6 a); let hX := B \ o
 have kG : ∑ a ∈ o, c6 a + ∑ a ∈ hX, c6 a = j.e := by
  rw [add_comm, Finset.sum_sdiff (aB _ _)]; have : j.e = cK B x L := by
   rw [← (hmeta L c1).1]; exact (aJ Si.e (b6 _ (hSf c1)).2.2.2).symm
  rw [this]; unfold cK; simp only [c6, c9, d7]
 by_cases lK : j.e ≤ 2 * ∑ a ∈ hX, c6 a
 · have ks : #o * j.k ≤ 3 * j.e := by
    calc #o * j.k = ∑ _a ∈ o, j.k := by simp
     _ ≤ ∑ a ∈ o, 3 * c6 a := aY (fun a ha => dU (mF ha).2)
     _ = 3 * ∑ a ∈ o, c6 a := (df _ _ _).symm
     _ ≤ 3 * j.e := ba 3 (by omega)
   have jT : m ≤ 2 * #hX := by
    have : #o ≤ m / 1000 := by
     have := hv.2.2.1; have hk1 := hv.1; have h9 : (100000 * #o) * j.k ≤ (9 * m) * j.k :=
      calc (100000 * #o) * j.k
           = 100000 * (#o * j.k) := Nat.mul_assoc _ _ _
       _ ≤ 100000 * (3 * j.e) := ba _ ks
       _ = 3 * (100000 * j.e) := by ring
       _ ≤ 3 * (3 * m * j.k) := ba 3 hv.2.2.1
       _ = (9 * m) * j.k := by ring
     have := Nat.le_of_mul_le_mul_right h9 hv.1; omega
    have hcl : #hX = i0 - #o := aO (aB _ _)
    have : (8 : ℝ) * m ≤ 10 * (i0 : ℝ) := by linarith only [dQ, l]
    have : 8 * m ≤ 10 * i0 := by exact_mod_cast this
    omega
   have kr : ∀ z' ∈ x, bl m B L z' (cL m R B L hS) := fun z' hx => by
    rw [← (hmeta L c1).1] at hx; unfold aM cf at hx; exact (mF hx).2.1
   obtain ⟨s1, Y, hB⟩ := jd ln ag (aa (ai ag) (ai dp)) jT (bq.1 (hKc ▸ hv.1)) kr lK
   have kU : 10000 ≤ 5000 + 5000 := bh
   generalize (10000 : ℕ) = q1 at s1 Y hB kU
   let S1 := (fI s1) ∩ IM; let G := IM \ S1; let N := af IM \ af G
   have kD : #S1 ≤ 10000 := aa (ai e5)
    (aa (by have h := dw (s := (univ : Fs (Fin q1))) (f := s1); rwa [bG, cc] at h) kU)
   have d1 : #N ≤ 20000 * m := by
    have O : af G ⊆ af IM := fun p hp => by
     rcases mF hp with ⟨h12, hne⟩; exact ae.2 ⟨dW ag ag h12, hne⟩
    rw [aO O, cl, cl]; have kz : #G = M - #S1 := aO dk; have li : M ≤ m := ai (aa c2 dp); rw [kz]
    exact aa (gaK M #S1) (cA (ba 2 kD) li)
   set Δ := ceil (3000 * (j.e : ℝ) / m); have hP : 3000 * (j.e : ℝ) / m ≤ (Δ : ℝ) := dG _
   have c3 : (0 : ℝ) ≤ j.e := ah _; have b7 : (Δ : ℝ) ≤ (1 / 10 : ℝ) * j.k := by
    have h1 := (cx (a5 (al (by norm_num : (0 : ℝ) ≤ 3000) c3) l.le)).le
    have h2 : 3000 * (j.e : ℝ) / m ≤ (9 / 100 : ℝ) * j.k := (aI l).2 (by linarith only [b8])
    have kx : (100 : ℝ) ≤ j.k := aa ((aK (ar U)).2 (by linarith only [bY U, b3])) wI.1
    linarith only [h1, h2, kx]
   have h5 : j.d ≤ Δ := by
    have lk : 1800 * (j.e : ℝ) / m ≤ 3000 * (j.e : ℝ) / m := eF (by linarith only [c3]) l.le
    have jU : (j.d : ℝ) < 1800 * (j.e : ℝ) / m := a8 (fun h => b1 (oL h))
    exact_mod_cast (show (j.d : ℝ) ≤ (Δ : ℝ) by linarith only [jU, lk, hP])
   set kB := j.k - Δ + j.d; have hZ : kB ≤ j.k := by
    have jM : (0 : ℝ) ≤ j.k := ah _
    have : Δ ≤ j.k := by exact_mod_cast (show (Δ : ℝ) ≤ j.k by linarith only [b7, jM])
    dsimp only [kB]; omega
   have ih : (#sF : ℝ) ≤ (↑(t + 3) : ℝ) ^ #N *
    ((2 : ℝ) ^ m * exp (26 * ((j.d + (j.k - kB) : ℕ) : ℝ) * m) * (↑(kB + 3) : ℝ) ^ #(af G)) := by
    refine dX sF N (fun C p => C.compose p.1 p.2)
     (a1 sr tg R) (t + 3) _ (al (al (bz (by norm_num : (0 : ℝ) ≤ 2) m) (cm _)) (bz (ah (kB + 3)) _))
     (fun C hC p hp => by
      rcases mP (mF (ag hp)).1 with ⟨h1, h2⟩
      exact bH (K C hC).1 (K C hC).2 (dp (c2 h1)) (dp (c2 h2)))
     (fun p _ => dJ sr tg R p)
     (fun J b4 => ?_)
    let T := sF.filter fun C => ∀ p ∈ N, C.compose p.1 p.2 = J.compose p.1 p.2
    let F' (p : Fin n × Fin n) : Fs (Fin n) := R.filter (fun z => ∀ i : Fin q1,
      J.compose (s1 i) z = (J.compose (s1 i) p.1).bind (fun v =>
       if v = p.1 then some z else J.compose v p.2))
    have jR : ∀ p ∈ af G, F' p ⊆ R ∧ #(F' p) ≤ kB := fun p hp => by
     refine ⟨aB _ _, ?_⟩
     have lg : #(F' p) ≤ #(F' p ∩ x) + j.d := by
      have h1 : F' p ⊆ F' p ∩ x ∪ (R \ x) := fun z hz => by
       by_cases dq : z ∈ x
       · exact ad.2 (oL (cF.2 ⟨hz, dq⟩))
       · exact ad.2 (oR (az.2 ⟨(mF hz).1, dq⟩))
      have h2 := aa (ai h1) (aw _ _); have lL : j.k + j.d = #R := hv.2.1
      rw [aO hKR, hKc, ← lL, fL] at h2; exact h2
     suffices hFK : #(F' p ∩ x) ≤ j.k - Δ by dsimp [kB]; omega
     have kO : Δ ≤ j.k / 2 := by
      have : 2 * (Δ : ℝ) ≤ j.k := by have jM : (0 : ℝ) ≤ j.k := ah _; linarith only [b7, jM]
      have : 2 * Δ ≤ j.k := by exact_mod_cast this
      omega
     by_cases jZ : ∃ i, J.compose (s1 i) p.1 = some p.1
     · obtain ⟨i, hi⟩ := jZ
       have kp : 3 * c6 (s1 i) ≤ j.k := cX (fun h => (mS (Y i)).2 (ae.2 ⟨ag (Y i), h⟩))
       have e2 : F' p ∩ x ⊆ x.filter (fun z => L.compose (s1 i) z ≠ aA x L (s1 i)) ∪
        x.filter (fun z => some z = aA x L (s1 i)) := fun z hz => by
        rcases cF.1 hz with ⟨hzF, dq⟩; have hd := (mF hzF).2 i
        simp only [hi, bB, ↓reduceIte] at hd; rw [(b5 J b4 (s1 i) (ag (Y i)) z dq).1] at hd
        by_cases fQ : L.compose (s1 i) z = aA x L (s1 i)
        · exact ad.2 (oR (ae.2 ⟨dq, hd.symm.trans fQ⟩))
        · exact ad.2 (oL (ae.2 ⟨dq, fQ⟩))
       have kC : #(x.filter fun z => some z = aA x L (s1 i)) ≤ 1 :=
        Finset.card_le_one.2 (fun lP hE lQ hA => Option.some.inj ((mF hE).2.trans (mF hA).2.symm))
       have lD := aa (ai e2) (aw _ _); have lN : 10 ≤ j.k := by
        have : (10 : ℝ) ≤ j.k := aa ((aK (ar U)).2 (by linarith only [bY U, b3])) wI.1
        exact_mod_cast this
       have : c6 (s1 i) + 1 ≤ j.k - Δ := by
        have : (Δ : ℝ) ≤ (1 / 10 : ℝ) * j.k := b7
        have : 10 * Δ ≤ j.k := by exact_mod_cast (by linarith only [b7] : (10 : ℝ) * Δ ≤ j.k)
        omega
       exact aa lD (aa (dK kC _) this)
     · by_cases jG : ∃ i, (J.compose (s1 i) p.1).bind
        (fun v => if v = p.1 then none else J.compose v p.2) ≠ aA x L (s1 i)
       · obtain ⟨i, hi⟩ := jG; have ka : J.compose (s1 i) p.1 ≠ some p.1 := fun h => jZ ⟨i, h⟩
         set val := (J.compose (s1 i) p.1).bind (fun v => J.compose v p.2)
         have jP : val ≠ aA x L (s1 i) := by
          intro he; apply hi; rw [← he]; dsimp only [val]
          rcases hc : J.compose (s1 i) p.1 with _ | v
          · rfl
          · exact bX (fun h : v = p.1 => ka (h ▸ hc))
         have e2 : F' p ∩ x ⊆ x.filter (fun z => L.compose (s1 i) z = val) := fun z hz => by
          rcases cF.1 hz with ⟨hzF, dq⟩; have hd := (mF hzF).2 i
          rw [(b5 J b4 (s1 i) (ag (Y i)) z dq).1] at hd
          refine ae.2 ⟨dq, hd.trans ?_⟩
          dsimp only [val]; rcases hc : J.compose (s1 i) p.1 with _ | v
          · rfl
          · exact bX (fun h : v = p.1 => ka (h ▸ hc))
         have h2 := fu x (fun z => L.compose (s1 i) z) jP; rw [hKc] at h2; have := ai e2; omega
       · have e2 : F' p ∩ x ⊆
          x.filter (fun z => ∀ i, L.compose (s1 i) z = aA x L (s1 i)) :=
          fun z hz => by
           rcases cF.1 hz with ⟨hzF, dq⟩
           refine ae.2 ⟨dq, fun i => ?_⟩
           have ka : J.compose (s1 i) p.1 ≠ some p.1 := fun h => jZ ⟨i, h⟩
           have hD : (J.compose (s1 i) p.1).bind
            (fun v => if v = p.1 then none else J.compose v p.2) =
            aA x L (s1 i) := by by_contra h; exact jG ⟨i, h⟩
           have hd := (mF hzF).2 i; rw [(b5 J b4 (s1 i) (ag (Y i)) z dq).1] at hd; rw [hd, ← hD]
           cases hc : J.compose (s1 i) p.1 with
           | none => rfl
           | some v => simp [show v ≠ p.1 from fun h => ka (h ▸ hc)]
         exact aa (ai e2) (hKc ▸ hB)
    have jN : ∀ Ca ∈ T, ∀ Cb ∈ T,
     ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (af G ∪ (x ×ˢ R)), Ca.compose p.1 p.2 = Cb.compose p.1 p.2 :=
     fun Ca ha Cb hb p hp => by
      rcases mF ha with ⟨haS, haD⟩; rcases mF hb with ⟨hbS, hbD⟩; by_cases jQ : p ∈ N
      · exact (haD p jQ).trans (hbD p jQ).symm
      · rcases mS hp with ⟨hpA, hnot⟩
        exact dz (hag Ca haS Cb hbS) p (az.2 ⟨hpA, fun hu => (mU hu).elim
          (fun fQ => jQ (az.2 ⟨fQ, fun hs => hnot (ad.2 (oL hs))⟩))
          (fun hk => hnot (ad.2 (oR hk)))⟩)
    have lJ : (m : ℝ) ^ 2 / 5 ≤ (#(af G) : ℝ) := by
     have O : af G ⊆ af IM := fun p hp => by
      rcases mF hp with ⟨h12, hne⟩; exact ae.2 ⟨dW ag ag h12, hne⟩
     have h1 : #(af IM) - #N = #(af G) := by dsimp [N]; have := aO O; have := ai O; omega
     have h2 : (#N : ℝ) ≤ 20000 * (m : ℝ) := by exact_mod_cast d1
     have : (100000 : ℝ) ≤ m := by exact_mod_cast (show 100000 ≤ m by omega)
     have h3 : (#(af IM) : ℝ) - (#N : ℝ) ≤ (#(af G) : ℝ) := by rw [← h1, a7 (ai ag)]
     have lz := am this l.le; linarith only [dP, h2, h3, lz]
    have jI := fP U fB hKR hKc hv.2.1 hZ (aa (aa ag c2) (aB _ _)) aS wI.2
     (cT := 3) bh T (fun C hC => K C (mF hC).1) jN
     F' (fun _ => kB) (af G) (Finset.Subset.refl _) lJ (fun _ _ => rfl)
     (bj b2) jR (fun p _ => dc b2 p)
     (fun C hC p hp => by
      have kA := (mF hC).1; have kT : J ∈ T := ae.2 ⟨b4, fun _ _ => rfl⟩; have kh := jN C hC J kT
      rcases mP (mF hp).1 with ⟨hp1, j0⟩; have jL : p.1 ∈ B := c2 (ag hp1)
      have hW : p.2 ∈ B := c2 (ag j0)
      refine cU (K C kA).1 (K C kA).2 jL hW (fun z k5 kK => ae.2 ⟨k5, fun i => ?_⟩)
      have kc : s1 i ∉ G := fun h => by
       rcases mS h with ⟨hmid, hnS1⟩; exact hnS1 (cF.2 ⟨b0 _ (bL i), hmid⟩)
      have kQ : s1 i ∈ Eᶜ := dp (ag (Y i))
      have jS : s1 i ∉ x := fun h => (mS (aB _ _ (ag (Y i)))).2 (hKR h)
      have j1 : ∀ q ∈ Eᶜ, C.compose (s1 i) q = J.compose (s1 i) q := fun q hq =>
       kh (s1 i, q) (az.2 ⟨ay.2 ⟨kQ, hq⟩, fun hu => (mU hu).elim (fun ho => kc (mP (mF ho).1).1)
         (fun hk => jS (mP hk).1)⟩)
      have hT := (C.associative (s1 i) p.1 p.2).symm
      rw [kK, bB, j1 z (fB k5), j1 p.1 (dp jL)] at hT; rw [hT]
      cases hv1 : J.compose (s1 i) p.1 with
      | none => rfl
      | some v =>
       simp only [bB]
       by_cases kt : v = p.1
       · subst kt; simp [kK]
       · rw [bX kt]; have hD := bH (p := (s1 i, p.1)) (K J b4).1 (K J b4).2 kQ (dp jL)
         rw [hv1] at hD; dsimp [a1] at hD; split_ifs at hD
         · simp only [ad, aN, bc, a4, Option.some.injEq] at hD
           rcases hD with ⟨u', hu' | rfl | rfl, rfl⟩ | rfl
           · exact kh (u', p.2) (az.2
              ⟨ay.2 ⟨fB hu', dp hW⟩, fun hu => (mU hu).elim (fun ho => (mS (aB _ _ (c2
                 (ag (mP (mF ho).1).1)))).2 hu')
                (fun hk => (mS (aB _ _ hW)).2 (mP hk).2)⟩)
           · exact j1 p.2 (dp hW)
           · exact (kt rfl).elim
           · have kV := bp.1 (K C kA).1; have j9 := bp.1 (K J b4).1
             have he : sr (s1 i) ∈ E := j9.1 ▸ aX j9.2.1 (s1 i) ▸ d9 J (s1 i)
             rw [dn (kV.1.symm ▸ he), dn (j9.1.symm ▸ he), kV.2.1, j9.2.1]
         · simp at hD)
    rw [bF] at jI; exact aa (eC _ _) jI
   have jY : (0 : ℝ) < (↑(t + 3) : ℝ) ^ #N := ao (aE _) _
   have kk : 0 < (2 : ℝ) ^ m := ao (by norm_num) m
   have hN := ap kk (a3 (26 * ((j.d + (j.k - kB) : ℕ) : ℝ) * m))
   have hF : (0 : ℝ) < (↑(kB + 3) : ℝ) ^ #(af G) := ao (aE _) _
   refine aa (ak ih W.le) (d5 U W (ap jY (ap hN hF)) ?_)
   rw [ax jY.ne' (ap hN hF).ne', ax hN.ne' hF.ne', ax kk.ne' (dt _), aD, aD, bv, aD]
   have jX : 1200 * (j.e : ℝ) / m ≤ ↑(j.k - kB) := by
    have kO : Δ ≤ j.k := by
     exact_mod_cast (show (Δ : ℝ) ≤ j.k by have jM : (0 : ℝ) ≤ j.k := ah _; linarith only [b7, jM])
    rw [show j.k - kB = Δ - j.d by dsimp only [kB]; omega, a7 h5]
    have jU : (j.d : ℝ) < 1800 * (j.e : ℝ) / m := a8 (fun h => b1 (oL h))
    have ht : 1200 * (j.e : ℝ) / m = 3000 * (j.e : ℝ) / m - 1800 * (j.e : ℝ) / m := by ring
    linarith only [hP, jU, ht]
   have O0 : af G ⊆ af IM := fun p hp => ae.2 ⟨dW ag ag (mF hp).1, (mF hp).2⟩
   have jW : (#N : ℝ) + (#(af G) : ℝ) = ((M * (M - 1) : ℕ) : ℝ) := by
    exact_mod_cast (cl IM ▸ dj O0)
   have jO : (65 / 100 : ℝ) * m ^ 2 ≤ (#(af G) : ℝ) := by
    have hle : (#N : ℝ) ≤ 20000 * m := by exact_mod_cast d1
    have hm7 : (10 ^ 7 : ℝ) ≤ m := by exact_mod_cast (show 10 ^ 7 ≤ m by omega)
    have lH : (#(af G) : ℝ) + #N = #(af IM) := by exact_mod_cast (add_comm (#N) _ ▸ dj O0)
    linarith only [dP, lH, hle, am hm7 l.le]
   have hΔ : (↑(j.k - kB) : ℝ) ≤ 3000 * (j.e : ℝ) / m + 1 := aa
    (aU.2 (show j.k - kB ≤ Δ by dsimp only [kB]; omega))
    (cx (a5 (al (by norm_num : (0 : ℝ) ≤ 3000) c3) l.le)).le
   obtain ⟨hK, h7, kw⟩ := gaR U aS wI heL_gt hZ d1 jX jO hΔ
   rw [ds j.d]; have c5 := al l.le (ar U).le; have hM : 0 ≤ (1 / 8 : ℝ) * j.d * m * V := by
    rw [bd (_ * _)]; exact al (al (by norm_num) (ah _)) c5
   have hy : 0 ≤ (1 / 10 ^ 12 : ℝ) * ↑(j.a + j.b) * (m : ℝ) * V := by
    rw [bd (_ * _)]; exact al (al (by norm_num) (ah _)) c5
   have kd : #N * log ↑(j.k + 3) + (#(af G) : ℝ) * log ↑(j.k + 3) =
    ((M * (M - 1) : ℕ) : ℝ) * log ↑(j.k + 3) := by
    rw [← add_mul, jW]
   have jH := al c3 (ar U).le
   have kP : 26 * ((j.d : ℝ) + ↑(j.k - kB)) * (m : ℝ) =
    26 * (j.d : ℝ) * m + 26 * (↑(j.k - kB) : ℝ) * m := by ring
   change log (bI m t u i0 q0 j pS pP Bg Bg) + _ + 2 * (m : ℝ) ≤ log (au m : ℝ)
   dsimp only at hw
   linarith only [hw, X, hK, h7, kw, kP, kd, hM, hy, jH]
 · have hD2 : j.e < 2 * ∑ a ∈ o, c6 a := by omega
   have dN : ∀ C ∈ sF, ∃ a_sp ∈ o,
    3 * #(IM.filter fun y => C.compose a_sp y = some y) ≤ 2 * M := by
    intro C hC; by_contra d2
    have h6 : o ⊆ sQ := fun a ha => by
     rw [← (hmeta C hC).2.2]
     have k1 : 2 * M < 3 * #(IM.filter fun y => C.compose a y = some y) :=
      a8 (fun h => d2 ⟨a, ha, h⟩)
     have lR : #(IM.filter fun y => C.compose a y = some y) ≤
      #(B.filter fun y => C.compose a y = some y) :=
      ai (gq _ c2)
     have h17 : 17 * m ≤ 20 * M := by exact_mod_cast (show (17 : ℝ) * m ≤ 20 * M by linarith only
       [cR])
     exact ae.2 ⟨aB _ _ ha,
      oR (show m ≤ 2 * #(B.filter fun y => C.compose a y = some y) by omega)⟩
    have lf : (j.e : ℝ) ≤ 2 * (#o : ℝ) * j.k := by
     have : ∑ a ∈ o, c6 a ≤ #o * j.k := by
      calc ∑ a ∈ o, c6 a ≤ ∑ _a ∈ o, j.k :=
            aY (fun a _ => hKc ▸ cw _ _)
       _ = #o * j.k := by simp
     have hr : (j.e : ℝ) ≤ 2 * ((#o : ℝ) * j.k) := by
      exact_mod_cast (show j.e ≤ 2 * (#o * j.k) by omega)
     linarith
    have ke : (j.e : ℝ) * V / (2 * (m : ℝ)) ≤ (↑(j.a + j.b) : ℝ) := by
     have h1 : (#o : ℝ) ≤ ↑(j.a + j.b) := by
      have := haR ▸ ai h6; exact_mod_cast (show #o ≤ j.a + j.b by omega)
     refine aa ?_ h1
     rw [aI (ap (by norm_num : (0 : ℝ) < 2) l)]
     have := ak wI.2 (al (by norm_num : (0 : ℝ) ≤ 2) (ah #o))
     have h2 : (j.e : ℝ) ≤ (62 / 50 : ℝ) * #o * m / V := by
      calc (j.e : ℝ) ≤ (2 * (#o : ℝ)) * ((31 / 50 : ℝ) * m / V) := by linarith
       _ = _ := by ring
     have := (aK (ar U)).1 h2; linarith [al (ah #o) l.le]
    have lc : 210 * (j.e : ℝ) ≤ (1 / 10 ^ 12 : ℝ) * ↑(j.a + j.b) * (m : ℝ) := by
     calc 210 * (j.e : ℝ)
          ≤ (1 / 10 ^ 12 : ℝ) * ((j.e : ℝ) * V / (2 * (m : ℝ))) * (m : ℝ) := by
            have h := ak kn (ah j.e); field_simp; nlinarith only [h, l]
      _ ≤ _ := am
        (ak ke (by norm_num)) l.le
    exact b1 (oR (by assumption))
   have dL := jv U hv wI fB c2 hKR hKc aS hh cR dP b8 kE
    F sF L K hag hFc hFm b5 (aB _ _) (fun _ h => (mF h).2) dN
   have kj : (0 : ℝ) < (↑(j.k + 3) : ℝ) ^ (M * (M - 1)) := ao (aE _) _
   refine aa (ak dL W.le) (d5 U W (ap (a3 _) kj) ?_)
   rw [ax (dt _) kj.ne', bv, aD]; have gR : 205 * (j.e : ℝ) * V ≤ (1 / 100 : ℝ) * m ^ 2 := by
    have := ak wI.2 (al (by norm_num : (0 : ℝ) ≤ 3 / 100000) l.le)
    have h1 : (j.e : ℝ) * V ≤ (3 / 100000 : ℝ) * (31 / 50 : ℝ) * m ^ 2 := (aK (ar U)).1 (by
      calc (j.e : ℝ) ≤ (3 / 100000 : ℝ) * m * ((31 / 50 : ℝ) * m / V) := by linarith only [b8, this]
       _ = _ := by ring)
    linarith only [h1, aF (m : ℝ)]
   have c5 := al l.le (ar U).le; have hM : 0 ≤ (1 / 8 : ℝ) * j.d * m * V := by
    rw [bd (_ * _)]; exact al (al (by norm_num) (ah _)) c5
   have hy : 0 ≤ (1 / 10 ^ 12 : ℝ) * ↑(j.a + j.b) * (m : ℝ) * V := by
    rw [bd (_ * _)]; exact al (al (by norm_num) (ah _)) c5
   have kL := al l.le (aa (by norm_num) bf.1.le); have kM := al (ah j.d) l.le
   change log (bI m t u i0 q0 j pS pP Bg Bg) + _ + 2 * (m : ℝ) ≤ log (au m : ℝ)
   dsimp only at hw
   linarith only [hw, X, gR, kM, hM, hy, kL, aF (m : ℝ)]
/-! ## Section 6: Core Regimes and Categorical KRS Bound -/
private lemma ib : (1 / 2 : ℝ) ≤ log 2 := by
 have h1 : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by linarith [cI (-(1 / 2))]
 have b : exp (1 / 2) ≤ 2 := by
  have c := ak h1 (a3 (1 / 2)).le; rw [← ct, add_neg_cancel, exp_zero] at c; linarith
 exact (bv (1 / 2 : ℝ)) ▸ aH (a3 _) b
private lemma cM {m : ℕ} (b : aG m) : (10 ^ 24 : ℝ) ≤ m := by
 have h1 := bR (aV m b); unfold aG at b; linarith
private lemma ig {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (P b : At n → Prop) {d : DecidablePred P} {i : DecidablePred b}
 (c : ∀ C ∈ aq E sr tg, P C → b (aZ C)) :
 #(@Finset.filter _ P d (aq E sr tg)) ≤ #(@Finset.filter _ b i (aq E tg sr)) :=
 eE aZ
  (fun C j => by
   rcases (@ae _ P d _ C).1 j with ⟨hCf, hPC⟩
   exact (@ae _ b i _ _).2 ⟨fJ hCf, c C hCf hPC⟩)
  (fun _ _ _ _ h => jj n h)
private lemma ii {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {R : Fs (Fin n)} (h : bW E sr tg R) : bW E tg sr R := by
 rcases h with ⟨hRA, hlo, hhi, hdom⟩
 refine ⟨hRA, hlo, hhi, ?_⟩
 have b : #(((Eᶜ \ R) ×ˢ (Eᶜ \ R)).filter fun p => tg p.1 = sr p.2) =
  #(((Eᶜ \ R) ×ˢ (Eᶜ \ R)).filter fun p => sr p.1 = tg p.2) :=
  Finset.card_bij (fun p _ => (p.2, p.1))
   (fun p c => by
    rcases mF c with ⟨hp1, hp2⟩; rcases mP hp1 with ⟨h1, h2⟩
    exact ae.2 ⟨ay.2 ⟨h2, h1⟩, hp2.symm⟩)
   (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
   (fun p c => by
    rcases mF c with ⟨hp1, hp2⟩; rcases mP hp1 with ⟨h1, h2⟩
    exact ⟨(p.2, p.1), ae.2 ⟨ay.2 ⟨h2, h1⟩, hp2.symm⟩, rfl⟩)
 rwa [← b]
private lemma g1 {n : ℕ} (m : ℕ) (b : Fs (Fin n)) (C : At n) :
 bV m b (aZ C) = bU m b C := rfl
private lemma gY {n : ℕ} (m : ℕ) (b : Fs (Fin n)) (C : At n) :
 bU m b (aZ C) = bV m b C := rfl
private lemma g6 {n : ℕ} (m : ℕ) (R c : Fs (Fin n))
 (y : R.Nonempty) (C : At n) :
 let s := bg m R c y C
 bg m R c y (aZ C) =
  { k := s.k, u := s.v, v := s.u, w := s.w,
    e := s.f, f := s.e, a := s.b, b := s.a } := by
 classical
 have j : ∀ (S : Fs (Fin n)) (P x : Fin n → Prop) [DecidablePred P] [DecidablePred x],
  (∀ z, P z ↔ x z) → #(S.filter P) = #(S.filter x) := fun S P x _ _ h =>
  le_antisymm (ai (fun _ q => ae.2 ⟨(mF q).1, (h _).1 (mF q).2⟩)) (ai (fun _ q =>
    ae.2 ⟨(mF q).1, (h _).2 (mF q).2⟩))
 have o : ∀ d i, bl m c (aZ C) d i ↔ bt m c C d i := fun _ _ => Iff.rfl
 have l : ∀ d i, bt m c (aZ C) d i ↔ bl m c C d i := fun _ _ => Iff.rfl; dsimp only [bg]
 simp only [gW, g4, fZ, i3, g1, gY]
 congr 1
 · exact j _ _ _ (fun z => by rw [o, l, and_comm])
 · exact j _ _ _ (fun z => by rw [o, l, and_comm])
 · exact j _ _ _ (fun z => by rw [o, l, and_comm])
private lemma de {n : ℕ} {sr tg : Fin n → Fin n} {I : Fs (Fin n)}
 {b c : Fin n} (h0 : 98 * #I < 100 * #(aj sr tg I b))
 (h1 : 98 * #I < 100 * #(aj sr tg I c)) : b = c := by
 by_contra i
 have l : Disjoint (aj sr tg I b) (aj sr tg I c) := co.2 (fun x d j =>
   i ((mF d).2.1.symm.trans (mF j).2.1))
 have k : #(aj sr tg I b ∪ aj sr tg I c) ≤ #I := ai (cy (aB _ _) (aB _ _)); rw [ej l] at k; omega
private lemma jD {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (F : aG Eᶜ.card) :
 open scoped Classical in
 let m := Eᶜ.card
 (#((aq E sr tg).filter (fun C => bW E sr tg (ac E C) ∧ ∀ hR : (ac E C).Nonempty, ∀ i : Fin n,
    let j := aj sr tg (Eᶜ \ ac E C) i
    98 * #(Eᶜ \ ac E C) < 100 * #j →
    let c := bg m (ac E C) j hR C
    b9 m c.k ∧ ((m : ℝ) / 20 < (c.e : ℝ) ∨ (m : ℝ) / 20 < (c.f : ℝ)))) : ℝ) ≤
  2 * (au m : ℝ) := by
 classical
 intro m
 let B (E' : Fs (Fin n)) (s t : Fin n → Fin n) (C : At n) : Prop := bW E' s t (ac E' C) ∧
   ∀ hR : (ac E' C).Nonempty, ∀ i : Fin n,
    98 * #(E'ᶜ \ ac E' C) < 100 * #(aj s t (E'ᶜ \ ac E' C) i) →
    let c := bg E'ᶜ.card (ac E' C) (aj s t (E'ᶜ \ ac E' C) i) hR C
    b9 E'ᶜ.card c.k ∧ (((E'ᶜ.card : ℝ) / 20 < (c.e : ℝ) ∧ c.f ≤ c.e) ∨
     ((c.e : ℝ) ≤ (E'ᶜ.card : ℝ) / 20 ∧ (c.f : ℝ) ≤ (E'ᶜ.card : ℝ) / 20 ∧
      (100 ≤ c.d ∨ 10 ^ 14 ≤ c.a + c.b)))
 let I (C : At n) : Prop := B E tg sr (aZ C)
 have x : (aq E sr tg).filter (fun C => bW E sr tg (ac E C) ∧
   ∀ hR : (ac E C).Nonempty, ∀ i : Fin n, 98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) i) →
    let c := bg m (ac E C) (aj sr tg (Eᶜ \ ac E C) i) hR C
    b9 m c.k ∧ ((m : ℝ) / 20 < (c.e : ℝ) ∨ (m : ℝ) / 20 < (c.f : ℝ))) ⊆
  (aq E sr tg).filter (B E sr tg) ∪ (aq E sr tg).filter I := by
  intro C K; rcases mF K with ⟨hCf, hmain, hP⟩
  obtain ⟨q, _, i, o, _⟩ := fr F hmain
  set j := aj sr tg (Eᶜ \ ac E C) i; set c := bg m (ac E C) j q C
  rcases le_total c.f c.e with hle | hle
  · refine ad.2 (oL (ae.2 ⟨hCf, hmain, fun w v l => ?_⟩))
    cases de o l
    rcases hP q i o with ⟨hw, h1 | z⟩
    · exact ⟨hw, oL ⟨h1, hle⟩⟩
    · exact ⟨hw, oL ⟨bC z (aU.2 hle), hle⟩⟩
  · refine ad.2 (oR (ae.2 ⟨hCf, ?_⟩))
    refine ⟨(dB E C).symm ▸ ii hmain, fun w v l => ?_⟩
    have M : (ac E C).Nonempty := (dB E C) ▸ w
    have y : 98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) v) := by
     simpa only [dB, ec] using l
    cases de o y
    have G : bg m (ac E (aZ C)) (aj tg sr (Eᶜ \ ac E (aZ C)) i) w (aZ C) =
     bg m (ac E C) j q (aZ C) := by
     have L := dB E C
     revert w; rw [L, ec]; intro _; rfl
    rw [G, g6]; rcases hP q i o with ⟨hw, h1 | z⟩
    · exact ⟨hw, oL ⟨bC h1 (aU.2 hle), hle⟩⟩
    · exact ⟨hw, oL ⟨z, hle⟩⟩
 have h1 : (#((aq E sr tg).filter (B E sr tg)) : ℝ) ≤ (au m : ℝ) := ga E sr tg F
 have z : (#((aq E sr tg).filter I) : ℝ) ≤ (au m : ℝ) :=
  aa (ca (ig E sr tg I (B E tg sr) (fun _ _ h => h))) (ga E tg sr F)
 have J := ca (aa (ai x) (aw _ _)); rw [ds] at J; linarith only [J, h1, z]
private def eg (m : ℕ) (c : Si) : Prop :=
 b9 m c.k ∧ (c.e : ℝ) ≤ (m : ℝ) / 20 ∧ (c.f : ℝ) ≤ (m : ℝ) / 20 ∧ c.d < 100 ∧ c.a + c.b < 10 ^ 14
private def cd {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (C : At n) : Prop :=
 bW E sr tg (ac E C) ∧ ∀ hR : (ac E C).Nonempty, ∀ b : Fin n,
   98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) b) →
   eg Eᶜ.card (bg Eᶜ.card (ac E C) (aj sr tg (Eᶜ \ ac E C) b) hR C)
private lemma i4 {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 {C : At n} (h : cd E sr tg C) :
 cd E tg sr (aZ C) := by
 rcases h with ⟨hmain, hP⟩
 refine ⟨(dB E C).symm ▸ ii hmain, fun i c b => ?_⟩
 have k := dB E C
 revert i b; rw [k, ec]; intro j b; rcases hP j c b with ⟨hw, heL, heR, hd, ha⟩; rw [g6]
 refine ⟨hw, heR, heL, ?_, by dsimp only; omega⟩
 dsimp only [Si.d] at hd ⊢; omega
private lemma eO {m t u i0 q0 pS pP : ℕ} (X : aG m)
 (O : (t : ℝ) ≤ 13 * (m : ℝ) / log m)
 (hu : u = m - t) (G : 98 * u < 100 * i0) (_hi0_hi : i0 ≤ u)
 {i : Si} (_hv : i.V m t) (Y : eg m i)
 (N : q0 = if i.d = 0 then 0 else ceil (800000 * log m))
 (I : pS ≤ i.a + i.b) (pL : pP ≤ 2 * q0 + 2 * i.w) :
 let o := i0 - pS - pP
 (97 / 100 : ℝ) * m ≤ i0 ∧ pS + pP ≤ m / 1000 ∧ (96 / 100 : ℝ) * m ≤ o ∧ 10000 ≤ i.k ∧
  (↑(t + 3) : ℝ) ≤ (m : ℝ) ∧
  ↑(i.k * t) * log ↑(t + 2) ≤ (m : ℝ) ^ 2 / 10 ^ 20 := by
 intro o; set z := log m; have l : (10 ^ 24 : ℝ) ≤ z := X; have c : (0 : ℝ) < m := aV m X
 have M : (10 ^ 24 : ℝ) ≤ m := cM X; have b1 : (10 ^ 16 : ℝ) * z ^ 7 ≤ (m : ℝ) := dZ X
 have L : (1 : ℝ) ≤ z := by linarith only [l]
 have y : z ≤ (m : ℝ) / 10 ^ 16 := by
  have h1 : z ≤ z ^ 7 := le_self_pow₀ L (by omega)
  linarith only [b1, ak h1 (show (0 : ℝ) ≤ 10 ^ 16 by norm_num)]
 have j : (t : ℝ) ≤ (m : ℝ) / 10 ^ 20 := aa O ((aI (by linarith only [l])).2 (by
   calc 13 * (m : ℝ) ≤ (m : ℝ) / 10 ^ 20 * 10 ^ 24 := by linarith only [c]
    _ ≤ (m : ℝ) / 10 ^ 20 * z := ak l (by positivity)))
 have b4 : t ≤ m := by exact_mod_cast (show (t : ℝ) ≤ m by linarith only [j, c])
 have W : (u : ℝ) = m - (t : ℝ) := by rw [hu, a7 b4]
 have U : (98 : ℝ) * u ≤ 100 * (i0 : ℝ) := by exact_mod_cast dU G
 have q : (97 / 100 : ℝ) * m ≤ i0 := by linarith only [U, W, j, c]
 have B : (q0 : ℝ) ≤ 800001 * z := by
  rw [N]; split_ifs
  · rw [bs]; positivity
  · have h1 := (cx (show 0 ≤ 800000 * z by positivity)).le; linarith only [h1, L]
 have ab : (i.w : ℝ) ≤ 100 := by
  have := Y.2.2.2.1; dsimp only [Si.d] at this; exact_mod_cast (by omega : i.w ≤ 100)
 have v : (↑(pS + pP) : ℝ) ≤ (m : ℝ) / 2000 := by
  have hs : (pS : ℝ) ≤ 10 ^ 14 := by exact_mod_cast aa I Y.2.2.2.2.le
  have hp : (pP : ℝ) ≤ 2 * (q0 : ℝ) + 2 * (i.w : ℝ) := by exact_mod_cast pL
  push_cast; linarith only [hs, hp, B, ab, y, M]
 have b2 : pS + pP ≤ m / 1000 := (el (by norm_num)).2 (by
  have : (↑(pS + pP) : ℝ) * 1000 ≤ (m : ℝ) := by linarith only [v, c]
  exact_mod_cast this)
 have F : pS + pP ≤ i0 := by
  have : (↑(pS + pP) : ℝ) ≤ (i0 : ℝ) := by linarith only [v, q, c]
  exact_mod_cast this
 have J : (96 / 100 : ℝ) * m ≤ o := by
  have ha : (o : ℝ) = i0 - (↑(pS + pP) : ℝ) := by
   have : o = i0 - (pS + pP) := by dsimp only [o]; omega
   rw [this, a7 F]
  linarith only [ha, q, v, c]
 have K : 10000 ≤ i.k := by
  have h1 : 10000 ≤ (2 / 5 : ℝ) * m / z := (aK (by linarith only [l])).2 (by linarith only [y, c])
  exact_mod_cast aa h1 Y.1.1
 have x : (↑(t + 3) : ℝ) ≤ (m : ℝ) := by push_cast; linarith only [j, M]
 have aS : ↑(i.k * t) * log ↑(t + 2) ≤ (m : ℝ) ^ 2 / 10 ^ 20 := by
  have T : log ↑(t + 2) ≤ z := aH (by positivity) (by push_cast at x ⊢; linarith only [x])
  have b3 : i.k * log ↑(t + 2) ≤ m := by
   calc i.k * log ↑(t + 2)
        ≤ ((31 / 50 : ℝ) * m / z) * z := av Y.1.2 T
          (bb (by exact_mod_cast (by omega : 1 ≤ t + 2))) (by positivity)
    _ = (31 / 50 : ℝ) * m := div_mul_cancel₀ _ (by linarith only [l])
    _ ≤ (m : ℝ) := by linarith only [c]
  rw [aW, mul_right_comm]
  calc i.k * log ↑(t + 2) * (t : ℝ)
       ≤ (m : ℝ) * ((m : ℝ) / 10 ^ 20) := av b3 j (ah t) c.le
   _ = (m : ℝ) ^ 2 / 10 ^ 20 := by ring
 exact ⟨q, b2, J, K, x, aS⟩
private lemma gv {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (O : aG Eᶜ.card) (Q9 : At n → Prop)
 (b6 : ∀ (R : Fs (Fin n)) (_ : bW E sr tg R) (o : R.Nonempty)
  (j : Fin n) (_ : 98 * #(Eᶜ \ R) < 100 * #(aj sr tg (Eᶜ \ R) j))
  (i : Si) (_ : i.V Eᶜ.card #R) (_ : eg Eᶜ.card i)
  (q SL sQ IM : Fs (Fin n)) (pP : ℕ)
  (F : Fin n × Fin n → Fs (Fin n)) (sF : Fs (At n)),
  let m := Eᶜ.card; let I := Eᶜ \ R; let c := aj sr tg I j
  let q0 := if i.d = 0 then 0 else ceil (800000 * log m); let pS := #(SL ∪ sQ)
  let M := #c - pS - pP
  sF.Nonempty → q ⊆ R → #q = i.k →
  SL ⊆ c → sQ ⊆ c →
  IM ⊆ c \ (SL ∪ sQ) →
  pP ≤ 2 * q0 + 2 * i.w →
  pP = #((c \ (SL ∪ sQ)) \ IM) →
  pS ≤ i.a + i.b →
  #IM = M →
  (∀ C ∈ sF, C ∈ aq E sr tg ∧ ac E C = R ∧ bg m R c o C = i ∧ Q9 C ∧ aM m R c C o = q ∧
   bV m c C = SL ∧ bU m c C = sQ) →
  (∀ cR ∈ sF, ∀ b3 ∈ sF, ∀ p ∈ (I ×ˢ R) ∪ (R ×ˢ I) ∪ ((R \ q) ×ˢ R) ∪ ((I ×ˢ I) \ af IM),
    cR.compose p.1 p.2 = b3.compose p.1 p.2) →
  (∀ p ∈ af IM, F p ⊆ R ∧ #(F p) ≤ i.k) →
  (∀ C ∈ sF, ∀ p ∈ af IM, ∀ z ∈ R, C.compose p.1 p.2 = some z → z ∈ F p) →
  log #sF ≤ ((M * (M - 1) : ℕ) : ℝ) * log ↑(i.k + 3) + m * log 2 + 26 * (i.d : ℝ) * m -
    11 * m * log m) :
 open scoped Classical in
 (#((aq E sr tg).filter fun C => cd E sr tg C ∧ Q9 C) : ℝ) ≤ (au Eᶜ.card : ℝ) := by
 classical
 set m := Eᶜ.card; set Lm := log m; have T : (0 : ℝ) < m := aV m O
 have dQ : (10 ^ 8 : ℝ) ≤ Lm := aT O
 let P' (C : At n) : Prop := Q9 C ∧ ∀ hR : (ac E C).Nonempty, ∀ j : Fin n,
  98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) j) →
  eg m (bg m (ac E C) (aj sr tg (Eᶜ \ ac E C) j) hR C)
 refine aa (aU.2 (cp _ _ _ _ (fun _ hf h => ⟨hf, h.1.1, h.2, h.1.2⟩)))
  (e7 E sr tg O P' (au m : ℝ) (bT m) (fun R hR o j y c5 i hv N l => ?_))
 set t := #R; set I := Eᶜ \ R; set u := #I; set c := aj sr tg I j; set i0 := #c
 by_cases cQ : eg m i; swap
 · rw [show N = ∅ from eD.2 (fun C hC => by
    rcases l C hC with ⟨_, ⟨_, hP⟩, hRC, hidx⟩
    subst hRC; exact cQ (hidx ▸ hP o j y)),
    bx, bs]; positivity
 rcases hR with ⟨hRA, ht_lo, ht_hi, hdom⟩; have c3 : bW E sr tg R := ⟨hRA, ht_lo, ht_hi, hdom⟩
 have hu : u = m - t := aO hRA; have v : i0 ≤ u := ai (aB _ _)
 have G : i0 ≤ m := aa v (hu ▸ bk m t); have hIA : c ⊆ Eᶜ := aa (aB _ _) ag
 set Bg : ℝ := (↑(t + 3) : ℝ) ^ i0
 refine fD E sr tg O R hRA o j c5 i hv N (fun C hC => let ⟨hf, _, hr, hi⟩ := l C hC; ⟨hf, hr, hi⟩)
  _ (du (bT m) (ap (ao two_pos _) (ao (aE _) _)))
  (fun q SL sQ IM pP F sF sU sN hKR hKc hstL hstR hstLc hstRc hI pL hpre_eq iC kS hag fS fM => ?_)
 set q0 := if i.d = 0 then 0 else ceil (800000 * Lm); set pS := #(SL ∪ sQ)
 have dq : i.a ≤ pS := hstLc ▸ ai eJ; have c2 : i.b ≤ pS := hstRc ▸ ai fE
 have x : pS ≤ i.a + i.b := hstLc ▸ hstRc ▸ aw SL sQ; have W : pS ≤ i0 := ai (cy hstL hstR)
 have U : pP ≤ i0 - pS := by rw [hpre_eq, ← aO (cy hstL hstR)]; exact ai ag
 rcases sN with ⟨C_ref, hCref⟩; have b4 := l _ (sU hCref)
 obtain ⟨L, K⟩ := e8 o hKc b4.2.2.2 (kS C_ref hCref).1
 have J : 0 < bI m t u i0 q0 i pS pP Bg Bg := fm (by positivity) (by positivity) L K
 have b2 := eO O ht_hi hu y v hv cQ rfl x pL
 have dp := gQ O ht_hi hu y v hv cQ.1 rfl dq c2 x W pL U L K
 have b7 := es O ht_hi G cQ.1.1 cQ.1.2 b2.1 cQ.2.1
 have b8 : log ((choose (i.k * i0) i.f : ℝ) * (↑(t + 2) : ℝ) ^ i.f) ≤ (11 / 100 : ℝ) * m * Lm := by
  rw [bm i.k i0]; exact es O ht_hi G cQ.1.1 cQ.1.2 b2.1 cQ.2.2.1
 have B : (0 : ℝ) < #sF := a2.2 (bq.2 ⟨C_ref, hCref⟩)
 have d1 := b6 R c3 o j y i hv cQ q SL sQ IM pP F sF
  ⟨C_ref, hCref⟩ hKR hKc hstL hstR hI pL hpre_eq x iC
  (fun C hC => by
   rcases l _ (sU hC) with ⟨hf, ⟨hQ, _⟩, hRC, hidx⟩; rcases kS C hC with ⟨h1, h2, h3⟩
   exact ⟨hf, hRC, hidx, hQ, h1, h2, h3⟩)
  hag fS fM
 refine d5 O J B ?_
 have X : 0 ≤ (1 / 8 : ℝ) * i.d * m * Lm := by positivity
 have Y : 0 ≤ (1 / 10 ^ 12 : ℝ) * ↑(i.a + i.b) * (m : ℝ) * Lm := by positivity
 have b5 : 0 < (m : ℝ) * Lm := ap T (by linarith only [dQ])
 linarith only [dp, b7, b8, d1, X, Y, b5]
private lemma g7 {n : ℕ} {m k₀ d : ℕ} (G : aG m)
 {R k : Fs (Fin n)} (ab : k ⊆ R) (O : #k = k₀) (b5 : k₀ + d = #R)
 (w : (#R : ℝ) ≤ 13 * (m : ℝ) / log m)
 (q : (k₀ : ℝ) ≤ (31 / 50 : ℝ) * m / log m)
 (b : Fs (Fin n × Fin n)) (B : (m : ℝ) ^ 2 / 5 ≤ (#b : ℝ))
 (F : Fin n × Fin n → Fs (Fin n)) (W : ∀ p ∈ b, F p ⊆ R ∧ #(F p) ≤ k₀)
 (c : ℕ) (hc : c ≤ 3)
 (i : ℝ) (l : 0 ≤ i) :
 ∑ U ∈ k.powerset, (↑(#R + 2) : ℝ) ^ (#U * #R) * ((∏ p ∈ b, ((#(F p \ U) + c : ℕ) : ℝ)) * i) ≤
  (2 : ℝ) ^ m * exp (26 * (d : ℝ) * m) * ((↑(k₀ + c) : ℝ) ^ #b * i) := by
 set v := log m; have o : (10 ^ 8 : ℝ) ≤ v := aT G; have j : (0 : ℝ) < m := aV m G
 have T : (10 ^ 24 : ℝ) ≤ m := cM G; have z : #R * log ↑(#R + 2) ≤ 13 * (m : ℝ) := by
  have c2 : log ↑(#R + 2) ≤ v := aH (by positivity) (by
    have h1 : (#R : ℝ) ≤ (m : ℝ) / 2 := aa w ((aI (ar G)).2 (by nlinarith only [j, o]))
    push_cast; linarith only [h1, T])
  calc #R * log ↑(#R + 2)
       ≤ (13 * (m : ℝ) / v) * v := av w c2
         (bb (by exact_mod_cast (by omega : 1 ≤ #R + 2))) (by positivity)
   _ = 13 * (m : ℝ) := div_mul_cancel₀ _ (by linarith only [o])
 have b1 : k₀ ≤ m := by
  have h1 : (k₀ : ℝ) ≤ m := aa q ((aI (ar G)).2 (by nlinarith only [j, o])); exact_mod_cast h1
 have M : ∀ U ∈ k.powerset, (↑(#R + 2) : ℝ) ^ (#U * #R) *
   ((∏ p ∈ b, ((#(F p \ U) + c : ℕ) : ℝ)) * i) ≤
  exp (26 * (d : ℝ) * m) * ((↑(k₀ + c) : ℝ) ^ #b * i) := by
  intro U hU; set s := #U; have b4 : U ⊆ R := aa (a6.1 hU) ab
  have I : (↑(#R + 2) : ℝ) ^ (s * #R) ≤ exp (13 * (s : ℝ) * m) := by
   rw [← cJ (by positivity) (a3 _), aD, bv, aW, bd]; have := ak z (ah s); linarith only [this]
  by_cases V : s ≤ 2 * d
  · have he : exp (13 * (s : ℝ) * m) ≤ exp (26 * (d : ℝ) * m) := cG.2 (by
      have c5 : (s : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast V
      nlinarith only [c5, j])
    have K : (∏ p ∈ b, ((#(F p \ U) + c : ℕ) : ℝ)) ≤ (↑(k₀ + c) : ℝ) ^ #b := by
     have h1 : (∏ p ∈ b, (#(F p \ U) + c)) ≤ ∏ _p ∈ b, (k₀ + c) := ch (fun p hp => dm
       (aa (ai ag) (W p hp).2) c)
     rw [bF] at h1; exact_mod_cast h1
    exact av (aa I he) (am K l) (al (ck (fun _ _ => ah _)) l) (a3 _).le
  · have aS : 2 * d < s := a8 V; have hsk : s ≤ k₀ := O ▸ ai (a6.1 hU)
    have x : (0 : ℝ) < ↑(k₀ + c) := a2.2 (by omega)
    have K : (∏ p ∈ b, ((#(F p \ U) + c : ℕ) : ℝ)) ≤
     exp (-(#b : ℝ) * ((s : ℝ) / (2 * (↑(k₀ + c) : ℝ)))) * (↑(k₀ + c) : ℝ) ^ #b := by
     have L : ∀ p ∈ b, ((#(F p \ U) + c : ℕ) : ℝ) ≤
      exp (-((s : ℝ) / (2 * (↑(k₀ + c) : ℝ)))) * (↑(k₀ + c) : ℝ) := by
      intro p hp; have c6 : #(F p \ U) ≤ k₀ + d - s := by
       have h1 := ai (gw (W p hp).1 (Finset.Subset.refl U)); rwa [aO b4, ← b5] at h1
      have h2 : 2 * (#(F p \ U) + c) + s ≤ 2 * (k₀ + c) := by omega
      have c4 : (2 : ℝ) * ((#(F p \ U) + c : ℕ) : ℝ) + s ≤
       2 * (↑(k₀ + c) : ℝ) := by exact_mod_cast h2
      have b3 := cI (-((s : ℝ) / (2 * (↑(k₀ + c) : ℝ)))); have Y := am b3 x.le
      have b8 : (-((s : ℝ) / (2 * (↑(k₀ + c) : ℝ))) + 1) * (↑(k₀ + c) : ℝ) =
       (↑(k₀ + c) : ℝ) - (s : ℝ) / 2 := by field_simp; ring
      rw [b8] at Y; linarith only [c4, Y]
     calc (∏ p ∈ b, ((#(F p \ U) + c : ℕ) : ℝ))
          ≤ ∏ _p ∈ b, (exp (-((s : ℝ) / (2 * (↑(k₀ + c) : ℝ)))) * (↑(k₀ + c) : ℝ)) :=
            eh (fun _ _ => ah _) L
      _ = exp (-(#b : ℝ) * ((s : ℝ) / (2 * (↑(k₀ + c) : ℝ)))) *
        (↑(k₀ + c) : ℝ) ^ #b := by
        rw [fK, bF, bF, ← bO, mul_neg, neg_mul]
    have y : (2 : ℝ) * ↑(k₀ + c) ≤ (4 / 3 : ℝ) * m / v := by
     have N : (c : ℝ) ≤ (1 / 50 : ℝ) * m / v := (aK (ar G)).2 (by
       have b7 : (c : ℝ) ≤ 3 := by exact_mod_cast hc
       have b6 := bE G 2 (by omega)
       nlinarith only [b7, b6, o])
     have X : (2 : ℝ) * ((31 / 50 : ℝ) * m / v + (1 / 50 : ℝ) * m / v) ≤ (4 / 3 : ℝ) * m / v := by
      rw [← add_div, ← eb]; exact eF (by linarith only [j]) (by linarith only [o])
     push_cast; linarith only [q, N, X]
    have J : 13 * (s : ℝ) * m -
     (#b : ℝ) * ((s : ℝ) / (2 * (↑(k₀ + c) : ℝ))) ≤ 26 * (d : ℝ) * m := by
     have h1 : 13 * (m : ℝ) * (2 * (↑(k₀ + c) : ℝ)) ≤ (#b : ℝ) := by
      calc 13 * (m : ℝ) * (2 * (↑(k₀ + c) : ℝ))
           ≤ 13 * (m : ℝ) * ((4 / 3 : ℝ) * m / v) := ak y (by positivity)
       _ = (52 / 3 : ℝ) * m ^ 2 / v := by ring
       _ ≤ (m : ℝ) ^ 2 / 5 := (aI (ar G)).2 (by
         have c3 : 0 ≤ (m : ℝ) ^ 2 := aF (m : ℝ)
         nlinarith only [c3, o])
       _ ≤ (#b : ℝ) := B
     have h2 : 13 * (m : ℝ) ≤ (#b : ℝ) / (2 * (↑(k₀ + c) : ℝ)) := (aK (by positivity)).2 h1
     have h3 := ak h2 (ah s)
     have h4 : (s : ℝ) * ((#b : ℝ) / (2 * (↑(k₀ + c) : ℝ))) =
      (#b : ℝ) * ((s : ℝ) / (2 * (↑(k₀ + c) : ℝ))) := by ring
     have c1 : 0 ≤ 26 * (d : ℝ) * m := by positivity
     linarith only [h3, h4, c1]
    calc (↑(#R + 2) : ℝ) ^ (s * #R) *
          ((∏ p ∈ b, ((#(F p \ U) + c : ℕ) : ℝ)) * i)
         ≤ exp (13 * (s : ℝ) * m) * ((exp (-(#b : ℝ) * ((s : ℝ) / (2 * (↑(k₀ + c) : ℝ)))) *
            (↑(k₀ + c) : ℝ) ^ #b) * i) :=
           av I (am K l) (al (ck (fun _ _ => ah _)) l) (a3 _).le
     _ = exp (13 * (s : ℝ) * m -
       (#b : ℝ) * ((s : ℝ) / (2 * (↑(k₀ + c) : ℝ)))) *
       ((↑(k₀ + c) : ℝ) ^ #b * i) := by
       rw [sub_eq_add_neg, ← neg_mul, ct]; ring
     _ ≤ exp (26 * (d : ℝ) * m) * ((↑(k₀ + c) : ℝ) ^ #b * i) := am (cG.2 J) (by positivity)
 calc ∑ U ∈ k.powerset, (↑(#R + 2) : ℝ) ^ (#U * #R) *
       ((∏ p ∈ b, ((#(F p \ U) + c : ℕ) : ℝ)) * i)
      ≤ ∑ _U ∈ k.powerset, exp (26 * (d : ℝ) * m) * ((↑(k₀ + c) : ℝ) ^ #b * i) := aY M
  _ = (2 : ℝ) ^ k₀ *
    (exp (26 * (d : ℝ) * m) * ((↑(k₀ + c) : ℝ) ^ #b * i)) := by
    rw [dO, dx, O, nsmul_eq_mul, ce, bM]
  _ ≤ (2 : ℝ) ^ m *
    (exp (26 * (d : ℝ) * m) * ((↑(k₀ + c) : ℝ) ^ #b * i)) :=
    am (dA (by norm_num) b1) (by positivity)
  _ = _ := by ring
private def dd {n : ℕ} (m : ℕ) (d b : Fs (Fin n)) (C : At n) : Prop :=
 ∃ c : Op (Fin n), 500 * #(b.filter fun x => aA d C x ≠ c) ≤ m
private def dC {n : ℕ} (m : ℕ) (d b : Fs (Fin n)) (C : At n) : Prop :=
 ∃ c : Op (Fin n), 500 * #(b.filter fun w => bu d C w ≠ c) ≤ m
private lemma ic {α : Type*} {m k₀ e : ℕ} (j : aG m)
 {IM b : Fs α} (uS : IM ⊆ b) (f : α → ℕ)
 (l : e = ∑ x ∈ b, f x) (v : (2 / 5 : ℝ) * m / log m ≤ k₀)
 (d : (e : ℝ) ≤ (m : ℝ) / 20) :
 #(IM.filter fun x => k₀ < 4 * f x) ≤ ceil (log m) := by
 set S := IM.filter (fun x => k₀ < 4 * f x); set c := log m; have i := aT j; have hmp := aV m j
 have h1 : #S * k₀ ≤ 4 * e := by
  rw [l, df]
  calc #S * k₀ = ∑ _x ∈ S, k₀ := by simp
   _ ≤ ∑ x ∈ S, 4 * f x := aY (fun x o => (mF o).2.le)
   _ ≤ _ := fz (aa (aB _ _) uS)
 have k : (#S : ℝ) * k₀ ≤ 4 * (e : ℝ) := by exact_mod_cast h1
 have hr : (#S : ℝ) * ((2 / 5 : ℝ) * m / c) ≤ (m : ℝ) / 5 :=
  aa (ak v (ah _)) (by linarith only [k, d])
 have q : (#S : ℝ) * ((2 / 5 : ℝ) * m) ≤ (m : ℝ) / 5 * c := (aI (ar j)).1 (aa (cs (eb _ _ _)) hr)
 exact_mod_cast aa (show (#S : ℝ) ≤ c by nlinarith only [q, hmp, i]) (dG c)
private lemma fp {n : ℕ} {b c : Fs (Fin n)} (o : b.Nonempty)
 {C i : At n} (y : ∀ x ∈ c, ∀ z ∈ b, C.compose x z = i.compose x z)
 (l : ∀ z ∈ b, ∀ w ∈ c, C.compose z w = i.compose z w) :
 (∀ x ∈ c, aA b C x = aA b i x) ∧ (∀ w ∈ c, bu b C w = bu b i w) :=
 ⟨fun x q => by
  have k := f4 (s := b) (fun z d => y x q z d)
  have j : ∀ v, b.filter (fun z => C.compose x z = v) = b.filter (fun z => i.compose x z = v) :=
   fun v => c8 (fun z d => by rw [y x q z d])
  simp only [aA, cB, a0 o, k, j],
  fun w B => by
   have k := f4 (s := b) (fun z d => l z d w B)
   have j : ∀ v, b.filter (fun z => C.compose z w = v) = b.filter (fun z => i.compose z w = v) :=
    fun v => c8 (fun z d => by rw [l z d w B])
   simp only [bu, cB, a0 o, k, j]⟩
private lemma fT {n : ℕ} {E : Fs (Fin n)} {sr tg : Fin n → Fin n}
 (hm : aG Eᶜ.card) {R aS IM K : Fs (Fin n)} {Y : Fin n} {b : Si}
 (s l J : ℕ) (hs : s ≤ 64) (d2 : 3 ≤ J) (hF : J * Eᶜ.card ≤ s * l)
 (hi : R ⊆ Eᶜ) (ht : aS ⊆ R) (hh : #aS = b.k) (hM : b.k + b.d = #R)
 (c6 : K ⊆ R ∧ #K ≤ 100)
 (iJ : IM ⊆ Eᶜ \ R) (iZ : IM ⊆ aj sr tg (Eᶜ \ R) Y)
 (c3 : (#R : ℝ) ≤ 13 * (Eᶜ.card : ℝ) / log (Eᶜ.card : ℝ))
 (wI : b9 Eᶜ.card b.k)
 (y : (96 / 100 : ℝ) * (Eᶜ.card : ℝ) ≤ #IM) (L : #IM ≤ Eᶜ.card)
 (F : Fin n × Fin n → Fs (Fin n)) (fS : ∀ p ∈ af IM, F p ⊆ R ∧ #(F p) ≤ b.k)
 (g : Fin n → Op (Fin n)) (swap : Bool) (j : Fs (At n))
 (V : ∀ C ∈ j, C ∈ aq E sr tg ∧ ac E C = R ∧
  (∀ p ∈ af IM, ∀ z ∈ R, C.compose p.1 p.2 = some z → z ∈ F p) ∧
  s ≤ #(IM.filter (fun x => l ≤ #((IM.erase x).filter (fun w =>
   (if swap then C.compose w x else C.compose x w) ∈ K.image some ∪ {g x})))))
 (c2 : ∀ b3 ∈ j, ∀ b2 ∈ j,
  ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (af IM ∪ (aS ×ˢ R)), b3.compose p.1 p.2 = b2.compose p.1 p.2) :
 (#j : ℝ) ≤ exp (((#IM * (#IM - 1) : ℕ) : ℝ) * log ↑(b.k + 3) + (Eᶜ.card : ℝ) * log 2 +
  26 * (b.d : ℝ) * (Eᶜ.card : ℝ) -
  (4 / 5 : ℝ) * J * (Eᶜ.card : ℝ) * log (Eᶜ.card : ℝ)) := by
 classical
 set m := Eᶜ.card; set Lm := log m; set c := #IM
 have M := aT hm; have o := aV m hm; have N := cM hm; have hP : 200 ≤ b.k := by
  exact_mod_cast (show (200 : ℝ) ≤ b.k by
   have h1 := bE hm 2 (by omega)
   have h2 := (aI (ar hm)).1 wI.1; nlinarith only [h1, h2, M])
 let b1 (x w : Fin n) : Fin n × Fin n := if swap then (w, x) else (x, w)
 let q (C : At n) (x : Fin n) : Fs (Fin n) :=
  (IM.erase x).filter (fun w => C.compose (b1 x w).1 (b1 x w).2 ∈ K.image some ∪ {g x})
 set fX : ℝ := (2 : ℝ) ^ m * exp (26 * (b.d : ℝ) * m) *
  ((103 / (↑(b.k + 3) : ℝ)) ^ (s * l) * (↑(b.k + 3) : ℝ) ^ (c * (c - 1)))
 have c4 : ∀ i ∈ IM.powersetCard s, ((#(j.filter fun C => ∀ x ∈ i, l ≤ #(q C x)) : ℝ)) ≤
  (2 : ℝ) ^ (s * m) * fX := fun i dp => by
  rcases cb.1 dp with ⟨v, I⟩; let SX := j.filter fun C => ∀ x ∈ i, l ≤ #(q C x)
  let O := pF (fun _ : i => IM.powerset)
  have h1 := cu SX O (fun C (x : i) => q C x.1) fX (by positivity) (fun C _ => bD.2 (fun _ => a6.2
    (aa (aB _ _) (cj _ _))))
   (fun W _ => by
    let SW := SX.filter fun C => (fun x : i => q C x.1) = W
    change (#SW : ℝ) ≤ fX; by_cases hd : SW.Nonempty; swap
    · rw [bJ.1 hd, bx, bs]; positivity
    rcases hd with ⟨hS, c1⟩; rcases mF c1 with ⟨b6, b7⟩
    have hW : ∀ x : i, l ≤ #(W x) ∧ W x ⊆ IM.erase x.1 := fun x => by
     rw [← aX b7 x]; exact ⟨(mF b6).2 x.1 x.2, aB _ _⟩
    let T := i.attach.biUnion (fun x => (W x).image fun w => b1 x.1 w)
    have G : T ⊆ af IM := fun p X => by
     rcases bA.1 X with ⟨x, _, hw⟩; rcases aN.1 hw with ⟨w, hwW, rfl⟩
     rcases gf.1 ((hW x).2 hwW) with ⟨hwx, hwI⟩
     cases swap <;> exact ae.2 ⟨ay.2 (by first | exact ⟨v x.2, hwI⟩ | exact ⟨hwI, v x.2⟩),
       by first | exact hwx.symm | exact hwx⟩
    have fY : s * l ≤ #T ∧ #T ≤ 64 * m := by
     rw [dy (fun hR _ hX _ h => co.2 (fun p b4 dP => by
      rcases aN.1 b4 with ⟨_, _, rfl⟩; rcases aN.1 dP with ⟨_, _, he⟩
      cases swap <;> [exact h (Subtype.ext (Prod.mk.inj he).1.symm);
       exact h (Subtype.ext (Prod.mk.inj he).2.symm)]))]
     have b8 : ∀ x, Function.Injective (b1 x) := fun _ _ _ h => by
      cases swap <;> [exact (Prod.mk.inj h).2; exact (Prod.mk.inj h).1]
     refine ⟨by calc s * l = ∑ _x ∈ i.attach, l := by simp [I]
      _ ≤ _ := aY (fun x _ => by
        rw [bi _ (b8 x.1)]; exact (hW x).1),
      aa (by calc _ ≤ ∑ _x ∈ i.attach, m := aY (fun x _ => by
       rw [bi _ (b8 x.1)]
       exact aa (ai (aa (hW x).2 (cj _ _))) L)
       _ = s * m := by simp [I]) (bK m hs)⟩
    have hN : (m : ℝ) ^ 2 / 5 ≤ (#(af IM \ T) : ℝ) := by
     rw [aO G, a7 (ai G), cl, aW]
     have b4 : 1 ≤ c := by exact_mod_cast (show (1 : ℝ) ≤ c by linarith only [y, N])
     have hB : (95 / 100 : ℝ) * m ≤ ↑(c - 1) := by rw [a7 b4, dr]; linarith only [y, N]
     have hb := av y hB (al (by norm_num) o.le) (ah c)
     have hq : (#T : ℝ) ≤ 64 * (m : ℝ) := by exact_mod_cast fY.2
     nlinarith only [hb, hq, N]
    let B (p : Fin n × Fin n) : Fs (Op (Fin n)) :=
     if p ∈ T then {g (if swap then p.2 else p.1)} else bj Y p
    have gR := fP hm hi ht hh hM bh iJ c3 wI.2 (bh : 3 ≤ 3) SW
     (fun C hC => let U := (mF (mF hC).1).1; ⟨(V C U).1, (V C U).2.1⟩)
     (fun b3 hf b2 fx => c2 b3 (mF (mF hf).1).1 b2 (mF (mF fx).1).1)
     (fun p => if p ∈ T then K else F p) (fun p => if p ∈ T then 100 else b.k)
     (af IM \ T) ag hN (fun p X => bX (mS X).2)
     B (fun p X => by split_ifs; exacts [c6, fS p X])
     (fun p _ => by
      dsimp only [B]; by_cases h : p ∈ T
      · rw [cn h, cO]; norm_num
      · rw [bX h]; exact dc Y p)
     (fun C hC p X => by
      rcases mF hC with ⟨hCX, hCW⟩; have U := (mF hCX).1; by_cases dq : p ∈ T
      · simp only [cn dq, B]
        rcases bA.1 dq with ⟨x, _, hw⟩; rcases aN.1 hw with ⟨w, hwW, rfl⟩; rw [← aX hCW x] at hwW
        have dQ := (mF hwW).2
        cases swap <;> exact dQ
      · simp only [bX dq, B]
        rcases mP (mF X).1 with ⟨b4, dP⟩
        exact cU (V C U).1 (V C U).2.1 (iZ b4) (iZ dP) ((V C U).2.2.1 p X))
    simp only [Nat.sub_self, add_zero] at gR
    refine aa gR (ak ?_ (by positivity))
    rw [← fi G,
     Finset.prod_congr rfl (fun p X => show (((if p ∈ T then 100 else b.k) + 3 : ℕ) : ℝ) =
      (↑(b.k + 3) : ℝ) by rw [bX (mS X).2]),
     Finset.prod_congr rfl (fun p X => show (((if p ∈ T then 100 else b.k) + 3 : ℕ) : ℝ) = 103
      by rw [cn X]; norm_num),
     bF, bF]
    have fQ : (↑(b.k + 3) : ℝ) ^ #T ≠ 0 := pow_ne_zero _ (aE _).ne'
    have dQ : (↑(b.k + 3) : ℝ) ^ #(af IM \ T) * (103 : ℝ) ^ #T =
     (103 / (↑(b.k + 3) : ℝ)) ^ #T * (↑(b.k + 3) : ℝ) ^ (c * (c - 1)) := by
     rw [div_pow, div_mul_eq_mul_div, eq_div_iff fQ, bm _ ((103 : ℝ) ^ #T), bd, ← cZ, dj G, cl]
    rw [dQ]; exact am (f0 (a5 (by norm_num) (aE _).le)
     ((ef (aE _)).2 (by exact_mod_cast (by omega : 103 ≤ b.k + 3))) fY.1)
     (by positivity))
  have hD : (#O : ℝ) ≤ (2 : ℝ) ^ (s * m) := by
   rw [show #O = (2 ^ c) ^ s by simp [O, I, c], ← dI, bm c s]
   exact_mod_cast dl (by norm_num) (ba s L)
  exact aa h1 (am hD (by positivity))
 have gL : j ⊆ (IM.powersetCard s).biUnion
  (fun i => j.filter (fun C => ∀ x ∈ i, l ≤ #(q C x))) := fun C hC => by
  obtain ⟨i, ab, hk⟩ := e1 (V C hC).2.2.2
  refine bA.2 ⟨i, cb.2 ⟨aa ab (aB _ _), hk⟩, ae.2 ⟨hC, fun x hx => ?_⟩⟩
  have hE := (mF (ab hx)).2; dsimp only [q, b1]; cases swap <;> exact hE
 have hv : (choose c s : ℝ) ≤ m ^ 64 := by
  exact_mod_cast aa (aa (aa (d0 _ (fe s)) (d3 c s)) (bw L s)) (dl (by have := be hm; omega) hs)
 have fB : (#j : ℝ) ≤ m ^ 64 * ((2 : ℝ) ^ (s * m) * fX) := aa (aa (by exact_mod_cast aa (ai gL) cv)
   (aa (aY c4) (by simp [c])))
   (am hv (by positivity))
 refine aa fB ((cJ (by positivity) (a3 _)).1 ?_)
 rw [bv, ax (by positivity) (by positivity),
  ax (by positivity) (by positivity), ax (by positivity) (by positivity),
  ax (by positivity) (by positivity), ax (by positivity) (by positivity),
  aD, aD, aD, bv, aD, aD]
 have e2 : log (103 / (↑(b.k + 3) : ℝ)) ≤ -(9 / 10 : ℝ) * Lm := by
  rw [cg (by norm_num) (by positivity)]
  have hl := aH (du (ap (by norm_num) o) (by linarith only [M]))
   (show (2 / 5 : ℝ) * m / Lm ≤ ↑(b.k + 3) by push_cast; linarith only [wI.1])
  rw [cg (by positivity) (by linarith only [M]), ax (by norm_num) o.ne'] at hl
  have hu : -2 ≤ log (2 / 5 : ℝ) := by
   have := bR (by norm_num : (0 : ℝ) < 5 / 2)
   rw [show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num, log_inv]; linarith only [this]
  have ha : log 103 ≤ 10 := bv 10 ▸ aH (by norm_num)
   (by
    have h2 : 2 ≤ exp 1 := by linarith [cI 1]
    calc (103 : ℝ) ≤ 2 ^ 10 := by norm_num
     _ ≤ exp 1 ^ 10 := bo (by norm_num) h2 10
     _ = exp 10 := by rw [← bO]; norm_num)
  have hj := c7 hm; linarith only [hl, hu, ha, hj, M]
 have eM : (J : ℝ) * m ≤ ↑(s * l) := by exact_mod_cast hF
 have c5 : ↑(s * l) * log (103 / (↑(b.k + 3) : ℝ)) ≤ -(9 / 10 : ℝ) * J * m * Lm :=
  aa (ak e2 (ah _))
   (by
    have h := mul_le_mul_of_nonpos_right eM (show -(9 / 10 : ℝ) * Lm ≤ 0 by linarith only [M])
    linarith only [h])
 have hK : log 2 ≤ 1 := by linarith only [bf.2]
 have hy : ↑(s * m) * log 2 ≤ 64 * (m : ℝ) := by
  have : (↑(s * m) : ℝ) ≤ 64 * (m : ℝ) := by exact_mod_cast bK m hs
  nlinarith only [this, hK, o]
 have hA : (3 : ℝ) ≤ J := by exact_mod_cast d2
 have hc : 64 * Lm + 64 * (m : ℝ) ≤ (1 / 10 : ℝ) * J * m * Lm := by
  have h1 : (3 / 10 : ℝ) * m * Lm ≤ (1 / 10 : ℝ) * J * m * Lm := by
   have hQ : 0 ≤ (m : ℝ) * Lm := al o.le (by linarith only [M]); nlinarith only [hA, hQ]
  nlinarith only [h1, N, M]
 linarith only [c5, hy, hc]
private lemma jl {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (hm : aG Eᶜ.card) :
 open scoped Classical in
 let m := Eᶜ.card
 (#((aq E sr tg).filter (fun C => cd E sr tg C ∧ ∀ hR : (ac E C).Nonempty, ∀ q : Fin n,
    let c := aj sr tg (Eᶜ \ ac E C) q
    98 * #(Eᶜ \ ac E C) < 100 * #c →
    ¬ dd m (aM m (ac E C) c C hR) c C)) : ℝ) ≤
  (au m : ℝ) := by
 classical
 intro m
 let j2 (C : At n) : Prop := ∀ hR : (ac E C).Nonempty, ∀ q : Fin n,
  98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) q) →
  ¬ dd m (aM m (ac E C) (aj sr tg (Eᶜ \ ac E C) q) C hR) (aj sr tg (Eᶜ \ ac E C) q) C
 refine aa (aU.2 (cp (aq E sr tg) (aq E sr tg) _ _ (fun _ ha hb => ⟨ha, hb⟩))) (gv E sr tg hm j2
   (fun R hR hRne q eM idx hv cQ i SL sQ IM pP F sF
    sN hKR hKc hstL hstR hI pL hpre_eq hp_sum iC hSf hag fS fM => ?_))
 dsimp only [j2] at hSf; set Lm := log m; have jP : (10 ^ 8 : ℝ) ≤ Lm := aT hm
 have W : (0 : ℝ) < m := aV m hm; have Y : (10 ^ 24 : ℝ) ≤ m := cM hm
 set t := #R; set I := Eᶜ \ R; set u := #I; set c := aj sr tg I q
 set i0 := #c; set pS := #(SL ∪ sQ); set l := i0 - pS - pP; have b7 : i0 ≤ u := ai (aB _ _)
 obtain ⟨kg, hsp, b3, hG, kH, hf⟩ := eO hm hR.2.2.1 (aO hR.1) eM b7 hv cQ rfl hp_sum pL
 rcases sN with ⟨Cr, hCr⟩
 have T : ∀ K ∈ sF, ∀ aS ∈ sF,
  ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (af IM ∪ (i ×ˢ R)), K.compose p.1 p.2 = aS.compose p.1 p.2 :=
  fun K L aS J => dz (hag K L aS J)
 have iZ : IM ⊆ c := aa hI ag; have iJ : IM ⊆ I := aa iZ (aB _ _)
 have hq : ∀ C ∈ sF, ∀ x ∈ c, ∀ z ∈ i, C.compose x z = Cr.compose x z :=
  fun C hC x hx z hz => hag C hC Cr hCr (x, z) (ad.2 (oL (ad.2 (oL (ad.2 (oL
    (ay.2 ⟨(mF hx).1, hKR hz⟩)))))))
 have hh : ∀ C ∈ sF, ∀ z ∈ i, ∀ w ∈ c, C.compose z w = Cr.compose z w :=
  fun C hC z hz w hw => hag C hC Cr hCr (z, w) (ad.2 (oL (ad.2 (oL (ad.2 (oR
    (ay.2 ⟨hKR hz, (mF hw).1⟩)))))))
 have ke : ∀ C ∈ sF, ∀ x ∈ c, aA i C x = aA i Cr x := fun C hC =>
  (fp (bq.1 (hKc ▸ hv.1)) (hq C hC) (hh C hC)).1
 have kd : ∀ C ∈ sF, ∀ w ∈ c, bu i C w = bu i Cr w := fun C hC =>
  (fp (bq.1 (hKc ▸ hv.1)) (hq C hC) (hh C hC)).2
 set gL := aA i Cr; set gR := bu i Cr; set cR := cB c gR
 let j (x : Fin n) := i.filter fun z => Cr.compose x z ≠ gL x
 let o (w : Fin n) := i.filter fun z => Cr.compose z w ≠ gR w
 have e2 : ∑ x ∈ c, #(j x) = idx.e := by
  have h1 : idx.e = cK c i Cr := by
   have := (hSf Cr hCr).2.2.1; rw [← this]; dsimp only [bg]; rw [(hSf Cr hCr).2.2.2.2.1]
  rw [h1]; unfold cK; simp only [j, gL, c9, d7]
 have fX : ∑ w ∈ c, #(o w) = idx.f := by
  have h1 : idx.f = dF c i Cr := by
   have := (hSf Cr hCr).2.2.1; rw [← this]; dsimp only [bg]; rw [(hSf Cr hCr).2.2.2.2.1]
  rw [h1]; unfold dF; simp only [o, gR, c9, d7]
  exact et
 have kb : m < 500 * #(c.filter fun x => gL x ≠ cR) := by
  have hQ := (hSf Cr hCr).2.2.2.1; rw [(hSf Cr hCr).2.1] at hQ; have h1 := hQ hRne q eM
  rw [(hSf Cr hCr).2.2.2.2.1] at h1; exact a8 (fun hle => h1 ⟨cR, hle⟩)
 have jQ : #(c.filter fun x => idx.k < 4 * #(j x)) ≤ m / 5000 := by
  set B := c.filter (fun x => idx.k < 4 * #(j x)); have h1 : #B * idx.k ≤ 4 * idx.e := by
   calc #B * idx.k = ∑ _x ∈ B, idx.k := by simp
    _ ≤ ∑ x ∈ B, 4 * #(j x) := aY (fun x hx => dU (mF hx).2)
    _ ≤ ∑ x ∈ c, 4 * #(j x) := fz (aB _ _)
    _ = 4 * idx.e := by rw [← df, e2]
  have kl : 20 * idx.e ≤ m := by
   have : (20 : ℝ) * idx.e ≤ m := by linarith only [cQ.2.1]
   exact_mod_cast this
  have : 10000 * #B ≤ #B * idx.k := by rw [bm]; exact ba #B hG
  omega
 obtain ⟨U, V, dP⟩ : ∃ U ⊆ IM.filter (fun x => gL x ≠ cR ∧ 4 * #(j x) ≤ idx.k), #U = 200 := by
  refine e1 ?_
  have uS : c.filter (fun x => gL x ≠ cR) ⊆ IM.filter (fun x => gL x ≠ cR ∧ 4 * #(j x) ≤ idx.k) ∪
    ((c \ IM) ∪ c.filter (fun x => idx.k < 4 * #(j x))) := fun x hx => by
   rcases mF hx with ⟨hxI, hT⟩; by_cases hW : x ∈ IM
   · by_cases h4 : 4 * #(j x) ≤ idx.k
     · exact ad.2 (oL (ae.2 ⟨hW, hT, h4⟩))
     · exact ad.2 (oR (ad.2 (oR (ae.2 ⟨hxI, a8 h4⟩))))
   · exact ad.2 (oR (ad.2 (oL (az.2 ⟨hxI, hW⟩))))
  have kn : #(c \ IM) ≤ pS + pP := by
   have hs : c \ IM ⊆ (SL ∪ sQ) ∪ ((c \ (SL ∪ sQ)) \ IM) := fun x hx => by
    rcases mS hx with ⟨hx0, hW⟩; by_cases j9 : x ∈ SL ∪ sQ
    · exact ad.2 (oL j9)
    · exact ad.2 (oR (az.2 ⟨az.2 ⟨hx0, j9⟩, hW⟩))
   have := aa (ai hs) (aw _ _); rw [← hpre_eq] at this; exact this
  have jT := aa (ai uS) (aw _ _); have ky := aw (c \ IM) (c.filter fun x => idx.k < 4 * #(j x))
  have ki : 10 ^ 16 ≤ m := be hm; omega
 let yR (C : At n) (x : Fin n) : Fs (Fin n) :=
  (IM.erase x).filter (fun y => C.compose x y ∈ (R \ i).image some)
 let hU := sF.filter fun C => ∀ x ∈ U, m / 4 ≤ #(yR C x)
 let X := sF.filter (fun C => ∃ x ∈ U, #(yR C x) < m / 4); have kA : (#sF : ℝ) ≤ #hU + #X := by
  have hs : sF ⊆ hU ∪ X := fun C hC => by
   by_cases h : ∀ x ∈ U, m / 4 ≤ #(yR C x)
   · exact ad.2 (oL (ae.2 ⟨hC, h⟩))
   · rcases Classical.not_forall.1 h with ⟨x, hx⟩
     exact ad.2 (oR (ae.2 ⟨hC, x,
      Classical.byContradiction (fun hn => hx (fun h' => (hn h').elim)),
      a8 (fun hle => hx (fun _ => hle))⟩))
  exact_mod_cast aa (ai hs) (aw _ _)
 set b6 : ℝ := exp (((l * (l - 1) : ℕ) : ℝ) * log ↑(idx.k + 3) +
  m * log 2 + 26 * (idx.d : ℝ) * m - 12 * (m : ℝ) * Lm)
 have b5 : l ≤ m := aa (by omega : l ≤ u) (ai ag); have kI : #(R \ i) = idx.d := by
  have := hv.2.1; rw [aO hKR, hKc]; omega
 have kv : (#hU : ℝ) ≤ b6 := aa (iC ▸ fT hm 64 (m / 4) 15 bh (by omega)
   (by have := be hm; omega) hR.1 hKR hKc hv.2.1
   ⟨ag, by rw [aO hKR, hKc]; have := hv.2.1; have := cQ.2.2.2.1; omega⟩ iJ iZ hR.2.2.1 cQ.1
   (iC ▸ b3) (iC ▸ b5) F fS (fun _ => none) false hU
   (fun C hC => by
    rcases mF hC with ⟨ab, hall⟩
    refine ⟨(hSf C ab).1, (hSf C ab).2.1, fM C ab, aa (by rw [dP]; omega)
     (ai (fun x hx => ae.2 ⟨(mF (V hx)).1, aa (hall x hx) (ai (fun _ h => ae.2 ⟨(mF h).1,
       ad.2 (oL (mF h).2)⟩))⟩))⟩)
   (fun K L aS J => T K (mF L).1 aS (mF J).1))
  (cG.2 (by rw [← iC]; linarith only [W, jP]))
 have kU : (#X : ℝ) ≤ b6 := by
  set fB : ℝ := (↑(t + 2) : ℝ) ^ (idx.k * t) *
   ((1 / 2 : ℝ) ^ (m ^ 2 / 4) * (↑(idx.k + 3) : ℝ) ^ (l * (l - 1)))
  have h8 : ∀ x ∈ U, ((#(X.filter fun C => #(yR C x) < m / 4) : ℝ)) ≤
   (2 : ℝ) ^ (2 * m) * fB := fun x hx => by
   rcases mF (V hx) with ⟨hxIm, hxgL, hx4⟩; let Sx := X.filter fun C => #(yR C x) < m / 4
   let hj (C : At n) := (IM.erase x).filter (fun y => C.compose x y = some x)
   let dp := IM.powerset ×ˢ IM.powerset
   have h1 := cu Sx dp (fun C => (yR C x, hj C)) fB (by positivity) (fun C _ => ay.2
     ⟨a6.2 (aa (aB _ _) (cj _ _)), a6.2 (aa (aB _ _) (cj _ _))⟩)
    (fun P _ => by
     let SP := Sx.filter (fun C => (yR C x, hj C) = P); change (#SP : ℝ) ≤ fB
     by_cases hT : SP.Nonempty; swap
     · rw [bJ.1 hT, bx, bs]; positivity
     rcases hT with ⟨K, jJ⟩; rcases mF jJ with ⟨b8, dq⟩; have hE := (mF (mF b8).1).1
     have ks : #P.1 < m / 4 := by rw [← (Prod.mk.inj dq).1]; exact (mF b8).2
     have hP2 : 200000 * #P.2 < m := by
      rw [← (Prod.mk.inj dq).2]
      have h6 : x ∉ bU m c K := fun hs => (mS (hI hxIm)).2
        (ad.2 (oR ((hSf K hE).2.2.2.2.2.2 ▸ hs)))
      have ka : 200000 * #(c.filter fun y => K.compose x y = some x) < m :=
       a8 (fun kG => h6 (ae.2 ⟨iZ hxIm, oL kG⟩))
      have hle : #(hj K) ≤ #(c.filter fun y => K.compose x y = some x) := ai (fun y hy => ae.2
        ⟨iZ (cj _ _ (mF hy).1), (mF hy).2⟩)
      omega
     let N := (IM.erase x).filter (fun w => #(o w) = 0 ∧ gR w ≠ gL x ∧ some w ≠ gL x)
     have jO : (2 / 5 : ℝ) * m ≤ #N := by
      have hpl := fu c gR hxgL; have ko : #(c.filter fun w => 0 < #(o w)) ≤ idx.f := by
       rw [← fX]
       calc #(c.filter fun w => 0 < #(o w))
            = ∑ _w ∈ c.filter (fun w => 0 < #(o w)), 1 := by simp
        _ ≤ ∑ w ∈ c.filter (fun w => 0 < #(o w)), #(o w) := aY (fun w hw => (mF hw).2)
        _ ≤ ∑ w ∈ c, #(o w) := fz (aB _ _)
      have h1w : #(IM.filter fun w => some w = gL x) ≤ 1 :=
       Finset.card_le_one.2 (fun k8 L k2 J => bn _ ((mF L).2.trans (mF J).2.symm))
      have uS : IM.erase x ⊆ N ∪ (c.filter (fun w => 0 < #(o w)) ∪
        (c.filter (fun w => gR w = gL x) ∪ IM.filter fun w => some w = gL x)) := fun w hw => by
       have hK : w ∈ c := iZ (cj _ _ hw); by_cases ht : #(o w) = 0
       · by_cases hd : gR w = gL x
         · exact ad.2 (oR (ad.2 (oR (ad.2 (oL (ae.2 ⟨hK, hd⟩))))))
         · by_cases j5 : some w = gL x
           · exact ad.2 (oR (ad.2 (oR (ad.2 (oR (ae.2 ⟨cj _ _ hw, j5⟩))))))
           · exact ad.2 (oL (ae.2 ⟨hw, ht, hd, j5⟩))
       · exact ad.2 (oR (ad.2 (oL (ae.2 ⟨hK, g2 ht⟩))))
      have jT := aa (ai uS) (aw _ _)
      have ky := aw (c.filter fun w => 0 < #(o w))
       (c.filter (fun w => gR w = gL x) ∪ IM.filter fun w => some w = gL x)
      have hc3 := aw (c.filter fun w => gR w = gL x) (IM.filter fun w => some w = gL x)
      rw [fH hxIm, iC] at jT; have kf : i0 ≤ m := aa b7 (ai ag)
      have hL : l ≤ #N + idx.f + i0 / 2 + 2 := by omega
      have jY : (l : ℝ) ≤ #N + idx.f + (m : ℝ) / 2 + 2 := by
       have ih : (↑(i0 / 2) : ℝ) ≤ (m : ℝ) / 2 := by
        have : 2 * (i0 / 2) ≤ m := by omega
        have hr : (2 : ℝ) * ↑(i0 / 2) ≤ (m : ℝ) := by exact_mod_cast this
        linarith only [hr]
       have hr : (l : ℝ) ≤ #N + idx.f + (↑(i0 / 2) : ℝ) + 2 := by exact_mod_cast hL
       linarith only [hr, ih]
      linarith only [jY, b3, cQ.2.2.1, Y]
     let M := (IM.erase x) \ (P.1 ∪ P.2); have jI : (7 / 10 : ℝ) * m ≤ #M := by
      have ht := fv (IM.erase x) (P.1 ∪ P.2)
      have hd := aa (ai (dk : IM.erase x ∩ (P.1 ∪ P.2) ⊆ _)) (aw P.1 P.2); rw [fH hxIm, iC] at ht
      change #M + _ = l - 1 at ht; have la : #P.2 ≤ m / 200000 := by omega
      have hS : l ≤ #M + m / 4 + m / 200000 + 1 :=
       by have := ks; omega
      have kV : (↑(m / 4) : ℝ) ≤ (m : ℝ) / 4 := by
       have : (4 : ℝ) * ↑(m / 4) ≤ (m : ℝ) := by exact_mod_cast eV m 4
       linarith only [this]
      have kE : (↑(m / 200000) : ℝ) ≤ (m : ℝ) / 200000 := by
       have : (200000 : ℝ) * ↑(m / 200000) ≤ (m : ℝ) := by exact_mod_cast eV m 200000
       linarith only [this]
      have hr : (l : ℝ) ≤ #M + (↑(m / 4) : ℝ) + (↑(m / 200000) : ℝ) + 1 := by exact_mod_cast hS
      linarith only [hr, b3, kV, kE, Y]
     let O := (af IM).filter (fun p => p.1 ∈ M ∧ p.2 ∈ N)
     have hD : m ^ 2 / 4 ≤ #O := (Nat.div_le_iff_le_mul_add_pred (by norm_num)).2 (by
      have kY : O = (M ×ˢ N).filter (fun p => p.1 ≠ p.2) := by
       ext p
       simp only [O, af, ae, ay]
       refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨?_, ?_⟩, h.2⟩, h.1⟩⟩
       · exact cj _ _ (ag h.1.1)
       · exact cj _ _ (mF h.1.2).1
      have j1 := dV (s := M ×ˢ N) (p := fun p => p.1 ≠ p.2)
      have kp : #((M ×ˢ N).filter fun p => ¬ p.1 ≠ p.2) ≤ m := by
       have hle : #((M ×ˢ N).filter fun p => ¬ p.1 ≠ p.2) ≤ #M := eE Prod.fst
         (fun p hp => (mP (mF hp).1).1)
         (fun k9 L k4 J he => Prod.ext he ((da.1 (mF L).2).symm.trans (he.trans (da.1 (mF J).2))))
       exact aa hle (aa (ai (aa ag (cj _ _))) (iC ▸ b5))
      rw [← kY, aP] at j1; have j7 := av jI jO (by linarith only [W]) (ah _)
      have hN : (#M : ℝ) * #N ≤ #O + m := by exact_mod_cast (by omega : #M * #N ≤ #O + m)
      have kt : (m : ℝ) ^ 2 ≤ 4 * (#O : ℝ) := by nlinarith only [j7, hN, Y]
      have : m ^ 2 ≤ 4 * #O := by exact_mod_cast kt
      omega)
     let v (p : Fin n × Fin n) : Fs (Op (Fin n)) := if p ∈ O then
       (j x ∪ (R \ i)).image some ∪ insert (gL x) (bj q p)
      else (F p).image some ∪ bj q p
     have kx := fG hR.1 hKR (af IM)
      (((1 / 2 : ℝ) ^ (m ^ 2 / 4)) * (↑(idx.k + 3) : ℝ) ^ (l * (l - 1)))
      (by positivity) SP
      (fun C hC => by
       have ab := (mF (mF (mF hC).1).1).1
       exact ⟨(hSf C ab).1, (hSf C ab).2.1⟩)
      (fun K L aS J => T K (mF (mF (mF L).1).1).1 aS (mF (mF (mF J).1).1).1)
      (fun j0 _ => by
       let jV := SP.filter fun C => ∀ p ∈ i ×ˢ R, C.compose p.1 p.2 = j0.compose p.1 p.2
       have kC := d4 jV (af IM) (fun C p => C.compose p.1 p.2) v
        (fun C hC p hp => by
         rcases mF (mF hC).1 with ⟨hCx, hCP⟩; have ab := (mF (mF hCx).1).1
         rcases hSf C ab with ⟨hCf, hCR, _⟩; rcases mP (mF hp).1 with ⟨hp1, hp2⟩
         have hY := cU hCf hCR (iZ hp1) (iZ hp2) (fM C ab p hp)
         dsimp only [v]; split_ifs with kM; swap
         · exact hY
         rcases mF kM with ⟨_, hyY, hwW⟩; rcases mU hY with hF | km
         · rcases aN.1 hF with ⟨z, hzF, hcz⟩; have kW : z ∈ R := (fS p hp).1 hzF
           by_cases h7 : z ∈ i; swap
           · exact hcz ▸ ad.2 (oL (b0 some (ad.2 (oR (az.2 ⟨kW, h7⟩)))))
           by_cases jX : z ∈ j x
           · exact hcz ▸ ad.2 (oL (b0 some (ad.2 (oL jX))))
           by_cases jW : some z = gL x
           · exact hcz ▸ ad.2 (oR (bc.2 (oL jW)))
           exfalso; have kz : C.compose x z = gL x := by
            rw [hq C ab x (iZ hxIm) z h7]; exact da.1 (fun hn => jX (ae.2 ⟨h7, hn⟩))
           have G := (C.associative x p.1 p.2).symm; rw [← hcz, bB, kz] at G
           rcases mS hyY with ⟨hyE, hynP⟩; rw [← hCP] at hynP
           have hi := cU (p := (x, p.1)) hCf hCR (iZ hxIm) (iZ hp1) (fun _ kZ _ => kZ)
           rcases mF hwW with ⟨_, hK, hw_ne, hws_ne⟩; rcases mU hi with j3 | hZ
           · rcases aN.1 j3 with ⟨a, haR, hca⟩; by_cases jG : a ∈ i
             · rw [← hca, bB, hh C ab a jG p.2 (iZ hp2)] at G
               have kq : Cr.compose a p.2 = gR p.2 := da.1 (fun hn => by
                have : a ∈ o p.2 := ae.2 ⟨jG, hn⟩
                exact fa a (f1.1 hK ▸ this))
               exact hw_ne (kq ▸ G.symm)
             · exact hynP (ad.2 (oL (ae.2 ⟨hyE, hca ▸ b0 some (az.2 ⟨haR, jG⟩)⟩)))
           · simp only [bj, bc, a4] at hZ; rcases hZ with ku | kF | hx3
             · exact hynP (ad.2 (oR (ae.2 ⟨hyE, ku⟩)))
             · rw [kF, bB, ← hcz] at G; exact jW G.symm
             · rw [hx3, bB] at G; have kJ : C.source p.2 = q := by
                rw [(bp.1 hCf).2.1]; exact (mF (iZ hp2)).2.1
               rw [← kJ, C.sourceIdentity p.2] at G; exact hws_ne G.symm
         · exact ad.2 (oR (Finset.mem_insert_of_mem km)))
        (fun hA L fx J kX => d8 (hSf hA (mF (mF (mF (mF L).1).1).1).1).1 (hSf fx (mF (mF
          (mF (mF J).1).1).1).1).1
         (fun a ha b hb => by
          by_cases ho : (a, b) ∈ af IM
          · exact kX (a, b) ho
          · by_cases hk : (a, b) ∈ i ×ˢ R
            · exact ((mF L).2 (a, b) hk).trans
               ((mF J).2 (a, b) hk).symm
            · exact T hA
               (mF (mF (mF (mF L).1).1).1).1
               fx
               (mF (mF (mF (mF J).1).1).1).1
               (a, b) (az.2 ⟨ay.2 ⟨ha, hb⟩, fun hu => (mU hu).elim ho hk⟩)))
       have fY : ∀ p ∈ O, (#(v p) : ℝ) ≤ (1 / 2 : ℝ) * ↑(idx.k + 3) := fun p hp => by
        have c1 := aw ((j x ∪ (R \ i)).image some) (insert (gL x) (bj q p)); rw [bi _ (bn _)] at c1
        have c2 := aw (j x) (R \ i); have c3 := bP (gL x) (bj q p); have c4 := dc q p
        have kP := cQ.2.2.2.1; have h2 : 2 * #(v p) ≤ idx.k + 3 := by
         dsimp only [v]; rw [cn hp]; have c5 : #(R \ i) = idx.d := by
          have k0 : idx.k + idx.d = #R := hv.2.1; rw [aO hKR, hKc, ← k0, fL]
         have c6 := (mF (V hx)).2.2; exact aa (ba 2 (aa c1 (dE c2 (aa c3 (dm c4 1))))) (by omega)
        have kN : (2 : ℝ) * (#(v p) : ℝ) ≤ (↑(idx.k + 3) : ℝ) := by exact_mod_cast h2
        linarith only [kN]
       have dQ : ∀ p ∈ af IM \ O, #(v p) ≤ idx.k + 3 := fun p hp => by
         dsimp only [v]; rw [bX (mS hp).2]; have c1 := aw ((F p).image some) (bj q p)
         rw [bi _ (bn _)] at c1; exact aa c1 (dE (fS p (mS hp).1).2 (dc q p))
       have hg : O ⊆ af IM := aB _ _
       calc (#jV : ℝ) ≤ ∏ p ∈ af IM, (#(v p) : ℝ) := by
             exact_mod_cast kC
        _ = (∏ p ∈ af IM \ O, (#(v p) : ℝ)) *
          (∏ p ∈ O, (#(v p) : ℝ)) :=
          (fi hg).symm
        _ ≤ (↑(idx.k + 3) : ℝ) ^ #(af IM \ O) *
          ((1 / 2 : ℝ) ^ #O * (↑(idx.k + 3) : ℝ) ^ #O) := by
          refine av ?_ ?_ (ck (fun _ _ => ah _))
           (by positivity)
          · exact aa (eh (fun _ _ => ah _) (fun p hp => aU.2 (dQ p hp))) (cs (bF _))
          · exact aa (eh (fun _ _ => ah _) fY)
             (cs (by rw [fK, bF, bF]))
        _ = (1 / 2 : ℝ) ^ #O * (↑(idx.k + 3) : ℝ) ^ (l * (l - 1)) := by
          rw [fn, ← cZ, dj hg, cl, iC]
        _ ≤ (1 / 2 : ℝ) ^ (m ^ 2 / 4) * (↑(idx.k + 3) : ℝ) ^ (l * (l - 1)) :=
          am (f0 (by norm_num) (by norm_num) hD) (by positivity))
     rwa [hKc] at kx)
   have kQ : (#dp : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
    have hc : #dp = 2 ^ (2 * l) := by simp [dp, iC, two_mul, pow_add]
    rw [hc]; exact_mod_cast dl (by norm_num) (ba 2 b5)
   exact aa h1 (am kQ (by positivity))
  have h0 : (#X : ℝ) ≤ 200 * ((2 : ℝ) ^ (2 * m) * fB) := by
   have hs : X ⊆ U.biUnion (fun x => X.filter (fun C => #(yR C x) < m / 4)) := fun C hC => by
     rcases (mF hC).2 with ⟨x, hx, ka⟩; exact bA.2 ⟨x, hx, ae.2 ⟨hC, ka⟩⟩
   have hc : (#X : ℝ) ≤ ∑ x ∈ U, ((#(X.filter fun C => #(yR C x) < m / 4) : ℝ)) := by
    exact_mod_cast aa (ai hs) cv
   calc (#X : ℝ) ≤ ∑ _x ∈ U, ((2 : ℝ) ^ (2 * m) * fB) :=
         aa hc (aY h8)
    _ = 200 * ((2 : ℝ) ^ (2 * m) * fB) := by simp [dP]
  refine aa h0 ?_
  rw [← cJ (by positivity) (a3 _), bv, ax (by norm_num) (by positivity),
   ax (by positivity) (by positivity),
   ax (by positivity) (by positivity),
   ax (by positivity) (by positivity),
   aD, aD, aD, aD,
   cg (by norm_num) (by norm_num), log_one, zero_sub]
  have j4 : log 200 ≤ (m : ℝ) := by linarith [bR (by norm_num : (0 : ℝ) < 200), Y]
  let q4 : ℕ := m ^ 2 / 4; have kD : (m : ℝ) ^ 2 / 5 ≤ (q4 : ℝ) := by
   have jU := ca (show m ^ 2 ≤ 4 * q4 + 3 by dsimp only [q4]; omega)
   push_cast at jU; linarith only [jU, aF ((m : ℝ) - 10), Y]
  have fQ : (q4 : ℝ) * (-log 2) ≤ -(1 / 10 : ℝ) * m ^ 2 := by
   have h1 := ak ib (ah q4); linarith only [h1, kD]
  dsimp only [q4] at fQ; have hX : ((idx.k : ℝ) * t) * log ↑(t + 2) ≤ (m : ℝ) ^ 2 / 10 ^ 20 := by
   simpa only [aW] using hf
  have kr : (m : ℝ) * Lm ≤ m ^ 2 / 10 ^ 16 := by
   have h1 := dZ hm; have h2 : Lm ≤ Lm ^ 7 := le_self_pow₀ (by linarith only [jP]) (by omega)
   have hd := ak h2 (show (0 : ℝ) ≤ 10 ^ 16 by norm_num)
   have h3 : (10 ^ 16 : ℝ) * Lm ≤ m := by linarith only [h1, hd]
   have h4 := ak h3 W.le; nlinarith only [h4]
  have jL : log 2 ≤ 1 := by linarith only [bf.2]
  have kw : ((2 * m : ℕ) : ℝ) * log 2 ≤ 2 * (m : ℝ) := by rw [aW, bM]; nlinarith only [W, jL]
  have kL : 0 ≤ 26 * (idx.d : ℝ) * m := by positivity
  have jK : 0 ≤ m * log 2 := by positivity
  have jN : (m : ℝ) ≤ m ^ 2 / 10 ^ 20 := by nlinarith only [Y]
  rw [← aW idx.k t] at hX; linarith only [j4, fQ, hX, kr, kw, kL, jK, jN]
 have jZ : (#sF : ℝ) ≤ 2 * b6 := by linarith only [kA, kv, kU]
 have d2 : (0 : ℝ) < #sF := a2.2 (bq.2 ⟨Cr, hCr⟩); have hl := aH d2 jZ
 rw [ax (by norm_num) (dt _), bv] at hl; have jL : log 2 ≤ (m : ℝ) * Lm := by
  have : log 2 ≤ 1 := by linarith only [bf.2]
  nlinarith only [this, Y, jP]
 linarith only [hl, jL]
private lemma g8 {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (G : aG Eᶜ.card)
 (x z : Fs (Fin n) → Fs (Fin n) → At n → Prop)
 (o : ∀ l d C, z l d C → x l d (aZ C))
 (j : ∀ s t : Fin n → Fin n, open scoped Classical in
  (#((aq E s t).filter (fun C => cd E s t C ∧ ∀ k : (ac E C).Nonempty, ∀ b : Fin n,
    98 * #(Eᶜ \ ac E C) < 100 * #(aj s t (Eᶜ \ ac E C) b) →
    x (aM Eᶜ.card (ac E C) (aj s t (Eᶜ \ ac E C) b) C k)
     (aj s t (Eᶜ \ ac E C) b) C)) : ℝ) ≤ (au Eᶜ.card : ℝ)) :
 open scoped Classical in
 (#((aq E sr tg).filter (fun C => cd E sr tg C ∧ ∀ k : (ac E C).Nonempty, ∀ b : Fin n,
   98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) b) →
   x (aM Eᶜ.card (ac E C) (aj sr tg (Eᶜ \ ac E C) b) C k) (aj sr tg (Eᶜ \ ac E C) b) C ∨
   z (aM Eᶜ.card (ac E C) (aj sr tg (Eᶜ \ ac E C) b) C k)
    (aj sr tg (Eᶜ \ ac E C) b) C)) : ℝ) ≤ 2 * (au Eᶜ.card : ℝ) := by
 classical
 let y (s t : Fin n → Fin n) (C : At n) : Prop := cd E s t C ∧
  ∀ k : (ac E C).Nonempty, ∀ b : Fin n, 98 * #(Eᶜ \ ac E C) < 100 * #(aj s t (Eᶜ \ ac E C) b) →
   x (aM Eᶜ.card (ac E C) (aj s t (Eᶜ \ ac E C) b) C k) (aj s t (Eᶜ \ ac E C) b) C
 let B (C : At n) : Prop := y tg sr (aZ C)
 have q : (aq E sr tg).filter (fun C => cd E sr tg C ∧ ∀ k : (ac E C).Nonempty, ∀ b : Fin n,
   98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) b) →
   x (aM Eᶜ.card (ac E C) (aj sr tg (Eᶜ \ ac E C) b) C k) (aj sr tg (Eᶜ \ ac E C) b) C ∨
   z (aM Eᶜ.card (ac E C) (aj sr tg (Eᶜ \ ac E C) b) C k) (aj sr tg (Eᶜ \ ac E C) b) C) ⊆
  (aq E sr tg).filter (y sr tg) ∪ (aq E sr tg).filter B := by
  intro C I; rcases mF I with ⟨hf, hc, hP⟩; obtain ⟨v, _, b, i, _⟩ := fr G hc.1
  rcases hP v b i with K | k
  · refine ad.2 (oL (ae.2 ⟨hf, hc, fun _ _ c => ?_⟩))
    cases de i c; exact K
  · refine ad.2 (oR (ae.2 ⟨hf, i4 hc, fun w _ c => ?_⟩))
    have J := dB E C; revert w c; rw [J, ec]; intro w c
    cases de i c; rw [g4]; exact o _ _ _ k
 have h1 := j sr tg; have L : (#((aq E sr tg).filter B) : ℝ) ≤ (au Eᶜ.card : ℝ) :=
  aa (ca (ig E sr tg B (y tg sr) (fun _ _ h => h))) (j tg sr)
 have F := ca (aa (ai q) (aw _ _)); rw [ds] at F; linarith only [F, h1, L]
private lemma jB {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (i : aG Eᶜ.card) :
 open scoped Classical in
 let m := Eᶜ.card
 (#((aq E sr tg).filter (fun C => cd E sr tg C ∧ ∀ hR : (ac E C).Nonempty, ∀ d : Fin n,
   let b := aj sr tg (Eᶜ \ ac E C) d
   98 * #(Eᶜ \ ac E C) < 100 * #b →
   let c := aM m (ac E C) b C hR
   ¬ dd m c b C ∨ ¬ dC m c b C)) : ℝ) ≤
  2 * (au m : ℝ) :=
 by
  classical
  exact aa (eC _ _) (g8 E sr tg i (fun c b C => ¬ dd Eᶜ.card c b C)
   (fun c b C => ¬ dC Eᶜ.card c b C) (fun _ _ _ h => h)
   (fun s t => aa (eC _ _) (jl E s t i)))
private noncomputable def ee (m t i0 : ℕ) : ℝ := (↑(m + 2) : ℝ) * (↑(m / 500 + 1) : ℝ) *
  (((i0 : ℝ) * ↑(t + 3) * exp 1) / (↑(m / 500) : ℝ)) ^ (m / 500)
private lemma jm {m t i0 : ℕ} (z : aG m)
 (B : i0 ≤ m) (F : (↑(t + 3) : ℝ) ≤ (m : ℝ)) :
 log (ee m t i0) ≤ (3 / 1000 : ℝ) * m * log m := by
 set J := log m; have v : (10 ^ 8 : ℝ) ≤ J := aT z; have b : (0 : ℝ) < m := aV m z
 have K : 10 ^ 16 ≤ m := be z; have c : (10 ^ 24 : ℝ) ≤ m := cM z; set E := m / 500
 have G : 1 ≤ E := by omega
 have L : (0 : ℝ) < E := a2.2 G
 have y : (0 : ℝ) < i0 ∨ i0 = 0 := (en i0).elim oR (fun h => oL (a2.2 h)); unfold ee
 have k : (i0 : ℝ) * ↑(t + 3) * exp 1 / (E : ℝ) ≤ 501 * exp 1 * (m : ℝ) := by
  rw [aI L]; have i : (m : ℝ) ≤ 501 * (E : ℝ) := by exact_mod_cast (by omega : m ≤ 501 * E)
  have l : (i0 : ℝ) ≤ m := by exact_mod_cast B
  have h1 : (i0 : ℝ) * ↑(t + 3) ≤ (m : ℝ) * (501 * (E : ℝ)) := av l (aa F i) (by positivity) b.le
  have w := am h1 (cm 1); linarith only [w]
 have o : (↑(m + 2) : ℝ) * (↑(E + 1) : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 : (↑(m + 2) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith only [c]
  have w : (↑(E + 1) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : E + 1 ≤ m)
  have U : (↑(m + 2) : ℝ) * (↑(E + 1) : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
   have I := av h1 w (by positivity) (by positivity); linarith only [I]
  have T : 2 * (m : ℝ) ^ 2 ≤ (m : ℝ) * m ^ 2 := am (by linarith only [c]) (aF (m : ℝ))
  have O : (m : ℝ) * m ^ 2 = (m : ℝ) ^ 3 := by ring
  linarith only [U, T, O]
 have q : (↑(m + 2) : ℝ) * (↑(E + 1) : ℝ) * ((i0 : ℝ) * ↑(t + 3) * exp 1 / (E : ℝ)) ^ E ≤
  (m : ℝ) ^ 3 * (501 * exp 1 * (m : ℝ)) ^ E :=
  av o (bo (by positivity) k E) (by positivity) (by positivity)
 by_cases M : i0 = 0
 · subst M; rw [bs, eA, eA, zero_div, zero_pow (show m / 500 ≠ 0 by omega), dH, log_zero];
   positivity
 have N : (0 : ℝ) < i0 := a2.2 (g2 M)
 refine aa (aH (by positivity) q) ?_
 rw [ax (by positivity) (by positivity), aD, aD, ax (by positivity) b.ne', ax (by norm_num) (dt 1),
  bv]
 have x : log 501 ≤ 10 := by
  have w : 2 ≤ exp 1 := by linarith [cI 1]
  have : 501 ≤ exp 10 := calc
   (501 : ℝ) ≤ 2 ^ 10 := by norm_num
   _ ≤ exp 1 ^ 10 := bo (by norm_num) w 10
   _ = exp 10 := by rw [← bO]; norm_num
  exact (bv 10) ▸ aH (by norm_num) this
 have j : (E : ℝ) ≤ (m : ℝ) / 500 := by
  have : (500 : ℝ) * E ≤ m := by exact_mod_cast eV m 500
  linarith only [this]
 have d : (E : ℝ) * (log 501 + 1 + J) ≤ ((m : ℝ) / 500) * (11 + J) :=
  av j (by linarith only [x]) (by linarith only [v, bb (by norm_num : (1 : ℝ) ≤ 501)])
   (by positivity)
 nlinarith only [d, c, v]
private lemma gp {n : ℕ} {E : Fs (Fin n)}
 {sr tg : Fin n → Fin n} (hm : aG Eᶜ.card)
 {R j : Fs (Fin n)} {d : Fin n} (O : R ⊆ Eᶜ) (N : j ⊆ R) (T : j.Nonempty)
 (hi0 : Eᶜ.card < 500 * #(aj sr tg (Eᶜ \ R) d))
 (U : Fs (At n))
 (J : ∀ C ∈ U, C ∈ aq E sr tg ∧ ac E C = R ∧ dd Eᶜ.card j (aj sr tg (Eᶜ \ R) d) C) :
 (#(U.image fun C (x : aj sr tg (Eᶜ \ R) d) => aA j C x.1) : ℝ) ≤
  ee Eᶜ.card #R #(aj sr tg (Eᶜ \ R) d) := by
 classical
 set m := Eᶜ.card; set t := #R; set b := aj sr tg (Eᶜ \ R) d; set i0 := #b; set i := m / 500
 have X := be hm; have W : 1 ≤ i := by omega
 let k (x : Fin n) : Fs (Op (Fin n)) := (insert x R).image some ∪ {some d, none}
 have l : ∀ C ∈ U, ∀ x ∈ b, aA j C x ∈ k x := fun C K x I => by
  rcases aN.1 (gV T (fun z => C.compose x z)) with ⟨z, hzK, hcz⟩; rw [aA, ← hcz]
  rcases mF I with ⟨hxI, hxs, _⟩
  have y := bH (p := (x, z)) (J C K).1 (J C K).2.1 (ag hxI) (O (N hzK))
  dsimp only [a1] at y; split_ifs at y
  · rcases mU y with h1 | V
    · rcases aN.1 h1 with ⟨u, hu, hcu⟩
      rw [← hcu]; refine ad.2 (oL (b0 _ ?_))
      simp only [ad, bc, a4] at hu ⊢; rcases hu with h | (rfl | rfl)
      exacts [oR h, oL rfl, oR (N hzK)]
    · rw [hxs] at V; exact ad.2 (oR (bc.2 (oL (a4.1 V))))
  · exact ad.2 (oR (bc.2 (oR y)))
 have q : ∀ x, #(k x) ≤ t + 3 := fun x => by
  have Y := aw ((insert x R).image some) {some d, none}
  rw [bi _ (bn _)] at Y; have c2 := bP x R; have c3 := bP (some d) ({none} : Fs _)
  rw [cO] at c3; dsimp only [k]; omega
 let o : Fs (Op (Fin n)) := Eᶜ.image some ∪ {some d, none}
 have v : #o ≤ m + 2 := by
  have Y := aw (Eᶜ.image some) {some d, none}
  rw [bi _ (bn _)] at Y; have c2 := bP (some d) ({none} : Fs _)
  rw [cO] at c2; dsimp only [o]; omega
 let M := U.image fun C (x : b) => aA j C x.1
 have L : M ⊆ o.biUnion (fun c => (range (i + 1)).biUnion (fun e =>
  (b.powersetCard e).biUnion (fun B => (pF fun x : B => k x.1).image (fun h (x : b) =>
    if I : x.1 ∈ B then h ⟨x.1, I⟩ else c)))) := fun g hg => by
  rcases aN.1 hg with ⟨C, K, rfl⟩; rcases (J C K).2.2 with ⟨c, hc⟩
  let B := b.filter (fun x => aA j C x ≠ c); have ab : #B ≤ i := (el (by norm_num)).2 (by rwa [bm])
  have w : c ∈ o := by
   have b1 : (b \ B).Nonempty := bq.1 (by rw [aO (aB _ _)]; omega)
   rcases b1 with ⟨F, G⟩; rcases mS G with ⟨hx0I, hxnB⟩
   have aS : aA j C F = c := da.1 (fun hn => hxnB (ae.2 ⟨hx0I, hn⟩)); rw [← aS]
   rcases mU (l C K F hx0I) with h1 | V
   · rcases aN.1 h1 with ⟨u, hu, hcu⟩
     rw [← hcu]; refine ad.2 (oL (b0 _ ?_))
     rcases bc.1 hu with rfl | b3
     exacts [ag (mF hx0I).1, O b3]
   · exact ad.2 (oR V)
  refine bA.2 ⟨c, w, bA.2 ⟨#B, cV.2 (eP ab), bA.2 ⟨B, cb.2 ⟨aB _ _, rfl⟩,
     aN.2 ⟨fun x => aA j C x.1, bD.2 (fun x => l C K x.1 (aB _ _ x.2)),
      funext (fun x => by
       split_ifs with I
       · rfl
       · exact (da.1 (fun hn => I (ae.2 ⟨x.2, hn⟩))).symm)⟩⟩⟩⟩
 set P : ℝ := ((i0 : ℝ) * ↑(t + 3) * exp 1 / (i : ℝ)) ^ i; have b2 : i ≤ i0 * (t + 3) := by
  have : i ≤ i0 := by omega
  exact aa this (d0 i0 (by omega))
 calc (#M : ℝ)
      ≤ ∑ _c ∈ o, ∑ e ∈ range (i + 1), (choose i0 e : ℝ) * ↑(t + 3) ^ e := by
        have h1 := aa (ai L) cv
        refine aa (aU.2 h1) (by
         rw [Nat.cast_sum]; refine aY (fun c _ => ?_)
         refine aa (aU.2 cv) (by
          rw [Nat.cast_sum]; refine aY (fun e _ => ?_)
          have h3 : #((b.powersetCard e).biUnion (fun B =>
           (pF fun x : B => k x.1).image (fun h (x : b) =>
            if I : x.1 ∈ B then h ⟨x.1, I⟩ else c))) ≤
           choose i0 e * (t + 3) ^ e := by
           refine aa cv ?_
           calc _ ≤ ∑ B ∈ b.powersetCard e, (t + 3) ^ e := aY (fun B hB => by
                 refine aa dw ?_
                 rw [ci]
                 calc (∏ x : B, #(k x.1)) ≤ ∏ _x : B, (t + 3) :=
                       ch (fun x _ => q x.1)
                  _ = (t + 3) ^ e := by simp [(Finset.mem_powersetCard.1 hB).2])
            _ = choose i0 e * (t + 3) ^ e := by simp [i0]
          exact_mod_cast h3))
  _ ≤ ∑ _c ∈ o, ∑ _e ∈ range (i + 1), P :=
    aY (fun _ _ => aY (fun e he => f5 i0 (t + 3) e i (fj.1 (cV.1 he)) W b2))
  _ = (#o : ℝ) * ↑(i + 1) * P := by simp [mul_assoc]
  _ ≤ ee m t i0 := am (am (aU.2 v) (ah _)) (by positivity)
private lemma ir {n : ℕ} {E : Fs (Fin n)}
 {sr tg : Fin n → Fin n} (v : aG Eᶜ.card)
 {R c : Fs (Fin n)} {b : Fin n} (l : R ⊆ Eᶜ) (k : c ⊆ R) (i : c.Nonempty)
 (o : Eᶜ.card < 500 * #(aj sr tg (Eᶜ \ R) b))
 (j : Fs (At n))
 (d : ∀ C ∈ j, C ∈ aq E sr tg ∧ ac E C = R ∧ dC Eᶜ.card c (aj sr tg (Eᶜ \ R) b) C) :
 (#(j.image fun C (w : aj sr tg (Eᶜ \ R) b) => bu c C w.1) : ℝ) ≤
  ee Eᶜ.card #R #(aj sr tg (Eᶜ \ R) b) := by
 classical
 have h := gp (E := E) (sr := tg) (tg := sr) v l k i
  (by rwa [ec]) (j.image aZ) (fun D q => by
   rcases aN.1 q with ⟨C, hC, rfl⟩; rw [ec]
   exact ⟨fJ (d C hC).1, (dB E C).trans (d C hC).2.1, (d C hC).2.2⟩)
 rw [Finset.image_image, ec] at h; exact h
private def cr {n : ℕ} (m : ℕ) (b : Fs (Fin n)) (C : At n) :
 Fs (Fin n) :=
 b \ (bV m b C ∪ bU m b C)
private lemma g9 {n : ℕ} (m : ℕ) (b : Fs (Fin n)) (C : At n) :
 cr m b (aZ C) = cr m b C := by
 unfold cr; rw [g1, gY, Finset.union_comm]
private lemma it {n : ℕ} {E : Fs (Fin n)}
 {sr tg : Fin n → Fin n} (I : aG Eᶜ.card) {R : Fs (Fin n)} {i : Fin n}
 (q : (#R : ℝ) ≤ 13 * (Eᶜ.card : ℝ) / log (Eᶜ.card : ℝ))
 (B : (97 / 100 : ℝ) * (Eᶜ.card : ℝ) ≤ (#(aj sr tg (Eᶜ \ R) i) : ℝ))
 {C : At n} (J : C ∈ aq E sr tg) (F : ac E C = R)
 {c d : Fin n} (X : c ∈ cr Eᶜ.card (aj sr tg (Eᶜ \ R) i) C)
 (V : d ∈ cr Eᶜ.card (aj sr tg (Eᶜ \ R) i) C) :
 C.compose c d ≠ some i := by
 classical
 intro y; set m := Eᶜ.card; set b := aj sr tg (Eᶜ \ R) i; rcases mS X with ⟨hxI, hxns⟩
 have N : d ∈ b := (mS V).1; let k := b.filter fun u => C.compose c u = some u
 have uS : (b \ {c, d}).image some ⊆
  k.image some ∪ insert (some i) (R.image fun z => C.compose c z) := by
  intro sv G; rcases aN.1 G with ⟨u, hu, rfl⟩; rcases mS hu with ⟨huI, hun⟩
  simp only [bc, a4, not_or] at hun; have M : C.source u = i := (bp.1 J).2.1 ▸ (mF huI).2.1
  have j := C.associative c d u; rw [y, bB, ← M, C.sourceIdentity u] at j
  cases hcy : C.compose d u with
  | none => rw [hcy] at j; cases j
  | some v =>
   rw [hcy, bB] at j; have w := cU (p := (d, u)) J F N huI (fun _ W _ => W); rw [hcy] at w
   rcases mU w with K | U
   · rcases aN.1 K with ⟨z, hzR, hzv⟩; rw [← bn _ hzv] at j
     exact ad.2 (oR (Finset.mem_insert_of_mem (aN.2 ⟨z, hzR, j.symm⟩)))
   · simp only [bj, bc, a4, Option.some.injEq] at U; rcases U with x | x | x
     · rw [x, y] at j; exact ad.2 (oR (bc.2 (oL j)))
     · rw [x] at j; exact ad.2 (oL (b0 _ (ae.2 ⟨huI, j.symm⟩)))
     · have T : C.target c = i := (bp.1 J).2.2 ▸ (mF hxI).2.2; rw [x, ← T, C.targetIdentity c] at j
       exact (hun.1 (bn _ j)).elim
 have Y := aa (ai uS) (aw _ _); rw [bi _ (bn _), bi _ (bn _)] at Y
 have c2 := aa (bP (some i) (R.image fun z => C.compose c z)) (ea dw)
 have c3 := fv b ({c, d} : Fs _)
 have c4 : #(b ∩ {c, d}) ≤ 2 := aa (ai dk)
  (aa (bP c {d}) (by simp))
 have l : m ≤ 2 * #k := by
  have L : (10 ^ 8 : ℝ) ≤ log m := aT I; have o : (10 ^ 24 : ℝ) ≤ m := cM I
  have O : (#R : ℝ) ≤ (m : ℝ) / 100 := aa q ((aI (ar I)).2 (by nlinarith only [o, L]))
  have hnat : #b ≤ #k + #R + 3 := by omega
  have hr : (#b : ℝ) ≤ #k + #R + 3 := by exact_mod_cast hnat
  have : (m : ℝ) ≤ 2 * (#k : ℝ) := by linarith only [B, O, hr, o]
  exact_mod_cast this
 exact hxns (ad.2 (oR (ae.2 ⟨hxI, oR l⟩)))
private noncomputable def bZ {n : ℕ} (m : ℕ) (b c : Fs (Fin n)) (C : At n) :
 Fs (Fin n) :=
 open scoped Classical in
 let U := cr m c C
 U.filter (fun y => ∃ x ∈ U, x ≠ y ∧ 4 * #(b.filter fun z => C.compose x z ≠ aA b C x) ≤ #b ∧
  m / 2 < #(U.filter fun w => w ≠ x ∧ C.compose x w ≠ aA b C x) ∧
  C.compose x y = some x)
private noncomputable def cY {n : ℕ} (m : ℕ) (c b : Fs (Fin n)) (C : At n) :
 Fs (Fin n) :=
 bZ m c b (aZ C)
private lemma jh {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (hm : aG Eᶜ.card) :
 open scoped Classical in
 let m := Eᶜ.card; let Lc := ceil (log m)
 (#((aq E sr tg).filter (fun C => cd E sr tg C ∧ ∀ hR : (ac E C).Nonempty, ∀ o : Fin n,
    let i := aj sr tg (Eᶜ \ ac E C) o
    98 * #(Eᶜ \ ac E C) < 100 * #i →
    3000000 * Lc ≤ #(bZ m (aM m (ac E C) i C hR) i C))) : ℝ) ≤
  (au m : ℝ) := by
 classical
 intro m Lc
 let h3 (C : At n) : Prop := ∀ hR : (ac E C).Nonempty, ∀ o : Fin n,
  98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) o) →
  3000000 * Lc ≤ #(bZ m (aM m (ac E C) (aj sr tg (Eᶜ \ ac E C) o) C hR)
   (aj sr tg (Eᶜ \ ac E C) o) C)
 refine aa (aU.2 (cp (aq E sr tg) (aq E sr tg) _ _ (fun _ ha hb => ⟨ha, hb⟩))) (gv E sr tg hm h3
   (fun R hR hRne o hf idx hv cQ l SL sQ IM pP F sF
    sN hKR hKc hstL hstR hI pL hpre_eq hp_sum iC hSf hag fS fM => ?_))
 dsimp only [h3] at hSf; set Lm := log m; have c6 : (10 ^ 8 : ℝ) ≤ Lm := aT hm
 have kr : (10 ^ 24 : ℝ) ≤ Lm := hm; have ab : (0 : ℝ) < m := aV m hm
 have dp : (10 ^ 24 : ℝ) ≤ m := cM hm
 set t := #R; set I := Eᶜ \ R; set u := #I; set i := aj sr tg I o
 set i0 := #i; set pS := #(SL ∪ sQ); set B := i0 - pS - pP; have hM : i0 ≤ u := ai (aB _ _)
 obtain ⟨_, kI, b7, kn, _, _⟩ := eO hm hR.2.2.1 (aO hR.1) hf hM hv cQ rfl hp_sum pL
 have iZ : IM ⊆ i := aa hI ag; have iJ : IM ⊆ I := aa iZ (aB _ _); let q := i \ (SL ∪ sQ)
 have hD : ∀ C ∈ sF, cr m i C = q := fun C V => by
  unfold cr; rw [(hSf C V).2.2.2.2.2.1, (hSf C V).2.2.2.2.2.2]
 rcases sN with ⟨Cr, hCr⟩; have d1 : ∀ C ∈ sF, ∀ x ∈ i, ∀ z ∈ l, C.compose x z = Cr.compose x z :=
  fun C V x hx z hz => hag C V Cr hCr (x, z) (ad.2 (oL (ad.2 (oL (ad.2 (oL
    (ay.2 ⟨(mF hx).1, hKR hz⟩)))))))
 have dP : ∀ C ∈ sF, ∀ x ∈ i, aA l C x = aA l Cr x := fun C V x hx => by
  unfold aA; have kR := f4 (d1 C V x hx)
  have kD : ∀ v, l.filter (fun z => C.compose x z = v) = l.filter (fun z => Cr.compose x z = v) :=
   fun v => c8 (fun z hz => by rw [d1 C V x hx z hz])
  simp only [cB, kR, kD]
 set gL := aA l Cr; let T (x : Fin n) := l.filter fun z => Cr.compose x z ≠ gL x
 set c := 60 * Lc
 have K : Lm ≤ (Lc : ℝ) ∧ (Lc : ℝ) ≤ Lm + 1 := ⟨dG Lm, (cx (by linarith only [c6])).le⟩
 have kj : pP ≤ 2000000 * Lc := by
  set q0 := if idx.d = 0 then 0 else ceil (800000 * Lm); have hq : q0 ≤ 800000 * Lc := by
   dsimp only [q0]; split_ifs
   · exact dS _
   · exact Nat.ceil_le.2 (by push_cast; linarith only [K.1])
  have hd2 : idx.w < 100 := by have := cQ.2.2.2.1; dsimp only [Si.d] at this; omega
  have jW : 1 ≤ Lc := Nat.ceil_pos.2 (by linarith only [c6]); omega
 let L (C : At n) (b : Fs (Fin n)) (g : b → q) : Prop :=
  ∀ y : b, (g y).1 ∉ b ∧ 4 * #(T (g y).1) ≤ idx.k ∧
   m / 2 < #(q.filter fun w => w ≠ (g y).1 ∧ C.compose (g y).1 w ≠ gL (g y).1) ∧
   C.compose (g y).1 y.1 = some (g y).1
 have hG : ∀ C ∈ sF, ∃ b ∈ IM.powersetCard c, ∃ g : b → q, L C b g := by
  intro C V; have hQ := (hSf C V).2.2.2.1; rw [(hSf C V).2.1] at hQ; have j9 := hQ hRne o hf
  rw [(hSf C V).2.2.2.2.1] at j9; let A := bZ m l i C ∩ IM; have hAc : 5 * c ≤ #A := by
   have uS : bZ m l i C ⊆ A ∪ (q \ IM) := fun y hy => by
    have kV : y ∈ q := hD C V ▸ aB _ _ hy; by_cases kb : y ∈ IM
    · exact ad.2 (oL (cF.2 ⟨hy, kb⟩))
    · exact ad.2 (oR (az.2 ⟨kV, kb⟩))
   have c1 := aa (ai uS) (aw _ _); have jW : 1 ≤ Lc := Nat.ceil_pos.2 (by linarith only [c6])
   change 3000000 * Lc ≤ #(bZ m l i C) at j9; change 5 * (60 * Lc) ≤ #A
   rw [← hpre_eq] at c1; omega
  have j5 : ∀ y, ∃ x : Fin n, y ∈ A → x ∈ q ∧ x ≠ y ∧ 4 * #(T x) ≤ idx.k ∧
   m / 2 < #(q.filter fun w => w ≠ x ∧ C.compose x w ≠ gL x) ∧
   C.compose x y = some x := fun y => by
   by_cases hy : y ∈ A
   · have jH := (cF.1 hy).1; unfold bZ at jH; rw [hD C V] at jH
     rcases (mF jH).2 with ⟨x, hxU, hxy, h4, hk, hcx⟩; have ih : x ∈ i := ag hxU
     have kh : #(l.filter fun z => C.compose x z ≠ aA l C x) = #(T x) :=
      aJ Finset.card (c8 (fun z hz => by
       rw [d1 C V x ih z hz, dP C V x ih]))
     rw [kh, hKc] at h4; rw [dP C V x ih] at hk; exact ⟨x, fun _ => ⟨hxU, hxy, h4, hk, hcx⟩⟩
   · exact ⟨y, fun h => (hy h).elim⟩
  choose jQ d2 using j5
  obtain ⟨W, kQ, hWc, hW⟩ := fO A jQ jQ (fun y hy => (d2 y hy).2.1) (fun y hy => (d2 y hy).2.1)
  obtain ⟨b, c5, Y⟩ := e1 (by omega : c ≤ #W); have b8 : b ⊆ A := aa c5 kQ
  refine ⟨b, cb.2 ⟨aa b8 dk, Y⟩, fun y => ⟨jQ y.1, (d2 y.1 (b8 y.2)).1⟩, fun y => ?_⟩
  rcases d2 y.1 (b8 y.2) with ⟨_, _, h4, hk, hcx⟩
  exact ⟨fun kq => (hW y.1 (c5 y.2)).1 (c5 kq), h4, hk, hcx⟩
 set G := 9 * m / 20
 set fY : ℝ := (2 : ℝ) ^ m * exp (26 * (idx.d : ℝ) * m) *
  ((1 / 2 : ℝ) ^ (c * G) * (↑(idx.k + 3) : ℝ) ^ (B * (B - 1)))
 have ht : ∀ b ∈ IM.powersetCard c, ∀ g : b → q,
  ((#(sF.filter fun C => L C b g) : ℝ)) ≤ fY := fun b O g => by
  rcases cb.1 O with ⟨fB, Y⟩; let SY := sF.filter fun C => L C b g
  let J := (af IM).filter (fun p => p.1 ∈ b); let M := (af IM).filter (fun p => p.1 ∉ b)
  have N : M = af IM \ J ∧ J ⊆ af IM :=
   ⟨by ext p; simp only [M, J, az, ae]; exact ⟨fun h => ⟨h.1, fun h2 => h.2 h2.2⟩, fun h => ⟨h.1,
     fun h2 => h.2 ⟨h.1, h2⟩⟩⟩, aB _ _⟩
  have hU : (m : ℝ) ^ 2 / 5 ≤ (#M : ℝ) := by
   have fx : #J ≤ c * m := by
    have hs : J ⊆ b ×ˢ IM := fun p hp => by
     rcases mF hp with ⟨cR, hj⟩; exact ay.2 ⟨hj, (mP (mF cR).1).2⟩
    calc #J ≤ #(b ×ˢ IM) := ai hs
     _ = c * B := by rw [aP, Y, iC]
     _ ≤ c * m := ba c (aa (by omega : B ≤ u)
       (ai ag))
   rw [N.1, aO N.2, a7 (ai N.2), cl, iC, aW]; have kH : (95 / 100 : ℝ) * m ≤ ↑(B - 1) := by
    have h1 : 1 ≤ B := by exact_mod_cast (show (1 : ℝ) ≤ B by linarith only [b7, dp])
    rw [a7 h1, dr]; linarith only [b7, dp]
   have hA := av b7 kH (by positivity) (ah B); have jL : (↑(c * m) : ℝ) ≤ (m : ℝ) ^ 2 / 100 := by
    rw [aW]; dsimp only [c]; rw [aW, bM]; have kA := bE hm 2 (by omega)
    have h6 : 60 * (Lm + 1) ≤ (m : ℝ) / 100 := by nlinarith only [kA, c6, dp]
    nlinarith only [am h6 ab.le, am K.2 ab.le]
   have hh : (#J : ℝ) ≤ ↑(c * m) := by exact_mod_cast fx
   nlinarith only [hA, hh, jL]
  set aS : ℝ := (1 / 2 : ℝ) ^ (c * G) * (↑(idx.k + 3) : ℝ) ^ #J
  have hd : ∀ X ∈ SY, ∀ hB ∈ SY,
   ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (af IM ∪ (l ×ˢ R)), X.compose p.1 p.2 = hB.compose p.1 p.2 :=
   fun X kl hB jZ => dz (hag X (mF kl).1 hB (mF jZ).1)
  have jR := fF hR.1 hKR iJ SY (fun C V => ⟨(hSf C (mF V).1).1, (hSf C (mF V).1).2.1⟩)
   hd (fun U => (∏ p ∈ M, ((#(F p \ U) + 3 : ℕ) : ℝ)) * aS)
   (fun _ => al (ck (fun _ _ => ah _)) (by positivity))
   (fun U _ j3 _ => by
    let SU := SY.filter
     (fun C => l.filter (fun z => ¬ ∃ p ∈ af IM, C.compose p.1 p.2 = some z) = U)
    let j4 := SU.filter fun C => ∀ p ∈ U ×ˢ R, C.compose p.1 p.2 = j3.compose p.1 p.2
    let b4 (p : Fin n × Fin n) := (F p \ U).image some ∪ bj o p; let b5 := pF (fun p : M => b4 p.1)
    have h1 := cu j4 b5 (fun C (p : M) => C.compose p.1.1 p.1.2) aS (by positivity)
     (fun C V => bD.2 (fun p => by
      rcases mF (mF V).1 with ⟨hS, hUC⟩; have b2 := (mF hS).1; have cR : p.1 ∈ af IM := (mF p.2).1
      rcases mP (mF cR).1 with ⟨jS, jN⟩
      rcases mU (cU (hSf C b2).1 (hSf C b2).2.1 (iZ jS) (iZ jN) (fM C b2 p.1 cR)) with hF | h8
      · rcases aN.1 hF with ⟨z, hzF, hcz⟩
        refine ad.2 (oL (aN.2 ⟨z, az.2
         ⟨hzF, fun j1 => by
          rw [← hUC] at j1
          exact (mF j1).2 ⟨p.1, cR, hcz.symm⟩⟩, hcz⟩))
      · exact ad.2 (oR h8)))
     (fun j6 _ => by
      let SD := j4.filter fun C => (fun p : M => C.compose p.1.1 p.1.2) = j6
      change (#SD : ℝ) ≤ aS; by_cases ki : SD.Nonempty; swap
      · rw [bJ.1 ki, bx, bs]; positivity
      rcases ki with ⟨X, hi⟩; have dQ : X ∈ SY := (mF (mF (mF hi).1).1).1; have hL := (mF dQ).1
      have b6 := (mF dQ).2
      have hP : ∀ C ∈ SD, ∀ y : b, ∀ w ∈ IM, w ≠ (g y).1 →
       C.compose (g y).1 w = X.compose (g y).1 w := fun C V y w hw hZ => by
       by_cases kg : (g y).1 ∈ IM
       · have eM : ((g y).1, w) ∈ M := ae.2
          ⟨ae.2 ⟨ay.2 ⟨kg, hw⟩, hZ.symm⟩, (b6 y).1⟩
         exact (aX (mF V).2 ⟨_, eM⟩).trans (aX (mF hi).2 ⟨_, eM⟩).symm
       · have b2 := (mF (mF (mF (mF V).1).1).1).1; have kU : (g y).1 ∈ I := (mF (ag (g y).2)).1
         exact hag C b2 X hL ((g y).1, w) (ad.2 (oR (az.2 ⟨ay.2 ⟨kU, iJ hw⟩,
           fun ho => kg (mP (mF ho).1).1⟩)))
      let Wf (y : b) := (IM \ {y.1, (g y).1}).filter
       (fun w => X.compose (g y).1 w ≠ gL (g y).1)
      have jI : ∀ y : b, G ≤ #(Wf y) := fun y => by
       have hk := (b6 y).2.2.1
       have hs : q.filter (fun w => w ≠ (g y).1 ∧ X.compose (g y).1 w ≠ gL (g y).1) ⊆
        Wf y ∪ ((q \ IM) ∪ {y.1, (g y).1}) := fun w hw => by
        rcases mF hw with ⟨hwU, hZ, hcw⟩; by_cases hK : w ∈ IM
        · by_cases hX : w ∈ ({y.1, (g y).1} : Fs _)
          · exact ad.2 (oR (ad.2 (oR hX)))
          · exact ad.2 (oL (ae.2 ⟨az.2 ⟨hK, hX⟩, hcw⟩))
        · exact ad.2 (oR (ad.2 (oL (az.2 ⟨hwU, hK⟩))))
       have c1 := aa (ai hs) (aw _ _); have c2 := aw (q \ IM) ({y.1, (g y).1} : Fs _)
       have c3 := bP y.1 ({(g y).1} : Fs _)
       rw [cO] at c3; rw [← hpre_eq] at c2; have : pP ≤ m / 1000 := aa (Nat.le_add_left _ _) kI
       have := be hm; dsimp only [G]; omega
      let b1 := J.filter (fun p => ∃ hy : p.1 ∈ b, p.2 ∈ Wf ⟨p.1, hy⟩); have hE : c * G ≤ #b1 := by
       have uS : b.attach.biUnion (fun y => (Wf y).image (fun w => (y.1, w))) ⊆ b1 :=
        fun p hp => by
         rcases bA.1 hp with ⟨y, _, hw⟩; rcases aN.1 hw with ⟨w, hwW, rfl⟩
         rcases mS (mF hwW).1 with ⟨hK, hwn⟩; have hX : y.1 ≠ w := fun h => hwn (bc.2 (oL h.symm))
         exact ae.2 ⟨ae.2 ⟨ae.2 ⟨ay.2 ⟨fB y.2, hK⟩, hX⟩, y.2⟩, y.2, hwW⟩
       refine aa ?_ (ai uS)
       rw [dy (fun kY _ k1 _ h => co.2 (fun p jS jN => by
        rcases aN.1 jS with ⟨_, _, rfl⟩; rcases aN.1 jN with ⟨_, _, he⟩
        exact h (Subtype.ext (Prod.mk.inj he).1.symm)))]
       calc c * G = ∑ _y ∈ b.attach, G := by simp [Y]
        _ ≤ ∑ y ∈ b.attach, #((Wf y).image (fun w => (y.1, w))) :=
          aY (fun y _ => by
           rw [bi _ (fun _ _ h => (Prod.mk.inj h).2)]
           exact jI y)
      let j (p : Fin n × Fin n) : Fs (Op (Fin n)) := if h : p ∈ b1 then
        let y : b := ⟨p.1, (mF h).2.1⟩
        (T (g y).1 ∪ (R \ l)).image some ∪ bj o p
       else (F p).image some ∪ bj o p
      have kE := d4 SD J (fun C p => C.compose p.1 p.2) j
       (fun C V p hp => by
        have hS : C ∈ SY := (mF (mF (mF V).1).1).1; have b2 := (mF hS).1
        have cR : p ∈ af IM := (mF hp).1; rcases mP (mF cR).1 with ⟨hp1, hp2⟩
        have kf := cU (hSf C b2).1 (hSf C b2).2.1 (iZ hp1) (iZ hp2) (fM C b2 p cR)
        dsimp only [j]; split_ifs with kL; swap
        · exact kf
        rcases (mF kL).2 with ⟨hy, hwW⟩; set y : b := ⟨p.1, hy⟩; rcases mU kf with hF | h8
        · rcases aN.1 hF with ⟨z, hzF, hcz⟩; have kT := (fS p cR).1 hzF; by_cases jK : z ∈ l; swap
          · exact hcz ▸ ad.2 (oL (b0 some (ad.2 (oR (az.2 ⟨kT, jK⟩)))))
          by_cases jX : z ∈ T (g y).1
          · exact hcz ▸ ad.2 (oL (b0 some (ad.2 (oL jX))))
          exfalso; have ky := (mF hS).2 y; have ha := C.associative (g y).1 p.1 p.2
          rw [ky.2.2.2, bB, ← hcz, bB] at ha
          have kx : p.2 ≠ (g y).1 := fun he => (mS (mF hwW).1).2 (bc.2 (oR (a4.2 he)))
          rw [hP C V y p.2 hp2 kx, d1 C b2 (g y).1 (ag (g y).2) z jK] at ha
          have kp : Cr.compose (g y).1 z = gL (g y).1 := da.1 (fun hn => jX (ae.2 ⟨jK, hn⟩))
          exact (mF hwW).2 (ha.trans kp)
        · exact ad.2 (oR h8))
       (fun Ca ha Cb hb hY => by
        rcases mF ha with ⟨haU', hT⟩; rcases mF hb with ⟨hbU', hN⟩; rcases mF haU' with ⟨haU, haR⟩
        rcases mF hbU' with ⟨hbU, hbR⟩; rcases mF haU with ⟨haY, hau⟩; have ke := (mF hbU).1
        exact fC hKR iJ (hSf Ca (mF haY).1).1 (hSf Cb (mF ke).1).1
         (hSf Ca (mF haY).1).2.1 hau (hd Ca haY Cb ke)
         (fun p hp => (haR p hp).trans (hbR p hp).symm)
         (fun p hp => by
          by_cases hj : p.1 ∈ b
          · exact hY p (ae.2 ⟨hp, hj⟩)
          · exact (aX hT ⟨p, ae.2 ⟨hp, hj⟩⟩).trans
             (aX hN ⟨p, ae.2 ⟨hp, hj⟩⟩).symm))
      have hl : b1 ⊆ J := aB _ _; have kG : #(R \ l) = idx.d := by
       have := hv.2.1; rw [aO hKR, hKc]; omega
      calc (#SD : ℝ) ≤ ∏ p ∈ J, (#(j p) : ℝ) := by exact_mod_cast kE
       _ = (∏ p ∈ J \ b1, (#(j p) : ℝ)) *
         (∏ p ∈ b1, (#(j p) : ℝ)) := (fi hl).symm
       _ ≤ (↑(idx.k + 3) : ℝ) ^ #(J \ b1) *
         ((1 / 2 : ℝ) ^ #b1 * (↑(idx.k + 3) : ℝ) ^ #b1) := by
         refine av ?_ ?_ (ck (fun _ _ => ah _))
          (by positivity)
         · exact aa (eh (fun _ _ => ah _) (fun p hp => by
            dsimp only [j]; rw [dif_neg (mS hp).2]; have c1 := aw ((F p).image some) (bj o p)
            rw [bi _ (bn _)] at c1
            exact aU.2 (aa c1 (dE (fS p (mF (mS hp).1).1).2 (dc o p))))) (cs (bF _))
         · exact aa (eh (g := fun _ => (1 / 2 : ℝ) * ↑(idx.k + 3))
            (fun _ _ => ah _) (fun p hp => by
             let y : b := ⟨p.1, (mF hp).2.1⟩; have h4 := (b6 y).2.1; have kO := cQ.2.2.2.1
             have c1 := aw ((T (g y).1 ∪ (R \ l)).image some) (bj o p); rw [bi _ (bn _)] at c1
             have c2 := aw (T (g y).1) (R \ l); have c3 := dc o p; have km : 1000 ≤ idx.k := by
              have : (1000 : ℝ) ≤ idx.k := by
               have h1 := bE hm 2 (by omega); have h2 := (aI (ar hm)).1 cQ.1.1
               nlinarith only [h1, h2, c6]
              exact_mod_cast this
             have h2 : 2 * #(j p) ≤ idx.k + 3 := by
              dsimp only [j]; rw [a0 hp]
              exact aa (ba 2 (aa c1 (dE c2 c3))) (by
               have c4 : #(R \ l) = idx.d := by
                have kX : idx.k + idx.d = #R := hv.2.1; rw [aO hKR, hKc, ← kX, fL]
               omega)
             have kM : (2 : ℝ) * (#(j p) : ℝ) ≤ (↑(idx.k + 3) : ℝ) := by exact_mod_cast h2
             linarith only [kM]))
            (cs (by rw [fK, bF, bF]))
       _ = (1 / 2 : ℝ) ^ #b1 * (↑(idx.k + 3) : ℝ) ^ #J := by rw [fn, ← cZ, dj hl]
       _ ≤ aS := am
         (f0 (by norm_num) (by norm_num) hE) (by positivity))
    have kK : (#b5 : ℝ) ≤ ∏ p ∈ M, ((#(F p \ U) + 3 : ℕ) : ℝ) := by
     have hc : #b5 ≤ ∏ p ∈ M, (#(F p \ U) + 3) := by
      rw [ci, Finset.prod_coe_sort M (fun p => #(b4 p))]
      exact ch (fun p _ => by
       have c1 := aw ((F p \ U).image some) (bj o p); rw [bi _ (bn _)] at c1
       exact aa c1 (dK (dc o p) _))
     exact_mod_cast hc
    exact aa h1 (am kK (by positivity)))
  have h5 := g7 hm hKR hKc hv.2.1 hR.2.2.1 cQ.1.2 M hU F
   (fun p hp => fS p (mF hp).1) 3 bh aS (by positivity)
  have jP : (↑(idx.k + 3) : ℝ) ^ #M * aS =
   (1 / 2 : ℝ) ^ (c * G) * (↑(idx.k + 3) : ℝ) ^ (B * (B - 1)) := by
   dsimp only [aS]; rw [fn, ← cZ, N.1, dj N.2, cl, iC]
  rw [jP] at h5; exact aa jR h5
 have j0 : (#sF : ℝ) ≤ (m : ℝ) ^ (2 * c) * fY := by
  have j8 : sF ⊆ (IM.powersetCard c).biUnion (fun b => (univ : Fs (b → q)).biUnion
    (fun g => sF.filter fun C => L C b g)) := fun C V => by
   rcases hG C V with ⟨b, O, g, hg⟩; exact bA.2 ⟨b, O, bA.2 ⟨g, bL _, ae.2 ⟨V, hg⟩⟩⟩
  have ku : (#sF : ℝ) ≤ ∑ b ∈ IM.powersetCard c,
   ∑ g : b → q, ((#(sF.filter fun C => L C b g) : ℝ)) := by
   have h1 := aa (ai j8) cv
   refine aa (aU.2 h1) (by
    rw [Nat.cast_sum]
    exact aY (fun b _ => by exact_mod_cast cv))
  have jJ : B ≤ m := aa (by omega : B ≤ u) (ai ag); have jY : #q ≤ m := ai (aa ag (aa (aB _ _) ag))
  have kF : choose B c ≤ m ^ c := aa (aa (d0 _ (fe c)) (d3 B c)) (bw jJ c)
  calc (#sF : ℝ)
       ≤ ∑ b ∈ IM.powersetCard c, ∑ _g : b → q, fY := aa ku (aY (fun b O =>
          aY (fun g _ => ht b O g)))
   _ ≤ ∑ _Y₁ ∈ IM.powersetCard c, (m : ℝ) ^ c * fY :=
     aY (fun b O => by
      simp only [dO, bG, Fintype.card_fun, db, (cb.1 O).2, nsmul_eq_mul, ce]
      exact am (bo (ah _) (aU.2 jY) c) (by positivity))
   _ = (choose B c : ℝ) * ((m : ℝ) ^ c * fY) := by simp [iC]
   _ ≤ (m : ℝ) ^ (2 * c) * fY := by
     rw [two_mul, cZ, bd]; exact am (by exact_mod_cast kF) (by positivity)
 have gR : (0 : ℝ) < #sF := a2.2 (bq.2 ⟨Cr, hCr⟩)
 refine aa (aH gR j0) ?_
 rw [ax (by positivity) (by positivity), ax (by positivity) (by positivity),
  ax (by positivity) (by positivity),
  ax (by positivity) (by positivity),
  aD, aD, bv, aD, aD,
  cg (by norm_num) (by norm_num), log_one, zero_sub]
 have j7 : ((2 * c : ℕ) : ℝ) * Lm ≤ (m : ℝ) := by
  have kw := dZ hm; have ks : Lm ^ 2 ≤ Lm ^ 7 := dA (by linarith only [c6]) (by omega)
  rw [aW, bM]; dsimp only [c]; rw [aW, bM]; nlinarith only [kw, ks, K.2, c6]
 have kJ : (26 : ℝ) * m * Lm ≤ ↑(c * G) := by
  have hw : (44 / 100 : ℝ) * m ≤ G := by
   have h1 : 9 * m ≤ 20 * G + 19 := by dsimp only [G]; omega
   have kv : (9 : ℝ) * m ≤ 20 * (G : ℝ) + 19 := by exact_mod_cast h1
   linarith only [kv, dp]
  have hs : 60 * Lm ≤ (c : ℝ) := by dsimp only [c]; rw [aW, bM]; linarith only [K.1]
  have hA := av hs hw (by positivity) (ah c); rw [aW]; nlinarith only [hA, ab, c6]
 have jM : (↑(c * G) : ℝ) * (-log 2) ≤ -13 * (m : ℝ) * Lm := by
  have h1 := ak ib (ah (c * G)); linarith only [h1, kJ]
 have jG : (m : ℝ) ≤ (m : ℝ) * Lm := by nlinarith only [ab, c6]
 linarith only [j7, jM, jG]
private lemma jn {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (i : aG Eᶜ.card) :
 open scoped Classical in
 let m := Eᶜ.card; let j := ceil (log m)
 (#((aq E sr tg).filter (fun C => cd E sr tg C ∧ ∀ hR : (ac E C).Nonempty, ∀ d : Fin n,
   let b := aj sr tg (Eᶜ \ ac E C) d
   98 * #(Eᶜ \ ac E C) < 100 * #b →
   let c := aM m (ac E C) b C hR
   3000000 * j ≤ #(bZ m c b C) ∨ 3000000 * j ≤ #(cY m c b C))) : ℝ) ≤
  2 * (au m : ℝ) :=
 by
  classical
  exact aa (eC _ _) (g8 E sr tg i
   (fun c b C => 3000000 * ⌈log (Eᶜ.card : ℝ)⌉₊ ≤ #(bZ Eᶜ.card c b C))
   (fun c b C => 3000000 * ⌈log (Eᶜ.card : ℝ)⌉₊ ≤ #(cY Eᶜ.card c b C))
   (fun _ _ _ h => h) (fun s t => aa (eC _ _) (jh E s t i)))
private lemma gS {α : Type*} (S : Fs α) (K m : ℕ)
 (hmp : 0 < m) (b : #S ≤ m) :
 (#(S.powerset.filter fun A => #A ≤ K) : ℝ) ≤ (↑(K + 1) : ℝ) * m ^ K := by
 classical
 have h1 : S.powerset.filter (fun A => #A ≤ K) ⊆
  (range (K + 1)).biUnion (fun j => S.powersetCard j) := fun A k => by
  rcases mF k with ⟨hAp, hAc⟩; exact bA.2 ⟨#A, cV.2 (eP hAc), cb.2 ⟨a6.1 hAp, rfl⟩⟩
 have i : #(S.powerset.filter fun A => #A ≤ K) ≤ (K + 1) * m ^ K := by
  refine aa (aa (ai h1) cv) ?_
  calc ∑ j ∈ range (K + 1), #(S.powersetCard j)
       ≤ ∑ _j ∈ range (K + 1), m ^ K := aY (fun j d => by
         rw [eH]; have c : j ≤ K := fj.1 (cV.1 d)
         exact aa (aa (d0 _ (fe j)) (d3 #S j)) (aa (bw b j) (dl hmp c)))
   _ = (K + 1) * m ^ K := by simp
 exact_mod_cast i
private lemma jo {n : ℕ} (E : Fs (Fin n)) (sr tg : Fin n → Fin n)
 (V : aG Eᶜ.card) :
 open scoped Classical in
 let m := Eᶜ.card; let Lc := ceil (log m)
 (#((aq E sr tg).filter (fun C => cd E sr tg C ∧ ∀ hR : (ac E C).Nonempty, ∀ y : Fin n,
    let c := aj sr tg (Eᶜ \ ac E C) y
    98 * #(Eᶜ \ ac E C) < 100 * #c →
    let i := aM m (ac E C) c C hR
    dd m i c C ∧ dC m i c C ∧ #(bZ m i c C) < 3000000 * Lc ∧ #(cY m i c C) < 3000000 * Lc)) : ℝ) ≤
  (au m : ℝ) * exp ((3 / 10) * m * log m) := by
 classical
 intro m Lc; set G := log m; have dP : (10 ^ 8 : ℝ) ≤ G := aT V; have o : (0 : ℝ) < m := aV m V
 have h2 : (10 ^ 24 : ℝ) ≤ m := cM V; set jY : ℝ := (au m : ℝ) * exp ((3 / 10) * m * G)
 let Q9 (C : At n) : Prop := ∀ hR : (ac E C).Nonempty, ∀ y : Fin n,
   98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) y) →
   let c := aj sr tg (Eᶜ \ ac E C) y; let i := aM m (ac E C) c C hR
   eg m (bg m (ac E C) c hR C) ∧ dd m i c C ∧ dC m i c C ∧ #(bZ m i c C) < 3000000 * Lc ∧
    #(cY m i c C) < 3000000 * Lc
 have kQ : (aq E sr tg).filter (fun C => cd E sr tg C ∧ ∀ hR : (ac E C).Nonempty, ∀ y : Fin n,
    98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) y) →
    let c := aj sr tg (Eᶜ \ ac E C) y; let i := aM m (ac E C) c C hR
    dd m i c C ∧ dC m i c C ∧ #(bZ m i c C) < 3000000 * Lc ∧ #(cY m i c C) < 3000000 * Lc) ⊆
  (aq E sr tg).filter (fun C => bW E sr tg (ac E C) ∧ Q9 C) :=
  fun C N => by
   rcases mF N with ⟨hf, ⟨hmR, hc⟩, hP⟩; exact ae.2 ⟨hf, hmR, fun hR y B => ⟨hc hR y B, hP hR y B⟩⟩
 have ht : 0 < jY := ap (bT m) (a3 _)
 refine aa (aU.2 (cp _ _ _ _
  (fun _ hf h => ⟨hf, h.1.1, fun hR y B => ⟨h.1.2 hR y B, h.2 hR y B⟩⟩)))
  (e7 E sr tg V Q9 jY ht (fun R hR b5 y B k6 j hv j1 b1 => ?_))
 set t := #R; set I := Eᶜ \ R; set u := #I; set c := aj sr tg I y; set i0 := #c
 by_cases cQ : eg m j; swap
 · rw [show j1 = ∅ from eD.2 (fun C N => by
    rcases b1 C N with ⟨_, hQ, hRC, hidx⟩
    subst hRC; exact cQ (hidx ▸ (hQ b5 y B).1)),
    bx, bs]; positivity
 have hu : u = m - t := aO hR.1; have b8 : i0 ≤ u := ai (aB _ _)
 have hy : i0 ≤ m := aa b8 (hu ▸ bk m t); have hk : m < 500 * i0 := by
  obtain ⟨ab, _⟩ := eO V hR.2.2.1 hu B b8 hv cQ
   (q0 := if j.d = 0 then 0 else ceil (800000 * G)) (pS := 0) (pP := 0)
   rfl (dS _) (dS _)
  have : (m : ℝ) < 500 * (i0 : ℝ) := by linarith only [ab, o]
  exact_mod_cast this
 set Bg := ee m t i0; have M : 0 < Bg := by
  unfold Bg ee; have : 0 < m / 500 := by have := be V; omega
  positivity
 refine gI E sr tg V R hR.1 b5 y k6 j hv j1
  (fun C N => let ⟨hf, _, hRC, hi⟩ := b1 C N; ⟨hf, hRC, hi⟩)
  Bg Bg M.le M.le
  (fun i dp b6 SK kd => gp V hR.1 dp (bq.1 (b6 ▸ hv.1)) hk SK
    (fun C N => by
     rcases kd C N with ⟨J, hCK⟩; rcases b1 C J with ⟨hf, hQ, hRC, _⟩
     refine ⟨hf, hRC, ?_⟩; subst hRC; rw [← hCK]; exact (hQ b5 y B).2.1))
  (fun i dp b6 SK kd => ir V hR.1 dp (bq.1 (b6 ▸ hv.1)) hk SK
    (fun C N => by
     rcases kd C N with ⟨J, hCK⟩; rcases b1 C J with ⟨hf, hQ, hRC, _⟩
     refine ⟨hf, hRC, ?_⟩; subst hRC; rw [← hCK]; exact (hQ b5 y B).2.2.1))
  _ (by positivity)
  (fun i SL sQ IM pP F sF sU sN dp b6 hstL hstR hstLc hstRc hI pL hpre_eq iC kS hag fS fM => ?_)
 set q0 := if j.d = 0 then 0 else ceil (800000 * G); set pS := #(SL ∪ sQ); set l := i0 - pS - pP
 have kO : j.a ≤ pS := hstLc ▸ ai eJ; have kJ : j.b ≤ pS := hstRc ▸ ai fE
 have hS : pS ≤ j.a + j.b := hstLc ▸ hstRc ▸ aw SL sQ; have ka : pS ≤ i0 := ai (cy hstL hstR)
 have j4 : pP ≤ i0 - pS := by rw [hpre_eq, ← aO (cy hstL hstR)]; exact ai ag
 obtain ⟨ab, _, O, _, kc, _⟩ := eO V hR.2.2.1 hu B b8 hv cQ rfl hS pL
 have W : l ≤ m := aa (by omega : l ≤ u) (hu ▸ bk m t); rcases sN with ⟨Cr, hCr⟩
 have X : ∀ C ∈ sF, C ∈ aq E sr tg ∧ ac E C = R ∧ bg m R c b5 C = j ∧
  #(bZ m i c C) < 3000000 * Lc ∧ #(cY m i c C) < 3000000 * Lc ∧
  cr m c C = c \ (SL ∪ sQ) := fun C N => by
  rcases b1 _ (sU N) with ⟨hf, hQ, hRC, hi⟩; rcases kS C N with ⟨hK, hsL, hsR⟩
  have h0 : cr m c C = c \ (SL ∪ sQ) := by unfold cr; rw [hsL, hsR]
  refine ⟨hf, hRC, hi, ?_, ?_, h0⟩
  · subst hRC; rw [← hK]; exact (hQ b5 y B).2.2.2.1
  · subst hRC; rw [← hK]; exact (hQ b5 y B).2.2.2.2
 obtain ⟨jI, h6⟩ := e8 b5 b6 (X Cr hCr).2.2.1 (kS Cr hCr).1
 have jS : 0 < bI m t u i0 q0 j pS pP Bg Bg := fm M M jI h6
 have kt := gB V hR.2.2.1 hu B b8 hv cQ.1.1 rfl kO kJ hS ka pL j4 M M jI h6; have hg := jm V hy kc
 have j6 := es V hR.2.2.1 hy cQ.1.1 cQ.1.2 ab cQ.2.1
 have kH : log ((choose (j.k * i0) j.f : ℝ) * (↑(t + 2) : ℝ) ^ j.f) ≤ (11 / 100 : ℝ) * m * G := by
  rw [bm j.k i0]; exact es V hR.2.2.1 hy cQ.1.1 cQ.1.2 ab cQ.2.2.1
 have iZ : IM ⊆ c := aa hI ag; have iJ : IM ⊆ I := aa iZ (aB _ _)
 have fX : ∀ b4 ∈ sF, ∀ b3 ∈ sF,
  ∀ p ∈ (Eᶜ ×ˢ Eᶜ) \ (af IM ∪ (i ×ˢ R)), b4.compose p.1 p.2 = b3.compose p.1 p.2 :=
  fun b4 dQ b3 c6 => dz (hag b4 dQ b3 c6)
 have jZ : ∀ C ∈ sF, ∀ x ∈ c, ∀ z ∈ i, C.compose x z = Cr.compose x z :=
  fun C N x hx z hz => hag C N Cr hCr (x, z) (ad.2 (oL (ad.2 (oL (ad.2 (oL
    (ay.2 ⟨(mF hx).1, dp hz⟩)))))))
 have jQ : ∀ C ∈ sF, ∀ z ∈ i, ∀ w ∈ c, C.compose z w = Cr.compose z w :=
  fun C N z hz w hw => hag C N Cr hCr (z, w) (ad.2 (oL (ad.2 (oL (ad.2 (oR
    (ay.2 ⟨dp hz, (mF hw).1⟩)))))))
 have hU : ∀ C ∈ sF, ∀ x ∈ c, aA i C x = aA i Cr x := fun C N =>
  (fp (bq.1 (b6 ▸ hv.1)) (jZ C N) (jQ C N)).1
 have hL : ∀ C ∈ sF, ∀ w ∈ c, bu i C w = bu i Cr w := fun C N =>
  (fp (bq.1 (b6 ▸ hv.1)) (jZ C N) (jQ C N)).2
 set gL := aA i Cr; set gR := bu i Cr; let he := c \ (SL ∪ sQ)
 let eM (C : At n) := IM.filter
  (fun x => #(he.filter fun w => w ≠ x ∧ C.compose x w ≠ gL x) ≤ m / 2)
 let fB (C : At n) := IM.filter
  (fun w => #(he.filter fun x => x ≠ w ∧ C.compose x w ≠ gR w) ≤ m / 2)
 have e2 : ∀ (f : Fin n → Fin n → Op (Fin n)) (g : Fin n → Op (Fin n)) {x : Fin n}, x ∈ IM →
  #(he.filter fun w => w ≠ x ∧ f x w ≠ g x) ≤ m / 2 →
  9 * m / 20 ≤ #((IM.erase x).filter fun w => f x w = g x) := by
  intro f g x ll hle
  have hs : IM.erase x ⊆ (IM.erase x).filter (fun w => f x w = g x) ∪
   he.filter (fun w => w ≠ x ∧ f x w ≠ g x) := fun w hw => by
   by_cases kz : f x w = g x
   · exact ad.2 (oL (ae.2 ⟨hw, kz⟩))
   · exact ad.2 (oR (ae.2 ⟨hI (cj _ _ hw), (gf.1 hw).1, kz⟩))
  have c1 := aa (ai hs) (aw _ _); rw [fH ll, iC] at c1; have kw : 96 * m ≤ 100 * l := by
   have : (96 : ℝ) * m ≤ 100 * (l : ℝ) := by linarith only [O, o]
   exact_mod_cast this
  have h1 := be V
  have c2 : l - 1 ≤ #((IM.erase x).filter fun w => f x w = g x) + m / 2 := aa c1 (dK hle _)
  omega
 let jK := sF.filter (fun C => 30 ≤ #(eM C)); let hZ := sF.filter fun C => 30 ≤ #(fB C)
 let ho := sF.filter fun C => #(eM C) < 30 ∧ #(fB C) < 30
 set T : ℝ := exp (((l * (l - 1) : ℕ) : ℝ) * log j.k + 26 * (j.d : ℝ) * m + 4 * (m : ℝ))
 have j7 : exp (((#IM * (#IM - 1) : ℕ) : ℝ) * log ↑(j.k + 3) + m * log 2 +
  26 * (j.d : ℝ) * m - (4 / 5 : ℝ) * (13 : ℝ) * m * G) ≤ T :=
  cG.2 (by
   rw [iC]
   have h3 := gP V (by calc l * (l - 1) ≤ m * m := cA W (aa (bk _ _) W)
     _ = m ^ 2 := (sq m).symm) cQ.1.1
   have lg : log 2 ≤ 1 := by linarith only [bf.2]
   have hd := cQ.2.2.2.1; have kK : (j.d : ℝ) ≤ 100 := by exact_mod_cast hd.le
   nlinarith only [h3, lg, kK, o, dP])
 have k3 : (#jK : ℝ) ≤ T := aa (fT V 30 (9 * m / 20) 13 (by omega) (by omega)
   (by have := be V; omega) hR.1 dp b6 hv.2.1 ⟨fb _, by simp⟩
   iJ iZ hR.2.2.1 cQ.1 (iC ▸ O) (iC ▸ W) F fS gL false jK
   (fun C N => let ⟨J, jL⟩ := mF N; ⟨(X C J).1, (X C J).2.1, fM C J, aa jL (ai (fun x hx =>
     ae.2 ⟨(mF hx).1, by
      simpa only [Finset.image_empty, Finset.empty_union, a4, Bool.false_eq_true, if_false,
        if_true] using
       e2 C.compose gL (mF hx).1 (mF hx).2⟩))⟩)
   (fun b4 dQ b3 c6 => fX b4 (mF dQ).1 b3 (mF c6).1)) j7
 have kX : (#hZ : ℝ) ≤ T := aa (fT V 30 (9 * m / 20) 13 (by omega) (by omega)
   (by have := be V; omega) hR.1 dp b6 hv.2.1 ⟨fb _, by simp⟩
   iJ iZ hR.2.2.1 cQ.1 (iC ▸ O) (iC ▸ W) F fS gR true hZ
   (fun C N => let ⟨J, jL⟩ := mF N; ⟨(X C J).1, (X C J).2.1, fM C J, aa jL (ai (fun x hx =>
     ae.2 ⟨(mF hx).1, by
      simpa only [Finset.image_empty, Finset.empty_union, a4, Bool.false_eq_true, if_false,
        if_true] using
       e2 (fun a b => C.compose b a) gR (mF hx).1 (mF hx).2⟩))⟩)
   (fun b4 dQ b3 c6 => fX b4 (mF dQ).1 b3 (mF c6).1)) j7
 have kL : (#ho : ℝ) ≤ T := by
  let j5 := IM.filter fun x => j.k < 4 * #(i.filter fun z => Cr.compose x z ≠ gL x)
  let j8 := IM.filter fun w => j.k < 4 * #(i.filter fun z => Cr.compose z w ≠ gR w)
  have c4 : G ≤ (Lc : ℝ) ∧ (Lc : ℝ) ≤ G + 1 := ⟨dG G, (cx (by linarith only [dP])).le⟩
  have jN : #j5 ≤ Lc := ic V iZ _
   (by
    rw [← (X Cr hCr).2.2.1]; dsimp only [bg]; rw [(kS Cr hCr).1]
    simp only [cK, gL, c9, d7]) cQ.1.1 cQ.2.1
  have h5 : #j8 ≤ Lc := ic V iZ _
   (by
    rw [← (X Cr hCr).2.2.1]; dsimp only [bg]; rw [(kS Cr hCr).1]
    simp only [dF, gR, c9, d7]; exact et)
   cQ.1.1 cQ.2.2.1
  let Mc := 3000000 * Lc; let h8 := IM.powerset.filter fun A => #A ≤ 30
  let jJ := IM.powerset.filter (fun A => #A ≤ Mc); let fx := (h8 ×ˢ h8) ×ˢ (jJ ×ˢ jJ)
  set fQ : ℝ := (2 : ℝ) ^ m * exp (26 * (j.d : ℝ) * m) * (exp (m : ℝ) * j.k ^ (l * (l - 1)))
  have kA : ∀ C ∈ ho, ((eM C, fB C), (bZ m i c C ∩ IM, cY m i c C ∩ IM)) ∈ fx := fun C N => by
    rcases mF N with ⟨J, hlL, hlR⟩
    refine ay.2 ⟨ay.2 ⟨ae.2 ⟨a6.2 (aB _ _), hlL.le⟩, ae.2 ⟨a6.2 (aB _ _), hlR.le⟩⟩, ay.2
     ⟨ae.2 ⟨a6.2 dk, aa (ai e5) (X C J).2.2.2.1.le⟩, ae.2 ⟨a6.2 dk,
       aa (ai e5) (X C J).2.2.2.2.1.le⟩⟩⟩
  have h1 := cu ho fx (fun C => ((eM C, fB C), (bZ m i c C ∩ IM, cY m i c C ∩ IM)))
   fQ (by positivity) kA
   (fun q hq => by
    rcases mP hq with ⟨hq1, hq2⟩; rcases mP hq1 with ⟨hXL, hWL⟩; rcases mP hq2 with ⟨hYC, hZC⟩
    let SQ := ho.filter fun C => ((eM C, fB C), (bZ m i c C ∩ IM, cY m i c C ∩ IM)) = q
    let K := (j5 ∪ q.1.1) ∪ q.2.2; let L := (j8 ∪ q.1.2) ∪ q.2.1
    let v := (af IM).filter (fun p => p.1 ∈ K ∨ p.2 ∈ L); let d1 := af IM \ v
    have hM : #v ≤ 7000000 * Lc * m := by
     have hs : v ⊆ K ×ˢ IM ∪ IM ×ˢ L := fun p hp => by
      rcases mF hp with ⟨hp0, b7 | d2⟩
      · exact ad.2 (oL (ay.2 ⟨b7, (mP (mF hp0).1).2⟩))
      · exact ad.2 (oR (ay.2 ⟨(mP (mF hp0).1).1, d2⟩))
     have cR : #K ≤ Lc + 30 + Mc := aa (aw _ _) (dE (aa (aw _ _) (dE jN (mF hXL).2)) (mF hZC).2)
     have cC : #L ≤ Lc + 30 + Mc := aa (aw _ _) (dE (aa (aw _ _) (dE h5 (mF hWL).2)) (mF hYC).2)
     have kU : 30 ≤ Lc := by exact_mod_cast (show (30 : ℝ) ≤ Lc by linarith only [c4.1, dP])
     have h7 : #K + #L ≤ 7000000 * Lc := by omega
     calc #v ≤ #(K ×ˢ IM ∪ IM ×ˢ L) := ai hs
      _ ≤ #K * l + l * #L := by simpa [Finset.card_product, iC] using aw (K ×ˢ IM) (IM ×ˢ L)
      _ = (#K + #L) * l := by ring
      _ ≤ 7000000 * Lc * m := cA h7 W
    have dq : v ⊆ af IM := aB _ _; have hW := dZ V
    have jU : G ^ 2 ≤ G ^ 7 := dA (by linarith only [dP]) (by omega)
    have jR : (m : ℝ) ^ 2 / 5 ≤ (#d1 : ℝ) := by
     rw [aO dq, a7 (ai dq), cl, iC, aW]; have k9 : (95 / 100 : ℝ) * m ≤ ↑(l - 1) := by
      have b7 : 1 ≤ l := by exact_mod_cast (show (1 : ℝ) ≤ l by linarith only [O, h2])
      rw [a7 b7, dr]; linarith only [O, h2]
     have kD := av O k9 (al (by norm_num) o.le) (ah l); have kY : (#v : ℝ) ≤ m ^ 2 / 100 := by
      have b7 : (#v : ℝ) ≤ 7000000 * (Lc : ℝ) * m := by exact_mod_cast hM
      have d2 : 7000000 * (Lc : ℝ) ≤ (m : ℝ) / 100 := by nlinarith only [hW, jU, c4.2, dP]
      exact aa b7 (by have := am d2 o.le; linarith only [this])
     nlinarith only [kD, kY]
    have kg := fF hR.1 dp iJ SQ
     (fun C N => by
      have J := (mF (mF N).1).1
      exact ⟨(X C J).1, (X C J).2.1⟩)
     (fun b4 dQ b3 c6 => fX b4 (mF (mF dQ).1).1 b3 (mF (mF c6).1).1)
     (fun U => (∏ p ∈ d1, ((#(F p \ U) + 0 : ℕ) : ℝ)) * (↑(j.k + 2) : ℝ) ^ #v)
     (fun _ => al (ck (fun _ _ => ah _)) (bz (ah _) _))
     (fun U _ ks _ => by
      let SU := SQ.filter
       (fun C => i.filter (fun z => ¬ ∃ p ∈ af IM, C.compose p.1 p.2 = some z) = U)
      let ku := SU.filter fun C => ∀ p ∈ U ×ˢ R, C.compose p.1 p.2 = ks.compose p.1 p.2
      let Y (p : Fin n × Fin n) : Fs (Op (Fin n)) :=
       if p ∈ v then (F p \ U).image some ∪ {some p.1, some p.2}
       else (F p \ U).image some
      have k0 := d4 ku (af IM) (fun C p => C.compose p.1 p.2) Y
       (fun C N p hp => by
        rcases mF (mF N).1 with ⟨hCQ, hUC⟩; rcases mF hCQ with ⟨hC3, hCq⟩; have J := (mF hC3).1
        rcases X C J with ⟨hCf, hCR, _, _, _, h0⟩; rcases mF hp with ⟨hpp, hne'⟩
        rcases mP hpp with ⟨hp1, hp2⟩; have jO : p.1 ∈ cr m c C := h0.symm ▸ hI hp1
        have jX : p.2 ∈ cr m c C := h0.symm ▸ hI hp2; have hN := it V hR.2.2.1 ab hCf hCR jO jX
        have ky := cU hCf hCR (iZ hp1) (iZ hp2) (fM C J p hp)
        have ih : ∀ z ∈ F p, C.compose p.1 p.2 = some z → z ∈ F p \ U :=
         fun z jM hA => az.2 ⟨jM, fun kr => by
          rw [← hUC] at kr
          exact (mF kr).2 ⟨p, hp, hA⟩⟩
        dsimp only [Y]; split_ifs with kC
        · rcases mU ky with hF | hT
          · rcases aN.1 hF with ⟨z, jM, hA⟩; exact ad.2 (oL (aN.2 ⟨z, ih z jM hA.symm, hA⟩))
          · simp only [bj, bc, a4] at hT; rcases hT with b7 | d2 | h3'
            · exact ad.2 (oR (bc.2 (oL b7)))
            · exact ad.2 (oR (bc.2 (oR (a4.2 d2))))
            · exact (hN h3').elim
        · have hB : p.1 ∉ K := fun h => kC (ae.2 ⟨hp, oL h⟩)
          have hD : p.2 ∉ L := fun h => kC (ae.2 ⟨hp, oR h⟩); rcases mU ky with hF | hT
          · rcases aN.1 hF with ⟨z, jM, hA⟩; exact aN.2 ⟨z, ih z jM hA.symm, hA⟩
          · exfalso; simp only [bj, bc, a4] at hT; rcases hT with b7 | d2 | h3'
            · have h4 : 4 * #(i.filter (fun z => C.compose p.1 z ≠
               aA i C p.1)) ≤ #i := by
               have hE : #(i.filter fun z => C.compose p.1 z ≠ aA i C p.1) =
                #(i.filter fun z => Cr.compose p.1 z ≠ gL p.1) :=
                aJ Finset.card (c8 (fun z hz => by
                 rw [jZ C J p.1 (iZ hp1) z hz, hU C J p.1 (iZ hp1)]))
               rw [hE, b6]; exact cX (fun ke => hB (ad.2 (oL (ad.2 (oL (ae.2 ⟨hp1, ke⟩))))))
              have j3 : m / 2 < #((cr m c C).filter
               (fun w => w ≠ p.1 ∧ C.compose p.1 w ≠ aA i C p.1)) := by
               rw [h0, hU C J p.1 (iZ hp1)]
               exact a8 (fun hle => hB (ad.2 (oL
                (ad.2 (oR (by
                 rw [← (Prod.mk.inj (Prod.mk.inj hCq).1).1]
                 exact ae.2 ⟨hp1, hle⟩))))))
              exact hD (ad.2 (oR (by
               rw [← (Prod.mk.inj (Prod.mk.inj hCq).2).1]
               exact cF.2 ⟨ae.2 ⟨jX, p.1, jO, hne', h4, j3, b7⟩, hp2⟩)))
            · have h4 : 4 * #(i.filter (fun z => (aZ C).compose p.2 z ≠
               aA i (aZ C) p.2)) ≤ #i := by
               have hE : #(i.filter fun z => C.compose z p.2 ≠ bu i C p.2) =
                #(i.filter fun z => Cr.compose z p.2 ≠ gR p.2) :=
                aJ Finset.card (c8 (fun z hz => by
                 rw [jQ C J z hz p.2 (iZ hp2), hL C J p.2 (iZ hp2)]))
               change 4 * #(i.filter fun z => C.compose z p.2 ≠ bu i C p.2) ≤ #i; rw [hE, b6]
               exact cX (fun ke => hD (ad.2 (oL (ad.2 (oL (ae.2 ⟨hp2, ke⟩))))))
              have j3 : m / 2 < #((cr m c (aZ C)).filter (fun w => w ≠ p.2 ∧ (aZ C).compose p.2 w ≠
                aA i (aZ C) p.2)) := by
               rw [g9, h0]
               change m / 2 < #(he.filter fun w => w ≠ p.2 ∧ C.compose w p.2 ≠ bu i C p.2)
               rw [hL C J p.2 (iZ hp2)]
               exact a8 (fun hle => hD (ad.2 (oL
                (ad.2 (oR (by
                 rw [← (Prod.mk.inj (Prod.mk.inj hCq).1).2]
                 exact ae.2 ⟨hp2, hle⟩))))))
              exact hB (ad.2 (oR (by
               rw [← (Prod.mk.inj (Prod.mk.inj hCq).2).2]
               refine cF.2 ⟨ae.2 ?_, hp1⟩
               rw [g9] at j3 ⊢
               exact ⟨jO, p.2, jX, hne'.symm, h4, j3, d2⟩)))
            · exact hN h3')
       (fun Ca ha Cb hb li => by
        rcases mF ha with ⟨haU, haR⟩; rcases mF hb with ⟨hbU, hbR⟩; rcases mF haU with ⟨haQ, hau⟩
        have kb := (mF (mF haQ).1).1; have kl := (mF (mF (mF hbU).1).1).1
        exact fC dp iJ (X Ca kb).1 (X Cb kl).1 (X Ca kb).2.1 hau (fX Ca kb Cb kl)
         (fun p hp => (haR p hp).trans (hbR p hp).symm) li)
      calc (#ku : ℝ) ≤ ∏ p ∈ af IM, (#(Y p) : ℝ) := by
            exact_mod_cast k0
       _ = (∏ p ∈ d1, (#(Y p) : ℝ)) * (∏ p ∈ v, (#(Y p) : ℝ)) := (fi dq).symm
       _ ≤ (∏ p ∈ d1, ((#(F p \ U) + 0 : ℕ) : ℝ)) *
         (↑(j.k + 2) : ℝ) ^ #v := by
         refine av ?_ ?_ (ck (fun _ _ => ah _))
          (ck (fun _ _ => ah _))
         · exact eh (fun _ _ => ah _) (fun p hp => by
            dsimp only [Y]; rw [bX (mS hp).2, bi _ (bn _), add_zero])
         · exact aa (eh (fun _ _ => ah _) (fun p hp => by
            dsimp only [Y]; rw [cn hp]; have c1 := aw ((F p \ U).image some) {some p.1, some p.2}
            rw [bi _ (bn _)] at c1; have c2 := aa (ai (ag : F p \ U ⊆ F p)) (fS p (dq hp)).2
            have c3 := bP (some p.1) ({some p.2} : Fs _)
            rw [cO] at c3
            exact ca (aa c1 (dE c2 c3))))
            (cs (bF _)))
    have kI := g7 V dp b6 hv.2.1 hR.2.2.1 cQ.1.2 d1 jR F (fun p hp => fS p (mS hp).1) 0 (dS 3)
     ((↑(j.k + 2) : ℝ) ^ #v) (by positivity)
    refine aa kg (aa kI (ak ?_ (by positivity)))
    have hX : (0 : ℝ) < j.k := a2.2 hv.1
    have kT : (↑(j.k + 2) : ℝ) ^ #v ≤ exp (m : ℝ) * j.k ^ #v := by
     have h1 : (↑(j.k + 2) : ℝ) ≤ exp (2 / (j.k : ℝ)) * (j.k : ℝ) := by
      have := am (cI (2 / (j.k : ℝ))) hX.le
      have hE : (2 / (j.k : ℝ) + 1) * (j.k : ℝ) = ↑(j.k + 2) := by push_cast; field_simp; ring
      rwa [hE] at this
     calc (↑(j.k + 2) : ℝ) ^ #v
          ≤ (exp (2 / (j.k : ℝ)) * (j.k : ℝ)) ^ #v := bo (by positivity) h1 _
      _ = exp ((#v : ℝ) * (2 / (j.k : ℝ))) * (j.k : ℝ) ^ #v := by rw [cN, ← bO]
      _ ≤ exp (m : ℝ) * j.k ^ #v :=
        am (cG.2 (by
         rw [← eb, aI hX]
         calc (#v : ℝ) * 2 ≤ (7000000 * (Lc : ℝ) * m) * 2 :=
               am (by exact_mod_cast hM) (by norm_num)
          _ = (m : ℝ) * (35000000 * (Lc : ℝ) / G) * ((2 / 5 : ℝ) * m / G) *
            (G / (m : ℝ)) * G := by field_simp; ring
          _ ≤ (m : ℝ) * j.k := by
            have lc : 35000000 * (Lc : ℝ) * G ≤ m := by nlinarith only [hW, jU, c4.2, dP]
            have kn : 14000000 * (Lc : ℝ) ≤ (2 / 5 : ℝ) * m / G :=
             (aK (ar V)).2 (by linarith only [lc])
            calc (m : ℝ) * (35000000 * (Lc : ℝ) / G) * ((2 / 5 : ℝ) * m / G) *
                  (G / (m : ℝ)) * G
                 = (m : ℝ) * (14000000 * (Lc : ℝ)) := by field_simp; ring
             _ ≤ (m : ℝ) * ((2 / 5 : ℝ) * m / G) := ak kn o.le
             _ ≤ (m : ℝ) * j.k :=
               ak cQ.1.1 o.le))
         (by positivity)
    simp only [add_zero]
    calc (j.k : ℝ) ^ #d1 * (↑(j.k + 2) : ℝ) ^ #v
         ≤ (j.k : ℝ) ^ #d1 * (exp (m : ℝ) * j.k ^ #v) := ak kT (by positivity)
     _ = exp (m : ℝ) * j.k ^ (l * (l - 1)) := by
       rw [fn, ← cZ, dj dq, cl, iC])
  have kR : (#fx : ℝ) ≤ exp (m : ℝ) := by
   have hmp : 0 < m := bC (by norm_num) (be V); have jL := gS IM 30 m hmp (iC ▸ W)
   have lh := gS IM Mc m hmp (iC ▸ W)
   have k1 : (#fx : ℝ) = (#h8 : ℝ) * #h8 * ((#jJ : ℝ) * #jJ) := by simp only [fx, aP, aW]
   have jG : (#h8 : ℝ) ≤ exp (35 * G) := aa jL (by
    rw [← cJ (ap (aE _) (ao o _)) (a3 _), ax (aE _).ne' (ao o _).ne', aD, bv]
    have k8 : log 31 ≤ 31 := by linarith [bR (by norm_num : (0 : ℝ) < 31)]
    norm_num1; change log 31 + 30 * G ≤ 35 * G; linarith only [k8, dP])
   have jW : (#jJ : ℝ) ≤ exp ((↑(Mc + 1) : ℝ) * G) := aa lh (by
    rw [← cJ (ap (aE _) (ao o _)) (a3 _), ax (aE _).ne' (ao o _).ne', aD, bv]
    have jH : (↑(Mc + 1) : ℝ) ≤ 4000000 * G := by
     rw [ds, dr]; dsimp only [Mc]; rw [aW, bM]; linarith only [c4.2, dP]
    have kW : log ↑(Mc + 1) ≤ G := aH (aE Mc) (by linarith only [jH, bY V])
    have hE : (↑(Mc + 1) : ℝ) * G = (Mc : ℝ) * G + G := by rw [ds, dr, add_mul, one_mul]
    change log ↑(Mc + 1) + (Mc : ℝ) * G ≤ (↑(Mc + 1) : ℝ) * G
    linarith only [kW, hE])
   have j9 : (#fx : ℝ) ≤ exp (70 * G + 2 * (↑(Mc + 1) : ℝ) * G) := by
    rw [k1]
    refine aa (av (av jG jG (ah _) (cm _)) (av jW jW (ah _) (cm _)) (al (ah _) (ah _))
     (al (cm _) (cm _))) (cs ?_)
    rw [← ct, ← ct, ← ct]; congr 1; ring
   refine aa j9 (cG.2 ?_)
   have hW := dZ V; have kM : G ^ 2 ≤ G ^ 7 := dA (by linarith only [dP]) (by omega)
   have jH : (↑(Mc + 1) : ℝ) ≤ 4000000 * G := by
    rw [ds, dr]; dsimp only [Mc]; rw [aW, bM]; linarith only [c4.2, dP]
   have kq : (↑(Mc + 1) : ℝ) * G ≤ (4 / 100 : ℝ) * m := by
    have := am jH (ar V).le; have la : G * G = G ^ 2 := (sq G).symm
    linarith only [this, la, hW, kM]
   linarith only [kq, bY V]
  have kk : 0 ≤ fQ := al (al (bz (by norm_num) m) (cm _)) (al (cm _) (bz (ah _) _))
  refine aa h1 (aa (am kR kk) ?_)
  dsimp only [fQ, T]; have kV : (2 : ℝ) ^ m ≤ exp (m : ℝ) := by
   rw [← cJ (ao (by norm_num) m) (a3 _), aD, bv]; have := ak bf.2.le o.le; linarith only [this]
  have k7 : (j.k : ℝ) ^ (l * (l - 1)) = exp (((l * (l - 1) : ℕ) : ℝ) * log j.k) := by
   rw [bm, bO, exp_log (a2.2 hv.1)]
  refine aa (ak (am (am kV (cm _)) (al (cm _) (bz (ah _) _))) (cm _)) ?_
  rw [k7, ← ct, ← ct, ← ct, ← ct]; exact cG.2 (by linarith only [o])
 have j0 : (#sF : ℝ) ≤ 3 * T := by
  have hs : sF ⊆ jK ∪ (hZ ∪ ho) := fun C N => by
   by_cases b7 : 30 ≤ #(eM C)
   · exact ad.2 (oL (ae.2 ⟨N, b7⟩))
   · by_cases d2 : 30 ≤ #(fB C)
     · exact ad.2 (oR (ad.2 (oL (ae.2 ⟨N, d2⟩))))
     · exact ad.2 (oR (ad.2 (oR (ae.2 ⟨N, a8 b7, a8 d2⟩))))
  have hc : (#sF : ℝ) ≤ #jK + #hZ + (#ho : ℝ) := by
   have c1 := aa (ai hs) (aw _ _); have c2 := aw hZ ho
   exact_mod_cast (by omega : #sF ≤ #jK + #hZ + #ho)
  linarith only [hc, k3, kX, kL]
 have c5 : (0 : ℝ) < #sF := a2.2 (bq.2 ⟨Cr, hCr⟩)
 have jV : log #sF ≤ ((l * (l - 1) : ℕ) : ℝ) * log j.k + 26 * (j.d : ℝ) * m + 5 * (m : ℝ) := by
  have hl := aH c5 j0; rw [ax (by norm_num) (dt _), bv] at hl; have h3 : log 3 ≤ (m : ℝ) := by
   linarith [bR (by norm_num : (0 : ℝ) < 3), h2]
  linarith only [hl, h3]
 have hG : log (bI m t u i0 q0 j pS pP Bg Bg) + log (#sF * exp (-(3 / 10) * m * G)) + 2 * (m : ℝ) ≤
  log (au m : ℝ) := by
  have jT : 0 ≤ (m : ℝ) * G := al o.le (ar V).le
  change log (bI m t u i0 q0 j pS pP Bg Bg) + ((l * (l - 1) : ℕ) : ℝ) * log j.k ≤
   log (au m : ℝ) + log Bg + log Bg + log ((choose (i0 * j.k) j.e : ℝ) * (↑(t + 2) : ℝ) ^ j.e) +
    log ((choose (j.k * i0) j.f : ℝ) * (↑(t + 2) : ℝ) ^ j.f) -
    (1 / 7 : ℝ) * j.d * m * G -
    (1 / 10 ^ 12 : ℝ) * ↑(j.a + j.b) * (m : ℝ) * G + 5 * (m : ℝ) at kt
  change log Bg ≤ (3 / 1000 : ℝ) * m * G at hg
  change log ((choose (i0 * j.k) j.e : ℝ) * (↑(t + 2) : ℝ) ^ j.e) ≤ (11 / 100 : ℝ) * m * G at j6
  rw [ax c5.ne' (dt _), bv]; have kE : (j.d : ℝ) ≤ 100 := by exact_mod_cast cQ.2.2.2.1.le
  have kP : 26 * (j.d : ℝ) * m + 12 * (m : ℝ) ≤ (1 / 100 : ℝ) * m * G := by
   nlinarith only [kE, o, dP]
  have lb : 0 ≤ (1 / 7 : ℝ) * j.d * m * G := by
   rw [bd (_ * _)]; exact al (al (by norm_num) (ah _)) jT
  have km : 0 ≤ (1 / 10 ^ 12 : ℝ) * ↑(j.a + j.b) * (m : ℝ) * G := by
   rw [bd (_ * _)]; exact al (al (by norm_num) (ah _)) jT
  linarith only [kt, hg, j6, kH, jV, kP, lb, km, jT]
 have k2 := d5 V jS (ap c5 (a3 _)) hG; have ko := am k2 (a3 ((3 / 10) * m * G)).le
 have kp : bI m t u i0 q0 j pS pP Bg Bg * (#sF * exp (-(3 / 10) * m * G)) *
  exp ((3 / 10) * m * G) =
  bI m t u i0 q0 j pS pP Bg Bg * (#sF : ℝ) := by
  rw [bd, bd (#sF : ℝ), ← ct]; have : -(3 / 10 : ℝ) * m * G + (3 / 10 : ℝ) * m * G = 0 := by ring
  rw [this, exp_zero, mul_one]
 rw [kp, div_mul_eq_mul_div] at ko; exact ko
private lemma iy {n : ℕ} (E : Fs (Fin n))
 (sr tg : Fin n → Fin n) (M : aG Eᶜ.card) :
 (#(aq E sr tg) : ℝ) ≤ (au Eᶜ.card : ℝ) * exp ((2 / 5) * (Eᶜ.card : ℝ) * log (Eᶜ.card : ℝ)) := by
 classical
 set m := Eᶜ.card; set J := log m; set W := ceil J; have cR : (10 ^ 8 : ℝ) ≤ J := aT M
 have c5 : (0 : ℝ) < m := aV m M; let T := aq E sr tg
 let L := T.filter fun C => (13 : ℝ) * m / J < (#(ac E C) : ℝ)
 let K := T.filter (fun C =>
  let R := ac E C; let I := Eᶜ \ R
  (#R : ℝ) ≤ 13 * (m : ℝ) / J ∧ ((#R : ℝ) < (m : ℝ) / (100 * J) ∨
   100 * #((I ×ˢ I).filter fun p => tg p.1 = sr p.2) ≤ 99 * #I ^ 2))
 let F := T.filter (fun C => bW E sr tg (ac E C) ∧ ∀ O : (ac E C).Nonempty, ∀ j : Fin n,
   98 * #(Eᶜ \ ac E C) < 100 * #(aj sr tg (Eᶜ \ ac E C) j) →
   ¬ b9 m #(aM m (ac E C) (aj sr tg (Eᶜ \ ac E C) j) C O))
 let B := T.filter (fun C => bW E sr tg (ac E C) ∧ ∀ O : (ac E C).Nonempty, ∀ j : Fin n,
   let c := aj sr tg (Eᶜ \ ac E C) j
   98 * #(Eᶜ \ ac E C) < 100 * #c →
   let o := bg m (ac E C) c O C
   b9 m o.k ∧ (o.e : ℝ) ≤ (m : ℝ) / 20 ∧ (o.f : ℝ) ≤ (m : ℝ) / 20 ∧
    (100 ≤ o.d ∨ 10 ^ 14 ≤ o.a + o.b))
 let y := T.filter (fun C => bW E sr tg (ac E C) ∧ ∀ O : (ac E C).Nonempty, ∀ j : Fin n,
   let c := aj sr tg (Eᶜ \ ac E C) j
   98 * #(Eᶜ \ ac E C) < 100 * #c →
   let o := bg m (ac E C) c O C
   b9 m o.k ∧ ((m : ℝ) / 20 < (o.e : ℝ) ∨ (m : ℝ) / 20 < (o.f : ℝ)))
 let x := T.filter (fun C => cd E sr tg C ∧ ∀ O : (ac E C).Nonempty, ∀ j : Fin n,
   let c := aj sr tg (Eᶜ \ ac E C) j
   98 * #(Eᶜ \ ac E C) < 100 * #c →
   let l := aM m (ac E C) c C O
   ¬ dd m l c C ∨ ¬ dC m l c C)
 let v := T.filter (fun C => cd E sr tg C ∧ ∀ O : (ac E C).Nonempty, ∀ j : Fin n,
   let c := aj sr tg (Eᶜ \ ac E C) j
   98 * #(Eᶜ \ ac E C) < 100 * #c →
   let l := aM m (ac E C) c C O
   3000000 * W ≤ #(bZ m l c C) ∨ 3000000 * W ≤ #(cY m l c C))
 let w := T.filter (fun C => cd E sr tg C ∧ ∀ O : (ac E C).Nonempty, ∀ j : Fin n,
   let c := aj sr tg (Eᶜ \ ac E C) j
   98 * #(Eᶜ \ ac E C) < 100 * #c →
   let l := aM m (ac E C) c C O
   dd m l c C ∧ dC m l c C ∧ #(bZ m l c C) < 3000000 * W ∧ #(cY m l c C) < 3000000 * W)
 have X : T ⊆ L ∪ (K ∪ (F ∪ (B ∪ (y ∪ (x ∪ (v ∪ w)))))) := fun C U => by
  simp only [ad]
  by_cases h1 : (13 : ℝ) * m / J < (#(ac E C) : ℝ)
  · exact oL (ae.2 ⟨U, h1⟩)
  right; by_cases h2 : (#(ac E C) : ℝ) < (m : ℝ) / (100 * J) ∨
   100 * #(((Eᶜ \ ac E C) ×ˢ (Eᶜ \ ac E C)).filter
    (fun p => tg p.1 = sr p.2)) ≤ 99 * #(Eᶜ \ ac E C) ^ 2
  · exact oL (ae.2 ⟨U, cX h1, h2⟩)
  right
  have G : bW E sr tg (ac E C) := ⟨eU E C, cX (fun h => h2 (oL h)), cX h1, a8 (fun h => h2 (oR h))⟩
  obtain ⟨V, _, j, q, _⟩ := fr M G; set c := aj sr tg (Eᶜ \ ac E C) j; set l := aM m (ac E C) c C V
  set o := bg m (ac E C) c V C; by_cases h3 : ¬ b9 m #l
  · refine oL (ae.2 ⟨U, G, fun N z i => ?_⟩)
    cases de q i; exact h3
  right; have Y : b9 m o.k := da.1 h3
  by_cases h5 : (m : ℝ) / 20 < (o.e : ℝ) ∨ (m : ℝ) / 20 < (o.f : ℝ)
  · refine oR (oL (ae.2 ⟨U, G, fun N z i => ?_⟩))
    cases de q i; exact ⟨Y, h5⟩
  have c4 : (o.e : ℝ) ≤ (m : ℝ) / 20 := cX (fun h => h5 (oL h))
  have ab : (o.f : ℝ) ≤ (m : ℝ) / 20 := cX (fun h => h5 (oR h))
  by_cases h4 : 100 ≤ o.d ∨ 10 ^ 14 ≤ o.a + o.b
  · refine oL (ae.2 ⟨U, G, fun N z i => ?_⟩)
    cases de q i; exact ⟨Y, c4, ab, h4⟩
  right; right
  have cQ : cd E sr tg C := ⟨G, fun N z i => by
   cases de q i
   exact ⟨Y, c4, ab, a8 (fun h => h4 (oL h)), a8 (fun h => h4 (oR h))⟩⟩
  by_cases h6 : ¬ dd m l c C ∨ ¬ dC m l c C
  · refine oL (ae.2 ⟨U, cQ, fun N z i => ?_⟩)
    cases de q i; exact h6
  right; by_cases h7 : 3000000 * W ≤ #(bZ m l c C) ∨ 3000000 * W ≤ #(cY m l c C)
  · refine oL (ae.2 ⟨U, cQ, fun N z i => ?_⟩)
    cases de q i; exact h7
  refine oR (ae.2 ⟨U, cQ, fun N z i => ?_⟩)
  cases de q i
  exact ⟨da.1 (fun h => h6 (oL h)), da.1 (fun h => h6 (oR h)),
   a8 (fun h => h7 (oL h)), a8 (fun h => h7 (oR h))⟩
 have c3 : (#T : ℝ) ≤ #L + #K + (#F : ℝ) + #B + (#y : ℝ) + #x + (#v : ℝ) + #w := by
  have u0 := ai X; have u1 := aw L (K ∪ (F ∪ (B ∪ (y ∪ (x ∪ (v ∪ w))))))
  have u2 := aw K (F ∪ (B ∪ (y ∪ (x ∪ (v ∪ w))))); have u3 := aw F (B ∪ (y ∪ (x ∪ (v ∪ w))))
  have u4 := aw B (y ∪ (x ∪ (v ∪ w))); have u5 := aw y (x ∪ (v ∪ w)); have u6 := aw x (v ∪ w)
  have u7 := aw v w; exact_mod_cast (by omega : #T ≤ #L + #K + #F + #B + #y + #x + #v + #w)
 have b1 : (#L : ℝ) ≤ (au m : ℝ) := i1 E sr tg M; have b2 : (#K : ℝ) ≤ (au m : ℝ) := ix E sr tg M
 have b3 : (#F : ℝ) ≤ (au m : ℝ) := jC E sr tg M
 have b4 : (#B : ℝ) ≤ (au m : ℝ) := aa (aU.2
  (cp _ _ _ _ (fun _ hf ⟨dP, hP⟩ => ⟨hf, dP, fun O j q =>
   let ⟨Y, h1, h2, h3⟩ := hP O j q; ⟨Y, oR ⟨h1, h2, h3⟩⟩⟩)))
  (ga E sr tg M)
 have b5 : (#y : ℝ) ≤ 2 * (au m : ℝ) := jD E sr tg M
 have b6 : (#x : ℝ) ≤ 2 * (au m : ℝ) := jB E sr tg M
 have b7 : (#v : ℝ) ≤ 2 * (au m : ℝ) := jn E sr tg M
 have b8 : (#w : ℝ) ≤ (au m : ℝ) * exp ((3 / 10) * m * J) := jo E sr tg M
 have eM : 10 ≤ exp ((3 / 10) * m * J) :=
  aa (by norm_num : 10 ≤ (3 / 10 : ℝ) * (10 ^ 24 : ℝ) * (10 ^ 8 : ℝ) + 1)
   (aa (by have := cM M; nlinarith only [this, cR]) (cI ((3 / 10) * m * J)))
 have d2 : 2 ≤ exp ((1 / 10) * m * J) :=
  aa (by have := cM M; nlinarith only [this, cR]) (cI ((1 / 10) * m * J))
 have c1 : (10 + exp ((3 / 10) * m * J)) ≤
  exp ((2 / 5) * m * J) := by
  calc 10 + exp ((3 / 10) * m * J)
       ≤ 2 * exp ((3 / 10) * m * J) := by linarith only [eM]
   _ ≤ exp ((1 / 10) * m * J) * exp ((3 / 10) * m * J) := am d2 (cm _)
   _ = exp ((2 / 5) * m * J) := by rw [← ct]; ring_nf
 have aS : (#T : ℝ) ≤ (au m : ℝ) * (10 + exp ((3 / 10) * m * J)) := by
  linarith only [c3, b1, b2, b3, b4, b5, b6, b7, b8]
 exact aa aS (ak c1 (bT m).le)
/-! ## Section 7: Multi-Object Stratum Summation and Main Theorems -/
private noncomputable def cq (n r : ℕ) : ℕ := open scoped Classical in
 let m := n - r
 if aG m then
  min (floor ((au m : ℝ) * exp ((2 / 5) * m * log m))) ((m + 1) ^ (m ^ 2))
 else (m + 1) ^ (m ^ 2)
private lemma gl {n : ℕ} (E : Fs (Fin n))
 (sr tg : Fin n → Fin n) :
 #(aq E sr tg) ≤ cq n #E := by
 have c : Eᶜ.card = n - #E := by rw [ff, cc]
 have b : #(aq E sr tg) ≤ (n - #E + 1) ^ ((n - #E) ^ 2) := c ▸ iO E sr tg; unfold cq; dsimp only
 split_ifs with d
 · exact le_min (Nat.le_floor (c ▸ iy E sr tg (c.symm ▸ d)))
    b
 · exact b
private lemma iz (n r : ℕ) :
 cq n r ≤ (n - r + 1) ^ ((n - r) ^ 2) := by
 unfold cq; dsimp only; split_ifs; exacts [min_le_right _ _, bh]
private lemma iF {n r : ℕ} (b : aG (n - r)) :
 (cq n r : ℝ) ≤ (au (n - r) : ℝ) *
  exp ((2 / 5) * ↑(n - r) * log ↑(n - r)) := by
 unfold cq; dsimp only; rw [cn b]; exact aa (aU.2 (min_le_left _ _)) (gk (by positivity))
private lemma gC {n r : ℕ} (h9 : aG (n - n / 10))
 (hr : r ∈ Icc 2 n) :
 ((choose n r * r ^ (2 * (n - r)) * cq n r : ℕ) : ℝ) ≤
  (au (n - 1) : ℝ) * exp (-(3 / 2) * n * log n) := by
 rcases dR.1 hr with ⟨hr2, hrn⟩; set m := n - r; set M := n - 1; set c := log n; set LM := log M
 have ab : (10 ^ 24 : ℝ) ≤ ↑(n - n / 10) := cM h9; have c3 : 10 ^ 16 ≤ n := aa (be h9) (bk _ _)
 have hn24 : (10 ^ 24 : ℝ) ≤ n := aa ab (aU.2 (bk _ _))
 have hn_pos : (0 : ℝ) < n := by linarith only [hn24]
 have b6 : (0 : ℝ) < r := a2.2 (by omega); have i : 0 < (au (n - 1) : ℝ) := bT (n - 1)
 have hM : aG M := aa h9 (aH (aV _ h9) (aU.2 (by omega))); have K : (10 ^ 24 : ℝ) ≤ LM := hM
 have J : LM ≤ c := aH (by exact_mod_cast (by omega : 0 < M)) (aU.2 (bk n 1))
 have b : (10 ^ 24 : ℝ) ≤ c := aa K J; have l : (99 / 100 : ℝ) * c ≤ LM := by
  have h1 : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * M)
  have hl := aH (by positivity) h1
  rw [ax (by norm_num) (by exact_mod_cast (by omega : M ≠ 0))] at hl
  have L : log 2 ≤ 1 := by linarith only [bf.2]
  linarith only [hl, L, b]
 by_cases dQ : r ≤ n / 10
 · have hm : aG m := aa h9
    (aH (aV _ h9) (aU.2 (by omega)))
   have b3 := ji hm (by omega : m < M) (by omega : 9 * M ≤ 10 * m)
   have T : (choose n r : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast aa (d0 _ (fe r)) (d3 n r)
   have I : (0 : ℝ) < m := aV m hm
   have b1 : m * log m ≤ (n : ℝ) * c := av (aU.2 (bk n r)) (aH I (aU.2 (bk n r)))
     (bb (by exact_mod_cast (by omega : 1 ≤ m))) (by positivity)
   have q : ((choose n r * r ^ (2 * m) * cq n r : ℕ) : ℝ) ≤ (n : ℝ) ^ r * ((r : ℝ) ^ (2 * m) *
     ((au m : ℝ) * exp ((2 / 5) * n * c))) := by
    push_cast; rw [bd]
    exact av T (ak (aa (iF hm) (ak (cG.2 (by linarith only [b1]))
       (bT m).le)) (by positivity)) (by positivity) (by positivity)
   have v : 0 < (au m : ℝ) := bT m
   refine aa q ?_
   rw [← cJ (by positivity) (ap i (a3 _)), ax (by positivity) (by positivity),
    ax (by positivity) (by positivity),
    ax v.ne' (dt _),
    ax i.ne' (dt _),
    aD, aD, bv, bv]
   set k := r - 1; have aS : M - m = k := by omega
   have hk1 : 1 ≤ k := by omega
   have c5 : log r ≤ k := by
    have h1 := bR (show (0 : ℝ) < r by exact_mod_cast (by omega : 0 < r))
    have B : (r : ℝ) - 1 = (k : ℝ) := by
     have : r = k + 1 := by omega
     rw [this]; push_cast; ring
    linarith only [h1, B]
   have X : ((2 * m : ℕ) : ℝ) * log r ≤ (1 / 100 : ℝ) * k * n * c := by
    have h1 : ((2 * m : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ 2 * n)
    have B := av h1 c5 (bb (by exact_mod_cast (by omega : 1 ≤ r))) (by positivity)
    have h3 : (200 : ℝ) ≤ c := by linarith only [b]
    have h4 := ak h3 (show 0 ≤ (k : ℝ) * n by positivity); nlinarith only [B, h4]
   have x : (r : ℝ) * c ≤ (1 / 100 : ℝ) * k * n * c := by
    have h1 : (r : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * k)
    have B : (k : ℝ) * 200 ≤ (k : ℝ) * n := ak (by linarith only [hn24]) (ah k)
    have h3 : (r : ℝ) ≤ (1 / 100 : ℝ) * k * n := by linarith only [h1, B]
    have h4 := am h3 (by linarith only [b] : 0 ≤ c); linarith only [h4]
   by_cases Y : r = 2
   · have F : (k : ℝ) = 1 := by dsimp only [k]; rw [Y]; norm_num
     have d : (199 / 100 : ℝ) * n ≤ ↑(M + m) := by
      have : 199 * n ≤ 100 * (M + m) := by omega
      have z : (199 : ℝ) * n ≤ 100 * (↑(M + m) : ℝ) := by exact_mod_cast this
      linarith only [z]
     have o : (97 / 50 : ℝ) * n * c ≤ (↑(M - m) : ℝ) * (↑(M + m) : ℝ) * (99 / 100 : ℝ) * LM := by
      rw [aS, F, one_mul]; have h1 := av d l (by positivity) (by positivity)
      nlinarith only [h1, hn24, b]
     rw [F] at X x
     linarith only [b3, o, X, x, ap (show 0 < (n : ℝ) by positivity)
      (show 0 < c by linarith only [b])]
   · have b5 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
     have d : (189 / 100 : ℝ) * n ≤ ↑(M + m) := by
      have : 189 * n ≤ 100 * (M + m) := by omega
      have z : (189 : ℝ) * n ≤ 100 * (↑(M + m) : ℝ) := by exact_mod_cast this
      linarith only [z]
     have o : (17 / 10 : ℝ) * k * n * c ≤
      (↑(M - m) : ℝ) * (↑(M + m) : ℝ) * (99 / 100 : ℝ) * LM := by
      rw [aS]; have h1 := av d l (by positivity) (by positivity)
      have y : 0 ≤ (n : ℝ) * c := al hn_pos.le (by linarith only [b])
      have B : (17 / 10 : ℝ) * ((n : ℝ) * c) ≤
       (↑(M + m) : ℝ) * (99 / 100 : ℝ) * LM := by nlinarith only [h1, y]
      have h3 := ak B (ah k); linarith only [h3]
     have V : 0 < (n : ℝ) * c := ap (by positivity) (by linarith only [b])
     have w : (148 / 100 : ℝ) * (2 : ℝ) * ((n : ℝ) * c) ≤ (148 / 100 : ℝ) * k * ((n : ℝ) * c) :=
      am (by linarith only [b5]) V.le
     have cR : (2 / 5 : ℝ) * n * c ≤ (1 / 5 : ℝ) * k * n * c := by nlinarith only [b5, V]
     linarith only [b3, o, X, x, cR, w, V]
 · have T : (choose n r : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 : choose n r ≤ ∑ j ∈ range (n + 1), choose n j :=
     Finset.single_le_sum (fun _ _ => dS _) (cV.2 (eP hrn))
    rw [Nat.sum_range_choose] at h1; exact_mod_cast h1
   have c2 : ((r ^ (2 * m) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * n) := by
    exact_mod_cast aa (bw hrn (2 * m)) (dl (by omega) (by omega : 2 * m ≤ 2 * n))
   have b7 : (cq n r : ℝ) ≤ (n : ℝ) ^ (m ^ 2) := by
    exact_mod_cast aa (iz n r) (bw (by omega : m + 1 ≤ n) (m ^ 2))
   have q : ((choose n r * r ^ (2 * m) * cq n r : ℕ) : ℝ) ≤
    (2 : ℝ) ^ n * ((n : ℝ) ^ (2 * n) * (n : ℝ) ^ (m ^ 2)) := by
    rw [aW, aW, bd]
    exact av T (av c2 b7 (by positivity) (by positivity)) (by positivity) (by positivity)
   refine aa q ?_
   rw [← cJ (by positivity) (ap i (a3 _)), ax (by positivity) (by positivity),
    ax (by positivity) (by positivity),
    ax (bT M).ne' (by positivity),
    aD, aD, aD, bv]
   have dp := fW hM; have N : (99 / 100 : ℝ) * n ≤ M := by
    have : (M : ℝ) = n - 1 := by rw [a7 (by omega : 1 ≤ n), dr]
    linarith only [this, hn24]
   have c4 : (98 / 100 : ℝ) * n ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith only [N, hn24]
   have O : (95 / 100 : ℝ) * n ^ 2 * c ≤ log (au M : ℝ) := by
    have h1 := av c4 l (by positivity) (aF (M : ℝ)); nlinarith only [dp, h1, aF (n : ℝ), b]
   have U : (m : ℝ) ≤ (9 / 10 : ℝ) * n := by
    have : 10 * m ≤ 9 * n := by omega
    have z : (10 : ℝ) * m ≤ 9 * (n : ℝ) := by exact_mod_cast this
    linarith only [z]
   have G : (↑(m ^ 2) : ℝ) * c ≤ (81 / 100 : ℝ) * n ^ 2 * c := by
    rw [ce]; have h1 : (m : ℝ) ^ 2 ≤ (81 / 100 : ℝ) * n ^ 2 := by
     have c6 : (0 : ℝ) ≤ m := ah m; nlinarith only [U, c6]
    have B := am h1 (by linarith only [b] : 0 ≤ c); linarith only [B]
   have L : log 2 ≤ 1 := by linarith only [bf.2]
   rw [aW, bM]; have b2 : 10 * (n : ℝ) * c ≤ (14 / 100 : ℝ) * n ^ 2 * c := by
    have h1 : 10 * (n : ℝ) ≤ (14 / 100 : ℝ) * n ^ 2 := by nlinarith only [hn24]
    have B := am h1 (by linarith only [b] : 0 ≤ c); linarith only [B]
   have W : n * log 2 ≤ (n : ℝ) * c := by nlinarith only [L, hn24, b]
   have y : 0 ≤ (n : ℝ) * c := al hn_pos.le (by linarith only [b]); linarith only [O, G, b2, W, y]
private lemma il {n : ℕ} (h9 : aG (n - n / 10)) :
 (↑(labelledCategoryCount n - labelledMonoidCount n) : ℝ) ≤
  (au (n - 1) : ℝ) * exp (-(7 / 5) * n * log n) := by
 have hn24 : (10 ^ 24 : ℝ) ≤ n := aa (cM h9) (aU.2 (bk n (n / 10)))
 have c : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith only [hn24])
 have b := iL c (cq n) (fun E _ sr tg => gl E sr tg); have cD : (#(Icc 2 n) : ℝ) ≤ (n : ℝ) := by
  rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - 2 ≤ n)
 have hle : (↑(labelledCategoryCount n - labelledMonoidCount n) : ℝ) ≤
  (n : ℝ) * ((au (n - 1) : ℝ) *
   exp (-(3 / 2) * n * log n)) := by
  calc (↑(labelledCategoryCount n - labelledMonoidCount n) : ℝ)
       ≤ ∑ r ∈ Icc 2 n, ((choose n r * r ^ (2 * (n - r)) * cq n r : ℕ) : ℝ) := by exact_mod_cast b
   _ ≤ ∑ _r ∈ Icc 2 n,
     (au (n - 1) : ℝ) * exp (-(3 / 2) * n * log n) :=
     aY (fun r hr => gC h9 hr)
   _ = (#(Icc 2 n) : ℝ) * _ := by rw [dO, nsmul_eq_mul]
   _ ≤ _ := am cD (by positivity)
 have hLn_pos : 0 < log n := bC (ar h9) (aH (aV _ h9) (aU.2 (bk _ _)))
 have hn_exp : (n : ℝ) ≤ exp ((1 / 10) * n * log n) := by
  exact (ep (by linarith only [hn24])).1 (by
   have h1 := am (show 1 ≤ (1 / 10 : ℝ) * n by linarith only [hn24]) hLn_pos.le
   rw [one_mul] at h1; linarith only [h1])
 calc (↑(labelledCategoryCount n - labelledMonoidCount n) : ℝ)
      ≤ exp ((1 / 10) * n * log n) * ((au (n - 1) : ℝ) * exp (-(3 / 2) * n * log n)) :=
        aa hle (am hn_exp (by positivity))
  _ = (au (n - 1) : ℝ) * exp (-(7 / 5) * n * log n) := by rw [fn, ← ct]; ring_nf
private lemma gm :
 ∀ᶠ n : ℕ in Filter.atTop, aG (n - n / 10) := by
 rcases Filter.eventually_atTop.1 iM with ⟨N, hN⟩
 exact Filter.eventually_atTop.2 ⟨2 * N + 10, fun n hn => hN (n - n / 10) (by omega)⟩
private lemma i5 (n : ℕ) : factorial n ≤ n ^ n := by
 induction n with
 | zero => simp
 | succ k ih => rw [Nat.factorial_succ, eZ]; exact ba (k + 1) (aa ih (bw (eX k) k))
private lemma gs {a b : ℕ → ℕ} {c : ℝ} (L : 0 < c)
 (hpos : ∀ᶠ n : ℕ in Filter.atTop, 0 < a n ∧ a n ≤ b n)
 (hdec : ∀ᶠ n : ℕ in Filter.atTop, (↑(b n - a n) : ℝ) / (a n : ℝ) ≤ exp (-c * n * log n)) :
 Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 1) := by
 have j : Filter.Tendsto (fun n : ℕ => exp (-c * (n : ℝ))) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp
    ((Filter.tendsto_const_mul_atTop_of_pos L).2 tendsto_natCast_atTop_atTop)).congr
    (fun _ => by dsimp only [Function.comp_def]; ring))
 have i : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - exp (-c * (n : ℝ)))
  Filter.atTop (nhds 1) := by
  simpa only [sub_zero] using tendsto_const_nhds.sub j
 have l := (hpos.and hdec).and (Filter.eventually_ge_atTop 3)
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' i tendsto_const_nhds
  (l.mono (fun n ⟨⟨⟨I, d⟩, J⟩, x⟩ => ?_))
  (l.mono (fun n ⟨⟨⟨_, d⟩, _⟩, _⟩ => (ef (a2.2 (bC ‹0 < a n› d))).2 (aU.2 d)))
 have y : 0 < (a n : ℝ) := a2.2 I; have B : 0 < (b n : ℝ) := a2.2 (bC I d)
 have k : (1 : ℝ) - (a n : ℝ) / (b n : ℝ) ≤ exp (-c * (n : ℝ)) := by
  have h1 : (1 : ℝ) - (a n : ℝ) / (b n : ℝ) = (↑(b n - a n) : ℝ) / (b n : ℝ) := by
   rw [a7 d, sub_div, div_self B.ne']
  rw [h1]
  have K : (↑(b n - a n) : ℝ) / (b n : ℝ) ≤ (↑(b n - a n) : ℝ) / (a n : ℝ) := ek (ah _) y (aU.2 d)
  have F : 1 ≤ log n := by
   have o : (3 : ℝ) ≤ n := by exact_mod_cast x
   have w : (5 / 6 : ℝ) ≤ exp (-(1 / 6)) := by linarith [cI (-(1 / 6))]
   have v : exp (1 / 6) ≤ 6 / 5 := by
    have G := ak w (a3 (1 / 6)).le; rw [← ct, add_neg_cancel, exp_zero] at G; linarith only [G]
   have q : exp (1 / 6) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 := bo (a3 _).le v 6
   rw [← bO, show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num] at q
   have z : exp 1 ≤ 3 := aa q (by norm_num); exact (bv 1) ▸ aH (a3 1) (aa z o)
  refine aa K (aa J (cG.2 ?_))
  have : c * (n : ℝ) * 1 ≤ c * n * log n := ak F (by positivity); linarith only [this]
 linarith only [k]
end
/-- Quantitative super-exponential decay of labelled multi-object categories on `Fin n`: for all
sufficiently large `n`, the ratio of labelled non-monoid categories to labelled monoids is at most
`exp (-(7 / 5) * n * log n)`. -/
theorem labelled_multiObject_ratio_superexp_decay :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((labelledCategoryCount n - labelledMonoidCount n : ℕ) : ℝ) /
        (labelledMonoidCount n : ℝ) ≤
        Real.exp (-(7 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  refine gm.mono (fun n h9 => ?_)
  have hn2 : 2 ≤ n := le_trans (by norm_num) (le_trans (be h9) (Nat.sub_le _ _))
  have hmon : (au (n - 1) : ℝ) ≤ (labelledMonoidCount n : ℝ) :=
    Nat.cast_le.2 (fw hn2)
  have hmp : (0 : ℝ) < (labelledMonoidCount n : ℝ) := lt_of_lt_of_le (bT _) hmon
  rw [div_le_iff₀ hmp, mul_comm]
  exact le_trans (il h9)
    (mul_le_mul_of_nonneg_right hmon (Real.exp_nonneg _))

/-- Quantitative super-exponential decay of unlabelled multi-object category isomorphism classes:
for all sufficiently large `n`, the ratio `(categoryCount n - monoidCount n) / monoidCount n` is
at most `exp (-(2 / 5) * n * log n)`. -/
theorem multiObject_ratio_superexp_decay :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((categoryCount n - monoidCount n : ℕ) : ℝ) / (monoidCount n : ℝ) ≤
        Real.exp (-(2 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  refine gm.mono (fun n h9 => ?_)
  have hn2 : 2 ≤ n := le_trans (by norm_num) (le_trans (be h9) (Nat.sub_le _ _))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hmp : (0 : ℝ) < (monoidCount n : ℝ) := Nat.cast_pos.2 (hV (by omega))
  have hsub : categoryCount n - monoidCount n = cW n := by
    rw [gO]; omega
  have hmsum := i6 (by omega : 1 ≤ n) (cq n)
    (fun r _ src tgt => by
      have h := gl (di n r) src tgt
      rwa [fo (Finset.mem_Icc.1 ‹r ∈ Finset.Icc 2 n›).2] at h)
  have hle_sum : (cW n : ℝ) ≤
      ∑ r ∈ Finset.Icc 2 n,
        ((Nat.choose n r * r ^ (2 * (n - r)) * cq n r : ℕ) : ℝ) := by
    have hnat : cW n ≤ ∑ r ∈ Finset.Icc 2 n,
        Nat.choose n r * r ^ (2 * (n - r)) * cq n r :=
      le_trans hmsum (Finset.sum_le_sum (fun r hr => by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (Finset.mem_Icc.1 hr).2)))
    exact_mod_cast hnat
  have hcard : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - 2 ≤ n)
  have hLn_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (ar h9)
      (Real.log_le_log (aV _ h9) (Nat.cast_le.2 (Nat.sub_le _ _)))
  have hn24 : (10 ^ 24 : ℝ) ≤ (n : ℝ) :=
    le_trans (cM h9) (Nat.cast_le.2 (Nat.sub_le n (n / 10)))
  have hn_exp : (n : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
    exact (Real.log_le_iff_le_exp (by linarith only [hn24])).1 (by
      have h1 := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) by linarith only [hn24]) hLn_pos.le
      rw [one_mul] at h1; linarith only [h1])
  have hdec : (cW n : ℝ) ≤
      (au (n - 1) : ℝ) * Real.exp (-(7 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
    calc (cW n : ℝ)
        ≤ ∑ _r ∈ Finset.Icc 2 n,
            (au (n - 1) : ℝ) * Real.exp (-(3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
          le_trans hle_sum (Finset.sum_le_sum (fun r hr => gC h9 hr))
      _ = ((Finset.Icc 2 n).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((1 / 10 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * _ :=
          mul_le_mul_of_nonneg_right (le_trans hcard hn_exp) (by positivity)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hnilp_mon : (au (n - 1) : ℝ) ≤ (Nat.factorial n : ℝ) * (monoidCount n : ℝ) := by
    exact_mod_cast ik hn2
  have hfac : (Nat.factorial n : ℝ) ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
    calc (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast i5 n
      _ = Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hn_pos]
  rw [hsub, div_le_iff₀ hmp]
  calc (cW n : ℝ)
      ≤ ((Nat.factorial n : ℝ) * (monoidCount n : ℝ)) *
          Real.exp (-(7 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
        le_trans hdec (mul_le_mul_of_nonneg_right hnilp_mon (Real.exp_nonneg _))
    _ ≤ (Real.exp ((n : ℝ) * Real.log (n : ℝ)) * (monoidCount n : ℝ)) *
          Real.exp (-(7 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hmp.le) (Real.exp_pos _).le
    _ = Real.exp (-(2 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * (monoidCount n : ℝ) := by
        rw [mul_right_comm, ← Real.exp_add]; ring_nf

/-- **OEIS A125696 (Cruttwell-Leblanc Conjecture, 2014)**: almost all finite categories are
monoids; the proportion `monoidCount n / categoryCount n` of one-object isomorphism classes among
all finite category isomorphism classes with `n` morphisms tends to `1` as `n -> infinity`. -/
theorem oeis_a125696 :
    Filter.Tendsto (fun n : ℕ => (monoidCount n : ℝ) / (categoryCount n : ℝ))
      Filter.atTop (nhds 1) :=
  gs (by norm_num : (0 : ℝ) < 2 / 5)
    ((Filter.eventually_ge_atTop 1).mono (fun n hn =>
      ⟨hV hn, by rw [gO]; exact Nat.le_add_right _ _⟩))
    multiObject_ratio_superexp_decay

/-- Labelled Cruttwell-Leblanc theorem: the proportion of labelled one-object categories among all
labelled categories on `Fin n` tends to `1` as `n -> infinity`. -/
theorem labelled_monoid_proportion_tendsto_one :
    Filter.Tendsto (fun n : ℕ => (labelledMonoidCount n : ℝ) / (labelledCategoryCount n : ℝ))
      Filter.atTop (nhds 1) :=
  gs (by norm_num : (0 : ℝ) < 7 / 5)
    ((Filter.eventually_ge_atTop 2).mono (fun n hn => by
      classical
      let _ : Fintype (ArrowTable n) := @Fintype.ofFinite _ (dM n)
      have hpos : 0 < labelledMonoidCount n :=
        lt_of_lt_of_le (by exact_mod_cast bT (n - 1))
          (fw hn)
      have hle : labelledMonoidCount n ≤ labelledCategoryCount n := by
        unfold labelledMonoidCount labelledCategoryCount
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_le _
      exact ⟨hpos, hle⟩))
    labelled_multiObject_ratio_superexp_decay

end OeisA125696
