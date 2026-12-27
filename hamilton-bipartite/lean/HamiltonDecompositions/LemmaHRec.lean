module

public import HamiltonDecompositions.LemmaHChild
public import HamiltonDecompositions.Walecki

/-!
# Lemma H: `R` is a function of the type, and its recursion

`rT` is the ratio `R` as a function of the multiset of the half-sizes of the components, `Rn_eq_rT`. Every multiset of
positive integers is a type (`realize`), and `rT_rec` is the recursion (1) of the first written proof, for every choice of the
part `a`.
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem card_mOn)
open scoped Classical

noncomputable section

/-- `R = #{G} / (#(matchings) p²)`. -/
def Rn {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (M₁ M₂ : Perm α) : ℝ :=
  (Q S M₁ M₂ : ℝ) / ((mOn S).card * pH (S.card / 2) ^ 2)

/-- `θ_j = (2j-1)/(2j-2)²`. -/
def theta (j : ℕ) : ℝ := (2 * j - 1) / (2 * j - 2) ^ 2

theorem pH_one : pH 1 = 1 := by unfold pH; rw [Icc_eq_empty (by norm_num)]; rfl

theorem pH_succ {j : ℕ} (hj : 1 ≤ j) : pH (j + 1) = pH j * ((2 * j : ℝ) / (2 * j + 1)) := by
  unfold pH
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), prod_insert (by simp), mul_comm]
  congr 1
  push_cast
  congr 1 <;> ring

theorem pH_pos : ∀ j, 0 < pH j := by
  intro j
  unfold pH
  refine prod_pos fun i hi => ?_
  have : (2 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.1 hi).1
  exact div_pos (by linarith) (by linarith)

section model

variable {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M₁ M₂ : Perm α} {v : α}

theorem card_even (h : M₁ ∈ mOn S) : Even S.card := by
  by_contra hc
  have := card_pos.2 ⟨M₁, h⟩
  rw [card_mOn, if_neg hc] at this
  exact absurd this (lt_irrefl _)

theorem card_child {j : ℕ} (hS : S.card = 2 * (j + 1)) {u : α} (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u) :
    (S \ {v, u}).card = 2 * j := by
  rw [card_sdiff_of_subset (by intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption),
    card_pair hvu, hS]
  omega

theorem Rn_rec (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S) {j : ℕ} (hj : 1 ≤ j) (hS : S.card = 2 * (j + 1)) :
    Rn S M₁ M₂ = theta (j + 1) *
      ∑ u ∈ S \ {v, M₁ v, M₂ v}, Rn (S \ {v, u}) (del M₁ v u) (del M₂ v u) := by
  have hm : ((mOn S).card : ℝ) = (2 * j + 1) * ((2 * j - 1).doubleFactorial : ℝ) := by
    rw [card_mOn, hS, if_pos (even_two_mul _), show 2 * (j + 1) - 1 = (2 * j - 1) + 2 by omega,
      Nat.doubleFactorial_add_two, show 2 * j - 1 + 2 = 2 * j + 1 by omega]
    push_cast; ring
  have hterm : ∀ u ∈ S \ {v, M₁ v, M₂ v}, Rn (S \ {v, u}) (del M₁ v u) (del M₂ v u) =
      (Q (S \ {v, u}) (del M₁ v u) (del M₂ v u) : ℝ) / ((2 * j - 1).doubleFactorial * pH j ^ 2) := by
    intro u hu
    rw [mem_sdiff, mem_insert, not_or] at hu
    have hc := card_child hS hv hu.1 (Ne.symm hu.2.1)
    unfold Rn
    rw [card_mOn, hc, if_pos (even_two_mul _), Nat.mul_div_cancel_left _ (by norm_num)]
  rw [sum_congr rfl hterm, ← sum_div]
  unfold Rn
  rw [Q_rec h₁ h₂ hv (by omega), hm, hS, Nat.mul_div_cancel_left _ (by norm_num), pH_succ hj]
  unfold theta
  have h1 : (0 : ℝ) < j := by exact_mod_cast hj
  have h2 := (pH_pos j).ne'
  have h3 : ((2 * j - 1).doubleFactorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  push_cast
  rw [show (2 * ((j : ℝ) + 1) - 1) = 2 * j + 1 by ring, show (2 * ((j : ℝ) + 1) - 2) = 2 * j by ring]
  field_simp

theorem Rn_two (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hS : S.card = 2) : Rn S M₁ M₂ = 1 := by
  have hm : (mOn S).card = 1 := by rw [card_mOn, hS]; rfl
  have key : ∀ M ∈ mOn S, ∀ G : Perm α, One S M G := by
    intro M hM G T hT hne c _
    obtain ⟨x, hx⟩ := hne
    refine eq_of_subset_of_card_le hT ?_
    rw [hS, ← card_pair (ne_of_mem hM (hT hx)).symm]
    refine card_le_card fun z hz => ?_
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hx, c _ hx]
  have hQ : Q S M₁ M₂ = 1 := by
    unfold Q
    rw [filter_true_of_mem fun G _ => ⟨key M₁ h₁ G, key M₂ h₂ G⟩, hm]
  unfold Rn
  rw [hQ, hm, hS, show 2 / 2 = 1 from rfl, pH_one]
  norm_num

theorem typ_sum (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) : S.card = 2 * (typ S M₁ M₂).sum := by
  have hu : S = (comps S M₁ M₂).biUnion id := by
    ext x
    rw [mem_biUnion]
    exact ⟨fun hx => exists_comp h₁ h₂ hx, fun ⟨T, hT, hx⟩ => (mem_comps.1 hT).1 hx⟩
  have hd : ((comps S M₁ M₂ : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
    intro R hR R' hR' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    exact hne ((mem_comps.1 hR).2.eq (mem_comps.1 hR').2 hz hz')
  conv_lhs => rw [hu, card_biUnion hd]
  unfold typ
  change _ = 2 * ∑ T ∈ comps S M₁ M₂, T.card / 2
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨c, _, hc⟩ := comp_card h₁ h₂ hT
  rw [id, hc, Nat.mul_div_cancel_left _ (by norm_num)]

theorem typ_pos (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) : ∀ a ∈ typ S M₁ M₂, 1 ≤ a := by
  intro a ha
  obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨c, hc, h⟩ := comp_card h₁ h₂ hT
  omega

/-- Every part of the type is the half-size of the component of a vertex. -/
theorem exists_vertex (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) {a : ℕ} {ρ : Multiset ℕ} (h : typ S M₁ M₂ = a ::ₘ ρ) :
    ∃ v ∈ S, ∃ x y, Coord M₁ M₂ v a x y ∧ rho S M₁ M₂ (orb a x y) = ρ := by
  have ha : a ∈ typ S M₁ M₂ := by rw [h]; exact Multiset.mem_cons_self _ _
  obtain ⟨T, hT, hTa⟩ := Multiset.mem_map.1 ha
  obtain ⟨hTS, hTm⟩ := mem_comps.1 hT
  obtain ⟨v, hv⟩ := hTm.1
  obtain ⟨a', x, y, c⟩ := exists_coord h₁ h₂ (hTS hv)
  have e : T = orb a' x y := hTm.eq c.isMin hv c.v_mem
  have ea : a' = a := by rw [← hTa, e, c.card_orb]; omega
  subst ea
  refine ⟨v, hTS hv, x, y, c, ?_⟩
  have := typ_eq c h₁ h₂ (hTS hv)
  rw [h] at this
  exact ((Multiset.cons_inj_right _).1 this).symm

end model

/-- `(M₁, M₂)` are perfect matchings of a non-empty set with the type `t` and the ratio `r`. -/
def Model (t : Multiset ℕ) (r : ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (S : Finset α) (M₁ M₂ : Perm α),
    S.Nonempty ∧ M₁ ∈ mOn S ∧ M₂ ∈ mOn S ∧ typ S M₁ M₂ = t ∧ Rn S M₁ M₂ = r

/-- `R` as a function of the type. -/
def rT (t : Multiset ℕ) : ℝ := if h : ∃ r, Model t r then h.choose else 0

/-- The right hand side of the recursion. -/
def Phi (f : Multiset ℕ → ℝ) (a : ℕ) (ρ : Multiset ℕ) : ℝ :=
  (ρ.map fun t : ℕ => 2 * (t : ℝ) * f ((a + t - 1) ::ₘ ρ.erase t)).sum + ((a : ℝ) - 1) * f ((a - 1) ::ₘ ρ) +
    ∑ i ∈ Ico 1 (a - 1), f (i ::ₘ (a - 1 - i) ::ₘ ρ)

/-- `R` depends only on the type. -/
theorem Rn_eq_rT : ∀ (j : ℕ) {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M₁ M₂ : Perm α},
    M₁ ∈ mOn S → M₂ ∈ mOn S → S.card = 2 * (j + 1) → Rn S M₁ M₂ = rT (typ S M₁ M₂) := by
  intro j
  induction j with
  | zero =>
    intro α _ _ S M₁ M₂ h₁ h₂ hS
    have hex : ∃ r, Model (typ S M₁ M₂) r := ⟨_, α, _, _, S, M₁, M₂, card_pos.1 (by omega), h₁, h₂, rfl, rfl⟩
    unfold rT
    rw [dif_pos hex, Rn_two h₁ h₂ hS]
    obtain ⟨β, _, _, S', N₁, N₂, _, g₁, g₂, ht, hr⟩ := hex.choose_spec
    rw [← hr, Rn_two g₁ g₂]
    rw [typ_sum g₁ g₂, ht, ← typ_sum h₁ h₂, hS]
  | succ j ih =>
    intro α _ _ S M₁ M₂ h₁ h₂ hS
    have hex : ∃ r, Model (typ S M₁ M₂) r := ⟨_, α, _, _, S, M₁, M₂, card_pos.1 (by omega), h₁, h₂, rfl, rfl⟩
    -- the recursion for a model, in terms of the type
    have key : ∀ {β : Type} [Fintype β] [DecidableEq β] {S' : Finset β} {N₁ N₂ : Perm β} {a : ℕ} {ρ : Multiset ℕ},
        N₁ ∈ mOn S' → N₂ ∈ mOn S' → S'.card = 2 * (j + 1 + 1) → typ S' N₁ N₂ = a ::ₘ ρ →
        Rn S' N₁ N₂ = theta (j + 1 + 1) * Phi rT a ρ := by
      intro β _ _ S' N₁ N₂ a ρ g₁ g₂ hS' ht
      obtain ⟨w, hw, x, y, c, hρ⟩ := exists_vertex g₁ g₂ ht
      rw [Rn_rec g₁ g₂ hw (by omega) hS']
      congr 1
      have : ∀ u ∈ S' \ {w, N₁ w, N₂ w}, Rn (S' \ {w, u}) (del N₁ w u) (del N₂ w u) =
          rT (typ (S' \ {w, u}) (del N₁ w u) (del N₂ w u)) := by
        intro u hu
        rw [mem_sdiff, mem_insert, mem_insert, mem_singleton, not_or, not_or] at hu
        exact ih (del_mem g₁ hw hu.1 (Ne.symm hu.2.1) (Ne.symm hu.2.2.1))
          (del_mem g₂ hw hu.1 (Ne.symm hu.2.1) (Ne.symm hu.2.2.2)) (card_child hS' hw hu.1 (Ne.symm hu.2.1))
      rw [sum_congr rfl this, sum_children c g₁ g₂ hw rT, hρ]
      rfl
    obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < S.card)
    obtain ⟨a, x, y, c⟩ := exists_coord h₁ h₂ hv
    have ht0 := typ_eq c h₁ h₂ hv
    have e1 := key h₁ h₂ hS ht0
    unfold rT
    rw [dif_pos hex]
    obtain ⟨β, _, _, S', N₁, N₂, _, g₁, g₂, ht, hr⟩ := hex.choose_spec
    rw [← hr, e1]
    refine (key g₁ g₂ ?_ (ht.trans ht0)).symm
    rw [typ_sum g₁ g₂, ht, ← typ_sum h₁ h₂, hS]

/-- `t` is the type of a pair of perfect matchings of a non-empty set. -/
def IsTyp (t : Multiset ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (S : Finset α) (M₁ M₂ : Perm α),
    S.Nonempty ∧ M₁ ∈ mOn S ∧ M₂ ∈ mOn S ∧ typ S M₁ M₂ = t

theorem rT_rec_of {a : ℕ} {ρ : Multiset ℕ} (h : IsTyp (a ::ₘ ρ)) (hs : 2 ≤ a + ρ.sum) :
    rT (a ::ₘ ρ) = theta (a + ρ.sum) * Phi rT a ρ := by
  obtain ⟨α, _, _, S, M₁, M₂, _, h₁, h₂, ht⟩ := h
  have hc := typ_sum h₁ h₂
  rw [ht, Multiset.sum_cons] at hc
  obtain ⟨j, hj⟩ : ∃ j, a + ρ.sum = j + 1 + 1 := ⟨a + ρ.sum - 2, by omega⟩
  rw [hj] at hc ⊢
  rw [← ht, ← Rn_eq_rT (j + 1) h₁ h₂ hc]
  obtain ⟨w, hw, x, y, c, hρ⟩ := exists_vertex h₁ h₂ ht
  rw [Rn_rec h₁ h₂ hw (by omega) hc]
  congr 1
  have : ∀ u ∈ S \ {w, M₁ w, M₂ w}, Rn (S \ {w, u}) (del M₁ w u) (del M₂ w u) =
      rT (typ (S \ {w, u}) (del M₁ w u) (del M₂ w u)) := by
    intro u hu
    rw [mem_sdiff, mem_insert, mem_insert, mem_singleton, not_or, not_or] at hu
    exact Rn_eq_rT j (del_mem h₁ hw hu.1 (Ne.symm hu.2.1) (Ne.symm hu.2.2.1))
      (del_mem h₂ hw hu.1 (Ne.symm hu.2.1) (Ne.symm hu.2.2.2)) (card_child hc hw hu.1 (Ne.symm hu.2.1))
  rw [sum_congr rfl this, sum_children c h₁ h₂ hw rT, hρ]
  rfl

/-! ## Every multiset of positive integers is a type -/

/-- One cycle: the reflections `x ↦ 1 - x` and `x ↦ 3 - x` of `ZMod (2a)`. -/
theorem isTyp_single {a : ℕ} (ha : 0 < a) : IsTyp {a} := by
  have : NeZero (2 * a) := ⟨by omega⟩
  let r : ZMod (2 * a) → Perm (ZMod (2 * a)) := fun c => Equiv.subLeft c
  have hr : ∀ b : ZMod (2 * a), r (2 * b + 1) ∈ mOn (univ : Finset (ZMod (2 * a))) := by
    intro b
    rw [mem_mOn]
    refine ⟨fun x => by simp [r], fun x => ?_⟩
    simp only [mem_univ, iff_true]
    intro e
    have e' : 2 * b + 1 - x = x := e
    exact Walecki.two_mul_ne_one ha (x - b) (by linear_combination -e')
  refine ⟨ZMod (2 * a), inferInstance, inferInstance, univ, r (2 * 0 + 1), r (2 * 1 + 1), univ_nonempty, hr 0, hr 1, ?_⟩
  have hmin : IsMin (r (2 * 0 + 1)) (r (2 * 1 + 1)) univ := by
    refine ⟨univ_nonempty, fun _ _ => mem_univ _, fun _ _ => mem_univ _, fun T _ hne c1 c2 => ?_⟩
    obtain ⟨x, hx⟩ := hne
    have two : ∀ z ∈ T, z + 2 ∈ T := by
      intro z hz
      have := c2 _ (c1 z hz)
      have e : r (2 * 1 + 1) (r (2 * 0 + 1) z) = z + 2 := by
        change 2 * 1 + 1 - (2 * 0 + 1 - z) = z + 2; ring
      rwa [e] at this
    have mul : ∀ (z : ZMod (2 * a)) (k : ℕ), z ∈ T → z + 2 * k ∈ T := by
      intro z k hz
      induction k with
      | zero => simpa using hz
      | succ k ih =>
        have := two _ ih
        rwa [show z + 2 * (k : ZMod (2 * a)) + 2 = z + 2 * ((k + 1 : ℕ) : ZMod (2 * a)) by push_cast; ring] at this
    refine eq_univ_of_forall fun z => ?_
    have hd : ((z - x).val : ZMod (2 * a)) = z - x := ZMod.natCast_zmod_val _
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (z - x).val
    · have := mul x k hx
      rwa [show x + 2 * (k : ZMod (2 * a)) = z by
        rw [hk] at hd; push_cast at hd; linear_combination hd] at this
    · have h0 : (1 - x) ∈ T := by have := c1 x hx; change 2 * 0 + 1 - x ∈ T at this; simpa using this
      have := mul (1 - x) (k + x.val) h0
      have hxv : (x.val : ZMod (2 * a)) = x := ZMod.natCast_zmod_val _
      rwa [show 1 - x + 2 * ((k + x.val : ℕ) : ZMod (2 * a)) = z by
        rw [hk] at hd; push_cast at hd ⊢; rw [hxv]; linear_combination hd] at this
  unfold typ
  rw [comps_eq (P := {univ}) (by simpa using hmin) (fun x _ => ⟨univ, by simp, mem_univ x⟩)]
  simp [ZMod.card]

theorem realize {ρ : Multiset ℕ} : (∀ c ∈ ρ, 1 ≤ c) → ∀ a, 1 ≤ a → IsTyp (a ::ₘ ρ) := by
  induction ρ using Multiset.induction_on with
  | empty => intro _ a ha; exact isTyp_single ha
  | cons c ρ ih =>
    intro h a ha
    have hc := h c (Multiset.mem_cons_self _ _)
    obtain ⟨α, _, _, S, M₁, M₂, _, h₁, h₂, ht⟩ := ih (fun d hd => h d (Multiset.mem_cons_of_mem hd)) (a + 1 + c) (by omega)
    obtain ⟨v, hv, x, y, cd, hρ⟩ := exists_vertex h₁ h₂ ht
    have hyS := cd.sub h₁ h₂ hv (cd.mem_orb.2 (Or.inr ⟨a, by omega, rfl⟩))
    have hvu : v ≠ y a := by rw [← cd.x0]; exact cd.ne _ _
    have g₁ : M₁ v ≠ y a := by rw [cd.m1v]; intro e; have := cd.yinj (by omega) (by omega) e; omega
    have g₂ : M₂ v ≠ y a := by rw [cd.m2v]; intro e; have := cd.yinj (by omega) (by omega) e; omega
    have e := typ_odd cd h₁ h₂ hv ha (by omega)
    rw [hρ, show a + 1 + c - 1 - a = c by omega] at e
    refine ⟨α, _, _, S \ {v, y a}, del M₁ v (y a), del M₂ v (y a), ?_, del_mem h₁ hv hyS hvu g₁,
      del_mem h₂ hv hyS hvu g₂, e⟩
    exact ⟨M₁ v, by rw [mem_sdiff]; exact ⟨mOn_apply_mem h₁ hv, by simp [ne_of_mem h₁ hv, g₁]⟩⟩

/-- **The recursion (1)**, for every choice of the part `a`. -/
theorem rT_rec {a : ℕ} {ρ : Multiset ℕ} (ha : 1 ≤ a) (hρ : ∀ c ∈ ρ, 1 ≤ c) (hs : 2 ≤ a + ρ.sum) :
    rT (a ::ₘ ρ) = theta (a + ρ.sum) * Phi rT a ρ := rT_rec_of (realize hρ a ha) hs

theorem rT_one : rT {1} = 1 := by
  obtain ⟨α, _, _, S, M₁, M₂, _, h₁, h₂, ht⟩ := isTyp_single (a := 1) one_pos
  have hc := typ_sum h₁ h₂
  rw [ht, Multiset.sum_singleton] at hc
  rw [← ht, ← Rn_eq_rT 0 h₁ h₂ hc, Rn_two h₁ h₂ hc]

theorem Rn_nonneg {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (M₁ M₂ : Perm α) : 0 ≤ Rn S M₁ M₂ := by
  unfold Rn; positivity

theorem rT_nonneg (t : Multiset ℕ) : 0 ≤ rT t := by
  unfold rT
  split
  · rename_i h
    obtain ⟨β, _, _, S', N₁, N₂, _, _, _, _, hr⟩ := h.choose_spec
    rw [← hr]; exact Rn_nonneg _ _ _
  · exact le_rfl

end

end HamiltonDecompositions.LH
