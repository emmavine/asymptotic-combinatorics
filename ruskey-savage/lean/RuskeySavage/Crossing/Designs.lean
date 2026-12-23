module

public import Mathlib

@[expose] public section

/-!
# The crossing proposition: the combinatorial designs

* `three_matchings`: a graph of maximum degree two is covered by three matchings;
* `halving`: groups of at most four signed elements, with two complementary balanced halves in each group,
  which separate the two ends of every conflict (or delete two ends of opposite signs);
* `final_design`: groups of at most `L` elements for the last draw.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Three matchings -/

theorem three_matchings (S : Finset α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hdeg : ∀ x ∈ S, (S.filter (R x)).card ≤ 2) :
    ∃ col : α → α → Fin 3, (∀ x y, col x y = col y x) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R x z → col x y = col x z → y = z := by
  classical
  set E : Finset (Sym2 α) := univ.filter fun e => ∃ x ∈ S, ∃ y ∈ S, R x y ∧ e = s(x, y) with hE
  have key : ∀ T ⊆ E, ∃ col : Sym2 α → Fin 3,
      ∀ x y z, s(x, y) ∈ T → s(x, z) ∈ T → col s(x, y) = col s(x, z) → y = z := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, fun x y z h => absurd h (notMem_empty _)⟩
    | @insert e T he ih =>
      intro hsub
      obtain ⟨col, hcol⟩ := ih ((subset_insert _ _).trans hsub)
      obtain ⟨-, a, ha, b, hb, hab, rfl⟩ := mem_filter.1 (hsub (mem_insert_self _ _))
      have hside : ∀ x ∈ S, ∀ y ∈ S, R x y → s(x, y) ∉ T →
          ((T.filter fun f => x ∈ f).image col).card ≤ 1 := by
        intro x hx y hy hxy hnot
        refine card_image_le.trans (card_le_one.2 fun f hf g hg => ?_)
        obtain ⟨hf, hxf⟩ := mem_filter.1 hf
        obtain ⟨hg, hxg⟩ := mem_filter.1 hg
        have hmem : ∀ f ∈ T, x ∈ f → ∃ w ∈ (S.filter (R x)).erase y, f = s(x, w) := by
          intro f hf hxf
          obtain ⟨-, u, hu, v, hv, huv, rfl⟩ := mem_filter.1 (hsub (mem_insert_of_mem hf))
          rcases Sym2.mem_iff.1 hxf with rfl | rfl
          · exact ⟨v, mem_erase.2 ⟨fun h => hnot (h ▸ hf), mem_filter.2 ⟨hv, huv⟩⟩, rfl⟩
          · refine ⟨u, mem_erase.2 ⟨fun h => hnot ?_, mem_filter.2 ⟨hu, hsym _ _ huv⟩⟩, Sym2.eq_swap⟩
            rw [← h, Sym2.eq_swap]; exact hf
        have hle : ((S.filter (R x)).erase y).card ≤ 1 := by
          rw [card_erase_of_mem (mem_filter.2 ⟨hy, hxy⟩)]
          have := hdeg x hx; omega
        obtain ⟨w, hw, rfl⟩ := hmem f hf hxf
        obtain ⟨w', hw', rfl⟩ := hmem g hg hxg
        rw [card_le_one.1 hle w hw w' hw']
      have h1 := hside a ha b hb hab he
      have h2 := hside b hb a ha (hsym _ _ hab) (by rwa [Sym2.eq_swap])
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ∉ (T.filter fun f => a ∈ f).image col ∪
          (T.filter fun f => b ∈ f).image col := by
        by_contra hn
        push Not at hn
        have h3 := card_le_card (fun k (_ : k ∈ (univ : Finset (Fin 3))) => hn k)
        have h4 := card_union_le ((T.filter fun f => a ∈ f).image col)
          ((T.filter fun f => b ∈ f).image col)
        rw [card_univ, Fintype.card_fin] at h3
        omega
      refine ⟨Function.update col s(a, b) k, fun x y z hy hz heq => ?_⟩
      have hnew : ∀ y z, s(x, y) = s(a, b) → s(x, z) ∈ T →
          Function.update col s(a, b) k s(x, z) ≠ k := by
        intro y z hxy hzT h
        rw [Function.update_of_ne (fun h' => he (by rw [← h']; exact hzT))] at h
        have hx : x ∈ s(a, b) := hxy ▸ Sym2.mem_mk_left _ _
        refine hk (mem_union.2 ?_)
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact Or.inl (mem_image.2 ⟨_, mem_filter.2 ⟨hzT, Sym2.mem_mk_left _ _⟩, h⟩)
        · exact Or.inr (mem_image.2 ⟨_, mem_filter.2 ⟨hzT, Sym2.mem_mk_left _ _⟩, h⟩)
      rcases mem_insert.1 hy with hy1 | hy1 <;> rcases mem_insert.1 hz with hz1 | hz1
      · exact Sym2.congr_right.1 (hy1.trans hz1.symm)
      · rw [hy1, Function.update_self] at heq
        exact absurd heq.symm (hnew y z hy1 hz1)
      · rw [hz1, Function.update_self] at heq
        exact absurd heq (hnew z y hz1 hy1)
      · rw [Function.update_of_ne (fun h' => he (by rw [← h']; exact hy1)),
          Function.update_of_ne (fun h' => he (by rw [← h']; exact hz1))] at heq
        exact hcol x y z hy1 hz1 heq
  obtain ⟨col, hcol⟩ := key E subset_rfl
  refine ⟨fun x y => col s(x, y), fun x y => by simp only [Sym2.eq_swap], ?_⟩
  intro x hx y hy z hz hxy hxz h
  exact hcol x y z (mem_filter.2 ⟨mem_univ _, x, hx, y, hy, hxy, rfl⟩)
    (mem_filter.2 ⟨mem_univ _, x, hx, z, hz, hxz, rfl⟩) h

/-! ## Halving -/

/-- A halving of `S`: `g x` is the representative of the group of `x`, `side x` its half, `K` the deleted
elements. -/
structure Halving (S : Finset α) (π : α → ℤ) (R : α → α → Prop) (g : α → α) (side : α → Bool)
    (K : Finset α) : Prop where
  sub : K ⊆ S
  rep : ∀ x ∈ S, g x ∈ S
  fib : ∀ r, (S.filter fun x => g x = r).card ≤ 4
  bal : ∀ r, ∑ x ∈ (S \ K).filter (fun x => g x = r ∧ side x = true), π x =
    ∑ x ∈ (S \ K).filter (fun x => g x = r ∧ side x = false), π x
  kbal : ∑ x ∈ K, π x = 0
  kcard : K.card ≤ 2
  kfree : (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) → K = ∅
  sep : ∀ x ∈ S, ∀ y ∈ S, R x y → (x ∈ K ∧ y ∈ K) ∨ (x ∉ K ∧ y ∉ K ∧ g x = g y ∧ side x ≠ side y)

/-- Add one group `G`, disjoint from `S'`, with its halves. -/
lemma halving_add {S G : Finset α} {π : α → ℤ} {R : α → α → Prop} {g : α → α} {side : α → Bool}
    {K : Finset α} (hGS : G ⊆ S) (h : Halving (S \ G) π R g side K) {r₀ : α} (hr₀ : r₀ ∈ G)
    (hG4 : G.card ≤ 4) (σ : α → Bool)
    (hbal : ∑ x ∈ G.filter (fun x => σ x = true), π x = ∑ x ∈ G.filter (fun x => σ x = false), π x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, R x y → x ∈ G → y ∈ G ∧ σ x ≠ σ y)
    (hsep' : ∀ x ∈ S, ∀ y ∈ S, R x y → y ∈ G → x ∈ G)
    (hfree : (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) → ∀ x ∈ S \ G, ∀ y ∈ S \ G, ¬ R x y) :
    Halving S π R (fun x => if x ∈ G then r₀ else g x) (fun x => if x ∈ G then σ x else side x) K := by
  have hKG : ∀ x ∈ K, x ∉ G := fun x hx => (mem_sdiff.1 (h.sub hx)).2
  have hrep : ∀ x ∈ S, x ∉ G → g x ∈ S \ G := fun x hx hxG => h.rep x (mem_sdiff.2 ⟨hx, hxG⟩)
  have hne : ∀ x ∈ S, x ∉ G → g x ≠ r₀ := fun x hx hxG h' =>
    (mem_sdiff.1 (hrep x hx hxG)).2 (h' ▸ hr₀)
  refine ⟨h.sub.trans sdiff_subset, fun x hx => ?_, fun r => ?_, fun r => ?_, h.kbal, h.kcard,
    fun hf => h.kfree (hfree hf), fun x hx y hy hxy => ?_⟩
  · split_ifs with hxG
    · exact hGS hr₀
    · exact (mem_sdiff.1 (hrep x hx hxG)).1
  · by_cases hr : r = r₀
    · refine (card_le_card fun x hx => ?_).trans hG4
      obtain ⟨hx, hxr⟩ := mem_filter.1 hx
      by_contra hxG
      rw [if_neg hxG, hr] at hxr
      exact hne x hx hxG hxr
    · refine (card_le_card fun x hx => ?_).trans (h.fib r)
      obtain ⟨hx, hxr⟩ := mem_filter.1 hx
      have hxG : x ∉ G := fun hxG => hr (by rw [if_pos hxG] at hxr; exact hxr.symm)
      rw [if_neg hxG] at hxr
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨hx, hxG⟩, hxr⟩
  · by_cases hr : r = r₀
    · have e : ∀ b : Bool, (S \ K).filter (fun x => (if x ∈ G then r₀ else g x) = r ∧
          (if x ∈ G then σ x else side x) = b) = G.filter fun x => σ x = b := by
        intro b
        ext x
        simp only [mem_filter, mem_sdiff]
        constructor
        · rintro ⟨⟨hx, -⟩, h1, h2⟩
          by_cases hxG : x ∈ G
          · rw [if_pos hxG] at h2; exact ⟨hxG, h2⟩
          · rw [if_neg hxG, hr] at h1
            exact absurd h1 (hne x hx hxG)
        · rintro ⟨hxG, h2⟩
          exact ⟨⟨hGS hxG, fun hK => hKG x hK hxG⟩, by rw [if_pos hxG, hr], by rw [if_pos hxG, h2]⟩
      rw [e true, e false, hbal]
    · have e : ∀ b : Bool, (S \ K).filter (fun x => (if x ∈ G then r₀ else g x) = r ∧
          (if x ∈ G then σ x else side x) = b) =
          ((S \ G) \ K).filter fun x => g x = r ∧ side x = b := by
        intro b
        ext x
        simp only [mem_filter, mem_sdiff]
        by_cases hxG : x ∈ G
        · simp [hxG, Ne.symm hr]
        · simp [hxG]
      rw [e true, e false, h.bal r]
  · by_cases hxG : x ∈ G
    · obtain ⟨hyG, hσ⟩ := hsep x hx y hy hxy hxG
      exact Or.inr ⟨fun hK => hKG x hK hxG, fun hK => hKG y hK hyG, by simp [hxG, hyG],
        by simpa [hxG, hyG] using hσ⟩
    · have hyG : y ∉ G := fun hyG => hxG (hsep' x hx y hy hxy hyG)
      rcases h.sep x (mem_sdiff.2 ⟨hx, hxG⟩) y (mem_sdiff.2 ⟨hy, hyG⟩) hxy with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simpa [hxG, hyG] using h1)

lemma even_card_of_signs {S : Finset α} {π : α → ℤ} (hπ : ∀ x ∈ S, π x = 1 ∨ π x = -1)
    (h : Even (∑ x ∈ S, π x)) : Even S.card := by
  have h1 : Even (∑ x ∈ S, (π x - 1)) := even_sum _ fun x hx => by
    rcases hπ x hx with h | h <;> rw [h] <;> decide
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : Even (S.card : ℤ) := by
    have := h.sub h1
    rwa [sub_sub_cancel] at this
  exact_mod_cast h2

/-- **The halving design.** `R` is a partial matching on `S`. -/
theorem halving (π : α → ℤ) (R : α → α → Prop) (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x) :
    ∀ S : Finset α, (∀ x ∈ S, π x = 1 ∨ π x = -1) → Even (∑ x ∈ S, π x) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R x z → y = z) →
      ∃ (g : α → α) (side : α → Bool) (K : Finset α), Halving S π R g side K := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | _ S ih =>
  intro hπ hev hm
  -- recursive call after the removal of a set of signed sum in `2ℤ`
  have rec_ : ∀ G ⊆ S, G.Nonempty → Even (∑ x ∈ G, π x) →
      ∃ (g : α → α) (side : α → Bool) (K : Finset α), Halving (S \ G) π R g side K := by
    intro G hG hne hGe
    refine ih (S \ G) (sdiff_ssubset hG hne) (fun x hx => hπ x (mem_sdiff.1 hx).1) ?_
      fun x hx y hy z hz => hm x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1 z (mem_sdiff.1 hz).1
    have := sum_sdiff (f := π) hG
    have h2 := hev.sub hGe
    rwa [← this, add_sub_cancel_right] at h2
  have hfree : ∀ G : Finset α, (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) → ∀ x ∈ S \ G, ∀ y ∈ S \ G, ¬ R x y :=
    fun G h x hx y hy => h x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1
  have hne_of : ∀ x y, R x y → x ≠ y := fun x y h e => hirr y (e ▸ h)
  -- closure of a set of conflict pairs
  have hcl : ∀ a b, a ∈ S → b ∈ S → R a b → ∀ x ∈ S, ∀ y ∈ S, R x y → (x = a → y = b) ∧
      (x = b → y = a) := fun a b ha hb hab x hx y hy hxy =>
    ⟨fun e => hm a ha y hy b hb (e ▸ hxy) hab,
      fun e => hm b hb y hy a ha (e ▸ hxy) (hsym _ _ hab)⟩
  by_cases h1 : ∃ a ∈ S, ∃ b ∈ S, R a b ∧ π a = π b
  · obtain ⟨a, ha, b, hb, hab, hπab⟩ := h1
    have hne := hne_of _ _ hab
    have hGS : ({a, b} : Finset α) ⊆ S := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha
      · rw [mem_singleton.1 hx]; exact hb
    obtain ⟨g, side, K, h⟩ := rec_ {a, b} hGS (insert_nonempty _ _) (by
      rw [sum_pair hne, hπab]; exact Even.add_self _)
    refine ⟨_, _, K, halving_add hGS h (r₀ := a) (mem_insert_self _ _)
      (card_le_two.trans (by norm_num)) (fun x => decide (x = a)) ?_ ?_ ?_ (hfree _)⟩
    · have e1 : ({a, b} : Finset α).filter (fun x => decide (x = a) = true) = {a} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
      have e2 : ({a, b} : Finset α).filter (fun x => decide (x = a) = false) = {b} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton, decide_eq_false_iff_not]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · exact absurd rfl h
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hne.symm⟩
      rw [e1, e2, sum_singleton, sum_singleton, hπab]
    · intro x hx y hy hxy hxG
      have h := hcl a b ha hb hab x hx y hy hxy
      rcases mem_insert.1 hxG with e | e
      · rw [h.1 e, e]; simp [hne.symm]
      · rw [mem_singleton] at e
        rw [h.2 e, e]; simp [hne.symm]
    · intro x hx y hy hxy hyG
      have h := hcl a b ha hb hab y hy x hx (hsym _ _ hxy)
      rcases mem_insert.1 hyG with e | e
      · rw [h.1 e]; simp
      · rw [h.2 (mem_singleton.1 e)]; simp
  push Not at h1
  -- every conflict joins opposite signs
  have hopp : ∀ x ∈ S, ∀ y ∈ S, R x y → π x = 1 → π y = -1 := fun x hx y hy hxy hx1 =>
    (hπ y hy).resolve_left fun h => h1 x hx y hy hxy (hx1.trans h.symm)
  have horient : ∀ x ∈ S, ∀ y ∈ S, R x y → ∃ a ∈ S, ∃ b ∈ S, R a b ∧ π a = 1 ∧ π b = -1 ∧
      (a = x ∨ a = y) := by
    intro x hx y hy hxy
    rcases hπ x hx with h | h
    · exact ⟨x, hx, y, hy, hxy, h, hopp x hx y hy hxy h, Or.inl rfl⟩
    · have hy1 : π y = 1 := (hπ y hy).resolve_right fun h' => h1 x hx y hy hxy (h.trans h'.symm)
      exact ⟨y, hy, x, hx, hsym _ _ hxy, hy1, h, Or.inr rfl⟩
  by_cases h2 : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, R a b ∧ R c d ∧ π a = 1 ∧ π b = -1 ∧
      π c = 1 ∧ π d = -1 ∧ a ≠ c
  · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, pa, pb, pc, pd, hac⟩ := h2
    have hab' := hne_of _ _ hab
    have hcd' := hne_of _ _ hcd
    have hbd : b ≠ d := fun h => hac (hm b hb a ha c hc (hsym _ _ hab) (h ▸ hsym _ _ hcd))
    have had : a ≠ d := fun h => by rw [h, pd] at pa; exact absurd pa (by decide)
    have hbc : b ≠ c := fun h => by rw [h, pc] at pb; exact absurd pb (by decide)
    have hGS : ({a, b, c, d} : Finset α) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hsum : ∑ x ∈ ({a, b, c, d} : Finset α), π x = 0 := by
      rw [sum_insert (by simp [hab', hac, had]), sum_insert (by simp [hbc, hbd]),
        sum_pair hcd', pa, pb, pc, pd]; rfl
    obtain ⟨g, side, K, h⟩ := rec_ {a, b, c, d} hGS (insert_nonempty _ _) (by rw [hsum]; exact Even.zero)
    refine ⟨_, _, K, halving_add hGS h (r₀ := a) (mem_insert_self _ _) card_le_four
      (fun x => decide (x = a ∨ x = d)) ?_ ?_ ?_ (hfree _)⟩
    · have e1 : ({a, b, c, d} : Finset α).filter (fun x => decide (x = a ∨ x = d) = true) = {a, d} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton, decide_eq_true_eq]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl) <;> simp
      have e2 : ({a, b, c, d} : Finset α).filter (fun x => decide (x = a ∨ x = d) = false) =
          {b, c} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton, decide_eq_false_iff_not]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, h⟩
          · exact absurd (Or.inl rfl) h
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (Or.inr rfl) h
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), not_or.2 ⟨hab'.symm, hbd⟩⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), not_or.2 ⟨hac.symm, hcd'⟩⟩
      rw [e1, e2, sum_pair had, sum_pair hbc, pa, pb, pc, pd]; rfl
    · intro x hx y hy hxy hxG
      have k1 := hcl a b ha hb hab x hx y hy hxy
      have k2 := hcl c d hc hd hcd x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hxG
      rcases hxG with e | e | e | e
      · rw [k1.1 e, e]; simp [hab'.symm, hbd]
      · rw [k1.2 e, e]; simp [hab'.symm, hbd]
      · rw [k2.1 e, e]; simp [hac.symm, hcd']
      · rw [k2.2 e, e]; simp [hac.symm, hcd']
    · intro x hx y hy hxy hyG
      have k1 := hcl a b ha hb hab y hy x hx (hsym _ _ hxy)
      have k2 := hcl c d hc hd hcd y hy x hx (hsym _ _ hxy)
      simp only [mem_insert, mem_singleton] at hyG
      rcases hyG with e | e | e | e
      · rw [k1.1 e]; simp
      · rw [k1.2 e]; simp
      · rw [k2.1 e]; simp
      · rw [k2.2 e]; simp
  by_cases h3 : ∃ a ∈ S, ∃ b ∈ S, R a b
  · obtain ⟨x, hx, y, hy, hxy⟩ := h3
    obtain ⟨a, ha, b, hb, hab, pa, pb, -⟩ := horient x hx y hy hxy
    have hab' := hne_of _ _ hab
    have hGS : ({a, b} : Finset α) ⊆ S := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha
      · rw [mem_singleton.1 hx]; exact hb
    have hsum : ∑ x ∈ ({a, b} : Finset α), π x = 0 := by rw [sum_pair hab', pa, pb]; rfl
    obtain ⟨g, side, K, h⟩ := rec_ {a, b} hGS (insert_nonempty _ _) (by rw [hsum]; exact Even.zero)
    -- no other conflict remains
    have hnone : ∀ u ∈ S \ {a, b}, ∀ v ∈ S \ {a, b}, ¬ R u v := by
      intro u hu v hv huv
      obtain ⟨hu, huG⟩ := mem_sdiff.1 hu
      obtain ⟨hv, hvG⟩ := mem_sdiff.1 hv
      obtain ⟨c, hc, d, hd, hcd, pc, pd, hcuv⟩ := horient u hu v hv huv
      refine h2 ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, pa, pb, pc, pd, fun e => ?_⟩
      rcases hcuv with h | h
      · exact huG (by rw [← h, ← e]; exact mem_insert_self _ _)
      · exact hvG (by rw [← h, ← e]; exact mem_insert_self _ _)
    have hK : K = ∅ := h.kfree hnone
    have hrep : ∀ z ∈ S, z ∉ ({a, b} : Finset α) → g z ∈ S \ {a, b} := fun z hz hzG =>
      h.rep z (mem_sdiff.2 ⟨hz, hzG⟩)
    have haG : a ∈ ({a, b} : Finset α) := mem_insert_self _ _
    have hne : ∀ z ∈ S, z ∉ ({a, b} : Finset α) → g z ≠ a := fun z hz hzG h' =>
      (mem_sdiff.1 (hrep z hz hzG)).2 (h' ▸ haG)
    refine ⟨fun z => if z ∈ ({a, b} : Finset α) then a else g z, side, {a, b}, hGS, fun z hz => ?_,
      fun r => ?_, fun r => ?_, hsum, card_le_two, fun hf => absurd hab (hf a ha b hb),
      fun u hu v hv huv => ?_⟩
    · split_ifs with hzG
      · exact ha
      · exact (mem_sdiff.1 (hrep z hz hzG)).1
    · by_cases hr : r = a
      · refine (card_le_card fun z hz => ?_).trans (card_le_two.trans (by norm_num) :
          ({a, b} : Finset α).card ≤ 4)
        obtain ⟨hz, hzr⟩ := mem_filter.1 hz
        by_contra hzG
        rw [if_neg hzG, hr] at hzr
        exact hne z hz hzG hzr
      · refine (card_le_card fun z hz => ?_).trans (h.fib r)
        obtain ⟨hz, hzr⟩ := mem_filter.1 hz
        have hzG : z ∉ ({a, b} : Finset α) := fun hzG => hr (by rw [if_pos hzG] at hzr; exact hzr.symm)
        rw [if_neg hzG] at hzr
        exact mem_filter.2 ⟨mem_sdiff.2 ⟨hz, hzG⟩, hzr⟩
    · have e : ∀ c : Bool, (S \ {a, b}).filter (fun z => (if z ∈ ({a, b} : Finset α) then a else g z) = r ∧
          side z = c) = ((S \ {a, b}) \ K).filter fun z => g z = r ∧ side z = c := by
        intro c
        rw [hK, sdiff_empty]
        exact filter_congr fun z hz => by rw [if_neg (mem_sdiff.1 hz).2]
      rw [e true, e false, h.bal r]
    · left
      have hmem : ∀ w ∈ S, ∀ w' ∈ S, R w w' → w ∈ ({a, b} : Finset α) := by
        intro w hw w' hw' hww
        by_contra hwG
        obtain ⟨c, hc, d, hd, hcd, pc, pd, hcw⟩ := horient w hw w' hw' hww
        refine h2 ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, pa, pb, pc, pd, fun e => ?_⟩
        rcases hcw with h' | h'
        · exact hwG (by rw [← h', ← e]; exact haG)
        · -- the other end of the conflict is `a`, so `w` is `b`
          have h'' : R a w := by rw [e, h']; exact hsym _ _ hww
          have := hm a ha w hw b hb h'' hab
          exact hwG (by rw [this]; exact mem_insert_of_mem (mem_singleton_self _))
      exact ⟨hmem u hu v hv huv, hmem v hv u hu (hsym _ _ huv)⟩
  · push Not at h3
    by_cases hS : S = ∅
    · subst hS
      exact ⟨id, fun _ => true, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp⟩
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hS
    have h2le : 1 < S.card := by
      have := even_card_of_signs hπ hev
      have h0 := card_pos.2 ⟨a, ha⟩
      rcases this with ⟨k, hk⟩
      omega
    obtain ⟨b, hb, hab⟩ := exists_mem_ne h2le a
    have hGS : ({a, b} : Finset α) ⊆ S := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha
      · rw [mem_singleton.1 hx]; exact hb
    have hsum : Even (∑ x ∈ ({a, b} : Finset α), π x) := by
      rw [sum_pair hab.symm]
      rcases hπ a ha with h | h <;> rcases hπ b hb with h' | h' <;> rw [h, h'] <;> decide
    obtain ⟨g, side, K, h⟩ := rec_ {a, b} hGS (insert_nonempty _ _) hsum
    refine ⟨_, _, K, halving_add hGS h (r₀ := a) (mem_insert_self _ _)
      (card_le_two.trans (by norm_num)) (fun x => decide (x = a ∨ π a ≠ π b)) ?_
      (fun x hx y hy hxy => absurd hxy (h3 x hx y hy))
      (fun x hx y hy hxy => absurd hxy (h3 x hx y hy)) (hfree _)⟩
    rw [sum_filter, sum_filter, sum_pair hab.symm, sum_pair hab.symm]
    by_cases hs : π a = π b
    · simp [hs, hab]
    · have : π a + π b = 0 := by
        rcases hπ a ha with h | h <;> rcases hπ b hb with h' | h' <;> rw [h, h'] at hs ⊢ <;>
          first | exact absurd rfl hs | rfl
      simp [hs, this]

/-! ## The last draw -/

/-- Groups for the last draw: `x` is taken when the variable of its group `g x` has the value `idx x`. -/
structure Grouping {L : ℕ} (S : Finset α) (π : α → ℤ) (g : α → α) (idx : α → Fin L) : Prop where
  rep : ∀ x ∈ S, g x ∈ S
  fib : ∀ r, (S.filter fun x => g x = r).card ≤ L
  const : ∀ r t t', ∑ x ∈ S.filter (fun x => g x = r ∧ idx x = t), π x =
    ∑ x ∈ S.filter (fun x => g x = r ∧ idx x = t'), π x
  opp : ∀ x ∈ S, ∀ y ∈ S, g x = g y → π x ≠ π y → idx x = idx y
  two : ∀ r t, (S.filter fun x => g x = r ∧ idx x = t).card ≤ 2

lemma grouping_add {L : ℕ} {S G : Finset α} {π : α → ℤ} {g : α → α} {idx : α → Fin L} (hGS : G ⊆ S)
    (h : Grouping (S \ G) π g idx) {r₀ : α} (hr₀ : r₀ ∈ G) (hGL : G.card ≤ L) (σ : α → Fin L)
    (hc : ∀ t t', ∑ x ∈ G.filter (fun x => σ x = t), π x = ∑ x ∈ G.filter (fun x => σ x = t'), π x)
    (ho : ∀ x ∈ G, ∀ y ∈ G, π x ≠ π y → σ x = σ y)
    (h2 : ∀ t, (G.filter fun x => σ x = t).card ≤ 2) :
    Grouping S π (fun x => if x ∈ G then r₀ else g x) (fun x => if x ∈ G then σ x else idx x) := by
  have hrep : ∀ x ∈ S, x ∉ G → g x ∈ S \ G := fun x hx hxG => h.rep x (mem_sdiff.2 ⟨hx, hxG⟩)
  have hne : ∀ x ∈ S, x ∉ G → g x ≠ r₀ := fun x hx hxG h' =>
    (mem_sdiff.1 (hrep x hx hxG)).2 (h' ▸ hr₀)
  refine ⟨fun x hx => ?_, fun r => ?_, fun r t t' => ?_, fun x hx y hy hg hπ => ?_,
    fun r t => ?_⟩
  · split_ifs with hxG
    · exact hGS hr₀
    · exact (mem_sdiff.1 (hrep x hx hxG)).1
  · by_cases hr : r = r₀
    · refine (card_le_card fun x hx => ?_).trans hGL
      obtain ⟨hx, hxr⟩ := mem_filter.1 hx
      by_contra hxG
      rw [if_neg hxG, hr] at hxr
      exact hne x hx hxG hxr
    · refine (card_le_card fun x hx => ?_).trans (h.fib r)
      obtain ⟨hx, hxr⟩ := mem_filter.1 hx
      have hxG : x ∉ G := fun hxG => hr (by rw [if_pos hxG] at hxr; exact hxr.symm)
      rw [if_neg hxG] at hxr
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨hx, hxG⟩, hxr⟩
  · by_cases hr : r = r₀
    · have e : ∀ u : Fin L, S.filter (fun x => (if x ∈ G then r₀ else g x) = r ∧
          (if x ∈ G then σ x else idx x) = u) = G.filter fun x => σ x = u := by
        intro u
        ext x
        simp only [mem_filter]
        constructor
        · rintro ⟨hx, h1, h2⟩
          by_cases hxG : x ∈ G
          · rw [if_pos hxG] at h2; exact ⟨hxG, h2⟩
          · rw [if_neg hxG, hr] at h1
            exact absurd h1 (hne x hx hxG)
        · rintro ⟨hxG, h2⟩
          exact ⟨hGS hxG, by rw [if_pos hxG, hr], by rw [if_pos hxG, h2]⟩
      rw [e t, e t', hc t t']
    · have e : ∀ u : Fin L, S.filter (fun x => (if x ∈ G then r₀ else g x) = r ∧
          (if x ∈ G then σ x else idx x) = u) = (S \ G).filter fun x => g x = r ∧ idx x = u := by
        intro u
        ext x
        simp only [mem_filter, mem_sdiff]
        by_cases hxG : x ∈ G
        · simp [hxG, Ne.symm hr]
        · simp [hxG]
      rw [e t, e t', h.const r t t']
  · by_cases hxG : x ∈ G <;> by_cases hyG : y ∈ G
    · rw [if_pos hxG, if_pos hyG]; exact ho x hxG y hyG hπ
    · rw [if_pos hxG, if_neg hyG] at hg
      exact absurd hg.symm (hne y hy hyG)
    · rw [if_neg hxG, if_pos hyG] at hg
      exact absurd hg (hne x hx hxG)
    · rw [if_neg hxG, if_neg hyG] at hg ⊢
      exact h.opp x (mem_sdiff.2 ⟨hx, hxG⟩) y (mem_sdiff.2 ⟨hy, hyG⟩) hg hπ
  · by_cases hr : r = r₀
    · refine (card_le_card fun x hx => ?_).trans (h2 t)
      obtain ⟨hx, h1, h3⟩ := mem_filter.1 hx
      by_cases hxG : x ∈ G
      · rw [if_pos hxG] at h3; exact mem_filter.2 ⟨hxG, h3⟩
      · rw [if_neg hxG, hr] at h1
        exact absurd h1 (hne x hx hxG)
    · refine (card_le_card fun x hx => ?_).trans (h.two r t)
      obtain ⟨hx, h1, h3⟩ := mem_filter.1 hx
      have hxG : x ∉ G := fun hxG => hr (by rw [if_pos hxG] at h1; exact h1.symm)
      rw [if_neg hxG] at h1 h3
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨hx, hxG⟩, h1, h3⟩

/-- **The design of the last draw.** -/
theorem final_design {L : ℕ} (hL : 2 ≤ L) (π : α → ℤ) :
    ∀ S : Finset α, (∀ x ∈ S, π x = 1 ∨ π x = -1) → (L : ℤ) ∣ ∑ x ∈ S, π x →
      ∃ (g : α → α) (idx : α → Fin L), Grouping S π g idx := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | _ S ih =>
  intro hπ hdvd
  have z : Fin L := ⟨0, by omega⟩
  have rec_ : ∀ G ⊆ S, G.Nonempty → (L : ℤ) ∣ ∑ x ∈ G, π x →
      ∃ (g : α → α) (idx : α → Fin L), Grouping (S \ G) π g idx := by
    intro G hG hne hGd
    refine ih (S \ G) (sdiff_ssubset hG hne) (fun x hx => hπ x (mem_sdiff.1 hx).1) ?_
    have := sum_sdiff (f := π) hG
    have h2 := dvd_sub hdvd hGd
    rwa [← this, add_sub_cancel_right] at h2
  by_cases hS : S = ∅
  · subst hS
    exact ⟨id, fun _ => z, by simp, by simp, by simp, by simp, by simp⟩
  by_cases h1 : ∃ a ∈ S, ∃ b ∈ S, π a ≠ π b
  · obtain ⟨a, ha, b, hb, hab⟩ := h1
    have hne : a ≠ b := fun h => hab (by rw [h])
    have hGS : ({a, b} : Finset α) ⊆ S := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha
      · rw [mem_singleton.1 hx]; exact hb
    have hsum : ∑ x ∈ ({a, b} : Finset α), π x = 0 := by
      rw [sum_pair hne]
      rcases hπ a ha with h | h <;> rcases hπ b hb with h' | h' <;> rw [h, h'] at hab ⊢ <;>
        first | exact absurd rfl hab | rfl
    obtain ⟨g, idx, h⟩ := rec_ {a, b} hGS (insert_nonempty _ _) (by rw [hsum]; exact dvd_zero _)
    refine ⟨_, _, grouping_add hGS h (r₀ := a) (mem_insert_self _ _) (card_le_two.trans hL)
      (fun _ => z) (fun t t' => ?_) (fun _ _ _ _ _ => rfl)
      (fun t => (card_filter_le _ _).trans card_le_two)⟩
    have e : ∀ u : Fin L, ∑ x ∈ ({a, b} : Finset α).filter (fun _ => z = u), π x = 0 := by
      intro u
      by_cases hu : z = u
      · rw [filter_true_of_mem fun _ _ => hu, hsum]
      · rw [filter_false_of_mem fun _ _ => hu, sum_empty]
    rw [e t, e t']
  · push Not at h1
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hS
    have hall : ∀ T ⊆ S, ∑ x ∈ T, π x = T.card * π a := fun T hT => by
      rw [sum_congr rfl fun x hx => h1 x (hT hx) a ha, sum_const, nsmul_eq_mul]
    have hcard : L ∣ S.card := by
      have h2 : (L : ℤ) ∣ (S.card : ℤ) := by
        rw [hall S subset_rfl] at hdvd
        rcases hπ a ha with h | h <;> rw [h] at hdvd
        · simpa using hdvd
        · simpa using hdvd
      exact_mod_cast h2
    have hLS : L ≤ S.card := Nat.le_of_dvd (card_pos.2 ⟨a, ha⟩) hcard
    obtain ⟨G, hGS, hGc⟩ := exists_subset_card_eq hLS
    obtain ⟨b, hb⟩ : G.Nonempty := card_pos.1 (by omega)
    obtain ⟨g, idx, h⟩ := rec_ G hGS ⟨b, hb⟩ (by rw [hall G hGS, hGc]; exact dvd_mul_right _ _)
    have e := G.equivFinOfCardEq hGc
    let σ : α → Fin L := fun x => if hx : x ∈ G then e ⟨x, hx⟩ else z
    have hσ : ∀ u : Fin L, G.filter (fun x => σ x = u) = {(e.symm u).1} := by
      intro u
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hx, hxu⟩
        simp only [σ, dif_pos hx] at hxu
        rw [← hxu, Equiv.symm_apply_apply]
      · rintro rfl
        refine ⟨(e.symm u).2, ?_⟩
        simp only [σ, dif_pos (e.symm u).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine ⟨_, _, grouping_add hGS h (r₀ := b) hb (by omega) σ (fun t t' => ?_)
      (fun x hx y hy hxy => absurd ((h1 x (hGS hx) a ha).trans (h1 y (hGS hy) a ha).symm) hxy)
      (fun t => by rw [hσ]; exact (card_singleton _).le.trans (by norm_num))⟩
    rw [hσ, hσ, sum_singleton, sum_singleton, h1 _ (hGS (e.symm t).2) a ha,
      h1 _ (hGS (e.symm t').2) a ha]

end Combined.Proofs.Cr
