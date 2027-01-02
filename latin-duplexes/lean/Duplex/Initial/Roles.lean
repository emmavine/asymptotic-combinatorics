module

public import Duplex.Initial.Stuck

@[expose] public section

/-!
# The theorem of roles

A star of a centre is the set of its tokens at one central letter; it is active if one of them is rare. If the number of active stars is
not one, each active star gives one rare token to another active star. A star which still has a rare token is treated together with the
token which it receives; otherwise this received token is kept. All the other tokens are replaced at the end.
-/

namespace Duplex.Initial
open Finset
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Exchange.Table V Cell n}

/-- A permutation which moves exactly the active types. -/
theorem exists_turn (S : Finset (Fin 3)) (h : #S ≠ 1) : ∃ π : Equiv.Perm (Fin 3), ∀ t, π t ≠ t ↔ t ∈ S := by
  revert S
  decide

namespace Roles

variable (D : Roles B) {A : Type} [AddCommGroup A] (κ : Cell → A) (T N : ℕ)

/-- The roles which have a token of type `t`. -/
def at_ (t : Fin 3) : Finset V := {v ∈ D.X | B.ty v ≠ t}

/-- The types of the active stars. -/
def active (f : Cell) : Finset (Fin 3) := {t | ∃ v ∈ D.at_ t, D.Rare κ T (tok B f t v)}

/-- The other roles of a star. -/
def rest (t : Fin 3) (v g : V) : List V := (((D.at_ t).erase g).erase v).toList

/-- The excluded centres. -/
def excluded : Finset Cell :=
  ({p | p.1 ≠ p.2} : Finset (Fin 3 × Fin 3)).biUnion fun p => (D.at_ p.1 ×ˢ (D.at_ p.2 ×ˢ D.X)).biUnion fun q =>
    D.stuck κ T N p.1 p.2 q.1 q.2.1 (D.rest p.1 q.1 q.2.2)

variable {D κ T N}

theorem mem_at {t : Fin 3} {v : V} : v ∈ D.at_ t ↔ v ∈ D.X ∧ B.ty v ≠ t := mem_filter

theorem mem_cls {v : V} {a : A} {e : Cell} : e ∈ D.cls κ v a ↔ e ∈ D.R ∧ D.ρ e = v ∧ κ e = a := mem_filter

theorem mem_active {f : Cell} {t : Fin 3} : t ∈ D.active κ T f ↔ ∃ v ∈ D.at_ t, D.Rare κ T (tok B f t v) := by simp [active]

theorem card_excluded (hN : N ≤ T) [Fintype A] :
    #(D.excluded κ T N) ≤ 9 * (#D.X ^ 3 * ((2 + #D.X) * (Fintype.card A * T ^ 2))) := by
  have h0 : ∀ t, #(D.at_ t) ≤ #D.X := fun t => card_filter_le _ _
  refine (card_biUnion_le_card_mul _ _ (#D.X ^ 3 * ((2 + #D.X) * (Fintype.card A * T ^ 2))) fun p hp => ?_).trans
    (Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp)))
  refine (card_biUnion_le_card_mul _ _ ((2 + #D.X) * (Fintype.card A * T ^ 2)) fun q hq => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨h1, h2⟩ := mem_product.mp hq
    obtain ⟨h2, h3⟩ := mem_product.mp h2
    obtain ⟨a1, a2⟩ := mem_at.mp h1
    obtain ⟨b1, b2⟩ := mem_at.mp h2
    refine (card_stuck hN (mem_filter.mp hp).2 a1 a2 b1 b2 _ fun w hw => ?_).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _))
    · exact mem_at.mp (mem_of_mem_erase (mem_of_mem_erase (mem_toList.mp hw)))
    · rw [rest, length_toList]
      exact ((card_erase_le).trans card_erase_le).trans (h0 _)
  · rw [card_product, card_product]
    calc _ ≤ #D.X * (#D.X * #D.X) := Nat.mul_le_mul (h0 _) (Nat.mul_le_mul_right _ (h0 _))
      _ = _ := by ring

/-- The role of a cell and its value. -/
def mark (D : Roles B) (κ : Cell → A) (e : Cell) : Multiset V × A := ({D.ρ e}, κ e)

theorem sum_mark (P : Finset Cell) : ∑ e ∈ P, D.mark κ e = (P.val.map D.ρ, ∑ e ∈ P, κ e) := by
  induction P using Finset.induction_on with
  | empty => simp only [sum_empty, empty_val, Multiset.map_zero]; rfl
  | insert e P he ih =>
    rw [sum_insert he, ih, sum_insert he, insert_val_of_notMem he, Multiset.map_cons, mark, Prod.mk_add_mk, Multiset.singleton_add]

/-- All the tokens of one star. -/
def star (D : Roles B) (κ : Cell → A) (f : Cell) (t : Fin 3) : Multiset V × A := ∑ v ∈ D.at_ t, D.mark κ (tok B f t v)

theorem Ordinary.mark_eq {f : Cell} (hf : D.Ordinary f) {t : Fin 3} {v : V} (hv : v ∈ D.at_ t) :
    D.mark κ (tok B f t v) = ({v}, κ (tok B f t v)) := by
  rw [mark, hf.role (mem_at.mp hv).1 (mem_at.mp hv).2]

theorem Ordinary.sum_eq {f : Cell} (hf : D.Ordinary f) {t : Fin 3} {W : Finset V} (hW : W ⊆ D.at_ t) :
    ∑ v ∈ W, D.mark κ (tok B f t v) = (W.val, ∑ v ∈ W, κ (tok B f t v)) := by
  rw [sum_congr rfl fun v hv => hf.mark_eq (hW hv)]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum, Finset.sum_multiset_singleton]
  · rw [Prod.snd_sum]

/-- **One star.** It gives the tokens of the roles `G` and receives the cells `H`; some of these are kept, and the rest is flexible. -/
theorem star_step (hN : N < T) {f : Cell} (hf : D.Ordinary f) (hb : f ∉ D.excluded κ T N) {t j : Fin 3} {G H : Finset V}
    (hG : (t ∈ D.active κ T f ∧ t ≠ j ∧ (∃ g ∈ D.at_ t, G = {g}) ∧ ∃ h ∈ D.at_ j, H = {h} ∧ D.Rare κ T (tok B f j h)) ∨
      (t ∉ D.active κ T f ∧ G = ∅ ∧ H = ∅)) :
    ∃ K ⊆ H.image (tok B f j), ∃ s : Multiset V × A, D.Flex κ N s.1 s.2 ∧
      s + ∑ e ∈ K, D.mark κ e = ∑ v ∈ D.at_ t \ G, D.mark κ (tok B f t v) + ∑ v ∈ H, D.mark κ (tok B f j v) := by
  have common : ∀ W ⊆ D.at_ t, (∀ v ∈ W, ¬ D.Rare κ T (tok B f t v)) →
      D.Flex κ N (∑ v ∈ W, D.mark κ (tok B f t v)).1 (∑ v ∈ W, D.mark κ (tok B f t v)).2 := fun W hW h => by
    rw [Prod.fst_sum, Prod.snd_sum]
    exact flex_sum W _ _ fun v hv => flex_single hN (h v hv)
  rcases hG with ⟨-, htj, ⟨g, hg, rfl⟩, h, hh, rfl, hr⟩ | ⟨ht, rfl, rfl⟩
  · by_cases hc : ∃ v ∈ D.at_ t \ {g}, D.Rare κ T (tok B f t v)
    · obtain ⟨v, hv, hv'⟩ := hc
      obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
      have h1 : D.Flex κ N ((D.rest t v g : Multiset V) + (v ::ₘ {h})) (total B κ f t j v h (D.rest t v g)) := by
        by_contra h1
        refine hb (mem_biUnion.mpr ⟨(t, j), mem_filter.mpr ⟨mem_univ _, htj⟩, mem_biUnion.mpr ⟨(v, h, g), ?_, ?_⟩⟩)
        · exact mem_product.mpr ⟨hv1, mem_product.mpr ⟨hh, (mem_at.mp hg).1⟩⟩
        · exact mem_filter.mpr ⟨mem_univ _, hf, hv', hr, h1⟩
      refine ⟨∅, empty_subset _, (_, _), h1, ?_⟩
      rw [sum_empty, add_zero, sdiff_singleton_eq_erase, ← insert_erase (mem_erase.mpr ⟨fun h => hv2 (mem_singleton.mpr h), hv1⟩),
        sum_insert (notMem_erase _ _), sum_singleton, hf.sum_eq ((erase_subset _ _).trans (erase_subset _ _)), hf.mark_eq hv1,
        hf.mark_eq hh]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, rest, coe_toList]
        rw [← Multiset.singleton_add]
        abel
      · simp only [Prod.snd_add, rest, total, sum_map_toList]
        abel
    · push Not at hc
      refine ⟨_, subset_rfl, _, common _ sdiff_subset hc, ?_⟩
      rw [image_singleton, sum_singleton, sum_singleton]
  · refine ⟨∅, empty_subset _, _, common (D.at_ t \ ∅) sdiff_subset fun v hv hr => ht ?_, ?_⟩
    swap
    · rw [sum_empty, sum_empty]
    exact mem_filter.mpr ⟨mem_univ _, v, (mem_sdiff.mp hv).1, hr⟩

theorem count_star (v : V) (hv : v ∈ D.X) : Multiset.count v (∑ t, (D.at_ t).val) = 2 := by
  have h1 (t : Fin 3) : Multiset.count v (D.at_ t).val = if B.ty v ≠ t then 1 else 0 := by
    by_cases h : B.ty v ≠ t
    · rw [if_pos h]
      exact Multiset.count_eq_one_of_mem (D.at_ t).nodup (mem_at.mpr ⟨hv, h⟩)
    · rw [if_neg h]
      exact Multiset.count_eq_zero_of_notMem fun h2 => h (mem_at.mp h2).2
  rw [Multiset.count_sum', sum_congr rfl fun t _ => h1 t]
  generalize B.ty v = i
  revert i
  decide

theorem card_role (P : Finset Cell) (v : V) : #{e ∈ P | D.ρ e = v} = Multiset.count v (P.val.map D.ρ) := by
  rw [Multiset.count_map, card_def, filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

/-- **The theorem of roles.** Off few centres, the tokens of an ordinary centre can be replaced at the end, except for at most three of
them, if the number of active stars is not one. -/
theorem exists_fill (hN : N < T) {f : Cell} (hf : D.Ordinary f) (hb : f ∉ D.excluded κ T N) (ha : #(D.active κ T f) ≠ 1) :
    ∃ K : Finset Cell, #K ≤ 3 ∧ (∀ e ∈ K, ∃ t, ∃ v ∈ D.at_ t, e = tok B f t v) ∧
      ∀ W : Finset V, #W + 6 * #D.X + 6 ≤ N → (∀ e ∈ K, ∀ w ∈ B.A e, w ∉ W) →
        ∃ P ⊆ D.R, K ⊆ P ∧ (∀ v ∈ D.X, #{e ∈ P | D.ρ e = v} = 2) ∧ D.Clean P W ∧
          ∑ e ∈ P, κ e = ∑ t, ∑ v ∈ D.at_ t, κ (tok B f t v) := by
  obtain ⟨π, hπ⟩ := exists_turn _ ha
  have h1 : ∀ t, ∃ G : Finset V, (t ∈ D.active κ T f ∧ ∃ g ∈ D.at_ t, G = {g} ∧ D.Rare κ T (tok B f t g)) ∨
      (t ∉ D.active κ T f ∧ G = ∅) := fun t => by
    by_cases h : t ∈ D.active κ T f
    · obtain ⟨g, hg, hr⟩ := (mem_filter.mp h).2
      exact ⟨{g}, .inl ⟨h, g, hg, rfl, hr⟩⟩
    · exact ⟨∅, .inr ⟨h, rfl⟩⟩
  choose G hG using h1
  have hsub : ∀ t, G t ⊆ D.at_ t := fun t => by
    rcases hG t with ⟨-, g, hg, h, -⟩ | ⟨-, h⟩
    · rw [h]; exact singleton_subset_iff.mpr hg
    · rw [h]; exact empty_subset _
  have hcard : ∀ t, #(G t) ≤ 1 := fun t => by
    rcases hG t with ⟨-, g, hg, h, -⟩ | ⟨-, h⟩ <;> simp [h]
  have h2 : ∀ t, ∃ K ⊆ (G (π t)).image (tok B f (π t)), ∃ s : Multiset V × A, D.Flex κ N s.1 s.2 ∧
      s + ∑ e ∈ K, D.mark κ e = ∑ v ∈ D.at_ t \ G t, D.mark κ (tok B f t v) + ∑ v ∈ G (π t), D.mark κ (tok B f (π t) v) := fun t => by
    refine star_step hN hf hb ?_
    rcases hG t with ⟨h3, g, hg, h4, -⟩ | ⟨h3, h4⟩
    · have h5 := (hπ t).mpr h3
      rcases hG (π t) with ⟨h6, h, hh, h7, h8⟩ | ⟨h6, -⟩
      · exact .inl ⟨h3, h5.symm, ⟨g, hg, h4⟩, h, hh, h7, h8⟩
      · exact (h6 ((hπ _).mp fun h => h5 (π.injective h))).elim
    · have h5 : π t = t := by
        by_contra h
        exact h3 ((hπ t).mp h)
      exact .inr ⟨h3, h4, by rw [h5, h4]⟩
  choose K hK s hs hsum using h2
  have hK' : ∀ t, ∀ e ∈ K t, ∃ v ∈ D.at_ (π t), e = tok B f (π t) v := fun t e he => by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (hK t he)
    exact ⟨v, hsub _ hv, rfl⟩
  have hKR : univ.biUnion K ⊆ D.R := fun e he => by
    obtain ⟨t, -, he⟩ := mem_biUnion.mp he
    obtain ⟨v, hv, rfl⟩ := hK' t e he
    exact hf.good _ v (mem_at.mp hv).1 (mem_at.mp hv).2
  have hap : ∀ t t', t ≠ t' → ∀ e ∈ K t, ∀ e' ∈ K t', ∀ w ∈ B.A e, w ∈ B.A e' → w ∈ D.X := fun t t' hne e he e' he' => by
    obtain ⟨v, hv, rfl⟩ := hK' t e he
    obtain ⟨v', hv', rfl⟩ := hK' t' e' he'
    exact hf.apart _ _ (fun h => hne (π.injective h)) v (mem_at.mp hv).1 (mem_at.mp hv).2 v' (mem_at.mp hv').1 (mem_at.mp hv').2
  have hdis : ∀ t ∈ (univ : Finset (Fin 3)), ∀ t' ∈ (univ : Finset (Fin 3)), t ≠ t' → Disjoint (K t) (K t') := fun t _ t' _ hne =>
    disjoint_left.mpr fun e he he' => by
      obtain ⟨w, hw, hX⟩ := exists_out (hKR (mem_biUnion.mpr ⟨t, mem_univ _, he⟩))
      exact hX (hap t t' hne e he e he' w hw hw)
  have hKcard : ∀ t, #(K t) ≤ 1 := fun t => ((card_le_card (hK t)).trans card_image_le).trans (hcard _)
  have hK3 : #(univ.biUnion K) ≤ 3 := (card_biUnion_le_card_mul _ _ 1 fun t _ => hKcard t).trans (by simp)
  have h3 : ∑ t, s t + ∑ e ∈ univ.biUnion K, D.mark κ e = ∑ t, star D κ f t := by
    rw [sum_biUnion hdis, ← sum_add_distrib, sum_congr rfl fun t _ => hsum t, sum_add_distrib,
      Equiv.sum_comp π fun t => ∑ v ∈ G t, D.mark κ (tok B f t v), ← sum_add_distrib]
    exact sum_congr rfl fun t _ => sum_sdiff (hsub t)
  have h4 : ∑ t, star D κ f t = (∑ t, (D.at_ t).val, ∑ t, ∑ v ∈ D.at_ t, κ (tok B f t v)) := by
    rw [sum_congr rfl fun t _ => show star D κ f t = _ from hf.sum_eq (κ := κ) (subset_refl (D.at_ t))]
    exact Prod.ext (Prod.fst_sum) (Prod.snd_sum)
  refine ⟨univ.biUnion K, hK3, fun e he => ?_, fun W hW hKW => ?_⟩
  · obtain ⟨t, -, he⟩ := mem_biUnion.mp he
    exact ⟨_, hK' t e he⟩
  have h5 : (∑ t, s t).1.card ≤ 3 * #D.X := by
    have h6 := congrArg (fun x : Multiset V × A => x.1.card) (h3.trans h4)
    simp only [Prod.fst_add, Multiset.card_add, Multiset.card_sum] at h6
    have h7 : ∑ t, (D.at_ t).val.card ≤ 3 * #D.X := (sum_le_card_nsmul _ _ (#D.X) fun t _ => card_filter_le _ _).trans (by simp)
    omega
  have h6 : D.Flex κ N (∑ t, s t).1 (∑ t, s t).2 := by
    rw [Prod.fst_sum, Prod.snd_sum]
    exact flex_sum univ _ _ fun t _ => hs t
  have h7 := (card_union_le W (D.out (univ.biUnion K))).trans (Nat.add_le_add_left (card_out hKR) _)
  obtain ⟨P, h8, h9, h10, h11⟩ := h6 (W ∪ D.out (univ.biUnion K)) (by omega)
  have h12 : D.Clean (univ.biUnion K) W := by
    refine ⟨fun e he w hw _ => hKW e he w hw, fun e he e' he' hne => ?_⟩
    obtain ⟨t, -, he⟩ := mem_biUnion.mp he
    obtain ⟨t', -, he'⟩ := mem_biUnion.mp he'
    by_cases htt : t = t'
    · subst htt
      exact (hne (card_le_one.mp (hKcard t) e he e' he')).elim
    · exact hap t t' htt e he e' he'
  obtain ⟨h13, h14⟩ := h12.union hKR h10
  have h15 : ∑ e ∈ univ.biUnion K ∪ P, D.mark κ e = (∑ t, (D.at_ t).val, ∑ t, ∑ v ∈ D.at_ t, κ (tok B f t v)) := by
    rw [← h4, ← h3, sum_union h13, sum_mark P, h9, h11, add_comm]
  rw [sum_mark] at h15
  refine ⟨_, union_subset hKR h8, subset_union_left, fun v hv => ?_, h14, congrArg Prod.snd h15⟩
  rw [card_role, show Multiset.map D.ρ _ = _ from congrArg Prod.fst h15, count_star v hv]

end Roles

end

end Duplex.Initial
