module

public import RuskeySavage.Levels.ChoiceOnSectors

@[expose] public section

/-!
# Hypotheses (i) to (iv) of the choice theorem for the sectors

`sys_data`: (i) to (iii), with the exponents `a/2`, `1`, `5`. `sys_bal`: (iv), exact balance of each sector in every
state.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ} {k : ℕ}

/-- `mem_filter` for any instance. -/
lemma mem_filter_i {γ : Type*} {S : Finset γ} {p : γ → Prop} {_ : DecidablePred p} {x : γ} :
    x ∈ S.filter p ↔ x ∈ S ∧ p x := mem_filter

section Main

variable {ι : Type} [Fintype ι] [NeZero k] {a B C t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool}
  {A : V n → Finset (V n)} {pa pb : ι → Place n} {R : RoleSys ι (Bool × Bool) k} {N₁ : ℕ} {c : ℝ}
  {pc : Place n → ι} {sn : Place n → Bool}
  (hQ : Prep a B C t₁ t₄ k M o P W Prot priv A pa pb R N₁ c) (hc : Coords P pa pb pc sn)

/-- Two active vertices above the same place are equal. -/
lemma von_uniq {ω : R.Pr.Outcome} {u v : Vx o P k} (hu : Von R pc sn ω u) (hv : Von R pc sn ω v)
    (h : u.1.2 = v.1.2) : u = v := by
  unfold Von PlRole at hu hv
  rw [h] at hu
  have h1 := need_inj (hu.symm.trans hv)
  have h2 : u.1.1 = v.1.1 := sec_uniq h1 (by rw [← u.2.2, ← v.2.2, h])
  exact Subtype.ext (Prod.ext h2 h)

/-- Sum of the demands of a set of vertices: number of active vertices. -/
lemma sum_dem (S : Finset (Vx o P k)) (ω : R.Pr.Outcome) :
    ∑ u ∈ S, 1 / (2 * (k : ℝ)) * sL R pc sn u ω = (S.filter fun u => Von R pc sn ω u).card := by
  rw [sum_congr rfl fun u _ => sL_cases u ω, sum_boole]

include hQ hc

/-- **(i) to (iii).** -/
theorem sys_data (hk : 2 ≤ k) (hn : 1 ≤ n) (d1 : (2 * k : ℝ) ≤ n)
    (d2 : 2 * k * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2))) (d3 : (2 * n : ℝ) ≤ (n : ℝ) ^ (5 : ℝ))
    (d4 : (8 * k : ℝ) ≤ (n : ℝ) ^ (5 : ℝ)) (d5 : (2 * N₁ : ℝ) ≤ 5 * (1 + Real.log n) ^ (5 : ℝ))
    (d6 : (8 * k * N₁ : ℝ) ≤ (n : ℝ) ^ (5 : ℝ)) :
    ChoiceData (a / 2) 1 5 (sSys o P R pc sn W).pos (sSys o P R pc sn W).E (sSys o P R pc sn W).Y
      (sSys o P R pc sn W).Pr (sSys o P R pc sn W).ix (sSys o P R pc sn W).el (sSys o P R pc sn W).cc := by
  have h0 := k_pos (k := k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hW := hQ.wire
  have hYn : ∀ e, 0 ≤ sY o P k W e := by
    intro e
    induction e using Sym2.ind with
    | h u v => rw [sY_mk]; split_ifs; exacts [div_nonneg (hW.nonneg _) (by positivity), le_rfl]
  have hne : ∀ u v : Vx o P k, sY o P k W s(u, v) ≠ 0 → u.1.1 = v.1.1 ∧ W s(u.1.2, v.1.2) ≠ 0 := by
    intro u v h
    rw [sY_mk] at h
    split_ifs at h with h1
    · exact ⟨h1, fun h' => h (by rw [h', zero_div])⟩
    · exact absurd rfl h
  have hE : ∀ e, e ∈ (sSys o P R pc sn W).E ↔ sY o P k W e ≠ 0 := fun e =>
    ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
  have hadj : ∀ u v : Vx o P k, sY o P k W s(u, v) ≠ 0 → (Q n).Adj u.1.2.1 v.1.2.1 := fun u v h =>
    (mem_freeE.1 (freeHor_free (hW.link _ _ (hne u v h).2).2.2.1)).1
  -- groups and places
  have hG : ∀ g : R.Pr.ι, ∃ G : Finset ι, (∀ x, R.ix x = g → x ∈ G) ∧ G.card ≤ N₁ := fun g =>
    ⟨_, fun x hx => mem_filter_i.2 ⟨mem_univ x, hx⟩, hQ.role.small g⟩
  choose G hG1 hG2 using hG
  have hgrp : ∀ (g : R.Pr.ι), (G g ×ˢ (univ : Finset Bool)).card ≤ 2 * N₁ := by
    intro g
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
    exact Nat.mul_le_mul_left 2 (hG2 g)
  have hplace : ∀ u v : Vx o P k, (pc u.1.2, sn u.1.2) = (pc v.1.2, sn v.1.2) → u.1.2 = v.1.2 := by
    intro u v h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only at h1 h2
    rw [← hc.eq _ u.2.1, ← hc.eq _ v.2.1, h1, h2]
  refine
    { pos_law := hQ.role.pos_law, edges := fun u v h => hadj u v ((hE _).1 h), degree := fun u => ?_
      copies := fun x => ?_, weight := ⟨hYn, fun e he => by by_contra h; exact he ((hE e).2 h)⟩
      deg_low := fun u => ?_, quot := fun u v => ?_, el_dep := fun u => sL_dep hQ u
      el_nonneg := fun u ω => ?_, el_mean := fun u => sL_mean hQ u, dem_low := fun u ω => ?_
      dem_pos := fun x ω => ?_, dem_var := fun g ω => ?_, var_card := fun g => ?_, cc_eq := fun u v h => ?_
      cc_off := fun e he => if_neg fun h => h he, cc_ne := fun u v h => ?_ }
  · -- degrees of the graph
    refine le_trans ?_ d3
    have h1 : deg (sSys o P R pc sn W).E u ≤ 2 * n := by
      unfold deg
      refine (card_le_card (t := (univ.filter fun v => sY o P k W s(u, v) ≠ 0).image fun v => s(u, v))
        fun e he => ?_).trans (card_image_le.trans ?_)
      · obtain ⟨h1, h2⟩ := mem_filter_i.1 he
        obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.1 h2
        exact mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, (hE _).1 h1⟩, rfl⟩
      calc _ ≤ ((univ : Finset (Fin n × Bool)).image fun q => ((fl q.1 u.1.2.1, q.2) : Place n)).card := by
            refine card_le_card_of_injOn (fun v => v.1.2) (fun v hv => ?_) fun v hv v' hv' h => ?_
            · obtain ⟨i, hi⟩ := adj_iff_flip.1 (hadj u v (mem_filter.1 (mem_coe.1 hv)).2)
              exact mem_coe.2 (mem_image.2 ⟨(i, v.1.2.2), mem_univ _, Prod.ext hi.symm rfl⟩)
            · have g1 := (hne u v (mem_filter.1 (mem_coe.1 hv)).2).1
              have g2 := (hne u v' (mem_filter.1 (mem_coe.1 hv')).2).1
              exact Subtype.ext (Prod.ext (g1.symm.trans g2) h)
        _ ≤ _ := card_image_le
        _ = 2 * n := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    exact_mod_cast h1
  · refine le_trans ?_ d4
    have h1 : (univ.filter fun u : Vx o P k => u.1.2.1 = x).card ≤ 8 * k := by
      calc _ ≤ (univ : Finset (Sct k × Bool)).card := by
            refine card_le_card_of_injOn (fun u => (u.1.1, u.1.2.2)) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
            intro u hu v hv h
            obtain ⟨g1, g2⟩ := Prod.ext_iff.1 h
            exact Subtype.ext (Prod.ext g1 (Prod.ext ((mem_filter.1 (mem_coe.1 hu)).2.trans
              (mem_filter.1 (mem_coe.1 hv)).2.symm) g2))
        _ = 8 * k := by
            rw [card_univ]; simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card]; ring
    refine le_trans ((Nat.cast_le (α := ℝ)).2 (le_trans (card_filter_mono _ fun u _ h => h) h1)) ?_
    push_cast; exact le_rfl
  · show (n : ℝ) ^ (-(1 : ℝ)) ≤ wdeg (sY o P k W) u
    rw [sY_deg hQ, Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) d1
  · show sY o P k W s(u, v) ≤ (n : ℝ) ^ (-(a / 2)) * (wdeg (sY o P k W) u * wdeg (sY o P k W) v)
    rw [sY_deg hQ, sY_deg hQ, sY_mk]
    have h1 : (0 : ℝ) ≤ (n : ℝ) ^ (-(a / 2)) := Real.rpow_nonneg hn0.le _
    split_ifs
    · have h2 := hW.max_le s(u.1.2, v.1.2)
      have h3 : 2 * k * W s(u.1.2, v.1.2) ≤ (n : ℝ) ^ (-(a / 2)) :=
        (mul_le_mul_of_nonneg_left h2 (by positivity)).trans d2
      rw [one_div_mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · positivity
  · show 0 ≤ sL R pc sn u ω
    unfold sL; split_ifs <;> positivity
  · show wdeg (sY o P k W) u * sL R pc sn u ω = 0 ∨ (n : ℝ) ^ (-(1 : ℝ)) ≤ wdeg (sY o P k W) u * sL R pc sn u ω
    rw [sY_deg hQ]
    have h9 := sL_cases (R := R) (pc := pc) (sn := sn) u ω
    by_cases hv : Von R pc sn ω u
    · refine Or.inr (le_trans ?_ (le_of_eq (h9.trans (if_pos hv)).symm))
      rw [Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    · exact Or.inl (h9.trans (if_neg hv))
  · -- at most two active vertices at each position
    have h1 : ∀ u : Vx o P k, wdeg (sY o P k W) u * sL R pc sn u ω = 1 / (2 * (k : ℝ)) * sL R pc sn u ω :=
      fun u => by rw [sY_deg hQ]
    refine (le_of_eq ((sum_congr rfl fun u _ => h1 u).trans (sum_dem _ ω))).trans ?_
    have h2 : ((univ.filter fun u : Vx o P k => (sSys o P R pc sn W).pos u = x).filter
        fun u => Von R pc sn ω u).card ≤ 2 := by
      calc _ ≤ (univ : Finset Bool).card := by
            refine card_le_card_of_injOn (fun u => u.1.2.2) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
            intro u hu v hv h
            obtain ⟨g1, g2⟩ := mem_filter.1 (mem_coe.1 hu)
            obtain ⟨g3, g4⟩ := mem_filter.1 (mem_coe.1 hv)
            exact von_uniq g2 g4 (Prod.ext ((mem_filter.1 g1).2.trans (mem_filter.1 g3).2.symm) h)
        _ = 2 := by simp
    have h3 : (((univ.filter fun u : Vx o P k => (sSys o P R pc sn W).pos u = x).filter
        fun u => Von R pc sn ω u).card : ℝ) ≤ 2 := by exact_mod_cast h2
    linarith
  · have h1 : ∀ u : Vx o P k, wdeg (sY o P k W) u * sL R pc sn u ω = 1 / (2 * (k : ℝ)) * sL R pc sn u ω :=
      fun u => by rw [sY_deg hQ]
    refine (le_of_eq ((sum_congr rfl fun u _ => h1 u).trans (sum_dem _ ω))).trans (le_trans ?_ d5)
    have h2 : ((univ.filter fun u : Vx o P k => (sSys o P R pc sn W).ix u = g).filter
        fun u => Von R pc sn ω u).card ≤ 2 * N₁ := by
      refine le_trans (card_le_card_of_injOn (fun u => (pc u.1.2, sn u.1.2)) (fun u hu => ?_)
        fun u hu v hv h => ?_) (hgrp g)
      · obtain ⟨g1, -⟩ := mem_filter.1 (mem_coe.1 hu)
        exact mem_coe.2 (mem_product.2 ⟨hG1 g _ (mem_filter_i.1 g1).2, mem_univ _⟩)
      · exact von_uniq (mem_filter.1 (mem_coe.1 hu)).2 (mem_filter.1 (mem_coe.1 hv)).2 (hplace u v h)
    exact_mod_cast h2
  · refine le_trans ?_ d6
    have h1 : (univ.filter fun u : Vx o P k => R.ix (pc u.1.2) = g).card ≤ 8 * k * N₁ := by
      calc _ ≤ ((univ : Finset (Sct k)) ×ˢ (G g ×ˢ (univ : Finset Bool))).card := by
            refine card_le_card_of_injOn (fun u => (u.1.1, (pc u.1.2, sn u.1.2))) (fun u hu => ?_)
              fun u hu v hv h => ?_
            · exact mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_product.2 ⟨hG1 g _
                (mem_filter_i.1 (mem_coe.1 hu)).2, mem_univ _⟩⟩)
            · obtain ⟨g1, g2⟩ := Prod.ext_iff.1 h
              exact Subtype.ext (Prod.ext g1 (hplace u v g2))
        _ ≤ 4 * k * (2 * N₁) := by
            rw [card_product, card_univ]
            refine Nat.mul_le_mul (le_of_eq ?_) (hgrp g)
            simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card]; ring
        _ = 8 * k * N₁ := by ring
    refine le_trans ((Nat.cast_le (α := ℝ)).2 (le_trans (card_filter_mono _ fun u _ h => h) h1)) ?_
    push_cast; exact le_rfl
  · have h1 : sC R pc sn W s(u, v) = R.Pr.expect (fun ω => sL R pc sn u ω * sL R pc sn v ω) := if_pos h
    exact ⟨h1, by rw [show (sSys o P R pc sn W).cc s(u, v) = _ from h1]; exact (sC_bounds hQ hc hk h).1⟩
  · by_contra hix
    refine h ?_
    show sC R pc sn W s(u, v) = 1
    by_cases h1 : sY o P k W s(u, v) = 0
    · exact if_neg fun h' => h' h1
    · exact (if_pos h1).trans ((sC_bounds hQ hc hk h1).2.2 hix)

end Main

end Combined.Lev
