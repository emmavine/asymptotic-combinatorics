module

public import TwoFactorizations.TaylorCountMain

/-!
# The number of 2-factors which contain a given graph: matchings, and the theorem
-/

@[expose] public section

namespace TwoFactorizations.Taylor

open Finset
open TwoFactorizations.TFC
open scoped Classical

noncomputable section

variable {N : ℕ}

lemma D1_eq_of_le_one {H : SimpleGraph (Fin N)} (hd : ∀ z, nb H z ≤ 1) {z : Fin N} : z ∈ D1 H ↔ nb H z = 1 := by
  rw [mem_D1]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (univ.filter (H.Adj z)).card from by unfold nb at h; omega)
  have hy' : H.Adj z y := by simpa using hy
  exact ⟨y, hy', le_antisymm (hd y) (nb_pos hy'.symm)⟩

lemma D1'_eq_of_le_one {H : SimpleGraph (Fin N)} (hd : ∀ z, nb H z ≤ 1) : D1' H = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨_, y, _, h⟩ := mem_D1'.1 hz
  have := hd y; omega

lemma D2_eq_of_le_one {H : SimpleGraph (Fin N)} (hd : ∀ z, nb H z ≤ 1) : D2 H = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have := mem_D2.1 hz; have := hd z; omega

lemma nbr_mem {S : Finset (Fin N)} {F : SimpleGraph (Fin N)} (hF : F ∈ Tg S) {a b : Fin N} (h : F.Adj a b) : b ∈ S := by
  by_contra hb; exact not_adj_of hF hb a h.symm

lemma case_edge {S : Finset (Fin N)} {H : SimpleGraph (Fin N)} (hd : ∀ z, nb H z ≤ 1)
    (hS : ∀ z ∉ S, nb H z = 0) {x u : Fin N} (hxu : H.Adj x u)
    (ih : ∀ (S' : Finset (Fin N)) (K : SimpleGraph (Fin N)), S'.card < S.card → (∀ z, nb K z ≤ 2) →
      (∀ z ∉ S', nb K z = 0) → Good S' K) : Good S H := by
  have h1 := hxu.ne
  have memS : ∀ z y, H.Adj z y → z ∈ S := fun z y h => by
    by_contra hz; exact (nb_pos h).ne' (hS z hz)
  have hxS := memS _ _ hxu
  have huS := memS _ _ hxu.symm
  have nx : nb H x = 1 := le_antisymm (hd x) (nb_pos hxu)
  have nu : nb H u = 1 := le_antisymm (hd u) (nb_pos hxu.symm)
  set K : SimpleGraph (Fin N) := H \ SimpleGraph.fromEdgeSet {s(x, u)} with hK
  have Kadj : ∀ a b, K.Adj a b ↔ H.Adj a b ∧ ¬s(a, b) = s(x, u) := fun a b => by
    rw [hK, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    exact and_congr_right fun h => not_congr ⟨fun h' => h'.1, fun h' => ⟨h', h.ne⟩⟩
  have kx : ∀ y, ¬K.Adj x y := fun y h => by
    obtain ⟨a, b⟩ := (Kadj x y).1 h
    exact b (by rw [nb_one nx hxu a])
  have ku : ∀ y, ¬K.Adj u y := fun y h => by
    obtain ⟨a, b⟩ := (Kadj u y).1 h
    exact b (by rw [nb_one nu hxu.symm a, Sym2.eq_swap])
  have nKx : nb K x = 0 := nb_eq_zero.2 kx
  have nKu : nb K u = 0 := nb_eq_zero.2 ku
  have nKz : ∀ z, z ≠ x → z ≠ u → nb H z = nb K z := fun z b1 b2 => nb_congr fun y => by
    rw [Kadj, Sym2.eq_iff]; tauto
  have hdK : ∀ z, nb K z ≤ 1 := fun z => (nb_mono sdiff_le z).trans (hd z)
  set S0 := S.erase x with hS0
  have hx0 : x ∉ S0 := notMem_erase x S
  have hu0 : u ∈ S0 := mem_erase.2 ⟨h1.symm, huS⟩
  have hins : insert x S0 = S := insert_erase hxS
  have hc0 : S0.card + 1 = S.card := card_erase_add_one hxS
  set S1 := S0.erase u with hS1
  have hc1 : S1.card + 1 = S0.card := card_erase_add_one hu0
  have hD : (D1 H).card = (D1 K).card + 2 := by
    have : D1 H = D1 K ∪ {x, u} := by
      ext z
      rw [mem_union, mem_insert, mem_singleton, D1_eq_of_le_one hd, D1_eq_of_le_one hdK]
      by_cases b1 : z = x
      · subst b1; simp [nx]
      by_cases b2 : z = u
      · subst b2; simp [nu]
      rw [nKz z b1 b2]; simp [b1, b2]
    rw [this, card_union_of_disjoint, card_pair h1]
    refine disjoint_left.2 fun z hz hz' => ?_
    rw [D1_eq_of_le_one hdK] at hz
    rw [mem_insert, mem_singleton] at hz'
    rcases hz' with rfl | rfl <;> omega
  have hKS0 : ∀ z ∉ S0, nb K z = 0 := by
    intro z hz
    by_cases b1 : z = x
    · subst b1; exact nKx
    by_cases b2 : z = u
    · subst b2; exact nKu
    rw [← nKz z b1 b2]; exact hS z fun h => hz (mem_erase.2 ⟨b1, h⟩)
  have hKS1 : D1 K ⊆ S1 := by
    intro z hz
    rw [D1_eq_of_le_one hdK] at hz
    refine mem_erase.2 ⟨?_, ?_⟩
    · rintro rfl; omega
    · by_contra h; have := hKS0 z h; omega
  have e1 := D1'_eq_of_le_one hd
  have e2 := D2_eq_of_le_one hd
  have f1 := D1'_eq_of_le_one hdK
  have f2 := D2_eq_of_le_one hdK
  set d := (D1 K).card with hdd
  have hle : d ≤ S1.card := card_le_card hKS1
  -- the count
  have hcnt : cnt S H = 2 * cnt S0 K + ∑ y ∈ S1, cnt (S0 \ {u, y}) K := by
    have s1 : cnt S H = ∑ y ∈ S1, ((Tg S).filter fun F => K ≤ F ∧ (F.Adj x u ∧ F.Adj x y)).card := by
      have : ∀ F ∈ (Tg S).filter (fun F => H ≤ F), (S1.filter (F.Adj x)).card = 1 := by
        intro F hF
        obtain ⟨hF, hHF⟩ := mem_filter.1 hF
        have hc := mem_Tg.1 hF x
        rw [if_pos hxS] at hc
        have : S1.filter (F.Adj x) = (univ.filter (F.Adj x)).erase u := by
          ext y
          simp only [hS1, hS0, mem_filter, mem_erase, mem_univ, true_and]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.ne', nbr_mem hF h.2⟩, h.2⟩⟩
        rw [this, card_erase_of_mem (by simpa using hHF hxu), hc]
      unfold cnt
      rw [card_eq_sum_ones, ← sum_congr rfl this]
      simp only [card_filter _ S1]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← card_filter, filter_filter]
      refine congrArg card (filter_congr fun F _ => ?_)
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨fun a b hab => h ((Kadj a b).1 hab).1, h hxu, h'⟩
      · rintro ⟨h, h2, h3⟩
        refine ⟨fun a b hab => ?_, h3⟩
        by_cases he : s(a, b) = s(x, u)
        · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h2, h2.symm]
        · exact h ((Kadj a b).2 ⟨hab, he⟩)
    have s2 : ∀ y ∈ S1, ((Tg S).filter fun F => K ≤ F ∧ (F.Adj x u ∧ F.Adj x y)).card =
        ((Tg S0).filter fun F => K ≤ F ∧ F.Adj u y).card + cnt (S0 \ {u, y}) K := by
      intro y hy
      obtain ⟨hyu, hy0⟩ := mem_erase.1 hy
      have hKT : ∀ a b, K.Adj a b → ¬(tri x u y).Adj a b := by
        intro a b hab ht
        rw [tri, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht.1 with h' | h' | h' <;> rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [kx _ hab, kx _ hab.symm, kx _ hab, kx _ hab.symm, ku _ hab, ku _ hab.symm]
      rw [← card_contract hx0 hu0 hy0 hyu.symm hKT, ← card_triangle hx0 hu0 hy0 hyu.symm hKT, hins,
        ← card_filter_add_card_filter_not (s := (Tg S).filter fun F => K ≤ F ∧ (F.Adj x u ∧ F.Adj x y))
          (fun F => F.Adj u y), filter_filter, filter_filter, add_comm]
      simp only [and_assoc]
    have s3 : ∑ y ∈ S1, ((Tg S0).filter fun F => K ≤ F ∧ F.Adj u y).card = 2 * cnt S0 K := by
      have : ∀ F ∈ (Tg S0).filter (fun F => K ≤ F), (S1.filter (F.Adj u)).card = 2 := by
        intro F hF
        obtain ⟨hF, _⟩ := mem_filter.1 hF
        have hc := mem_Tg.1 hF u
        rw [if_pos hu0] at hc
        rw [← hc]
        refine congrArg card ?_
        ext y
        simp only [hS1, mem_filter, mem_erase, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨⟨h.ne', nbr_mem hF h⟩, h⟩⟩
      have h2 := sum_congr rfl this
      rw [sum_const, smul_eq_mul] at h2
      unfold cnt
      rw [mul_comm, ← h2]
      simp only [card_filter _ S1]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← card_filter, filter_filter]
    rw [s1, sum_congr rfl s2, sum_add_distrib, s3]
  obtain ⟨g1, g2, g3, g4⟩ := ih S0 K (by omega) (fun z => (hdK z).trans (by norm_num)) hKS0
  rw [f1, f2, card_empty, add_zero, add_zero] at g4
  have hsum : ∑ y ∈ S1, (cnt (S0 \ {u, y}) K : ℝ) = ((S1.card - d : ℕ) : ℝ) * val (d / 2) 0 (S1.card - d - 1) := by
    rw [← card_sdiff_of_subset hKS1, ← nsmul_eq_mul, ← sum_const,
      ← sum_subset (sdiff_subset : S1 \ D1 K ⊆ S1)]
    · refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      obtain ⟨hyu, hy0⟩ := mem_erase.1 hy1
      rw [D1_eq_of_le_one hdK] at hy2
      have hy3 : nb K y = 0 := by have := hdK y; omega
      have hcard : (S0 \ {u, y}).card + 2 = S0.card := by
        have hs : ({u, y} : Finset (Fin N)) ⊆ S0 := by
          intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have := card_le_card hs
        rw [card_pair hyu.symm] at this
        rw [card_sdiff_of_subset hs, card_pair hyu.symm]; omega
      obtain ⟨-, -, -, r⟩ := ih (S0 \ {u, y}) K (by omega) (fun z => (hdK z).trans (by norm_num)) (by
        intro z hz
        by_cases b1 : z = u
        · subst b1; exact nKu
        by_cases b2 : z = y
        · subst b2; exact hy3
        exact hKS0 z fun h => hz (by simp [h, b1, b2]))
      rw [r, f1, f2, card_empty, add_zero, add_zero]
      have hcs : (S1 \ D1 K).card = S1.card - d := card_sdiff_of_subset hKS1
      congr 1
      omega
    · intro y hy hy'
      have : y ∈ D1 K := by by_contra h; exact hy' (mem_sdiff.2 ⟨hy, h⟩)
      rw [D1_eq_of_le_one hdK] at this
      rw [cnt_zero (z := y) (by simp) (by omega), Nat.cast_zero]
  refine ⟨by rw [hD]; exact g1.add (by decide), by rw [e1]; simp, classes_le hS, ?_⟩
  rw [hcnt, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, hsum, g4, e1, e2, hD, card_empty, add_zero, add_zero,
    show (d + 2) / 2 = d / 2 + 1 by omega, Nat.zero_div, val_succ_left,
    show S.card - (d + 2) = S1.card - d by omega, show S0.card - d = S1.card - d + 1 by omega]
  push_cast
  ring

/-- **The counting formula.** -/
theorem good_all (n : ℕ) : ∀ (S : Finset (Fin N)) (H : SimpleGraph (Fin N)), S.card = n → (∀ z, nb H z ≤ 2) →
    (∀ z ∉ S, nb H z = 0) → Good S H := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S H hn hd hS
    have ih' : ∀ (S' : Finset (Fin N)) (K : SimpleGraph (Fin N)), S'.card < S.card → (∀ z, nb K z ≤ 2) →
      (∀ z ∉ S', nb K z = 0) → Good S' K := fun S' K h => ih S'.card (hn ▸ h) S' K rfl
    by_cases h2 : ∃ x, nb H x = 2
    · obtain ⟨x, hx⟩ := h2
      obtain ⟨u, w, huw, h⟩ := nb_two hx
      have hu := (h u).2 (Or.inl rfl)
      have hw := (h w).2 (Or.inr rfl)
      by_cases huw' : H.Adj u w
      · exact case_triangle hd hS hu hw huw' ih'
      · exact case_path hd hS huw hu hw huw' ih'
    have hd1 : ∀ z, nb H z ≤ 1 := fun z => by
      by_contra h; exact h2 ⟨z, by have := hd z; omega⟩
    by_cases h1 : ∃ x u, H.Adj x u
    · obtain ⟨x, u, hxu⟩ := h1
      exact case_edge hd1 hS hxu ih'
    have hbot : H = ⊥ := by
      ext a b
      simp only [SimpleGraph.bot_adj, iff_false]
      exact fun h => h1 ⟨a, b, h⟩
    have h0 : D1 H = ∅ := eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨_, y, hy, _⟩ := mem_D1.1 hz
      exact h1 ⟨z, y, hy⟩
    have e1 := D1'_eq_of_le_one hd1
    have e2 := D2_eq_of_le_one hd1
    refine ⟨by rw [h0]; simp, by rw [e1]; simp, classes_le hS, ?_⟩
    rw [h0, e1, e2]
    simp only [card_empty, add_zero, Nat.zero_div, Nat.sub_zero, val_zero]
    unfold cnt
    rw [filter_true_of_mem fun F _ => hbot ▸ bot_le, card_Tg S.card S rfl]

end

end TwoFactorizations.Taylor
