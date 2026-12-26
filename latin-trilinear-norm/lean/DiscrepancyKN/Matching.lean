module

public import Discrepancy.Martingale

/-!
# Perfect matchings of a set of vertices of a dense graph

A perfect matching of `A` is an involution which fixes the other vertices and uses edges of `G` on `A`.
-/

@[expose] public section


namespace DiscrepancyKN

open Finset Equiv

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]

structure Graph (d : ℕ) : Prop where
  symm : ∀ a b, G a b → G b a
  loop : ∀ a, ¬G a a
  deg : ∀ a, (univ.filter fun b => b ≠ a ∧ ¬G a b).card ≤ d

def pms (A : Finset (Fin N)) : Finset (Perm (Fin N)) :=
  univ.filter fun σ => (∀ v ∉ A, σ v = v) ∧ ∀ v ∈ A, σ v ∈ A ∧ σ (σ v) = v ∧ G v (σ v)

def fib (A : Finset (Fin N)) (a b : Fin N) : Finset (Perm (Fin N)) := (pms G A).filter fun σ => σ a = b

noncomputable def av (A : Finset (Fin N)) (f : Perm (Fin N) → ℝ) : ℝ := (∑ σ ∈ pms G A, f σ) / (pms G A).card

variable {G} {A : Finset (Fin N)} {σ : Perm (Fin N)} {a b v : Fin N} {d : ℕ}

theorem mem_pms : σ ∈ pms G A ↔ (∀ v ∉ A, σ v = v) ∧ ∀ v ∈ A, σ v ∈ A ∧ σ (σ v) = v ∧ G v (σ v) := by
  simp [pms]

theorem invol (h : σ ∈ pms G A) (v : Fin N) : σ (σ v) = v := by
  obtain ⟨h1, h2⟩ := mem_pms.1 h
  by_cases hv : v ∈ A
  · exact (h2 v hv).2.1
  · rw [h1 v hv, h1 v hv]

theorem two (a b : Fin N) (A : Finset (Fin N)) (v : Fin N) : v ∈ (A.erase a).erase b ↔ v ≠ b ∧ v ≠ a ∧ v ∈ A := by
  simp [mem_erase]

theorem card_two (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) : ((A.erase a).erase b).card + 2 = A.card := by
  have h1 := card_erase_add_one ha
  have h2 := card_erase_add_one (show b ∈ A.erase a from mem_erase.2 ⟨ab.symm, hb⟩)
  omega

/-- The matchings which contain `ab` are the matchings of the graph without `a` and `b`. -/
theorem mem_remove (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) (g : G a b) (sym : ∀ x y, G x y → G y x)
    (h : σ ∈ pms G ((A.erase a).erase b)) : swap a b * σ ∈ fib G A a b := by
  obtain ⟨h1, h2⟩ := mem_pms.1 h
  have fa : σ a = a := h1 a (by simp [two])
  have fb : σ b = b := h1 b (by simp [two])
  have other : ∀ v, v ≠ a → v ≠ b → (swap a b * σ) v = σ v ∧ σ v ≠ a ∧ σ v ≠ b := by
    intro v va vb
    have na : σ v ≠ a := fun e => va (σ.injective (e.trans fa.symm))
    have nb : σ v ≠ b := fun e => vb (σ.injective (e.trans fb.symm))
    exact ⟨by rw [Perm.mul_apply, swap_apply_of_ne_of_ne na nb], na, nb⟩
  have va : (swap a b * σ) a = b := by rw [Perm.mul_apply, fa, swap_apply_left]
  have vb : (swap a b * σ) b = a := by rw [Perm.mul_apply, fb, swap_apply_right]
  refine mem_filter.2 ⟨mem_pms.2 ⟨fun v hv => ?_, fun v hv => ?_⟩, va⟩
  · have na : v ≠ a := fun e => hv (e ▸ ha)
    have nb : v ≠ b := fun e => hv (e ▸ hb)
    rw [(other v na nb).1]
    exact h1 v (by simp [two, hv])
  · by_cases e1 : v = a
    · rw [e1, va]; exact ⟨hb, vb, g⟩
    by_cases e2 : v = b
    · rw [e2, vb]; exact ⟨ha, va, sym _ _ g⟩
    obtain ⟨o1, o2, o3⟩ := other v e1 e2
    obtain ⟨m1, m2, m3⟩ := h2 v (by simp [two, e1, e2, hv])
    rw [two] at m1
    rw [o1]
    exact ⟨m1.2.2, by rw [(other _ o2 o3).1, m2], m3⟩

theorem mem_add (ha : a ∈ A) (ab : a ≠ b) (h : σ ∈ fib G A a b) : swap a b * σ ∈ pms G ((A.erase a).erase b) := by
  obtain ⟨h, e⟩ := mem_filter.1 h
  obtain ⟨h1, h2⟩ := mem_pms.1 h
  have eb : σ b = a := by rw [← e, invol h]
  have other : ∀ v, v ≠ a → v ≠ b → (swap a b * σ) v = σ v ∧ σ v ≠ a ∧ σ v ≠ b := by
    intro v va vb
    have na : σ v ≠ a := fun q => vb (σ.injective (q.trans eb.symm))
    have nb : σ v ≠ b := fun q => va (σ.injective (q.trans e.symm))
    exact ⟨by rw [Perm.mul_apply, swap_apply_of_ne_of_ne na nb], na, nb⟩
  refine mem_pms.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rw [two] at hv
    by_cases e1 : v = a
    · rw [e1, Perm.mul_apply, e, swap_apply_right]
    by_cases e2 : v = b
    · rw [e2, Perm.mul_apply, eb, swap_apply_left]
    rw [(other v e1 e2).1]
    exact h1 v fun q => hv ⟨e2, e1, q⟩
  · rw [two] at hv
    obtain ⟨e2, e1, vA⟩ := hv
    obtain ⟨o1, o2, o3⟩ := other v e1 e2
    obtain ⟨m1, m2, m3⟩ := h2 v vA
    rw [o1]
    exact ⟨(two _ _ _ _).2 ⟨o3, o2, m1⟩, by rw [(other _ o2 o3).1, m2], m3⟩

/-- The bijection, for sums of functions which only see the other vertices. -/
theorem sum_remove (ha : a ∈ A) (hb : b ∈ A) (g : G a b) (D : Graph G d) (f : Perm (Fin N) → ℝ)
    (hf : ∀ σ τ : Perm (Fin N), (∀ v ∈ (A.erase a).erase b, σ v = τ v) → f σ = f τ) :
    ∑ σ ∈ fib G A a b, f σ = ∑ σ ∈ pms G ((A.erase a).erase b), f σ := by
  have ab : a ≠ b := fun e => D.loop a (e ▸ g)
  refine sum_bij' (fun σ _ => swap a b * σ) (fun σ _ => swap a b * σ) (fun σ h => mem_add ha ab h)
    (fun σ h => mem_remove ha hb ab g D.symm h) (fun σ _ => swap_mul_self_mul _ _ _)
    (fun σ _ => swap_mul_self_mul _ _ _) (fun σ hσ => hf _ _ fun v hv => ?_)
  obtain ⟨h, e⟩ := mem_filter.1 hσ
  rw [two] at hv
  have eb : σ b = a := by rw [← e, invol h]
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun q => hv.1 (σ.injective (q.trans eb.symm)))
    (fun q => hv.2.1 (σ.injective (q.trans e.symm)))]

theorem card_remove (ha : a ∈ A) (hb : b ∈ A) (g : G a b) (D : Graph G d) :
    (fib G A a b).card = (pms G ((A.erase a).erase b)).card := by
  have h := sum_remove ha hb g D (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

theorem sum_partner (ha : a ∈ A) (f : Perm (Fin N) → ℝ) :
    ∑ σ ∈ pms G A, f σ = ∑ b ∈ A.filter (G a), ∑ σ ∈ fib G A a b, f σ := by
  unfold fib
  rw [sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin N) => σ a) (t := A.filter (G a))]
  intro σ hσ
  have h := (mem_pms.1 hσ).2 a ha
  exact mem_filter.2 ⟨h.1, h.2.2⟩

/-- An edge added between two unmatched vertices of a partial matching. -/
def Partial (G : Fin N → Fin N → Prop) (A : Finset (Fin N)) (σ : Perm (Fin N)) : Prop :=
  (∀ v, σ (σ v) = v) ∧ ∀ v, σ v ≠ v → v ∈ A ∧ σ v ∈ A ∧ G v (σ v)

theorem add_edge (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬G x x) {τ : Perm (Fin N)} (hτ : Partial G A τ)
    {x y : Fin N} (xA : x ∈ A) (yA : y ∈ A) (g : G x y) (tx : τ x = x) (ty : τ y = y) :
    Partial G A (τ * swap x y) ∧ (τ * swap x y).support.card = τ.support.card + 2 := by
  obtain ⟨inv, edge⟩ := hτ
  have xy : x ≠ y := fun e => loop x (e ▸ g)
  have vx : (τ * swap x y) x = y := by rw [Perm.mul_apply, swap_apply_left, ty]
  have vy : (τ * swap x y) y = x := by rw [Perm.mul_apply, swap_apply_right, tx]
  have vo : ∀ v, v ≠ x → v ≠ y → (τ * swap x y) v = τ v ∧ τ v ≠ x ∧ τ v ≠ y := fun v h1 h2 =>
    ⟨by rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2], fun q => h1 (τ.injective (q.trans tx.symm)),
      fun q => h2 (τ.injective (q.trans ty.symm))⟩
  refine ⟨⟨fun v => ?_, fun v hv => ?_⟩, ?_⟩
  · by_cases h1 : v = x
    · rw [h1, vx, vy]
    by_cases h2 : v = y
    · rw [h2, vy, vx]
    obtain ⟨o1, o2, o3⟩ := vo v h1 h2
    rw [o1, (vo _ o2 o3).1, inv]
  · by_cases h1 : v = x
    · rw [h1, vx]; exact ⟨xA, yA, g⟩
    by_cases h2 : v = y
    · rw [h2, vy]; exact ⟨yA, xA, sym _ _ g⟩
    rw [(vo v h1 h2).1] at hv ⊢
    exact edge v hv
  · have e : (τ * swap x y).support = insert x (insert y τ.support) := by
      ext v
      rw [mem_insert, mem_insert, Perm.mem_support, Perm.mem_support]
      by_cases h1 : v = x
      · rw [h1, vx]; exact iff_of_true xy.symm (Or.inl rfl)
      by_cases h2 : v = y
      · rw [h2, vy]; exact iff_of_true xy (Or.inr (Or.inl rfl))
      rw [(vo v h1 h2).1]
      simp [h1, h2]
    have nx : x ∉ insert y τ.support := by
      rw [mem_insert, Perm.mem_support]
      rintro (h | h)
      exacts [xy h, h tx]
    have ny : y ∉ τ.support := by
      rw [Perm.mem_support]; exact fun h => h ty
    rw [e, card_insert_of_notMem nx, card_insert_of_notMem ny]

/-- Removing an edge of a partial matching. -/
theorem del_edge {σ : Perm (Fin N)} (hσ : Partial G A σ) {u : Fin N} (um : σ u ≠ u) :
    Partial G A (σ * swap u (σ u)) ∧ (σ * swap u (σ u)).support.card + 2 = σ.support.card ∧
      (σ * swap u (σ u)) u = u ∧ (σ * swap u (σ u)) (σ u) = σ u ∧
      ∀ v, v ≠ u → v ≠ σ u → (σ * swap u (σ u)) v = σ v := by
  obtain ⟨inv, edge⟩ := hσ
  set w := σ u with hw
  have wu : σ w = u := by rw [hw, inv]
  set τ := σ * swap u w with hτ
  have tu : τ u = u := by rw [hτ, Perm.mul_apply, swap_apply_left, wu]
  have tw : τ w = w := by rw [hτ, Perm.mul_apply, swap_apply_right]
  have same : ∀ v, v ≠ u → v ≠ w → τ v = σ v := fun v h1 h2 => by
    rw [hτ, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  refine ⟨⟨fun v => ?_, fun v hv => ?_⟩, ?_, tu, tw, same⟩
  · by_cases h1 : v = u
    · rw [h1, tu, tu]
    by_cases h2 : v = w
    · rw [h2, tw, tw]
    have a1 : σ v ≠ u := fun q => h2 (by rw [← inv v, q])
    have a2 : σ v ≠ w := fun q => h1 (by rw [← inv v, q, wu])
    rw [same v h1 h2, same _ a1 a2, inv]
  · by_cases h1 : v = u
    · exact absurd (h1 ▸ tu) hv
    by_cases h2 : v = w
    · exact absurd (h2 ▸ tw) hv
    rw [same v h1 h2] at hv ⊢
    exact edge v hv
  · have e : σ.support = insert u (insert w τ.support) := by
      ext v
      rw [mem_insert, mem_insert, Perm.mem_support, Perm.mem_support]
      by_cases h1 : v = u
      · rw [h1]; exact iff_of_true um (Or.inl rfl)
      by_cases h2 : v = w
      · rw [h2, wu]; exact iff_of_true um.symm (Or.inr (Or.inl rfl))
      rw [same v h1 h2]
      simp [h1, h2]
    have n1 : u ∉ insert w τ.support := by
      rw [mem_insert, Perm.mem_support]
      rintro (h | h)
      exacts [um h.symm, h tu]
    have n2 : w ∉ τ.support := by
      rw [Perm.mem_support]; exact fun h => h tw
    rw [e, card_insert_of_notMem n1, card_insert_of_notMem n2]

/-- **Existence.** A largest matching is perfect. -/
theorem nonempty_pms (D : Graph G d) (even : Even A.card) (big : 2 * d + 2 < A.card) : (pms G A).Nonempty := by
  classical
  set P := univ.filter fun σ : Perm (Fin N) => Partial G A σ with hP
  have mP : ∀ σ, σ ∈ P ↔ Partial G A σ := fun σ => by simp [hP]
  have P1 : (1 : Perm (Fin N)) ∈ P := (mP _).2 ⟨fun _ => rfl, fun v h => absurd rfl h⟩
  obtain ⟨σ, hσ, max⟩ := exists_max_image P (fun σ => σ.support.card) ⟨1, P1⟩
  have pσ := (mP _).1 hσ
  have inv := pσ.1
  have edge := pσ.2
  have le : ∀ τ, Partial G A τ → τ.support.card ≤ σ.support.card := fun τ h => max τ ((mP _).2 h)
  have sub : σ.support ⊆ A := fun v hv => (edge v (Perm.mem_support.1 hv)).1
  have full : σ.support = A := by
    by_contra ne
    have even_supp : Even σ.support.card := by
      have h2 : σ ^ 2 = 1 := by
        ext v; rw [pow_two, Perm.mul_apply, inv, Perm.one_apply]
      exact even_iff_two_dvd.2 (Perm.two_dvd_card_support h2)
    have lt := card_lt_card (lt_of_le_of_ne sub ne)
    have two' : 1 < (A \ σ.support).card := by
      rw [card_sdiff_of_subset sub]
      obtain ⟨p, hp⟩ := even
      obtain ⟨q, hq⟩ := even_supp
      omega
    obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.1 two'
    obtain ⟨xA, xs⟩ := mem_sdiff.1 hx
    obtain ⟨yA, ys⟩ := mem_sdiff.1 hy
    have fx : σ x = x := Perm.notMem_support.1 xs
    have fy : σ y = y := Perm.notMem_support.1 ys
    have nbr : ∀ v ∈ A, G x v → σ v ≠ v := by
      intro v vA g fv
      obtain ⟨m, c⟩ := add_edge D.symm D.loop pσ xA vA g fx fv
      have := le _ m
      omega
    set Q := A.filter fun u => G x u ∧ G y (σ u) with hQ
    have Qne : Q.Nonempty := by
      have s : A ⊆ Q ∪ (({x} ∪ (univ.filter fun v => v ≠ x ∧ ¬G x v)) ∪
          ({y} ∪ (univ.filter fun v => v ≠ y ∧ ¬G y v)).image σ) := by
        intro u uA
        rw [mem_union, mem_union, mem_union, mem_singleton, mem_image]
        by_cases h1 : u = x
        · exact Or.inr (Or.inl (Or.inl h1))
        by_cases h2 : G x u
        swap
        · exact Or.inr (Or.inl (Or.inr (mem_filter.2 ⟨mem_univ _, h1, h2⟩)))
        by_cases h3 : G y (σ u)
        · refine Or.inl ?_
          show u ∈ A.filter fun u => G x u ∧ G y (σ u)
          exact mem_filter.2 ⟨uA, h2, h3⟩
        refine Or.inr (Or.inr ⟨σ u, ?_, inv u⟩)
        rw [mem_union, mem_singleton]
        by_cases h4 : σ u = y
        · exact Or.inl h4
        · exact Or.inr (mem_filter.2 ⟨mem_univ _, h4, h3⟩)
      have c1 := (card_le_card s).trans (card_union_le _ _)
      have c2 := card_union_le ({x} ∪ (univ.filter fun v => v ≠ x ∧ ¬G x v))
        (({y} ∪ (univ.filter fun v => v ≠ y ∧ ¬G y v)).image σ)
      have c3 := card_union_le {x} (univ.filter fun v => v ≠ x ∧ ¬G x v)
      have c4 := card_union_le {y} (univ.filter fun v => v ≠ y ∧ ¬G y v)
      have c5 := card_image_le (s := {y} ∪ (univ.filter fun v => v ≠ y ∧ ¬G y v)) (f := σ)
      have c6 := D.deg x
      have c7 := D.deg y
      rw [card_singleton] at c3 c4
      exact card_pos.1 (by omega)
    obtain ⟨u, hu⟩ := Qne
    obtain ⟨uA, gxu, gyu⟩ := mem_filter.1 hu
    have um : σ u ≠ u := nbr u uA gxu
    obtain ⟨τP, cτ, tu, tw, same⟩ := del_edge pσ um
    have wA : σ u ∈ A := (edge u um).2.1
    have ux : u ≠ x := fun e => D.loop x (e ▸ gxu)
    have wy : σ u ≠ y := fun e => D.loop y (e ▸ gyu)
    have uy : u ≠ y := fun e => um (by rw [e, fy])
    have wx : σ u ≠ x := fun e => ux (by rw [← inv u, e, fx])
    set τ := σ * swap u (σ u) with hτ
    have tx : τ x = x := by rw [same x ux.symm wx.symm, fx]
    have ty : τ y = y := by rw [same y uy.symm wy.symm, fy]
    obtain ⟨m1, c1⟩ := add_edge D.symm D.loop τP xA uA gxu tx tu
    have ty' : (τ * swap x u) y = y := by rw [Perm.mul_apply, swap_apply_of_ne_of_ne xy.symm uy.symm, ty]
    have tw' : (τ * swap x u) (σ u) = σ u := by rw [Perm.mul_apply, swap_apply_of_ne_of_ne wx um, tw]
    obtain ⟨m2, c2⟩ := add_edge D.symm D.loop m1 yA wA gyu ty' tw'
    have := le _ m2
    omega
  refine ⟨σ, mem_pms.2 ⟨fun v hv => ?_, fun v hv => ?_⟩⟩
  · exact Perm.notMem_support.1 fun h => hv (sub h)
  · rw [← full] at hv
    have h := edge v (Perm.mem_support.1 hv)
    exact ⟨h.2.1, inv v, h.2.2⟩

/-- The switching. -/
theorem card_fib_mul (D : Graph G d) (ha : a ∈ A) (hb : b ∈ A) (g : G a b) :
    (fib G A a b).card * (A.card - 2 - 2 * d) ≤ (pms G A).card := by
  classical
  have ab : a ≠ b := fun e => D.loop a (e ▸ g)
  set X : Perm (Fin N) → Finset (Fin N) := fun σ => A.filter fun x => x ≠ a ∧ x ≠ b ∧ G a x ∧ G b (σ x) with hX
  have big : ∀ σ ∈ fib G A a b, A.card - 2 - 2 * d ≤ (X σ).card := by
    intro σ hσ
    obtain ⟨hσ, e⟩ := mem_filter.1 hσ
    have eb : σ b = a := by rw [← e, invol hσ]
    have sub : A ⊆ X σ ∪ ((({a} ∪ {b}) ∪ (univ.filter fun v => v ≠ a ∧ ¬G a v)) ∪
        (univ.filter fun v => v ≠ b ∧ ¬G b v).image σ) := by
      intro x hx
      rw [mem_union, mem_union, mem_union, mem_union, mem_singleton, mem_singleton, mem_image]
      by_cases h1 : x = a
      · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
      by_cases h2 : x = b
      · exact Or.inr (Or.inl (Or.inl (Or.inr h2)))
      by_cases h3 : G a x
      swap
      · exact Or.inr (Or.inl (Or.inr (mem_filter.2 ⟨mem_univ _, h1, h3⟩)))
      by_cases h4 : G b (σ x)
      · exact Or.inl (mem_filter.2 ⟨hx, h1, h2, h3, h4⟩)
      refine Or.inr (Or.inr ⟨σ x, mem_filter.2 ⟨mem_univ _, fun q => ?_, h4⟩, invol hσ x⟩)
      exact h1 (σ.injective (q.trans e.symm))
    have c1 := (card_le_card sub).trans (card_union_le _ _)
    have c2 := card_union_le (({a} ∪ {b}) ∪ (univ.filter fun v => v ≠ a ∧ ¬G a v))
      ((univ.filter fun v => v ≠ b ∧ ¬G b v).image σ)
    have c3 := card_union_le ({a} ∪ {b}) (univ.filter fun v => v ≠ a ∧ ¬G a v)
    have c4 := card_union_le ({a} : Finset (Fin N)) {b}
    have c5 := card_image_le (s := univ.filter fun v => v ≠ b ∧ ¬G b v) (f := σ)
    have c6 := D.deg a
    have c7 := D.deg b
    rw [card_singleton, card_singleton] at c4
    omega
  have key : ∀ σ ∈ fib G A a b, ∀ x ∈ X σ,
      swap b x * σ * swap b x ∈ pms G A ∧ (swap b x * σ * swap b x) a = x := by
    intro σ hσ x hx
    obtain ⟨hσ, e⟩ := mem_filter.1 hσ
    obtain ⟨xA, xa, xb, gax, gbx⟩ := mem_filter.1 hx
    have eb : σ b = a := by rw [← e, invol hσ]
    have val : ∀ v, (swap b x * σ * swap b x) v = swap b x (σ (swap b x v)) := fun v => rfl
    have va : (swap b x * σ * swap b x) a = x := by
      rw [val, swap_apply_of_ne_of_ne ab xa.symm, e, swap_apply_left]
    refine ⟨?_, va⟩
    have sx : σ x ≠ b := fun q => xa (σ.injective (q.trans e.symm))
    have sx' : σ x ≠ x := fun q => by
      have h := ((mem_pms.1 hσ).2 x xA).2.2
      rw [q] at h
      exact D.loop x h
    have sxA : σ x ∈ A := ((mem_pms.1 hσ).2 x xA).1
    have sxa : σ x ≠ a := fun q => xb (σ.injective (q.trans eb.symm))
    have vx : (swap b x * σ * swap b x) x = a := by
      rw [val, swap_apply_right, eb, swap_apply_of_ne_of_ne ab xa.symm]
    have vb : (swap b x * σ * swap b x) b = σ x := by
      rw [val, swap_apply_left, swap_apply_of_ne_of_ne sx sx']
    have vy : (swap b x * σ * swap b x) (σ x) = b := by
      rw [val, swap_apply_of_ne_of_ne sx sx', invol hσ, swap_apply_right]
    refine mem_pms.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have n1 : v ≠ b := fun q => hv (q ▸ hb)
      have n2 : v ≠ x := fun q => hv (q ▸ xA)
      have fv := (mem_pms.1 hσ).1 v hv
      rw [val, swap_apply_of_ne_of_ne n1 n2, fv, swap_apply_of_ne_of_ne n1 n2]
    · by_cases h1 : v = a
      · rw [h1, va]; exact ⟨xA, vx, gax⟩
      by_cases h2 : v = x
      · rw [h2, vx]; exact ⟨ha, va, D.symm _ _ gax⟩
      by_cases h3 : v = b
      · rw [h3, vb]; exact ⟨sxA, vy, gbx⟩
      by_cases h4 : v = σ x
      · rw [h4, vy]; exact ⟨hb, vb, D.symm _ _ gbx⟩
      have s1 : σ v ≠ b := fun q => h1 (σ.injective (q.trans e.symm))
      have s2 : σ v ≠ x := fun q => h4 (by rw [← q, invol hσ])
      have o : (swap b x * σ * swap b x) v = σ v := by
        rw [val, swap_apply_of_ne_of_ne h3 h2, swap_apply_of_ne_of_ne s1 s2]
      have h := (mem_pms.1 hσ).2 v hv
      rw [o]
      refine ⟨h.1, ?_, h.2.2⟩
      rw [val, swap_apply_of_ne_of_ne s1 s2, invol hσ, swap_apply_of_ne_of_ne h3 h2]
  have inj : ((fib G A a b).sigma X).card ≤ (pms G A).card := by
    refine card_le_card_of_injOn (fun p => swap b p.2 * p.1 * swap b p.2) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · obtain ⟨h1, h2⟩ := mem_sigma.1 hp
      exact (key _ h1 _ h2).1
    · obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      obtain ⟨h1, h2⟩ := mem_sigma.1 hp
      obtain ⟨h3, h4⟩ := mem_sigma.1 hq
      have x : p2 = q2 := by
        exact (key _ h1 _ h2).2.symm.trans ((DFunLike.congr_fun e a).trans (key _ h3 _ h4).2)
      subst x
      have : p1 = q1 := mul_left_cancel (mul_right_cancel e)
      rw [this]
  rw [card_sigma] at inj
  refine le_trans ?_ inj
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum big

theorem card_fib_le (D : Graph G d) (ha : a ∈ A) (hb : b ∈ A) (g : G a b) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N)
    (size : N ≤ 3 * A.card) : ((fib G A a b).card : ℝ) ≤ 4 / N * (pms G A).card := by
  have c := card_fib_mul (A := A) D ha hb g
  have q : N ≤ 4 * (A.card - 2 - 2 * d) := by omega
  have h' : (fib G A a b).card * N ≤ 4 * (pms G A).card :=
    calc (fib G A a b).card * N ≤ (fib G A a b).card * (4 * (A.card - 2 - 2 * d)) := Nat.mul_le_mul_left _ q
      _ = 4 * ((fib G A a b).card * (A.card - 2 - 2 * d)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ c
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h'' : ((fib G A a b).card : ℝ) * N ≤ 4 * (pms G A).card := by exact_mod_cast h'
  rw [div_mul_eq_mul_div, le_div_iff₀ n0]
  exact h''

end DiscrepancyKN
