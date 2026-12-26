module

public import Groups.PathsGroup.Cut

/-!
# The events in the cut experiment

The coordinates are the colours `c i` and the vertex `g` in the middle (`none`), all free. `Vs` is the vertex number `t`, computed from
the nearest known vertex. For every vertex outside the segment there is a coordinate which determines it (`Inj`), and most coordinates
do not change it (`Ind`).
-/

@[expose] public section

namespace Groups.PG

open Finset

/-! ## Free coordinates -/

section Fresh

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G]

/-- `E₁` does not depend on the coordinate `i`, and at most one value of this coordinate satisfies `E₂`. -/
lemma fresh (i : ι) (E₁ E₂ : (ι → G) → Prop) [DecidablePred E₁] [DecidablePred E₂]
    (h1 : ∀ ω a, E₁ ω → E₁ (Function.update ω i a))
    (h2 : ∀ ω a a', E₂ (Function.update ω i a) → E₂ (Function.update ω i a') → a = a') :
    (univ.filter fun ω => E₁ ω ∧ E₂ ω).card * Fintype.card G ≤ (univ.filter E₁).card := by
  rw [← card_univ (α := G), ← card_product]
  refine card_le_card_of_injOn (fun p => Function.update p.1 i p.2) (fun p hp => ?_) ?_
  · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1 _ _ (mem_filter.1 (mem_product.1 (mem_coe.1 hp)).1).2.1⟩)
  · rintro ⟨ω, a⟩ hp ⟨ω', a'⟩ hp' e
    have e : Function.update ω i a = Function.update ω' i a' := e
    have hw := (mem_filter.1 (mem_product.1 (mem_coe.1 hp)).1).2.2
    have hw' := (mem_filter.1 (mem_product.1 (mem_coe.1 hp')).1).2.2
    dsimp only at hw hw'
    have e1 : a = a' := by
      have := congrFun e i
      rwa [Function.update_self, Function.update_self] at this
    have e2 : ω' = Function.update ω i (ω' i) := by
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
      · have := congrFun e j
        rw [Function.update_of_ne hj, Function.update_of_ne hj] at this
        rw [Function.update_of_ne hj, this]
    have e3 : ω i = ω' i := h2 ω _ _ (by rwa [Function.update_eq_self]) (by rwa [← e2])
    have e4 : ω = ω' := by rw [e2, ← e3, Function.update_eq_self]
    rw [e1, e4]

/-- One event. -/
lemma fresh_one (i : ι) (E : (ι → G) → Prop) [DecidablePred E]
    (h2 : ∀ ω a a', E (Function.update ω i a) → E (Function.update ω i a') → a = a') :
    (univ.filter E).card * Fintype.card G ≤ Fintype.card G ^ Fintype.card ι := by
  have := fresh i (fun _ => True) E (fun _ _ h => h) h2
  simp only [true_and, filter_true, card_univ, Fintype.card_fun] at this
  exact this

end Fresh

variable {G : Type} [Group G] {m : ℕ}

/-- The colours. -/
abbrev col (ω : Option (Fin (m + 2)) → G) : Fin (m + 2) → G := fun i => ω (some i)

/-- The vertex number `t`: from `u` before the segment, from `v` after its copy, from the middle otherwise. -/
def Vs (D : Data G) (s : ℕ) (ω : Option (Fin (m + 2)) → G) (t : ℕ) : G :=
  if t ≤ 2 + s then T (word D (col ω)) D.σ 0 t D.u
  else if t ≤ m + 5 + s then T (word D (col ω)) D.σ (m + 2) t (ω none)
  else T (word D (col ω)) D.σ (2 * m + 8) t D.v

/-- The colour number `i` is used at the edge `j`. -/
def Use (m j i : ℕ) : Prop := (j < m + 2 ∧ j = i) ∨ (m + 5 ≤ j ∧ j < 2 * m + 5 ∧ j = i + (m + 3)) ∨ (j = 2 * m + 6 ∧ i = 1) ∨
  (2 * m + 7 ≤ j ∧ i = 0)

/-- The vertices outside the segment. -/
def Cov (m s L t : ℕ) : Prop := t ≤ 2 + s ∨ (2 + s + L ≤ t ∧ t ≤ m + 5 + s) ∨ m + 5 + s + L ≤ t

section Words

variable (D : Data G) (ω : Option (Fin (m + 2)) → G)

lemma col_some (i : Fin (m + 2)) (a : G) : col (Function.update ω (some i) a) = Function.update (col ω) i a := by
  funext j
  by_cases h : j = i
  · subst h; simp [col]
  · simp [col, Function.update_of_ne h, Function.update_of_ne (fun e => h (Option.some_injective _ e) : some j ≠ some i)]

lemma col_none (a : G) : col (Function.update ω none a) = col ω := by
  funext j; simp [col]

lemma word_upd {i : Fin (m + 2)} {a : G} {j : ℕ} (h : ¬Use m j i) (c : Fin (m + 2) → G) :
    word D (Function.update c i a) j = word D c j := by
  unfold Use at h
  refine word_congr D (fun h1 => Function.update_of_ne ?_ _ _) (fun h1 h2 => Function.update_of_ne ?_ _ _)
    (fun h1 => Function.update_of_ne ?_ _ _) fun h1 => Function.update_of_ne ?_ _ _ <;> intro e <;> subst e
  · exact h (Or.inl ⟨h1, rfl⟩)
  · exact h (Or.inr (Or.inl ⟨h1, h2, by dsimp only; omega⟩))
  · exact h (Or.inr (Or.inr (Or.inl ⟨h1, Fin.val_one _⟩)))
  · exact h (Or.inr (Or.inr (Or.inr ⟨h1, Fin.val_zero _⟩)))

lemma word_use {i : Fin (m + 2)} {j : ℕ} (h : Use m j i) (c : Fin (m + 2) → G) : word D c j = c i := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [word_mid D c h1]; congr 1; exact Fin.ext h2
  · rw [word_mid' D c h1 h2]; congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [h1, word_h']; congr 1; exact Fin.ext (by rw [Fin.val_one, h2])
  · rw [word_h D c h1]; congr 1; exact Fin.ext (by rw [Fin.val_zero, h2])

lemma T_upd {i : Fin (m + 2)} {a : G} {τ t : ℕ} (h : ∀ j, min τ t ≤ j → j < max τ t → ¬Use m j i) (c : Fin (m + 2) → G) (x : G) :
    T (word D (Function.update c i a)) D.σ τ t x = T (word D c) D.σ τ t x :=
  T_congr D.σ (fun j h1 h2 => word_upd D (h j h1 h2) c) x

/-- The last colour before a vertex. -/
lemma inj_fwd {i : Fin (m + 2)} {τ j : ℕ} (h : ∀ j', min τ j ≤ j' → j' < max τ j → ¬Use m j' i) (hj : Use m j i)
    {c : Fin (m + 2) → G} {x a a' : G}
    (e : T (word D (Function.update c i a)) D.σ τ (j + 1) x = T (word D (Function.update c i a')) D.σ τ (j + 1) x) : a = a' := by
  rw [T_succ, T_succ, T_upd D h, T_upd D h, word_use D hj, word_use D hj, Function.update_self, Function.update_self] at e
  exact stE_inj e

/-- The next colour after a vertex, seen from later vertices. -/
lemma inj_bwd {i : Fin (m + 2)} {τ j : ℕ} (h : ∀ j', min τ (j + 1) ≤ j' → j' < max τ (j + 1) → ¬Use m j' i) (hj : Use m j i)
    {c : Fin (m + 2) → G} {x a a' : G}
    (e : T (word D (Function.update c i a)) D.σ τ j x = T (word D (Function.update c i a')) D.σ τ j x) : a = a' := by
  rw [T_back (word D (Function.update c i a)) D.σ τ j x, T_back (word D (Function.update c i a')) D.σ τ j x, T_upd D h, T_upd D h, word_use D hj, word_use D hj, Function.update_self, Function.update_self] at e
  exact stE_symm_inj e

end Words

/-! ## One coordinate and one vertex -/

/-- The coordinate `o` does not change the vertex `t`. -/
def Ind (D : Data G) (s : ℕ) (o : Option (Fin (m + 2))) (t : ℕ) : Prop := ∀ ω a, Vs D s (Function.update ω o a) t = Vs D s ω t

/-- The coordinate `o` is determined by the vertex `t` and the other coordinates. -/
def Inj (D : Data G) (s : ℕ) (o : Option (Fin (m + 2))) (t : ℕ) : Prop :=
  ∀ ω a a', Vs D s (Function.update ω o a) t = Vs D s (Function.update ω o a') t → a = a'

section Facts

variable (D : Data G) {s L t : ℕ}

lemma Vs1 (ω : Option (Fin (m + 2)) → G) (h : t ≤ 2 + s) : Vs D s ω t = T (word D (col ω)) D.σ 0 t D.u := if_pos h

lemma Vs2 (ω : Option (Fin (m + 2)) → G) (h : 2 + s < t) (h' : t ≤ m + 5 + s) :
    Vs D s ω t = T (word D (col ω)) D.σ (m + 2) t (ω none) := by
  unfold Vs; rw [if_neg (not_le.2 h), if_pos h']

lemma Vs3 (ω : Option (Fin (m + 2)) → G) (h : m + 5 + s < t) : Vs D s ω t = T (word D (col ω)) D.σ (2 * m + 8) t D.v := by
  unfold Vs; rw [if_neg (by omega), if_neg (not_le.2 h)]

lemma ind_none (h : t ≤ 2 + s ∨ m + 5 + s < t) : Ind (m := m) D s none t := by
  intro ω a
  rcases h with h | h
  · rw [Vs1 D _ h, Vs1 D _ h, col_none]
  · rw [Vs3 D _ h, Vs3 D _ h, col_none]

lemma inj_none (h1 : 2 + s < t) (h2 : t ≤ m + 5 + s) : Inj (m := m) D s none t := by
  intro ω a a' e
  rw [Vs2 D _ h1 h2, Vs2 D _ h1 h2, col_none, col_none, Function.update_self, Function.update_self] at e
  exact (T _ _ _ _).injective e

lemma ind1 (i : Fin (m + 2)) (h : t ≤ 2 + s) (hn : ∀ j, j < t → ¬Use m j i) : Ind D s (some i) t := by
  intro ω a
  rw [Vs1 D _ h, Vs1 D _ h, col_some, T_upd D fun j _ h2 => hn j (by omega)]

lemma ind2 (i : Fin (m + 2)) (h1 : 2 + s < t) (h2 : t ≤ m + 5 + s) (hn : ∀ j, min (m + 2) t ≤ j → j < max (m + 2) t → ¬Use m j i) :
    Ind D s (some i) t := by
  intro ω a
  rw [Vs2 D _ h1 h2, Vs2 D _ h1 h2, col_some, T_upd D hn, Function.update_of_ne (by simp)]

lemma ind3 (i : Fin (m + 2)) (h : m + 5 + s < t) (ht : t ≤ 2 * m + 8) (hn : ∀ j, t ≤ j → j < 2 * m + 8 → ¬Use m j i) :
    Ind D s (some i) t := by
  intro ω a
  rw [Vs3 D _ h, Vs3 D _ h, col_some, T_upd D fun j h1 h2 => hn j (by omega) (by omega)]

lemma inj1 (i : Fin (m + 2)) (h : t + 1 ≤ 2 + s) (hj : Use m t i) (hn : ∀ j, j < t → ¬Use m j i) : Inj D s (some i) (t + 1) := by
  intro ω a a' e
  rw [Vs1 D _ h, Vs1 D _ h, col_some, col_some] at e
  exact inj_fwd D (fun j _ h2 => hn j (by omega)) hj e

lemma inj2f (i : Fin (m + 2)) (h0 : m + 2 ≤ t) (h1 : 2 + s < t + 1) (h2 : t + 1 ≤ m + 5 + s) (hj : Use m t i)
    (hn : ∀ j, m + 2 ≤ j → j < t → ¬Use m j i) : Inj D s (some i) (t + 1) := by
  intro ω a a' e
  rw [Vs2 D _ h1 h2, Vs2 D _ h1 h2, col_some, col_some, Function.update_of_ne (by simp),
    Function.update_of_ne (by simp)] at e
  exact inj_fwd D (fun j h3 h4 => hn j (by omega) (by omega)) hj e

lemma inj2b (i : Fin (m + 2)) (h0 : t < m + 2) (h1 : 2 + s < t) (hj : Use m t i)
    (hn : ∀ j, t < j → j < m + 2 → ¬Use m j i) : Inj D s (some i) t := by
  intro ω a a' e
  have h2 : t ≤ m + 5 + s := by omega
  rw [Vs2 D _ h1 h2, Vs2 D _ h1 h2, col_some, col_some, Function.update_of_ne (by simp), Function.update_of_ne (by simp)] at e
  exact inj_bwd D (fun j h3 h4 => hn j (by omega) (by omega)) hj e

lemma inj3 (i : Fin (m + 2)) (h : m + 5 + s < t) (ht : t < 2 * m + 8) (hj : Use m t i)
    (hn : ∀ j, t < j → j < 2 * m + 8 → ¬Use m j i) : Inj D s (some i) t := by
  intro ω a a' e
  rw [Vs3 D _ h, Vs3 D _ h, col_some, col_some] at e
  exact inj_bwd D (fun j h3 h4 => hn j (by omega) (by omega)) hj e

/-- The vertex `2 m + 5`, next to the colour `λ`. -/
lemma inj3' (hs : s < m) : Inj (m := m) D s (some 1) (2 * m + 5) := by
  intro ω a a' e
  have h : m + 5 + s < 2 * m + 5 := by omega
  rw [Vs3 D _ h, Vs3 D _ h, col_some, col_some, T_back (word D (Function.update (col ω) 1 a)),
    T_back (word D (Function.update (col ω) 1 a')), word_lam, word_lam] at e
  exact inj_bwd D (fun j h3 h4 => by unfold Use; rw [Fin.val_one]; omega) (by unfold Use; rw [Fin.val_one]; omega)
    ((stE _ _).symm.injective e)

/-- **Every inner vertex is determined by one coordinate.** -/
lemma exists_inj (hs : s + L ≤ m) (hL : 0 < L) (hc : Cov m s L t) (h0 : 0 < t) (ht : t < 2 * m + 8) :
    ∃ o : Option (Fin (m + 2)), Inj D s o t := by
  rcases le_or_gt t (2 + s) with h | h
  · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact ⟨some ⟨t, by omega⟩, inj1 D _ h (by unfold Use; dsimp only; omega) fun j hj => by unfold Use; dsimp only; omega⟩
  rcases le_or_gt t (m + 5 + s) with h' | h'
  · exact ⟨none, inj_none D h h'⟩
  rcases (by omega : t < 2 * m + 5 ∨ t = 2 * m + 5 ∨ t = 2 * m + 6 ∨ t = 2 * m + 7) with h1 | h1 | h1 | h1
  · exact ⟨some ⟨t - (m + 3), by omega⟩, inj3 D _ h' ht (by unfold Use; dsimp only; omega) fun j _ _ => by
      unfold Use Cov at *; dsimp only; omega⟩
  · rw [h1]; exact ⟨some 1, inj3' D (by omega)⟩
  · exact ⟨some 1, inj3 D _ h' ht (by unfold Use; rw [Fin.val_one]; omega) fun j _ _ => by
      unfold Use; rw [Fin.val_one]; omega⟩
  · exact ⟨some 0, inj3 D _ h' ht (by unfold Use; rw [Fin.val_zero]; omega) fun j _ _ => by
      unfold Use; rw [Fin.val_zero]; omega⟩

/-- Three special pairs of vertices. -/
lemma never12 (hau : D.u ≠ D.v) (ω : Option (Fin (m + 2)) → G) (hs : s < m) :
    Vs D s ω 1 ≠ Vs D s ω (2 * m + 7) ∧ Vs D s ω 2 ≠ Vs D s ω (2 * m + 6) := by
  have hσ : ∀ k, side D.σ (2 * k) = D.σ := fun k => side_add (even_two_mul k)
  have e1 : Vs D s ω 1 = stE D.σ (ω (some 0)) D.u := by
    rw [Vs1 D _ (by omega)]
    refine (T_succ (word D (col ω)) D.σ 0 0 D.u).trans ?_
    rw [T_self, word_mid D _ (by omega : 0 < m + 2)]
    rfl
  have hv : ∀ x y : G, ∀ z, stE D.σ z x = stE D.σ z y → x = y := fun x y z h => (stE D.σ z).injective h
  have b : ∀ (z x : G), (stE (1 - D.σ) z).symm x = stE D.σ z x := by
    intro z x
    generalize D.σ = σ
    fin_cases σ <;> rfl
  have sd : side D.σ (2 * m + 7) = 1 - D.σ := by
    rw [show 2 * m + 7 = 2 * (m + 3) + 1 by ring, side_step, hσ]
  have e2 : Vs D s ω (2 * m + 7) = stE D.σ (ω (some 0)) D.v := by
    rw [Vs3 D _ (by omega), T_back, show 2 * m + 7 + 1 = 2 * m + 8 by ring, T_self, word_h D _ le_rfl, sd, b]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [e1, e2] at h
    exact hau (hv _ _ _ h)
  · have e3 : Vs D s ω 2 = stE (1 - D.σ) (ω (some 1)) (Vs D s ω 1) := by
      rw [Vs1 D _ (by omega), Vs1 D _ (by omega)]
      refine (T_succ (word D (col ω)) D.σ 0 1 D.u).trans ?_
      rw [word_mid D _ (by omega : 1 < m + 2), show side D.σ 1 = 1 - D.σ from side_step D.σ 0]
      rfl
    have b' : ∀ (z x : G), (stE D.σ z).symm x = stE (1 - D.σ) z x := by
      intro z x
      generalize D.σ = σ
      fin_cases σ <;> rfl
    have e4 : Vs D s ω (2 * m + 6) = stE (1 - D.σ) (ω (some 1)) (Vs D s ω (2 * m + 7)) := by
      rw [Vs3 D _ (by omega), Vs3 D _ (by omega), T_back, word_h',
        show side D.σ (2 * m + 6) = D.σ from by rw [show 2 * m + 6 = 2 * (m + 3) by ring, hσ], b']
    rw [e3, e4] at h
    have h := (stE (1 - D.σ) (ω (some 1))).injective h
    rw [e1, e2] at h
    exact hau (hv _ _ _ h)

/-- Two steps with different colours do not come back. -/
lemma two_steps_ne (w : ℕ → G) (σ : Fin 2) (τ t : ℕ) (x : G) (h : w t ≠ w (t + 1)) : T w σ τ t x ≠ T w σ τ (t + 2) x := by
  intro e
  rw [show t + 2 = t + 1 + 1 by ring, T_succ, T_succ, side_step] at e
  generalize side σ t = q at e
  generalize T w σ τ t x = y at e
  have h2 : ∀ q : Fin 2, ∀ z z' : G, y = stE (1 - q) z' (stE q z y) → z = z' := by
    intro q z z' h
    fin_cases q
    · have h : y = z' * (y⁻¹ * z)⁻¹ := h
      rw [mul_inv_rev, inv_inv, ← mul_assoc, eq_comm, mul_eq_right, mul_inv_eq_one] at h
      exact h.symm
    · have h : y = (z * y⁻¹)⁻¹ * z' := h
      rw [mul_inv_rev, inv_inv, mul_assoc, eq_comm, mul_eq_left, inv_mul_eq_one] at h
      exact h
  exact h (h2 q _ _ e)

/-- **Two inner vertices of the same side**: one of them is determined by a coordinate on which the other does not depend, or they
are always different. -/
lemma exists_pair (hs : s + L ≤ m) (hL : 0 < L) (em : Even m) (huv : D.u ≠ D.v) (had : D.a ≠ D.d) (hmd : D.mu ≠ D.d) {t' : ℕ}
    (hc : Cov m s L t) (hc' : Cov m s L t') (h0 : 0 < t) (htt : t < t') (ht : t' < 2 * m + 8) (hp : t % 2 = t' % 2) :
    (∃ o : Option (Fin (m + 2)), (Ind D s o t ∧ Inj D s o t') ∨ (Inj D s o t ∧ Ind D s o t')) ∨
      ∀ ω : Option (Fin (m + 2)) → G, Vs D s ω t ≠ Vs D s ω t' := by
  obtain ⟨r, hr⟩ := em
  unfold Cov at hc hc'
  rcases le_or_gt t (2 + s) with a1 | a1
  · rcases le_or_gt t' (2 + s) with b1 | b1
    · -- both before the segment
      obtain ⟨t', rfl⟩ : ∃ q, t' = q + 1 := ⟨t' - 1, by omega⟩
      exact Or.inl ⟨some ⟨t', by omega⟩, Or.inl ⟨ind1 D _ a1 fun j hj => by unfold Use; dsimp only; omega,
        inj1 D _ b1 (by unfold Use; dsimp only; omega) fun j hj => by unfold Use; dsimp only; omega⟩⟩
    rcases le_or_gt t' (m + 5 + s) with b2 | b2
    · exact Or.inl ⟨none, Or.inl ⟨ind_none D (Or.inl a1), inj_none D b1 b2⟩⟩
    -- before the segment and after its copy
    rcases lt_or_ge 2 t with c1 | c1
    · obtain ⟨t, rfl⟩ : ∃ q, t = q + 1 := ⟨t - 1, by omega⟩
      exact Or.inl ⟨some ⟨t, by omega⟩, Or.inr ⟨inj1 D _ a1 (by unfold Use; dsimp only; omega) fun j hj => by
        unfold Use; dsimp only; omega, ind3 D _ b2 ht.le fun j hj hj' => by unfold Use; dsimp only; omega⟩⟩
    rcases lt_or_ge t' (2 * m + 5) with c2 | c2
    · exact Or.inl ⟨some ⟨t' - (m + 3), by omega⟩, Or.inl ⟨ind1 D _ a1 fun j hj => by unfold Use; dsimp only; omega,
        inj3 D _ b2 ht (by unfold Use; dsimp only; omega) fun j hj hj' => by unfold Use; dsimp only; omega⟩⟩
    rcases (by omega : (t = 1 ∧ t' = 2 * m + 5) ∨ (t = 1 ∧ t' = 2 * m + 7) ∨ (t = 2 ∧ t' = 2 * m + 6)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨some 1, Or.inl ⟨ind1 D _ a1 fun j hj => by unfold Use; rw [Fin.val_one]; omega, inj3' D (by omega)⟩⟩
    · exact Or.inr fun ω => (never12 D huv ω (by omega)).1
    · exact Or.inr fun ω => (never12 D huv ω (by omega)).2
  rcases le_or_gt t (m + 5 + s) with a2 | a2
  · rcases le_or_gt t' (m + 5 + s) with b2 | b2
    · -- both in the middle
      have b1 : 2 + s < t' := by omega
      rcases lt_or_ge t (m + 2) with c1 | c1
      · exact Or.inl ⟨some ⟨t, c1⟩, Or.inr ⟨inj2b D _ c1 a1 (by unfold Use; dsimp only; omega) fun j hj hj' => by
          unfold Use; dsimp only; omega, ind2 D _ (by omega) b2 fun j hj hj' => by unfold Use; dsimp only; omega⟩⟩
      rcases lt_or_ge (m + 5) t' with c2 | c2
      · obtain ⟨t', rfl⟩ : ∃ q, t' = q + 1 := ⟨t' - 1, by omega⟩
        exact Or.inl ⟨some ⟨t' - (m + 3), by omega⟩, Or.inl ⟨ind2 D _ a1 a2 fun j hj hj' => by unfold Use; dsimp only; omega,
          inj2f D _ (by omega) (by omega) b2 (by unfold Use; dsimp only; omega) fun j hj hj' => by
            unfold Use; dsimp only; omega⟩⟩
      · refine Or.inr fun ω => ?_
        rw [Vs2 D _ a1 a2, Vs2 D _ b1 b2]
        rcases (by omega : (t = m + 2 ∧ t' = m + 2 + 2) ∨ (t = m + 3 ∧ t' = m + 3 + 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine two_steps_ne _ _ _ _ _ ?_
          rw [word_a, word_d]; exact had
        · refine two_steps_ne _ _ _ _ _ ?_
          rw [word_d, word_mu]; exact hmd.symm
    · exact Or.inl ⟨none, Or.inr ⟨inj_none D a1 a2, ind_none D (Or.inr b2)⟩⟩
  · -- both after the copy
    rcases (by omega : t < 2 * m + 5 ∨ (t = 2 * m + 5 ∧ t' = 2 * m + 7)) with c1 | ⟨rfl, rfl⟩
    · exact Or.inl ⟨some ⟨t - (m + 3), by omega⟩, Or.inr ⟨inj3 D _ a2 (by omega) (by unfold Use; dsimp only; omega) fun j hj hj' => by
        unfold Use; dsimp only; omega, ind3 D _ (by omega) ht.le fun j hj hj' => by unfold Use; dsimp only; omega⟩⟩
    · exact Or.inl ⟨some 1, Or.inr ⟨inj3' D (by omega), ind3 D _ (by omega) ht.le fun j hj hj' => by
        unfold Use; rw [Fin.val_one]; omega⟩⟩

end Facts

end Groups.PG
