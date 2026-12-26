module

public import Groups.PathsGroup.Events

/-!
# `PathLawStep`

The segment has length `L = m / 3 = 8 ⌈log₂ n⌉`; it is chosen among three so that it avoids the vertices, edges or colours of the event.
-/

@[expose] public section

namespace Groups.PG

open Finset

variable {G : Type} [Group G] {m : ℕ}

/-! ## The classes of the pairs -/

/-- The class of a pair. -/
noncomputable def cls (p : G × G) : Group.Abelianization G := Group.Abelianization.of p.1 / Group.Abelianization.of p.2

lemma cls_walk (p : G × G) (z : G) : cls (walk p z) = cls p := by
  have h : ∀ {H : Type} [CommGroup H] (x y z : H), z * y⁻¹ / (x⁻¹ * z) = x / y := by
    intro H _ x y z
    rw [div_eq_div_iff_mul_eq_mul]; group
  unfold cls walk
  rw [map_mul, map_mul, map_inv, map_inv]
  exact h _ _ _

lemma cls_walks {L : ℕ} : ∀ (y : Fin L → G) (p : G × G), cls (walks y p) = cls p := by
  induction L with
  | zero => intro y p; rw [walks_nil]
  | succ L ih => intro y p; rw [walks_succ, ih, cls_walk]

section Lab

variable {H : Type}

lemma lab_add [AddCommGroup H] {u v a d l μ h h' g : H} (e : u - v = a - d - l + μ) :
    h' + -(-u + h) - (-(d + -(-g + a)) + μ) = g - (-(h' + -(-v + h)) + l) := by
  have : u = v + (a - d - l + μ) := by rw [← e]; abel
  subst this; abel

lemma lab_add' [AddCommGroup H] {u v a d l μ h h' g : H} (e : u - v = a - d - l + μ) :
    μ + -(-(a + -g) + d) - (-(h + -u) + h') = l + -(-(h + -v) + h') - g := by
  have : u = v + (a - d - l + μ) := by rw [← e]; abel
  subst this; abel

lemma lab_mul [CommGroup H] {u v a d l μ h h' g : H} (e : u / v = a / d / l * μ) :
    h' * (u⁻¹ * h)⁻¹ / ((d * (g⁻¹ * a)⁻¹)⁻¹ * μ) = g / ((h' * (v⁻¹ * h)⁻¹)⁻¹ * l) := @lab_add (Additive H) _ u v a d l μ h h' g e

lemma lab_mul' [CommGroup H] {u v a d l μ h h' g : H} (e : u / v = a / d / l * μ) :
    μ * ((a * g⁻¹)⁻¹ * d)⁻¹ / ((h * u⁻¹)⁻¹ * h') = l * ((h * v⁻¹)⁻¹ * h')⁻¹ / g := @lab_add' (Additive H) _ u v a d l μ h h' g e

end Lab

lemma stE_symm (s : Fin 2) (z x : G) : (stE s z).symm x = stE (1 - s) z x := by fin_cases s <;> rfl

lemma sub_sub_side (s : Fin 2) : 1 - (1 - s) = s := by fin_cases s <;> rfl

/-- The label condition makes the two pairs equivalent. -/
lemma cls_eq (em : Even m) (D : Data G) (hD : Labelled D) (c : Fin (m + 2) → G) (g : G) : cls (pIn 0 D c g) = cls (pOut 0 m D c g) := by
  have s0 : ∀ k, Even k → side D.σ k = D.σ := fun k hk => side_add hk
  have s1 : ∀ k, Even k → side D.σ (k + 1) = 1 - D.σ := fun k hk => by rw [side_step, s0 k hk]
  have em2 : Even (m + 2) := em.add even_two
  have em4 : Even (m + 2 + 2) := em2.add even_two
  have eA : T (word D c) D.σ 0 (2 + 0) D.u = stE (1 - D.σ) (c 1) (stE D.σ (c 0) D.u) := by
    refine (T_succ (word D c) D.σ 0 1 D.u).trans ?_
    have h1 : T (word D c) D.σ 0 1 D.u = stE (side D.σ 0) (word D c 0) (T (word D c) D.σ 0 0 D.u) := T_succ _ _ 0 0 _
    rw [h1, T_self, word_mid D c (by omega : 0 < m + 2), word_mid D c (by omega : 1 < m + 2), s0 0 (by decide),
      show side D.σ 1 = 1 - D.σ from s1 0 (by decide)]
    rfl
  have eB : T (word D c) D.σ (m + 2) (m + 5 + 0) g = stE D.σ D.mu (stE (1 - D.σ) D.d (stE D.σ D.a g)) := by
    refine (T_succ (word D c) D.σ (m + 2) (m + 4) g).trans ?_
    have h1 : T (word D c) D.σ (m + 2) (m + 4) g = _ := T_succ (word D c) D.σ (m + 2) (m + 3) g
    have h2 : T (word D c) D.σ (m + 2) (m + 3) g = _ := T_succ (word D c) D.σ (m + 2) (m + 2) g
    rw [h1, h2, T_self, word_a, word_d, word_mu, s0 _ em2, show side D.σ (m + 3) = 1 - D.σ from s1 _ em2,
      show side D.σ (m + 4) = D.σ from s0 _ em4]
  have eC : T (word D c) D.σ (2 * m + 8) (m + 5 + 0 + m) D.v = stE D.σ D.lam (stE (1 - D.σ) (c 1) (stE D.σ (c 0) D.v)) := by
    rw [show m + 5 + 0 + m = 2 * m + 5 by ring]
    have e2 : Even (2 * m) := even_two_mul m
    rw [T_back, T_back _ _ _ (2 * m + 5 + 1), T_back _ _ _ (2 * m + 5 + 1 + 1), show 2 * m + 5 + 1 + 1 + 1 = 2 * m + 8 by ring, T_self,
      word_lam, show 2 * m + 5 + 1 = 2 * m + 6 by ring, word_h', word_h D c (by omega : 2 * m + 7 ≤ 2 * m + 6 + 1),
      show side D.σ (2 * m + 6 + 1) = 1 - D.σ from s1 _ (e2.add (by decide)), show side D.σ (2 * m + 6) = D.σ from s0 _ (e2.add (by decide)),
      show side D.σ (2 * m + 5) = 1 - D.σ from s1 (2 * m + 4) (e2.add (by decide)), stE_symm, stE_symm, stE_symm, sub_sub_side]
  have eD : T (word D c) D.σ (m + 2) (2 + 0 + m) g = g := by rw [show 2 + 0 + m = m + 2 by ring, T_self]
  unfold pIn pOut
  rw [eA, eB, eC, eD]
  have hD : Group.Abelianization.of D.u / Group.Abelianization.of D.v = Group.Abelianization.of D.a / Group.Abelianization.of D.d /
    Group.Abelianization.of D.lam * Group.Abelianization.of D.mu := hD
  generalize D.σ = σ
  fin_cases σ
  · change Group.Abelianization.of (c 1 * (D.u⁻¹ * c 0)⁻¹) / Group.Abelianization.of ((D.d * (g⁻¹ * D.a)⁻¹)⁻¹ * D.mu) =
      Group.Abelianization.of g / Group.Abelianization.of ((c 1 * (D.v⁻¹ * c 0)⁻¹)⁻¹ * D.lam)
    simp only [map_mul, map_inv]
    exact lab_mul hD
  · change Group.Abelianization.of (D.mu * ((D.a * g⁻¹)⁻¹ * D.d)⁻¹) / Group.Abelianization.of ((c 0 * D.u⁻¹)⁻¹ * c 1) =
      Group.Abelianization.of (D.lam * ((c 0 * D.v⁻¹)⁻¹ * c 1)⁻¹) / Group.Abelianization.of g
    simp only [map_mul, map_inv]
    exact lab_mul' hD

/-! ## The vertices of a closing path -/

/-- The coordinates of a word with the vertex `g` in the middle. -/
def mk (c : Fin (m + 2) → G) (g : G) : Option (Fin (m + 2)) → G := fun o => o.elim g c

section Law

variable (D : Data G) {s L t : ℕ}

lemma Vs_closing {c : Fin (m + 2) → G} (hc : vert D c (2 * m + 8) = D.v) (s t : ℕ) :
    Vs D s (mk c (vert D c (m + 2))) t = vert D c t := by
  rw [vert_eq] at hc
  have hv : ∀ τ, vert D c τ = T (word D c) D.σ 0 τ D.u := fun τ => vert_eq D c τ
  rcases le_or_gt t (2 + s) with h | h
  · rw [Vs1 D _ h, hv t]; rfl
  rcases le_or_gt t (m + 5 + s) with h' | h'
  · rw [Vs2 D _ h h', hv t, hv (m + 2)]
    exact T_trans (word D c) D.σ 0 (m + 2) t D.u
  · rw [Vs3 D _ h', hv t, ← hc]
    exact T_trans (word D c) D.σ 0 (2 * m + 8) t D.u

lemma Vs_rep (hs : s + L ≤ m) (hL : 0 < L) (hc : Cov m s L t) (ht : t ≤ 2 * m + 8) (c : Fin (m + 2) → G) (y : Fin L → G) (g : G) :
    Vs D s (mk (rep s L c y) g) t = Vs D s (mk c g) t := by
  have loc : ∀ τ, (∀ j, min τ t ≤ j → j < max τ t → ¬Seg m s L j) → ∀ x,
      T (word D (rep s L c y)) D.σ τ t x = T (word D c) D.σ τ t x := fun τ h x =>
    T_congr D.σ (fun j h1 h2 => word_rep D hs c y (h j h1 h2)) x
  unfold Cov at hc
  rcases le_or_gt t (2 + s) with h | h
  · rw [Vs1 D _ h, Vs1 D _ h]
    exact loc 0 (fun j h1 h2 => by unfold Seg; omega) _
  rcases le_or_gt t (m + 5 + s) with h' | h'
  · rw [Vs2 D _ h h', Vs2 D _ h h']
    exact loc (m + 2) (fun j h1 h2 => by unfold Seg; omega) _
  · rw [Vs3 D _ h', Vs3 D _ h']
    exact loc (2 * m + 8) (fun j h1 h2 => by unfold Seg; omega) _

lemma Vs_succ (hL : 0 < L) (h : ¬Seg m s L t) (ω : Option (Fin (m + 2)) → G) :
    Vs D s ω (t + 1) = stE (side D.σ t) (word D (col ω) t) (Vs D s ω t) := by
  unfold Seg at h
  rcases (by omega : t + 1 ≤ 2 + s ∨ (2 + s < t ∧ t + 1 ≤ m + 5 + s) ∨ m + 5 + s < t) with h1 | ⟨h1, h2⟩ | h1
  · rw [Vs1 D _ h1, Vs1 D _ (by omega), T_succ]
  · rw [Vs2 D _ (by omega) h2, Vs2 D _ h1 (by omega), T_succ]
  · rw [Vs3 D _ (by omega), Vs3 D _ h1, T_succ]

/-! ## Bounds in the cut experiment -/

variable [Fintype G] [DecidableEq G]

lemma one_vertex (hs : s + L ≤ m) (hL : 0 < L) (hc : Cov m s L t) (h0 : 0 < t) (ht : t < 2 * m + 8) (g : G) :
    (univ.filter fun ω : Option (Fin (m + 2)) → G => Vs D s ω t = g).card * Fintype.card G ≤ Fintype.card G ^ (m + 3) := by
  obtain ⟨o, ho⟩ := exists_inj D hs hL hc h0 ht
  have := fresh_one o (fun ω => Vs D s ω t = g) fun ω a a' h1 h2 => ho ω a a' (h1.trans h2.symm)
  rwa [Fintype.card_option, Fintype.card_fin] at this

lemma two_vertices (hs : s + L ≤ m) (hL : 0 < L) (em : Even m) (huv : D.u ≠ D.v) (had : D.a ≠ D.d) (hmd : D.mu ≠ D.d) {t' : ℕ}
    (hc : Cov m s L t) (hc' : Cov m s L t') (h0 : 0 < t) (htt : t < t') (ht : t' < 2 * m + 8) (hp : t % 2 = t' % 2) :
    (univ.filter fun ω : Option (Fin (m + 2)) → G => Vs D s ω t = Vs D s ω t').card * Fintype.card G ≤ Fintype.card G ^ (m + 3) := by
  rcases exists_pair D hs hL em huv had hmd hc hc' h0 htt ht hp with ⟨o, h⟩ | h
  · have := fresh_one o (fun ω => Vs D s ω t = Vs D s ω t') fun ω a a' h1 h2 => by
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact h4 ω a a' (h1.symm.trans ((h3 ω a).trans ((h3 ω a').symm.trans h2)))
      · exact h3 ω a a' (h1.trans ((h4 ω a).trans ((h4 ω a').symm.trans h2.symm)))
    rwa [Fintype.card_option, Fintype.card_fin] at this
  · rw [filter_eq_empty_iff.2 fun ω _ => h ω, card_empty, zero_mul]
    exact Nat.zero_le _

/-- For a free edge outside the segment: its colour and one of its two vertices. -/
lemma exists_edge (hs : s + L ≤ m) (hL : 0 < L) (hf : FreeEdge m t) (h : ¬Seg m s L t) :
    ∃ (i : Fin (m + 2)) (r : ℕ), Use m t i ∧ (r = t ∨ r = t + 1) ∧ Ind D s (some i) r ∧ Cov m s L r ∧ 0 < r ∧ r < 2 * m + 8 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hf
  unfold Seg at h
  rcases (by omega : t + 1 ≤ 2 + s ∨ (2 + s < t ∧ t < m + 2) ∨ (m + 5 ≤ t ∧ t + 1 ≤ m + 5 + s) ∨ (m + 5 + s < t ∧ t < 2 * m + 5) ∨
    t = 2 * m + 6) with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
  · exact ⟨⟨t, by omega⟩, t, by unfold Use; dsimp only; omega, Or.inl rfl, ind1 D _ (by omega) fun j hj => by
      unfold Use; dsimp only; omega, by unfold Cov; omega, by omega, by omega⟩
  · exact ⟨⟨t, h2⟩, t + 1, by unfold Use; dsimp only; omega, Or.inr rfl, ind2 D _ (by omega) (by omega) fun j hj hj' => by
      unfold Use; dsimp only; omega, by unfold Cov; omega, by omega, by omega⟩
  · exact ⟨⟨t - (m + 3), by omega⟩, t, by unfold Use; dsimp only; omega, Or.inl rfl, ind2 D _ (by omega) (by omega) fun j hj hj' => by
      unfold Use; dsimp only; omega, by unfold Cov; omega, by omega, by omega⟩
  · exact ⟨⟨t - (m + 3), by omega⟩, t + 1, by unfold Use; dsimp only; omega, Or.inr rfl, ind3 D _ (by omega) (by omega)
      fun j hj hj' => by unfold Use; dsimp only; omega, by unfold Cov; omega, by omega, by omega⟩
  · exact ⟨1, 2 * m + 6 + 1, by unfold Use; rw [Fin.val_one]; omega, Or.inr rfl, ind3 D _ (by omega) (by omega)
      fun j hj hj' => by unfold Use; rw [Fin.val_one]; omega, by unfold Cov; omega, by omega, by omega⟩

lemma one_edge (hs : s + L ≤ m) (hL : 0 < L) (hf : FreeEdge m t) (h : ¬Seg m s L t) (g g' : G) :
    (univ.filter fun ω : Option (Fin (m + 2)) → G => Vs D s ω t = g ∧ Vs D s ω (t + 1) = g').card * Fintype.card G ^ 2 ≤
      Fintype.card G ^ (m + 3) := by
  obtain ⟨i, r, h1, h2, h3, h4, h5, h6⟩ := exists_edge D hs hL hf h
  have a1 := one_vertex D hs hL h4 h5 h6 (if r = t then g else g')
  have a2 := fresh (G := G) (some i) (fun ω => Vs D s ω r = if r = t then g else g')
    (fun ω => stE (side D.σ t) (ω (some i)) g = g') (fun ω a h => (h3 ω a).trans h) fun ω a a' h7 h8 => by
      rw [Function.update_self] at h7 h8
      exact stE_inj (h7.trans h8.symm)
  have a3 : (univ.filter fun ω : Option (Fin (m + 2)) → G => Vs D s ω t = g ∧ Vs D s ω (t + 1) = g').card ≤
      (univ.filter fun ω : Option (Fin (m + 2)) → G => (Vs D s ω r = if r = t then g else g') ∧
        stE (side D.σ t) (ω (some i)) g = g').card := by
    refine card_le_card fun ω hω => ?_
    obtain ⟨b1, b2⟩ := (mem_filter.1 hω).2
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rcases h2 with h2 | h2
      · rw [if_pos h2, h2, b1]
      · rw [if_neg (by omega), h2, b2]
    · have := Vs_succ D hL h ω
      rw [word_use D h1, b1, b2] at this
      exact this.symm
  calc _ ≤ _ := Nat.mul_le_mul_right _ a3
    _ = _ * Fintype.card G * Fintype.card G := by rw [pow_two, ← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ a2
    _ ≤ _ := a1

omit [Group G] in
lemma one_colour (i : Fin (m + 2)) (g : G) :
    (univ.filter fun ω : Option (Fin (m + 2)) → G => ω (some i) = g).card * Fintype.card G ≤ Fintype.card G ^ (m + 3) := by
  have := fresh_one (G := G) (some i) (fun ω => ω (some i) = g) fun ω a a' h1 h2 => by
    rw [Function.update_self] at h1 h2; exact h1.trans h2.symm
  rwa [Fintype.card_option, Fintype.card_fin] at this

omit [Group G] in
lemma two_colours {i j : Fin (m + 2)} (hij : i ≠ j) :
    (univ.filter fun ω : Option (Fin (m + 2)) → G => ω (some i) = ω (some j)).card * Fintype.card G ≤ Fintype.card G ^ (m + 3) := by
  have hne : some j ≠ some i := fun e => hij (Option.some_injective _ e).symm
  have := fresh_one (G := G) (some i) (fun ω => ω (some i) = ω (some j)) fun ω a a' h1 h2 => by
    rw [Function.update_self, Function.update_of_ne hne] at h1 h2; exact h1.trans h2.symm
  rwa [Fintype.card_option, Fintype.card_fin] at this

end Law

/-! ## The number of words of the walk -/

section Count

variable [Fintype G] [DecidableEq G]

/-- What `WalkMix` gives for one segment. -/
lemma walks_upper (p1 : WalkMix) {L : ℕ} (eL : Even L) (hL : 2 ≤ L) (h : 8 * (Fintype.card G * bord G) ≤ 2 ^ L) (p p' : G × G) :
    ((univ.filter fun y : Fin L → G => walks y p = p').card : ℝ) ≤
      2 * ((Fintype.card G : ℝ) ^ L / (Fintype.card G * bord G)) := by
  have n0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have b0 : (0 : ℝ) < bord G := by exact_mod_cast (Nat.card_pos : 0 < Nat.card (commutator G))
  by_cases hc : cls p = cls p'
  · have h1 := (abs_le.1 (p1 G L eL hL p.1 p.2 p'.1 p'.2 hc)).2
    have h2 : (4 : ℝ) * (1 / 2) ^ L ≤ 1 / (Fintype.card G * bord G) := by
      have h3 : (8 : ℝ) * (Fintype.card G * bord G) ≤ 2 ^ L := by exact_mod_cast h
      rw [one_div_pow, ← mul_one_div, one_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos n0 b0]
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ L by positivity)
    rw [mul_one_div, ← mul_assoc] at h3
    linarith
  · rw [filter_eq_empty_iff.2 fun y _ hy => hc (by rw [← hy, cls_walks]), card_empty, Nat.cast_zero]
    positivity

lemma walks_lower (p1 : WalkMix) {L : ℕ} (eL : Even L) (hL : 2 ≤ L) (h : 8 * (Fintype.card G * bord G) ≤ 2 ^ L) (p p' : G × G)
    (hc : cls p = cls p') :
    (Fintype.card G : ℝ) ^ L / (Fintype.card G * bord G) / 2 ≤ ((univ.filter fun y : Fin L → G => walks y p = p').card : ℝ) := by
  have n0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have b0 : (0 : ℝ) < bord G := by exact_mod_cast (Nat.card_pos : 0 < Nat.card (commutator G))
  have h1 := (abs_le.1 (p1 G L eL hL p.1 p.2 p'.1 p'.2 hc)).1
  have h2 : (4 : ℝ) * (1 / 2) ^ L ≤ 1 / (Fintype.card G * bord G) / 2 := by
    have h3 : (8 : ℝ) * (Fintype.card G * bord G) ≤ 2 ^ L := by exact_mod_cast h
    rw [one_div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ L by positivity)
  have e : (Fintype.card G : ℝ) ^ L * (1 / (Fintype.card G * bord G) / 2) = (Fintype.card G : ℝ) ^ L / (Fintype.card G * bord G) / 2 := by
    ring
  rw [e, ← mul_assoc] at h3
  linarith

end Count

theorem pathLawStep : PathLawStep := by
  intro p1
  refine ⟨4, 2, ?_⟩
  intro G _ _ _ hn D huv had hmd hlab n m S
  set l := Nat.clog 2 n with hl
  set L := 8 * l with hLd
  have l1 : 1 ≤ l := Nat.clog_pos (by norm_num) hn
  have hm : m = 3 * L := by change 24 * Nat.clog 2 n = _; omega
  have eL : Even L := ⟨4 * l, by omega⟩
  have em : Even m := ⟨12 * l, by omega⟩
  have hL : 0 < L := by omega
  -- the size of the segment
  have big : ∀ q, L ≤ q → 8 * (Fintype.card G * bord G) ≤ 2 ^ q := by
    intro q hq
    have h1 : n ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) n
    have h2 : bord G ≤ n := by
      have := Subgroup.card_le_card_group (commutator G)
      rwa [Nat.card_eq_fintype_card (α := G)] at this
    calc 8 * (n * bord G) ≤ 2 ^ 3 * (2 ^ l * 2 ^ l) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul h1 (h2.trans h1))
      _ = 2 ^ (3 + (l + l)) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have b0 : (0 : ℝ) < bord G := by exact_mod_cast (Nat.card_pos : 0 < Nat.card (commutator G))
  have hS : (n : ℝ) ^ (m + 3) ≤ 2 * (n * bord G) * S.card := by
    have h1 := closing_count D em (B := (n : ℝ) ^ m / (n * bord G) / 2) fun c g =>
      walks_lower p1 em (by omega) (big m (by omega)) _ _ (cls_eq em D hlab c g)
    have h2 : (n : ℝ) ^ m / (n * bord G) / 2 * (n : ℝ) ^ (m + 3) = (n : ℝ) ^ m * ((n : ℝ) ^ (m + 3) / (2 * (n * bord G))) := by
      field_simp
    have h1 : (n : ℝ) ^ m / (n * bord G) / 2 * (n : ℝ) ^ (m + 3) ≤ (n : ℝ) ^ m * S.card := h1
    rw [h2] at h1
    have h3 := le_of_mul_le_mul_left h1 (by positivity)
    rwa [div_le_iff₀ (by positivity), mul_comm] at h3
  have Spos : 0 < S.card := by
    have h1 : (0 : ℝ) < (n : ℝ) ^ (m + 3) := by positivity
    have h2 := h1.trans_le hS
    have h3 : (0 : ℝ) < S.card := by
      by_contra h
      have : (S.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [this, mul_zero] at h2
      exact lt_irrefl _ h2
    exact_mod_cast h3
  -- an event, seen in the cut experiment
  have event : ∀ (s : ℕ), Even s → s + L ≤ m → ∀ (E' : (Fin (m + 2) → G) → Prop) (E : (Option (Fin (m + 2)) → G) → Prop)
      [DecidablePred E'] [DecidablePred E] (j : ℕ),
      (∀ c, vert D c (2 * m + 8) = D.v → E' c → E (mk c (vert D c (m + 2)))) →
      (∀ c (y : Fin L → G) g, E (mk (rep s L c y) g) → E (mk c g)) →
      (univ.filter E).card * n ^ j ≤ n ^ (m + 3) → (S.filter E').card * n ^ j ≤ 4 * S.card := by
    intro s es hs E' E _ _ j h1 h2 h3
    have h4 := cut_count D hs es eL em (walks_upper p1 eL (by omega) (big L le_rfl)) E' (fun c g => E (mk c g)) h1 h2
    have h5 : ∑ g, ((univ.filter fun c : Fin (m + 2) → G => E (mk c g)).card : ℝ) = (univ.filter E).card := by
      rw [← Nat.cast_sum]
      congr 1
      rw [card_filter, ← Equiv.sum_comp (Equiv.piOptionEquivProd (β := fun _ : Option (Fin (m + 2)) => G)).symm, Fintype.sum_prod_type]
      refine sum_congr rfl fun g _ => ?_
      rw [card_filter]
      refine sum_congr rfl fun c _ => ?_
      have : (Equiv.piOptionEquivProd (β := fun _ : Option (Fin (m + 2)) => G)).symm (g, c) = mk c g := by
        funext o; cases o <;> rfl
      rw [this]
    rw [h5] at h4
    have h6 : (n : ℝ) ^ L * ((S.filter E').card : ℝ) ≤ (n : ℝ) ^ L * (2 / (n * bord G) * (univ.filter E).card) := by
      refine h4.trans (le_of_eq ?_)
      change 2 * ((n : ℝ) ^ L / (n * bord G)) * _ = _
      ring
    have h7 := le_of_mul_le_mul_left h6 (by positivity)
    have h8 : ((univ.filter E).card : ℝ) * (n : ℝ) ^ j ≤ (n : ℝ) ^ (m + 3) := by exact_mod_cast h3
    have h9 : ((S.filter E').card : ℝ) * (n : ℝ) ^ j ≤ 4 * S.card := by
      calc ((S.filter E').card : ℝ) * (n : ℝ) ^ j ≤ 2 / (n * bord G) * (univ.filter E).card * (n : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right h7 (by positivity)
        _ = 2 / (n * bord G) * ((univ.filter E).card * (n : ℝ) ^ j) := by ring
        _ ≤ 2 / (n * bord G) * (2 * (n * bord G) * S.card) := mul_le_mul_of_nonneg_left (h8.trans hS) (by positivity)
        _ = 4 * S.card := by field_simp; ring
    exact_mod_cast h9
  have ev : ∀ k, Even (k * L) := fun k => eL.mul_left k
  -- one vertex
  have single : ∀ t, 0 < t → t < 2 * m + 8 → ∀ g : G, (S.filter fun c => vert D c t = g).card * n ≤ 4 * S.card := by
    intro t h0 ht g
    obtain ⟨k, hk, hc⟩ : ∃ k, k * L + L ≤ m ∧ Cov m (k * L) L t := by
      unfold Cov
      rcases (by omega : t ≤ 2 ∨ (2 + L ≤ t ∧ t ≤ m + 5) ∨ m + 5 + L ≤ t ∨ (2 < t ∧ t < 2 + L) ∨ (m + 5 < t ∧ t < m + 5 + L)) with
        h | h | h | h | h
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
    have := event (k * L) (ev k) hk (fun c => vert D c t = g) (fun ω => Vs D (k * L) ω t = g) 1
      (fun c h1 h2 => (Vs_closing D h1 _ _).trans h2) (fun c y g' h1 => (Vs_rep D hk hL hc ht.le c y g').symm.trans h1)
      (by rw [pow_one]; exact one_vertex D hk hL hc h0 ht g)
    rwa [pow_one] at this
  refine ⟨card_pos.1 Spos, single, ?_, ?_, ?_, ?_⟩
  · intro t t' htt ht hside
    have hp : t % 2 = t' % 2 := by
      have hne : D.σ ≠ 1 - D.σ := by
        generalize D.σ = σ
        fin_cases σ <;> decide
      unfold side at hside
      rcases Nat.mod_two_eq_zero_or_one t with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one t' with h2 | h2
      · omega
      · rw [if_pos h1, if_neg (by omega)] at hside; exact absurd hside hne
      · rw [if_neg (by omega), if_pos h2] at hside; exact absurd hside.symm hne
      · omega
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · rcases Nat.lt_or_ge t' (2 * m + 8) with h1 | h1
      · refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun c hc => ?_)) (single t' htt h1 D.u)
        exact mem_filter.2 ⟨(mem_filter.1 hc).1, (mem_filter.1 hc).2.symm⟩
      · have e : t' = 2 * m + 8 := le_antisymm ht h1
        subst e
        rw [filter_eq_empty_iff.2 fun c hc h2 => huv (h2.trans (mem_filter.1 hc).2), card_empty, zero_mul]
        exact Nat.zero_le _
    rcases Nat.lt_or_ge t' (2 * m + 8) with h1 | h1
    · obtain ⟨k, hk, hc, hc'⟩ : ∃ k, k * L + L ≤ m ∧ Cov m (k * L) L t ∧ Cov m (k * L) L t' := by
        have one : ∀ q, ∃ b < 3, ∀ k < 3, k ≠ b → Cov m (k * L) L q := by
          intro q
          have : ∀ k < 3, ¬Cov m (k * L) L q → (2 + k * L < q ∧ q < 2 + k * L + L) ∨ (m + 5 + k * L < q ∧ q < m + 5 + k * L + L) := by
            intro k _ h; unfold Cov at h; omega
          by_contra hcon
          push Not at hcon
          obtain ⟨k0, a1, a2, a3⟩ := hcon 0 (by norm_num)
          obtain ⟨k1, b1, b2, b3⟩ := hcon k0 a1
          have c1 := this k0 a1 a3
          have c2 := this k1 b1 b3
          interval_cases k0 <;> interval_cases k1 <;> omega
        obtain ⟨b, b1, b2⟩ := one t
        obtain ⟨b', b1', b2'⟩ := one t'
        obtain ⟨k, k1, k2, k3⟩ : ∃ k < 3, k ≠ b ∧ k ≠ b' := by
          rcases (by omega : (0 ≠ b ∧ 0 ≠ b') ∨ (1 ≠ b ∧ 1 ≠ b') ∨ (2 ≠ b ∧ 2 ≠ b')) with h | h | h
          exacts [⟨0, by norm_num, h⟩, ⟨1, by norm_num, h⟩, ⟨2, by norm_num, h⟩]
        exact ⟨k, by interval_cases k <;> omega, b2 k k1 k2, b2' k k1 k3⟩
      have := event (k * L) (ev k) hk (fun c => vert D c t = vert D c t') (fun ω => Vs D (k * L) ω t = Vs D (k * L) ω t') 1
        (fun c h1 h2 => ((Vs_closing D h1 _ _).trans h2).trans (Vs_closing D h1 _ _).symm)
        (fun c y g' h2 => ((Vs_rep D hk hL hc (by omega) c y g').symm.trans h2).trans (Vs_rep D hk hL hc' h1.le c y g'))
        (by rw [pow_one]; exact two_vertices D hk hL em huv had hmd hc hc' h0 htt h1 hp)
      rwa [pow_one] at this
    · have e : t' = 2 * m + 8 := le_antisymm ht h1
      subst e
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun c hc => ?_)) (single t h0 htt D.v)
      obtain ⟨h2, h3⟩ := mem_filter.1 hc
      exact mem_filter.2 ⟨h2, h3.trans (mem_filter.1 h2).2⟩
  · intro i g
    obtain ⟨k, hk, hc⟩ : ∃ k, k * L + L ≤ m ∧ ¬(2 + k * L ≤ i.1 ∧ i.1 < 2 + k * L + L) := by
      by_cases h : 2 + L ≤ i.1
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
    have := event (k * L) (ev k) hk (fun c => c i = g) (fun ω => ω (some i) = g) 1 (fun c _ h2 => h2)
      (fun c y g' h1 => (rep_out hc).symm.trans h1) (by rw [pow_one]; exact one_colour i g)
    rwa [pow_one] at this
  · intro i j hij
    obtain ⟨k, hk, hc, hc'⟩ : ∃ k, k * L + L ≤ m ∧ ¬(2 + k * L ≤ i.1 ∧ i.1 < 2 + k * L + L) ∧ ¬(2 + k * L ≤ j.1 ∧ j.1 < 2 + k * L + L) := by
      rcases (by omega : (¬(2 ≤ i.1 ∧ i.1 < 2 + L) ∧ ¬(2 ≤ j.1 ∧ j.1 < 2 + L)) ∨
        (¬(2 + L ≤ i.1 ∧ i.1 < 2 + L + L) ∧ ¬(2 + L ≤ j.1 ∧ j.1 < 2 + L + L)) ∨
        (¬(2 + 2 * L ≤ i.1 ∧ i.1 < 2 + 2 * L + L) ∧ ¬(2 + 2 * L ≤ j.1 ∧ j.1 < 2 + 2 * L + L))) with h | h | h
      · exact ⟨0, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
      · exact ⟨2, by omega, by omega, by omega⟩
    have := event (k * L) (ev k) hk (fun c => c i = c j) (fun ω => ω (some i) = ω (some j)) 1 (fun c _ h2 => h2)
      (fun c y g' h1 => ((rep_out hc).symm.trans h1).trans (rep_out hc')) (by rw [pow_one]; exact two_colours hij)
    rwa [pow_one] at this
  · intro t hf g g'
    obtain ⟨k, hk, hc⟩ : ∃ k, k * L + L ≤ m ∧ ¬Seg m (k * L) L t := by
      unfold Seg
      by_cases h : (2 ≤ t ∧ t < 2 + L) ∨ (m + 5 ≤ t ∧ t < m + 5 + L)
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    have c1 : Cov m (k * L) L t := by unfold Seg at hc; unfold Cov; omega
    have c2 : Cov m (k * L) L (t + 1) := by unfold Seg at hc; unfold Cov; omega
    have ht := hf.2.1
    exact event (k * L) (ev k) hk (fun c => vert D c t = g ∧ vert D c (t + 1) = g')
      (fun ω => Vs D (k * L) ω t = g ∧ Vs D (k * L) ω (t + 1) = g') 2
      (fun c h1 h2 => ⟨(Vs_closing D h1 _ _).trans h2.1, (Vs_closing D h1 _ _).trans h2.2⟩)
      (fun c y g' h1 => ⟨(Vs_rep D hk hL c1 (by omega) c y g').symm.trans h1.1, (Vs_rep D hk hL c2 (by omega) c y g').symm.trans h1.2⟩)
      (one_edge D hk hL hf hc g g')

end Groups.PG
