module

public import Groups.PathsGroup.Defs
public import Groups.Paths.Cells

/-!
# The assembly (`AssemblyStep : PathLaw → PathsGroup`)

Common colours `λ`, one random closing path for each pair, conditioning on the absence of defects.
-/

@[expose] public section

namespace Groups.PG

open Finset Filter
open scoped Classical

/-! ## Products of uniform laws -/

section Product

variable {I X : Type} [Fintype I] [DecidableEq I] (S : I → Finset X)

noncomputable def pr (A : (I → X) → Prop) : ℝ :=
  (((Fintype.piFinset S).filter A).card : ℝ) / (Fintype.piFinset S).card

theorem pr_nonneg (A : (I → X) → Prop) : 0 ≤ pr S A := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

variable [DecidableEq X]

theorem card_one (l : I) (A : X → Prop) :
    ((Fintype.piFinset S).filter fun c => A (c l)).card =
      ((S l).filter A).card * ∏ i ∈ univ.erase l, (S i).card := by
  have e : ((Fintype.piFinset S).filter fun c => A (c l)) =
      Fintype.piFinset (Function.update S l ((S l).filter A)) := by
    ext c
    simp only [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h, a⟩ i
      by_cases q : i = l
      · subst q; rw [Function.update_self]; exact mem_filter.2 ⟨h i, a⟩
      · rw [Function.update_of_ne q]; exact h i
    · intro h
      have hl := h l
      rw [Function.update_self, mem_filter] at hl
      refine ⟨fun i => ?_, hl.2⟩
      by_cases q : i = l
      · subst q; exact hl.1
      · have := h i; rwa [Function.update_of_ne q] at this
  rw [e, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ l), Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.1 hi).1]

theorem pr_one (l : I) (ne : ∀ i, (S i).Nonempty) (A : X → Prop) (B : ℝ) (h : (((S l).filter A).card : ℝ) ≤ B * (S l).card) :
    pr S (fun c => A (c l)) ≤ B := by
  have pos : (0 : ℝ) < (Fintype.piFinset S).card := by
    exact_mod_cast card_pos.2 (Fintype.piFinset_nonempty.2 ne)
  unfold pr
  rw [div_le_iff₀ pos, card_one S l A, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ l)]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (prod_nonneg fun _ _ => Nat.cast_nonneg _)

theorem pr_two (l l' : I) (ne' : l ≠ l') (ne : ∀ i, (S i).Nonempty) (A : X → X → Prop) (B : ℝ)
    (h : ∀ y ∈ S l', (((S l).filter fun x => A x y).card : ℝ) ≤ B * (S l).card) :
    pr S (fun c => A (c l) (c l')) ≤ B := by
  have pos : (0 : ℝ) < (Fintype.piFinset S).card := by
    exact_mod_cast card_pos.2 (Fintype.piFinset_nonempty.2 ne)
  unfold pr
  rw [div_le_iff₀ pos]
  have split : ((Fintype.piFinset S).filter fun c => A (c l) (c l')).card =
      ∑ y ∈ S l', ((Fintype.piFinset (Function.update S l' {y})).filter fun c => A (c l) y).card := by
    rw [card_eq_sum_card_fiberwise (f := fun c : I → X => c l') (t := S l')
      (fun c hc => Fintype.mem_piFinset.1 (mem_filter.1 hc).1 l')]
    refine sum_congr rfl fun y hy => congrArg card ?_
    ext c
    simp only [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨h1, a⟩, e⟩
      refine ⟨fun i => ?_, e ▸ a⟩
      by_cases q : i = l'
      · subst q; rw [Function.update_self]; exact mem_singleton.2 e
      · rw [Function.update_of_ne q]; exact h1 i
    · rintro ⟨h1, a⟩
      have e : c l' = y := by
        have := h1 l'
        rw [Function.update_self] at this
        exact mem_singleton.1 this
      refine ⟨⟨fun i => ?_, e.symm ▸ a⟩, e⟩
      by_cases q : i = l'
      · subst q; rw [e]; exact hy
      · have := h1 i; rwa [Function.update_of_ne q] at this
  set P : ℝ := ∏ i ∈ (univ.erase l').erase l, ((S i).card : ℝ) with hP
  have P0 : 0 ≤ P := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have lm : l ∈ univ.erase l' := mem_erase.2 ⟨ne', mem_univ _⟩
  have total : ((Fintype.piFinset S).card : ℝ) = (S l').card * ((S l).card * P) := by
    rw [Fintype.card_piFinset, Nat.cast_prod, ← mul_prod_erase univ _ (mem_univ l'),
      ← mul_prod_erase (univ.erase l') _ lm]
  have each : ∀ y ∈ S l', (((Fintype.piFinset (Function.update S l' {y})).filter fun c => A (c l) y).card : ℝ) ≤
      B * ((S l).card * P) := by
    intro y hy
    rw [card_one (Function.update S l' {y}) l fun x => A x y, Function.update_of_ne ne']
    have e : ∏ i ∈ univ.erase l, (Function.update S l' {y} i).card = ∏ i ∈ (univ.erase l').erase l, (S i).card := by
      have lm' : l' ∈ univ.erase l := mem_erase.2 ⟨ne'.symm, mem_univ _⟩
      rw [← mul_prod_erase (univ.erase l) _ lm', Function.update_self, card_singleton, one_mul, erase_right_comm]
      exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.1 (mem_erase.1 hi).2).1]
    rw [e, Nat.cast_mul, Nat.cast_prod, ← hP, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h y hy) P0
  rw [split, Nat.cast_sum]
  refine (sum_le_sum each).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, total]
  ring

end Product

/-! ## Uniform coordinates -/

theorem count_ind {T α : Type} [Fintype T] [DecidableEq T] [Fintype α] [DecidableEq α] (i : T) (g : (T → α) → α)
    (ind : ∀ ω z, g (Function.update ω i z) = g ω) :
    (univ.filter fun ω : T → α => ω i = g ω).card * Fintype.card α = Fintype.card (T → α) := by
  rw [← card_univ (α := α), ← card_product, ← card_univ (α := T → α)]
  refine card_bij' (fun p _ => Function.update p.1 i p.2) (fun ω _ => (Function.update ω i (g ω), ω i))
    (fun _ _ => mem_univ _) (fun ω _ => ?_) (fun p hp => ?_) (fun ω _ => ?_)
  · refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩
    show Function.update ω i (g ω) i = g (Function.update ω i (g ω))
    rw [Function.update_self, ind]
  · have h := (mem_filter.1 (mem_product.1 hp).1).2
    refine Prod.ext ?_ ?_
    · simp only [ind, Function.update_idem]
      rw [← h, Function.update_eq_self]
    · simp
  · simp

/-! ## The symbols of the colours -/

/-- `inl 0 = a`, `inl 1 = d`, `inl 2 = λ`, `inr i` = the chosen colour `i`. The colour `μ` is counted as a `λ`. -/
abbrev Sym (m : ℕ) := Fin 3 ⊕ Fin (m + 2)

/-- The symbol of the edge `t`. -/
def kd (m t : ℕ) : Sym m :=
  if t = 0 then .inr 0
  else if t = 1 then .inr 1
  else if h : t < m + 2 then .inr ⟨t, h⟩
  else if t = m + 2 then .inl 0
  else if t = m + 3 then .inl 1
  else if t = m + 4 then .inl 2
  else if h : t - (m + 3) < m + 2 then .inr ⟨t - (m + 3), h⟩
  else if t = 2 * m + 5 then .inl 2
  else if t = 2 * m + 6 then .inr 1
  else .inr 0

theorem kd_cases (m t : ℕ) (ht : t < 2 * m + 8) :
    (∃ i : Fin (m + 2), kd m t = .inr i ∧ ((t = i.val ∧ t < m + 2) ∨ (t = m + 3 + i.val ∧ m + 4 < t) ∨
      (i.val = 0 ∧ t = 2 * m + 7) ∨ (i.val = 1 ∧ t = 2 * m + 6))) ∨
    (kd m t = .inl 0 ∧ t = m + 2) ∨ (kd m t = .inl 1 ∧ t = m + 3) ∨ (kd m t = .inl 2 ∧ (t = m + 4 ∨ t = 2 * m + 5)) := by
  unfold kd
  by_cases h0 : t = 0
  · rw [if_pos h0]; exact Or.inl ⟨0, rfl, Or.inl ⟨h0, by omega⟩⟩
  rw [if_neg h0]
  by_cases h1 : t = 1
  · rw [if_pos h1]; exact Or.inl ⟨1, rfl, Or.inl ⟨h1, by omega⟩⟩
  rw [if_neg h1]
  by_cases h2 : t < m + 2
  · rw [dif_pos h2]; exact Or.inl ⟨⟨t, h2⟩, rfl, Or.inl ⟨rfl, h2⟩⟩
  rw [dif_neg h2]
  by_cases h3 : t = m + 2
  · rw [if_pos h3]; exact Or.inr (Or.inl ⟨rfl, h3⟩)
  rw [if_neg h3]
  by_cases h4 : t = m + 3
  · rw [if_pos h4]; exact Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩))
  rw [if_neg h4]
  by_cases h5 : t = m + 4
  · rw [if_pos h5]; exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h5⟩))
  rw [if_neg h5]
  by_cases h6 : t - (m + 3) < m + 2
  · rw [dif_pos h6]
    exact Or.inl ⟨⟨t - (m + 3), h6⟩, rfl, Or.inr (Or.inl ⟨by simp only; omega, by omega⟩)⟩
  rw [dif_neg h6]
  by_cases h7 : t = 2 * m + 5
  · rw [if_pos h7]; exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr h7⟩))
  rw [if_neg h7]
  by_cases h8 : t = 2 * m + 6
  · rw [if_pos h8]; exact Or.inl ⟨1, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, h8⟩))⟩
  rw [if_neg h8]
  exact Or.inl ⟨0, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩

theorem kd_inj {m t t' : ℕ} (even : Even m) (hm : 2 ≤ m) (ht : t < 2 * m + 8) (ht' : t' < 2 * m + 8) (par : t % 2 = t' % 2)
    (h : kd m t = kd m t') : t = t' := by
  obtain ⟨r, hr⟩ := even
  rcases kd_cases m t ht with ⟨i, e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩ <;>
    rcases kd_cases m t' ht' with ⟨i', e', c'⟩ | ⟨e', c'⟩ | ⟨e', c'⟩ | ⟨e', c'⟩ <;>
    rw [e, e'] at h
  · have q : i.val = i'.val := congrArg Fin.val (Sum.inr.inj h)
    omega
  all_goals first
    | omega
    | exact absurd (Sum.inl.inj h) (by decide)
    | exact absurd h (by simp)

theorem kd_a {m t : ℕ} (ht : t < 2 * m + 8) (h : kd m t = .inl 0) : t = m + 2 := by
  rcases kd_cases m t ht with ⟨i, e, -⟩ | ⟨-, c⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · rw [e] at h; exact absurd h (by simp)
  · exact c
  · rw [e] at h; exact absurd (Sum.inl.inj h) (by decide)
  · rw [e] at h; exact absurd (Sum.inl.inj h) (by decide)

theorem kd_d {m t : ℕ} (ht : t < 2 * m + 8) (h : kd m t = .inl 1) : t = m + 3 := by
  rcases kd_cases m t ht with ⟨i, e, -⟩ | ⟨e, -⟩ | ⟨-, c⟩ | ⟨e, -⟩
  · rw [e] at h; exact absurd h (by simp)
  · rw [e] at h; exact absurd (Sum.inl.inj h) (by decide)
  · exact c
  · rw [e] at h; exact absurd (Sum.inl.inj h) (by decide)

/-- The symbols of the two matchings. -/
def lk (m : ℕ) (j : Fin (m + 5)) : Sym m := if j.val = 0 then .inl 0 else kd m (2 * j.val - 1)
def rk (m : ℕ) (j : Fin (m + 5)) : Sym m := if j.val = 0 then .inl 1 else kd m (2 * j.val - 2)

theorem lk_bij {m : ℕ} (even : Even m) (hm : 2 ≤ m) : Function.Bijective (lk m) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => ?_, by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  obtain ⟨r, hr⟩ := id even
  have i5 := i.isLt
  have j5 := j.isLt
  unfold lk at h
  split_ifs at h with a b b
  · exact Fin.ext (by omega)
  · have := kd_a (by omega) h.symm
    omega
  · have := kd_a (by omega) h
    omega
  · have := kd_inj even hm (by omega) (by omega) (by omega) h
    exact Fin.ext (by omega)

theorem rk_bij {m : ℕ} (even : Even m) (hm : 2 ≤ m) : Function.Bijective (rk m) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => ?_, by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  obtain ⟨r, hr⟩ := id even
  have i5 := i.isLt
  have j5 := j.isLt
  unfold rk at h
  split_ifs at h with a b b
  · exact Fin.ext (by omega)
  · have := kd_d (by omega) h.symm
    omega
  · have := kd_d (by omega) h
    omega
  · have := kd_inj even hm (by omega) (by omega) (by omega) h
    exact Fin.ext (by omega)

/-! ## The paths of one operation -/

section Cells

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {k m : ℕ}
variable (D : Fin k → Data G)

/-- The edge `t` of a path, as a cell. -/
def edge (E : Data G) (c : Fin (m + 2) → G) (t : ℕ) : G × G :=
  if side E.σ t = 0 then (vert E c t, vert E c (t + 1)) else (vert E c (t + 1), vert E c t)

/-- The name of a cell on the side `κ`. -/
def pj (p : G × G) (κ : Fin 2) : G := if κ = 0 then p.1 else p.2

theorem side_succ (σ : Fin 2) (t : ℕ) : side σ (t + 1) = 1 - side σ t := by
  have h : ∀ x : Fin 2, 1 - (1 - x) = x := by decide
  unfold side
  rcases Nat.mod_two_eq_zero_or_one t with q | q
  · rw [if_pos q, if_neg (by omega)]
  · rw [if_neg (by omega : ¬t % 2 = 0), if_pos (by omega : (t + 1) % 2 = 0), h]

theorem pj_edge (E : Data G) (c : Fin (m + 2) → G) (t : ℕ) :
    pj (edge E c t) (side E.σ t) = vert E c t ∧ pj (edge E c t) (side E.σ (t + 1)) = vert E c (t + 1) := by
  rw [side_succ]
  unfold pj edge
  have two : side E.σ t = 0 ∨ side E.σ t = 1 :=
    (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) _
  have e1 : (1 : Fin 2) - 0 = 1 := by decide
  have e2 : (1 : Fin 2) - 1 = 0 := by decide
  rcases two with h | h <;> simp [h, e1, e2]

theorem colour_edge (E : Data G) (c : Fin (m + 2) → G) (t : ℕ) : (edge E c t).1 * (edge E c t).2 = word E c t := by
  unfold edge
  have s : vert E c (t + 1) = if side E.σ t = 0 then (vert E c t)⁻¹ * word E c t
      else word E c t * (vert E c t)⁻¹ := rfl
  split_ifs with h
  · show vert E c t * vert E c (t + 1) = _
    rw [s, if_pos h, mul_inv_cancel_left]
  · show vert E c (t + 1) * vert E c t = _
    rw [s, if_neg h, inv_mul_cancel_right]

/-- The value of a symbol; `lam` are the common colours. -/
def val (c : Fin k → Fin (m + 2) → G) (p : Fin k × Sym m) : G :=
  match p.2 with
  | .inl i => ![(D p.1).a, (D p.1).d, (D p.1).lam] i
  | .inr i => c p.1 i

/-- `μ` of the pair `l` is `λ` of the pair `nxt l`. -/
def tau (nxt : Fin k → Fin k) (p : Fin k × Sym m) (t : ℕ) : Fin k × Sym m :=
  (if t = m + 4 then nxt p.1 else p.1, p.2)

theorem word_eq (nxt : Fin k → Fin k) (mu : ∀ l, (D l).mu = (D (nxt l)).lam) (c : Fin k → Fin (m + 2) → G) (l : Fin k)
    (hm : 2 ≤ m) (t : ℕ) : word (D l) (c l) t = val D c (tau nxt (l, kd m t) t) := by
  unfold word kd val tau
  by_cases h4 : t = m + 4
  · have a : t ≠ 0 := by omega
    have b : t ≠ 1 := by omega
    have c' : ¬t < m + 2 := by omega
    have d : t ≠ m + 2 := by omega
    have e : t ≠ m + 3 := by omega
    simp only [if_neg a, if_neg b, dif_neg c', if_neg d, if_neg e, if_pos h4]
    exact mu l
  · simp only [if_neg h4]
    split_ifs <;> rfl

end Cells

end Groups.PG
