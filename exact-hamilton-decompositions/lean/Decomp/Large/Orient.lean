module

public import Decomp.Large.Fill

@[expose] public section

/-!
# An orientation whose energy is half of the energy of the graph

Every edge is oriented by a sign; `sign_choice` on the matrices `u uᵀ - v vᵀ`, with `u = e_x - e'_y` and `v = e_y - e'_x`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Matrix Realization Decomp.Sector Decomp.Thin Decomp.Extract

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vector of the arc `x → y`: its product with `f` is `f x - f' y`. -/
def av (x y : V) : V ⊕ V → ℝ := Pi.single (.inl x) 1 - Pi.single (.inr y) 1

lemma av_dot (x y : V) (f : V ⊕ V → ℝ) : av x y ⬝ᵥ f = f (.inl x) - f (.inr y) := by simp [av, sub_dotProduct]

lemma qf_vec {n : Type} [Fintype n] [DecidableEq n] (u : n → ℝ) (f : n → ℝ) : qf (vecMulVec u u) f = (u ⬝ᵥ f) ^ 2 := by
  rw [qf, vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul, dotProduct_comm f u, pow_two]

/-- The matrix of an edge. -/
def em (x y : V) : Matrix (V ⊕ V) (V ⊕ V) ℝ := vecMulVec (av x y) (av x y) - vecMulVec (av y x) (av y x)

lemma em_symm (x y : V) : (em x y)ᵀ = em x y := by simp [em, transpose_sub, transpose_vecMulVec]

lemma qf_sub' {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) (f : n → ℝ) : qf (A - B) f = qf A f - qf B f := by simp only [qf, sub_mulVec, dotProduct_sub]

lemma em_qf (x y : V) (f : V ⊕ V → ℝ) : qf (em x y) f = (f (.inl x) - f (.inr y)) ^ 2 - (f (.inl y) - f (.inr x)) ^ 2 := by
  rw [em, qf_sub', qf_vec, qf_vec, av_dot, av_dot]

lemma em_sq {x y : V} (h : x ≠ y) (f : V ⊕ V → ℝ) : qf (em x y * em x y) f = 2 * (f (.inl x) - f (.inr y)) ^ 2 + 2 * (f (.inl y) - f (.inr x)) ^ 2 := by
  have e : em x y *ᵥ f = (f (.inl x) - f (.inr y)) • av x y - (f (.inl y) - f (.inr x)) • av y x := by
    rw [em, sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, av_dot, av_dot, op_smul_eq_smul, op_smul_eq_smul]
  rw [qf, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, em_symm, e]
  have h1 : av x y ⬝ᵥ av x y = 2 := by rw [av_dot]; simp [av]; norm_num
  have h2 : av y x ⬝ᵥ av y x = 2 := by rw [av_dot]; simp [av]; norm_num
  have h3 : av x y ⬝ᵥ av y x = 0 := by rw [av_dot]; simp [av, h, Ne.symm h]
  have h4 : av y x ⬝ᵥ av x y = 0 := by rw [dotProduct_comm, h3]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2, h3, h4]
  ring

theorem orientation {G : SimpleGraph V} {d w : ℕ} (hG : IsRegular G d) (hw : 1 ≤ w) (hN : (2 * Fintype.card V : ℝ) ≤ Real.exp w) :
    ∃ O : V → V → Prop, (∀ x y, O x y → G.Adj x y) ∧ (∀ x y, O x y → ¬ O y x) ∧ (∀ x y, G.Adj x y → O x y ∨ O y x) ∧
      ∀ f : V ⊕ V → ℝ, |En (ones O) f - En (ones G.Adj) f / 2| ≤ 6 * √(d * w) * ∑ x, f x ^ 2 := by
  classical
  let ix : V → Fin (Fintype.card V) := Fintype.equivFin V
  have ixi : Function.Injective ix := (Fintype.equivFin V).injective
  let E := {z : V × V // G.Adj z.1 z.2 ∧ ix z.1 < ix z.2}
  -- sums over the edges
  have sumE : ∀ g : V → V → ℝ, ∑ z : E, (g z.1.1 z.1.2 + g z.1.2 z.1.1) = ∑ x, ∑ y, ones G.Adj x y * g x y := by
    intro g
    have h1 : ∀ x y, ones G.Adj x y * g x y = (if G.Adj x y ∧ ix x < ix y then g x y else 0) + if G.Adj y x ∧ ix y < ix x then g x y else 0 := by
      intro x y
      by_cases c : G.Adj x y
      · rw [ones_of c]
        rcases lt_trichotomy (ix x) (ix y) with h | h | h
        · simp [c, h, h.le, not_lt.2 h.le]
        · exact absurd (ixi h) c.ne
        · simp [c, c.symm, h, not_lt.2 h.le]
      · have c' : ¬ G.Adj y x := fun h => c h.symm
        simp [ones_not c, c, c']
    rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => h1 x y]
    simp only [sum_add_distrib]
    congr 1
    · rw [← Fintype.sum_prod_type (f := fun z : V × V => if G.Adj z.1 z.2 ∧ ix z.1 < ix z.2 then g z.1 z.2 else 0), ← sum_filter]
      exact (sum_subtype _ (fun z => by simp) fun z : V × V => g z.1 z.2).symm
    · rw [sum_comm, ← Fintype.sum_prod_type (f := fun z : V × V => if G.Adj z.1 z.2 ∧ ix z.1 < ix z.2 then g z.2 z.1 else 0), ← sum_filter]
      exact (sum_subtype _ (fun z => by simp) fun z : V × V => g z.2 z.1).symm
  have rowG : ∀ x, ∑ y, ones G.Adj x y ≤ (d : ℝ) := fun x => by rw [Reserve.sum_ones_row]; exact (by exact_mod_cast (hG x).le)
  have colG : ∀ y, ∑ x, ones G.Adj x y ≤ (d : ℝ) := fun y => by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (rowG y)
    unfold ones; congr 1; exact propext (G.adj_comm _ _)
  obtain ⟨ε, hε⟩ := sign_choice (fun z : E => em z.1.1 z.1.2) (fun z => em_symm _ _) (v := 4 * d) (by positivity) (fun f => by
    rw [sum_congr rfl fun (z : E) _ => em_sq z.2.1.ne f, sumE fun x y => 2 * (f (.inl x) - f (.inr y)) ^ 2]
    have h1 := En_le_norm (ones_nonneg G.Adj) rowG colG f
    have h2 : ∑ x, ∑ y, ones G.Adj x y * (2 * (f (.inl x) - f (.inr y)) ^ 2) = 2 * En (ones G.Adj) f := by
      unfold En; rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [h2]; linarith) hw (by rw [Fintype.card_sum]; push_cast; linarith)
  let O : V → V → Prop := fun x y => ∃ z : E, (ε z = true ∧ z.1.1 = x ∧ z.1.2 = y) ∨ (ε z = false ∧ z.1.2 = x ∧ z.1.1 = y)
  have uniq : ∀ z z' : E, ∀ x y, ((z.1.1 = x ∧ z.1.2 = y) ∨ (z.1.2 = x ∧ z.1.1 = y)) → ((z'.1.1 = x ∧ z'.1.2 = y) ∨ (z'.1.2 = x ∧ z'.1.1 = y)) → z = z' := by
    rintro ⟨⟨a, b⟩, h1, h2⟩ ⟨⟨a', b'⟩, h1', h2'⟩ x y h h'
    simp only at h h' h2 h2'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h2 (not_lt.2 h2'.le)
    · exact absurd h2 (not_lt.2 h2'.le)
    · rfl
  have Osub : ∀ x y, O x y → G.Adj x y := by
    rintro x y ⟨z, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩
    exacts [z.2.1, z.2.1.symm]
  have Oanti : ∀ x y, O x y → ¬ O y x := by
    rintro x y ⟨z, h⟩ ⟨z', h'⟩
    have e := uniq z z' x y (h.imp And.right And.right) (h'.symm.imp (fun h => ⟨h.2.2, h.2.1⟩) fun h => ⟨h.2.2, h.2.1⟩)
    subst e
    have ne := z.2.1.ne
    rcases h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;> rcases h' with ⟨b, c1, c2⟩ | ⟨b, c1, c2⟩
    · exact ne c1
    · rw [a] at b; simp at b
    · rw [a] at b; simp at b
    · exact ne c2
  have Otot : ∀ x y, G.Adj x y → O x y ∨ O y x := by
    intro x y hxy
    rcases lt_trichotomy (ix x) (ix y) with h | h | h
    · cases hz : ε ⟨(x, y), hxy, h⟩
      · exact .inr ⟨_, .inr ⟨hz, rfl, rfl⟩⟩
      · exact .inl ⟨_, .inl ⟨hz, rfl, rfl⟩⟩
    · exact absurd (ixi h) hxy.ne
    · cases hz : ε ⟨(y, x), hxy.symm, h⟩
      · exact .inl ⟨_, .inr ⟨hz, rfl, rfl⟩⟩
      · exact .inr ⟨_, .inl ⟨hz, rfl, rfl⟩⟩
  refine ⟨O, Osub, Oanti, Otot, fun f => ?_⟩
  set g : V → V → ℝ := fun x y => (f (.inl x) - f (.inr y)) ^ 2 with hg
  -- the sum of the signs is the difference of the two orientations
  have h1 : ∀ x y, ones O x y + ones O y x = ones G.Adj x y := by
    intro x y
    by_cases c : G.Adj x y
    · rcases Otot x y c with h | h
      · rw [ones_of h, ones_not (Oanti _ _ h), ones_of c, add_zero]
      · rw [ones_of h, ones_not (Oanti _ _ h), ones_of c, zero_add]
    · rw [ones_not c, ones_not fun h => c (Osub _ _ h), ones_not fun h => c (Osub _ _ h).symm, add_zero]
  have h2 : ∑ z : E, sgn (ε z) * qf (em z.1.1 z.1.2) f = ∑ x, ∑ y, (ones O x y - ones O y x) * g x y := by
    have h3 := sumE fun x y => (ones O x y - ones O y x) * g x y
    have h4 : ∀ x y, ones G.Adj x y * ((ones O x y - ones O y x) * g x y) = (ones O x y - ones O y x) * g x y := by
      intro x y
      by_cases c : G.Adj x y
      · rw [ones_of c, one_mul]
      · rw [ones_not c, ones_not fun h => c (Osub _ _ h), ones_not fun h => c (Osub _ _ h).symm]; ring
    rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => h4 x y] at h3
    rw [← h3]
    refine sum_congr rfl fun z _ => ?_
    rw [em_qf]
    cases hz : ε z
    · have o1 : O z.1.2 z.1.1 := ⟨z, .inr ⟨hz, rfl, rfl⟩⟩
      rw [ones_of o1, ones_not (Oanti _ _ o1)]
      simp only [sgn, hg, Bool.false_eq_true, if_false]; ring
    · have o1 : O z.1.1 z.1.2 := ⟨z, .inl ⟨hz, rfl, rfl⟩⟩
      rw [ones_of o1, ones_not (Oanti _ _ o1)]
      simp only [sgn, hg, if_true]; ring
  have h5 : ∑ x, ∑ y, (ones O x y - ones O y x) * g x y = 2 * (En (ones O) f - En (ones G.Adj) f / 2) := by
    unfold En
    rw [mul_sub, mul_div_cancel₀ _ (two_ne_zero), mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by rw [← h1]; simp only [hg]; ring
  have h6 := hε f
  rw [h2, h5, abs_mul, abs_two] at h6
  have h7 : √(4 * d * w) = 2 * √(d * w : ℝ) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h7] at h6
  linarith

end Decomp.Large
