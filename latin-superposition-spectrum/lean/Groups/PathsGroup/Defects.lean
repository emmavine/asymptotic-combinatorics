module

public import Groups.PathsGroup.Tools

/-!
# A random choice has no defect with probability at least `1 / 2`
-/

@[expose] public section

namespace Groups.PG

open Finset
open scoped Classical

namespace Inp

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (I : Inp G)

/-! ## The names of the given cells are different -/

theorem namee {κ : Fin 3} {l l' : Fin I.k} (h : nam (I.e l) κ = nam (I.e l') κ) : l = l' :=
  Sum.inl_injective (I.inj κ (a₁ := .inl l) (a₂ := .inl l') h)

theorem namef {κ : Fin 3} {l l' : Fin I.k} (h : nam (I.f l) κ = nam (I.f l') κ) : l = l' :=
  Sum.inr_injective (I.inj κ (a₁ := .inr l) (a₂ := .inr l') h)

theorem nameef (κ : Fin 3) (l l' : Fin I.k) : nam (I.e l) κ ≠ nam (I.f l') κ := fun h =>
  absurd (I.inj κ (a₁ := .inl l) (a₂ := .inr l') h) Sum.inl_ne_inr

/-- Two given names of the same kind. -/
theorem name_two {κ : Fin 3} {l l' : Fin I.k} {g g' : Fin I.k → G × G} (hg : g = I.e ∨ g = I.f) (hg' : g' = I.e ∨ g' = I.f)
    (h : nam (g l) κ = nam (g' l') κ) : l = l' ∧ g = g' := by
  rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
  exacts [⟨I.namee h, rfl⟩, absurd h (I.nameef _ _ _), absurd h.symm (I.nameef _ _ _), ⟨I.namef h, rfl⟩]

/-! ## The defects -/

/-- The indices of the defects: two vertices of one path, of two paths, a vertex and a given name, two colours, a colour and a given or
common colour. -/
abbrev Ix : Type := (Fin I.k × Fin (I.L + 1) × Fin (I.L + 1)) ⊕ ((Fin I.k × Fin (I.L + 1)) × (Fin I.k × Fin (I.L + 1))) ⊕
  ((Fin I.k × Fin (I.L + 1)) × (Fin I.k × Fin 2)) ⊕ ((Fin I.k × Fin (I.m + 2)) × (Fin I.k × Fin (I.m + 2))) ⊕
  ((Fin I.k × Fin (I.m + 2)) × (Fin I.k × Fin 3))

def Df : I.Ix → I.Ev
  | .inl p => fun ω c => p.2.1.val < p.2.2.val ∧ side (I.σ p.1) p.2.1.val = side (I.σ p.1) p.2.2.val ∧
      vert (I.D ω p.1) (c p.1) p.2.1.val = vert (I.D ω p.1) (c p.1) p.2.2.val
  | .inr (.inl p) => fun ω c => p.1.1 ≠ p.2.1 ∧ 0 < p.1.2.val ∧ p.1.2.val < I.L ∧
      vert (I.D ω p.1.1) (c p.1.1) p.1.2.val = vert (I.D ω p.2.1) (c p.2.1) p.2.2.val
  | .inr (.inr (.inl p)) => fun ω c => 0 < p.1.2.val ∧ p.1.2.val < I.L ∧
      vert (I.D ω p.1.1) (c p.1.1) p.1.2.val = ![I.xx p.2.1, I.yy p.2.1] p.2.2
  | .inr (.inr (.inr (.inl p))) => fun _ c => p.1 ≠ p.2 ∧ c p.1.1 p.1.2 = c p.2.1 p.2.2
  | .inr (.inr (.inr (.inr p))) => fun ω c => c p.1.1 p.1.2 = ![I.aa p.2.1, I.dd p.2.1, I.lam ω p.2.1] p.2.2

variable {I}

theorem dfle {Cp : ℕ} (F : I.PathFacts Cp) {ω : I.Om} (hω : ω ∈ I.Wc) (i : I.Ix) : pr (I.S ω) (I.Df i ω) ≤ C1 G Cp := by
  have C10 : 0 ≤ C1 G Cp := C1_nonneg
  rcases i with ⟨l, t, t'⟩ | ⟨⟨l, t⟩, ⟨l', t'⟩⟩ | ⟨⟨l, t⟩, ⟨l', i⟩⟩ | ⟨⟨l, i⟩, ⟨l', j⟩⟩ | ⟨⟨l, i⟩, ⟨l', j⟩⟩
  · by_cases g : t.val < t'.val ∧ side (I.σ l) t.val = side (I.σ l) t'.val
    · exact (pr_mono _ fun c _ h => h.2.2).trans (pr_same F hω l g.1 (Nat.lt_succ_iff.1 t'.isLt) g.2)
    · exact le_of_eq_of_le (pr_false _ fun c h => g ⟨h.1, h.2.1⟩) C10
  · by_cases g : l ≠ l' ∧ 0 < t.val ∧ t.val < I.L
    · exact (pr_mono _ fun c _ h => h.2.2.2).trans (pr_vertex2 F hω l l' g.1 g.2.1 g.2.2 t'.val)
    · exact le_of_eq_of_le (pr_false _ fun c h => g ⟨h.1, h.2.1, h.2.2.1⟩) C10
  · by_cases g : 0 < t.val ∧ t.val < I.L
    · exact (pr_mono _ fun c _ h => h.2.2).trans (pr_vertex F hω l g.1 g.2 _)
    · exact le_of_eq_of_le (pr_false _ fun c h => g ⟨h.1, h.2.1⟩) C10
  · by_cases g : ((l, i) : Fin I.k × Fin (I.m + 2)) = (l', j)
    · exact le_of_eq_of_le (pr_false _ fun c h => h.1 g) C10
    · exact (pr_mono _ fun c _ h => h.2).trans (pr_colour2 F hω g)
  · exact pr_colour F hω l i _

/-! ## Without defect, everything is injective -/

section Good

variable {ω : I.Om} {c : Fin I.k → Fin (I.m + 2) → G} (hc : c ∈ Fintype.piFinset (I.S ω))

include hc in
/-- An end of a path is a given name. -/
theorem end_name (l : Fin I.k) (t : Fin (I.L + 1)) (h : ¬(0 < t.val ∧ t.val < I.L)) :
    ∃ g : Fin I.k → G × G, (g = I.e ∨ g = I.f) ∧ side (I.σ l) t.val = I.σ l ∧
      vert (I.D ω l) (c l) t.val = nam (g l) (I.σ l).castSucc := by
  have : t.val = 0 ∨ t.val = I.L := by have := t.isLt; omega
  rcases this with q | q
  · exact ⟨I.e, Or.inl rfl, by rw [q]; rfl, by rw [q, nam_pj]; rfl⟩
  · exact ⟨I.f, Or.inr rfl, by rw [q, side_L], by rw [q, vert_L hc, nam_pj]; rfl⟩

/-- The other name of a given cell. -/
theorem other_name (l : Fin I.k) (i : Fin 2) :
    ∃ g : Fin I.k → G × G, (g = I.e ∨ g = I.f) ∧ (g = I.e ↔ i = 0) ∧ ![I.xx l, I.yy l] i = nam (g l) (1 - I.σ l).castSucc := by
  have ne : I.f ≠ I.e := fun h => I.nameef 0 l l (by rw [h])
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases two i with rfl | rfl
  · exact ⟨I.e, Or.inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩, by rw [nam_pj]; rfl⟩
  · exact ⟨I.f, Or.inr rfl, ⟨fun h => absurd h ne, fun h => absurd h (by decide)⟩, by rw [nam_pj]; rfl⟩

variable (no : ∀ i, ¬I.Df i ω c)

include hc no in
theorem W_injective : Function.Injective (I.W ω c) := by
  have given_end : ∀ (l l' : Fin I.k) (i : Fin 2) (t : Fin (I.L + 1)),
      I.W ω c (.inl (l', i)) ≠ I.W ω c (.inr (l, t)) := by
    intro l l' i t q
    obtain ⟨q1, q2⟩ := Prod.mk.inj (show (1 - I.σ l', ![I.xx l', I.yy l'] i) = (side (I.σ l) t.val, vert (I.D ω l) (c l) t.val) from q)
    by_cases h : 0 < t.val ∧ t.val < I.L
    · exact no (.inr (.inr (.inl ((l, t), (l', i))))) ⟨h.1, h.2, q2.symm⟩
    obtain ⟨g, gef, e1, e2⟩ := end_name hc l t h
    obtain ⟨g', gef', -, e3⟩ := other_name (I := I) l' i
    rw [e1] at q1
    rw [e2, e3, q1] at q2
    have ll := (I.name_two gef' gef q2).1
    rw [ll] at q1
    exact (show ∀ x : Fin 2, 1 - x ≠ x by decide) _ q1
  rintro (⟨l, i⟩ | ⟨l, t⟩) (⟨l', j⟩ | ⟨l', t'⟩) h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (show (1 - I.σ l, ![I.xx l, I.yy l] i) = (1 - I.σ l', ![I.xx l', I.yy l'] j) from h)
    obtain ⟨g, gef, gi, e1⟩ := other_name (I := I) l i
    obtain ⟨g', gef', gj, e2⟩ := other_name (I := I) l' j
    rw [e1, e2, h1] at h2
    obtain ⟨ll, gg⟩ := I.name_two gef gef' h2
    have ij : i = j := by
      rw [gg] at gi
      have : i = 0 ↔ j = 0 := gi.symm.trans gj
      exact (show ∀ i j : Fin 2, (i = 0 ↔ j = 0) → i = j by decide) _ _ this
    rw [ll, ij]
  · exact absurd h (given_end l' l i t')
  · exact absurd h.symm (given_end l l' j t)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (show (side (I.σ l) t.val, vert (I.D ω l) (c l) t.val) =
      (side (I.σ l') t'.val, vert (I.D ω l') (c l') t'.val) from h)
    by_cases ll : l = l'
    · subst ll
      by_contra ne
      have tt' : t.val ≠ t'.val := fun q => ne (by rw [Fin.ext q])
      rcases lt_or_gt_of_ne tt' with lt | lt
      · exact no (.inl (l, t, t')) ⟨lt, h1, h2⟩
      · exact no (.inl (l, t', t)) ⟨lt, h1.symm, h2.symm⟩
    by_cases q : 0 < t.val ∧ t.val < I.L
    · exact absurd (show I.Df (.inr (.inl ((l, t), (l', t')))) ω c from ⟨ll, q.1, q.2, h2⟩) (no _)
    by_cases q' : 0 < t'.val ∧ t'.val < I.L
    · exact absurd (show I.Df (.inr (.inl ((l', t'), (l, t)))) ω c from ⟨Ne.symm ll, q'.1, q'.2, h2.symm⟩) (no _)
    obtain ⟨g, gef, e1, e2⟩ := end_name hc l t q
    obtain ⟨g', gef', e1', e2'⟩ := end_name hc l' t' q'
    rw [e1, e1'] at h1
    rw [e2, e2', h1] at h2
    exact absurd (I.name_two gef gef' h2).1 ll

include no in
theorem val_injective (hω : ω ∈ I.Wc) : Function.Injective (val (I.D ω) c) := by
  have w := (mem_filter.1 hω).2
  rintro ⟨l, x⟩ ⟨l', y⟩ h
  have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases x with i | i <;> rcases y with j | j
  · have h : ![I.aa l, I.dd l, I.lam ω l] i = ![I.aa l', I.dd l', I.lam ω l'] j := h
    rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl
    · rw [show l = l' from I.namee (κ := 2) h]
    · exact absurd h (I.nameef 2 _ _)
    · exact absurd h.symm (w.2 _ _).1
    · exact absurd h.symm (I.nameef 2 _ _)
    · rw [show l = l' from I.namef (κ := 2) h]
    · exact absurd h.symm (w.2 _ _).2
    · exact absurd h (w.2 _ _).1
    · exact absurd h (w.2 _ _).2
    · rw [show l = l' from w.1 h]
  · exact absurd (show I.Df (.inr (.inr (.inr (.inr ((l', j), (l, i)))))) ω c from h.symm) (no _)
  · exact absurd (show I.Df (.inr (.inr (.inr (.inr ((l, i), (l', j)))))) ω c from h) (no _)
  · by_contra ne
    refine no (.inr (.inr (.inr (.inl ((l, i), (l', j)))))) ⟨fun q => ne ?_, h⟩
    obtain ⟨a, b⟩ := Prod.mk.inj q
    rw [a, b]

end Good

/-! ## The number of defects -/

theorem aux_real {k X Y : ℝ} (kk : k ≤ k ^ 2) (X2 : 2 ≤ X) (Y0 : 0 ≤ Y) (YX : Y ≤ X) :
    k * (X * X) + (k * X * (k * X) + (k * X * (k * 2) + (k * Y * (k * Y) + k * Y * (k * 3)))) ≤ 10 * k ^ 2 * X ^ 2 := by
  have k0 : 0 ≤ k ^ 2 := sq_nonneg k
  have a1 : k * (X * X) ≤ k ^ 2 * (X * X) := mul_le_mul_of_nonneg_right kk (by positivity)
  have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left X2 (by linarith : 0 ≤ X)) k0
  have a4 := mul_le_mul_of_nonneg_left (mul_le_mul YX YX Y0 (by linarith)) k0
  have a5 := mul_le_mul_of_nonneg_left (mul_le_mul YX X2 (by norm_num) (by linarith)) k0
  have a6 : 0 ≤ k ^ 2 * (Y * 2) := by positivity
  have a7 : 0 ≤ k ^ 2 * (X * X) := by positivity
  have e : k * (X * X) + (k * X * (k * X) + (k * X * (k * 2) + (k * Y * (k * Y) + k * Y * (k * 3)))) =
      k * (X * X) + k ^ 2 * (X * X) + k ^ 2 * (X * 2) + k ^ 2 * (Y * Y) + 3 / 2 * (k ^ 2 * (Y * 2)) := by ring
  have f : 10 * k ^ 2 * X ^ 2 = 10 * (k ^ 2 * (X * X)) := by ring
  rw [e, f]
  linarith

theorem card_Ix : (Fintype.card I.Ix : ℝ) ≤ 10 * (I.k : ℝ) ^ 2 * ((I.L : ℝ) + 1) ^ 2 := by
  have kk : (I.k : ℝ) ≤ (I.k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero I.k
  have m0 := Nat.cast_nonneg (α := ℝ) I.m
  have e : (I.L : ℝ) = 2 * I.m + 8 := by
    have : I.L = 2 * I.m + 8 := rfl
    rw [this]; push_cast; ring
  refine le_trans (le_of_eq ?_) (aux_real (X := (I.L : ℝ) + 1) (Y := (I.m : ℝ) + 2) kk (by linarith) (by linarith) (by linarith))
  simp only [Ix, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

end Inp

open Inp

theorem partDefects : PartDefects := by
  intro G _ _ _ I Cp h0 F small
  have w0 := W0 h0
  have bad : I.Qf (fun ω c => ∃ i, I.Df i ω c) ≤ 1 / 2 := by
    refine (Qf_union I.Df).trans ((sum_const_le fun i => Qf_le h0 fun ω hω => dfle F hω i).trans ?_)
    have a := mul_le_mul_of_nonneg_right (card_Ix (I := I)) (Nat.cast_nonneg (α := ℝ) Cp)
    rw [← mul_div_assoc, div_le_iff₀ n_pos]
    linarith
  have one : (1 : ℝ) ≤ I.Qf (fun ω c => ∃ i, I.Df i ω c) + I.Qf I.Good := by
    unfold Qf
    rw [← add_div, ← sum_add_distrib, le_div_iff₀ w0, one_mul, ← mul_one (I.Wc.card : ℝ), ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun ω hω => ?_
    have pos : (0 : ℝ) < (Fintype.piFinset (I.S ω)).card := by
      exact_mod_cast card_pos.2 (Fintype.piFinset_nonempty.2 (Sne F hω))
    unfold pr
    rw [← add_div, le_div_iff₀ pos, one_mul]
    have sub : Fintype.piFinset (I.S ω) ⊆ ((Fintype.piFinset (I.S ω)).filter fun c => ∃ i, I.Df i ω c) ∪
        (Fintype.piFinset (I.S ω)).filter fun c => I.Good ω c := by
      intro c hc
      rw [mem_union]
      by_cases q : ∃ i, I.Df i ω c
      · exact Or.inl (mem_filter.2 ⟨hc, q⟩)
      · have no : ∀ i, ¬I.Df i ω c := fun i h => q ⟨i, h⟩
        exact Or.inr (mem_filter.2 ⟨hc, W_injective hc no, val_injective no hω⟩)
    have q := (card_le_card sub).trans (card_union_le _ _)
    exact_mod_cast (by convert q)
  linarith

end Groups.PG
