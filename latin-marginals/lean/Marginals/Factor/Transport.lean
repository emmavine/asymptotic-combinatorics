module

public import Marginals.Factor.Steps

@[expose] public section

/-! # From the edges of `K_N` and the colours to ordered pairs of vertices and ranks, and back (all proved) -/

namespace Marginals.Factor
open Finset Marginals.Full

variable {h : ℕ}

/-- A function of (edge, colour), read on ordered pairs of vertices (`E` names the vertices) and ranks (`ρ` names the colours);
zero on the diagonal and for ranks that are too large. -/
noncomputable def arr (E : Vtx h ≃ Fin (2 * h)) (ρ : Equiv.Perm (Fin (2 * h - 1))) (f : Edge (2 * h) → Fin (2 * h - 1) → ℝ)
    (x u : Vtx h) (j : ℕ) : ℝ :=
  if hj : j < 2 * h - 1 then pairs (fun e => f e (ρ ⟨j, hj⟩)) (E x) (E u) else 0

variable (E : Vtx h ≃ Fin (2 * h)) (ρ : Equiv.Perm (Fin (2 * h - 1)))

theorem arr_fin (f : Edge (2 * h) → Fin (2 * h - 1) → ℝ) (x u : Vtx h) (j : Fin (2 * h - 1)) :
    arr E ρ f x u j = pairs (fun e => f e (ρ j)) (E x) (E u) := by simp [arr]

theorem arr_symm (f : Edge (2 * h) → Fin (2 * h - 1) → ℝ) (x u : Vtx h) (j : ℕ) : arr E ρ f x u j = arr E ρ f u x j := by
  unfold arr; split_ifs
  · exact pairs_comm _ _ _
  · rfl

theorem arr_diag (f : Edge (2 * h) → Fin (2 * h - 1) → ℝ) (x : Vtx h) (j : ℕ) : arr E ρ f x x j = 0 := by
  unfold arr; split_ifs
  · exact pairs_self _ _
  · rfl

theorem sum_range_arr (g : Fin (2 * h) → Fin (2 * h) → Fin (2 * h - 1) → ℝ) (G : ℕ → ℝ) (x u : Vtx h)
    (hG : ∀ j : Fin (2 * h - 1), G j = g (E x) (E u) (ρ j)) : ∑ j ∈ range (2 * h - 1), G j = ∑ c, g (E x) (E u) c := by
  rw [← Equiv.sum_comp ρ, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => hG j

theorem pairs_mul (f g : Edge (2 * h) → ℝ) (x y : Fin (2 * h)) :
    pairs f x y * pairs g x y = pairs (fun e => f e * g e) x y := by
  by_cases hxy : x = y
  · subst hxy; simp [pairs_self]
  · simp only [pairs_of_ne _ hxy]

theorem pairs_abs (f : Edge (2 * h) → ℝ) (x y : Fin (2 * h)) : |pairs f x y| = pairs (fun e => |f e|) x y := by
  by_cases hxy : x = y
  · subst hxy; simp [pairs_self]
  · simp only [pairs_of_ne _ hxy]

theorem sum_all (F : Fin (2 * h - 1) → Edge (2 * h) → ℝ) (G : Vtx h → Vtx h → ℕ → ℝ)
    (hG : ∀ x u (j : Fin (2 * h - 1)), G x u j = pairs (F (ρ j)) (E x) (E u)) :
    ∑ x, ∑ u, ∑ j ∈ range (2 * h - 1), G x u j = 2 * ∑ e, ∑ c, F c e := by
  have h1 : ∑ x, ∑ u, ∑ j ∈ range (2 * h - 1), G x u j = ∑ a, ∑ b, ∑ c, pairs (F c) a b := by
    rw [← Equiv.sum_comp E]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp E]
    exact sum_congr rfl fun u _ => sum_range_arr E ρ (fun a b c => pairs (F c) a b) _ x u (hG x u)
  rw [h1, (sum_congr rfl fun x _ => sum_comm).trans sum_comm, sum_congr rfl fun c _ => sum_pairs (F c), ← mul_sum, sum_comm]

theorem sum_mul_arr (l Y : Edge (2 * h) → Fin (2 * h - 1) → ℝ) :
    ∑ x, ∑ u, ∑ j ∈ range (2 * h - 1), arr E ρ l x u j * arr E ρ Y x u j = 2 * ∑ e, ∑ c, l e c * Y e c :=
  sum_all E ρ (fun c e => l e c * Y e c) _ fun x u j => by rw [arr_fin, arr_fin, pairs_mul]

theorem mass_arr (l Y : Edge (2 * h) → Fin (2 * h - 1) → ℝ) :
    mass (arr E ρ l) (arr E ρ Y) (2 * h - 1) = 2 * ∑ e, ∑ c, |l e c| * Y e c :=
  sum_all E ρ (fun c e => |l e c| * Y e c) _ fun x u j => by rw [arr_fin, arr_fin, pairs_abs, pairs_mul]

theorem base_arr {a ω : ℝ} (hω : 0 ≤ ω) {Y : Edge (2 * h) → Fin (2 * h - 1) → ℝ} (hY : Admissible Y)
    (hl : ∀ e c, a / (2 * h : ℕ) ≤ Y e c) (hu : ∀ e c, Y e c ≤ ω) : Base a ω (arr E ρ Y) where
  symm := arr_symm E ρ Y
  diag := arr_diag E ρ Y
  lower x u hx j hj := by
    simp only [arr, hj, dif_pos]
    rw [pairs_of_ne _ (E.injective.ne hx)]; exact hl _ _
  upper x u j hj := by
    simp only [arr, hj, dif_pos]
    by_cases hx : E x = E u
    · rw [hx, pairs_self]; exact hω
    · rw [pairs_of_ne _ hx]; exact hu _ _
  cell x u hx := by
    rw [sum_range_arr E ρ (fun a b c => pairs (fun e => Y e c) a b) _ x u (arr_fin E ρ Y x u)]
    simp only [pairs_of_ne _ (E.injective.ne hx)]
    exact hY.edge _
  row x j hj := by
    simp only [arr, hj, dif_pos]
    rw [Equiv.sum_comp E fun y => pairs (fun e => Y e (ρ ⟨j, hj⟩)) (E x) y, ← sum_star]
    exact hY.vertex _ _

/-- From `2 h - 1` disjoint perfect matchings to a one-factorization, with the value of a linear form. -/
theorem factorization_of_compatible {σ : ℕ → Equiv.Perm (Vtx h)} (hσ : Compatible σ (2 * h - 1))
    (l : Edge (2 * h) → Fin (2 * h - 1) → ℝ) : ∃ C : OneFactorization (2 * h),
      2 * ∑ e, l e (C.1 e) = ∑ j ∈ range (2 * h - 1), ∑ x, arr E ρ l x (σ j x) j := by
  classical
  have hinj : ∀ x, Function.Injective fun j : Fin (2 * h - 1) => σ j x := by
    intro x i j hij
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact absurd hij (((hσ j j.2).2 x).2 i hlt)
    · rfl
    · exact absurd hij.symm (((hσ i i.2).2 x).2 j hlt)
  -- every other vertex is the partner of `x` for exactly one rank
  have himg : ∀ x, univ.image (fun j : Fin (2 * h - 1) => σ j x) = univ.erase x := by
    intro x
    refine eq_of_subset_of_card_le (fun u hu => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hu
      exact mem_erase.2 ⟨((hσ j j.2).1 x).1, mem_univ _⟩
    · rw [card_image_of_injective _ (hinj x), card_erase_of_mem (mem_univ _)]
      simp [mul_comm]
  have hex : ∀ x u, x ≠ u → ∃ j : Fin (2 * h - 1), σ j x = u := by
    intro x u hxu
    have : u ∈ univ.image (fun j : Fin (2 * h - 1) => σ j x) := by rw [himg]; exact mem_erase.2 ⟨hxu.symm, mem_univ _⟩
    obtain ⟨j, -, hj⟩ := mem_image.1 this
    exact ⟨j, hj⟩
  have hpos : ∀ _ : Vtx h, 0 < 2 * h - 1 := fun x => by have := x.1.pos; omega
  let J : Vtx h → Vtx h → Fin (2 * h - 1) := fun x u => if hxu : x ≠ u then (hex x u hxu).choose else ⟨0, hpos x⟩
  have hJ : ∀ x u, x ≠ u → σ (J x u) x = u := fun x u hxu => by
    simp only [J, dif_pos hxu]; exact (hex x u hxu).choose_spec
  have hJσ : ∀ x (j : Fin (2 * h - 1)), J x (σ j x) = j := fun x j =>
    hinj x (hJ x _ (((hσ j j.2).1 x).1).symm)
  let K : Fin (2 * h) → Fin (2 * h) → Fin (2 * h - 1) := fun a b => ρ (J (E.symm a) (E.symm b))
  have hK : IsProperPair K := by
    constructor
    · intro a b
      by_cases hab : a = b
      · rw [hab]
      have hne := E.symm.injective.ne hab
      simp only [K]
      congr 1
      have h1 := hJ _ _ hne
      have h2 := hJσ (E.symm b) (J (E.symm a) (E.symm b))
      have h3 : σ (J (E.symm a) (E.symm b)) (E.symm b) = E.symm a := by
        have h4 := ((hσ _ (J (E.symm a) (E.symm b)).2).1 (E.symm a)).2
        rwa [h1] at h4
      rw [h3] at h2
      exact h2.symm
    · intro a b b' hb hb' hab
      have h0 : J (E.symm a) (E.symm b) = J (E.symm a) (E.symm b') := ρ.injective hab
      have h1 := hJ _ _ (E.symm.injective.ne hb.symm)
      have h2 := hJ _ _ (E.symm.injective.ne hb'.symm)
      rw [h0] at h1
      exact E.symm.injective (h1.symm.trans h2)
  refine ⟨⟨_, ofPair_proper hK⟩, ?_⟩
  have h1 : 2 * ∑ e, l e (ofPair K hK.1 e) = ∑ a, ∑ b, pairs (fun e => l e (K a b)) a b := by
    rw [← sum_pairs]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab; simp [pairs_self]
    · rw [pairs_of_ne _ hab, pairs_of_ne _ hab]; rfl
  refine Eq.trans h1 ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ x, arr E ρ l x (σ j x) j), sum_comm (s := (univ : Finset (Fin (2 * h - 1)))),
    ← Equiv.sum_comp E]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp E, ← add_sum_erase _ _ (mem_univ x), pairs_self, zero_add, ← himg,
    sum_image fun i _ j _ hij => hinj x hij]
  refine sum_congr rfl fun j _ => ?_
  rw [arr_fin]
  simp only [K, Equiv.symm_apply_apply, hJσ]

end Marginals.Factor
