module

public import Duplex.Selection.Population

@[expose] public section

/-!
# The frame of a population of allowed size

`Setting` contains the hypotheses on the core and on the sizes. For a population of allowed size, the principal domain is dense, the
probabilities of the cells are bounded, and each supplementary letter has mass between one and two. The frame is therefore valid.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n}

/-- Cells at a letter `v` which have another letter in `B`. -/
theorem card_meet (hL : Duplex.IsLatin L) (v : Letter n) {s : Finset (Cell n)} (hs : ∀ e ∈ s, v ∈ latin L e) {B : Finset (Letter n)}
    (h : ∀ e ∈ s, ∃ w ∈ latin L e, w ≠ v ∧ w ∈ B) : #s ≤ #B := by
  by_contra! hc
  obtain ⟨e, he, h1⟩ := exists_clean hL v hs B hc
  obtain ⟨w, h2, h3, h4⟩ := h e he
  exact h1 w h2 h3 h4

/-- **The hypotheses.** In the last one, `h` is the direction of the core, or zero if there is no direction. -/
structure Setting (K : Core L) (E : Exps) (η Q : ℝ) (J : ℕ) (h : Cell n → ℝ) : Prop where
  large : Large η Q n
  margin : 1000 * η ≤ E.p
  valid : K.Valid E.σ
  steps : 4 ≤ J * E.γ
  const₁ : 10 ^ 13 * (J : ℝ) ≤ Q
  const₂ : 8 * 12 ^ J ≤ Q
  const₃ : 1000 * boundP refGap ≤ Q
  const₄ : E.top + 20 * E.cuts + 10 ^ 9 ≤ Q
  thin : ∀ R A, K.Admits R A → ∀ θ z, Lift L (mask L K.H R A) (1 / 100) θ z →
    ∑ e ∈ mask L K.H R A, |z e| ≤ n ^ᵣ (1 + 2 * E.γ) → ∃ c : ℝ,
      proj L (K.act \ A) (mask L K.H R A) z = c • proj L (K.act \ A) (mask L K.H R A) h

/-- The exponent of the atoms. -/
def atom (E : Exps) (η : ℝ) : ℝ := E.u / 2 + η

variable {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {P : Pop n}

namespace Setting

variable (H : Setting K E η Q J h)
include H

theorem eta : 0 < η := H.large.eta
theorem square : Duplex.IsLatin L := H.valid.dense.square

theorem Q_large : 10 ^ 9 ≤ Q := by
  have h1 := H.const₄
  have h2 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ E.cuts := Nat.cast_nonneg _
  linarith

/-- The masks of allowed size. -/
theorem admits {R : Finset (Cell n)} {A : Finset (Letter n)} (h1 : (#R : ℝ) ≤ n ^ᵣ 1.39) (h2 : (#A : ℝ) ≤ n ^ᵣ 0.40)
    (h3 : ∀ v ∉ A, (deg L R v : ℝ) ≤ n ^ᵣ (1 - E.b)) : K.Admits R A where
  stars := h2
  cells := h1.trans (H.large.mono (by norm_num))
  light v _ hv := by
    have hη := H.margin
    have h4 := H.large.absorb (C := 10 ^ 8) (a := 1 - E.b) (b := 1) (by linarith [H.Q_large]) (by expo E)
    rw [← H.large.self] at h4
    rw [le_div_iff₀ (by norm_num)]
    have h5 := h3 v hv
    rw [deg] at h5
    linarith

/-- A mask of allowed size leaves a dense domain. -/
theorem dense_mask {R : Finset (Cell n)} {A : Finset (Letter n)} (h1 : (#R : ℝ) ≤ n ^ᵣ 1.39) (h2 : (#A : ℝ) ≤ n ^ᵣ 0.40)
    (h3 : ∀ v ∉ A, (deg L R v : ℝ) ≤ n ^ᵣ (1 - E.b)) : Duplex.Dense L (K.act \ A) (mask L K.H R A) K.ref refGap := by
  have hη := H.margin
  exact H.valid.toBase.mask_dense H.large (by expo E) (by expo E) (by linarith [H.Q_large]) (H.admits h1 h2 h3)

theorem J_steps : 1 ≤ J * (E.γ / 2 - η) := by
  have h1 := H.steps
  have h2 := H.margin
  have h3 : E.γ / 4 ≤ E.γ / 2 - η := by expo E
  have h4 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  nlinarith

end Setting

namespace Sizes

variable (hP : Sizes K E P) (H : Setting K E η Q J h)

theorem star_X (hX : (#P.X : ℝ) ≤ n ^ᵣ 0.39) (H : Setting K E η Q J h) : (#P.X : ℝ) ≤ n ^ᵣ 0.40 := hX.trans (H.large.mono (by norm_num))

include hP

theorem subset_H {f : Cell n} (hf : f ∈ P.F) (H : Setting K E η Q J h) : f ∈ K.H ∧ latin L f ⊆ K.hot := H.valid.cen_sub f (hP.cen hf)

include H

theorem F_pos : (0 : ℝ) < #P.F := (H.large.pos _).trans_le hP.card_F

theorem admits : K.Admits P.R P.X := H.admits hP.card_R (star_X hP.card_X H) hP.deg_R

theorem dense : Duplex.Dense L (live K P) (main K P) K.ref refGap := H.dense_mask hP.card_R (star_X hP.card_X H) hP.deg_R

theorem centre_main {f : Cell n} (hf : f ∈ P.F) : f ∈ main K P := mem_main.mpr ⟨(hP.subset_H hf H).1, hP.away f hf⟩

/-- No centre contains a supplementary letter. -/
theorem centre_extra {f : Cell n} (hf : f ∈ P.F) {x : Letter n} (hx : x ∈ latin L f) : x ∉ extra K P := fun h1 =>
  (mem_compl.mp (mem_sdiff.mp h1).1) (H.valid.dense.inside f (hP.subset_H hf H).1 hx)

/-! ## Probabilities -/

/-- **Upper bound for the probabilities**, on all cells. -/
theorem prob_le (e : Cell n) : Plan.prob L P.F e ≤ n ^ᵣ (atom E η) / n := by
  have h1 := sum_common_le H.square P.F e
  have h2 : 3 * (n : ℝ) ≤ n ^ᵣ (1 + η) := by
    have := H.large.absorb (C := 3) (a := 1) (b := 1 + η) (by linarith [H.Q_large]) le_rfl
    rwa [← H.large.self] at this
  refine (H.large.le_div (c := atom E η - 1) (h1.trans h2) hP.card_F (by unfold atom; linarith)).trans_eq ?_
  nth_rw 3 [H.large.self]
  rw [H.large.div]

theorem prob_le_gain (e : Cell n) : Plan.prob L P.F e ≤ n ^ᵣ E.l / n := by
  have hη := H.margin
  refine (hP.prob_le H e).trans (div_le_div_of_nonneg_right (H.large.mono ?_) H.large.n_pos.le)
  unfold atom
  expo E

/-- A cell which touches a centre touches many centres. -/
theorem many_centres {e : Cell n} (he : e ∈ side K P) : n ^ᵣ (1 - E.u) ≤ ∑ f ∈ P.F, Plan.common L f e := by
  obtain ⟨-, -, f, hf, h1⟩ := mem_side.mp he
  obtain ⟨x, h2, h3⟩ := not_disjoint_iff.mp h1
  rw [sum_common]
  exact (hP.stable f hf x h2).trans (single_le_sum (f := fun x => (deg L P.F x : ℝ)) (fun _ _ => Nat.cast_nonneg _) h3)

/-- **Lower bound for the probabilities** on the cells outside the core. -/
theorem prob_ge {e : Cell n} (he : e ∈ side K P) : n ^ᵣ (-1 - E.u) ≤ Plan.prob L P.F e := by
  refine H.large.ge_div (b := 2) (hP.many_centres H he) ?_ (hP.F_pos H) (by linarith)
  have h1 := card_le_univ P.F
  rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h1
  have h2 := H.large.npow 2
  push_cast at h2
  rw [← h2]
  exact_mod_cast h1

/-- The probabilities at a letter which is in no centre. -/
theorem prob_star {v : Letter n} (hv : ∀ f ∈ P.F, v ∉ latin L f) : ∑ e with v ∈ latin L e, Plan.prob L P.F e = 2 := by
  have h0 := hP.F_pos H
  have h1 := Plan.prob_sum (L := L) (F := P.F) {e | v ∈ latin L e} fun _ => 1
  simp only [mul_one] at h1
  have h2 : ∀ f ∈ P.F, ∑ e with v ∈ latin L e, Plan.common L f e = 2 := fun f hf => by
    have h3 := Plan.single_sum (L := L) (S := univ) (Z := {v}) (f := f) (fun x hx h => hv f hf (mem_singleton.mp h ▸ hx))
      (mem_singleton_self v) fun _ => 1
    have h4 : Plan.single L univ {v} v = ({e | v ∈ latin L e} : Finset (Cell n)) := by
      ext e
      rw [Plan.mem_single, mem_filter, inter_singleton]
      split_ifs with h <;> simp [h]
    rw [h4] at h3
    simp only [mul_one] at h3
    rw [h3, ← Plan.two_types (L := L) f v]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨-, h5⟩ := mem_filter.mp hx
    have h6 : #{e ∈ ({e | v ∈ latin L e} : Finset (Cell n)) | x ∈ latin L e} = 1 := by
      obtain ⟨e, he⟩ := ((proper H.square).labels _ _ h5).2 (v.2, x.2)
      have h7 := mem_label.mpr (congrArg Prod.fst he)
      have h8 := mem_label.mpr (congrArg Prod.snd he)
      refine card_eq_one.mpr ⟨e, eq_singleton_iff_unique_mem.mpr ⟨by simpa using ⟨h7, h8⟩, fun e' he' => ?_⟩⟩
      simp only [mem_filter, mem_univ, true_and] at he'
      exact linear H.square (fun h => h5 (congrArg Prod.fst h)) he'.1 he'.2 h7 h8
    rw [sum_const, h6, one_smul]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul] at h1
  exact (mul_left_cancel₀ h0.ne' h1).symm

/-- The cells of a supplementary letter with another removed or supplementary letter, and the removed cells, are few. -/
theorem mass_ge {v : Letter n} (hv : v ∈ extra K P) : 2 - n ^ᵣ (-η) ≤ Plan.mass L P.F (side K P) (extra K P) v := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  obtain ⟨hv1, hvX⟩ := mem_sdiff.mp hv
  have hva := mem_compl.mp hv1
  have h0 := hP.prob_star H fun f hf hx => hP.centre_extra H hf hx hv
  let W : Finset (Cell n) := {e | v ∈ latin L e ∧ (e ∈ P.R ∨ ∃ w ∈ latin L e, w ≠ v ∧ w ∈ P.X ∪ K.actᶜ)}
  have h1 : 2 ≤ Plan.mass L P.F (side K P) (extra K P) v + ∑ e ∈ W, Plan.prob L P.F e := by
    rw [← h0, Plan.mass]
    have h2 : ∑ e with v ∈ latin L e, Plan.prob L P.F e =
        ∑ e with v ∈ latin L e ∧ Plan.prob L P.F e ≠ 0, Plan.prob L P.F e := by
      rw [← filter_filter, sum_filter_ne_zero]
    rw [h2]
    refine (sum_le_sum_of_subset_of_nonneg (t := Plan.single L (side K P) (extra K P) v ∪ W) (fun e he => ?_)
      fun _ _ _ => Plan.prob_nonneg _).trans ?_
    · obtain ⟨-, h3, h4⟩ := mem_filter.mp he
      by_cases h5 : e ∈ W
      · exact mem_union_right _ h5
      refine mem_union_left _ (Plan.mem_single.mpr ?_)
      simp only [W, mem_filter, mem_univ, true_and, not_and, not_or, not_exists] at h5
      obtain ⟨h6, h7⟩ := h5 h3
      refine ⟨mem_side.mpr ⟨fun h => hva (H.valid.dense.inside e h h3), ⟨h6, disjoint_left.mpr fun w hw hX => ?_⟩, ?_⟩, ?_⟩
      · by_cases h8 : w = v
        · exact hvX (h8 ▸ hX)
        · exact h7 w hw h8 (mem_union_left _ hX)
      · by_contra! h8
        refine h4 ?_
        rw [Plan.prob, sum_eq_zero fun f hf => ?_, zero_div]
        rw [Plan.common, disjoint_iff_inter_eq_empty.mp (h8 f hf), card_empty, Nat.cast_zero]
      · refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨h3, hv⟩, fun w hw => ?_⟩
        by_contra h8
        exact h7 w (mem_inter.mp hw).1 h8 (mem_union_right _ (mem_sdiff.mp (mem_inter.mp hw).2).1)
    · rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Plan.prob_nonneg _)
  have h3 : (#W : ℝ) ≤ n ^ᵣ (1 - E.b + 2 * η) := by
    have h4 : W ⊆ {e ∈ P.R | v ∈ latin L e} ∪ {e ∈ W | ∃ w ∈ latin L e, w ≠ v ∧ w ∈ P.X ∪ K.actᶜ} := by
      intro e he
      have h5 := (mem_filter.mp he).2
      obtain ⟨h5, h6 | h6⟩ := h5
      · exact mem_union_left _ (mem_filter.mpr ⟨h6, h5⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he, h6⟩)
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    have h9 : #W ≤ deg L P.R v + (#P.X + #K.actᶜ) :=
      h5.trans (Nat.add_le_add le_rfl ((card_meet H.square v (fun e he => (mem_filter.mp (mem_filter.mp he).1).2.1)
        fun e he => (mem_filter.mp he).2).trans (card_union_le _ _)))
    have h10 : (#W : ℝ) ≤ deg L P.R v + (#P.X + #K.actᶜ) := by exact_mod_cast h9
    refine h10.trans (hL.le_add (hP.deg_R v hvX) (hL.le_add (c := 1 - E.b) hP.card_X H.valid.small ?_ ?_) ?_ ?_) <;> expo E
  have h4 : ∑ e ∈ W, Plan.prob L P.F e ≤ n ^ᵣ (-η) := by
    refine (sum_le_sum fun e _ => hP.prob_le H e).trans ?_
    rw [sum_const, nsmul_eq_mul]
    nth_rw 2 [hL.self]
    rw [hL.div]
    refine hL.le_mul h3 le_rfl (hL.pos _).le ?_
    unfold atom
    expo E
  linarith

theorem mass_one {v : Letter n} (hv : v ∈ extra K P) : 1 ≤ Plan.mass L P.F (side K P) (extra K P) v := by
  have h1 := hP.mass_ge H hv
  have h2 := H.large.pow_le_one (a := -η) (by linarith [H.eta])
  linarith

/-- **The frame is valid.** -/
theorem frame_valid : (frame K P).Valid K.ref refGap (n ^ᵣ (atom E η)) :=
  Frame.valid_ofCentres (hP.dense H) disj_live (fun _ he => letters_side he) (fun _ hv => hP.mass_one H hv) fun e _ => hP.prob_le H e

/-- The cells of the hot letters are almost all in the domain. -/
theorem hot : Hot L K.hot (dom K P) (n ^ᵣ (-(E.γ / 2))) := by
  have hη := H.margin
  have hL := H.large
  have hn := hL.n_pos
  refine (H.valid.isHot.mask P.R P.X).mono main_sub_dom ?_
  refine hL.le_add (a := -E.b) (b := -0.5) (hL.absorb (by linarith [H.Q_large]) (by expo E)) ?_ (by expo E) (by expo E)
  have h1 : (#P.R : ℝ) + #P.X * n ≤ n ^ᵣ 1.5 := by
    refine hL.le_add hP.card_R (hL.le_mul (c := 1.39) hP.card_X hL.self.le hn.le (by norm_num)) ?_ ?_ <;> expo E
  have h2 := hL.npow 2
  push_cast at h2
  rw [h2]
  exact hL.le_div h1 le_rfl (by norm_num)

/-! ## Degrees on the cells outside the core -/

/-- A principal letter has few cells outside the core. -/
theorem side_degree {x : Letter n} (hx : x ∈ K.act) : (deg L (side K P) x : ℝ) ≤ n ^ᵣ (1 - E.σ) := by
  refine le_trans ?_ (H.valid.loss x hx)
  refine Nat.cast_le.mpr (card_le_card fun e he => ?_)
  obtain ⟨h1, h2⟩ := mem_filter.mp he
  obtain ⟨h3, -, f, hf, h4⟩ := mem_side.mp h1
  obtain ⟨y, h5, h6⟩ := not_disjoint_iff.mp h4
  exact mem_filter.mpr ⟨mem_univ _, h2, h3, not_disjoint_iff.mpr ⟨y, h6, (hP.subset_H hf H).2 h5⟩⟩

omit hP in
/-- A supplementary letter has few cells with another supplementary letter. -/
theorem free_degree (S : Finset (Cell n)) {v : Letter n} (hv : v ∈ extra K P) :
    (deg L (Plan.free L S (extra K P)) v : ℝ) ≤ n ^ᵣ (1 - E.σ) := by
  refine le_trans ?_ H.valid.small
  refine Nat.cast_le.mpr (card_meet H.square v (fun e he => (mem_filter.mp he).2) fun e he => ?_)
  obtain ⟨h4, h5⟩ := mem_filter.mp he
  by_contra! h3
  refine (mem_filter.mp h4).2 (card_eq_one.mpr ⟨v, eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨h5, hv⟩, fun w hw => ?_⟩⟩)
  by_contra h6
  exact h3 w (mem_inter.mp hw).1 h6 (mem_sdiff.mp (mem_inter.mp hw).2).1

end Sizes

end

end Duplex.Selection
