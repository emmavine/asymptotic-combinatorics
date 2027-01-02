module

public import Duplex.Selection.Link

@[expose] public section

/-!
# From the exact phases of the core to the signatures

Two sets of cells have the same degrees at the letters of `X`, and their other letters are principal and active. If all the normalised
exact phases of the core have the same sum at these other letters, all the phases which are exact on the last principal domain have the
same sum. This gives the finite part of the signatures. For the angles, the phase of a generator is exact on the principal domain, up to
an integer multiple of the phase of the direction.
-/

namespace Duplex.Initial
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {X : Finset (Letter n)}

/-- The sum at the letters of a cell which are not in `X`. -/
def osum {M : Type} [AddCommMonoid M] (L : Square n) (X : Finset (Letter n)) (F : Letter n → M) (e : Cell n) : M :=
  ∑ w ∈ latin L e with w ∉ X, F w

theorem osum_all {M : Type} [AddCommMonoid M] {F : Letter n → M} (h : ∀ w ∈ X, F w = 0) (e : Cell n) :
    ∑ w ∈ latin L e, F w = osum L X F e := by
  refine (sum_subset (filter_subset _ _) fun w hw hw' => h w ?_).symm
  by_contra hX
  exact hw' (mem_filter.mpr ⟨hw, hX⟩)

theorem sum_gauge {γ : Fin 3 → UnitAddCircle} (hγ : ∑ i, γ i = 0) (P : Finset (Cell n)) :
    ∑ e ∈ P, osum L X (fun w => γ w.1) e = -∑ v ∈ X, #{e ∈ P | v ∈ latin L e} • γ v.1 := by
  have h1 (e : Cell n) : osum L X (fun w => γ w.1) e = -∑ v ∈ X, if v ∈ latin L e then γ v.1 else 0 := by
    have h2 := cell_gauge (L := L) hγ e
    have h3 := sum_filter_add_sum_filter_not (latin L e) (fun w => w ∉ X) fun w => γ w.1
    have h4 : ∑ w ∈ latin L e with ¬ w ∉ X, γ w.1 = ∑ v ∈ X, if v ∈ latin L e then γ v.1 else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext w
      simp only [mem_filter, not_not]
      exact and_comm
    rw [h4, show ∑ w ∈ latin L e, γ w.1 = 0 from h2] at h3
    exact eq_neg_of_add_eq_zero_left h3
  rw [sum_congr rfl fun e _ => h1 e, sum_neg_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const]

/-- The same degrees in `X`, and allowed letters outside `X`. -/
structure Same (L : Square n) (X G : Finset (Letter n)) (P P' : Finset (Cell n)) : Prop where
  left : ∀ e ∈ P, ∀ w ∈ latin L e, w ∉ X → w ∈ G
  right : ∀ e ∈ P', ∀ w ∈ latin L e, w ∉ X → w ∈ G
  deg : ∀ v ∈ X, #{e ∈ P | v ∈ latin L e} = #{e ∈ P' | v ∈ latin L e}

theorem sum_split {G : Finset (Letter n)} {θ χ : Phase n} {γ : Fin 3 → UnitAddCircle} (h : ∀ v ∈ G, θ v = χ v + γ v.1) {P : Finset (Cell n)}
    (hP : ∀ e ∈ P, ∀ w ∈ latin L e, w ∉ X → w ∈ G) :
    ∑ e ∈ P, osum L X θ e = ∑ e ∈ P, osum L X χ e + ∑ e ∈ P, osum L X (fun w => γ w.1) e := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [osum, osum, osum, ← sum_add_distrib]
  exact sum_congr rfl fun w hw => h w (hP e he w (mem_filter.mp hw).1 (mem_filter.mp hw).2)

/-- **The exact phases of a masked domain** have the same sum, if the ones of the core do. -/
theorem exact_sum (hE : K.Extends) (hin : ∀ e ∈ K.H, latin L e ⊆ K.act) {p q : Letter n} (hp : p ∈ K.act) (hq : q ∈ K.act)
    (hpq : p.1 ≠ q.1) {R : Finset (Cell n)} {A : Finset (Letter n)} (hA : K.Admits R A) {P P' : Finset (Cell n)}
    (hS : Same L X (K.act \ A) P P')
    (hsum : ∀ χ ∈ exactGroup L K.act K.H p q, ∑ e ∈ P, osum L X χ e = ∑ e ∈ P', osum L X χ e) {θ : Phase n}
    (hθ : ∀ e ∈ mask L K.H R A, cellSum (latin L) θ e = 0) : ∑ e ∈ P, osum L X θ e = ∑ e ∈ P', osum L X θ e := by
  obtain ⟨ψ, h1, γ, h2, h3⟩ := hE R A hA θ hθ
  obtain ⟨χ, ⟨h4, γ', h5, h6⟩, -⟩ := exists_normal hpq hin hp hq h1
  have h7 : ∀ v ∈ K.act \ A, θ v = χ v + (γ v.1 + γ' v.1) := fun v hv => by
    obtain ⟨hv, hA⟩ := mem_sdiff.mp hv
    rw [h3 v hv hA, h6 v hv]
    abel
  have h8 : ∑ i, (γ i + γ' i) = 0 := by rw [sum_add_distrib, h2, h5, add_zero]
  rw [sum_split (γ := fun i => γ i + γ' i) h7 hS.left, sum_split (γ := fun i => γ i + γ' i) h7 hS.right, hsum χ h4,
    sum_gauge h8, sum_gauge h8]
  congr 2
  exact sum_congr rfl fun v hv => by rw [hS.deg v hv]

/-! ## The angles -/

variable {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {F₀ : Finset (Cell n)} {I : Finset (Letter n)}
  {O : Output K hL E η Q J h F₀ I}

theorem last_L : O.layers.last.F.L = L := O.layers.last_square

theorem last_C : O.layers.last.F.C = dom K O.last := by rw [show O.layers.last.F = _ from O.frame_eq]; rfl

theorem z_small (b : Signature.Basis O.layers.last) (j : Fin b.d) :
    b.z j ∈ small K E O.last (O.layers.layer O.sel.m le_rfl).δ (O.layers.layer O.sel.m le_rfl).p := by
  have h1 : b.z j ∈ O.layers.last.space := by rw [← b.span]; exact Submodule.subset_span ⟨j, rfl⟩
  have h2 : O.layers.last.space = small K E O.last (O.layers.layer O.sel.m le_rfl).δ (O.layers.layer O.sel.m le_rfl).p := by
    unfold Signature.Layer.space small
    rw [show O.layers.last.F = _ from O.frame_eq]
    rfl
  rwa [h2] at h1

theorem θ_eq (b : Signature.Basis O.layers.last) (j : Fin b.d) {e : Cell n} (he : e ∈ dom K O.last) :
    (b.z j e : UnitAddCircle) = cellSum (latin L) (b.θ j) e := by
  have h1 := b.θ_lift j e (by rwa [last_C])
  rwa [last_L] at h1

/-- Without direction, the phases of the generators are exact on the principal domain. -/
theorem θ_exact {O : Output K hL E η Q J 0 F₀ I} (b : Signature.Basis O.layers.last) (j : Fin b.d) :
    ∀ e ∈ mask L K.H O.last.R O.last.X, cellSum (latin L) (b.θ j) e = 0 := fun e he => by
  obtain ⟨c, hc⟩ := O.line _ (z_small b j)
  have h1 := hc e he
  rw [direction, map_zero, Pi.zero_apply, mul_zero] at h1
  rw [← θ_eq b j (main_sub_dom he), h1, AddCircle.coe_zero]

/-- The phase of the direction on the principal domain. -/
def turn (K : Core L) (P : Pop n) (t : ℝ) (h : Cell n → ℝ) (ψ : Phase n) : Phase n :=
  fun v => ψ v - ((t * pot L (live K P) (main K P) h v : ℝ) : UnitAddCircle)

/-- **With a direction**, they are exact up to an integer multiple of the phase of the direction. -/
theorem θ_multiple (H : Setting K E η Q J h) {t : ℝ} {ψ : Phase n} (hd : K.Direction t h ψ) (b : Signature.Basis O.layers.last)
    (j : Fin b.d) : ∃ k : ℤ, |(k : ℝ)| * t ≤ n ^ᵣ (E.u / 2 + 3 * η) * b.t j ∧
      ∀ e ∈ mask L K.H O.last.R O.last.X, cellSum (latin L) (b.θ j - k • turn K O.last t h ψ) e = 0 := by
  have hη := H.margin
  have hη0 := H.eta
  have hl := H.large
  have hD := O.sizes.dense H
  have ht0 := b.t_pos j
  obtain ⟨c, hc⟩ := O.line _ (z_small b j)
  have hsub : mask L K.H O.last.R O.last.X ⊆ dom K O.last := main_sub_dom
  have hs := E.le_s O.sel.m
  -- the norm one
  have h1 : ∑ e ∈ mask L K.H O.last.R O.last.X, |b.z j e| ≤ n ^ᵣ (atom E η + η) * b.t j := by
    refine (norm₁_mono hsub _).trans ?_
    have h2 : norm₁ O.layers.last.F.C (b.z j) ≤ n ^ᵣ (atom E η + η) * b.t j :=
      O.layers.last.stage.sect_one (icomb O.layers.last.δ O.layers.last.p (b.a j))
    rwa [last_C] at h2
  have hle : Lift L (mask L K.H O.last.R O.last.X) (1 / 100) (b.θ j) (b.z j) := by
    refine ⟨fun e he => θ_eq b j (hsub he), fun e he => ?_⟩
    refine (b.z_le j e).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (b.t_le j) (hl.pos _).le) ?_
    rw [mul_left_comm, hl.mul, one_div]
    have h3 := hl.absorb (C := 2) (a := -1 - E.s O.sel.m + 3 * η + (1 + E.γ)) (b := -E.b) (by linarith [H.Q_large]) (by expo E)
    exact h3.trans (hl.le_inv_const (by linarith [H.Q_large]) (by norm_num) (by expo E))
  obtain ⟨k, hk, hk'⟩ := hd.line _ _ (O.sizes.admits H) _ _ hle (h1.trans (by
    refine (mul_le_mul_of_nonneg_left (b.t_le j) (hl.pos _).le).trans ?_
    rw [mul_left_comm, hl.mul]
    refine hl.absorb (by linarith [H.Q_large]) ?_
    unfold atom
    expo E))
  refine ⟨k, hk'.trans ?_, fun e he => ?_⟩
  · have h2 := hD.boundP_pos
    refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ht0.le
    refine hl.absorb (by linarith [H.const₃]) ?_
    unfold atom
    linarith
  · -- the lift is its own projection
    have h2 : ∀ v, ∑ e ∈ main K O.last with v ∈ latin L e, b.z j e = 0 := fun v => by
      rw [sum_congr rfl fun e he => hc e (mem_filter.mp he).1, ← mul_sum, direction, hD.proj_sum, mul_zero]
    have h3 : proj L (live K O.last) (main K O.last) (b.z j) e = b.z j e := hD.proj_self h2 he
    have h4 := congrFun hk e
    have h5 : b.z j e = k * (t * (h e - cellSum (latin L) (pot L (live K O.last) (main K O.last) h) e)) := by
      rw [← h3, ← proj_of_mem (D := main K O.last) (act := live K O.last) he h]
      refine h4.trans ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    have h6 : cellSum (latin L) (turn K O.last t h ψ) e =
        ((t * (h e - cellSum (latin L) (pot L (live K O.last) (main K O.last) h) e) : ℝ) : UnitAddCircle) := by
      have h7 := hd.lift.eq e (mask_sub _ _ _ _ he)
      have h8 : cellSum (latin L) (turn K O.last t h ψ) e = cellSum (latin L) ψ e -
          cellSum (latin L) (fun v => ((t * pot L (live K O.last) (main K O.last) h v : ℝ) : UnitAddCircle)) e := cell_sub _ _ _
      rw [h8, ← h7, ← coe_cell, ← AddCircle.coe_sub]
      congr 1
      rw [Pi.smul_apply, smul_eq_mul, mul_sub]
      congr 1
      simp only [cellSum, mul_sum]
    have h9 : cellSum (latin L) (k • turn K O.last t h ψ) e = k • cellSum (latin L) (turn K O.last t h ψ) e := by
      simp only [cellSum, Pi.smul_apply, smul_sum]
    rw [cell_sub, ← θ_eq b j (hsub he), h9, h6, h5, ← AddCircle.coe_zsmul, zsmul_eq_mul, sub_self]

end

end Duplex.Initial
