module

public import PerfectCovers.Holes.Skeleton

@[expose] public section

/-! Relabeling complements and bounding the deficits of a restricted array. -/

namespace PerfectCovers.Holes

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n m d : ℕ}

/-- A numbering of the retained points. The code at a deleted point is immaterial. -/
structure Numbering (D : Finset (Fin n)) (m : ℕ) where
  point : Fin m → Fin n
  code : Fin n → Fin m
  inj : Function.Injective point
  outside : ∀ i, point i ∉ D
  recover : ∀ x, x ∉ D → point (code x) = x

namespace Numbering

variable {D E : Finset (Fin n)}

def of_card (hm : 0 < m) (h : n - D.card = m) : Numbering D m := by
  have hc : Fintype.card ↥(Dᶜ) = m := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,h]
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i).val,
    fun x => if hx : x ∉ D then e ⟨x,mem_compl.mpr hx⟩ else ⟨0,hm⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro i
    exact mem_compl.mp (e.symm i).property
  · intro x hx
    simp only [dif_pos hx,Equiv.symm_apply_apply]

theorem image_eq (r : Numbering D m) : univ.image r.point = Dᶜ := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_compl.mpr (r.outside _)
  · intro h
    exact mem_image.mpr ⟨r.code x,mem_univ _,r.recover x (mem_compl.mp h)⟩

theorem missing_sum (r : Numbering D m) (f : Fin n → ℝ) (hs : ∑ x, f x = 1) :
    1 - ∑ i, f (r.point i) = ∑ x ∈ D, f x := by
  rw [sub_eq_iff_eq_add,← sum_image r.inj.injOn,r.image_eq,sum_add_sum_compl,hs]

theorem line (r : Numbering D m) (f : Fin n → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : ∑ x, f x = 1) : 0 ≤ 1 - ∑ i, f (r.point i) := by
  rw [r.missing_sum f hs]
  exact sum_nonneg fun x _ => hf x

theorem plane (r : Numbering D m) (s : Numbering E m)
    (f : Fin n → Fin n → ℝ) (hf : ∀ x y, 0 ≤ f x y)
    (hrow : ∀ x, ∑ y, f x y = 1) (hcol : ∀ y, ∑ x, f x y = 1) (he : E.card = d) :
    ∑ i, (1 - ∑ j, f (r.point i) (s.point j)) ≤ d := by
  calc
    _ = ∑ i, ∑ y ∈ E, f (r.point i) y :=
      sum_congr rfl fun i _ => s.missing_sum _ (hrow (r.point i))
    _ = ∑ y ∈ E, ∑ i, f (r.point i) y := sum_comm
    _ ≤ ∑ _y ∈ E, (1:ℝ) := by
      exact sum_le_sum fun y _ =>
        sub_nonneg.mp (r.line (fun x => f x y) (fun x => hf x y) (hcol y))
    _ = (d:ℝ) := by simp [he]

end Numbering

variable {D : Fin 3 → Finset (Fin n)}

def restrict (r : ∀ i, Numbering (D i) m) (w : Array3 n) : Array3 m := fun i j k =>
  w ((r 0).point i) ((r 1).point j) ((r 2).point k)

/-- All plane estimates hold for arbitrary polystochastic arrays. -/
theorem restrict_deficits (r : ∀ i, Numbering (D i) m) {w : Array3 n}
    (hw : Polystochastic w) (hD : ∀ i, (D i).card = d) :
    Deficits (restrict r w) d where
  nonneg i j k := hw.nonneg _ _ _
  xy_nonneg i j := (r 2).line (w ((r 0).point i) ((r 1).point j))
    (hw.nonneg _ _) (hw.symbol _ _)
  xz_nonneg i k := (r 1).line (fun y => w ((r 0).point i) y ((r 2).point k))
    (fun _ => hw.nonneg _ _ _) (hw.column _ _)
  yz_nonneg j k := (r 0).line (fun x => w x ((r 1).point j) ((r 2).point k))
    (fun _ => hw.nonneg _ _ _) (hw.row _ _)
  x_le i := (r 1).plane (r 2) (w ((r 0).point i)) (hw.nonneg _)
    (hw.symbol _) (hw.column _) (hD 2)
  y_le j := (r 0).plane (r 2) (fun x z => w x ((r 1).point j) z)
    (fun _ _ => hw.nonneg _ _ _) (fun _ => hw.symbol _ _) (hw.row _) (hD 2)
  z_le k := (r 0).plane (r 1) (fun x y => w x y ((r 2).point k))
    (fun _ _ => hw.nonneg _ _ _) (fun _ => hw.column _ _) (fun _ => hw.row _ _) (hD 1)

end

end PerfectCovers.Holes
