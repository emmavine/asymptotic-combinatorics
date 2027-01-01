module

public import BlockLaws.Comparison.Lattice.Statement

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset Matrix

noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {l : Mark D} {U : Frame D}
  {L δ : ℝ} {s : Sizes i} {t : Sizes j} {u : Sizes k}

def cell (b : Block D i j k) : Cell i j k := (b.1.2.1,b.1.2.2,b.2)
def slot (d : Fin D) (b : Cell i j k) : Block D i j k := ((d,b.1,b.2.1),b.2.2)

def marks (x : Output D i j k) (b : Cell i j k) : Mark D := fun d => x (slot d b)

def assemble (v : Cell i j k → Mark D) : Output D i j k := fun b => v (cell b) b.1.1

theorem marks_ext {x y : Output D i j k} (h : ∀ b, marks x b = marks y b) : x = y := by
  funext b
  exact congrFun (h (cell b)) b.1.1

theorem Frame.injective (U : Frame D) : Function.Injective U.map := by
  intro x y he
  have hh : realMark x = realMark y := by
    apply (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr U.unit))
    rw [← U.cast_map, ← U.cast_map,he]
  funext d
  exact_mod_cast (show (x d : ℝ) = y d from congrFun hh d)

/-- Apply the integral change of coordinates independently in each cell. -/
def Frame.embed (U : Frame D) : Output D i j k →+ Output D i j k where
  toFun x := assemble (fun b => U.map (marks x b))
  map_zero' := by
    funext b
    change U.map 0 b.1.1 = 0
    rw [map_zero]
    rfl
  map_add' x y := by
    funext b
    change U.map (marks x (cell b) + marks y (cell b)) b.1.1 = _
    rw [map_add]
    rfl

theorem Frame.embed_marks (U : Frame D) (x : Output D i j k) (b : Cell i j k) :
    marks (U.embed x) b = U.map (marks x b) := rfl

theorem Frame.embed_injective (U : Frame D) :
    Function.Injective (U.embed (i := i) (j := j) (k := k)) := by
  intro x y h
  exact marks_ext fun b => U.injective (congrArg (fun z => marks z b) h)

def OnGrid (U : Frame D) (x : Output D i j k) : Prop := ∃ y, U.embed y = x

theorem Frame.lines (U : Frame D) (h : Lines A l) : Lines (U.array A) (U.map l) := by
  constructor
  · intro y z d
    have e : ∑ x, A x y z = l := by ext a; simpa using h.1 y z a
    have eq := congrArg U.map e
    simpa [Frame.array,map_sum] using congrFun eq d
  constructor
  · intro x z d
    have e : ∑ y, A x y z = l := by ext a; simpa using h.2.1 x z a
    have eq := congrArg U.map e
    simpa [Frame.array,map_sum] using congrFun eq d
  · intro x y d
    have e : ∑ z, A x y z = l := by ext a; simpa using h.2.2 x y a
    have eq := congrArg U.map e
    simpa [Frame.array,map_sum] using congrFun eq d

theorem Presented.lines (h : Presented A l U L δ) : Lines A l := by
  obtain ⟨T,e,rfl,rfl,_,hl,_⟩ := h
  exact U.lines hl

theorem marks_free (A : Array3 n D) (X : Paint n i) (Y : Paint n j) (Z : Paint n k)
    (b : Cell i j k) :
    marks (free A X Y Z) b =
      ∑ x, ∑ y, ∑ z, if X x = some b.1 ∧ Y y = some b.2.1 ∧ Z z = some b.2.2
        then A x y z else 0 := by
  ext d
  simp [marks,slot,free,table,inject,ite_apply]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  split <;> rename_i h <;> simp [h]

theorem Frame.read (U : Frame D) (A : Array3 n D) (X : Paint n i) (Y : Paint n j)
    (Z : Paint n k) : free (U.array A) X Y Z = U.embed (free A X Y Z) := by
  apply marks_ext
  intro b
  rw [U.embed_marks,marks_free,marks_free]
  simp only [map_sum,Frame.array]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  split <;> simp

theorem Frame.point (U : Frame D) (A : Array3 n D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) (x : Output D i j k) :
    BlockLaws.point (U.array A) s t u (U.embed x) = BlockLaws.point A s t u x := by
  unfold BlockLaws.point
  simp only [U.read,U.embed_injective.eq_iff]

theorem Presented.grid (h : Presented A l U L δ) {x : Output D i j k}
    (hx : x ∈ support A i j k) : OnGrid U x := by
  obtain ⟨T,e,rfl,_,_,_,_⟩ := h
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  exact ⟨observe T w,(U.read T w.1 w.2.1 w.2.2).symm⟩

theorem point_off {x : Output D i j k} (hx : x ∉ support A i j k) :
    point A s t u x = 0 := by
  have h (w : Outcome n i j k) : observe A w ≠ x := fun e => hx (mem_image.mpr ⟨w,mem_univ _,e⟩)
  rw [point_eq]
  simp [fibre,mass,h]

theorem supported_of_pos {x : Output D i j k} (hx : 0 < point A s t u x) :
    x ∈ support A i j k := by
  by_contra h
  exact hx.ne' (point_off h)

theorem point_nonneg (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (A : Array3 n D) (x : Output D i j k) : 0 ≤ point A s t u x := by
  rw [point_eq]
  exact fibre_nonneg (likelihood_law hn hs ht hu) _ _

end
end BlockLaws.Comparison.Lattice
