module

public import SpectralFactors.Zero.Choice

@[expose] public section

/-! Disjointness, incidences and residual degrees. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)

lemma carriesX : Carried f.X f.A := (induced_carried _ _).sub f.subX
lemma carriesY : Carried f.Y f.B := (induced_carried _ _).sub f.subY
lemma carriesL : Carried f.L f.A := (induced_carried _ _).sub f.subL
lemma carriesM : Carried f.M f.B := (induced_carried _ _).sub f.subM

lemma simpleF : Simple f.F := f.simple.sub f.inF
lemma simpleX : Simple f.X := f.simple.sub f.inX
lemma simpleY : Simple f.Y := f.simple.sub f.inY
lemma simpleZ : Simple f.Z := f.simple.sub f.inZ
lemma simpleH : Simple f.H := f.simple.sub f.subH
lemma simpleD : Simple f.D := f.simple.sub f.inD
lemma simpleJ : Simple f.J := f.simple.sub f.inJ

lemma subXF : f.X ⊆ f.F := subset_union_left
lemma subYF : f.Y ⊆ f.F := subset_union_right
lemma subLZ : f.L ⊆ f.Z := subset_union_left
lemma subMZ : f.M ⊆ f.Z := subset_union_right

lemma disj_A_B : Disjoint f.A f.B := disjoint_sdiff
lemma cover_AB : f.A ∪ f.B = univ := union_sdiff_of_subset (subset_univ _)

@[simp] lemma mem_B : x ∈ f.B ↔ x ∉ f.A := by simp [B]

lemma disj_FZ : Disjoint f.F f.Z := by
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sdiff_disjoint,?_⟩,
    disjoint_union_right.mpr ⟨?_,sdiff_disjoint⟩⟩
  · exact f.disj.mono f.subX f.subM
  · exact f.disj.symm.mono f.subY f.subL

lemma cover_FZ : f.F ∪ f.Z = Core.inner G f.A := by
  rw [F,Z,union_union_union_comm,X,Y,sdiff_union_of_subset f.subL,
    sdiff_union_of_subset f.subM,Core.parts f.simple]
  rfl

lemma disj_FH : Disjoint f.F f.H := (Core.no_cross G f.A).mono_left f.subF
lemma disj_ZH : Disjoint f.Z f.H := (Core.no_cross G f.A).mono_left f.subZ

lemma cover_all : f.F ∪ f.Z ∪ f.H = G := by
  rw [f.cover_FZ]
  exact sdiff_union_of_subset f.subH

lemma inner_eq (x : V) : deg f.F x + deg f.Z x = deg (Core.inner G f.A) x := by
  rw [← deg_add f.disj_FZ,f.cover_FZ]

lemma inner_bias (x : V) :
    |(deg f.Z x:ℝ) - f.c*deg (Core.inner G f.A) x| ≤ 2*tiny R 102*d := by
  rw [Z,deg_add f.splitZ]
  by_cases hx : x ∈ f.A
  · rw [deg_zero f.carriesM (f.mem_B.not.mpr (not_not.mpr hx)),Nat.add_zero,f.base.deg_left hx]
    exact f.left.degree x
  · rw [deg_zero f.carriesL hx,Nat.zero_add,f.base.deg_right hx]
    exact f.right.degree x

lemma residual_bias (x : V) :
    |(deg f.F x:ℝ) - (1-f.c)*deg (Core.inner G f.A) x| ≤ 2*tiny R 102*d := by
  have he : (deg f.F x:ℝ) + deg f.Z x = deg (Core.inner G f.A) x :=
    by exact_mod_cast f.inner_eq x
  have hh := abs_le.mp (f.inner_bias x)
  rw [abs_le]
  constructor <;> linarith only [he,hh.1,hh.2]

lemma total_deg (x : V) : (deg (Core.inner G f.A) x:ℝ) + deg f.H x = d :=
  by exact_mod_cast f.base.deg_base x

lemma cross_sum (x : V) : deg f.J x + deg f.D x = deg f.H x := by
  rw [← deg_add f.splitH,f.coverH]

lemma cross_split (x : V) :
    |(deg f.J x:ℝ) - (deg f.H x:ℝ)/2| ≤ Scale.error R*d :=
  f.initial.cross.same x

lemma cross_edges : (∑ x ∈ f.A, deg f.H x) = ∑ x ∈ f.B, deg f.H x := by
  have he : cut f.H f.A = f.H := Bits.cut_twice _ _
  rw [← cut_sdiff f.simpleH (carried_univ _) f.A] at he
  have h₁ := sum_cut_deg f.H f.B
  rw [show cut f.H f.B = f.H from he] at h₁
  exact (sum_cut_deg G f.A).trans h₁.symm

lemma inner_iff (he : link x y ∈ f.F) : x ∈ f.A ↔ y ∈ f.A :=
  ((Core.inside_link f.simple).mp (f.subF he)).2

lemma nbr_side (x : V) (S : Finset V) (hs : S = f.A ∨ S = f.B) (hx : x ∈ S) :
    nbr f.F x ⊆ S := by
  intro y hy
  have hi := f.inner_iff (mem_nbr.mp hy)
  rcases hs with rfl|rfl
  · exact hi.mp hx
  · exact f.mem_B.mpr (hi.not.mp (f.mem_B.mp hx))

end Zero.Frame

end

end SpectralFactors
