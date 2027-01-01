module

public import SpectralFactors.Closeout.Charges
public import SpectralFactors.Closeout.Parts

@[expose] public section

/-! The two exact identities for the signed deviations. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}

def delta (f : Zero.Frame G R d) (B : I → V → Bool) (U P : I → Edges V)
    (s : I × Bool) :=
  imbalance f.A (cell f B s.1 true s.2) (need f U (original f P) s.1)

lemma zero_internal (f : Zero.Frame G R d) :
    imbalance f.A (level f.b true) (valence f.Z) = (f.a:ℤ)*f.r₀ := by
  have hl := charge_left (f.simple.sub (f.subL.trans (induced_sub _ _)))
    ((induced_carried _ _).sub f.subL) f.left.eligible true
  have hr := charge_right (f.simple.sub (f.subM.trans (induced_sub _ _)))
    ((induced_carried _ _).sub f.subM) f.right.eligible true
  rw [Zero.Frame.Z,valence_add f.splitZ,imbalance_add,hl,hr,f.left.size,f.right.size]
  push_cast
  ring

lemma row_internal (h : Input f B U P) (i : I) (v : Bool) :
    imbalance f.A (level (B i) v) (valence (U i)) = (f.a:ℤ)*f.r := by
  have ht : U i = (f.X ∩ U i) ∪ (f.Y ∩ U i) := by
    ext e
    have hh : e ∈ U i → e ∈ f.X ∨ e ∈ f.Y := fun he => mem_union.mp (h.internal.sub _ he)
    simp only [mem_union,mem_inter]
    tauto
  have hd := f.splitF.mono (inter_subset_left : f.X ∩ U i ⊆ f.X)
    (inter_subset_left : f.Y ∩ U i ⊆ f.Y)
  have hl := charge_left (f.simple.sub (inter_subset_left.trans f.inX))
    ((induced_carried _ _).sub (inter_subset_left.trans f.subX))
    (inter_subset_right.trans (h.internal.allowed i)) v
  have hr := charge_right (f.simple.sub (inter_subset_left.trans f.inY))
    ((induced_carried _ _).sub (inter_subset_left.trans f.subY))
    (inter_subset_right.trans (h.internal.allowed i)) v
  rw [ht,valence_add hd,imbalance_add,hl,hr,h.counts i]
  push_cast
  ring

lemma row_total (h : Input f B U P) (hD : Eligible f B D) (i : I) (v : Bool) :
    imbalance f.A (level (B i) v) (need f U D i) = 0 := by
  have hs := f.simple.sub ((hD.sub i).trans f.inD)
  have hc := cut_inherit (cut_twice G f.A) ((hD.sub i).trans f.subD)
  have h₁ := charge_cross hs hc (stable_same hs (hD.allowed i) v)
  have h₂ := imbalance_const (h.balanced i) f.base.left f.base.right v f.r
  unfold need
  rw [imbalance_sub,imbalance_sub,h₁,h₂,row_internal h,sub_self,sub_zero]

lemma need_total (h : Input f B U P) :
    (fun x => ∑ i, need f U (original f P) i x) =
      fun x => valence f.J x - f.r₀ + valence f.Z x := by
  funext x
  simp only [need,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,h.rows]
  rw [partition_valence h.internal,partition_valence (original_valid h),← Nat.cast_mul]
  have ht := f.plan.total
  have hd := degree_parts f x
  unfold valence
  omega

lemma delta_sum (h : Input f B U P) : ∑ s, delta f B U P s = 0 := by
  have hr (i : I) : (∑ v, delta f B U P (i,v)) =
      imbalance f.A (level f.b true) (need f U (original f P) i) := by
    rw [Fintype.sum_bool,imbalance_split _ _ _ (B i)]
    rfl
  rw [Fintype.sum_prod_type]
  simp_rw [hr]
  have hc := cut_inherit (cut_twice G f.A) f.subJ
  have hz := charge_cross (f.simple.sub f.inJ) hc (stable_same (f.simple.sub f.inJ)
    (show f.J ⊆ same f.H f.b from Subset.refl _) true)
  have hb := imbalance_const f.initial.balance f.base.left f.base.right true f.r₀
  rw [imbalance_sum,need_total h,imbalance_add,imbalance_sub,hz,hb,zero_internal]
  ring

lemma delta_bound (h : Input f B U P) (s : I × Bool) :
    |(delta f B U P s:ℝ)| ≤ 4*tiny R 60*per R d*Fintype.card V := by
  have ht := tail_valid h
  have hs := f.simple.sub ((ht.sub s.1).trans f.inJ)
  have hc := cut_inherit (cut_twice G f.A) ((ht.sub s.1).trans f.subJ)
  have hz := charge_cross hs hc (tail_stable h s.1 true s.2)
  apply imbalance_bound (g:=need f U (original f P) s.1) (z:=1-2*f.c) hz
    (mul_nonneg (mul_nonneg (by norm_num) (f.scale.tiny_pos _).le) f.scale.per_pos.le)
  intro x
  simpa only [need,original,tail,valence,Int.cast_sub,Int.cast_natCast] using h.approx s.1 x
end

end SpectralFactors.Closeout
