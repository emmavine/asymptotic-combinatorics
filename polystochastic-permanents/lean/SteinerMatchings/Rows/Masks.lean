module

public import SteinerMatchings.Matrices.Measure

@[expose] public section

/-! Expansion by the set of perpendicular positions in a single factor. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices

namespace Rows

variable {d n r : ℕ} {v z : Vec (Fin n)}

def mixed (w : Table d n) (v z : Vec (Fin n)) (s : Finset (Fin d)) :=
  evaluate w (Laws.switch s (Sectors.across v z) v)

def layer (w : Table d n) (v z : Vec (Fin n)) (s : Finset (Fin d)) :=
  mixed w v z s * herm v z ^ (d-s.card)

theorem switch_prod (s : Finset (Fin d)) (u v : Vec (Fin n)) (x : Word d n) :
    (∏ i, Laws.switch s u v i (x i)) =
    (∏ i ∈ s, u (x i)) * ∏ i ∈ univ \ s, v (x i) := by
  have he := prod_piecewise univ s (fun i => u (x i)) (fun i => v (x i))
  simpa only [piecewise,Laws.switch,ite_apply,univ_inter] using he

theorem layer_split (w : Table d n) (v z : Vec (Fin n)) (s : Finset (Fin d)) :
    evaluate w (Laws.switch s (Sectors.across v z) (Sectors.onAxis v z)) =
    layer w v z s := by
  rw [layer,mixed,evaluate,evaluate,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [switch_prod,switch_prod]
  simp only [Sectors.onAxis_apply,prod_mul_distrib,prod_const,
    card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin,mul_assoc]

theorem form_expand (w : Table d n) (v z : Vec (Fin n)) :
    Laws.form w z = ∑ s, layer w v z s := by
  have he : Laws.form w (Sectors.across v z + Sectors.onAxis v z) =
      ∑ s ∈ (univ : Finset (Fin d)).powerset,
        evaluate w (Laws.switch s (Sectors.across v z) (Sectors.onAxis v z)) := by
    simp only [Laws.form,evaluate,Pi.add_apply,Finset.prod_add,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ =>
      congrArg (coefficient w x * ·) (switch_prod s _ _ x).symm
  rw [Sectors.split,show (univ : Finset (Fin d)).powerset = univ by ext; simp] at he
  simpa only [layer_split] using he

theorem layer_empty {w : Table (r+2) n} (h : Matrices.Data w v) (z : Vec (Fin n)) :
    layer w v z ∅ = (value w v : ℂ) * herm v z ^ (r+2) := by
  rw [← h.peak.real]
  have he : Laws.switch ∅ (Sectors.across v z) v = (fun _ : Fin (r+2) => v) := by
    funext j
    simp [Laws.switch]
  simp [layer,mixed,he,Laws.form]

theorem layer_single {w : Table (r+2) n} (h : Matrices.Data w v) (z : Vec (Fin n))
    {s : Finset (Fin (r+2))} (hs : s.card = 1) : layer w v z s = 0 := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp hs
  have hu : Laws.switch {i} (Sectors.across v z) v =
      Function.update (fun _ => v) i (Sectors.across v z) := by
    funext j
    simp [Laws.switch,Function.update_apply]
  have he := h.peak.stationary i (Sectors.across v z)
  unfold atPlace at he
  rw [layer,mixed,hu,he,across_orth h.unit,mul_zero,zero_mul]

theorem same_size {w : Table d n} (hw : Symmetric w) (v z : Vec (Fin n))
    {s t : Finset (Fin d)} (hs : s.card = t.card) :
    mixed w v z s = mixed w v z t := by
  obtain ⟨σ,rfl⟩ := Equiv.Perm.exists_map_finset_eq s t hs
  let f := Laws.switch (s.map σ.toEmbedding) (Sectors.across v z) v
  have he : Laws.switch s (Sectors.across v z) v = f ∘ σ := by
    funext i
    simp [Laws.switch,f]
  rw [mixed,he,hw.permute]
  rfl

theorem front_slot (u v : Vec (Fin n)) :
    Laws.switch (front r) u v = Fin.cons u (Fin.cons u (fun _ : Fin r => v)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Laws.switch,front]
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [Laws.switch,front]
    | succ i =>
      simp only [Fin.cons_succ,Laws.switch,front,mem_insert,mem_singleton,
        Fin.succ_ne_zero,Fin.succ_inj,false_or,if_false]

end Rows

end

end SteinerMatchings
