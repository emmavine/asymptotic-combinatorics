module

public import ArrayPermanents.Extrema.Injection

@[expose] public section

/-! Three-letter marginals and determinism of two marks on the same cell. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {D : ℝ} {i j k : Fin d} {b : Fin d → G} {I : Finset (Fin d)}

theorem stars_triple (hd : 4 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t u v : Fin n) :
    ∑ x ∈ star (i,t) ∩ star (j,u) ∩ star (k,v), toss w x = 1 / (n:ℝ)^2 := by
  have hi : i ∉ ({j,k} : Finset (Fin d)) := by simp [hij,hik]
  have hj : j ∉ ({k} : Finset (Fin d)) := notMem_singleton.mpr hjk
  have ht : ({i,j,k} : Finset (Fin d)) ≠ univ := by
    intro he
    have hh := congrArg card he
    rw [card_insert_of_notMem hi,card_pair hjk,card_univ,Fintype.card_fin] at hh
    omega
  let f := fun (l : Fin d) (z : Fin n) =>
    if z = (if l = i then t else if l = j then u else v) then (1:ℝ) else 0
  have he := hw.prod_real hn ht f
  simp only [prod_insert hi,prod_insert hj,prod_singleton] at he
  have he' : ∑ x, toss w x * (f i (x i) * (f j (x j) * f k (x k))) = 1/(n:ℝ)^2 := by
    simp only [toss,mul_assoc,← mul_sum]
    rw [he]
    simp [f]
    field_simp
  have hs : star (i,t) ∩ star (j,u) ∩ star (k,v) =
      univ.filter (fun x : Cell d n => x k = v ∧ x j = u ∧ x i = t) := by
    ext x; simp [mem_star,and_comm,and_left_comm,and_assoc]
  rw [hs,sum_filter]
  simpa [f,hij.symm,hik.symm,hjk.symm,ite_and,mul_ite,ite_mul] using he'

theorem marked_determines (ha : InjectiveLabels a) (b : Fin d → G)
    {z : Cell d n} (hx : x ∈ marked a i (b i)) (hz : z ∈ marked a i (b i)) :
    defect a x = defect a z ↔ x i = z i := by
  rw [(mem_marked _ _ _ _).mp hx,(mem_marked _ _ _ _).mp hz,sub_left_inj,(ha i).eq_iff]

def doubleMark (a : Labels d n G) (b : Fin d → G) (p : Coord d n) (i j : Fin d) :=
  star p ∩ marked a i (b i) ∩ marked a j (b j)

theorem mem_doubleMark (x : Cell d n) : x ∈ doubleMark a b p i j ↔
    x ∈ star p ∧ x ∈ marked a i (b i) ∧ x ∈ marked a j (b j) := by
  simp [doubleMark,and_assoc]

theorem cubic_double (hd : d = 3) (hij : i ≠ j) (hip : i ≠ p.1) (hjp : j ≠ p.1)
    (hx : x ∈ doubleMark a b p i j) :
    defect a x = -(b i + b j + a p.1 p.2) := by
  have hi : i ∉ ({j,p.1} : Finset (Fin d)) := by simp [hij,hip]
  have ht : ({i,j,p.1} : Finset (Fin d)) = univ := by
    apply eq_univ_of_card
    rw [card_insert_of_notMem hi,card_pair hjp,Fintype.card_fin,hd]
  obtain ⟨hp,hu,hv⟩ := (mem_doubleMark _).mp hx
  have he : defect a x = a i (x i) + (a j (x j) + a p.1 p.2) := by
    rw [defect,← ht,sum_insert hi,sum_insert (notMem_singleton.mpr hjp),sum_singleton,
      (mem_star _ _).mp hp]
  rw [mem_marked] at hu hv
  calc
    defect a x = (defect a x - (a i (x i) - b i)) + (defect a x - (a j (x j) - b j)) -
        (defect a x - (a i (x i) + (a j (x j) + a p.1 p.2))) - (b i + b j + a p.1 p.2) := by abel
    _ = _ := by rw [← hu,← hv,← he]; abel

theorem pair_double (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : InjectiveLabels a) (hij : i ≠ j)
    (h : ∀ x ∈ doubleMark a b p i j, ∀ z ∈ doubleMark a b p i j, defect a x = defect a z) :
    ∑ x ∈ doubleMark a b p i j, toss w x ≤ 1 / (n:ℝ) := by
  rcases (doubleMark a b p i j).eq_empty_or_nonempty with h0 | ⟨z,hz⟩
  · rw [h0,sum_empty]; positivity
  have hs : doubleMark a b p i j ⊆ star (i,z i) ∩ star (j,z j) := by
    intro x hx
    have he := h x hx z hz
    obtain ⟨_,hu,hv⟩ := (mem_doubleMark _).mp hx
    obtain ⟨_,hu',hv'⟩ := (mem_doubleMark _).mp hz
    exact mem_inter.mpr ⟨(mem_star _ _).mpr ((marked_determines ha b hu hu').mp he),
      (mem_star _ _).mpr ((marked_determines ha b hv hv').mp he)⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => toss_nonneg hw x)).trans
    (stars_pair hd hn hw (fun h => hij (congrArg Prod.fst h)))

end

end ArrayPermanents.Extrema
