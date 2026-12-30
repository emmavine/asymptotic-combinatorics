module

public import ArrayPermanents.Multi.Linear
public import NearTransversals.Orderings

@[expose] public section

/-! Ordered cell words, adapting NearTransversals.OrderedWords to an arbitrary number of parts. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


abbrev Rows (d n k : ℕ) := Fin k → Cell d n

def column (v : Rows d n k) (i : Fin d) : Fin k → Fin n := fun t => v t i

def sample (w : Weights d n) (v : Rows d n k) : ℝ := ∏ t, prob w (v t)

theorem sample_nonneg (hw : Polystochastic w) (v : Rows d n k) : 0 ≤ sample w v :=
  prod_nonneg fun _ _ => hw.prob_nonneg _

theorem axis (hn : 0 < n) (z : Fin n → ℂ) : axial (fun _ => 1) z = Laws.linear z := by
  have hh : (Real.sqrt n:ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [axial,Laws.linear]
  refine sum_congr rfl fun x _ => ?_
  rw [letter,map_one,← Laws.root_sq n]
  field_simp

theorem main_letters (hd : 0 < d) (hn : 0 < n) (w : Weights d n) (z : Point d n) :
    main w z = ∑ x, (prob w x:ℂ) * ∏ i, letter (blocks z i) (x i) := by
  rw [main,Bundles.form_eq hd hn]
  rfl

theorem diagonal_iff (hd : 0 < d) (v : Rows d n k) :
    unordered v ∈ diagonals d n k ↔ ∀ i, Function.Injective (column v i) := by
  have he (i : Fin d) : (unordered v).image (fun x => x i) = unordered (column v i) := by
    rw [unordered,unordered,image_image]
    rfl
  simp only [diagonals,mem_filter,mem_powersetCard,subset_univ,true_and,Diagonal,he]
  constructor
  · rintro ⟨hc,hh⟩ i
    exact (unordered_card _).mp ((hh i).trans hc)
  intro h
  have hv : Function.Injective v := fun s t hst =>
    h ⟨0,hd⟩ (congrFun hst _)
  have hc := (unordered_card _).mpr hv
  exact ⟨hc,fun i => ((unordered_card _).mpr (h i)).trans hc.symm⟩

def plain (f : Fin k → Fin n) (z : Fin n → ℂ) :=
  (∏ t, letter z (f t)) * axial (fun _ => 1) z ^ (n-k)

def ordered (v : Rows d n k) (z : Point d n) := ∏ i, plain (column v i) (blocks z i)

theorem plain_read (hk : k ≤ n) (f : Fin k → Fin n) : reading (plain f) =
    if Function.Injective f then NearTransversals.Moments.weight n k else 0 := by
  have he := read_retained (fun _ : Fin n => (1:ℂ)) univ f (by simpa using hk)
  unfold plain
  simpa only [card_univ,Fintype.card_fin,coe_univ,Set.injOn_univ,map_one,
    prod_const_one,mul_one] using he

theorem ordered_pair (hd : 0 < d) (hk : k ≤ n) (v : Rows d n k) :
    pair (ordered v) test =
      if unordered v ∈ diagonals d n k then NearTransversals.Moments.weight n k ^ d else 0 := by
  unfold ordered
  rw [pair_test (fun i => plain (column v i))]
  simp only [diagonal_iff hd,plain_read hk]
  split
  · rename_i h
    simp [h]
  rename_i h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem ordered_eq (hn : 0 < n) (v : Rows d n k) (z : Point d n) :
    ordered v z =
      (∏ t, ∏ i, letter (blocks z i) (v t i)) * free z^(n-k) := by
  simp only [ordered,plain,axis hn,prod_mul_distrib,prod_pow,free]
  rw [prod_comm]
  rfl

theorem ordered_poly (hn : 0 < n) (v : Rows d n k) : Poly (ordered v) := by
  rw [funext (ordered_eq hn v)]
  apply Poly.mul _ (free_poly.pow _)
  apply Poly.prod
  intro t _
  apply Poly.prod
  exact fun _ _ => (NearTransversals.Contour.Poly.const _).mul (Poly.coord _)

theorem power_ordered (hd : 0 < d) (hn : 0 < n) (w : Weights d n) (k : ℕ) :
    power w k = fun z => ∑ v : Rows d n k, (sample w v:ℂ) * ordered v z := by
  funext z
  rw [power,main_letters hd hn,Fintype.sum_pow,sum_mul]
  exact sum_congr rfl fun v _ => by
    rw [ordered_eq hn,prod_mul_distrib,sample,Complex.ofReal_prod,mul_assoc]

end

end ArrayPermanents.Coefficients
