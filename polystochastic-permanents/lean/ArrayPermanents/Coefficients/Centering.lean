module

public import ArrayPermanents.Coefficients.Words
public import SteinerMatchings.Rows.Build
public import SteinerMatchings.Reading.Expansion

@[expose] public section

/-! Expansion around constant block means using all proper product marginals. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


/-- Only the entirely axial and the entirely centered products can contribute. -/
theorem center_product (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (F : Fin d → Fin n → ℂ) (c : Fin d → ℂ) (hc : ∀ i, ∑ t, F i t = 0) :
    (∑ x, (prob w x:ℂ) * ∏ i, (F i (x i) + c i)) =
      (∑ x, (prob w x:ℂ) * ∏ i, F i (x i)) + ∏ i, c i := by
  let U := (univ : Finset (Fin d))
  let p := fun s : Finset (Fin d) =>
    (∑ x, (prob w x:ℂ) * ∏ i ∈ s, F i (x i)) * ∏ i ∈ U \ s, c i
  have he : (∑ x, (prob w x:ℂ) * ∏ i, (F i (x i) + c i)) = ∑ s ∈ U.powerset, p s := by
    simp only [Finset.prod_add,mul_sum,p,sum_mul,mul_assoc]
    rw [sum_comm]
  have h0 : p ∅ = ∏ i, c i := by simp [p,U,← Complex.ofReal_sum,hw.total hd hn]
  have h1 : p U = ∑ x, (prob w x:ℂ) * ∏ i, F i (x i) := by simp [p,U]
  have hne : ∅ ≠ U := by
    intro he
    have hh := congrArg card he
    simp [U] at hh
    omega
  have ht : ∅ ∈ U.powerset.erase U := mem_erase.mpr ⟨hne,mem_powerset.mpr (empty_subset _)⟩
  rw [he,← add_sum_erase _ p (mem_powerset.mpr (Subset.refl U)),h1,
    sum_eq_single_of_mem ∅ ht,h0]
  intro s hs hs'
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs'
  have hu : s ≠ univ := (mem_erase.mp hs).1
  dsimp only [p]
  rw [hw.prod_complex hn hu F,prod_eq_zero hi (by rw [hc,zero_div]),
    zero_mul]

def cross (z : Fin n → ℂ) (x : Fin n) : ℂ := Sectors.cross (Laws.center n) z x

def active (w : Weights d n) (z : Point d n) :=
  ∑ x, (prob w x:ℂ) * ∏ i, cross (blocks z i) (x i)

theorem scaled_one (hn : 0 < n) : Directions.scaled (Laws.center n) = fun _ => 1 := by
  have hh : (Real.sqrt n:ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  ext x
  simp [Directions.scaled,Laws.center,hh]

theorem letter_split (hn : 0 < n) (z : Fin n → ℂ) (x : Fin n) :
    letter z x = cross z x + Laws.linear z := by
  rw [Reading.letter_split (Laws.center n),scaled_one hn,Bundles.origin_herm,one_mul,cross]

theorem cross_sum (hn : 0 < n) (z : Fin n → ℂ) : ∑ t, cross z t = 0 := by
  have he (t : Fin n) : cross z t = letter z t - Laws.linear z :=
    eq_sub_iff_add_eq.mpr (letter_split hn z t).symm
  have hh : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [he,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    ← axis hn,axial,map_one,← mul_sum]
  field_simp
  ring

theorem main_split (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (z : Point d n) :
    main w z = active w z + free z := by
  rw [main_letters hd hn]
  simp only [letter_split hn]
  exact center_product hd hn hw (fun i => cross (blocks z i)) (fun i => Laws.linear (blocks z i))
    (fun _ => cross_sum hn _)

end

end ArrayPermanents.Coefficients
