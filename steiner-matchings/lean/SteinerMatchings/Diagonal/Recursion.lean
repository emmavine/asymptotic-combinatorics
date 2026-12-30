module

public import SteinerMatchings.Diagonal.Remove

@[expose] public section

/-! Removal recursions for the two free positions and the tilted positions. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

variable {G : Vec (Fin n) → ℂ}

theorem remove_form (hn : 0 < n) (a : Fin n → ℂ) (hg : Span k G) (hk : k+1 = S.card) :
    (S.card:ℂ) * readOn S (fun z => Reading.linearForm a z * G z) =
      ∑ i ∈ S, a i * readOn (S.erase i) G := by
  have he : (fun z => Reading.linearForm a z * G z) = fun z =>
      ∑ i, a i * (coord i z * G z) := by
    funext z
    simp only [Reading.linearForm, coord, sum_mul, mul_assoc]
  rw [he]
  have hs : readOn S (fun z => ∑ i, a i * (coord i z * G z)) =
      ∑ i, a i * readOn S (fun z => coord i z * G z) :=
    Sectors.bracket_sum univ (fun i z => coord i z * G z) a
      (fun i _ => ((coord_span i).mul hg).poly) (Design.test_poly _)
  rw [hs, mul_sum]
  have he' : (univ.filter fun i => i ∈ S) = S := by ext; simp
  conv_rhs => lhs; rw [← he']
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm _ (a i), remove hn i hg hk, mul_ite, mul_zero]

theorem remove_linear (hn : 0 < n) (hg : Span k G) (hk : k+1 = S.card) :
    (S.card:ℂ) * readOn S (fun z => Laws.linear z * G z) =
      ∑ i ∈ S, readOn (S.erase i) G := by
  simpa only [Reading.linearForm, one_mul, Laws.linear] using
    remove_form hn (fun _ => 1) hg hk

def singleFree (v : Vec (Fin n)) (S : Finset (Fin n)) : ℂ :=
  ∑ i ∈ S, product v (S.erase i)

def doubleFree (v : Vec (Fin n)) (S : Finset (Fin n)) : ℂ :=
  ∑ i ∈ S, singleFree v (S.erase i)

theorem readOn_axis (hn : 0 < n) (v : Vec (Fin n)) (S : Finset (Fin n)) :
    readOn S (fun z => herm v z ^ S.card) = product v S := by
  have hs : S.card ≤ n := by simpa using card_le_univ S
  have he : n - Sᶜ.card = S.card := by rw [card_compl, Fintype.card_fin]; omega
  simpa only [readOn, product, he, compl_compl] using Reading.axis_value n hn Sᶜ v

theorem single_free (hn : 0 < n) (v : Vec (Fin n)) (hs : 1 ≤ S.card) :
    (S.card:ℂ) * readOn S (fun z => Laws.linear z * herm v z ^ (S.card - 1)) =
      singleFree v S := by
  rw [remove_linear hn ((herm_span hn v).powers _) (by omega), singleFree]
  apply sum_congr rfl
  intro i hi
  rw [← card_erase_of_mem hi, readOn_axis hn]

theorem mixed_zero (hn : 0 < n) (v : Vec (Fin n)) (hs : 2 ≤ S.card) :
    (S.card:ℂ) * (S.card - 1 : ℂ) * mixed v S 0 = doubleFree v S := by
  have hg := linear_span.mul ((herm_span hn v).powers (S.card - 2))
  rw [mixed]
  simp only [zero_add, pow_zero, one_mul, sq, mul_assoc]
  rw [mul_left_comm _ ((S.card:ℂ) - 1), remove_linear hn hg (by omega),
    mul_sum, doubleFree]
  apply sum_congr rfl
  intro i hi
  have he := card_erase_of_mem hi
  rw [show (S.card:ℂ) - 1 = ((S.erase i).card:ℂ) by
        rw [he, Nat.cast_sub (by omega), Nat.cast_one],
    show S.card - 2 = (S.erase i).card - 1 by omega, single_free hn v (by omega)]

theorem mixed_succ (hn : 0 < n) (v : Vec (Fin n)) (hs : k+3 ≤ S.card) :
    (S.card:ℂ) * (mixed v S (k+1) - mixed v S k) =
      ∑ i ∈ S, correction v i * mixed v (S.erase i) k := by
  let G := fun z => tilted v z ^ k * Laws.linear z ^ 2 * herm v z ^ (S.card - (k+3))
  have hg : Span (k+2+(S.card-(k+3))) G :=
    (((tilted_span hn v).powers k).mul (linear_span.powers 2)).mul ((herm_span hn v).powers _)
  have he : mixed v S (k+1) = readOn S (fun z => herm v z * G z +
      Reading.linearForm (correction v) z * G z) := by
    unfold mixed
    congr 1
    funext z
    rw [pow_succ]
    unfold G tilted
    ring
  have he' : mixed v S k = readOn S (fun z => herm v z * G z) := by
    unfold mixed
    congr 1
    funext z
    rw [show S.card - (k+2) = S.card - (k+3) + 1 by omega, pow_succ]
    unfold G
    ring
  rw [he, he', readOn_add _ ((herm_span hn v).mul hg) ((form_span _).mul hg),
    add_sub_cancel_left, remove_form hn _ hg (by omega)]
  apply sum_congr rfl
  intro i hi
  rw [mixed, show (S.erase i).card - (k+2) = S.card - (k+3) by
    rw [card_erase_of_mem hi]; omega]

end

end SteinerMatchings.Diagonal
