module

public import SteinerMaxima.Profiles.Distinct
public import SteinerMatchings.Design.Lines

@[expose] public section

/-! The true blocks and the independent draws agree on the total conditional mass. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings SteinerMatchings.Laws
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n r : ℕ} {E : System n}

open Function

/-- Raw moment of the remaining entries after the first one has been fixed. -/
def moment (w : Table r n) (s : Fin n → ℂ) : ℂ :=
  ∑ y, (w y : ℂ) * ∏ j, s (y j)

def fixed (E : System n) (i : Fin n) (r : ℕ) : Table r n :=
  fun y => completion (r+1) E (Laws.cons i y)

def Honest (E : System n) (s : Fin n → ℂ) : Prop :=
  (∀ i, ‖s i‖ = 1) ∧ ∀ B ∈ E, ∏ i ∈ B, s i = 1

variable {i : Fin n} {s : Fin n → ℂ}

theorem Honest.row (hs : Honest E s) {y : Word r n} (hy : Injective (Laws.cons i y))
    (hB : univ.image (Laws.cons i y) ∈ E) : ∏ j, s (y j) = conj (s i) := by
  have he := hs.2 _ hB
  rw [prod_image hy.injOn,Fin.prod_univ_succ,cons_zero] at he
  simp only [cons_succ] at he
  have hunit : s i * conj (s i) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hs.1,one_pow,Complex.ofReal_one]
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hs.1]; norm_num)) (he.trans hunit.symm)

theorem Honest.correction (hs : Honest E s) (i : Fin n) (y : Word r n) :
    (fixed E i r y : ℂ) * ∏ j, s (y j) =
    ((fixed E i r y : ℂ) - 1) * conj (s i) + (∏ j, s (y j)) +
      (if Injective (Laws.cons i y) then (conj (s i) - ∏ j, s (y j)) else 0) := by
  by_cases hy : Injective (Laws.cons i y)
  · by_cases hB : univ.image (Laws.cons i y) ∈ E
    · rw [if_pos hy,hs.row hy hB]
      ring
    · simp [fixed,completion,hy,hB]
  · simp [fixed,completion,hy]

theorem fixed_mass (hr : 0 < r) (hn : r+1 ≤ n) (hE : IsDesign (r+1) E) (i : Fin n) :
    ∑ y, ((fixed E i r y : ℂ) - 1) = 0 := by
  rw [sum_sub_distrib,← Complex.ofReal_sum]
  have hw := Design.completion_balanced hn hE
  simp [fixed,hw.tail_sum hr]

theorem fixed_rules (s : Fin n → ℂ) (i : Fin n) (r : ℕ) :
    ∑ y : Word r n, (if Injective (Laws.cons i y) then conj (s i) - ∏ j, s (y j) else 0) =
      conj (s i) * noRepeat (univ.erase i) 1 r - noRepeat (univ.erase i) s r := by
  rw [noRepeat,noRepeat,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  have hh : Injective (Laws.cons i y) ↔ Injective y ∧ ∀ j, y j ∈ univ.erase i := by
    simpa only [mem_univ,and_true,forall_const,true_and] using cons_in univ i y
  simp only [hh,Pi.one_apply,prod_const_one]
  split <;> ring

theorem Honest.moment (hs : Honest E s) (hr : 0 < r) (hn : r+1 ≤ n)
    (hE : IsDesign (r+1) E) (i : Fin n) :
    Profiles.moment (fixed E i r) s = (∑ j, s j)^r +
      (conj (s i) * noRepeat (univ.erase i) 1 r - noRepeat (univ.erase i) s r) := by
  have hi : (∑ y : Word r n, ∏ j, s (y j)) = (∑ j, s j)^r := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (Fintype.prod_sum (fun (_ : Fin r) i => s i)).symm
  simp only [Profiles.moment,hs.correction,sum_add_distrib,← sum_mul,fixed_mass hr hn hE,
    zero_mul,zero_add,hi,fixed_rules]

end

end SteinerMaxima.Profiles
