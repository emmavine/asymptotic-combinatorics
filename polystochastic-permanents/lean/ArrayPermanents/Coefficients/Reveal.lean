module

public import ArrayPermanents.Coefficients.Repeats

@[expose] public section

/-! A fixed row order suffices on any proper set of parts. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}

open NearTransversals (SmallScale)
open NearTransversals.Moments (upHalf)
open NearTransversals.Words (hist hist_length hist_present singles mem_singles
  present mem_present sum_present parity_bound)

variable {β : ℝ} {M : ℕ}

variable {S : Finset (Fin d)}

def extend (x : Cell d n) (v : Rows d n j) : Rows d n (j+1) := Fin.cons x v

theorem rows_cons (F : Rows d n (j+1) → ℝ) :
    ∑ y, F y = ∑ x, ∑ v, F (extend x v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Cell d n)) F,Fintype.sum_prod_type]
  rfl

theorem extend_sample (w : Weights d n) (x : Cell d n) (v : Rows d n j) :
    sample w (extend x v) = prob w x * sample w v := by
  simp [sample,Fin.prod_univ_succ,extend]

theorem extend_image (x : Cell d n) (v : Rows d n j) (i : Fin d) :
    univ.image (column (extend x v) i) = insert (x i) (univ.image (column v i)) := by
  ext t
  simp only [mem_insert,mem_image,mem_univ,true_and,column]
  constructor
  · rintro ⟨y,rfl⟩
    cases y using Fin.cases with
    | zero => exact Or.inl rfl
    | succ y => exact Or.inr ⟨y,by simp [extend]⟩
  rintro (rfl | ⟨y,rfl⟩)
  · exact ⟨0,rfl⟩
  exact ⟨y.succ,by simp [extend]⟩

theorem extend_repeats (x : Cell d n) (v : Rows d n j) (i : Fin d) :
    repeats (column (extend x v) i) = repeats (column v i) +
      (if x i ∈ univ.image (column v i) then 1 else 0) := by
  have hh : (univ.image (column v i)).card ≤ j :=
    card_image_le.trans_eq (by simp)
  rw [repeats,repeats,extend_image]
  split
  · rename_i h
    rw [insert_eq_of_mem h]; omega
  rename_i h
  rw [card_insert_of_notMem h]
  omega

def price (β : ℝ) (v : Rows d n j) (i : Fin d) (x : Fin n) : ℝ :=
  if x ∈ univ.image (column v i) then 1/β^2 else 1

def payment (β : ℝ) (S : Finset (Fin d)) (v : Rows d n j) :=
  ∏ i ∈ S, (1/β^2)^repeats (column v i)

theorem payment_nonneg (β : ℝ) (S : Finset (Fin d)) (v : Rows d n j) :
    0 ≤ payment β S v := by unfold payment; positivity

theorem payment_step (β : ℝ) (S : Finset (Fin d)) (x : Cell d n) (v : Rows d n j) :
    payment β S (extend x v) = payment β S v * ∏ i ∈ S, price β v i (x i) := by
  simp only [payment,extend_repeats,pow_add,prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => by unfold price; split <;> simp

theorem price_bound (h : SmallScale n M β) (hj : j ≤ M) (v : Rows d n j) (i : Fin d) :
    (∑ x, price β v i x)/(n:ℝ) ≤ 2 := by
  have hn := h.order
  have hp := h.pos
  have he (x : Fin n) : price β v i x ≤ 1 + (if x ∈ univ.image (column v i) then 1/β^2 else 0) := by
    unfold price
    split <;> linarith
  have hc : ((univ.image (column v i)).card : ℝ) ≤ β^2*n := by
    rw [h.square]
    exact_mod_cast card_image_le.trans (by simpa using hj : (univ : Finset (Fin j)).card ≤ M)
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum (s:=univ) fun x _ => he x).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  field_simp
  linarith

theorem step_bound (h : SmallScale n M β) (hj : j ≤ M) (hw : Polystochastic w)
    (hs : S ≠ univ) (v : Rows d n j) :
    ∑ x, prob w x * ∏ i ∈ S, price β v i (x i) ≤ 2^S.card := by
  rw [hw.prod_real h.order hs (price β v)]
  exact (prod_le_prod₀ (fun i _ => div_nonneg
    (sum_nonneg fun x _ => by unfold price; split <;> positivity) (by positivity))
    (fun i _ => price_bound h hj v i)).trans_eq (prod_const _)

theorem payment_bound (h : SmallScale n M β) (hw : Polystochastic w)
    (hs : S ≠ univ) (hj : j ≤ M) :
    ∑ v : Rows d n j, sample w v * payment β S v ≤ ((2:ℝ)^S.card)^j := by
  induction j with
  | zero => simp [sample,payment,repeats]
  | succ j ih =>
    rw [rows_cons,sum_comm,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (step_bound h (by omega) hw hs v)
      (mul_nonneg (sample_nonneg hw v) (payment_nonneg _ _ _)))
    rw [mul_sum]
    exact sum_le_sum fun x _ => by rw [extend_sample,payment_step]; exact le_of_eq (by ring)

end

end ArrayPermanents.Coefficients
