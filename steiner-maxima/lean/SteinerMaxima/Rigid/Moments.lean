module

public import SteinerMaxima.Rigid.Skeleton
public import SteinerMatchings.Design.Genuine
public import SteinerMatchings.Signs.Rounding

@[expose] public section

/-! Testing the proper marginal of a product against a centered value. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling SteinerMatchings.Signs
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n} {q : Word d n → ℝ}
  {w : Column n} {μ : ℂ} {V : ℝ}

theorem Scale.lo (h : Rigid.Scale d n δ) : 3 ≤ d := by
  rcases h.dim with rfl|rfl <;> decide

theorem Scale.hi (h : Rigid.Scale d n δ) : d ≤ 4 := by
  rcases h.dim with rfl|rfl <;> decide

theorem Scale.nat (h : Rigid.Scale d n δ) : 0 < n := by
  have := h.size
  omega

theorem Scale.law (h : Rigid.Scale d n δ) (he : IsDesign d E) :
    DistinctLaw (Laws.genuine d E) :=
  Design.genuine_law (by have := h.lo; omega) h.dn he

theorem Scale.center (h : Rigid.Scale d n δ) (hw : UnitCol w) :
    ∃ μ V, (n:ℂ)*μ = ∑ z, w z ∧ Centered w μ V 2 := by
  let m := (∑ z, w z) / (n:ℂ)
  have he : (n:ℂ)*m = ∑ z, w z := mul_div_cancel₀ _ (by exact_mod_cast h.nat.ne')
  have hm : ‖m‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ h.npos
    rw [mul_one,show (n:ℝ)*‖m‖ = ‖∑ z, w z‖ by rw [← he,norm_mul]; simp]
    exact (norm_sum_le _ _).trans_eq (by simp [show ∀ z, ‖w z‖ = 1 from hw])
  refine ⟨m,1-‖m‖^2,he,hw,hm,?_,variance_sum hw he,rfl,?_,?_⟩
  · simp [fluct,sum_sub_distrib,he]
  · nlinarith [norm_nonneg m]
  · nlinarith [sq_nonneg ‖m‖]

theorem cav_sub (q : Word d n → ℝ) (f g : Word d n → ℂ) :
    cav q (fun x => f x - g x) = cav q f - cav q g := by
  simp only [cav,mul_sub,sum_sub_distrib]

theorem cav_const (hq : DistinctLaw q) (c : ℂ) : cav q (fun _ => c) = c := by
  rw [cav,← sum_mul,← Complex.ofReal_sum,hq.total,Complex.ofReal_one,one_mul]

theorem norm_nat_sub {m : ℕ} (hm : m ≤ n) :
    ‖(n:ℂ)-m‖ = (n:ℝ)-m := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hm))]

theorem centered_product (c : Centered w μ V 2) (s : Finset (Fin d)) (x : Word d n) :
    ‖phaseProd w s x - μ^s.card‖ ≤ ∑ i ∈ s, ‖fluct w μ (x i)‖ := by
  induction s using Finset.induction_on with
  | empty => simp [phaseProd]
  | @insert i s hi ih =>
    rw [phaseProd,prod_insert hi,card_insert_of_notMem hi,pow_succ',sum_insert hi]
    change ‖w (x i)*phaseProd w s x - μ*μ^s.card‖ ≤ _
    rw [show w (x i)*phaseProd w s x - μ*μ^s.card =
        fluct w μ (x i)*phaseProd w s x + μ*(phaseProd w s x-μ^s.card) by
      unfold fluct; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,phaseProd_unit c.unit,mul_one]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) c.norm).trans ih)

variable (h : Rigid.Scale d n δ) (hq : DistinctLaw q) (c : Centered w μ V 2)

include h hq c

theorem shift_zero (a : Fin d) : cav q (fun x => fluct w μ (x a)) = 0 := by
  have hh := cav_slot hq h.dn (by have := h.lo; omega) a (fluct w μ)
  rw [c.sum_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast h.nat.ne')

theorem shift_sq (a : Fin d) : av q (fun x => ‖fluct w μ (x a)‖^2) = V := by
  apply mul_left_cancel₀ h.npos.ne'
  exact (av_slot hq h.dn (by have := h.lo; omega) a
    (fun z => ‖fluct w μ z‖^2)).trans c.sum_sq

theorem shift_prod (s : Finset (Fin d)) (a : Fin d) (ha : a ∉ s) (hs : s.card+1 < d) :
    ((n:ℝ)-s.card) * ‖cav q (fun x => fluct w μ (x a)*phaseProd w s x)‖ ≤
      (s.card:ℝ)^2*V := by
  let P (x : Word d n) := phaseProd w s x - μ^s.card
  have hp : ∀ x y, (∀ b ∈ s, x b = y b) → P x = P y := by
    intro x y he
    exact congrArg (· - μ^s.card) (prod_congr rfl fun b hb => congrArg w (he b hb))
  have hd := draw Complex.ofRealHom hq h.dn s a ha hs P hp (fluct w μ)
  change ((n:ℂ)-s.card) * cav q (fun x => P x*fluct w μ (x a)) =
    cav q (fun x => P x*((∑ z, fluct w μ z) - ∑ b ∈ s, fluct w μ (x b))) at hd
  have hc : cav q (fun x => P x*fluct w μ (x a)) =
      cav q (fun x => fluct w μ (x a)*phaseProd w s x) := by
    simp only [P,sub_mul,cav_sub,cav_mul,shift_zero h hq c,mul_zero,sub_zero]
    exact congrArg (cav q) (funext fun x => mul_comm _ _)
  rw [hc,c.sum_zero] at hd
  rw [← norm_nat_sub (show s.card ≤ n by have := h.dn; omega),← norm_mul,hd]
  apply (norm_cav_le hq _).trans
  calc
    _ ≤ av q (fun x => (s.card:ℝ)*∑ b ∈ s, ‖fluct w μ (x b)‖^2) := by
      apply av_mono hq
      intro x
      rw [zero_sub,norm_mul,norm_neg]
      refine le_trans ?_ (sum_sq_bound s fun b => ‖fluct w μ (x b)‖)
      rw [sq]
      exact mul_le_mul (centered_product c s x) (norm_sum_le _ _) (norm_nonneg _)
        (sum_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
      rw [av_mul,av_sum]
      simp only [shift_sq h hq c,sum_const,nsmul_eq_mul]
      ring

end

end SteinerMaxima.Rigid
