module

public import SteinerMaxima.Rigid.Columns
public import PerfectCovers.Labels.Translation

@[expose] public section

/-! Decoding the common sum of labels on all but a small fraction of ordered blocks. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling SteinerMatchings.Signs
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]
  {s : H → Column n} {a : Fin n → G} {C : G}

def total (a : Fin n → G) (x : Word d n) := ∑ i, a (x i)

def changed (a : Fin n → G) (C : G) (x : Word d n) : ℝ :=
  if total a x ≠ C then 1 else 0

def scalar (a : Fin n → G) (χ : AddChar G ℂ) (z : ℂ) (x : Word d n) : ℝ :=
  ‖z * χ (total a x) - 1‖^2

theorem scalar_cost (h : Rigid.Scale d n δ) (he : IsDesign d E)
    {f : Column n} (hf : Sound d E (4*δ) f)
    (a : Fin n → G) (χ : AddChar G ℂ) (hc : Block f (fun x => χ (a x)) (34*(40000*δ))) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      (n:ℝ)*av (Laws.genuine d E) (scalar a χ z) ≤ 50000000*δ := by
  obtain ⟨z,hz,hclose⟩ := hc
  refine ⟨z^d,by rw [norm_pow,hz,one_pow],?_⟩
  let g : Column n := fun i => z * χ (a i)
  let r (i : Fin n) := ‖f i - g i‖^2
  have hg (i) : ‖g i‖ = 1 := by simp [g,norm_mul,hz]
  have hid (x : Word d n) : phaseProd g univ x = z^d * χ (total a x) := by
    simp only [phaseProd,g,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,total]
    rw [PerfectCovers.Groups.product_character χ (fun i => a (x i))]
  have hl (x : Word d n) : scalar a χ (z^d) x ≤
      2*((d:ℝ)*∑ i, r (x i) + ‖phaseProd f univ x-1‖^2) := by
    rw [scalar,← hid]
    refine (square_split _ (phaseProd f univ x) _).trans ?_
    rw [norm_sub_rev (phaseProd g _ _)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
    simpa only [phaseProd,r,card_univ,Fintype.card_fin] using
      unit_prod_sq univ (fun i => f (x i)) (fun i => g (x i))
        (fun _ => hf.1 _) (fun _ => hg _)
  have hv := mul_le_mul_of_nonneg_left (av_mono (h.law he) hl) h.npos.le
  let q := Laws.genuine d E
  have hr (i : Fin d) : (n:ℝ)*av q (fun x => r (x i)) = ∑ z, r z :=
    av_slot (h.law he) h.dn (by have := h.lo; omega) i r
  have hu : (n:ℝ)*av q (fun x => (d:ℝ)*∑ i, r (x i)) ≤
      16*(34*(40000*δ)) := by
    rw [av_mul,av_sum,mul_left_comm,mul_sum]
    simp only [hr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_assoc (d:ℝ),← sq]
    have hd : (d:ℝ) ≤ 4 := by exact_mod_cast h.hi
    have hk : (d:ℝ)^2 ≤ 16 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact mul_le_mul hk hclose (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  rw [av_mul,av_add] at hv
  have hb : (n:ℝ)*av q (fun x => ‖phaseProd f univ x-1‖^2) ≤ 4*δ := hf.2
  change _ ≤ (n:ℝ)*(2*(av q _ + av q _)) at hv
  linarith only [hv,hu,hb,h.pos]

theorem common_sum {q : Word d n → ℝ} (hq : DistinctLaw q) (a : Fin n → G)
    (hc : ∀ χ : AddChar G ℂ, ∃ z : ℂ, ‖z‖ = 1 ∧
      (n:ℝ)*av q (scalar a χ z) ≤ 50000000*δ) :
    ∃ C : G, (n:ℝ)*av q (changed a C) ≤ 100000000*δ := by
  choose z hz hh using hc
  obtain ⟨t,_,ht⟩ := exists_min_image univ (error z) univ_nonempty
  have he (x : Word d n) :
      2*(Fintype.card G:ℝ)*changed a t x ≤ 4*error z (total a x) := by
    simpa only [changed,mul_ite,mul_one,mul_zero] using
      control z hz (total a x) t (ht _ (mem_univ _))
  have hv := av_mono hq he
  rw [av_mul,av_mul] at hv
  have hu : (n:ℝ)*av q (fun x => error z (total a x)) ≤
      (Fintype.card G:ℝ)*(50000000*δ) := by
    unfold error
    rw [av_sum,mul_sum]
    refine (sum_le_sum (fun χ _ => hh χ)).trans_eq ?_
    rw [sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul]
  refine ⟨t,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card G:ℝ))
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n),hu]

end

end SteinerMaxima.Rigid
