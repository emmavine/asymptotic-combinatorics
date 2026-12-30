module

public import ArrayPermanents.Frames.Transfer

@[expose] public section

/-! Uniform rounding for all fine thresholds, including zero. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

open NearTransversals.Geometry (gap chord_eq)
variable {A : Finset (Bundle d n)} {C K : ℝ}

def lower (p : ArrayPermanents.Point d n) : Bundle d n :=
  fun i x => p (i,x)/(√(n:ℝ):ℂ)

theorem left_inv (hn : 0 < n) (u : Bundle d n) : lower (lift u) = u := by
  funext i t
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne' :
    (√(n:ℝ):ℂ) ≠ 0)

theorem right_inv (hn : 0 < n) (p : ArrayPermanents.Point d n) : lift (lower p) = p := by
  funext x
  exact mul_div_cancel₀ _ (by exact_mod_cast (sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne' :
    (√(n:ℝ):ℂ) ≠ 0)

theorem lower_unit (hn : 0 < n) {p : ArrayPermanents.Point d n} (hp : flat p) :
    unit (lower p) := by
  intro i
  simp only [energy,lower,norm_div,hp _,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),div_pow,one_pow,sq_sqrt (Nat.cast_nonneg _),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem norm_sq_lift (u v : Bundle d n) (i : Fin d) (c : ℂ) :
    (∑ t, ‖lift u (i,t) - c*lift v (i,t)‖^2) =
      (n:ℝ) * ‖writeVec (u i) - writeVec (c • v i)‖^2 := by
  rw [← map_sub,norm_write_sq,energy,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [lift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm c,← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sq_sqrt (Nat.cast_nonneg _)]

theorem round (ha : Cover w ε A) (h : Polystochastic w) (hn : 0 < n) (hd : 3 ≤ d)
    (hc : 1089 ≤ C) (hce : 1 ≤ C*ε) (hk : 0 ≤ K) (hk' : C*K ≤ n)
    (p : ArrayPermanents.Point d n) (hp : flat p) (hb : (n:ℝ)*(1-‖ArrayPermanents.eval w p‖) ≤ K) :
    ∃ a ∈ keep w (A.image lift) K, Rays (C*K) a p := by
  let z := lower p
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hc' : 0 < C := by linarith
  have ht : K/(n:ℝ) ≤ ε := by
    rw [div_le_iff₀ hn']
    apply (mul_le_mul_iff_right₀ hc').mp
    rw [← mul_assoc]
    exact hk'.trans (le_mul_of_one_le_left hn'.le hce)
  have he' : form w z = ArrayPermanents.eval w p := by
    unfold z
    rw [form_eq (by omega) hn,right_inv hn]
  have hz : High w (K/(n:ℝ)) z := by
    refine ⟨lower_unit hn hp,?_⟩
    rw [he',sub_le_comm,le_div_iff₀ hn',mul_comm]
    exact hb
  obtain ⟨u,hu,hu',hg⟩ := ha.refine h hn hd (by positivity) ht hz
  refine ⟨lift u,mem_filter.mpr ⟨mem_image_of_mem _ hu,?_⟩,?_⟩
  · rw [level_lift (by omega) hn]
    rw [he'] at hu'
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hu' _) hn'.le).trans hb
  · intro i
    obtain ⟨c,hc'',hdist⟩ := chord_eq ((ha.good _ hu).good.1 i) (hz.1 i)
    refine ⟨c,hc'',?_⟩
    have hh := pow_le_pow_left₀ (NearTransversals.Geometry.gap_nonneg _) (hg i) 2
    rw [corr,← hdist,mul_pow,sq_sqrt (by positivity)] at hh
    have hx := mul_le_mul_of_nonneg_left hh hn'.le
    rw [← norm_sq_lift,show lift z = p from right_inv hn p] at hx
    apply hx.trans
    rw [mul_left_comm,mul_div_cancel₀ _ hn'.ne']
    exact mul_le_mul_of_nonneg_right (by norm_num; exact hc) hk

end Bundles

end

end ArrayPermanents
