module

public import ArrayPermanents.Capacity.Scaling

@[expose] public section

/-! Passing the finite capacity estimates to the level filter. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

variable {A : Finset (Bundle d n)} {K C : ℝ}

theorem finite_est {I : Type*} [Fintype I] {U : I → Bundle d n}
    (hu : ∀ a, Peak w ε (U a)) (hm : Fintype.card I ≤ 2*n)
    (hw : Polystochastic w) (hd : 3 ≤ d) (hn : 0 < n)
    (he : small ε) (hs : ∀ a c, a ≠ c → ∀ j, corr (U a) (U c) j ≤ 1/4)
    (hk : 0 ≤ K) (hb : ∀ a, (n:ℝ)*(1-‖form w (U a)‖) ≤ K) :
    (Fintype.card I:ℝ) ≤ capacity w * n + 1089*(1+K)^2 := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm' : (Fintype.card I:ℝ) ≤ 2*n := by exact_mod_cast hm
  let t := K/(n:ℝ)
  have ht : 0 ≤ t := div_nonneg hk hn'.le
  have hK : (n:ℝ)*t = K := mul_div_cancel₀ _ hn'.ne'
  have hx (a : I) : 1-t ≤ ‖form w (U a)‖ := by
    rw [sub_le_comm,show t = K/(n:ℝ) from rfl,le_div_iff₀ hn',mul_comm]
    exact hb a
  have hc (a c) (hac : a ≠ c) (i : Fin d) : corr (U a) (U c) i ≤ 7*t :=
    linear_est (hu a) (hu c) hw hn hd he (hs a c hac) ht (hx a) (hx c) i
  rw [capacity]
  split_ifs with h
  · subst d
    by_cases ht' : t ≤ 1
    · have hq := three_algebra (Nat.cast_nonneg _) hn'.le hm' ht ht' hw.density_nonneg
        (hw.density_le_one (by decide) hn) (three_rank hu hn ht' hx (by positivity) hc)
      rw [hK] at hq
      exact hq
    · have hl : (n:ℝ) ≤ K := by
        rw [← hK]
        exact le_mul_of_one_le_right hn'.le (le_of_not_ge ht')
      linarith only [hm',hl,hk,sq_nonneg K,mul_nonneg hw.density_nonneg hn'.le]
  · have hq := one_algebra (Nat.cast_nonneg _) hn'.le hm' ht
      (one_rank ⟨0,by omega⟩ (fun a => (hu a).on) hc)
    rw [hK] at hq
    rwa [one_mul]

theorem norm_lift_sum (hn : 0 < n) (u v : Bundle d n) (i : Fin d) :
    ‖∑ t, conj (lift u (i,t)) * lift v (i,t)‖ = (n:ℝ)*corr u v i := by
  rw [lift_inner hn,norm_mul,Complex.norm_natCast,corr]

theorem lift_inj (hn : 0 < n) : Function.Injective (lift (d:=d) (n:=n)) :=
  (show Function.LeftInverse lower lift from left_inv hn).injective

def select (w : Weights d n) (A : Finset (Bundle d n)) (K : ℝ) :=
  A.filter fun v => (n:ℝ)*(1-‖form w v‖) ≤ K

theorem selected (hd : 0 < d) (hn : 0 < n) (w : Weights d n) (A : Finset (Bundle d n)) (K : ℝ) :
    keep w (A.image lift) K = (select w A K).image lift := by
  ext a
  simp only [keep,select,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,hl⟩
    exact ⟨u,⟨hu,by rwa [level_lift hd hn] at hl⟩,rfl⟩
  · rintro ⟨u,⟨hu,hl⟩,rfl⟩
    exact ⟨⟨u,hu,rfl⟩,by rwa [level_lift hd hn]⟩

theorem Net.count (ha : Net w ε A) (hw : Polystochastic w) (hd : 3 ≤ d) (hn : 0 < n)
    (he : small ε) (hc : 1089 ≤ C) (hk : 0 ≤ K) :
    ((keep w (A.image lift) K).card : ℝ) ≤ capacity w * n + C*(1+K)^2 := by
  rw [selected (by omega) hn,card_image_of_injective _ (lift_inj hn)]
  let B := select w A K
  let U := fun a : B => a.val
  have hm (a : B) : U a ∈ A := (mem_filter.mp a.property).1
  have hp (a : B) := (ha.good _ (hm a)).peak (by omega) hn
  have hb : Fintype.card B ≤ 2*n := by
    rw [Fintype.card_coe]
    exact (card_filter_le _ _).trans (ha.size hw hn hd he)
  have hs (a c : B) (hne : a ≠ c) :=
    ha.apart _ (hm a) _ (hm c) (fun he' => hne (Subtype.ext he'))
  have hq := finite_est hp hb hw hd hn he hs hk (fun a => (mem_filter.mp a.property).2)
  rw [Fintype.card_coe] at hq
  exact hq.trans (add_le_add_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) _)

end Bundles

end

end ArrayPermanents
