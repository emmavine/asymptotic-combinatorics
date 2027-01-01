module

public import ArrayPermanents.Capacity.Count

@[expose] public section

/-! A common stationary family in every dimension and at every precision. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

variable {A : Finset (Bundle d n)} {K C : ℝ}

theorem Net.fine (ha : Net w ε A) (hw : Polystochastic w) (hd : 3 ≤ d) (hn : 0 < n)
    (he : small ε) (hk : 0 ≤ K) (hu : u ∈ select w A K) (hv : v ∈ select w A K) (hx : u ≠ v)
    (i : Fin d) : (n:ℝ)*corr u v i ≤ 7*K := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_filter.mp hv
  have ht := linear_est ((ha.good _ hu₁).peak (by omega) hn)
    ((ha.good _ hv₁).peak (by omega) hn) hw hn hd he (ha.apart _ hu₁ _ hv₁ hx)
    (by positivity : 0 ≤ K/(n:ℝ)) (by rw [sub_le_comm,le_div_iff₀ hp,mul_comm]; exact hu₂)
    (by rw [sub_le_comm,le_div_iff₀ hp,mul_comm]; exact hv₂) i
  exact (mul_le_mul_of_nonneg_left ht hp.le).trans_eq (by
    rw [mul_left_comm,mul_div_cancel₀ _ hp.ne'])

theorem Cover.family (ha : Cover w ε A) (hw : Polystochastic w) (hd : 3 ≤ d) (hn : 0 < n)
    (he : small ε) (hc : 1089 ≤ C) (hce : 1 ≤ C*ε) : Family w C (A.image lift) where
  bound := by linarith
  center := mem_image.mpr ⟨_,ha.center,origin_lift d hn⟩
  frame a hm := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact (ha.good _ hu).frame hw hn hd he
  mass a hm := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact (ha.good _ hu).good.1.mass hw hd hn
  centered a hm hx i := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    have hh : origin d n ≠ u := fun h' => hx ((congrArg lift h').symm.trans (origin_lift d hn))
    rw [lift_sum hn,centered ((ha.good _ hu).peak (by omega) hn) hw hn hd he
      (ha.apart _ ha.center _ hu hh),mul_zero]
  card := card_image_le.trans (ha.size hw hn hd he)
  apart a h₁ b h₂ hx i := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h₂
    rw [norm_lift_sum hn]
    exact (mul_le_mul_of_nonneg_left
      (ha.apart _ hu _ hv (fun he' => hx (congrArg lift he')) i)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  close K hk a h₁ b h₂ hx i := by
    rw [selected (by omega) hn] at h₁ h₂
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h₂
    rw [norm_lift_sum hn]
    exact (ha.fine hw hd hn he hk hu hv (fun he' => hx (congrArg lift he')) i).trans
      (mul_le_mul_of_nonneg_right (by linarith) hk)
  count _ hk := ha.count hw hd hn he hc hk
  round _ hk hk' := round ha hw hn hd hc hce hk hk'

end Bundles

end

end ArrayPermanents
