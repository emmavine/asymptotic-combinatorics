module

public import BlockLaws.Exposure.KernelTail

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {n j : ℕ} {q : Colour j → ℝ} {K H : ℝ} {M μ : Kernel n}

def earlier (t : Fin n) : Finset (Fin n) := univ.filter (· < t)

theorem mem_earlier {t y : Fin n} : y ∈ earlier t ↔ y < t := by simp [earlier]

def history (q : Colour j → ℝ) (a : Fin j) (c : Fin n → ℝ)
    (t : Fin n) (Y : Paint n j) : ℝ :=
  ∑ y ∈ earlier t, c y * dev q (Y y) a

theorem history_stable (q : Colour j → ℝ) (a : Fin j) (c : Fin n → ℝ)
    (t x : Fin n) (hx : t ≤ x) (Y : Paint n j) (b : Colour j) :
    history q a c t (Function.update Y x b) = history q a c t Y := by
  apply sum_congr rfl
  intro y hy
  rw [Function.update_of_ne (ne_of_lt ((mem_earlier.mp hy).trans_le hx))]

theorem history_zero (hq : IsLaw q) (a : Fin j) (c : Fin n → ℝ) (t : Fin n) :
    avg (iid q) (history q a c t) = 0 := by
  unfold history
  simp only [avg_sum,mul_avg,avg_dev_coord hq,mul_zero,sum_const_zero]

theorem history_change (hq : IsLaw q) (a : Fin j) (c : Fin n → ℝ) (t : Fin n)
    {r : ℝ} (hc : ∀ y, |c y| ≤ r) (x : Fin n) (Y T : Paint n j)
    (h : ∀ y, y ≠ x → Y y = T y) :
    |history q a c t Y - history q a c t T| ≤ 2*r := by
  have hr := (abs_nonneg _).trans (hc x)
  by_cases hx : x ∈ earlier t
  · unfold history
    rw [← sum_sub_distrib,sum_eq_single_of_mem x hx]
    · rw [← mul_sub,abs_mul,mul_comm 2]
      exact mul_le_mul (hc x) (dev_change hq _ _ _) (abs_nonneg _) hr
    · intro y _ hy
      rw [h y hy,sub_self]
  · have he : history q a c t Y = history q a c t T := by
      apply sum_congr rfl
      intro y hy
      rw [h y (fun e => hx (e ▸ hy))]
    rw [he,sub_self,abs_zero]
    positivity

theorem history_abs (hq : IsLaw q) (a : Fin j) (c : Fin n → ℝ)
    (t : Fin n) (Y : Paint n j) :
    |history q a c t Y| ≤ ∑ y, |c y| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (earlier t))
    (f := fun y => |c y|) (fun _ _ _ => abs_nonneg _))
  apply sum_le_sum
  intro y _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (dev_bound hq _ _)

def cap (n : ℕ) (K H : ℝ) := 513 * (n:ℝ) * K * H^2

theorem cap_nonneg (n : ℕ) (hK : 0 < K) (H : ℝ) : 0 ≤ cap n K H := by unfold cap; positivity

theorem history_tail (hn : 0 < n) (hq : IsLaw q) (hK : 0 < K) (hH : 1 ≤ H)
    (a : Fin j) (c m : Fin n → ℝ) (t : Fin n)
    (hm : ∑ y, |m y| ≤ (n:ℝ)*K)
    (hc : ∀ y, |c y - m y| ≤ 32*K*Real.sqrt n*H) :
    mass (iid q) (fun Y => cap n K H < |history q a c t Y|) ≤ 2 * risk H := by
  have hH' : 0 < H := by linarith
  let c' := fun y => c y - m y
  have h := uniform_mcdiarmid hq hn (show 0 < 2*(32*K*Real.sqrt n*H) by positivity) hH
    (history q a c' t) (history_change hq a c' t hc)
  have he : 8*(2*(32*K*Real.sqrt n*H))*Real.sqrt n*H = 512*(n:ℝ)*K*H^2 := by
    calc
      _ = 512*K*(Real.sqrt n)^2*H^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  rw [history_zero hq,he] at h
  simp only [sub_zero] at h
  refine le_trans (mass_mono (iid_law (Fin n) hq) ?_) h
  intro Y hy
  have heq : history q a c t Y = history q a c' t Y + history q a m t Y := by
    unfold history
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    dsimp [c']
    ring
  have hb := (history_abs hq a m t Y).trans hm
  have hlo : (n:ℝ)*K ≤ (n:ℝ)*K*H^2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH)
  change 512*(n:ℝ)*K*H^2 ≤ |history q a c' t Y|
  change cap n K H < |history q a c t Y| at hy
  unfold cap at hy
  rw [heq] at hy
  linarith [abs_add_le (history q a c' t Y) (history q a m t Y)]

def SafePast (q : Colour j → ℝ) (a b : Fin j) (M : Kernel n)
    (K H : ℝ) (Y : Paint n j) : Prop :=
  ∀ t, |history q b (M t) t Y| ≤ cap n K H ∧
       |history q a (fun y => M y t) t Y| ≤ cap n K H

theorem past_tail (hn : 0 < n) (hq : IsLaw q) (hK : 0 < K) (hH : 1 ≤ H)
    (a b : Fin j) (h : Controlled M μ K H) :
    mass (iid q) (fun Y => ¬ SafePast q a b M K H Y) ≤ (n:ℝ) * (4 * risk H) := by
  let fail (t : Fin n) (Y : Paint n j) :=
    cap n K H < |history q b (M t) t Y| ∨
    cap n K H < |history q a (fun y => M y t) t Y|
  conv_rhs => rw [← Fintype.card_fin n]
  apply mass_cover_uniform (iid_law (Fin n) hq) fail
  · intro Y hy
    obtain ⟨t,ht⟩ := not_forall.mp hy
    refine ⟨t,?_⟩
    unfold fail
    by_contra! hh
    exact ht hh
  · intro t
    rw [show 4 * risk H = 2 * risk H + 2 * risk H by ring]
    refine le_trans (mass_cover (iid_law (Fin n) hq) ?_) (add_le_add
      (history_tail hn hq hK hH b (M t) (μ t) t (h.rows t) (h.osc t))
      (history_tail hn hq hK hH a (fun y => M y t) (fun y => μ y t) t (h.cols t)
        (fun y => h.osc y t)))
    exact fun _ hh => hh

end
end BlockLaws.Exposure
