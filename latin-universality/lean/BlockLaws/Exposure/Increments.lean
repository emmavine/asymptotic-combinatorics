module

public import BlockLaws.Exposure.History

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {n j : ℕ} {q : Colour j → ℝ} {K H : ℝ} {M μ : Kernel n}

def cut (r x : ℝ) : ℝ := max (-r) (min r x)

theorem cut_bound {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |cut r x| ≤ r := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem cut_eq {r x : ℝ} (h : |x| ≤ r) : cut r x = x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [cut,min_eq_right hu,max_eq_right hl]

/-- Truncate the coefficients of the past before multiplying by the new
    centred letter. The diagonal is included in the same increment. -/
def increment (q : Colour j → ℝ) (a b : Fin j) (M : Kernel n) (r : ℝ)
    (t : Fin n) (Y : Paint n j) : ℝ :=
  M t t * (dev q (Y t) a * dev q (Y t) b - cov q a b) +
    dev q (Y t) a * cut r (history q b (M t) t Y) +
    dev q (Y t) b * cut r (history q a (fun y => M y t) t Y)

theorem increment_stable (q : Colour j → ℝ) (a b : Fin j) (M : Kernel n) (r : ℝ)
    (t x : Fin n) (h : t < x) (Y : Paint n j) (c : Colour j) :
    increment q a b M r t (Function.update Y x c) = increment q a b M r t Y := by
  simp only [increment,Function.update_of_ne (ne_of_lt h),history_stable _ _ _ _ _ h.le]

theorem increment_centered (hq : IsLaw q) (a b : Fin j) (M : Kernel n) (r : ℝ)
    (t : Fin n) (Y : Paint n j) :
    avg q (fun c => increment q a b M r t (Function.update Y t c)) = 0 := by
  simp only [increment,Function.update_self,history_stable _ _ _ _ _ le_rfl]
  rw [avg_add,avg_add,mul_avg,avg_sub,avg_dev_pair hq,avg_const hq,avg_mul,avg_mul,
    avg_dev hq,avg_dev hq]
  ring

theorem increment_bound (hq : IsLaw q) (hK : 0 < K) (hH : 1 ≤ H)
    (a b : Fin j) (h : Controlled M μ K H) (t : Fin n) (Y : Paint n j) :
    |increment q a b M (cap n K H) t Y| ≤ 2048 * (n:ℝ) * K * H^2 := by
  have hc := cap_nonneg n hK H
  have term (a : Fin j) (x : ℝ) :
      |dev q (Y t) a * cut (cap n K H) x| ≤ cap n K H := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (dev_bound hq _ _)).trans (cut_bound hc x)
  have he : |dev q (Y t) a * dev q (Y t) b - cov q a b| ≤ 2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hm := (mul_le_of_le_one_left (abs_nonneg (dev q (Y t) b))
      (dev_bound hq (Y t) a)).trans (dev_bound hq (Y t) b)
    linarith [cov_bound hq a b]
  have hd : |M t t * (dev q (Y t) a * dev q (Y t) b - cov q a b)| ≤ (n:ℝ)*K*2 := by
    rw [abs_mul]
    exact mul_le_mul (h.diag t) he (abs_nonneg _) (by positivity)
  unfold increment
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hd (term a _))) (term b _)).trans ?_)
  unfold cap
  have hlo : (n:ℝ)*K ≤ (n:ℝ)*K*H^2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH)
  linarith [show 0 ≤ (n:ℝ)*K by positivity]

theorem increment_tail (hn : 0 < n) (hq : IsLaw q) (hK : 0 < K) (hH : 1 ≤ H)
    (a b : Fin j) (h : Controlled M μ K H) :
    mass (iid q) (fun Y => 16384 * (n:ℝ)*K*Real.sqrt n*H^3 ≤
      |∑ t, increment q a b M (cap n K H) t Y|) ≤ 2 * risk H := by
  have hH' : 0 < H := by linarith
  have he := prefix_tail hq hn (show 0 < 2048 * (n:ℝ)*K*H^2 by positivity) hH
    (increment q a b M (cap n K H)) (increment_stable _ _ _ _ _)
    (increment_centered hq _ _ _ _) (increment_bound hq hK hH a b h)
  rw [show 8 * (2048 * (n:ℝ)*K*H^2)*Real.sqrt n*H =
    16384*(n:ℝ)*K*Real.sqrt n*H^3 by ring] at he
  exact he

end
end BlockLaws.Exposure
