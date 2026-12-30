module

public import RainbowMatchings.Local.Singles

@[expose] public section

/-! A colour and four vertices. There are two ways to mark the first pair. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

structure Four (a d u v : Fin n) : Prop where
  ad : a ≠ d
  au : a ≠ u
  av : a ≠ v
  du : d ≠ u
  dv : d ≠ v
  uv : u ≠ v

variable {a d u v : Fin n} {j : ℕ}

lemma Four.card (h : Four a d u v) : ({a,d,u,v} : VSet n).card = 4 := by
  simp [h.ad,h.au,h.av,h.du,h.dv,h.uv]

def pairs (s : Fin n) (χ : Coloring n) (c a d u v : Fin n) : ℝ :=
  t s χ a d c * t s χ u v c + t s χ a u c * t s χ d v c +
    t s χ a v c * t s χ d u c

def covs (s : Fin n) (χ : Coloring n) (a d u v : Fin n) : ℝ :=
  K s χ a d u v + K s χ a u d v + K s χ a v d u

lemma pair_abs (hn : 4 ≤ n) (h : Factorization s χ) (c a d u v : Fin n) :
    |t s χ a d c * t s χ u v c| ≤ 1 / (n:ℝ)^2 := by
  rw [abs_mul]
  exact (mul_le_mul (t_abs hn h _ _ _) (t_abs hn h _ _ _) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

lemma pairs_abs (hn : 4 ≤ n) (h : Factorization s χ) (c a d u v : Fin n) :
    |pairs s χ c a d u v| ≤ 3 / (n:ℝ)^2 := by
  unfold pairs
  have ha := pair_abs hn h c a d u v
  have hb := pair_abs hn h c a u d v
  have hc := pair_abs hn h c a v d u
  rw [abs_le] at ha hb hc ⊢
  simp only [div_eq_mul_inv] at ha hb hc ⊢
  constructor <;> linarith

lemma covs_abs (hn : 4 ≤ n) (h : Factorization s χ) (a d u v : Fin n) :
    |covs s χ a d u v| ≤ 3 / (n:ℝ)^2 := by
  unfold covs
  have ha := K_abs hn h a d u v
  have hb := K_abs hn h a u d v
  have hc := K_abs hn h a v d u
  rw [abs_le] at ha hb hc ⊢
  simp only [div_eq_mul_inv] at ha hb hc ⊢
  constructor <;> linarith

lemma four_internal_sum (h : Factorization s χ) (q : Four a d u v)
    (c : Fin n) (f : VSet n → ℝ) :
    (∑ x ∈ ({a,d,u,v} : VSet n), ∑ y ∈ ({a,d,u,v} : VSet n),
      t s χ x y c * -f ((({a,d,u,v} : VSet n).erase x).erase y)) =
    -2 * (t s χ a d c * f {u,v} + t s χ a u c * f {d,v} +
      t s χ a v c * f {d,u} + t s χ u v c * f {a,d} +
      t s χ d v c * f {a,u} + t s χ d u c * f {a,v}) := by
  simp [sum_insert,q.ad,q.au,q.av,q.du,q.dv,q.uv,q.ad.symm,q.au.symm,q.av.symm,
    q.du.symm,q.dv.symm,q.uv.symm,erase_insert_of_ne,t_swap h d a,t_swap h u a,
    t_swap h v a,t_swap h v u,t_swap h v d,t_swap h u d]
  ring

lemma four_internal_main (w : Work s χ j) (q : Four a d u v) (c : Fin n) :
    |(∑ x ∈ ({a,d,u,v} : VSet n), ∑ y ∈ ({a,d,u,v} : VSet n),
        t s χ x y c * -Y s χ j c ((({a,d,u,v} : VSet n).erase x).erase y)) +
       4 * pairs s χ c a d u v * back (b s χ) 1 j| ≤ 24000 * R n j 3 := by
  rw [four_internal_sum w.fac q c (Y s χ j c),pairs]
  have h₁ := t_R w a d c (Y_pair w q.uv c)
  have h₂ := t_R w a u c (Y_pair w q.dv c)
  have h₃ := t_R w a v c (Y_pair w q.du c)
  have h₄ := t_R w u v c (Y_pair w q.ad c)
  have h₅ := t_R w d v c (Y_pair w q.au c)
  have h₆ := t_R w d u c (Y_pair w q.av c)
  rw [abs_le] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  constructor <;> linarith

lemma X_two (w : Work s χ j) {S : VSet n} (hs : S.card = 2) :
    |X s χ j S| ≤ 200000 * R n j 2 := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hs
  exact X_pair w hxy

lemma Y_four (w : Work s χ j) (q : Four a d u v) (c : Fin n) :
    |Y s χ j c {a,d,u,v} + 2 * pairs s χ c a d u v * back (b s χ) 2 j| ≤
      250000000 * R n j 3 := by
  cases j with
  | zero =>
    simp only [Y_zero, back_zero, mul_zero, add_zero, abs_zero]
    exact mul_nonneg (by norm_num) (R_nonneg _ _ _)
  | succ j =>
    have he := colour_internal w.prev {a,d,u,v} c
      (fun x y => -Y s χ j c ((({a,d,u,v} : VSet n).erase x).erase y)) 2
      (show (0:ℝ) ≤ 2 by norm_num) (show (0:ℝ) ≤ 200000 by norm_num)
      (by
        intro T hT
        rw [q.card] at hT
        apply w.prev.Z
        all_goals rw [hT]; decide)
      (by
        intro T h₁ h₂
        rw [q.card] at h₁ h₂
        have hz := w.prev.Z c T 2 (by omega) (by unfold gx; split <;> omega)
          (by unfold gy; split <;> omega)
        exact hz.trans (by linarith [R_nonneg n j 2]))
      (by
        intro x y hxy hx hy
        have hcard := card_erase_both hx hy hxy
        rw [q.card] at hcard
        rw [Z, sub_neg_eq_add, sub_add_cancel]
        exact X_two w.prev (by omega))
    have hi := four_internal_main w.prev q c
    rw [q.card, Nat.cast_ofNat, R_step n j 3] at he
    rw [R_step n j 3] at hi
    rw [back_succ (b s χ) 1]
    rw [abs_le] at he hi ⊢
    constructor <;> linarith [R_nonneg n (j+1) 3]

end

end RainbowMatchings.Local
