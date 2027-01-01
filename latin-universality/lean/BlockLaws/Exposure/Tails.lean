module

public import BlockLaws.Exposure.McDiarmid
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {β : Type} [Fintype β] {p : β → ℝ} {n : ℕ} {d H : ℝ}

/-- The next increment may use the past, but no later letter. -/
theorem subG_prefix (hp : IsLaw p) (g : Fin n → (Fin n → β) → ℝ)
    (hs : ∀ t a, t < a → ∀ X b, g t (Function.update X a b) = g t X)
    (hz : ∀ t X, avg p (fun b => g t (Function.update X t b)) = 0)
    (hd : ∀ t X, |g t X| ≤ d) (s : Finset (Fin n)) :
    SubG (iid p) (fun X => ∑ t ∈ s, g t X) (s.card * d^2) := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro r
    simp only [sum_empty, mul_zero, Real.exp_zero,card_empty,Nat.cast_zero,zero_mul,zero_div]
    exact (avg_const (iid_law (Fin n) hp) 1).le
  | insert a s hlt ih =>
    have hne : a ∉ s := fun ha => (lt_irrefl a) (hlt a ha)
    have h := subG_step hp a ih
      (fun X b => sum_congr rfl fun t ht => hs t a (hlt t ht) X b) (hz a) (hd a)
    simp only [sum_insert hne,card_insert_of_notMem hne,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    convert h using 1
    funext X
    exact add_comm _ _

def risk (H : ℝ) : ℝ := Real.exp (-(12*H^2))

theorem risk_pos (H : ℝ) : 0 < risk H := Real.exp_pos _

theorem uniform_tail (hp : IsLaw p) (hn : 0 < n) (hd : 0 < d) (hH : 1 ≤ H)
    {f : (Fin n → β) → ℝ} (hf : SubG (iid p) f (n * d^2)) :
    mass (iid p) (fun X => 8 * d * Real.sqrt n * H ≤ |f X|) ≤ 2 * risk H := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hH' : 0 < H := by linarith
  apply (subG_tail (iid_law (Fin n) hp) hf (by positivity)
    (show 0 < 8 * d * Real.sqrt n * H by positivity)).trans
  unfold risk
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  simp only [mul_pow,Real.sq_sqrt hn'.le]
  nlinarith [show 0 ≤ (n:ℝ) * d^2 * H^2 by positivity]

theorem uniform_mcdiarmid (hp : IsLaw p) (hn : 0 < n) (hd : 0 < d) (hH : 1 ≤ H)
    (f : (Fin n → β) → ℝ)
    (hb : ∀ a (X Y : Fin n → β), (∀ b, b ≠ a → X b = Y b) → |f X - f Y| ≤ d) :
    mass (iid p) (fun X => 8 * d * Real.sqrt n * H ≤ |f X - avg (iid p) f|) ≤
      2 * risk H := by
  have hs : Reads univ f := fun X Y h => congrArg f (funext fun a => h a (mem_univ a))
  have hu := subG_reads hp (fun _ => d) _ f hs hb
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact uniform_tail hp hn hd hH hu

theorem prefix_tail (hp : IsLaw p) (hn : 0 < n) (hd : 0 < d) (hH : 1 ≤ H)
    (g : Fin n → (Fin n → β) → ℝ)
    (hs : ∀ t a, t < a → ∀ X b, g t (Function.update X a b) = g t X)
    (hz : ∀ t X, avg p (fun b => g t (Function.update X t b)) = 0)
    (hb : ∀ t X, |g t X| ≤ d) :
    mass (iid p) (fun X => 8 * d * Real.sqrt n * H ≤ |∑ t, g t X|) ≤ 2 * risk H := by
  have hu := subG_prefix hp g hs hz hb univ
  rw [card_univ,Fintype.card_fin] at hu
  exact uniform_tail hp hn hd hH hu

end
end BlockLaws.Exposure
