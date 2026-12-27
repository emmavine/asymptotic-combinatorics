module

public import Schedules.Martingale

/-!
# Large values of a martingale

For a finite martingale `M` with sum of conditional variances `A` and any `V > 0`, the second moment of the large values of `M` is at most
`4 (16 V² + 3 ∑ E ξ⁴) / ℓ² + 8 E |A - V|` (`large_values`). Proof: stop the increments when `A` exceeds `2 V`. For the stopped martingale `N`,
with sum of variances `B ≤ 2 V`, the potential `N⁴ + 8 N² (2 V - B) + 4 (2 V - B)²` grows by at most `3 E ξ⁴` at each step; the rest has
second moment at most `2 E |A - V|`.
-/

@[expose] public section

namespace HamRows.Unif

open Finset Schedules
open scoped Classical

noncomputable section

variable {α : Type} [Fintype α] (K : Kern α) (ξ : List α → α → ℝ) (V : ℝ)

/-- Conditional variance. -/
def sig (h : List α) : ℝ := K.mean (fun a => ξ h a ^ 2) h

def four (h : List α) : ℝ := K.mean (fun a => ξ h a ^ 4) h

/-- Sum of the conditional variances. -/
def Asum (h : List α) : ℝ := pathSum (fun h _ => sig K ξ h) h

/-- The sum of the variances, with the next one, is at most `2 V`. -/
def go (h : List α) : ℝ := if Asum K ξ h + sig K ξ h ≤ 2 * V then 1 else 0

def Nst (h : List α) : ℝ := pathSum (fun h a => go K ξ V h * ξ h a) h
def Bst (h : List α) : ℝ := pathSum (fun h _ => go K ξ V h * sig K ξ h) h
def Rst (h : List α) : ℝ := pathSum (fun h a => (1 - go K ξ V h) * ξ h a) h

theorem sig_nonneg (h : List α) : 0 ≤ sig K ξ h := Kern.mean_nonneg K (fun _ => sq_nonneg _) h
theorem four_nonneg (h : List α) : 0 ≤ four K ξ h := Kern.mean_nonneg K (fun _ => by positivity) h

theorem go_cases (h : List α) : (go K ξ V h = 1 ∧ Asum K ξ h + sig K ξ h ≤ 2 * V) ∨ (go K ξ V h = 0 ∧ 2 * V < Asum K ξ h + sig K ξ h) := by
  unfold go
  split_ifs with q
  · exact .inl ⟨rfl, q⟩
  · exact .inr ⟨rfl, not_le.1 q⟩

theorem Asum_snoc (h : List α) (a : α) : Asum K ξ (h ++ [a]) = Asum K ξ h + sig K ξ h := pathSum_append _ _ _
theorem Nst_snoc (h : List α) (a : α) : Nst K ξ V (h ++ [a]) = Nst K ξ V h + go K ξ V h * ξ h a := pathSum_append _ _ _
theorem Bst_snoc (h : List α) (a : α) : Bst K ξ V (h ++ [a]) = Bst K ξ V h + go K ξ V h * sig K ξ h := pathSum_append _ _ _

theorem Asum_nonneg (h : List α) : 0 ≤ Asum K ξ h := by
  induction h using List.reverseRecOn with
  | nil => simp [Asum]
  | append_singleton h a ih => rw [Asum_snoc]; have := sig_nonneg K ξ h; linarith

variable {V} in
theorem Bst_le (hV : 0 < V) (h : List α) : Bst K ξ V h ≤ Asum K ξ h ∧ Bst K ξ V h ≤ 2 * V := by
  induction h using List.reverseRecOn with
  | nil => simp [Asum, Bst]; positivity
  | append_singleton h a ih =>
    rw [Asum_snoc, Bst_snoc]
    have := sig_nonneg K ξ h
    rcases go_cases K ξ V h with ⟨q, r⟩ | ⟨q, -⟩ <;> rw [q] <;> constructor <;> linarith [ih.1, ih.2]

/-- The part of the variances after the stopping is at most `2 |A - V|`. -/
theorem rest_le (hV : 0 < V) (h : List α) : (Asum K ξ h - Bst K ξ V h = 0 ∨ 2 * V < Asum K ξ h) ∧
    Asum K ξ h - Bst K ξ V h ≤ 2 * |Asum K ξ h - V| := by
  have key : Asum K ξ h - Bst K ξ V h = 0 ∨ 2 * V < Asum K ξ h := by
    induction h using List.reverseRecOn with
    | nil => simp [Asum, Bst]
    | append_singleton h a ih =>
      rw [Asum_snoc, Bst_snoc]
      have := sig_nonneg K ξ h
      rcases go_cases K ξ V h with ⟨q, r⟩ | ⟨q, r⟩
      · rw [q]
        rcases ih with ih | ih
        · left; linarith
        · right; linarith
      · right; exact r
  refine ⟨key, ?_⟩
  rcases key with q | q
  · rw [q]; positivity
  · have b0 : 0 ≤ Bst K ξ V h := by
      clear q
      induction h using List.reverseRecOn with
      | nil => simp [Bst]
      | append_singleton h a ih =>
        rw [Bst_snoc]
        have := sig_nonneg K ξ h
        rcases go_cases K ξ V h with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] <;> linarith
    rw [abs_of_nonneg (by linarith)]; linarith

/-! ## The potential -/

def Pot (h : List α) : ℝ :=
  Nst K ξ V h ^ 4 + 8 * Nst K ξ V h ^ 2 * (2 * V - Bst K ξ V h) + 4 * (2 * V - Bst K ξ V h) ^ 2

theorem pow_four_le (N x : ℝ) : (N + x) ^ 4 ≤ N ^ 4 + (4 * N ^ 3 * x + (8 * N ^ 2 * x ^ 2 + 3 * x ^ 4)) := by
  nlinarith [sq_nonneg (x * (N - x))]

theorem Pot_step {h : List α} (h0 : K.mean (ξ h) h = 0) : K.mean (fun a => Pot K ξ V (h ++ [a])) h ≤ Pot K ξ V h + 3 * four K ξ h := by
  have s0 := sig_nonneg K ξ h
  have f0 := four_nonneg K ξ h
  unfold Pot
  simp only [Nst_snoc, Bst_snoc]
  set N := Nst K ξ V h
  set B := Bst K ξ V h
  rcases go_cases K ξ V h with ⟨q, -⟩ | ⟨q, -⟩
  · simp only [q, one_mul]
    set s := sig K ξ h with hs
    have pt : ∀ a, (N + ξ h a) ^ 4 + 8 * (N + ξ h a) ^ 2 * (2 * V - (B + s)) + 4 * (2 * V - (B + s)) ^ 2 ≤
        (N ^ 4 + 8 * N ^ 2 * (2 * V - (B + s)) + 4 * (2 * V - (B + s)) ^ 2) +
          ((4 * N ^ 3 + 16 * N * (2 * V - (B + s))) * ξ h a + ((8 * N ^ 2 + 8 * (2 * V - (B + s))) * ξ h a ^ 2 + 3 * ξ h a ^ 4)) := fun a => by
      have := pow_four_le N (ξ h a); linarith
    refine (K.mean_mono fun a _ => pt a).trans ?_
    rw [K.mean_add, K.mean_const, K.mean_add, K.mean_mul, K.mean_add, K.mean_mul, K.mean_mul]
    rw [show K.mean (fun a => ξ h a) h = 0 from h0, show K.mean (fun a => ξ h a ^ 2) h = s from rfl,
      show K.mean (fun a => ξ h a ^ 4) h = four K ξ h from rfl]
    nlinarith [sq_nonneg s]
  · simp only [q, zero_mul, add_zero]
    rw [K.mean_const]; linarith

theorem E_Pot {T : ℕ} (h0 : ∀ h : List α, h.length < T → K.mean (ξ h) h = 0) :
    K.E T (Pot K ξ V) [] ≤ 16 * V ^ 2 + 3 * ∑ s ∈ range T, K.E s (four K ξ) [] := by
  suffices S : ∀ j ≤ T, K.E j (Pot K ξ V) [] ≤ 16 * V ^ 2 + 3 * ∑ s ∈ range j, K.E s (four K ξ) [] from S T le_rfl
  intro j
  induction j with
  | zero => intro _; simp [Kern.E, Pot, Nst, Bst]; ring_nf; rfl
  | succ j ih =>
    intro hj
    rw [K.E_succ_real, sum_range_succ]
    refine (K.E_mono (g := fun h => Pot K ξ V h + 3 * four K ξ h) fun h hl => Pot_step K ξ V (h0 h (by simp at hl; omega))).trans ?_
    rw [K.E_add, K.E_mul]
    have := ih (by omega)
    linarith

/-! ## Large values -/

theorem split_sq {M N R l : ℝ} (hl : 0 < l) (e : M = N + R) : (if 2 * l < |M| then M ^ 2 else 0) ≤ 4 * N ^ 4 / l ^ 2 + 4 * R ^ 2 := by
  split_ifs with q
  · have t : |M| ≤ |N| + |R| := by rw [e]; exact abs_add_le _ _
    rcases le_total |R| |N| with c | c
    · have n1 : l ≤ |N| := by linarith
      have n2 : M ^ 2 ≤ 4 * N ^ 2 := by
        rw [← sq_abs M, ← sq_abs N]
        nlinarith [abs_nonneg M, abs_nonneg N]
      have n3 : l ^ 2 ≤ N ^ 2 := by rw [← sq_abs N]; exact pow_le_pow_left₀ hl.le n1 2
      have n4 : N ^ 2 ≤ N ^ 4 / l ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        calc N ^ 2 * l ^ 2 ≤ N ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_left n3 (sq_nonneg _)
          _ = N ^ 4 := by ring
      have : 4 * N ^ 4 / l ^ 2 = 4 * (N ^ 4 / l ^ 2) := by ring
      rw [this]; nlinarith [sq_nonneg R]
    · have n2 : M ^ 2 ≤ 4 * R ^ 2 := by
        rw [← sq_abs M, ← sq_abs R]
        nlinarith [abs_nonneg M, abs_nonneg R]
      have : 0 ≤ 4 * N ^ 4 / l ^ 2 := by positivity
      linarith
  · positivity

theorem large_values {T : ℕ} (h0 : ∀ h : List α, h.length < T → K.mean (ξ h) h = 0) (hV : 0 < V) {l : ℝ} (hl : 0 < l) :
    K.E T (fun h => if 2 * l < |pathSum ξ h| then pathSum ξ h ^ 2 else 0) [] ≤
      4 * (16 * V ^ 2 + 3 * ∑ s ∈ range T, K.E s (four K ξ) []) / l ^ 2 + 8 * K.E T (fun h => |Asum K ξ h - V|) [] := by
  have dec : ∀ h : List α, pathSum ξ h = Nst K ξ V h + Rst K ξ V h := by
    intro h
    induction h using List.reverseRecOn with
    | nil => simp [Nst, Rst]
    | append_singleton h a ih =>
      rw [pathSum_append, Nst_snoc, show Rst K ξ V (h ++ [a]) = Rst K ξ V h + (1 - go K ξ V h) * ξ h a from pathSum_append _ _ _, ih]; ring
  have pt : ∀ h : List α, (if 2 * l < |pathSum ξ h| then pathSum ξ h ^ 2 else 0) ≤ 4 / l ^ 2 * Pot K ξ V h + 4 * Rst K ξ V h ^ 2 := by
    intro h
    refine (split_sq hl (dec h)).trans (add_le_add ?_ le_rfl)
    have b := (Bst_le K ξ hV h).2
    have : Nst K ξ V h ^ 4 ≤ Pot K ξ V h := by
      unfold Pot
      have : 0 ≤ 8 * Nst K ξ V h ^ 2 * (2 * V - Bst K ξ V h) := mul_nonneg (by positivity) (by linarith)
      nlinarith [sq_nonneg (2 * V - Bst K ξ V h)]
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 / l ^ 2)
    refine le_trans (le_of_eq ?_) this
    ring
  refine (K.E_mono fun h _ => pt h).trans ?_
  rw [K.E_add, K.E_mul, K.E_mul]
  have e1 := mul_le_mul_of_nonneg_left (E_Pot K ξ V h0) (by positivity : 0 ≤ 4 / l ^ 2)
  have e2 : K.E T (fun h => Rst K ξ V h ^ 2) [] ≤ 2 * K.E T (fun h => |Asum K ξ h - V|) [] := by
    have z : ∀ h : List α, h.length < T → K.mean (fun a => (1 - go K ξ V h) * ξ h a) h = 0 := fun h hl' => by
      rw [K.mean_mul, show K.mean (fun a => ξ h a) h = 0 from h0 h hl', mul_zero]
    have e : (fun h => Rst K ξ V h ^ 2) = fun h => pathSum (fun h a => (1 - go K ξ V h) * ξ h a) h ^ 2 := rfl
    rw [e, Kern.E_pathSum_sq K T _ z]
    have one : ∀ h : List α, K.mean (fun a => ((1 - go K ξ V h) * ξ h a) ^ 2) h = sig K ξ h - go K ξ V h * sig K ξ h := by
      intro h
      have : (fun a => ((1 - go K ξ V h) * ξ h a) ^ 2) = fun a => (1 - go K ξ V h) ^ 2 * ξ h a ^ 2 := funext fun a => by ring
      rw [this, K.mean_mul]
      change (1 - go K ξ V h) ^ 2 * sig K ξ h = _
      rcases go_cases K ξ V h with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] <;> ring
    simp only [one]
    have s : ∑ s ∈ range T, K.E s (fun h => sig K ξ h - go K ξ V h * sig K ξ h) [] = K.E T (fun h => Asum K ξ h - Bst K ξ V h) [] := by
      have p1 := Kern.E_pathSum K T (fun h _ => sig K ξ h)
      have p2 := Kern.E_pathSum K T (fun h _ => go K ξ V h * sig K ξ h)
      simp only [K.mean_const] at p1 p2
      rw [K.E_sub]
      change _ = K.E T (pathSum fun h _ => sig K ξ h) [] - K.E T (pathSum fun h _ => go K ξ V h * sig K ξ h) []
      rw [p1, p2, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => K.E_sub _ _ _ _
    rw [s, ← K.E_mul]
    exact K.E_mono fun h _ => (rest_le K ξ V hV h).2
  refine (add_le_add e1 (mul_le_mul_of_nonneg_left e2 (by norm_num : (0 : ℝ) ≤ 4))).trans (le_of_eq ?_)
  ring

end

end HamRows.Unif
