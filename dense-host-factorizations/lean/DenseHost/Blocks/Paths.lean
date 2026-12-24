module

public import DenseHost.Blocks.Plan
public import DenseHost.OpNorm

@[expose] public section

/-!
# Simplicity, part 1: path counts in the graph of potential links

A matching `ω` of the places which preserves the cells. `P3` and `P4` count alternating paths with two and three edges
of `ω`; they are estimated by the norm of `A - pJ` and the degrees alone.
-/

namespace DenseHost.Blocks

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {N k : ℕ} {κ : Type} {G : SimpleGraph (Fin N)} {lab : Pl N k → κ}

/-- The indicator of the potential links. -/
def Kl (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (a b : Pl N k) : ℝ := if LK G lab a b then 1 else 0

/-- The degree of a place. -/
def dl (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (a : Pl N k) : ℝ := ∑ b, Kl G lab a b

lemma LK_symm {a b : Pl N k} (h : LK G lab a b) : LK G lab b a := ⟨h.1.symm, h.2.symm⟩

lemma Kl_symm (a b : Pl N k) : Kl G lab a b = Kl G lab b a := by
  unfold Kl
  by_cases h : LK G lab a b
  · rw [if_pos h, if_pos (LK_symm h)]
  · rw [if_neg h, if_neg fun h' => h (LK_symm h')]

lemma Kl_nonneg (a b : Pl N k) : 0 ≤ Kl G lab a b := by unfold Kl; split <;> norm_num

lemma Kl_sq (a b : Pl N k) : Kl G lab a b ^ 2 = Kl G lab a b := by unfold Kl; split <;> norm_num

lemma Kl_ne_zero {a b : Pl N k} (h : Kl G lab a b ≠ 0) : LK G lab a b := by
  unfold Kl at h
  by_contra hn
  exact h (if_neg hn)

lemma dl_nonneg (a : Pl N k) : 0 ≤ dl G lab a := sum_nonneg fun b _ => Kl_nonneg _ _

lemma dl_eq (a : Pl N k) : dl G lab a = dg' G lab a := by
  unfold dl dg' Kl
  rw [sum_boole]

lemma sum_Kl_left (b : Pl N k) : ∑ a, Kl G lab a b = dl G lab b :=
  sum_congr rfl fun a _ => Kl_symm a b

/-- The bilinear bound on the cells. -/
def Bil (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (p Δ : ℝ) : Prop :=
  ∀ (c : κ) (f h : Pl N k → ℝ), (∀ a, lab a ≠ c → f a = 0) → (∀ a, lab a ≠ c → h a = 0) →
    |(∑ s, ∑ t, f s * Kl G lab s t * h t) - p * (∑ s, f s) * (∑ t, h t)| ≤
      Δ * Real.sqrt (∑ s, f s ^ 2) * Real.sqrt (∑ t, h t ^ 2)

/-- Alternating paths with two edges of `ω`. -/
def P3 (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (ω : Perm (Pl N k)) (a b : Pl N k) : ℝ :=
  ∑ w1, ∑ w2, Kl G lab a w1 * Kl G lab (ω w1) w2 * Kl G lab (ω w2) b

/-- Alternating paths with three edges of `ω`. -/
def P4 (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (ω : Perm (Pl N k)) (a b : Pl N k) : ℝ :=
  ∑ u1, ∑ u2, ∑ u3, Kl G lab a u1 * Kl G lab (ω u1) u2 * Kl G lab (ω u2) u3 * Kl G lab (ω u3) b

section Bounds

variable {p Δ D D' : ℝ} {ω : Perm (Pl N k)} (hB : Bil G lab p Δ) (hinv : ∀ a, ω (ω a) = a)
  (hlab : ∀ a, lab (ω a) = lab a) {c : κ} {a b : Pl N k} (ha : lab a = c) (hb : lab b = c)
  (hp : 0 ≤ p) (hΔ : 0 ≤ Δ)
  (hdeg : ∀ z, lab z = c → D' ≤ dl G lab z ∧ dl G lab z ≤ D) (hD' : 0 ≤ D')

include hinv in
lemma sum_inv (f : Pl N k → ℝ) : ∑ s, f (ω s) = ∑ s, f s :=
  Equiv.sum_comp ω f

include hlab ha in
lemma left_supp (s : Pl N k) (h : lab s ≠ c) : Kl G lab a (ω s) = 0 := by
  by_contra hn
  exact h (by rw [← hlab s, ← (Kl_ne_zero hn).1, ha])

include hlab hb in
lemma right_supp (s : Pl N k) (h : lab s ≠ c) : Kl G lab (ω s) b = 0 := by
  by_contra hn
  exact h (by rw [← hlab s, (Kl_ne_zero hn).1, hb])

include hB hinv hlab ha hb hp hΔ hdeg hD' in
lemma P3_bounds : p * D' ^ 2 - Δ * D ≤ P3 G lab ω a b ∧ P3 G lab ω a b ≤ p * D ^ 2 + Δ * D := by
  set f : Pl N k → ℝ := fun s => Kl G lab a (ω s) with hf
  set h : Pl N k → ℝ := fun t => Kl G lab (ω t) b with hh
  have e : P3 G lab ω a b = ∑ s, ∑ t, f s * Kl G lab s t * h t := by
    unfold P3
    rw [← sum_inv hinv (fun w1 => ∑ w2, Kl G lab a w1 * Kl G lab (ω w1) w2 * Kl G lab (ω w2) b)]
    simp only [hinv, hf, hh]
  have sf : ∑ s, f s = dl G lab a := sum_inv hinv (fun s => Kl G lab a s)
  have sh : ∑ s, h s = dl G lab b := by
    rw [sum_inv hinv (fun s => Kl G lab s b), sum_Kl_left]
  have sf2 : ∑ s, f s ^ 2 = dl G lab a := by simp only [hf, Kl_sq]; exact sf
  have sh2 : ∑ s, h s ^ 2 = dl G lab b := by simp only [hh, Kl_sq]; exact sh
  have key := hB c f h (left_supp hlab ha) (right_supp hlab hb)
  rw [← e, sf, sh, sf2, sh2] at key
  obtain ⟨a1, a2⟩ := hdeg a ha
  obtain ⟨b1, b2⟩ := hdeg b hb
  have hD : 0 ≤ D := hD'.trans (a1.trans a2)
  have err : Δ * Real.sqrt (dl G lab a) * Real.sqrt (dl G lab b) ≤ Δ * D := by
    have h1 : Real.sqrt (dl G lab a) * Real.sqrt (dl G lab b) ≤ D := by
      refine (mul_le_mul (Real.sqrt_le_sqrt a2) (Real.sqrt_le_sqrt b2) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hD)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hΔ
  have up : p * dl G lab a * dl G lab b ≤ p * D ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a2 hp) b2 (dl_nonneg _) (mul_nonneg hp hD)
  have lo : p * D' ^ 2 ≤ p * dl G lab a * dl G lab b := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a1 hp) b1 hD' (mul_nonneg hp (dl_nonneg _))
  have := abs_le.1 (key.trans err)
  constructor <;> linarith [this.1, this.2]

include hB hinv hlab ha hb hp hΔ hdeg hD' in
lemma P4_bounds : p * D' ^ 3 - Δ * D ^ 2 ≤ P4 G lab ω a b ∧ P4 G lab ω a b ≤ p * D ^ 3 + Δ * D ^ 2 := by
  set f : Pl N k → ℝ := fun s => Kl G lab a (ω s) with hf
  set H : Pl N k → ℝ := fun t => ∑ w, Kl G lab (ω t) w * Kl G lab (ω w) b with hH
  have e : P4 G lab ω a b = ∑ s, ∑ t, f s * Kl G lab s t * H t := by
    unfold P4
    rw [← sum_inv hinv (fun u1 => ∑ u2, ∑ u3,
      Kl G lab a u1 * Kl G lab (ω u1) u2 * Kl G lab (ω u2) u3 * Kl G lab (ω u3) b)]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    simp only [hinv, hf, hH, mul_sum]
    exact sum_congr rfl fun w _ => by ring
  obtain ⟨a1, a2⟩ := hdeg a ha
  obtain ⟨b1, b2⟩ := hdeg b hb
  have hD : 0 ≤ D := hD'.trans (a1.trans a2)
  have H0 : ∀ t, 0 ≤ H t := fun t => sum_nonneg fun w _ => mul_nonneg (Kl_nonneg _ _) (Kl_nonneg _ _)
  have sb : ∑ w, Kl G lab (ω w) b = dl G lab b := by
    rw [sum_inv hinv (fun s => Kl G lab s b), sum_Kl_left]
  have Hle : ∀ t, H t ≤ dl G lab b := fun t => by
    rw [← sb]
    refine sum_le_sum fun w _ => mul_le_of_le_one_left (Kl_nonneg _ _) ?_
    unfold Kl; split <;> norm_num
  have sH : ∑ t, H t = ∑ w, Kl G lab (ω w) b * dl G lab w := by
    simp only [hH]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_mul, mul_comm, sum_inv hinv (fun s => Kl G lab s w), sum_Kl_left]
  have wdeg : ∀ w, Kl G lab (ω w) b * D' ≤ Kl G lab (ω w) b * dl G lab w ∧
      Kl G lab (ω w) b * dl G lab w ≤ Kl G lab (ω w) b * D := by
    intro w
    by_cases hw : lab w = c
    · exact ⟨mul_le_mul_of_nonneg_left (hdeg w hw).1 (Kl_nonneg _ _),
        mul_le_mul_of_nonneg_left (hdeg w hw).2 (Kl_nonneg _ _)⟩
    · rw [right_supp hlab hb w hw]; simp
  have sHlo : D' * D' ≤ ∑ t, H t := by
    rw [sH]
    refine le_trans ?_ (sum_le_sum fun w _ => (wdeg w).1)
    rw [← sum_mul, sb]
    exact mul_le_mul_of_nonneg_right b1 hD'
  have sHhi : ∑ t, H t ≤ D * D := by
    rw [sH]
    refine (sum_le_sum fun w _ => (wdeg w).2).trans ?_
    rw [← sum_mul, sb]
    exact mul_le_mul_of_nonneg_right b2 hD
  have sf : ∑ s, f s = dl G lab a := sum_inv hinv (fun s => Kl G lab a s)
  have sf2 : ∑ s, f s ^ 2 = dl G lab a := by simp only [hf, Kl_sq]; exact sf
  have sH2 : ∑ t, H t ^ 2 ≤ D * (D * D) := by
    have : ∑ t, H t ^ 2 ≤ ∑ t, D * H t := sum_le_sum fun t _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right ((Hle t).trans b2) (H0 t)
    rw [← mul_sum] at this
    exact this.trans (mul_le_mul_of_nonneg_left sHhi hD)
  have key := hB c f H (left_supp hlab ha) (fun t ht => by
    refine sum_eq_zero fun w _ => ?_
    by_contra hn
    have h1 := (Kl_ne_zero (left_ne_zero_of_mul hn)).1
    have h2 := (Kl_ne_zero (right_ne_zero_of_mul hn)).1
    rw [hlab] at h1 h2
    exact ht (by rw [h1, h2, hb]))
  rw [← e, sf, sf2] at key
  have err : Δ * Real.sqrt (dl G lab a) * Real.sqrt (∑ t, H t ^ 2) ≤ Δ * D ^ 2 := by
    have h1 : Real.sqrt (dl G lab a) * Real.sqrt (∑ t, H t ^ 2) ≤ D ^ 2 := by
      refine (mul_le_mul (Real.sqrt_le_sqrt a2) (Real.sqrt_le_sqrt sH2) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← Real.sqrt_mul hD, show D * (D * (D * D)) = (D ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hΔ
  have up : p * dl G lab a * (∑ t, H t) ≤ p * D ^ 3 := by
    rw [show p * D ^ 3 = p * D * (D * D) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a2 hp) sHhi (sum_nonneg fun t _ => H0 t) (mul_nonneg hp hD)
  have lo : p * D' ^ 3 ≤ p * dl G lab a * (∑ t, H t) := by
    rw [show p * D' ^ 3 = p * D' * (D' * D') by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a1 hp) sHlo (mul_nonneg hD' hD') (mul_nonneg hp (dl_nonneg _))
  have := abs_le.1 (key.trans err)
  constructor <;> linarith [this.1, this.2]

end Bounds

/-! ## The bilinear bound in a host -/

lemma bilinear_of_opNorm {M : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hc : 0 ≤ c) (h : opNorm M ≤ c)
    (x y : Fin N → ℝ) : |∑ u, x u * ∑ v, M u v * y v| ≤ c * Real.sqrt (∑ u, x u ^ 2) * Real.sqrt (∑ v, y v ^ 2) := by
  have h1 := (opNorm_le_iff M hc).1 h y
  have h2 := sum_mul_sq_le_sq_mul_sq univ x (fun u => ∑ v, M u v * y v)
  have h3 : (∑ u, x u * ∑ v, M u v * y v) ^ 2 ≤
      (c * Real.sqrt (∑ u, x u ^ 2) * Real.sqrt (∑ v, y v ^ 2)) ^ 2 := by
    refine h2.trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left h1 (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by ring)
  have h4 := abs_le_abs_of_nonneg (by positivity) (Real.abs_le_sqrt h3)
  rw [abs_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_sq (by positivity)] at h4
  exact h4

lemma bil_of_norm {p η : ℝ} (hη : 0 ≤ η)
    (h : ∀ x y : Fin N → ℝ, |∑ u, x u * ∑ v, ((if G.Adj u v then 1 else 0) - p) * y v| ≤
      η * Real.sqrt (∑ u, x u ^ 2) * Real.sqrt (∑ v, y v ^ 2)) :
    Bil G lab p (k * η) := by
  intro c f g hf hg
  set F : Fin N → ℝ := fun u => ∑ i, f (u, i) with hF
  set H : Fin N → ℝ := fun v => ∑ i, g (v, i) with hH
  have e1 : (∑ s, ∑ t, f s * Kl G lab s t * g t) - p * (∑ s, f s) * (∑ t, g t) =
      ∑ u, F u * ∑ v, ((if G.Adj u v then 1 else 0) - p) * H v := by
    have e2 : (∑ s, ∑ t, f s * Kl G lab s t * g t) - p * (∑ s, f s) * (∑ t, g t) =
        ∑ s : Pl N k, ∑ t : Pl N k, f s * (((if G.Adj s.1 t.1 then 1 else 0) - p) * g t) := by
      rw [mul_assoc, sum_mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      by_cases hs : lab s = c
      · by_cases ht : lab t = c
        · have : Kl G lab s t = if G.Adj s.1 t.1 then 1 else 0 := by
            unfold Kl LK
            simp only [hs, ht, true_and]
          rw [this]; ring
        · rw [hg t ht]; ring
      · rw [hf s hs]; ring
    rw [e2, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [hF, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_prod_type, hH, mul_sum]
  have sq_le : ∀ f : Pl N k → ℝ, ∑ u, (∑ i, f (u, i)) ^ 2 ≤ k * ∑ s, f s ^ 2 := by
    intro f
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun u _ => ?_
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin k => f (u, i))
    simpa using this
  have sq_le' : ∀ f : Pl N k → ℝ, Real.sqrt (∑ u, (∑ i, f (u, i)) ^ 2) ≤ Real.sqrt k * Real.sqrt (∑ s, f s ^ 2) :=
    fun f => by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt (sq_le f)
  rw [e1]
  refine (h F H).trans ?_
  have := mul_le_mul (mul_le_mul_of_nonneg_left (sq_le' f) hη) (sq_le' g) (Real.sqrt_nonneg _)
    (mul_nonneg hη (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  refine this.trans (le_of_eq ?_)
  have : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc η * (Real.sqrt k * Real.sqrt (∑ s, f s ^ 2)) * (Real.sqrt k * Real.sqrt (∑ s, g s ^ 2))
      = (Real.sqrt k * Real.sqrt k) * η * Real.sqrt (∑ s, f s ^ 2) * Real.sqrt (∑ s, g s ^ 2) := by ring
    _ = _ := by rw [this]

end

end DenseHost.Blocks
