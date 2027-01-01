module

public import ProperPlex.LatinParity.Cuts
public import ProperPlex.LatinParity.Stars
import Mathlib.Tactic.Ring

/-! # The case of small label multiplicities -/

@[expose] public section

namespace ProperPlex.LatinParity

open Finset

variable {E : Type} [Fintype E] {n K : ℕ} [NeZero n]

/-- Three equal pair sums have even common value. -/
theorem common_even {x y z w : ℤ} (h₀ : y + z = w) (h₁ : x + z = w)
    (h₂ : x + y = w) : Even w :=
  ⟨x, by omega⟩

/-- Some pair avoids three families of obstructions. -/
theorem avoid_three (A B C : Fin n → Fin n → ℕ) {M : ℕ}
    (hA : (∑ y, ∑ z, A y z) ≤ n * K * M)
    (hB : (∑ y, ∑ z, B y z) ≤ n * K * M)
    (hC : (∑ z, ∑ y, C y z) ≤ n * K * M)
    (hM : 4 * K * M ≤ n) :
    ∃ y z, A y z = 0 ∧ B y z = 0 ∧ C y z = 0 := by
  by_contra! h
  have h₁ : n * n ≤ ∑ y, ∑ z, (A y z + B y z + C y z) := by
    calc
      _ = ∑ _y : Fin n, ∑ _z : Fin n, (1 : ℕ) := by simp
      _ ≤ _ := by
        refine sum_le_sum (fun y _ => sum_le_sum (fun z _ => ?_))
        have := h y z
        omega
  simp only [sum_add_distrib] at h₁
  rw [sum_comm] at hC
  have hn := NeZero.pos n
  have hl : 3 * K * M < n := by
    rw [mul_assoc] at hM ⊢
    omega
  have hc : 3 * (n * K * M) < n * n := by
    rw [show 3 * (n * K * M) = n * (3 * K * M) by ring]
    exact Nat.mul_lt_mul_of_pos_left hl hn
  omega

namespace Data

variable (d : Data E n K)

/-- Sum of the canonical representatives after a cut. -/
def reps (i : Fin 3) (t : ZMod n) : ℤ :=
  ∑ v, ((d.ψ i v - t).val : ℤ)

/-- Count the cells in a star for which the cut causes a wrap. -/
def loss (i c : Fin 3) (v : Fin n) (t : ZMod n) : ℕ :=
  ∑ e ∈ line d.p i v, wrap n (d.ψ c (d.p c e) - t).val (d.j e)

theorem loss_sum {h : ZMod n} (hh : h + h = 1) (i c : Fin 3) (v : Fin n)
    (x y : ZMod n) {M : ℕ} (hm : ∀ t, d.mult c t ≤ M) :
    (∑ u, d.loss i c v (cut h x y (d.ψ c u))) ≤ d.mass i v * M := by
  unfold loss mass
  rw [sum_comm, sum_mul]
  exact sum_le_sum (fun e _ => cut_wraps hh x y _ (d.ψ c) hm (d.j e))

theorem reps_pair {i b c : Fin 3} (h : Triple i b c) (v : Fin n)
    (s t : ZMod n) (hst : t + s = 1 - d.ψ i v) (hz : d.loss i c v t = 0) :
    d.reps b s + d.reps c t = (n : ℤ) * (n - 1) + d.J := by
  unfold reps
  rw [← sum_project d.p d.hp h.ib v, ← sum_project d.p d.hp h.ic v,
    ← sum_add_distrib, ← d.sum_line i v]
  have hc : (n : ℤ) * (n - 1) = ∑ _e ∈ line d.p i v, ((n : ℤ) - 1) := by
    rw [sum_const, d.card_line, nsmul_eq_mul]
  rw [hc, ← sum_add_distrib]
  refine sum_congr rfl (fun e he => ?_)
  have h₀ : wrap n (d.ψ c (d.p c e) - t).val (d.j e) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← hz]
    exact single_le_sum (f := fun f => wrap n (d.ψ c (d.p c f) - t).val (d.j f))
      (fun _ _ => Nat.zero_le _) he
  rw [add_comm]
  apply pair_value _ _ _ _ h₀
  rw [← d.label h, mem_line.mp he]
  calc
    _ = d.ψ c (d.p c e) + d.ψ b (d.p b e) - (t + s) := by ring
    _ = _ := by rw [hst]; ring

/-- If every multiplicity is small, three simultaneous cuts have
no wrap. All three pair sums of representatives then agree. -/
theorem sparse_even (hs : d.Sparse) : Even d.J := by
  obtain ⟨h, hh⟩ := exists_half d.ho
  obtain ⟨x, hx⟩ := d.light 0
  let M := n / (4 * K)
  have hK := d.hK
  have hM : 4 * K * M ≤ n := Nat.mul_div_le n _
  have hm (i : Fin 3) (t : ZMod n) : d.mult i t ≤ M := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4 * K)).mpr
    rw [mul_comm]
    exact hs i t
  let t₂ (y z : Fin n) := cut h (d.ψ 0 x) (d.ψ 1 y) (d.ψ 2 z)
  let t₁ (y z : Fin n) := cut h (d.ψ 0 x) (d.ψ 2 z) (d.ψ 1 y)
  let t₀ (y z : Fin n) := cut h (d.ψ 1 y) (d.ψ 2 z) (d.ψ 0 x)
  let A (y z : Fin n) := d.loss 0 2 x (t₂ y z)
  let B (y z : Fin n) := d.loss 1 2 y (t₂ y z)
  let C (y z : Fin n) := d.loss 2 1 z (t₁ y z)
  have hA : (∑ y, ∑ z, A y z) ≤ n * K * M := by
    calc
      _ ≤ ∑ _y : Fin n, (K * M) :=
        sum_le_sum fun y _ =>
          (d.loss_sum hh 0 2 x (d.ψ 0 x) (d.ψ 1 y) (hm 2)).trans (Nat.mul_le_mul_right M hx)
      _ = _ := by simp [mul_assoc]
  have hB : (∑ y, ∑ z, B y z) ≤ n * K * M := by
    calc
      _ ≤ ∑ y, d.mass 1 y * M :=
        sum_le_sum fun y _ => d.loss_sum hh 1 2 y (d.ψ 0 x) (d.ψ 1 y) (hm 2)
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right M (d.sum_mass 1)
  have hC : (∑ z, ∑ y, C y z) ≤ n * K * M := by
    calc
      _ ≤ ∑ z, d.mass 2 z * M :=
        sum_le_sum fun z _ => d.loss_sum hh 2 1 z (d.ψ 0 x) (d.ψ 2 z) (hm 1)
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right M (d.sum_mass 2)
  obtain ⟨y, z, ha, hb, hc⟩ := avoid_three A B C hA hB hC hM
  have h₀ := d.reps_pair (i := 0) (b := 1) (c := 2) (by constructor <;> decide)
    x (t₁ y z) (t₂ y z) (cut_pair hh _ _ _) ha
  have h₁ := d.reps_pair (i := 1) (b := 0) (c := 2) (by constructor <;> decide)
    y (t₀ y z) (t₂ y z) (by
      unfold t₂ t₀
      rw [cut_swap h (d.ψ 0 x)]
      exact cut_pair hh _ _ _) hb
  have h₂ := d.reps_pair (i := 2) (b := 0) (c := 1) (by constructor <;> decide)
    z (t₀ y z) (t₁ y z) (by
      unfold t₁ t₀
      rw [cut_swap h (d.ψ 0 x), cut_swap h (d.ψ 1 y)]
      exact cut_pair hh _ _ _) hc
  obtain ⟨k, hk⟩ := d.ho
  have he : Even ((n : ℤ) - 1) := ⟨k, by omega⟩
  have hw := (common_even h₀ h₁ h₂).sub (he.mul_left (n : ℤ))
  simpa using hw

end Data

end ProperPlex.LatinParity
