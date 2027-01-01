module

public import ProperPlex.Targets.Regular
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ProperPlex
open Finset

variable {n : ℕ}

def cyclic (n : ℕ) : Square n := fun a b => a + b

theorem cyclic_latin (n : ℕ) [NeZero n] : IsLatin (cyclic n) :=
  ⟨fun a => (Equiv.addLeft a).bijective, fun b => (Equiv.addRight b).bijective⟩

private def signLabel (n : ℕ) (u : Fin 3 × Fin n) : ZMod n :=
  if u.1 = 2 then -(u.2.val : ZMod n) else (u.2.val : ZMod n)

private theorem cyclic_sum_zero (e : Fin n × Fin n) :
    cellSum (latin (cyclic n)) (signLabel n) e = 0 := by
  rw [latin_sum]
  change (e.1.val : ZMod n) + e.2.val + (-(↑(e.1 + e.2).val : ZMod n)) = 0
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add, add_neg_cancel]

private theorem label_sum :
    ∑ v, signLabel n v = ((∑ i ∈ range n, i : ℕ) : ZMod n) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [signLabel, sum_neg_distrib, ← Nat.cast_sum]
  exact congrArg (fun t : ℕ => (t : ZMod n)) (Fin.sum_univ_eq_sum_range (fun i => i) n)

/-- The sum of the signed labels rules out every odd plex in the cyclic square. -/
theorem cyclic_no_odd {k : ℕ} (hn : 0 < n) (he : Even n) (hk : Odd k)
    (s : Finset (Fin n × Fin n)) : ¬ Plex (latin (cyclic n)) k s := by
  intro hp
  have h0 := (hp.sum_letters (signLabel n)).symm
  have hz : ∑ e ∈ s, cellSum (latin (cyclic n)) (signLabel n) e = 0 :=
    sum_eq_zero fun e _ => cyclic_sum_zero e
  rw [hz, label_sum, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨a, ha⟩ := h0
  have ht : k * (n - 1) = a * 2 := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc
      n * (k * (n - 1)) = k * (n * (n - 1)) := by ac_rfl
      _ = k * ((∑ i ∈ range n, i) * 2) := by rw [sum_range_id_mul_two]
      _ = n * (a * 2) := by rw [← mul_assoc, ha, mul_assoc]
  have ho : Odd (n - 1) := by
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff]
    omega
  have hv := Nat.odd_iff.mp (hk.mul ho)
  omega

theorem latin_obstruction : LatinObstruction := by
  intro n hn he
  let _ : NeZero n := ⟨hn.ne'⟩
  exact ⟨cyclic n, cyclic_latin n, fun _ hk s => cyclic_no_odd hn he hk s⟩

end ProperPlex
