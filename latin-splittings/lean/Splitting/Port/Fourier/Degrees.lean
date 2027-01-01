module

/- Adapted from ProperPlex/Fourier/Degrees.lean of the library ProperPlex. -/

public import Splitting.Port.Fourier.Base

/-! # Exact tests for colour degrees on a finite grid -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m M ρ : ℕ} {b : Fin m} {A : E → Finset V} {k : Fin m → ℕ} {c : E → Fin m}

/-- Count occurrences of one colour on one star. -/
def tally (A : E → Finset V) (c : E → Fin m) (i : Fin m) (v : V) : ℕ :=
  degree A (univ.filter fun e => c e = i) v

theorem tally_card (A : E → Finset V) (c : E → Fin m) (i : Fin m) (v : V) :
    tally A c i v = ((star A v).filter fun e => c e = i).card := by
  unfold tally degree
  congr 1
  ext e
  simp [and_comm]

theorem tally_sum (A : E → Finset V) (c : E → Fin m) (i : Fin m) (v : V) :
    tally A c i v = ∑ e ∈ star A v, if c e = i then 1 else 0 := by
  rw [← sum_filter, tally_card]
  simp

theorem tally_total (hreg : regular A ρ) (c : E → Fin m) (v : V) :
    ∑ i, tally A c i v = ρ := by
  simp_rw [tally_sum]
  rw [sum_comm]
  simp [hreg v]

theorem tally_le (hreg : regular A ρ) (c : E → Fin m) (i : Fin m) (v : V) :
    tally A c i v ≤ ρ := by
  rw [tally_card]
  exact (card_filter_le _ _).trans_eq (hreg v)

theorem part_le (hk : ∑ i, k i = ρ) (i : Fin m) : k i ≤ ρ :=
  (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hk

theorem partition_iff_free (hreg : regular A ρ) (hk : ∑ i, k i = ρ) (b : Fin m)
    (c : E → Fin m) :
    Partition A k c ↔ ∀ (i : Free b) (v : V), tally A c i.val v = k i.val := by
  refine ⟨fun h i v => h i.val v, ?_⟩
  intro h i v
  change tally A c i v = k i
  by_cases hi : i = b
  · subst i
    have hu := (tally_total hreg c v).trans hk.symm
    rw [← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ k (mem_univ b)] at hu
    have he : (∑ i ∈ univ.erase b, tally A c i v) = ∑ i ∈ univ.erase b, k i :=
      sum_congr rfl fun i hi => h ⟨i, (mem_erase.mp hi).1⟩ v
    rw [he] at hu
    exact Nat.add_right_cancel hu
  · exact h ⟨i, hi⟩ v

/-- All the discrepancies of one colouring on the free coordinates. -/
def gap (A : E → Finset V) (k : Fin m → ℕ) (b : Fin m) (c : E → Fin m) :
    Free b × V → ℤ :=
  fun x => (tally A c x.1.val x.2 : ℤ) - k x.1.val

theorem gap_at (A : E → Finset V) (k : Fin m → ℕ) (c : E → Fin m)
    (M : ℕ) (i : Free b) (v : V) :
    gridPoint M (gap A k b c) (i, v) = (tally A c i.val v : ZMod M) - k i.val := by
  simp [gridPoint, gap]

theorem grid_zero_iff (hreg : regular A ρ) (hk : ∑ i, k i = ρ) (hM : ρ < M)
    (b : Fin m) (c : E → Fin m) :
    gridPoint M (gap A k b c) = 0 ↔ Partition A k c := by
  rw [partition_iff_free hreg hk b]
  constructor
  · intro h i v
    have h' := congrFun h (i, v)
    rw [gap_at, Pi.zero_apply, sub_eq_zero] at h'
    have hz := congrArg ZMod.val h'
    rwa [ZMod.val_natCast_of_lt ((tally_le hreg c _ _).trans_lt hM),
      ZMod.val_natCast_of_lt ((part_le hk _).trans_lt hM)] at hz
  · intro h
    funext x
    rcases x with ⟨i, v⟩
    rw [gap_at, h, sub_self, Pi.zero_apply]

end ProperPlex.Fourier

end
