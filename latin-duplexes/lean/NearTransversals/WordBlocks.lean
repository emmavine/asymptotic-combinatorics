module

public import NearTransversals.PushLaw
public import NearTransversals.Histogram
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

@[expose] public section

/-! Blockwise projected words, with a single tagged alphabet for the reveal process. -/

namespace NearTransversals.Reveal

open Finset Words Real
open scoped BigOperators Classical

noncomputable section

variable {B X I : Type*} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I]

def slice {Y : Type*} (d : B × X → Y) (b : B) (x : X) := d (b,x)

def blockWord (n : ℕ) (a : B × X → ℂ) (d : B × X → ℕ) :=
  ∏ b, projected n (slice a b) (slice d b)

def defects (a : B × X → ℂ) (x : B × X) := defect (a x)

theorem slice_length (d : B × X → ℕ) :
    ∑ b, Words.length (slice d b) = Words.length d := by
  simp only [Words.length, Fintype.sum_prod_type, slice]

theorem slice_le (d : B × X → ℕ) (b : B) : Words.length (slice d b) ≤ Words.length d := by
  rw [← slice_length]
  exact single_le_sum (f := fun b => Words.length (slice d b)) (fun _ _ => Nat.zero_le _) (mem_univ b)

theorem slice_singles {M : Type*} [CommMonoid M] (d : B × X → ℕ) (f : B × X → M) :
    (∏ b, ∏ x ∈ singles (slice d b), f (b,x)) = ∏ y ∈ singles d, f y := by
  unfold singles
  rw [prod_filter, Fintype.prod_prod_type]
  refine prod_congr rfl fun b _ => ?_
  rw [prod_filter]
  rfl

theorem singles_count (v : X → ℕ) :
    (singles v).card = ∑ x, if v x = 1 then 1 else 0 := by
  simpa only [singles, Nat.cast_id] using natCast_card_filter (R := ℕ) (fun x => v x = 1) univ

theorem slice_card (d : B × X → ℕ) :
    ∑ b, (singles (slice d b)).card = (singles d).card := by
  simp only [singles_count,Fintype.sum_prod_type,slice]
  rfl

variable {n N : ℕ} {β R τ : ℝ} {a : B × X → ℂ} {d : B × X → ℕ}

theorem proxy_blocks (h : SmallScale n N β) (ha : ∀ b, Amplitude (slice a b))
    (hd : Words.length d ≤ 3*N) :
    ‖blockWord n a d‖ ≤ 32^Words.length d * ∏ x ∈ singles d, (β + defects a x) := by
  rw [blockWord, norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun b _ =>
    (ha b).proxy h ((slice_le d b).trans hd))).trans_eq ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, slice_length]
  exact congrArg (_ * ·) (slice_singles d (fun x => β + defects a x))

variable {k : I → ℕ} {A : I → Finset (B × X)} {μ : I → Finset (B × X) → ℝ}

end

end NearTransversals.Reveal
