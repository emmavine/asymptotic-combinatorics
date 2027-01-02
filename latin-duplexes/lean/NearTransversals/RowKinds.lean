module

public import NearTransversals.PairLaw

@[expose] public section

/-! The three types of row in the expansion about a stationary axis. -/

namespace NearTransversals

open Finset Reveal
open scoped BigOperators Classical

noncomputable section

inductive Kind where
  | triple
  | pair (omitted : Fin 3)
  | free (place : Fin 3)
  deriving DecidableEq

namespace Kind

def places : Kind → Places
  | triple => univ
  | pair i => univ.erase i
  | free i => {i}

@[simp] theorem triple_card : (places triple).card = 3 := by simp [places]
@[simp] theorem pair_card (i : Fin 3) : (places (pair i)).card = 2 := by simp [places]
@[simp] theorem free_card (i : Fin 3) : (places (free i)).card = 1 := by simp [places]

theorem nonempty (t : Kind) : t.places.Nonempty := by
  rw [← card_pos]
  cases t <;> simp

variable {n N : ℕ} {a : Point n} {w : Array3 n} {lam R β : ℝ}

def weight (w : Array3 n) (a : Point n) (lam : ℝ) : Kind → Box n → ℂ
  | triple => fun v => (probability w v : ℂ)
  | pair i => pairCoeff w a lam i
  | free _ => fun _ => 1/(n:ℂ)^3

end Kind

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def rowWord (a : Point n) (K : I → Kind) (v : I → Box n) :=
  ∏ i : Fin 3, Words.projected n (Reveal.slice a i)
    (Words.hist (occurrences (fun j => (K j).places) i) (fun j => v j i))

def rowMean (w : Array3 n) (a : Point n) (lam : ℝ) (K : I → Kind) :=
  ∑ v : I → Box n, (∏ j, Kind.weight w a lam (K j) (v j)) * rowWord a K v

end

end NearTransversals
