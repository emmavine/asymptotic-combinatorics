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

theorem lines (h : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (t : Kind) : LineLaw (fun v => ‖weight w a lam t v‖) := by
  cases t with
  | triple =>
    simp only [weight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.prob_nonneg _)]
    exact hw.lineLaw h.size
  | pair i => exact h.pair_lines hw hl i
  | free i =>
    refine LineLaw.of_uniform h.size (fun _ => norm_nonneg _) (fun v => ?_)
    rw [weight,norm_div,norm_one,norm_pow,Complex.norm_natCast]
    gcongr; norm_num

theorem law (h : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hr : Reserve n N β R (1-lam)) (t : Kind) :
    Law n R t.places.card (push (fun v => ‖weight w a lam t v‖) (tagged t.places)) := by
  refine (lines h hw hl t).tagged_law t.nonempty hr.rpos ?_
  cases t with
  | triple => simp
  | pair i => exact fun _ => h.pair_mass hw hr i
  | free i => simp

end Kind

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def rowWord (a : Point n) (K : I → Kind) (v : I → Box n) :=
  ∏ i : Fin 3, Words.projected n (Reveal.slice a i)
    (Words.hist (occurrences (fun j => (K j).places) i) (fun j => v j i))

def rowMean (w : Array3 n) (a : Point n) (lam : ℝ) (K : I → Kind) :=
  ∑ v : I → Box n, (∏ j, Kind.weight w a lam (K j) (v j)) * rowWord a K v

theorem rowWord_eq (a : Point n) (K : I → Kind) (v : I → Box n) :
    rowWord a K v = blockWord n a (Reveal.multiplicity (fun j => (K j).places.card)
      (fun j => tagged (K j).places (v j))) := by
  exact prod_congr rfl fun i _ =>
    congrArg (Words.projected n (Reveal.slice a i)) (tagged_hist (fun j => (K j).places) v i).symm

theorem Frame.rowMean_bound {w : Array3 n} {a : Point n} {lam β R : ℝ}
    (h : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hr : Reserve n (Fintype.card I) β R (1-lam)) (K : I → Kind) :
    ‖rowMean w a lam K‖ ≤ (2^35:ℝ)^Fintype.card I * Real.exp (3*R*β*n*(1-lam)) *
      β^(∑ i, width (K i).places.card) / Real.exp (Real.log R/6)^(∑ i, active (K i).places.card) := by
  have he := hr.block_mean (h.amplitude hw hl) (h.defect hw hl) (fun i => Kind.law h hw hl hr (K i))
  rw [prod_push (fun j v => ‖Kind.weight w a lam (K j) v‖) (fun j => tagged (K j).places)] at he
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) he)
  exact sum_congr rfl fun v _ => by rw [norm_mul,norm_prod,rowWord_eq]

end

end NearTransversals
