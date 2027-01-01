module

public import ProperPlex.Arithmetic.Weights

@[expose] public section

namespace ProperPlex
open Finset

/-- Congruence of real lifts measured in turns. -/
def Turns (x y : ℝ) : Prop := ∃ k : ℤ, x = y + k

namespace Turns

variable {x x' y y' z : ℝ}

@[refl] theorem refl (x : ℝ) : Turns x x := ⟨0, by simp⟩

@[symm] theorem symm (h : Turns x y) : Turns y x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨-k, by rw [hk, Int.cast_neg]; ring⟩

theorem trans (h : Turns x y) (g : Turns y z) : Turns x z := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  exact ⟨l+k,by rw [hk,hl, Int.cast_add]; ring⟩

theorem add (h : Turns x y) (g : Turns x' y') : Turns (x+x') (y+y') := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  exact ⟨k+l, by rw [hk,hl, Int.cast_add]; ring⟩

theorem sub (h : Turns x y) (g : Turns x' y') : Turns (x-x') (y-y') := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  exact ⟨k-l, by rw [hk,hl, Int.cast_sub]; ring⟩

theorem mul_int (h : Turns x y) (j : ℤ) : Turns (j*x) (j*y) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨j*k,by push_cast; rw [hk]; ring⟩

theorem mul_nat (h : Turns x y) (j : ℕ) : Turns (j*x) (j*y) := by
  simpa using h.mul_int (j : ℤ)

theorem sum {ι : Type} {s : Finset ι} {f g : ι → ℝ}
    (h : ∀ i ∈ s, Turns (f i) (g i)) : Turns (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact refl _
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem eq_of_close (h : Turns x y) (he : |x - y| < 1) : x = y := by
  obtain ⟨k,hk⟩ := h
  have ha : |(k : ℝ)| < 1 := by rw [hk,add_sub_cancel_left] at he; exact he
  have hb : |k| < 1 := by exact_mod_cast ha
  have h0 : k = 0 := by rw [abs_lt] at hb; omega
  simpa [h0] using hk

theorem integral (h : Turns x y) : ∃ k : ℤ, x - y = k := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by rw [hk,add_sub_cancel_left]⟩

theorem of_eq (h : x = y) : Turns x y := h ▸ refl y

end Turns

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {q w : ℕ}

def Lifts (A : E → Finset V) (θ : V → ℝ) (δ : E → ℝ) : Prop :=
  ∀ e, Turns (δ e) (cellSum A θ e)

theorem Lifts.psi_turns (hw : WeightLaw A q w) {θ : V → ℝ} {δ : E → ℝ}
    (hd : Lifts A θ δ) (f : E) : Turns (psi A q δ f) (w * ∑ v, θ v) := by
  rw [← hw.psi_letters θ f]
  exact Turns.sum fun e _ => (hd e).mul_int (weight A q f e)

theorem Lifts.star_turns {θ : V → ℝ} {δ : E → ℝ} (hd : Lifts A θ δ) (v : V) :
    Turns (starSum A δ v) (starSum A (cellSum A θ) v) :=
  Turns.sum fun e _ => hd e

theorem Lifts.total {θ : V → ℝ} {δ : E → ℝ} {ρ : ℕ} (hd : Lifts A θ δ)
    (hr : regular A ρ) : Turns (∑ e, δ e) (ρ * ∑ v, θ v) := by
  have he := hr.full.sum_letters θ
  rw [nsmul_eq_mul] at he
  rw [← he]
  exact Turns.sum fun e _ => hd e

end ProperPlex
