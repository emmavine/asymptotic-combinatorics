module

public import RainbowMatchings.Local.FourVertex

@[expose] public section

/-! The two-vertex equation. Contributions from one or two hits. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {a d u v c : Fin n} {j : ℕ}

def singleHit (s : Fin n) (χ : Coloring n) (c a d u v : Fin n) : ℝ :=
  (if u = a then t s χ d v c else 0) + (if u = d then t s χ a v c else 0) +
  (if v = a then t s χ d u c else 0) + (if v = d then t s χ a u c else 0)

def doubleHit (s : Fin n) (χ : Coloring n) (j : ℕ) (c a d : Fin n) : ℝ :=
  b s χ j + (4 * V n + C n) * back (b s χ) 2 j -
    4 * t s χ a d c * back (b s χ) 1 j

def hitError (s : Fin n) (χ : Coloring n) (j : ℕ) (c a d u v : Fin n) : ℝ :=
  L u (L v (Z s χ j c)) {a,d} -
    singleHit s χ c a d u v * back (b s χ) 1 j -
    inside {a,d} (fun _ _ => doubleHit s χ j c a d) u v

lemma LL_swap (u v : Fin n) (f : VSet n → ℝ) (S : VSet n) :
    L u (L v f) S = L v (L u f) S := by
  by_cases huv : u = v
  · rw [huv]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rw [LL_in hu hv huv, LL_in hv hu (Ne.symm huv), erase_right_comm]
    ring
  · rw [LL_one hu hv, LL_other hv hu]
  · rw [LL_other hu hv, LL_one hv hu]
  · rw [LL_out hu hv huv, LL_out hv hu (Ne.symm huv), insert_comm u v]

lemma hit_swap (s : Fin n) (χ : Coloring n) (j : ℕ) (c a d u v : Fin n) :
    hitError s χ j c a d u v = hitError s χ j c a d v u := by
  rw [hitError,hitError, LL_swap u v]
  simp only [inside,and_comm (a := u ∈ ({a,d} : VSet n)),singleHit]
  ring

lemma hit_swap_pair (h : Factorization s χ) (j : ℕ) (c a d u v : Fin n) :
    hitError s χ j c a d u v = hitError s χ j c d a u v := by
  have he : ({a,d} : VSet n) = {d,a} := by ext; simp [or_comm]
  rw [hitError,hitError,he,inside,inside,doubleHit,doubleHit,t_swap h a d,singleHit,singleHit]
  ring

lemma hit_double (w : Work s χ j) (had : a ≠ d) (hc : c ≠ s) :
    |hitError s χ j c a d a d| ≤ 4500000 * R n j 2 := by
  have h₁ := Z_none w hc
  have h₂ := Z_single w a c
  have h₃ := Z_single w d c
  have h₄ := Z_pair w had c
  rw [hitError,LL_in (mem_insert_self _ _) (by simp : d ∈ ({a,d} : VSet n)) had]
  simp [inside,singleHit,doubleHit,had,had.symm,erase_insert_of_ne]
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith [R_nonneg n j 2]

lemma hit_one (w : Work s χ j) (had : a ≠ d) (c : Fin n) (hv : v ∉ ({a,d} : VSet n)) :
    |hitError s χ j c a d a v| ≤ 4500000 * R n j 2 := by
  have hva : v ≠ a := fun he => hv (by simp [he])
  have hvd : v ≠ d := fun he => hv (by simp [he])
  have h₁ := Z_pair w hvd.symm c
  have hc : ({v,a,d} : VSet n).card = 3 := by simp [had,hva,hvd]
  have h₂ := w.Z c {v,a,d} 2 (by omega) (by rw [hc]; decide) (by rw [hc]; decide)
  rw [hitError, LL_one (mem_insert_self _ _) hv]
  simp [inside,singleHit,had,hva,hvd]
  rw [show ({v,d} : VSet n) = {d,v} by ext; simp [or_comm]]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [R_nonneg n j 2]

lemma hit_left (w : Work s χ j) (had : a ≠ d) (hc : c ≠ s)
    (huv : u ≠ v) (hu : u ∈ ({a,d} : VSet n)) :
    |hitError s χ j c a d u v| ≤ 4500000 * R n j 2 := by
  rcases mem_insert.mp hu with rfl | hu
  · by_cases hv : v ∈ ({u,d} : VSet n)
    · have he := mem_singleton.mp ((mem_insert.mp hv).resolve_left huv.symm)
      rw [he]
      exact hit_double w had hc
    exact hit_one w had c hv
  · have he := mem_singleton.mp hu
    subst u
    rw [hit_swap_pair w.fac]
    by_cases hv : v ∈ ({d,a} : VSet n)
    · have he := mem_singleton.mp ((mem_insert.mp hv).resolve_left huv.symm)
      rw [he]
      exact hit_double w had.symm hc
    exact hit_one w had.symm c hv

lemma hit_bound (w : Work s χ j) (had : a ≠ d) (hc : c ≠ s)
    (huv : u ≠ v) (hh : u ∈ ({a,d} : VSet n) ∨ v ∈ ({a,d} : VSet n)) :
    |hitError s χ j c a d u v - fourTerm s χ c a d u v * back (b s χ) 2 j| ≤
      5000000 * R n j 2 := by
  have he : |hitError s χ j c a d u v| ≤ 4500000 * R n j 2 := by
    rcases hh with hu | hv
    · exact hit_left w had hc huv hu
    rw [hit_swap]
    exact hit_left w had hc huv.symm hv
  exact (abs_sub _ _).trans ((add_le_add he (fourTerm_bound w c a d u v)).trans
    (by linarith [R_nonneg n j 2]))

lemma miss_bound (w : Work s χ j) (had : a ≠ d) (c : Fin n)
    (huv : u ≠ v) (hu : u ∉ ({a,d} : VSet n)) (hv : v ∉ ({a,d} : VSet n)) :
    |hitError s χ j c a d u v - fourTerm s χ c a d u v * back (b s χ) 2 j| ≤
      60250000000 * R n j 3 := by
  rw [hitError, LL_out hu hv huv]
  simp only [mem_insert,mem_singleton,not_or] at hu hv
  have q : Four a d u v := ⟨had,Ne.symm hu.1,Ne.symm hv.1,Ne.symm hu.2,Ne.symm hv.2,huv⟩
  have he : ({u,v,a,d} : VSet n) = {a,d,u,v} := by ext; simp; tauto
  simpa [singleHit,inside,hu.1,hu.2,hv.1,hv.2,he] using Z_four w q c

end

end RainbowMatchings.Local
