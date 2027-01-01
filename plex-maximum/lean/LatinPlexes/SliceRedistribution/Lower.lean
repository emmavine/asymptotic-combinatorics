module

public import LatinPlexes.SliceRedistribution.Construction

@[expose] public section

/-! A gain of N in each of the two forced slices, with the same noise term everywhere. -/

namespace LatinPlexes.SliceRedistribution

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {N : ℕ} {a b : Fin N} {i : Fin 3} {T : Array3 N}

def gain (a b x : Fin N) : ℝ :=
  (if x = a then (N:ℝ) else 1) * (if x = b then (N:ℝ) else 1)

def retain (a b x : Fin N) (t : ℝ) : ℝ :=
  if x = a then 0 else if x = b then 0 else retention N * t

def weight (T : Array3 N) (e : Entry N) : ℝ := T e.1 e.2.1 e.2.2

def active (i : Fin 3) (a b : Fin N) (T : Array3 N) (e : Entry N) : ℝ :=
  retain a b (axis i e) (weight T e)

theorem gain_nonneg (a b x : Fin N) : 0 ≤ gain a b x := by
  unfold gain
  apply mul_nonneg <;> split <;> positivity

theorem active_nonneg (hn : 4 ≤ N) (ht : Polystochastic T)
    (i : Fin 3) (a b : Fin N) (e : Entry N) : 0 ≤ active i a b T e := by
  unfold active retain
  split
  · exact le_rfl
  split
  · exact le_rfl
  exact mul_nonneg (retention_nonneg hn) (ht.nonneg _ _ _)

theorem active_eq {e : Entry N} (h : axis i e ≠ a ∧ axis i e ≠ b) (T : Array3 N) :
    active i a b T e = retention N * weight T e := by
  simp [active,retain,h.1,h.2]

theorem mixture_lower (hn : 4 ≤ N) (hab : a ≠ b) {f : Fin N → ℝ}
    (hf : ∀ t, 0 ≤ f t) (x : Fin N) :
    gain a b x * (retain a b x (f x) + noise N) ≤ mixture a b f x := by
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have he : N * noise N = 1/(N:ℝ) := by
    unfold noise
    field_simp
  by_cases ha : x = a
  · simp [gain,retain,mixture,ha,hab,he]
  by_cases hb : x = b
  · simp [gain,retain,mixture,hb,hab.symm,he]
  simp only [gain,retain,mixture,if_neg ha,if_neg hb,one_mul]
  exact add_le_add_left (le_add_of_nonneg_right
    (mul_nonneg (share_nonneg hn) (add_nonneg (hf a) (hf b)))) _

theorem lower (hn : 4 ≤ N) (hab : a ≠ b) (ht : Polystochastic T)
    (i : Fin 3) (e : Entry N) :
    gain a b (axis i e) * (active i a b T e + noise N) ≤ weight (slices i a b T) e := by
  obtain ⟨x,y,z⟩ := e
  fin_cases i
  · exact mixture_lower hn hab (fun t => ht.nonneg t y z) x
  · exact mixture_lower hn hab (fun t => ht.nonneg x t z) y
  · exact mixture_lower hn hab (fun t => ht.nonneg x y t) z

end

end LatinPlexes.SliceRedistribution
