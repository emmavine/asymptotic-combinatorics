module

public import RuskeySavage.Landmarks.SegmentActions

@[expose] public section

/-!
# The landmark theorem: reading the old segment in the new state

`y` is the new state. A window is described by its ends `g`, `d` and the two rows `u1`, `ul`; it is computed
from one of `g`, `d`, `u1` and its circuits.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n k : ℕ}
  (F : Frame ι κ n k) (t : ℕ) (y : Equiv.Perm ι)

structure Win (ι : Type) where
  g : ι
  d : ι
  u1 : ι
  ul : ι

def winG (c : ℕ → κ) (g : ι) : Win ι where
  g := g
  u1 := y (F.sg (c 0) g)
  ul := (y : ι → ι)^[2 * t - 2] (y (F.sg (c 0) g))
  d := y (F.sg (c (2 * t - 1)) ((y : ι → ι)^[2 * t - 2] (y (F.sg (c 0) g))))

def winD (c : ℕ → κ) (d : ι) : Win ι where
  d := d
  ul := (F.sg (c (2 * t - 1))).symm (y.symm d)
  u1 := (y.symm : ι → ι)^[2 * t - 2] ((F.sg (c (2 * t - 1))).symm (y.symm d))
  g := (F.sg (c 0)).symm (y.symm ((y.symm : ι → ι)^[2 * t - 2]
    ((F.sg (c (2 * t - 1))).symm (y.symm d))))

def winU (c : ℕ → κ) (u : ι) : Win ι := winG F t y c ((F.sg (c 0)).symm (y.symm u))

/-- Kind of the known value: `0` = `g`, `1` = `d`, `2` = `u1`. -/
def winK (K : Fin 3) (c : ℕ → κ) (x : ι) : Win ι :=
  if K = 0 then winG F t y c x else if K = 1 then winD F t y c x else winU F t y c x

open Classical in
def ffirst (x : ι) : ι :=
  if h : ∃ m, F.ex ((y : ι → ι)^[m] x) then (y : ι → ι)^[Nat.find h] x else x

open Classical in
def bfirst (x : ι) : ι :=
  if h : ∃ m, F.en ((y.symm : ι → ι)^[m] x) then (y.symm : ι → ι)^[Nat.find h] x else x

lemma ffirst_eq {x : ι} {m : ℕ} (h : ∀ j < m, ¬ F.ex ((y : ι → ι)^[j] x))
    (hm : F.ex ((y : ι → ι)^[m] x)) : ffirst F y x = (y : ι → ι)^[m] x := by
  classical
  have ex : ∃ m, F.ex ((y : ι → ι)^[m] x) := ⟨m, hm⟩
  unfold ffirst
  rw [dif_pos ex]
  have : Nat.find ex = m := (Nat.find_eq_iff ex).2 ⟨hm, h⟩
  rw [this]

lemma bfirst_eq {x : ι} {m : ℕ} (h : ∀ j < m, ¬ F.en ((y.symm : ι → ι)^[j] x))
    (hm : F.en ((y.symm : ι → ι)^[m] x)) : bfirst F y x = (y.symm : ι → ι)^[m] x := by
  classical
  have ex : ∃ m, F.en ((y.symm : ι → ι)^[m] x) := ⟨m, hm⟩
  unfold bfirst
  rw [dif_pos ex]
  have : Nat.find ex = m := (Nat.find_eq_iff ex).2 ⟨hm, h⟩
  rw [this]

lemma symm_iter (m : ℕ) (x : ι) : (y.symm : ι → ι)^[m] ((y : ι → ι)^[m] x) = x :=
  (show Function.LeftInverse (y.symm : ι → ι) y from y.symm_apply_apply).iterate m x

lemma iter_symm (m : ℕ) (x : ι) : (y : ι → ι)^[m] ((y.symm : ι → ι)^[m] x) = x :=
  (show Function.LeftInverse (y : ι → ι) y.symm from y.apply_symm_apply).iterate m x

/-! ## Propagation from one window -/

variable (C : Fin 3 → ℕ → κ)

def cwin (m : ℕ) : ℕ → κ := C ⟨m % 3, Nat.mod_lt _ (by omega)⟩

def upW (q0 : ℕ) (base : Win ι) : ℕ → Win ι
  | 0 => base
  | m + 1 => winG F t y (cwin C (q0 + m + 1))
      ((y.symm : ι → ι)^[t] (ffirst F y (upW q0 base m).d))

def downW (q0 : ℕ) (base : Win ι) : ℕ → Win ι
  | 0 => base
  | m + 1 => winD F t y (cwin C (q0 - (m + 1)))
      ((y : ι → ι)^[t] (bfirst F y (downW q0 base m).g))

def winAt (K : Fin 3) (q0 : Fin 3) (x : ι) (q : Fin 3) : Win ι :=
  if q0 ≤ q then upW F t y C q0 (winK F t y K (C q0) x) (q - q0)
  else downW F t y C q0 (winK F t y K (C q0) x) (q0 - q)

/-- Kind of the window `q` when the known one is `q0` of kind `K`. -/
def kindAt (K q0 q : Fin 3) : Fin 3 := if q = q0 then K else if q0 < q then 0 else 1

/-- The row that the circuit `s` of a window of kind `K` contains. -/
def rowW (K : Fin 3) (W : Win ι) (s : ℕ) : ι :=
  if K = 1 then
    if t ≤ s then (y.symm : ι → ι)^[2 * t - s] W.d
    else if s = 0 then y.symm W.u1 else (y : ι → ι)^[s] W.g
  else
    if s = 0 then (if K = 0 then W.g else y.symm W.u1)
    else if s < t then (y : ι → ι)^[s] W.g
    else if s = 2 * t - 1 then W.ul else (y.symm : ι → ι)^[2 * t - s] W.d

/-- Order of the choices inside a window. -/
def rkW (K : Fin 3) (s : ℕ) : ℕ :=
  if K = 1 then (if t ≤ s then s - t else t + s)
  else (if s < t then s else if s = 2 * t - 1 then t else s + 1)

lemma rkW_lt (K : Fin 3) {s : ℕ} (hs : s < 2 * t) : rkW t K s < 2 * t := by
  unfold rkW; split_ifs <;> omega

lemma rkW_inj (K : Fin 3) {s s' : ℕ} (hs : s < 2 * t) (hs' : s' < 2 * t)
    (h : rkW t K s = rkW t K s') : s = s' := by
  unfold rkW at h; split_ifs at h <;> omega

/-- The row only reads the circuits of smaller order. -/
lemma row_dep (ht : 0 < t) (K : Fin 3) (c c' : ℕ → κ) (x : ι) (s : ℕ) (hs : s < 2 * t)
    (h : ∀ s' < 2 * t, rkW t K s' < rkW t K s → c s' = c' s') :
    rowW t y K (winK F t y K c x) s = rowW t y K (winK F t y K c' x) s := by
  have K3 : K = 0 ∨ K = 1 ∨ K = 2 := by
    rcases K with ⟨v, hv⟩
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  have h0 : rkW t K 0 < rkW t K s → c 0 = c' 0 := h 0 (by omega)
  have h1 : rkW t K (2 * t - 1) < rkW t K s → c (2 * t - 1) = c' (2 * t - 1) := h _ (by omega)
  rcases K3 with rfl | rfl | rfl
  · have r0 : rkW t 0 0 = 0 := by simp [rkW, ht]
    have rl : rkW t 0 (2 * t - 1) = t := by
      unfold rkW; rw [if_neg (by decide), if_neg (by omega), if_pos rfl]
    simp only [winK, if_true, rowW, winG, if_neg (show (0 : Fin 3) ≠ 1 by decide)]
    split_ifs with a b d
    · rfl
    · rfl
    · have rs : rkW t 0 s = t := by rw [d, rl]
      rw [h0 (by omega)]
    · have rs : rkW t 0 s = s + 1 := by
        unfold rkW; rw [if_neg (by decide), if_neg b, if_neg d]
      rw [h0 (by omega), h1 (by omega)]
  · simp only [winK, if_neg (show (1 : Fin 3) ≠ 0 by decide), if_true, rowW, winD]
    split_ifs with a b
    · rfl
    · have rs : rkW t 1 s = t := by
        unfold rkW; rw [if_pos rfl, if_neg a, b, add_zero]
      have rl : rkW t 1 (2 * t - 1) = t - 1 := by
        unfold rkW; rw [if_pos rfl, if_pos (by omega)]; omega
      rw [h1 (by omega)]
    · have rs : rkW t 1 s = t + s := by unfold rkW; rw [if_pos rfl, if_neg a]
      have rl : rkW t 1 (2 * t - 1) = t - 1 := by
        unfold rkW; rw [if_pos rfl, if_pos (by omega)]; omega
      have r0 : rkW t 1 0 = t := by
        unfold rkW; rw [if_pos rfl, if_neg (by omega), add_zero]
      rw [h0 (by omega), h1 (by omega)]
  · have r0 : rkW t 2 0 = 0 := by simp [rkW, ht]
    have rl : rkW t 2 (2 * t - 1) = t := by
      unfold rkW; rw [if_neg (by decide), if_neg (by omega), if_pos rfl]
    have u1 : ∀ c : ℕ → κ, (winU F t y c x).u1 = x := fun c => by
      change y (F.sg (c 0) ((F.sg (c 0)).symm (y.symm x))) = x
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [winK, if_neg (show (2 : Fin 3) ≠ 0 by decide),
      if_neg (show (2 : Fin 3) ≠ 1 by decide), rowW]
    split_ifs with a b d
    · rw [u1, u1]
    · have rs : rkW t 2 s = s := by unfold rkW; rw [if_neg (by decide), if_pos b]
      change (y : ι → ι)^[s] ((F.sg (c 0)).symm (y.symm x)) =
        (y : ι → ι)^[s] ((F.sg (c' 0)).symm (y.symm x))
      rw [h0 (by omega)]
    · have rs : rkW t 2 s = t := by rw [d, rl]
      unfold winU winG
      simp only
      rw [h0 (by omega)]
    · have rs : rkW t 2 s = s + 1 := by
        unfold rkW; rw [if_neg (by decide), if_neg b, if_neg d]
      unfold winU winG
      simp only
      rw [h0 (by omega), h1 (by omega)]

lemma winK_congr (K : Fin 3) (c c' : ℕ → κ) (x : ι) (h0 : c 0 = c' 0)
    (h1 : c (2 * t - 1) = c' (2 * t - 1)) : winK F t y K c x = winK F t y K c' x := by
  unfold winK winU winG winD
  simp only [h0, h1]

end

end Combined.Landmarks
