module

public import ProperPlex.Selection.Dissociated
public import ProperPlex.Selection.Energy
public import ProperPlex.Selection.Exceptional
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ}

structure Stage (V E : Type) (r : ℕ) where
  S : Finset (Fin r)
  θ : Fin r → V → ℝ
  X : Finset V
  B : Finset E

namespace Stage

variable (s : Stage V E r)

def rows (A : E → Finset V) (s : Stage V E r) (i : Fin r) : E → ℝ :=
  residual A (s.θ i)

theorem lifts (A : E → Finset V) : ∀ i, Lifts A (s.θ i) (s.rows A i) :=
  fun i => residual_lifts _ _

def idx (A : E → Finset V) (q : ℕ) (s : Stage V E r) : ℕ :=
  s.S.card * (r+1) + relDim A q (retained A s.X s.B) (s.rows A)

theorem idx_dim (A : E → Finset V) (q : ℕ) :
    relDim A q (retained A s.X s.B) (s.rows A) ≤ r := by
  simpa only [Fintype.card_fin] using relDim_le A q (retained A s.X s.B) (s.rows A)

theorem idx_bound (A : E → Finset V) (q : ℕ) (hr : 48 ≤ r) : s.idx A q < r^3 := by
  have hc : s.S.card ≤ r := by simpa using card_le_univ s.S
  calc
    _ ≤ r * (r+1) + r := Nat.add_le_add (Nat.mul_le_mul_right _ hc) (s.idx_dim A q)
    _ < 4*r^2 := by nlinarith
    _ ≤ r * r^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

structure Valid (C : ℝ) (n q : ℕ) (A : E → Finset V) (Γ : Gauges A ok)
    (s : Stage V E r) : Prop where
  apart : Dissociated C n A Γ s.θ s.S
  bounded : ∀ i ∈ s.S, energy A (s.θ i) ≤ (r : ℝ)^53
  small : ∀ i ∈ s.S, ∀ e ∈ active A s.X, |s.rows A i e| ≤ 1/(r : ℝ)^8
  letter : s.X.card ≤ s.idx A q * r^21
  cell : s.B.card ≤ s.idx A q * (16 * n * r^10)
  included : crowded A n r s.B ⊆ s.X

def start (V E : Type) (r : ℕ) : Stage V E r := ⟨∅,0,∅,∅⟩

theorem start_valid (C : ℝ) (n q : ℕ) (A : E → Finset V) (Γ : Gauges A ok) (r : ℕ) :
    (start V E r).Valid C n q A Γ := by
  constructor
  · intro I hI J hJ hne
    exact (hne ((subset_empty.mp hI).trans (subset_empty.mp hJ).symm)).elim
  · simp [start]
  · simp [start]
  · simp [start]
  · simp [start]
  · intro v hv
    simp [start,crowded,degree] at hv

variable {s : Stage V E r}

theorem Valid.letter_bound (h : s.Valid C n q A Γ) (hr : 48 ≤ r) : s.X.card ≤ r^24 := by
  apply h.letter.trans
  rw [show r^24 = r^3 * r^21 by ring]
  exact Nat.mul_le_mul_right _ (s.idx_bound A q hr).le

theorem Valid.cell_bound (h : s.Valid C n q A Γ) (hr : 48 ≤ r) :
    s.B.card ≤ r^3 * (16 * n * r^10) :=
  h.cell.trans (Nat.mul_le_mul_right _ (s.idx_bound A q hr).le)

theorem Valid.free (h : s.Valid C n q A Γ) (hp : SmallPacking C c n A Γ)
    (hs : 2 * n < 2 ^ r) (he : (r : ℝ)^55 ≤ c*n) : ∃ i, i ∉ s.S := by
  have hh := h.apart.bound hp (Fintype.card_fin r) h.bounded he
  by_contra! hfull
  have hf : s.S = univ := eq_univ_of_forall hfull
  rw [hf,card_univ,Fintype.card_fin] at hh
  omega

theorem active_anti {X Y : Finset V} (h : X ⊆ Y) : active A Y ⊆ active A X :=
  fun _ he => mem_active.mpr fun hs => mem_active.mp he (hs.trans h)

theorem maximal (C : ℝ) (n q : ℕ) (A : E → Finset V) (Γ : Gauges A ok)
    (hr : 48 ≤ r) :
    ∃ s : Stage V E r, s.Valid C n q A Γ ∧
      ∀ t : Stage V E r, t.Valid C n q A Γ → t.idx A q ≤ s.idx A q := by
  classical
  let T := (range (r^3)).filter fun j =>
    ∃ s : Stage V E r, s.Valid C n q A Γ ∧ s.idx A q = j
  have hn : T.Nonempty := by
    let x := start V E r
    exact ⟨x.idx A q,mem_filter.mpr ⟨mem_range.mpr (x.idx_bound A q hr), x,
      start_valid C n q A Γ r,rfl⟩⟩
  obtain ⟨s,h,he⟩ := (mem_filter.mp (max'_mem T hn)).2
  refine ⟨s,h,fun t ht => ?_⟩
  rw [he]
  exact le_max' T _ (mem_filter.mpr ⟨mem_range.mpr (t.idx_bound A q hr),t,ht,rfl⟩)

end Stage

end

end ProperPlex.Selection
