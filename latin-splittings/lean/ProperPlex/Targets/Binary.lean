module

public import ProperPlex.Targets.Regular
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProperPlex
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ k : ℕ}

def twoSizes (ρ k : ℕ) (i : Fin 2) := if i = 0 then k else ρ - k

@[simp] theorem twoSizes_zero (ρ k : ℕ) : twoSizes ρ k 0 = k := rfl
@[simp] theorem twoSizes_one (ρ k : ℕ) : twoSizes ρ k 1 = ρ - k := rfl

def mark (s : Finset E) (e : E) : Fin 2 := if e ∈ s then 0 else 1

def zeroFibre (c : E → Fin 2) : Finset E := univ.filter fun e => c e = 0

@[simp] theorem mark_zero (s : Finset E) : zeroFibre (mark s) = s := by
  ext e
  simp [zeroFibre, mark]

@[simp] theorem mark_one (s : Finset E) :
    (univ.filter fun e => mark s e = 1) = univ \ s := by
  ext e
  simp [mark]

@[simp] theorem zero_mark (c : E → Fin 2) : mark (zeroFibre c) = c := by
  funext e
  simp only [mark, zeroFibre, mem_filter, mem_univ, true_and]
  split <;> omega

theorem Plex.mark_partition {s : Finset E} (h : Plex A k s) (hr : regular A ρ) :
    Partition A (twoSizes ρ k) (mark s) := by
  intro i
  fin_cases i
  · change Plex A k (zeroFibre (mark s))
    rwa [mark_zero]
  · change Plex A (ρ - k) (univ.filter fun e => mark s e = 1)
    rw [mark_one]
    exact h.complement hr

theorem Partition.zero_plex {c : E → Fin 2} (h : Partition A (twoSizes ρ k) c) :
    Plex A k (zeroFibre c) := h 0

theorem binary_count (hr : regular A ρ) (k : ℕ) :
    partitionCount A (twoSizes ρ k) = plexCount A k := by
  unfold partitionCount plexCount
  apply card_bij (fun c _ => zeroFibre c)
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _, Partition.zero_plex (mem_filter.mp hc).2⟩
  · intro c _ c' _ he
    simpa using congrArg mark he
  · intro s hs
    exact ⟨mark s, mem_filter.mpr ⟨mem_univ _, Plex.mark_partition (mem_filter.mp hs).2 hr⟩,
      mark_zero s⟩

theorem binary_entropy (hρ : 0 < ρ) (hk : k ≤ ρ) :
    entropy ρ (twoSizes ρ k) = binaryEntropy ρ k := by
  have hn : (ρ : ℝ) ≠ 0 := by positivity
  simp only [entropy, binaryEntropy, Fin.sum_univ_two, twoSizes_zero, twoSizes_one,
    Nat.cast_sub hk, sub_div, div_self hn]

theorem PartConclusion.binary {ε : ℝ} (h : PartConclusion A ε ρ (twoSizes ρ k))
    (hr : regular A ρ) (hρ : 0 < ρ) (hk : k ≤ ρ) : PlexConclusion A ε ρ k := by
  obtain ⟨⟨c,hc⟩,he⟩ := h
  rw [binary_entropy hρ hk, binary_count hr] at he
  exact ⟨⟨_,hc.zero_plex⟩, he⟩

section Sizes

variable {α : ℝ}

theorem Dense.le (h : Dense α ρ k) (hα : 0 < α) : k ≤ ρ := by
  have hl := h.2.trans (mul_le_of_le_one_left (by positivity) (show 1 - α ≤ 1 by linarith))
  exact_mod_cast hl

theorem Dense.two (h : Dense α ρ k) (hα : 0 < α)
    {ok : ℕ → Prop} (hu : ok k) (hv : ok (ρ - k)) :
    PartSizes (min α (1/7)) ρ ok (twoSizes ρ k) := by
  have hk := h.le hα
  have h₁ := min_le_left α ((1:ℝ)/7)
  have h₂ := min_le_right α ((1:ℝ)/7)
  have hc : ((ρ-k : ℕ) : ℝ) = ρ - (k : ℝ) := Nat.cast_sub hk
  have h₃ : (1 / 3 + min α (1 / 7)) * ρ ≤ (ρ : ℝ) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) ρ)]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two, twoSizes_zero, twoSizes_one]
    omega
  · intro i
    fin_cases i
    · exact ⟨(mul_le_mul_of_nonneg_right h₁ (by positivity)).trans h.1, hu⟩
    · refine ⟨?_, hv⟩
      change min α (1/7) * ρ ≤ ((ρ-k : ℕ) : ℝ)
      rw [hc]
      apply (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
      linarith [h.2]
  · by_cases hf : (ρ : ℝ) / 2 ≤ k
    · exact ⟨0,h₃.trans hf⟩
    · refine ⟨1, ?_⟩
      rw [twoSizes_one,hc]
      linarith

end Sizes

end ProperPlex
