module

public import ProperPlex.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace ProperPlex
open Finset

variable {V E R : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {A : E → Finset V} {ρ k : ℕ} {s : Finset E}

def star (A : E → Finset V) (v : V) : Finset E :=
  univ.filter fun e => v ∈ A e

@[simp] theorem mem_star {e : E} {v : V} : e ∈ star A v ↔ v ∈ A e := by
  simp [star]

def triples (A : E → Finset V) : Prop := ∀ e, (A e).card = 3

def regular (A : E → Finset V) (ρ : ℕ) : Prop := ∀ v, (star A v).card = ρ

theorem regular.full (h : regular A ρ) : Plex A ρ univ := h

section Sums

variable [AddCommMonoid R]

def cellSum (A : E → Finset V) (f : V → R) (e : E) : R :=
  ∑ v ∈ A e, f v

def starSum (A : E → Finset V) (f : E → R) (v : V) : R :=
  ∑ e ∈ star A v, f e

theorem swap_incidence (A : E → Finset V) (s : Finset E) (f : E → V → R) :
    ∑ e ∈ s, ∑ v ∈ A e, f e v =
      ∑ v, ∑ e ∈ s with v ∈ A e, f e v := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter, filter_mem_eq_of_subset (subset_univ _)]

theorem swap_stars (A : E → Finset V) (f : E → V → R) :
    ∑ v, ∑ e ∈ star A v, f e v =
      ∑ e, ∑ v ∈ A e, f e v :=
  (swap_incidence A univ f).symm

theorem Plex.sum_letters (h : Plex A k s) (f : V → R) :
    ∑ e ∈ s, cellSum A f e = k • ∑ v, f v := by
  unfold cellSum
  rw [swap_incidence A s (fun _ v => f v), smul_sum]
  exact sum_congr rfl fun v _ => (sum_const _).trans (by rw [show
    (s.filter fun e => v ∈ A e).card = k from h v])

theorem triples.sum_stars (h : triples A) (f : E → R) :
    ∑ v, starSum A f v = 3 • ∑ e, f e := by
  unfold starSum
  rw [swap_stars A (fun e _ => f e), smul_sum]
  exact sum_congr rfl fun e _ => by rw [sum_const, h e]

end Sums

theorem Plex.size (h : Plex A k s) (hA : triples A) :
    3 * s.card = k * Fintype.card V := by
  have he := h.sum_letters (fun _ => (1 : ℕ))
  unfold triples at hA
  simpa [cellSum, hA, sum_const, mul_comm] using he

theorem regular.size (h : regular A ρ) (hA : triples A) :
    3 * Fintype.card E = ρ * Fintype.card V := by
  simpa using h.full.size hA

theorem degree_complement [DecidableEq E] (A : E → Finset V) (s : Finset E) (v : V) :
    degree A (univ \ s) v = (star A v).card - degree A s v := by
  have he : (univ \ s).filter (fun e => v ∈ A e) =
      star A v \ (s.filter fun e => v ∈ A e) := by
    ext e
    simp only [mem_filter, mem_sdiff, mem_univ, mem_star]
    tauto
  unfold degree
  rw [he, card_sdiff_of_subset]
  intro e he'
  exact mem_star.mpr (mem_filter.mp he').2

theorem Plex.complement [DecidableEq E] (h : Plex A k s) (hr : regular A ρ) :
    Plex A (ρ - k) (univ \ s) := by
  intro v
  rw [degree_complement, hr v, h v]

theorem triples.steiner_card {n : ℕ} {B : System n} (h : IsSteiner B) :
    triples (steiner B) := fun e => h.1 _ e.property

theorem steiner_obstruction : SteinerObstruction := by
  intro n B hB k s h
  have hs : 3 * s.card = k * n := by simpa using h.size (triples.steiner_card hB)
  exact ⟨hs, s.card, hs.symm⟩

end ProperPlex
