module

public import SteinerMaxima.Shift.Cost
public import SteinerMaxima.Shift.Words

@[expose] public section

/-! Uniform shift bounds with an optional lower bound on outstanding marks. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Shift

variable {n : ℕ}

variable {P A : ℝ} {H S : Site n} {u : Phase n} {F : Field n} {x : Fin n}
  {l : List (Fin n)} {k L : ℕ}

def Capacity (P A : ℝ) (k L : ℕ) (F : Field n) : Prop :=
  ∀ (H S : Site n), k ≤ S.card → H.card + S.card ≤ L → cost P F H S ≤ A

def Clear (S : Site n) (l : List (Fin n)) : Prop :=
  l.Nodup ∧ ∀ x ∈ l, x ∉ S

theorem Clear.split (h : Clear S (x :: l)) :
    x ∉ S ∧ Clear S l ∧ Clear (insert x S) l := by
  obtain ⟨hl,hm⟩ := h
  obtain ⟨ha,hb⟩ := List.nodup_cons.mp hl
  refine ⟨hm x (by simp), ⟨hb, fun y hy => hm y (by simp [hy])⟩, hb, ?_⟩
  intro y hy
  have he : y ≠ x := fun he => ha (he ▸ hy)
  simp [he,hm y (by simp [hy])]

theorem Capacity.raw (h : Capacity P A k L F) (hp : 1 ≤ P)
    (hu : ∀ i, ‖u i‖ ≤ 2) (hk : k = 0 ∨ k + l.length ≤ S.card)
    (hL : H.card + S.card + l.length ≤ L) :
    cost P (act (D u) l F) H S ≤ (4*P)^l.length * A := by
  induction l generalizing H S with
  | nil => simpa [Module.End.one_apply] using h H S (by omega) (by simpa using hL)
  | cons y l ih =>
    rw [act_cons,Module.End.mul_apply,List.length_cons,pow_succ',mul_assoc]
    simp only [List.length_cons] at hk hL
    apply cost_raw hp (hu y)
    · apply ih <;> omega
    · have h₁ := card_insert_le y H
      have h₂ : (S.erase y).card ≤ S.card := card_erase_le
      have h₃ := card_le_card (show S ⊆ insert y (S.erase y) by
        intro z hz
        by_cases he : z = y <;> simp [he,hz])
      have h₄ := card_insert_le y (S.erase y)
      apply ih <;> omega

theorem Capacity.clear (h : Capacity P A k L F) (hp : 1 ≤ P) (ha : 0 ≤ A)
    (hu : ∀ i, ‖u i‖ ≤ 2) (hf : Fresh u F) (hc : Clear S l) (hk : k ≤ S.card)
    (hL : H.card + S.card + l.length ≤ L) :
    cost P (act (D u) l F) H S ≤ 10^l.length * A := by
  induction l generalizing H S with
  | nil => simpa [Module.End.one_apply] using h H S hk (by simpa using hL)
  | cons y l ih =>
    rw [act_cons,Module.End.mul_apply,List.length_cons,pow_succ',mul_assoc]
    simp only [List.length_cons] at hL
    obtain ⟨hy,hc₀,hc₁⟩ := hc.split
    have hh := card_insert_le y H
    have hs := card_insert_of_notMem hy
    refine (cost_fresh (P := P) (by linarith) (hu y) (hf.word l) hy
      (A := 10^l.length * A) (B := 10^l.length * A) ?_ ?_).trans ?_
    · intro H' he
      rcases he with rfl|rfl <;> apply ih hc₀ hk <;> omega
    · exact ih hc₁ (by omega) (by omega)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hq : 2/P ≤ 2 := (div_le_iff₀ (by linarith : 0 < P)).mpr (by linarith)
    linarith [loss_le (hu y) H]

theorem Capacity.short (h : Capacity P A k L F) (hp : 1 ≤ P) (ha : 0 ≤ A)
    (hu : ∀ i, ‖u i‖ ≤ 2) (hf : Fresh u F) (hc : Clear S l) (hk : k ≤ S.card)
    (hL : H.card + S.card + l.length ≤ L) (hl : l.length ≤ 2) :
    cost P (act (D u) l F) H S ≤ 100 * A := by
  refine (h.clear hp ha hu hf hc hk hL).trans (mul_le_mul_of_nonneg_right ?_ ha)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hl).trans (by norm_num)

end Shift

end

end SteinerMaxima
