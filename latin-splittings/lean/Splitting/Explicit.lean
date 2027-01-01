module

public import Splitting.Main

@[expose] public section

/-! # The corollary in elementary terms -/

namespace Splitting
open Finset ProperPlex

/-- Rows, columns and symbols are spelled out. The square is a function of two variables,
bijective in each. The four colours are used n / 4 times in each row, in each column and on
each symbol. -/
theorem four_quarters_explicit : ∃ n₀ : ℕ, ∀ n ≥ n₀, 8 ∣ n → ∀ L : Fin n → Fin n → Fin n,
    (∀ a, Function.Bijective (L a)) → (∀ b, Function.Bijective fun a => L a b) →
    ∃ c : Fin n → Fin n → Fin 4, ∀ i : Fin 4,
      (∀ a, (univ.filter fun b => c a b = i).card = n / 4) ∧
      (∀ b, (univ.filter fun a => c a b = i).card = n / 4) ∧
      ∀ s, (univ.filter fun e : Fin n × Fin n => L e.1 e.2 = s ∧ c e.1 e.2 = i).card = n / 4 := by
  obtain ⟨n₀, h⟩ := four_quarters_all
  refine ⟨n₀, fun n hn hd L h₁ h₂ => ?_⟩
  obtain ⟨c, hc⟩ := h n hn hd L ⟨h₁, h₂⟩
  refine ⟨fun a b => c (a, b), fun i => ⟨fun a => ?_, fun b => ?_, fun s => ?_⟩⟩
  · refine Eq.trans ?_ (hc i (0, a))
    rw [degree, filter_filter]
    refine card_bij (fun b _ => (a, b)) ?_ ?_ ?_
    · intro b hb
      simpa [mem_latin] using hb
    · intro b _ b' _ he
      exact congrArg Prod.snd he
    · rintro ⟨a', b⟩ he
      simp only [mem_filter, mem_univ, true_and, mem_latin, label_row] at he
      obtain ⟨he, rfl⟩ := he
      exact ⟨b, by simpa using he, rfl⟩
  · refine Eq.trans ?_ (hc i (1, b))
    rw [degree, filter_filter]
    refine card_bij (fun a _ => (a, b)) ?_ ?_ ?_
    · intro a ha
      simpa [mem_latin] using ha
    · intro a _ a' _ he
      exact congrArg Prod.fst he
    · rintro ⟨a, b'⟩ he
      simp only [mem_filter, mem_univ, true_and, mem_latin, label_col] at he
      obtain ⟨he, rfl⟩ := he
      exact ⟨a, by simpa using he, rfl⟩
  · refine Eq.trans ?_ (hc i (2, s))
    rw [degree, filter_filter]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_latin, label_sym]
    exact and_comm

end Splitting
