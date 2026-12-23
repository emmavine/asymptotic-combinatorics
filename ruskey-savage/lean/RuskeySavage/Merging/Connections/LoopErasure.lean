module

public import Mathlib

@[expose] public section

/-!
# The lemma on disjoint connections: erasing the loops of a walk

`erase`: from a walk `f 0, …, f b` one extracts a simple path with the same ends. A piece kept at index `m` was
visited at some time `s ≥ m`, and at most `b - s` pieces follow it in the path: the distance to each end, counted
in steps, can only decrease.
-/

namespace Combined.Paths

variable {ι : Type}

theorem erase (R : ι → ι → Prop) (b : ℕ) (f : ℕ → ι) (hR : ∀ s < b, R (f s) (f (s + 1))) :
    ∃ p : List ι, p.head? = some (f 0) ∧ p.getLast? = some (f b) ∧ p.Nodup ∧ p.IsChain R ∧
      ∀ (m : ℕ) (x : ι), p[m]? = some x → ∃ s ≤ b, f s = x ∧ m ≤ s ∧ p.length ≤ m + 1 + (b - s) := by
  classical
  induction b generalizing f with
  | zero =>
    refine ⟨[f 0], rfl, rfl, by simp, by simp, fun m x h => ?_⟩
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
    have h3 : m = 0 := by simpa using h1
    subst h3
    exact ⟨0, le_rfl, by simpa using h2, le_rfl, by simp⟩
  | succ b ih =>
    obtain ⟨p, h1, h2, h3, h4, h5⟩ := ih (fun s => f (s + 1)) fun s hs => hR (s + 1) (by omega)
    have hp0 : p ≠ [] := by rintro rfl; simp at h1
    by_cases h0 : f 0 ∈ p
    · -- cut the loop that comes back to the start
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h0
      have hil : i < p.length := (List.getElem?_eq_some_iff.1 hi).1
      refine ⟨p.drop i, by rw [List.head?_drop, hi], ?_, h3.sublist (List.drop_sublist i p), h4.drop i,
        fun m x h => ?_⟩
      · rw [List.getLast?_drop, if_neg (by omega), h2]
      · rw [List.getElem?_drop] at h
        obtain ⟨s, hs, h6, h7, h8⟩ := h5 _ x h
        refine ⟨s + 1, by omega, h6, by omega, ?_⟩
        rw [List.length_drop]; omega
    · refine ⟨f 0 :: p, rfl, ?_, List.nodup_cons.2 ⟨h0, h3⟩, ?_, fun m x h => ?_⟩
      · obtain ⟨a, q, rfl⟩ := List.exists_cons_of_ne_nil hp0
        rw [List.getLast?_cons_cons, h2]
      · obtain ⟨a, q, rfl⟩ := List.exists_cons_of_ne_nil hp0
        have h6 : a = f 1 := by simpa using h1
        refine List.isChain_cons_cons.2 ⟨?_, h4⟩
        rw [h6]; exact hR 0 (by omega)
      · cases m with
        | zero =>
          refine ⟨0, by omega, by simpa using h, le_rfl, ?_⟩
          obtain ⟨s, hs, -, -, h8⟩ := h5 0 (f 1) (by rw [← List.head?_eq_getElem?]; exact h1)
          rw [List.length_cons]; omega
        | succ m =>
          rw [List.getElem?_cons_succ] at h
          obtain ⟨s, hs, h6, h7, h8⟩ := h5 m x h
          exact ⟨s + 1, by omega, h6, by omega, by rw [List.length_cons]; omega⟩

end Combined.Paths
