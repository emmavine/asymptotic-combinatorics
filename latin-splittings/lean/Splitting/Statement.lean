module

public import ProperPlex.Statement

@[expose] public section

/-! # Ordered partitions with no condition on the largest part

Definitions of squares, systems, plexes, partitions and counting estimates are those of
`ProperPlex.Statement`. The only change is that no part is required to be large. -/

namespace Splitting
open Finset ProperPlex

variable {m : ℕ}

/-- Admissible sizes with sum ρ, each at least αρ. -/
def Sizes (α : ℝ) (ρ : ℕ) (ok : ℕ → Prop) (k : Fin m → ℕ) : Prop :=
  (∑ i, k i) = ρ ∧ ∀ i, α * ρ ≤ (k i : ℝ) ∧ ok (k i)

/-- Main target. One threshold serves every object and every size vector.
The conclusion contains existence and a two-sided count of ordered partitions. -/
def OrderedSplittings : Prop :=
  ∀ α : ℝ, 0 < α → ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        Sizes α n (latinOK n) k → PartConclusion (latin L) ε n k) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        Sizes α ((n - 1) / 2) (steinerOK n) k →
          PartConclusion (steiner B) ε ((n - 1) / 2) k)

/-- Each large Latin square of order divisible by eight splits into four plexes
of size n / 4: every cell has one of four colours, and each colour occurs exactly
n / 4 times in each row, in each column and on each symbol. -/
def FourQuarters : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, 8 ∣ n → ∀ L : Square n, IsLatin L →
    ∃ c : Fin n × Fin n → Fin 4, Partition (latin L) (fun _ => n / 4) c

/-! ## Comparison with the theorem that has a large part -/

theorem Sizes.of_partSizes {α : ℝ} {ρ : ℕ} {ok : ℕ → Prop} {k : Fin m → ℕ}
    (h : PartSizes α ρ ok k) : Sizes α ρ ok k := ⟨h.1, h.2.1⟩

theorem partSizes_iff {α : ℝ} {ρ : ℕ} {ok : ℕ → Prop} {k : Fin m → ℕ} :
    PartSizes α ρ ok k ↔ Sizes α ρ ok k ∧ ∃ i, (1 / 3 + α) * ρ ≤ (k i : ℝ) := by
  simp only [PartSizes, Sizes, and_assoc]

/-- The new target contains the older one. -/
theorem OrderedSplittings.ordered_partitions (h : OrderedSplittings) : OrderedPartitions := by
  intro α ha m hm ε he
  obtain ⟨n₀, h₉, hn⟩ := h α ha m hm ε he
  exact ⟨n₀, h₉, fun n hle => ⟨fun L hL k hk => (hn n hle).1 L hL k (.of_partSizes hk),
    fun B hB k hk => (hn n hle).2 B hB k (.of_partSizes hk)⟩⟩

/-! ## The sizes exist, and the older theorem does not cover them -/

/-- Four equal quarters are admissible as soon as 8 divides n. -/
theorem quarters_sizes {n : ℕ} (h : 8 ∣ n) :
    Sizes (m := 4) (1 / 4) n (latinOK n) (fun _ => n / 4) := by
  obtain ⟨t, rfl⟩ := h
  have he : 8 * t / 4 = 2 * t := by omega
  refine ⟨by simp [he]; ring, fun _ => ⟨?_, Or.inr ?_⟩⟩
  · rw [he]
    push_cast
    linarith
  · rw [he]
    exact even_two_mul t

/-- No positive constant makes four equal quarters a case of the older statement. -/
theorem quarters_not_partSizes {α : ℝ} (ha : 0 < α) {t : ℕ} (ht : 0 < t) :
    ¬ PartSizes (m := 4) α (8 * t) (latinOK (8 * t)) (fun _ => 8 * t / 4) := by
  rintro ⟨_, _, _, h⟩
  have he : 8 * t / 4 = 2 * t := by omega
  have hp : (0 : ℝ) < t := by exact_mod_cast ht
  rw [he] at h
  push_cast at h
  nlinarith [mul_pos ha hp]

/-- Three parts of a system of order 18 t + 1, all equal. -/
theorem thirds_sizes (t : ℕ) :
    Sizes (m := 3) (1 / 3) ((18 * t + 1 - 1) / 2) (steinerOK (18 * t + 1)) (fun _ => 3 * t) := by
  have he : (18 * t + 1 - 1) / 2 = 9 * t := by omega
  refine ⟨by rw [he]; simp; omega, fun _ => ⟨?_, ?_⟩⟩
  · rw [he]
    push_cast
    linarith
  · exact ⟨t * (18 * t + 1), by ring⟩

/-- Four quarters follow from the main target. -/
theorem OrderedSplittings.four_quarters (h : OrderedSplittings) : FourQuarters := by
  obtain ⟨n₀, _, hn⟩ := h (1 / 4) (by norm_num) 4 (by norm_num) 1 one_pos
  exact ⟨n₀, fun n hle hd L hL => ((hn n hle).1 L hL _ (quarters_sizes hd)).1⟩

/-! ## The conclusion holds in an explicit example -/

def quarterColours : Fin 8 → Fin 8 → Fin 4 :=
  ![![3, 0, 1, 2, 0, 2, 3, 1], ![1, 3, 0, 0, 2, 2, 3, 1], ![0, 2, 1, 1, 3, 3, 0, 2],
    ![0, 3, 3, 1, 0, 1, 2, 2], ![2, 1, 2, 0, 3, 0, 1, 3], ![3, 0, 2, 2, 1, 0, 1, 3],
    ![1, 1, 0, 3, 2, 3, 2, 0], ![2, 2, 3, 3, 1, 1, 0, 0]]

/-- The addition table modulo eight splits into four plexes of size two. -/
theorem cyclic_eight : Partition (latin (fun a b : Fin 8 => a + b)) (fun _ => 8 / 4)
    (fun e => quarterColours e.1 e.2) := by
  decide +kernel

end Splitting
