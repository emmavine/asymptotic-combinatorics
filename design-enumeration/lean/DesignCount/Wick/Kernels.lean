module

public import DesignCount.Wick.Sums

@[expose] public section

/-!
# Localization on a common pair

`Local A U δ` lists the properties of the projection for triples: `U` is close to
`δ A Aᵀ`, where `A` is the incidence matrix between blocks and pairs, and `U A = A`. In a sum over
blocks an entry of `U` can be replaced by the entry of `δ A Aᵀ`, which forces a common pair. So each of
the sums `quartSum`, `tri3`, `ring4`, `full4` is `3 δ³` per block, up to `O(δ⁴)`.
-/

namespace DesignCount

open Finset

variable {β α : Type} [Fintype β] [Fintype α] [DecidableEq β] [DecidableEq α]

/-- Blocks, pairs, and a projection close to `δ A Aᵀ`. -/
structure Local (A : β → α → ℝ) (U : β → β → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  bit : ∀ B a, A B a = 0 ∨ A B a = 1
  symm : ∀ B C, U B C = U C B
  diag : ∀ B, U B B = 3 * δ
  square : ∀ B C, ∑ D, U B D * U D C = U B C
  fix : ∀ B a, ∑ D, U B D * A D a = A B a
  entry : ∀ B C, |U B C| ≤ 3 * δ
  near : ∀ B C, |U B C - δ * ∑ a, A B a * A C a| ≤ 4 * δ ^ 2
  mass : ∀ B, ∑ C, |U B C| ≤ 9
  three : ∀ B, ∑ a, A B a = 3
  degree : ∀ a, ∑ B, A B a = δ⁻¹
  meet : ∀ B C, B ≠ C → ∑ a, A B a * A C a ≤ 1
  join : ∀ a b, a ≠ b → ∑ B, A B a * A B b ≤ 1

namespace Local

variable {A : β → α → ℝ} {U : β → β → ℝ} {δ : ℝ} (L : Local A U δ)

/-- The approximation of the projection. -/
def near' (A : β → α → ℝ) (δ : ℝ) (B C : β) : ℝ := δ * ∑ a, A B a * A C a

include L

theorem nonneg (B : β) (a : α) : 0 ≤ A B a := by rcases L.bit B a with h | h <;> rw [h]; norm_num

theorem near_nonneg (B C : β) : 0 ≤ near' A δ B C :=
  mul_nonneg L.pos.le (sum_nonneg fun a _ => mul_nonneg (L.nonneg B a) (L.nonneg C a))

theorem near_symm (B C : β) : near' A δ B C = near' A δ C B := by
  unfold near'; congr 1; exact sum_congr rfl fun a _ => mul_comm _ _

theorem near_line (B : β) : ∑ C, near' A δ B C = 3 := by
  unfold near'
  rw [← mul_sum, sum_comm]
  simp only [← mul_sum, L.degree, ← sum_mul, L.three]
  have := L.pos.ne'
  field_simp

theorem near_diag (B : β) : near' A δ B B = 3 * δ := by
  have : ∀ a, A B a * A B a = A B a := fun a => by rcases L.bit B a with h | h <;> rw [h] <;> norm_num
  unfold near'; simp only [this, L.three]; ring

theorem near_le (B C : β) : near' A δ B C ≤ 3 * δ := by
  rw [← L.near_diag B]
  unfold near'
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) L.pos.le
  rcases L.bit B a with h | h <;> rcases L.bit C a with h' | h' <;> rw [h, h'] <;> norm_num

theorem near_pair {B C : β} (hBC : B ≠ C) {a : α} (hB : A B a = 1) (hC : A C a = 1) :
    near' A δ B C = δ := by
  have h₁ : (1 : ℝ) ≤ ∑ b, A B b * A C b := by
    have := single_le_sum (f := fun b => A B b * A C b)
      (fun b _ => mul_nonneg (L.nonneg B b) (L.nonneg C b)) (mem_univ a)
    simpa [hB, hC] using this
  unfold near'
  rw [le_antisymm (L.meet B C hBC) h₁, mul_one]

theorem sq_line (B : β) : ∑ C, U B C ^ 2 = 3 * δ := by
  rw [← L.diag B, ← L.square B B]
  exact sum_congr rfl fun C _ => by rw [L.symm C B, sq]

/-- A weighted sum is at most the bound of one factor times the sum of the other. -/
theorem weigh {f g : β → ℝ} {c s : ℝ} (hc : 0 ≤ c) (hf : ∀ D, |f D| ≤ c) (hg : ∑ D, |g D| ≤ s) :
    |∑ D, f D * g D| ≤ c * s := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ D, c * |g D| := sum_le_sum fun D _ => by rw [abs_mul]; gcongr; exact hf D
    _ = c * ∑ D, |g D| := by rw [mul_sum]
    _ ≤ _ := by gcongr

/-- Two entries of the approximation localize on a common pair. -/
theorem localize {g : β → ℝ} {Γ : ℝ} (hΓ : 0 ≤ Γ) (hg : ∀ D, |g D| ≤ Γ) (B C : β) :
    |∑ D, near' A δ B D * near' A δ D C * g D -
      δ ^ 2 * ∑ a, A B a * A C a * ∑ D, A D a * g D| ≤ 9 * δ ^ 2 * Γ := by
  have e₁ : ∑ D, near' A δ B D * near' A δ D C * g D =
      δ ^ 2 * ∑ a, ∑ b, A B a * A C b * ∑ D, A D a * A D b * g D := by
    unfold near'
    simp only [mul_sum, sum_mul]
    rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
    refine (sum_congr rfl fun b _ => sum_comm).trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun D _ => by ring
  have e₂ : ∀ a, A B a * A C a * ∑ D, A D a * g D =
      ∑ b, A B a * A C b * (if a = b then ∑ D, A D a * g D else 0) := by
    intro a; simp
  rw [e₁, sum_congr rfl fun a _ => e₂ a, ← mul_sub, ← sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ δ ^ 2)]
  have h : ∀ a b, |∑ D, A D a * A D b * g D - (if a = b then ∑ D, A D a * g D else 0)| ≤ Γ := by
    intro a b
    split_ifs with hab
    · subst hab
      have : ∀ D, A D a * A D a * g D = A D a * g D := fun D => by
        rcases L.bit D a with h | h <;> rw [h] <;> ring
      simp only [this, sub_self, abs_zero]; exact hΓ
    · rw [sub_zero]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ D, A D a * A D b * Γ := sum_le_sum fun D _ => by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (L.nonneg D a) (L.nonneg D b))]
            exact mul_le_mul_of_nonneg_left (hg D) (mul_nonneg (L.nonneg D a) (L.nonneg D b))
        _ = (∑ D, A D a * A D b) * Γ := by rw [sum_mul]
        _ ≤ 1 * Γ := by gcongr; exact L.join a b hab
        _ = Γ := one_mul _
  have h' : |∑ a, (∑ b, A B a * A C b * ∑ D, A D a * A D b * g D -
      ∑ b, A B a * A C b * (if a = b then ∑ D, A D a * g D else 0))| ≤ 9 * Γ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ a, ∑ b, A B a * A C b * Γ := sum_le_sum fun a _ => by
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (L.nonneg B a) (L.nonneg C b))]
          exact mul_le_mul_of_nonneg_left (h a b) (mul_nonneg (L.nonneg B a) (L.nonneg C b))
      _ = 9 * Γ := by simp only [← sum_mul, ← mul_sum, L.three]; norm_num
  calc _ ≤ δ ^ 2 * (9 * Γ) := by gcongr
    _ = _ := by ring

theorem abs_near (B : β) : ∑ D, |near' A δ B D| = 3 := by
  rw [← L.near_line B]; exact sum_congr rfl fun D _ => abs_of_nonneg (L.near_nonneg B D)

theorem abs_sq (B : β) : ∑ D, |U B D ^ 2| = 3 * δ := by
  rw [← L.sq_line B]; exact sum_congr rfl fun D _ => abs_of_nonneg (sq_nonneg _)

theorem fix' (B : β) (a : α) : ∑ D, A D a * U D B = A B a := by
  rw [← L.fix B a]; exact sum_congr rfl fun D _ => by rw [L.symm D B, mul_comm]

/-- **The product of the projection with its entrywise square.** -/
theorem product (B C : β) : |∑ D, U B D * U D C ^ 2 - δ * near' A δ B C| ≤ 75 * δ ^ 3 := by
  have hδ := L.pos
  have h₁ : |∑ D, (U B D - near' A δ B D) * U D C ^ 2| ≤ 4 * δ ^ 2 * (3 * δ) :=
    L.weigh (by positivity) (fun D => L.near B D) (by
      rw [← L.abs_sq C]; exact (sum_congr rfl fun D _ => by rw [L.symm]).le)
  have h₂ : |∑ D, (U D C - near' A δ D C) * U D C * near' A δ B D| ≤ 4 * δ ^ 2 * (3 * δ) * 3 :=
    L.weigh (by positivity) (fun D => by
      rw [abs_mul]; exact mul_le_mul (L.near D C) (L.entry D C) (abs_nonneg _) (by positivity))
      (L.abs_near B).le
  have h₃ := L.localize (g := fun D => U D C) (by positivity) (fun D => L.entry D C) B C
  simp only [L.fix'] at h₃
  have e : ∑ a, A B a * A C a * A C a = ∑ a, A B a * A C a := sum_congr rfl fun a _ => by
    rcases L.bit C a with h | h <;> rw [h] <;> ring
  rw [e] at h₃
  have e' : ∑ D, U B D * U D C ^ 2 - δ * near' A δ B C =
      ∑ D, (U B D - near' A δ B D) * U D C ^ 2 +
      ∑ D, (U D C - near' A δ D C) * U D C * near' A δ B D +
      (∑ D, near' A δ B D * near' A δ D C * U D C - δ ^ 2 * ∑ a, A B a * A C a) := by
    rw [← add_sub_assoc, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun D _ => by ring
    · unfold near'; ring
  rw [e']
  refine (abs_add_three _ _ _).trans ?_
  calc _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- On the blocks which contain a given pair the projection is almost constant. -/
theorem constant {g : β → ℝ} {c s : ℝ} (hc : ∀ D, |g D| ≤ c) (hs : ∑ D, |g D| ≤ s) {C : β} {a : α}
    (hC : A C a = 1) :
    |∑ D, A D a * (g D * U C D) - δ * ∑ D, A D a * g D| ≤ 4 * δ ^ 2 * s + 2 * δ * c := by
  have hδ := L.pos
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ D, |A D a * (g D * U C D) - δ * (A D a * g D)| ≤
      4 * δ ^ 2 * |g D| + if D = C then 2 * δ * c else 0 := by
    intro D
    rw [show A D a * (g D * U C D) - δ * (A D a * g D) = A D a * ((U C D - δ) * g D) by ring, abs_mul]
    rcases L.bit D a with h | h
    · rw [h, abs_zero, zero_mul]
      have : 0 ≤ c := (abs_nonneg _).trans (hc D)
      split_ifs <;> positivity
    · rw [h, abs_one, one_mul, abs_mul]
      split_ifs with hD
      · subst hD
        rw [L.diag, show 3 * δ - δ = 2 * δ by ring, abs_of_pos (by positivity)]
        have := mul_le_mul_of_nonneg_left (hc D) (by positivity : 0 ≤ 2 * δ)
        have : 0 ≤ 4 * δ ^ 2 * |g D| := by positivity
        linarith
      · have := L.near C D
        rw [show δ * ∑ a, A C a * A D a = near' A δ C D from rfl, L.near_pair (Ne.symm hD) hC h] at this
        rw [add_zero]; gcongr
  refine (sum_le_sum fun D _ => hb D).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq' univ C, if_pos (mem_univ _)]
  gcongr

theorem local_line (B : β) (a : α) : ∑ D, A D a * U B D = A B a := by
  rw [← L.fix B a]; exact sum_congr rfl fun D _ => mul_comm _ _

/-- Two entries on the blocks which contain a given pair. -/
theorem local_two (B : β) {C : β} {a : α} (hB : A B a = 1) (hC : A C a = 1) :
    |∑ D, A D a * (U B D * U C D) - δ| ≤ 42 * δ ^ 2 := by
  have h := L.constant (g := U B) (L.entry B) (L.mass B) hC
  rw [L.local_line, hB, mul_one] at h
  refine h.trans (le_of_eq ?_); ring

/-- **Fourth powers.** -/
theorem quart_row (B : β) : |∑ C, U B C ^ 4 - 3 * δ ^ 3| ≤ 279 * δ ^ 4 := by
  have hδ := L.pos
  have h₁ : |∑ D, (U B D - near' A δ B D) * (U B D + near' A δ B D) * U B D ^ 2| ≤
      4 * δ ^ 2 * (6 * δ) * (3 * δ) :=
    L.weigh (by positivity) (fun D => by
      rw [abs_mul]
      refine mul_le_mul (L.near B D) ?_ (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (L.near_nonneg B D)]
      linarith [L.entry B D, L.near_le B D]) (L.abs_sq B).le
  have h₂ := L.localize (g := fun D => U B D ^ 2) (Γ := 9 * δ ^ 2) (by positivity) (fun D => by
    rw [abs_pow, show 9 * δ ^ 2 = (3 * δ) ^ 2 by ring]; gcongr; exact L.entry B D) B B
  have h₃ : |∑ a, A B a * A B a * (∑ D, A D a * U B D ^ 2 - δ)| ≤ 3 * (42 * δ ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← L.three B, sum_mul]
    refine sum_le_sum fun a _ => ?_
    rcases L.bit B a with h | h
    · rw [h]; simp
    · rw [h, one_mul, one_mul, one_mul]
      simpa only [sq] using L.local_two B h h
  have e : ∑ a, A B a * A B a = 3 := by
    rw [← L.three B]; exact sum_congr rfl fun a _ => by rcases L.bit B a with h | h <;> rw [h] <;> ring
  have e' : ∑ C, U B C ^ 4 - 3 * δ ^ 3 =
      ∑ D, (U B D - near' A δ B D) * (U B D + near' A δ B D) * U B D ^ 2 +
      (∑ D, near' A δ B D * near' A δ D B * U B D ^ 2 -
        δ ^ 2 * ∑ a, A B a * A B a * ∑ D, A D a * U B D ^ 2) +
      δ ^ 2 * ∑ a, A B a * A B a * (∑ D, A D a * U B D ^ 2 - δ) := by
    have e₁ : ∑ a, A B a * A B a * (∑ D, A D a * U B D ^ 2 - δ) =
        ∑ a, A B a * A B a * ∑ D, A D a * U B D ^ 2 - 3 * δ := by
      rw [← e, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun a _ => by ring
    have e₂ : ∑ C, U B C ^ 4 =
        ∑ D, (U B D - near' A δ B D) * (U B D + near' A δ B D) * U B D ^ 2 +
        ∑ D, near' A δ B D * near' A δ D B * U B D ^ 2 := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun D _ => by rw [L.near_symm D B]; ring
    rw [e₁, e₂]; ring
  rw [e']
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul (δ ^ 2), abs_of_pos (by positivity : 0 < δ ^ 2)]
  calc _ ≤ _ := add_le_add (add_le_add h₁ h₂) (mul_le_mul_of_nonneg_left h₃ (by positivity))
    _ = _ := by ring

/-- Third powers, at the first order. -/
theorem cube_row (B : β) : |∑ C, U B C ^ 3 - 3 * δ ^ 2| ≤ 75 * δ ^ 3 := by
  have h := L.product B B
  rw [L.near_diag] at h
  have e : ∑ D, U B D * U D B ^ 2 = ∑ C, U B C ^ 3 :=
    sum_congr rfl fun D _ => by rw [L.symm D B]; ring
  rw [e] at h
  convert h using 2; ring

/-- Two blocks have no common pair, or exactly one, or they are equal. -/
theorem meet_cases {B C : β} (h : B ≠ C) :
    ∑ a, A B a * A C a = 0 ∨ ∑ a, A B a * A C a = 1 := by
  by_cases h' : ∃ a, A B a = 1 ∧ A C a = 1
  · obtain ⟨a, hB, hC⟩ := h'
    right
    have := L.near_pair h hB hC
    unfold near' at this
    have hδ := L.pos.ne'
    field_simp at this
    exact this
  · left
    refine sum_eq_zero fun a _ => ?_
    rcases L.bit B a with hB | hB
    · rw [hB, zero_mul]
    · rcases L.bit C a with hC | hC
      · rw [hC, mul_zero]
      · exact absurd ⟨a, hB, hC⟩ h'

/-- Third powers, at the second order: only the blocks with a common pair count. -/
theorem cube_refined (B : β) : |∑ C, U B C ^ 3 -
    (∑ a, A B a * ∑ C, A C a * U B C ^ 3 - 2 * (3 * δ) ^ 3)| ≤ 144 * δ ^ 4 := by
  have hδ := L.pos
  have h₁ : |∑ C, ((1 + (if C = B then 2 else 0) - ∑ a, A B a * A C a) * U B C ^ 2) * U B C| ≤
      (4 * δ ^ 2) ^ 2 * 9 := by
    refine L.weigh (by positivity) (fun C => ?_) (L.mass B)
    rw [abs_mul, abs_pow]
    split_ifs with h
    · subst h
      have : ∑ a, A C a * A C a = 3 := by
        rw [← L.three C]
        exact sum_congr rfl fun a _ => by rcases L.bit C a with h | h <;> rw [h] <;> ring
      rw [this]; norm_num; positivity
    · rcases L.meet_cases (Ne.symm h) with h' | h'
      · have := L.near B C
        rw [h', mul_zero, sub_zero] at this
        rw [h']; norm_num; rw [← sq_abs]; gcongr
      · rw [h']; norm_num; positivity
  have e : ∑ C, U B C ^ 3 - (∑ a, A B a * ∑ C, A C a * U B C ^ 3 - 2 * (3 * δ) ^ 3) =
      ∑ C, ((1 + (if C = B then 2 else 0) - ∑ a, A B a * A C a) * U B C ^ 2) * U B C := by
    have e₁ : ∑ a, A B a * ∑ C, A C a * U B C ^ 3 = ∑ C, (∑ a, A B a * A C a) * U B C ^ 3 := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun C _ => sum_congr rfl fun a _ => by ring
    have e₂ : ∑ C, (if C = B then 2 else 0) * U B C ^ 3 = 2 * (3 * δ) ^ 3 := by
      simp [L.diag]
    rw [e₁, ← e₂, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun C _ => by ring
  rw [e]
  exact h₁.trans (le_of_eq (by ring))

/-- **The triangle.** -/
theorem tri_row (B : β) : |∑ C, ∑ D, U B C ^ 2 * U B D ^ 2 * U C D - 3 * δ ^ 3| ≤ 312 * δ ^ 4 := by
  have hδ := L.pos
  have h₁ : |∑ C, (∑ D, U C D * U D B ^ 2 - δ * near' A δ C B) * U B C ^ 2| ≤
      75 * δ ^ 3 * (3 * δ) := L.weigh (by positivity) (fun C => L.product C B) (L.abs_sq B).le
  have h₂ : |∑ C, (U B C - near' A δ B C) * U B C ^ 2| ≤ 4 * δ ^ 2 * (3 * δ) :=
    L.weigh (by positivity) (L.near B) (L.abs_sq B).le
  have h₃ := L.cube_row B
  have e : ∑ C, ∑ D, U B C ^ 2 * U B D ^ 2 * U C D - 3 * δ ^ 3 =
      ∑ C, (∑ D, U C D * U D B ^ 2 - δ * near' A δ C B) * U B C ^ 2 +
      δ * (∑ C, U B C ^ 3 - 3 * δ ^ 2) -
      δ * ∑ C, (U B C - near' A δ B C) * U B C ^ 2 := by
    have e₁ : ∀ C, ∑ D, U B C ^ 2 * U B D ^ 2 * U C D =
        (∑ D, U C D * U D B ^ 2 - δ * near' A δ C B) * U B C ^ 2 + δ * U B C ^ 3 -
          δ * ((U B C - near' A δ B C) * U B C ^ 2) := by
      intro C
      have : ∑ D, U B C ^ 2 * U B D ^ 2 * U C D = (∑ D, U C D * U D B ^ 2) * U B C ^ 2 := by
        rw [sum_mul]; exact sum_congr rfl fun D _ => by rw [L.symm D B]; ring
      rw [this, L.near_symm C B]; ring
    simp only [e₁, sum_sub_distrib, sum_add_distrib, ← mul_sum]; ring
  rw [e]
  have t₁ : |δ * (∑ C, U B C ^ 3 - 3 * δ ^ 2)| ≤ δ * (75 * δ ^ 3) := by
    rw [abs_mul, abs_of_pos hδ]; gcongr
  have t₂ : |δ * ∑ C, (U B C - near' A δ B C) * U B C ^ 2| ≤ δ * (4 * δ ^ 2 * (3 * δ)) := by
    rw [abs_mul, abs_of_pos hδ]; gcongr
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  calc _ ≤ _ := add_le_add (add_le_add h₁ t₁) t₂
    _ = _ := by ring

/-- **The cycle.** -/
theorem ring_row (B : β) : |∑ C, ∑ D, ∑ E, U B C ^ 2 * U C D * U D E ^ 2 * U B E - 3 * δ ^ 3| ≤
    2298 * δ ^ 4 := by
  have hδ := L.pos
  set N : β → β → ℝ := fun X Y => ∑ D, U X D * U D Y ^ 2 with hN
  have e₀ : ∑ C, ∑ D, ∑ E, U B C ^ 2 * U C D * U D E ^ 2 * U B E = ∑ D, N D B * N B D := by
    rw [sum_comm]
    refine sum_congr rfl fun D _ => ?_
    simp only [hN, sum_mul_sum]
    refine sum_congr rfl fun C _ => sum_congr rfl fun E _ => ?_
    rw [L.symm C B, L.symm C D, L.symm E D]; ring
  have mN : ∑ D, |N B D| ≤ 27 * δ := by
    calc _ ≤ ∑ D, ∑ F, |U B F| * U F D ^ 2 := sum_le_sum fun D _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_congr rfl fun F _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (U F D))]).le
      _ = (∑ F, |U B F|) * (3 * δ) := by
          rw [sum_comm, sum_mul]; exact sum_congr rfl fun F _ => by rw [← mul_sum, L.sq_line]
      _ ≤ 9 * (3 * δ) := by gcongr; exact L.mass B
      _ = _ := by ring
  have h₁ : |∑ D, (N D B - δ * near' A δ D B) * N B D| ≤ 75 * δ ^ 3 * (27 * δ) :=
    L.weigh (by positivity) (fun D => L.product D B) mN
  have h₂ : |∑ D, (N B D - δ * near' A δ B D) * near' A δ B D| ≤ 75 * δ ^ 3 * 3 :=
    L.weigh (by positivity) (fun D => L.product B D) (L.abs_near B).le
  have h₃ : |∑ D, (U B D - near' A δ B D) * near' A δ B D| ≤ 4 * δ ^ 2 * 3 :=
    L.weigh (by positivity) (L.near B) (L.abs_near B).le
  have h₄ : |∑ D, (U B D - near' A δ B D) * U B D| ≤ 4 * δ ^ 2 * 9 :=
    L.weigh (by positivity) (L.near B) (L.mass B)
  have e : ∑ D, N D B * N B D - 3 * δ ^ 3 = ∑ D, (N D B - δ * near' A δ D B) * N B D +
      δ * ∑ D, (N B D - δ * near' A δ B D) * near' A δ B D -
      δ ^ 2 * (∑ D, (U B D - near' A δ B D) * near' A δ B D +
        ∑ D, (U B D - near' A δ B D) * U B D) := by
    have : ∀ D, N D B * N B D = (N D B - δ * near' A δ D B) * N B D +
        δ * ((N B D - δ * near' A δ B D) * near' A δ B D) -
        δ ^ 2 * ((U B D - near' A δ B D) * near' A δ B D + (U B D - near' A δ B D) * U B D) +
        δ ^ 2 * U B D ^ 2 := fun D => by rw [L.near_symm D B]; ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, L.sq_line]; ring
  rw [e₀, e]
  have t₁ : |δ * ∑ D, (N B D - δ * near' A δ B D) * near' A δ B D| ≤ δ * (75 * δ ^ 3 * 3) := by
    rw [abs_mul, abs_of_pos hδ]; gcongr
  have t₂ : |δ ^ 2 * (∑ D, (U B D - near' A δ B D) * near' A δ B D +
      ∑ D, (U B D - near' A δ B D) * U B D)| ≤ δ ^ 2 * (4 * δ ^ 2 * 3 + 4 * δ ^ 2 * 9) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    gcongr; exact (abs_add_le _ _).trans (add_le_add h₃ h₄)
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  calc _ ≤ _ := add_le_add (add_le_add h₁ t₁) t₂
    _ = _ := by ring

/-- The star: three entries at a common block. -/
theorem star_near (B C D : β) : |∑ E, U B E * U C E * U D E -
    δ ^ 2 * ∑ a, A B a * A C a * A D a| ≤ 171 * δ ^ 3 := by
  have hδ := L.pos
  have h₁ : |∑ E, (U B E - near' A δ B E) * U C E * U D E| ≤ 4 * δ ^ 2 * (3 * δ) * 9 :=
    L.weigh (by positivity) (fun E => by
      rw [abs_mul]; exact mul_le_mul (L.near B E) (L.entry C E) (abs_nonneg _) (by positivity))
      (L.mass D)
  have h₂ : |∑ E, (U C E - near' A δ C E) * U D E * near' A δ B E| ≤ 4 * δ ^ 2 * (3 * δ) * 3 :=
    L.weigh (by positivity) (fun E => by
      rw [abs_mul]; exact mul_le_mul (L.near C E) (L.entry D E) (abs_nonneg _) (by positivity))
      (L.abs_near B).le
  have h₃ := L.localize (g := U D) (by positivity) (L.entry D) B C
  simp only [L.local_line] at h₃
  have e : ∑ E, U B E * U C E * U D E - δ ^ 2 * ∑ a, A B a * A C a * A D a =
      ∑ E, (U B E - near' A δ B E) * U C E * U D E +
      ∑ E, (U C E - near' A δ C E) * U D E * near' A δ B E +
      (∑ E, near' A δ B E * near' A δ E C * U D E - δ ^ 2 * ∑ a, A B a * A C a * A D a) := by
    rw [← add_sub_assoc, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun E _ => by rw [L.near_symm E C]; ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  calc _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- **The complete graph.** -/
theorem full_row (B : β) : |∑ C, ∑ D, ∑ E, U B C * U B D * U B E * U C D * U C E * U D E -
    3 * δ ^ 3| ≤ 42687 * δ ^ 4 := by
  have hδ := L.pos
  set S : β → β → ℝ := fun C D => ∑ E, U B E * U C E * U D E -
    δ ^ 2 * ∑ a, A B a * A C a * A D a with hS
  have h₁ : |∑ C, (∑ D, S C D * U C D * U B D) * U B C| ≤ 171 * δ ^ 3 * (3 * δ) * 9 * 9 :=
    L.weigh (by positivity) (fun C => L.weigh (by positivity) (fun D => by
      rw [abs_mul]
      exact mul_le_mul (L.star_near B C D) (L.entry C D) (abs_nonneg _) (by positivity))
      (L.mass B)) (L.mass B)
  -- the sum over the blocks which contain a given pair
  have h₂ : ∀ a, A B a = 1 →
      |∑ C, A C a * (∑ D, A D a * (U B D * U C D)) * U B C - δ| ≤ 42 * δ ^ 2 * 9 := by
    intro a ha
    have e : ∑ C, A C a * (∑ D, A D a * (U B D * U C D)) * U B C - δ =
        ∑ C, (A C a * (∑ D, A D a * (U B D * U C D) - δ)) * U B C := by
      have : ∀ C, A C a * (∑ D, A D a * (U B D * U C D)) * U B C =
          (A C a * (∑ D, A D a * (U B D * U C D) - δ)) * U B C + δ * (A C a * U B C) :=
        fun C => by ring
      rw [sum_congr rfl fun C _ => this C, sum_add_distrib, ← mul_sum, L.local_line, ha]; ring
    rw [e]
    refine L.weigh (by positivity) (fun C => ?_) (L.mass B)
    rcases L.bit C a with h | h
    · rw [h, zero_mul, abs_zero]; positivity
    · rw [h, one_mul]; exact L.local_two B ha h
  have h₃ : |∑ a, A B a * (∑ C, A C a * (∑ D, A D a * (U B D * U C D)) * U B C - δ)| ≤
      3 * (42 * δ ^ 2 * 9) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← L.three B, sum_mul]
    refine sum_le_sum fun a _ => ?_
    rcases L.bit B a with h | h
    · rw [h]; simp
    · rw [h, one_mul, one_mul]; exact h₂ a h
  have e₁ : ∑ C, ∑ D, ∑ E, U B C * U B D * U B E * U C D * U C E * U D E =
      ∑ C, (∑ D, S C D * U C D * U B D) * U B C +
      δ ^ 2 * ∑ C, ∑ D, ∑ a, A B a * A C a * A D a * (U B C * U B D * U C D) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun C _ => ?_
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun D _ => ?_
    have : ∑ E, U B C * U B D * U B E * U C D * U C E * U D E =
        U B C * U B D * U C D * ∑ E, U B E * U C E * U D E := by
      rw [mul_sum]; exact sum_congr rfl fun E _ => by ring
    rw [this, ← sum_mul]; simp only [hS]; ring
  have e₂ : ∑ C, ∑ D, ∑ a, A B a * A C a * A D a * (U B C * U B D * U C D) =
      ∑ a, A B a * ∑ C, A C a * (∑ D, A D a * (U B D * U C D)) * U B C := by
    rw [sum_congr rfl fun C _ => sum_comm, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun C _ => ?_
    rw [mul_sum, sum_mul, mul_sum]
    exact sum_congr rfl fun D _ => by ring
  have e₃ : ∑ a, A B a * (∑ C, A C a * (∑ D, A D a * (U B D * U C D)) * U B C - δ) =
      ∑ a, A B a * ∑ C, A C a * (∑ D, A D a * (U B D * U C D)) * U B C - 3 * δ := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, L.three]
  rw [e₁, e₂, show ∀ x y : ℝ, x + δ ^ 2 * y - 3 * δ ^ 3 = x + δ ^ 2 * (y - 3 * δ) from
    fun x y => by ring, ← e₃]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (δ ^ 2), abs_of_pos (by positivity : 0 < δ ^ 2)]
  calc _ ≤ _ := add_le_add h₁ (mul_le_mul_of_nonneg_left h₃ (by positivity))
    _ = _ := by ring

end Local

end DesignCount
