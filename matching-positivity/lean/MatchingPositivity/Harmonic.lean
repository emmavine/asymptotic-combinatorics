module

public import Mathlib

/-! # Harmonic functions on the slices of a finite set -/

@[expose] public section


open Finset

namespace MatchingPositivity

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- double counting: remove a point, or add a point -/
lemma sum_erase_eq (U : Finset Ω) (m : ℕ) (F : Ω → Finset Ω → ℝ) :
    ∑ S ∈ powersetCard (m + 1) U, ∑ x ∈ S, F x (S.erase x) =
      ∑ Q ∈ powersetCard m U, ∑ x ∈ U \ Q, F x Q := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2]; rfl⟩,
      h.1.1 h.2, notMem_erase _ _⟩
  · rintro ⟨Q, x⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨Q, x⟩ h
    simp only [mem_sigma, mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨S, x⟩ h
    rfl

/-- the lift of a function on `k`-subsets -/
def lift (k : ℕ) (g : Finset Ω → ℝ) (S : Finset Ω) : ℝ := ∑ T ∈ powersetCard k S, g T

/-- the sum over the one-point extensions -/
def down (g : Finset Ω → ℝ) (Q : Finset Ω) : ℝ := ∑ x ∈ univ \ Q, g (insert x Q)

def Harm (k : ℕ) (g : Finset Ω → ℝ) : Prop := ∀ Q : Finset Ω, #Q + 1 = k → down g Q = 0

lemma lift_self {k : ℕ} (g : Finset Ω → ℝ) {S : Finset Ω} (h : #S = k) : lift k g S = g S := by
  rw [lift, ← h, powersetCard_self, sum_singleton]

lemma lift_of_lt {k : ℕ} (g : Finset Ω → ℝ) {S : Finset Ω} (h : #S < k) : lift k g S = 0 := by
  rw [lift, powersetCard_eq_empty.2 h, sum_empty]

lemma lift_zero (g : Finset Ω → ℝ) (S : Finset Ω) : lift 0 g S = g ∅ := by
  simp [lift]

lemma lift_sum {ι : Type*} (s : Finset ι) (k : ℕ) (g : ι → Finset Ω → ℝ) (S : Finset Ω) :
    lift k (fun T => ∑ a ∈ s, g a T) S = ∑ a ∈ s, lift k (g a) S := by
  unfold lift; exact sum_comm

lemma down_lift (k : ℕ) (g : Finset Ω → ℝ) (Q : Finset Ω) :
    down (lift (k + 1) g) Q =
      ((Fintype.card Ω : ℝ) - #Q - (k + 1)) * lift (k + 1) g Q + lift k (down g) Q := by
  have h1 : ∀ x ∈ univ \ Q, lift (k + 1) g (insert x Q) =
      lift (k + 1) g Q + ∑ T ∈ powersetCard k Q, g (insert x T) := by
    intro x hx
    have hx : x ∉ Q := (mem_sdiff.1 hx).2
    rw [lift, powersetCard_succ_insert hx, sum_union, sum_image]
    · rfl
    · intro A hA B hB hAB
      have hA' : x ∉ A := fun h => hx ((mem_powersetCard.1 hA).1 h)
      have hB' : x ∉ B := fun h => hx ((mem_powersetCard.1 hB).1 h)
      rw [← erase_insert hA', ← erase_insert hB', hAB]
    · rw [disjoint_left]
      intro A hA hA'
      obtain ⟨B, -, rfl⟩ := mem_image.1 hA'
      exact hx ((mem_powersetCard.1 hA).1 (mem_insert_self _ _))
  have h2 : ∑ T ∈ powersetCard k Q, ∑ x ∈ Q \ T, g (insert x T) = (k + 1) * lift (k + 1) g Q := by
    rw [← sum_erase_eq Q k (fun x T => g (insert x T)), lift, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [sum_congr rfl (fun x hx => by rw [insert_erase hx]), sum_const, (mem_powersetCard.1 hS).2]
    simp
  have h3 : ∑ T ∈ powersetCard k Q, ∑ x ∈ univ \ Q, g (insert x T) =
      lift k (down g) Q - (k + 1) * lift (k + 1) g Q := by
    rw [← h2, lift, ← sum_sub_distrib]
    refine sum_congr rfl fun T hT => ?_
    have hTQ := (mem_powersetCard.1 hT).1
    rw [down, eq_sub_iff_add_eq, ← sum_union]
    · congr 1; ext x; simp only [mem_union, mem_sdiff, mem_univ, true_and]
      have := @hTQ x; tauto
    · rw [disjoint_left]; intro x hx hx'
      exact (mem_sdiff.1 hx).2 (mem_sdiff.1 hx').1
  rw [down, sum_congr rfl h1, sum_add_distrib, sum_const, sum_comm, h3, nsmul_eq_mul,
    card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _)]
  ring

lemma down_lift_harm {k : ℕ} {g : Finset Ω → ℝ} (hg : Harm k g) (Q : Finset Ω) :
    down (lift k g) Q = ((Fintype.card Ω : ℝ) - #Q - k) * lift k g Q := by
  cases k with
  | zero =>
    simp only [down, lift_zero, sum_const, nsmul_eq_mul]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _)]
    simp
  | succ k =>
    rw [down_lift]
    have : lift k (down g) Q = 0 :=
      sum_eq_zero fun T hT => hg T (by rw [(mem_powersetCard.1 hT).2])
    rw [this]; push_cast; ring

/-- the slice of level `i` -/
abbrev slice (Ω : Type*) [Fintype Ω] (i : ℕ) : Finset (Finset Ω) := powersetCard i univ

/-- the sum over the supersets of level `i` -/
def supSum (i : ℕ) (h : Finset Ω → ℝ) (T : Finset Ω) : ℝ := ∑ S ∈ slice Ω i with T ⊆ S, h S

lemma supSum_succ (i : ℕ) (h : Finset Ω → ℝ) (T : Finset Ω) :
    ((i + 1 : ℝ) - #T) * supSum (i + 1) h T = supSum i (down h) T := by
  have e := sum_erase_eq (univ : Finset Ω) i (fun x Q => if T ⊆ Q then h (insert x Q) else 0)
  have r : ∑ Q ∈ powersetCard i (univ : Finset Ω), ∑ x ∈ univ \ Q,
      (if T ⊆ Q then h (insert x Q) else 0) = supSum i (down h) T := by
    rw [supSum, sum_filter]
    refine sum_congr rfl fun Q _ => ?_
    split_ifs <;> simp [down]
  rw [← r, ← e, supSum, sum_filter, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hS := (mem_powersetCard.1 hS).2
  rw [sum_congr rfl (fun x hx => by rw [insert_erase hx])]
  split_ifs with hTS
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    have : (S.filter fun x => T ⊆ S.erase x) = S \ T := by
      ext x; simp only [mem_filter, mem_sdiff, subset_erase]; tauto
    rw [this, card_sdiff_of_subset hTS, Nat.cast_sub (card_le_card hTS), hS]; push_cast; ring
  · rw [mul_zero]; symm
    refine sum_eq_zero fun x _ => if_neg fun h => hTS (h.trans (erase_subset _ _))

lemma supSum_congr {i : ℕ} {h h' : Finset Ω → ℝ} (H : ∀ S, #S = i → h S = h' S) (T : Finset Ω) :
    supSum i h T = supSum i h' T :=
  sum_congr rfl fun S hS => H S (mem_powersetCard.1 (mem_filter.1 hS).1).2

lemma supSum_harm {k : ℕ} {h : Finset Ω → ℝ} (hh : Harm k h) {T : Finset Ω} (hT : #T < k) :
    supSum k h T = 0 := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 := supSum_succ k h T
  have h2 : supSum k (down h) T = 0 :=
    sum_eq_zero fun Q hQ => hh Q (by rw [(mem_powersetCard.1 (mem_filter.1 hQ).1).2])
  rw [h2] at h1
  refine (mul_eq_zero.1 h1).resolve_left ?_
  have : (#T : ℝ) < k + 1 := by exact_mod_cast hT
  linarith

lemma supSum_lift_succ {k i : ℕ} {g : Finset Ω → ℝ} (hg : Harm k g) (T : Finset Ω) :
    ((i + 1 : ℝ) - #T) * supSum (i + 1) (lift k g) T =
      ((Fintype.card Ω : ℝ) - i - k) * supSum i (lift k g) T := by
  rw [supSum_succ, supSum, supSum, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [down_lift_harm hg, (mem_powersetCard.1 (mem_filter.1 hS).1).2]

lemma supSum_lift_lt {k : ℕ} {g : Finset Ω → ℝ} (hg : Harm k g) {T : Finset Ω} (hT : #T < k)
    {i : ℕ} (hi : k ≤ i) : supSum i (lift k g) T = 0 := by
  induction i, hi using Nat.le_induction with
  | base => rw [supSum_congr (h' := g) (fun S hS => lift_self g hS), supSum_harm hg hT]
  | succ i hi ih =>
    have := supSum_lift_succ (i := i) hg T
    rw [ih, mul_zero] at this
    refine (mul_eq_zero.1 this).resolve_left ?_
    have : (#T : ℝ) < i + 1 := by exact_mod_cast (by omega : #T < i + 1)
    linarith

lemma supSum_self (k : ℕ) (g : Finset Ω → ℝ) {T : Finset Ω} (hT : #T = k) :
    supSum k g T = g T := by
  rw [supSum, sum_eq_single T]
  · intro S hS hne
    simp only [mem_filter, mem_powersetCard] at hS
    exact absurd (eq_of_subset_of_card_le hS.2 (by omega)).symm hne
  · intro h; exact absurd (by simp [hT]) h

lemma supSum_lift_eq {k : ℕ} {g : Finset Ω → ℝ} (hg : Harm k g) {T : Finset Ω} (hT : #T = k)
    {i : ℕ} (hi : k ≤ i) (hN : i + k ≤ Fintype.card Ω) :
    supSum i (lift k g) T = ((Fintype.card Ω - 2 * k).choose (i - k) : ℝ) * g T := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [supSum_congr (h' := g) (fun S hS => lift_self g hS), supSum_self k g hT]; simp
  | succ i hi ih =>
    have h1 := supSum_lift_succ (i := i) hg T
    rw [ih (by omega), hT] at h1
    have h2 : (0 : ℝ) < i + 1 - k := by
      have : (k : ℝ) ≤ i := by exact_mod_cast hi
      linarith
    have h3 := Nat.choose_succ_right_eq (Fintype.card Ω - 2 * k) (i - k)
    have h4 : ((Fintype.card Ω - 2 * k).choose (i - k + 1) : ℝ) * (i + 1 - k) =
        (Fintype.card Ω - 2 * k).choose (i - k) * (Fintype.card Ω - i - k) := by
      have h3' : ((Fintype.card Ω - 2 * k).choose (i - k + 1) : ℝ) * ((i - k + 1 : ℕ) : ℝ) =
        (Fintype.card Ω - 2 * k).choose (i - k) * ((Fintype.card Ω - 2 * k - (i - k) : ℕ) : ℝ) := by
        exact_mod_cast h3
      rw [show Fintype.card Ω - 2 * k - (i - k) = Fintype.card Ω - (i + k) by omega,
        Nat.cast_sub (by omega)] at h3'
      push_cast [Nat.cast_sub hi] at h3'
      rw [show (i : ℝ) + 1 - k = i - k + 1 by ring, h3']; ring
    rw [show i + 1 - k = i - k + 1 by omega]
    refine mul_left_cancel₀ h2.ne' ?_
    rw [h1, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_comm _ (((Fintype.card Ω - 2 * k).choose (i - k + 1) : ℕ) : ℝ), h4]; ring

/-- adjointness of the lift -/
lemma sum_mul_lift (i j : ℕ) (h g : Finset Ω → ℝ) :
    ∑ S ∈ slice Ω i, h S * lift j g S = ∑ T ∈ slice Ω j, g T * supSum i h T := by
  simp only [lift, supSum, mul_sum]
  rw [sum_comm' (t' := slice Ω j) (s' := fun T => (slice Ω i).filter fun S => T ⊆ S)]
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  · intro S T; simp only [mem_powersetCard, mem_filter, subset_univ, true_and]; tauto

lemma sum_lift_lift_of_lt {i j k : ℕ} {g h : Finset Ω → ℝ} (hg : Harm k g) (hjk : j < k)
    (hi : k ≤ i) : ∑ S ∈ slice Ω i, lift k g S * lift j h S = 0 := by
  rw [sum_mul_lift]
  refine sum_eq_zero fun T hT => ?_
  rw [supSum_lift_lt hg (by rw [(mem_powersetCard.1 hT).2]; exact hjk) hi, mul_zero]

lemma sum_lift_lift_self {i k : ℕ} {g h : Finset Ω → ℝ} (hg : Harm k g) (hi : k ≤ i)
    (hN : i + k ≤ Fintype.card Ω) : ∑ S ∈ slice Ω i, lift k g S * lift k h S =
      ((Fintype.card Ω - 2 * k).choose (i - k) : ℝ) * ∑ T ∈ slice Ω k, g T * h T := by
  rw [sum_mul_lift, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [supSum_lift_eq hg (mem_powersetCard.1 hT).2 hi hN]; ring

/-! ### The action of permutations -/

lemma down_map (g : Finset Ω → ℝ) (π : Equiv.Perm Ω) (Q : Finset Ω) :
    down (fun S => g (S.map π.toEmbedding)) Q = down g (Q.map π.toEmbedding) := by
  unfold down
  refine sum_bij' (fun x _ => π x) (fun x _ => π.symm x) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro x hx
    simp only [mem_sdiff, mem_univ, true_and, mem_map_equiv] at hx ⊢; exact hx
  · intro x _; simp
  · intro x _; simp
  · intro x _; simp [map_insert]

lemma Harm.map {k : ℕ} {g : Finset Ω → ℝ} (hg : Harm k g) (π : Equiv.Perm Ω) :
    Harm k (fun S => g (S.map π.toEmbedding)) := fun Q hQ => by
  rw [down_map]; exact hg _ (by rwa [card_map])

lemma lift_map (k : ℕ) (g : Finset Ω → ℝ) (π : Equiv.Perm Ω) (S : Finset Ω) :
    lift k (fun S => g (S.map π.toEmbedding)) S = lift k g (S.map π.toEmbedding) := by
  unfold lift
  rw [powersetCard_map, sum_map]; rfl

/-- two pairs of sets with the same sizes are equivalent under a permutation -/
lemma exists_perm {S T S' T' : Finset Ω} (hS : #S = #S') (hT : #T = #T')
    (hI : #(S ∩ T) = #(S' ∩ T')) :
    ∃ ρ : Equiv.Perm Ω, S.map ρ.toEmbedding = S' ∧ T.map ρ.toEmbedding = T' := by
  -- colour the points by membership
  have key : ∀ c : Bool × Bool, Fintype.card {x : Ω // (decide (x ∈ S), decide (x ∈ T)) = c} =
      Fintype.card {x : Ω // (decide (x ∈ S'), decide (x ∈ T')) = c} := by
    have e : ∀ (A B : Finset Ω) (c : Bool × Bool),
        Fintype.card {x : Ω // (decide (x ∈ A), decide (x ∈ B)) = c} =
          match c with
          | (true, true) => #(A ∩ B)
          | (true, false) => #A - #(A ∩ B)
          | (false, true) => #B - #(A ∩ B)
          | (false, false) => Fintype.card Ω - (#A + #B - #(A ∩ B)) := by
      intro A B c
      rw [Fintype.card_subtype]
      rcases c with ⟨_ | _, _ | _⟩
      · have h1 := card_union_add_card_inter A B
        rw [show (univ.filter fun x => (decide (x ∈ A), decide (x ∈ B)) = (false, false)) =
          univ \ (A ∪ B) by ext x; simp, card_sdiff_of_subset (subset_univ _), card_univ]
        dsimp; omega
      · rw [show (univ.filter fun x => (decide (x ∈ A), decide (x ∈ B)) = (false, true)) =
          B \ A by ext x; simp [and_comm], card_sdiff, ]
      · rw [show (univ.filter fun x => (decide (x ∈ A), decide (x ∈ B)) = (true, false)) =
          A \ B by ext x; simp, card_sdiff, inter_comm]
      · rw [show (univ.filter fun x => (decide (x ∈ A), decide (x ∈ B)) = (true, true)) =
          A ∩ B by ext x; simp]
    intro c
    rw [e, e, hS, hT, hI]
  let f : Ω → Bool × Bool := fun x => (decide (x ∈ S), decide (x ∈ T))
  let f' : Ω → Bool × Bool := fun x => (decide (x ∈ S'), decide (x ∈ T'))
  let ρ : Equiv.Perm Ω := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun c => Fintype.equivOfCardEq (key c)).trans (Equiv.sigmaFiberEquiv f'))
  have hρ : ∀ x, f' (ρ x) = f x := fun x =>
    ((Fintype.equivOfCardEq (key (f x))) ⟨x, rfl⟩).2
  have hρ1 : ∀ x, ρ x ∈ S' ↔ x ∈ S := fun x => by
    have := congrArg Prod.fst (hρ x); simpa [f, f'] using this
  have hρ2 : ∀ x, ρ x ∈ T' ↔ x ∈ T := fun x => by
    have := congrArg Prod.snd (hρ x); simpa [f, f'] using this
  refine ⟨ρ, ?_, ?_⟩
  · ext y; rw [mem_map_equiv, ← hρ1]; simp
  · ext y; rw [mem_map_equiv, ← hρ2]; simp

/-- the averaged kernel (sum over all permutations) -/
def kern (g h : Finset Ω → ℝ) (S T : Finset Ω) : ℝ :=
  ∑ π : Equiv.Perm Ω, g (S.map π.toEmbedding) * h (T.map π.toEmbedding)

lemma kern_map (g h : Finset Ω → ℝ) (ρ : Equiv.Perm Ω) (S T : Finset Ω) :
    kern g h (S.map ρ.toEmbedding) (T.map ρ.toEmbedding) = kern g h S T := by
  unfold kern
  refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun π => ?_
  simp only [map_map, Equiv.coe_mulRight]
  rfl

lemma kern_eq (g h : Finset Ω → ℝ) (k j : ℕ) : ∃ ψ : ℕ → ℝ, ∀ S T : Finset Ω, #S = k → #T = j →
    kern g h S T = ψ #(S ∩ T) := by
  classical
  refine ⟨fun s => if H : ∃ p : Finset Ω × Finset Ω, #p.1 = k ∧ #p.2 = j ∧ #(p.1 ∩ p.2) = s then
    kern g h H.choose.1 H.choose.2 else 0, fun S T hS hT => ?_⟩
  have H : ∃ p : Finset Ω × Finset Ω, #p.1 = k ∧ #p.2 = j ∧ #(p.1 ∩ p.2) = #(S ∩ T) :=
    ⟨(S, T), hS, hT, rfl⟩
  dsimp only
  rw [dif_pos H]
  obtain ⟨h1, h2, h3⟩ := H.choose_spec
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_perm (S := S) (T := T) (by rw [hS, h1]) (by rw [hT, h2]) h3.symm
  rw [← hρ1, ← hρ2, kern_map]

/-- a kernel depending on the size of the intersection acts on harmonic functions as a lift -/
lemma sum_kernel (ψ : ℕ → ℝ) (j : ℕ) : ∃ a : ℝ, ∀ h : Finset Ω → ℝ, Harm j h → ∀ S : Finset Ω,
    ∑ T ∈ slice Ω j, ψ #(S ∩ T) * h T = a * lift j h S := by
  refine ⟨(fwdDiff 1)^[j] ψ 0, fun h hh S => ?_⟩
  have hψ : ∀ s ≤ j, ψ s = ∑ r ∈ range (j + 1), (fwdDiff 1)^[r] ψ 0 * (s.choose r : ℝ) := by
    intro s hs
    have h1 := shift_eq_sum_fwdDiff_iter (1 : ℕ) ψ s 0
    simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h1
    rw [h1, ← sum_subset (range_mono (Nat.succ_le_succ hs))]
    · exact sum_congr rfl fun r _ => mul_comm _ _
    · intro r _ hr
      rw [Nat.choose_eq_zero_of_lt (by simpa using hr)]; simp
  have h2 : ∀ r, ∑ T ∈ slice Ω j, ((#(S ∩ T)).choose r : ℝ) * h T =
      ∑ R ∈ powersetCard r S, supSum j h R := by
    intro r
    have : ∀ T : Finset Ω, ((#(S ∩ T)).choose r : ℝ) * h T =
        ∑ _R ∈ powersetCard r (S ∩ T), h T := fun T => by
      rw [sum_const, card_powersetCard, nsmul_eq_mul]
    simp only [this, supSum]
    refine sum_comm' fun T R => ?_
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and, subset_inter_iff]; tauto
  calc _ = ∑ T ∈ slice Ω j, ∑ r ∈ range (j + 1),
        (fwdDiff 1)^[r] ψ 0 * (((#(S ∩ T)).choose r : ℝ) * h T) := by
        refine sum_congr rfl fun T hT => ?_
        rw [hψ _ ((card_le_card inter_subset_right).trans (mem_powersetCard.1 hT).2.le), sum_mul]
        exact sum_congr rfl fun _ _ => by ring
    _ = ∑ r ∈ range (j + 1), (fwdDiff 1)^[r] ψ 0 * ∑ R ∈ powersetCard r S, supSum j h R := by
        rw [sum_comm]; exact sum_congr rfl fun r _ => by rw [← mul_sum, h2]
    _ = _ := by
        rw [sum_range_succ, sum_eq_zero, zero_add]
        · congr 1
          exact sum_congr rfl fun R hR => supSum_self j h (mem_powersetCard.1 hR).2
        · intro r hr
          rw [sum_eq_zero, mul_zero]
          intro R hR
          exact supSum_harm hh (by rw [(mem_powersetCard.1 hR).2]; exact mem_range.1 hr)

/-- the matrix coefficient -/
def coefM (k : ℕ) (h g : Finset Ω → ℝ) (π : Equiv.Perm Ω) : ℝ :=
  ∑ T ∈ slice Ω k, h T * g (T.map π.toEmbedding)

lemma sum_coef_coef (k j : ℕ) (h g h' g' : Finset Ω → ℝ) :
    ∑ π : Equiv.Perm Ω, coefM k h g π * coefM j h' g' π =
      ∑ S ∈ slice Ω k, h S * ∑ T ∈ slice Ω j, kern g g' S T * h' T := by
  have e : ∀ π : Equiv.Perm Ω, coefM k h g π * coefM j h' g' π =
      ∑ S ∈ slice Ω k, ∑ T ∈ slice Ω j, h S * (g (S.map π.toEmbedding) *
        g' (T.map π.toEmbedding) * h' T) := fun π => by
    rw [coefM, coefM, sum_mul_sum]
    exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => by ring
  rw [sum_congr rfl fun π _ => e π, sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [kern, sum_mul, mul_sum]

/-- orthogonality of the matrix coefficients of different levels -/
lemma sum_coef_coef_of_lt {k j : ℕ} (hjk : j < k) {h g h' g' : Finset Ω → ℝ} (hh : Harm k h)
    (hh' : Harm j h') : ∑ π : Equiv.Perm Ω, coefM k h g π * coefM j h' g' π = 0 := by
  obtain ⟨ψ, hψ⟩ := kern_eq g g' k j
  obtain ⟨a, ha⟩ := sum_kernel (Ω := Ω) ψ j
  rw [sum_coef_coef]
  have : ∀ S ∈ slice Ω k, h S * ∑ T ∈ slice Ω j, kern g g' S T * h' T =
      a * (h S * lift j h' S) := by
    intro S hS
    rw [sum_congr rfl fun T hT => by
      rw [hψ S T (mem_powersetCard.1 hS).2 (mem_powersetCard.1 hT).2], ha h' hh' S]; ring
  rw [sum_congr rfl this, ← mul_sum, sum_mul_lift, sum_eq_zero, mul_zero]
  intro T hT
  rw [supSum_harm hh (by rw [(mem_powersetCard.1 hT).2]; exact hjk), mul_zero]

/-- an orthonormal family of harmonic functions of the right size -/
lemma exists_harm_family (k : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → Finset Ω → ℝ),
    (∀ m, Harm k (e m)) ∧ (∀ m, ∑ T ∈ slice Ω k, e m T * e m T = 1) ∧
    (∀ g : Finset Ω → ℝ, ∑ m, (∑ T ∈ slice Ω k, e m T * g T) ^ 2 ≤ ∑ T ∈ slice Ω k, g T ^ 2) ∧
    (Fintype.card Ω).choose k ≤ Fintype.card ι +
      if k = 0 then 0 else (Fintype.card Ω).choose (k - 1) := by
  classical
  let V := EuclideanSpace ℝ {S : Finset Ω // S ∈ slice Ω k}
  let ext : V → Finset Ω → ℝ := fun f S => if h : S ∈ slice Ω k then f ⟨S, h⟩ else 0
  let A : V →ₗ[ℝ] ({Q : Finset Ω // Q ∈ slice Ω (k - 1) ∧ k ≠ 0} → ℝ) :=
    { toFun := fun f Q => down (ext f) Q
      map_add' := fun f g => by
        funext Q; simp only [down, Pi.add_apply, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        simp only [ext]; split_ifs
        · rfl
        · simp
      map_smul' := fun a f => by
        funext Q; simp only [down, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
        refine sum_congr rfl fun x _ => ?_
        simp only [ext]; split_ifs
        · rfl
        · simp }
  let b := stdOrthonormalBasis ℝ (LinearMap.ker A)
  have hsum : ∀ F : Finset Ω → ℝ, ∑ T ∈ slice Ω k, F T = ∑ T : {S // S ∈ slice Ω k}, F T :=
    fun F => (sum_coe_sort (slice Ω k) F).symm
  have hext : ∀ (f : V) (T : {S // S ∈ slice Ω k}), ext f T = f T := fun f T => by
    simp only [ext, T.2, dif_pos]
  refine ⟨Fin (Module.finrank ℝ (LinearMap.ker A)), inferInstance, fun m => ext (b m : V), ?_, ?_, ?_, ?_⟩
  · intro m Q hQ
    have h1 : A (b m : V) = 0 := (b m).2
    exact congrFun h1 ⟨Q, by rw [mem_powersetCard]; exact ⟨subset_univ _, by omega⟩, by omega⟩
  · intro m
    have h1 := b.orthonormal.1 m
    have h2 : inner ℝ (b m : V) (b m : V) = 1 := by
      rw [real_inner_self_eq_norm_sq]
      have : ‖(b m : V)‖ = 1 := h1
      rw [this]; norm_num
    rw [hsum]
    simp only [hext]
    rw [PiLp.inner_apply] at h2
    simpa [← sq] using h2
  · intro g
    let G : V := WithLp.toLp 2 (fun T => g T)
    have ho : Orthonormal ℝ (fun m => (b m : V)) :=
      b.orthonormal.comp_linearIsometry (LinearMap.ker A).subtypeₗᵢ
    have h1 := ho.sum_inner_products_le (x := G) (s := univ)
    have h2 : ‖G‖ ^ 2 = ∑ T ∈ slice Ω k, g T ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsum]; simp [G]
    rw [h2] at h1
    refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) h1
    rw [Real.norm_eq_abs, sq_abs, PiLp.inner_apply, hsum]
    simp only [hext]
    congr 1
    refine sum_congr rfl fun T _ => ?_
    simp [G, mul_comm]
  · have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 : Module.finrank ℝ V = (Fintype.card Ω).choose k := by
      simp [V, finrank_euclideanSpace]
    have h3 : Module.finrank ℝ (LinearMap.range A) ≤
        if k = 0 then 0 else (Fintype.card Ω).choose (k - 1) := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fintype_fun_eq_card]
      split_ifs with hk
      · simp [hk]
      · rw [Fintype.card_subtype]
        refine (card_le_card (t := slice Ω (k - 1)) ?_).trans (by simp)
        intro Q hQ; exact (mem_filter.1 hQ).2.1
    rw [Fintype.card_fin]; omega

/-- the second moment of a diagonal matrix coefficient -/
lemma sum_coef_sq_le {k : ℕ} {g : Finset Ω → ℝ} (hg : Harm k g) {H : ℝ} (hH : 0 < H)
    (hdim : H ≤ (Fintype.card Ω).choose k -
      if k = 0 then (0 : ℝ) else (Fintype.card Ω).choose (k - 1)) :
    ∑ π : Equiv.Perm Ω, coefM k g g π ^ 2 ≤
      (Fintype.card Ω).factorial * ((∑ T ∈ slice Ω k, g T ^ 2) ^ 2 / H) := by
  obtain ⟨ψ, hψ⟩ := kern_eq g g k k
  obtain ⟨a, ha⟩ := sum_kernel (Ω := Ω) ψ k
  have key : ∀ h : Finset Ω → ℝ, Harm k h →
      ∑ π : Equiv.Perm Ω, coefM k h g π ^ 2 = a * ∑ T ∈ slice Ω k, h T * h T := by
    intro h hh
    simp only [sq]
    rw [sum_coef_coef, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hS := (mem_powersetCard.1 hS).2
    rw [sum_congr rfl fun T hT => by rw [hψ S T hS (mem_powersetCard.1 hT).2], ha h hh S,
      lift_self h hS]; ring
  obtain ⟨ι, _, e, he, he1, heB, hcard⟩ := exists_harm_family (Ω := Ω) k
  set G := ∑ T ∈ slice Ω k, g T ^ 2
  have hG : 0 ≤ G := sum_nonneg fun _ _ => sq_nonneg _
  have hGπ : ∀ π : Equiv.Perm Ω, ∑ T ∈ slice Ω k, g (T.map π.toEmbedding) ^ 2 = G := by
    intro π
    refine sum_bij' (fun T _ => T.map π.toEmbedding) (fun T _ => T.map π.symm.toEmbedding)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT; simpa using hT
    · intro T hT; simpa using hT
    · intro T _; ext x; simp [mem_map_equiv]
    · intro T _; ext x; simp [mem_map_equiv]
    · intro T _; rfl
  have h1 : (Fintype.card ι : ℝ) * a ≤ (Fintype.card Ω).factorial * G := by
    calc (Fintype.card ι : ℝ) * a = ∑ m : ι, ∑ π : Equiv.Perm Ω, coefM k (e m) g π ^ 2 := by
          simp only [key _ (he _), he1]; simp
      _ = ∑ π : Equiv.Perm Ω, ∑ m : ι, coefM k (e m) g π ^ 2 := sum_comm
      _ ≤ ∑ _π : Equiv.Perm Ω, G := sum_le_sum fun π _ => by
          have := heB (fun T => g (T.map π.toEmbedding))
          rwa [hGπ π] at this
      _ = _ := by simp [Fintype.card_perm]
  have h2 : H ≤ Fintype.card ι := by
    refine hdim.trans ?_
    have : ((Fintype.card Ω).choose k : ℝ) ≤ Fintype.card ι +
      if k = 0 then (0 : ℝ) else (Fintype.card Ω).choose (k - 1) := by
      have := (Nat.cast_le (α := ℝ)).2 hcard
      push_cast at this; exact this
    linarith
  have hG' : ∑ T ∈ slice Ω k, g T * g T = G := sum_congr rfl fun _ _ => (sq _).symm
  rw [key g hg, hG']
  have h3 : a ≤ (Fintype.card Ω).factorial * G / H := by
    rw [le_div_iff₀ hH]
    by_cases ha0 : 0 ≤ a
    · nlinarith
    · have : 0 ≤ ((Fintype.card Ω).factorial : ℝ) * G := by positivity
      nlinarith
  calc a * G ≤ (Fintype.card Ω).factorial * G / H * G := by gcongr
    _ = _ := by ring

end MatchingPositivity
