module

public import CircularSchedules.Spec.Trace
public import CircularSchedules.Cycles.Close
public import CircularSchedules.Degrees.Lemma6

/-!
# Cycles and stars in the first rounds of the sequential construction
-/

@[expose] public section

namespace CircularSchedules.Spec
open Finset Equiv Sequential Schedules Filter Kernel Cycles
open scoped Classical Topology

noncomputable section

theorem oneStep : OneStep := Degrees.lemma6
theorem ppLimit : PpLimit := Degrees.tendsto_pp

variable {n l : ℕ}

/-- The compatibility matrix of a list of rounds. -/
def mat {N l : ℕ} (σ : Fin l → Perm (Fin N)) : Matrix (Fin l) (Fin l) ℝ := fun i k => if con (σ i) (σ k) then 1 else 0

/-- Mean for the sequential construction. -/
def EQ (n l : ℕ) (f : (Fin l → Perm (Fin (2 * n))) → ℝ) : ℝ := ∑ σ, seqLaw (2 * n) l σ * f σ

lemma seqLaw_nonneg (σ : Fin l → Perm (Fin (2 * n))) : 0 ≤ seqLaw (2 * n) l σ := by
  unfold seqLaw; split_ifs
  · exact prod_nonneg fun _ _ => by positivity
  · exact le_rfl

/-- A property of `K` distinct rounds among the first `2 ss n`. -/
lemma event_le (K : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (t : Fin K ↪ Fin (2 * ss n))
    (R : (Fin K → Perm (Fin (2 * n))) → Prop),
    EQ n (2 * ss n) (fun σ => if R (fun i => σ (t i)) then 1 else 0) ≤
      (1 + ε) * (((tuples (2 * n) K).filter R).card / (tuples (2 * n) K).card) := by
  obtain ⟨n₀, h⟩ := Seq.seqMarginal K ε hε
  refine ⟨n₀, fun n hn t R => ?_⟩
  have e : EQ n (2 * ss n) (fun σ => if R (fun i => σ (t i)) then 1 else 0) =
      ∑ τ : Fin K → Perm (Fin (2 * n)), if R τ then ∑ σ : Fin (2 * ss n) → Perm (Fin (2 * n)),
        (if ∀ i, σ (t i) = τ i then seqLaw (2 * n) (2 * ss n) σ else 0) else 0 := by
    unfold EQ
    have : ∀ τ : Fin K → Perm (Fin (2 * n)), (if R τ then ∑ σ : Fin (2 * ss n) → Perm (Fin (2 * n)),
        (if ∀ i, σ (t i) = τ i then seqLaw (2 * n) (2 * ss n) σ else 0) else 0) =
        ∑ σ : Fin (2 * ss n) → Perm (Fin (2 * n)), if (fun i => σ (t i)) = τ then (if R τ then seqLaw (2 * n) (2 * ss n) σ else 0) else 0 := by
      intro τ
      by_cases hR : R τ
      · simp only [hR, if_true, funext_iff]
      · simp [hR]
    rw [sum_congr rfl fun τ _ => this τ, sum_comm]
    exact sum_congr rfl fun σ _ => by simp
  rw [e]
  calc _ ≤ ∑ τ : Fin K → Perm (Fin (2 * n)), (1 + ε) * if τ ∈ (tuples (2 * n) K).filter R then ((tuples (2 * n) K).card : ℝ)⁻¹ else 0 :=
        sum_le_sum fun τ _ => by
          by_cases hR : R τ
          · rw [if_pos hR]
            refine (h n hn t τ).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
            by_cases hs : IsSchedule τ
            · have : τ ∈ (tuples (2 * n) K).filter R := mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hs⟩, hR⟩
              rw [if_pos hs, if_pos this]
            · rw [if_neg hs]; split_ifs <;> positivity
          · rw [if_neg hR]; split_ifs <;> positivity
    _ = _ := by
        rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring

/-- Injective closed walks. -/
def inj {l : ℕ} (m : ℕ) (A : Matrix (Fin l) (Fin l) ℝ) : ℝ :=
  ∑ w : Fin (m + 3) → Fin l, if Function.Injective w then cyc A w else 0

/-- Cyclically consecutive rounds are compatible. -/
def CycR {n m : ℕ} (τ : Fin (m + 3) → Perm (Fin (2 * n))) : Prop := ∀ i, con (τ i) (τ (i + 1))

/-- **Mean number of cycles.** -/
theorem EQ_inj (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    EQ n (2 * ss n) (fun σ => inj m (mat σ)) ≤ (1 + ε) * (((2 * ss n : ℕ) : ℝ) * p0 n) ^ (m + 3) := by
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) * (1 + δ) ≤ 1 + ε := by
    refine ⟨min 1 (ε / 3), by positivity, ?_⟩
    have h1 := min_le_left (1 : ℝ) (ε / 3)
    have h2 := min_le_right (1 : ℝ) (ε / 3)
    have h3 : 0 < min (1 : ℝ) (ε / 3) := by positivity
    nlinarith
  obtain ⟨n₁, h1⟩ := event_le (m + 3) δ0
  obtain ⟨n₂, h2⟩ := cycle_count oneStep ppLimit m δ0
  refine ⟨max n₁ (max n₂ 1), fun n hn => ?_⟩
  have g1 := h1 n ((le_max_left _ _).trans hn)
  have g2 := h2 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have pos := p0_pos (n := n) ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let R : (Fin (m + 3) → Perm (Fin (2 * n))) → Prop := CycR
  have cR : (((tuples (2 * n) (m + 3)).filter R).card : ℝ) / (tuples (2 * n) (m + 3)).card ≤ (1 + δ) * p0 n ^ (m + 3) := by
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) (le_trans (Nat.cast_le.2 (card_le_card fun σ hσ => ?_)) g2)
    obtain ⟨a1, a2⟩ := mem_filter.1 hσ
    refine mem_filter.2 ⟨a1, fun i j hij => ?_, ?_⟩
    · have : j = i + 1 := by
        have := j.2
        refine Fin.ext ?_
        rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; omega))]; exact hij
      rw [this]; exact a2 i
    · have := a2 (Fin.last (m + 2))
      rw [Fin.last_add_one] at this
      rw [con_comm]; exact this
  have cy : ∀ (σ : Fin (2 * ss n) → Perm (Fin (2 * n))) (w : Fin (m + 3) → Fin (2 * ss n)),
      cyc (mat σ) w = if R (fun i => σ (w i)) then 1 else 0 := by
    intro σ w
    unfold cyc mat
    rw [prod_ite_zero]; simp [R, CycR]
  have e : EQ n (2 * ss n) (fun σ => inj m (mat σ)) = ∑ w : Fin (m + 3) → Fin (2 * ss n),
      if Function.Injective w then EQ n (2 * ss n) (fun σ => if R (fun i => σ (w i)) then 1 else 0) else 0 := by
    unfold EQ inj
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · exact sum_congr rfl fun σ _ => by rw [cy]
    · simp
  rw [e]
  calc _ ≤ ∑ _w : Fin (m + 3) → Fin (2 * ss n), (1 + δ) * ((1 + δ) * p0 n ^ (m + 3)) := sum_le_sum fun w _ => by
        split_ifs with hw
        · exact (g1 ⟨w, hw⟩ R).trans (mul_le_mul_of_nonneg_left cR (by linarith))
        · positivity
    _ = ((1 + δ) * (1 + δ)) * (((2 * ss n : ℕ) : ℝ) * p0 n) ^ (m + 3) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ (by positivity)

/-- All rounds are compatible with the first one. -/
def Star {N m : ℕ} (σ : Fin (m + 1) → Perm (Fin N)) : Prop := ∀ j : Fin m, con (σ 0) (σ j.succ)

theorem star_count (m : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (((tuples (2 * n) (m + 1)).filter Star).card : ℝ) ≤ 2 ^ m * p0 n ^ m * (tuples (2 * n) (m + 1)).card := by
  induction m with
  | zero =>
    refine ⟨0, fun n _ => ?_⟩
    rw [pow_zero, pow_zero, one_mul, one_mul]
    exact_mod_cast card_filter_le _ _
  | succ m ih =>
    obtain ⟨n₁, h1⟩ := ih
    obtain ⟨n₂, h2⟩ := attach oneStep (m + 1) one_pos
    refine ⟨max n₁ (max n₂ 1), fun n hn => ?_⟩
    have a1 := h1 n ((le_max_left _ _).trans hn)
    have a2 := h2 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) Star 0
    have pos := p0_pos (n := n) ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have sub : ((tuples (2 * n) (m + 1 + 1)).filter Star).card ≤ ((tuples (2 * n) (m + 1 + 1)).filter fun σ =>
        Star (Fin.init (α := fun _ => Perm (Fin (2 * n))) σ) ∧ con (σ (0 : Fin (m + 1)).castSucc) (σ (Fin.last (m + 1)))).card := by
      refine card_le_card fun σ hσ => ?_
      obtain ⟨b1, b2⟩ := mem_filter.1 hσ
      refine mem_filter.2 ⟨b1, fun j => ?_, ?_⟩
      · have := b2 j.castSucc
        simpa [Fin.init] using this
      · have := b2 (Fin.last m)
        simpa using this
    have sub' : (((tuples (2 * n) (m + 1 + 1)).filter Star).card : ℝ) ≤ _ := Nat.cast_le.2 sub
    set t : ℝ := ((tuples (2 * n) (m + 1)).card : ℝ) with ht
    rcases (Nat.cast_nonneg (tuples (2 * n) (m + 1)).card : (0 : ℝ) ≤ _).eq_or_lt with z | tp
    · have e1 : tuples (2 * n) (m + 1) = ∅ := card_eq_zero.1 (by exact_mod_cast z.symm)
      have e2 : ((tuples (2 * n) (m + 1 + 1)).card : ℝ) = 0 := by rw [card_tuples_succ, e1, sum_empty]
      have e3 : (((tuples (2 * n) (m + 1 + 1)).filter Star).card : ℝ) ≤ (tuples (2 * n) (m + 1 + 1)).card := by
        exact_mod_cast card_filter_le _ _
      rw [e2] at e3 ⊢; simpa using e3
    · refine le_of_mul_le_mul_right ?_ tp
      have T0 : (0 : ℝ) ≤ (tuples (2 * n) (m + 1 + 1)).card := Nat.cast_nonneg _
      calc _ ≤ _ := mul_le_mul_of_nonneg_right sub' tp.le
        _ ≤ _ := a2
        _ ≤ (1 + 1) * p0 n * (2 ^ m * p0 n ^ m * t) * (tuples (2 * n) (m + 1 + 1)).card := by gcongr
        _ = _ := by ring

/-- **Large degrees are unlikely.** -/
theorem deg_large (m : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : ℝ, 0 < D → 2 * (m : ℝ) ≤ D →
    EQ n (2 * ss n) (fun σ => if ∃ i, D ≤ ∑ k, mat σ i k then 1 else 0) ≤
      2 * ((2 * ss n : ℕ) : ℝ) * (4 * (((2 * ss n : ℕ) : ℝ) * p0 n) / D) ^ m := by
  obtain ⟨n₁, h1⟩ := event_le (m + 1) one_pos
  obtain ⟨n₂, h2⟩ := star_count m
  refine ⟨max n₁ (max n₂ 3), fun n hn D D0 hD => ?_⟩
  have g1 := h1 n ((le_max_left _ _).trans hn)
  have g2 := h2 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have n3 : 3 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have pos := p0_pos (n := n) (by omega)
  set l := 2 * ss n with hl
  have cS : (((tuples (2 * n) (m + 1)).filter Star).card : ℝ) / (tuples (2 * n) (m + 1)).card ≤ 2 ^ m * p0 n ^ m :=
    div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) g2
  -- number of stars
  let st : (Fin l → Perm (Fin (2 * n))) → ℝ := fun σ => ∑ t : Fin (m + 1) ↪ Fin l, if Star (fun i => σ (t i)) then 1 else 0
  have st0 : ∀ σ, 0 ≤ st σ := fun σ => sum_nonneg fun t _ => by split_ifs <;> norm_num
  have many : ∀ σ, IsSchedule σ → (∃ i, D ≤ ∑ k, mat σ i k) → (D / 2) ^ m ≤ st σ := by
    rintro σ hσ ⟨i, hi⟩
    set B := univ.filter fun k => con (σ i) (σ k) with hB
    have cB : D ≤ (B.card : ℝ) := by
      refine hi.trans (le_of_eq ?_)
      unfold mat; rw [sum_boole]
    have iB : i ∉ B := fun h => con_ne (by omega) (mem_filter.1 h).2 (hσ.1 i) (hσ.1 i) ⟨0, by omega⟩ rfl
    have desc : (D / 2) ^ m ≤ (B.card.descFactorial m : ℝ) := by
      have h3 : (B.card + 1 - m) ^ m ≤ B.card.descFactorial m := Nat.pow_sub_le_descFactorial _ _
      have h4 : m ≤ B.card := by exact_mod_cast (by linarith : (m : ℝ) ≤ B.card)
      have h5 : D / 2 ≤ ((B.card + 1 - m : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) h5 m).trans (by exact_mod_cast h3)
    refine desc.trans ?_
    have : B.card.descFactorial m = Fintype.card (Fin m ↪ B) := by rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
    rw [this]
    let G : (Fin m ↪ B) → (Fin (m + 1) ↪ Fin l) := fun e => ⟨Fin.cons (α := fun _ => Fin l) i fun j => (e j : Fin l), by
      rw [Fin.cons_injective_iff]
      refine ⟨?_, fun a b h => e.injective (Subtype.ext h)⟩
      rintro ⟨j, hj⟩; exact iB (hj ▸ (e j).2)⟩
    have Gi : Function.Injective G := by
      intro e e' h
      ext j
      have := congrArg (fun t : Fin (m + 1) ↪ Fin l => ((t j.succ : Fin l) : ℕ)) h
      simpa [G] using this
    calc (Fintype.card (Fin m ↪ B) : ℝ) = ∑ _e : Fin m ↪ B, (1 : ℝ) := by simp
      _ = ∑ e : Fin m ↪ B, if Star (fun k => σ (G e k)) then (1 : ℝ) else 0 := sum_congr rfl fun e _ => by
          rw [if_pos]; intro j
          simpa [G] using (mem_filter.1 (e j).2).2
      _ = ∑ t ∈ univ.map ⟨G, Gi⟩, if Star (fun k => σ (t k)) then (1 : ℝ) else 0 := by rw [sum_map]; rfl
      _ ≤ st σ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => by split_ifs <;> norm_num
  have mean : EQ n l st ≤ (l : ℝ) ^ (m + 1) * (2 * (2 ^ m * p0 n ^ m)) := by
    unfold EQ
    simp only [st, mul_sum]
    rw [sum_comm]
    calc _ ≤ ∑ _t : Fin (m + 1) ↪ Fin l, 2 * (2 ^ m * p0 n ^ m) := sum_le_sum fun t _ => by
          have := g1 t Star
          unfold EQ at this
          refine this.trans ?_
          rw [show (1 : ℝ) + 1 = 2 by norm_num]
          exact mul_le_mul_of_nonneg_left cS two_pos.le
      _ = (Fintype.card (Fin (m + 1) ↪ Fin l) : ℝ) * (2 * (2 ^ m * p0 n ^ m)) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
          exact_mod_cast Nat.descFactorial_le_pow _ _
  have D2 : 0 < (D / 2) ^ m := by positivity
  have mk : EQ n l (fun σ => if ∃ i, D ≤ ∑ k, mat σ i k then 1 else 0) * (D / 2) ^ m ≤ EQ n l st := by
    unfold EQ
    rw [sum_mul]
    refine sum_le_sum fun σ _ => ?_
    beta_reduce
    by_cases hσ : IsSchedule σ
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (seqLaw_nonneg σ)
      split_ifs with q
      · rw [one_mul]; exact many σ hσ q
      · rw [zero_mul]; exact st0 σ
    · have : seqLaw (2 * n) l σ = 0 := by unfold seqLaw; rw [if_neg hσ]
      rw [this]; simp
  rw [← le_div_iff₀ D2] at mk
  refine mk.trans ((div_le_div_of_nonneg_right mean D2.le).trans (le_of_eq ?_))
  rw [div_pow, div_pow, mul_pow, mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ]
  field_simp

end
end CircularSchedules.Spec
