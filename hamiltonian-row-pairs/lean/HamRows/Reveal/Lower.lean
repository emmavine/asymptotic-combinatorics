module

public import HamRows.Reveal.Coincide

/-!
# The probability that a cycle is closed

`le_prE_reg`: in a regular state every edge has probability at least `(1 - 3 κ) / M` (one switching). So a step closes a cycle of one of
the `k` rows with probability at least `(1 - δ / 2) k / M` if there are few forbidden pairs and few coincidences (`close_ge`).
-/

@[expose] public section

namespace HamRows.Reveal

open Finset Equiv Intercalates
open Schedules (Kern)
open scoped Classical

noncomputable section

variable {n : ℕ} {G : Fin n → Fin n → Prop} {l : List (Stp n)}

/-! ## The lower bound for one edge -/

section Edge

variable {A : Finset (Fin n)} {ρ : Perm (Fin n)}

theorem card_bad {d : ℕ} {u v x : Fin n} (hu : u ∈ A) (hv : v ∈ syms A ρ) (hx : x ∈ A) (xu : x ≠ u)
    (hC : ∀ c ∈ A, (mC G A ρ c).card ≤ d) (hS : ∀ s ∈ syms A ρ, (mS G A s).card ≤ d) :
    ((pmE G A ρ x v).filter fun σ => ¬G x (σ u)).card * (A.card - 1 - 1 - 2 * d) ≤ d * (pmE G A ρ x v).card := by
  by_cases g : G x v
  swap
  · have : pmE G A ρ x v = ∅ := filter_eq_empty_iff.2 fun σ hσ e => g (e ▸ (mem_pm.1 hσ).2 x hx)
    rw [this]; simp
  have cover : (pmE G A ρ x v).filter (fun σ => ¬G x (σ u)) ⊆ (mC G A ρ x).biUnion fun v' => pm2 G A ρ x v u v' := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact mem_biUnion.2 ⟨σ u, mem_filter.2 ⟨pm_apply_mem h3 hu, h2⟩, mem_filter.2 ⟨h3, h4, rfl⟩⟩
  have one : ∀ v' ∈ mC G A ρ x, (pm2 G A ρ x v u v').card * (A.card - 1 - 1 - 2 * d) ≤ (pmE G A ρ x v).card := by
    intro v' hv'
    obtain ⟨h1, h2⟩ := mem_filter.1 hv'
    have ne : v' ≠ v := fun e => h2 (e ▸ g)
    rw [pm2_eq hx hv g, pmE_eq hx hv g]
    have := card_pmE_mul_le (G := G) (A := A.erase x) (ρ := rep ρ x v) (u := u) (v := v') (d := d) (mem_erase.2 ⟨xu.symm, hu⟩)
      (by rw [syms_erase hx hv]; exact mem_erase.2 ⟨ne, h1⟩)
      (fun c hc => (mC_erase_le hx hv c).trans (hC c (mem_erase.1 hc).2))
      (fun s hs => (mS_erase_le A x s).trans (hS s (by rw [syms_erase hx hv] at hs; exact (mem_erase.1 hs).2)))
    rwa [card_erase_of_mem hx] at this
  calc _ ≤ (∑ v' ∈ mC G A ρ x, (pm2 G A ρ x v u v').card) * (A.card - 1 - 1 - 2 * d) :=
        Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ v' ∈ mC G A ρ x, (pm2 G A ρ x v u v').card * (A.card - 1 - 1 - 2 * d) := sum_mul _ _ _
    _ ≤ ∑ v' ∈ mC G A ρ x, (pmE G A ρ x v).card := sum_le_sum one
    _ = (mC G A ρ x).card * (pmE G A ρ x v).card := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (hC x hx)

theorem card_good {u v x : Fin n} (hu : u ∈ A) (hx : x ∈ A) (g : G u v) :
    ((pmE G A ρ x v).filter fun σ => ¬¬G x (σ u)).card ≤ (pmE G A ρ u v).card := by
  refine card_le_card_of_injOn (fun σ => σ * swap u x) (fun σ hσ => ?_) fun σ _ τ _ e => mul_right_cancel e
  obtain ⟨h1, h2⟩ := mem_filter.1 hσ
  obtain ⟨h3, h4⟩ := mem_filter.1 h1
  exact mem_filter.2 ⟨mul_swap_mem h3 hu hx (by rw [h4]; exact g) (not_not.1 h2), by
    change (σ * swap u x) u = v
    rw [Perm.mul_apply, swap_apply_left, h4]⟩

theorem card_lower {d : ℕ} {u v : Fin n} (hu : u ∈ A) (hv : v ∈ syms A ρ) (g : G u v)
    (hC : ∀ c ∈ A, (mC G A ρ c).card ≤ d) (hS : ∀ s ∈ syms A ρ, (mS G A s).card ≤ d) :
    (pm G A ρ).card * (A.card - 1 - 1 - 2 * d) ≤ A.card * (pmE G A ρ u v).card * (A.card - 1 - 1 - 2 * d) + d * (pm G A ρ).card := by
  set D := A.card - 1 - 1 - 2 * d
  have c : (pm G A ρ).card = ∑ x ∈ A, (pmE G A ρ x v).card := by
    have : ∀ x, pmE G A ρ x v = (pm G A ρ).filter fun σ => σ.symm v = x := fun x => by
      unfold pmE
      exact filter_congr fun σ _ => ⟨fun q => by rw [← q, symm_apply_apply], fun q => by rw [← q, apply_symm_apply]⟩
    simp only [this]
    exact card_eq_sum_card_fiberwise fun σ hσ => symm_apply_mem hσ hv
  have one : ∀ x ∈ A, (pmE G A ρ x v).card * D ≤ (pmE G A ρ u v).card * D + d * (pmE G A ρ x v).card := by
    intro x hx
    by_cases xu : x = u
    · rw [xu]; exact Nat.le_add_right _ _
    · rw [← card_filter_add_card_filter_not (s := pmE G A ρ x v) (fun σ => ¬G x (σ u)), add_mul, add_comm]
      rw [card_filter_add_card_filter_not (s := pmE G A ρ x v) (fun σ => ¬G x (σ u))]
      exact add_le_add (Nat.mul_le_mul_right _ (card_good hu hx g)) (card_bad hu hv hx xu hC hS)
  calc (pm G A ρ).card * D = ∑ x ∈ A, (pmE G A ρ x v).card * D := by rw [c, sum_mul]
    _ ≤ ∑ x ∈ A, ((pmE G A ρ u v).card * D + d * (pmE G A ρ x v).card) := sum_le_sum one
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← c, mul_assoc]

end Edge

theorem le_prE_reg {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (reg : RegAt κ G l) (big : 1000 ≤ (st l).1.card) (h : Ok G l) {x y : Fin n}
    (hx : x ∈ (st l).1) (hy : y ∈ syms (st l).1 (st l).2) (g : G x y) :
    (1 - 3 * κ) / (st l).1.card ≤ prE G (st l).1 (st l).2 x y := by
  set A := (st l).1
  set ρ := (st l).2
  set d : ℕ := ⌊2 * κ * A.card⌋₊ with hd
  have A0 : (1000 : ℝ) ≤ A.card := by exact_mod_cast big
  have d1 : (d : ℝ) ≤ 2 * κ * A.card := Nat.floor_le (by positivity)
  have d2 : (d : ℝ) ≤ A.card / 500 := d1.trans (by nlinarith)
  have key := card_lower (G := G) (d := d) hx hy g (fun c hc => Nat.le_floor (reg.1 c hc)) fun s hs => Nat.le_floor (reg.2 s hs)
  have d3 : 2 + 2 * d ≤ A.card := by
    have : (2 + 2 * d : ℝ) ≤ A.card := by linarith
    exact_mod_cast this
  have cast : ((A.card - 1 - 1 - 2 * d : ℕ) : ℝ) = A.card - 2 - 2 * d := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have key : ((pm G A ρ).card : ℝ) * (A.card - 2 - 2 * d) ≤
      A.card * (pmE G A ρ x y).card * (A.card - 2 - 2 * d) + d * (pm G A ρ).card := by
    rw [← cast]; exact_mod_cast key
  have P0 : (0 : ℝ) < (pm G A ρ).card := by exact_mod_cast card_pos.2 h.2
  set D : ℝ := A.card - 2 - 2 * d with hD
  have D0 : 0 < D := by rw [hD]; linarith
  have dD : (d : ℝ) ≤ 3 * κ * D := by
    have : 99 / 100 * (A.card : ℝ) ≤ D := by rw [hD]; linarith
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  unfold prE
  rw [div_le_div_iff₀ (by linarith) P0]
  have a : d * ((pm G A ρ).card : ℝ) ≤ 3 * κ * D * (pm G A ρ).card := mul_le_mul_of_nonneg_right dD P0.le
  have b : ((pm G A ρ).card : ℝ) * (1 - 3 * κ) * D ≤ A.card * (pmE G A ρ x y).card * D := by linarith
  have := le_of_mul_le_mul_right b D0
  linarith

/-! ## Several rows -/

/-- The symbols which close a cycle of one of the rows, for the column `x`. -/
theorem close_col (h : List (Perm (Fin n))) (R : Finset ℕ) (ag : ∀ r ∈ R, Agr (row h r) l) {x : Fin n} (hx : x ∈ (st l).1) :
    (R.card : ℝ) - (R.filter fun r => ¬G x (bet (row h r) l x)).card - (R.filter fun r => Coi h R l (x, r)).card ≤
      ((syms (st l).1 (st l).2).filter fun y => G x y ∧ ∃ r ∈ R, bet (row h r) l x = y).card := by
  set S := R.filter fun r => G x (bet (row h r) l x) ∧ ¬Coi h R l (x, r) with hS
  have a : S.card ≤ ((syms (st l).1 (st l).2).filter fun y => G x y ∧ ∃ r ∈ R, bet (row h r) l x = y).card := by
    refine card_le_card_of_injOn (fun r => bet (row h r) l x) (fun r hr => ?_) fun r hr r' hr' e => ?_
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 (mem_coe.1 hr)
      exact mem_coe.2 (mem_filter.2 ⟨by rw [← (ag r h1).syms]; exact apply_mem_syms hx, h2, r, h1, rfl⟩)
    · by_contra ne
      obtain ⟨h1, -, h3⟩ := mem_filter.1 (mem_coe.1 hr)
      exact h3 ⟨r', (mem_filter.1 (mem_coe.1 hr')).1, fun q => ne q.symm, e.symm⟩
  have b : R ⊆ S ∪ ((R.filter fun r => ¬G x (bet (row h r) l x)) ∪ R.filter fun r => Coi h R l (x, r)) := by
    intro r hr
    by_cases g : G x (bet (row h r) l x)
    · by_cases c : Coi h R l (x, r)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hr, c⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨hr, g, c⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hr, g⟩))
  have c := (card_le_card b).trans ((card_union_le _ _).trans (add_le_add le_rfl (card_union_le _ _)))
  have a : (S.card : ℝ) ≤ _ := Nat.cast_le.2 a
  have c : (R.card : ℝ) ≤ S.card + ((R.filter fun r => ¬G x (bet (row h r) l x)).card + (R.filter fun r => Coi h R l (x, r)).card) := by
    exact_mod_cast c
  linarith

/-- **The probability that a cycle is closed.** -/
theorem close_ge {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (hκδ : 50 * κ ≤ δ) (h : List (Perm (Fin n)))
    (R : Finset ℕ) (reg : RegAt κ G l) (big : 1000 ≤ (st l).1.card) (ok : Ok G l) (ag : ∀ r ∈ R, Agr (row h r) l)
    (fb : ∀ r ∈ R, (forb G (row h r) l : ℝ) ≤ δ / 5 * (st l).1.card) (co : (coin h R l : ℝ) ≤ δ / 5 * (R.card * (st l).1.card)) :
    (1 - δ / 2) * R.card / (st l).1.card ≤ mn G l (fun x y => if ∃ r ∈ R, bet (row h r) l x = y then 1 else 0) := by
  set M : ℝ := (((st l).1.card : ℕ) : ℝ) with hM
  have M0 : (0 : ℝ) < M := by rw [hM]; exact_mod_cast (by omega : 0 < (st l).1.card)
  set k : ℝ := ((R.card : ℕ) : ℝ) with hk
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  set q := (1 - 3 * κ) / M with hq
  have q0 : 0 ≤ q := div_nonneg (by linarith) M0.le
  have col : ∀ x ∈ (st l).1, q * (k - (R.filter fun r => ¬G x (bet (row h r) l x)).card - (R.filter fun r => Coi h R l (x, r)).card) ≤
      ∑ y ∈ syms (st l).1 (st l).2, prE G (st l).1 (st l).2 x y * (if ∃ r ∈ R, bet (row h r) l x = y then 1 else 0) := by
    intro x hx
    refine (mul_le_mul_of_nonneg_left (close_col h R ag hx) q0).trans ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun y hy => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => prE_nonneg)
    · obtain ⟨a, b, -⟩ := mem_filter.1 hy
      exact le_prE_reg h0 h1 reg big ok hx a b
    · obtain ⟨a, -, b⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨a, b⟩
  have s1 : ∑ x ∈ (st l).1, ((R.filter fun r => ¬G x (bet (row h r) l x)).card : ℝ) = ∑ r ∈ R, (forb G (row h r) l : ℝ) := by
    simp only [← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_boole]; rfl
  have s2 : ∑ x ∈ (st l).1, ((R.filter fun r => Coi h R l (x, r)).card : ℝ) = coin h R l := by
    rw [coin_eq, ← sum_boole, sum_product]
    exact sum_congr rfl fun x _ => (sum_boole _ _).symm
  have s3 : ∑ r ∈ R, (forb G (row h r) l : ℝ) ≤ k * (δ / 5 * M) := by
    refine (sum_le_sum fb).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have tot : q * (k * M - k * (δ / 5 * M) - δ / 5 * (k * M)) ≤
      ∑ x ∈ (st l).1, ∑ y ∈ syms (st l).1 (st l).2, prE G (st l).1 (st l).2 x y * (if ∃ r ∈ R, bet (row h r) l x = y then 1 else 0) := by
    refine le_trans ?_ (sum_le_sum col)
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, s1, s2, sum_const, nsmul_eq_mul, ← hM]
    refine mul_le_mul_of_nonneg_left ?_ q0
    linarith
  unfold mn
  refine div_le_div_of_nonneg_right (le_trans ?_ tot) M0.le
  have e : q * (k * M - k * (δ / 5 * M) - δ / 5 * (k * M)) = (1 - 3 * κ) * (1 - 2 * δ / 5) * k := by rw [hq]; field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ k0
  nlinarith

end

end HamRows.Reveal
