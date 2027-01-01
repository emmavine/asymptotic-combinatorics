module

public import DesignCount.KernelSize

@[expose] public section

/-!
# Rounding

A fixed multiple `h` of a coordinate is an integer combination of block sums inside a set of
`q + t` points (`integer_identity`). Averaging over all permutations of the points
bounds the sum of `‖h u_a‖²` by the sum of `‖u_B‖²`, with a constant independent of
`n` (`rounding`). The values may lie in any normed group, for instance in `ℝ` or in a circle.
-/

namespace DesignCount

open Finset

noncomputable section

/-! ## An integer identity -/

theorem integer_identity {m t q h : ℕ} (htq : t < q) (hm : q + t ≤ m)
    (hh : ∀ i ≤ t, (q - i).choose (t - i) ∣ h) (a : Finset (Fin m)) (ha : a.card = t) :
    ∃ c : Finset (Fin m) → ℤ, ∀ (G : Type) [AddCommGroup G] (u : Finset (Fin m) → G),
      h • u a = ∑ B ∈ univ.powersetCard q, c B • blockSum t u B := by
  classical
  let δ : Finset (Fin m) → Finset (Fin m) → ℤ := fun b => Pi.single b 1
  let I := {B // B ∈ (univ : Finset (Fin m)).powersetCard q}
  let N : Submodule ℤ (Finset (Fin m) → ℤ) :=
    Submodule.span ℤ (Set.range fun B : I => blockSum t δ B.1)
  let π := N.mkQ
  have hmin : min t ((univ : Finset (Fin m)).card - t) = t := by
    rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨θ, hθ, hu⟩ := (basis (G := (Finset (Fin m) → ℤ) ⧸ N) univ t
    (by rw [card_univ, Fintype.card_fin]; omega)).1 fun b => π (δ b)
  rw [hmin] at hθ
  have hz : weigh t q θ = 0 := by
    refine (zero_sums_iff htq (by rw [card_univ, Fintype.card_fin]; exact hm) hθ hu).mp
      fun B hB => ?_
    have : blockSum t (fun b => π (δ b)) B = π (blockSum t δ B) := by
      rw [blockSum, blockSum, map_sum]
    rw [this]
    exact (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span ⟨⟨B, hB⟩, rfl⟩)
  have hmem : h • δ a ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero N]
    change π (h • δ a) = 0
    rw [map_nsmul, ← hu a (mem_powersetCard.mpr ⟨subset_univ _, ha⟩), spread, smul_sum]
    refine sum_eq_zero fun S hS => ?_
    have hS' := card_le_card (mem_powerset.mp hS)
    obtain ⟨k, hk⟩ := hh S.card (by omega)
    have := congrFun hz S
    rw [weigh, Pi.zero_apply] at this
    rw [hk, mul_comm, mul_smul, this, smul_zero]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  refine ⟨fun B => if hB : B ∈ univ.powersetCard q then c ⟨B, hB⟩ else 0, fun G _ u => ?_⟩
  let ev : (Finset (Fin m) → ℤ) →+ G :=
    { toFun := fun f => ∑ b, f b • u b
      map_zero' := by simp
      map_add' := fun f g => by simp [add_smul, sum_add_distrib] }
  have hev : ∀ b, ev (δ b) = u b := fun b => by
    change ∑ b', (Pi.single b (1 : ℤ) : Finset (Fin m) → ℤ) b' • u b' = u b
    rw [sum_eq_single b (fun b' _ hb => by simp [hb]) (by simp)]
    simp
  have h₁ := congrArg ev hc
  rw [map_nsmul, hev, map_sum] at h₁
  rw [← h₁, ← sum_coe_sort ((univ : Finset (Fin m)).powersetCard q)]
  refine sum_congr rfl fun B _ => ?_
  rw [map_zsmul]
  beta_reduce
  rw [dif_pos B.2, blockSum, map_sum, blockSum]
  congr 1
  exact sum_congr rfl fun b _ => hev b

/-! ## Averages over permutations -/

variable {n : ℕ}

/-- The image of a set of points. -/
def move (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) := S.map σ.toEmbedding

theorem card_move (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : (move σ S).card = S.card :=
  card_map _

theorem move_mul (σ τ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    move (σ * τ) S = move σ (move τ S) := by
  ext x; simp only [move, mem_map_equiv]; rfl

theorem move_one (S : Finset (Fin n)) : move 1 S = S := by
  ext x; simp only [move, mem_map_equiv]; rfl

theorem move_sum {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (f : Finset (Fin n) → M) :
    ∑ S ∈ univ.powersetCard k, f (move σ S) = ∑ S ∈ univ.powersetCard k, f S := by
  refine sum_nbij' (move σ) (move σ⁻¹) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · exact fun S hS => mem_powersetCard.mpr
      ⟨subset_univ _, (card_move _ _).trans (mem_powersetCard.mp hS).2⟩
  · exact fun S hS => mem_powersetCard.mpr
      ⟨subset_univ _, (card_move _ _).trans (mem_powersetCard.mp hS).2⟩
  · exact fun S _ => by rw [← move_mul, inv_mul_cancel, move_one]
  · exact fun S _ => by rw [← move_mul, mul_inv_cancel, move_one]

theorem exists_move {S S' : Finset (Fin n)} (h : S.card = S'.card) :
    ∃ σ : Equiv.Perm (Fin n), move σ S = S' := by
  let e : {x // x ∈ S} ≃ {x // x ∈ S'} := equivOfCardEq h
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_move, h])⟩
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  exact Equiv.extendSubtype_mem e y hy

theorem average {k : ℕ} {S₀ : Finset (Fin n)} (h₀ : S₀.card = k) (f : Finset (Fin n) → ℝ) :
    (n.choose k : ℝ) * ∑ σ : Equiv.Perm (Fin n), f (move σ S₀) =
      (n.factorial : ℝ) * ∑ S ∈ univ.powersetCard k, f S := by
  have h₁ : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      ∑ σ : Equiv.Perm (Fin n), f (move σ S) = ∑ σ : Equiv.Perm (Fin n), f (move σ S₀) := by
    intro S hS
    obtain ⟨τ, hτ⟩ := exists_move ((mem_powersetCard.mp hS).2.trans h₀.symm)
    rw [← hτ]
    simp only [← move_mul]
    exact (Equiv.sum_comp (Equiv.mulRight τ) fun σ => f (move σ S)).symm
  have h₂ : ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ σ : Equiv.Perm (Fin n), f (move σ S) =
      ∑ _σ : Equiv.Perm (Fin n), ∑ S ∈ univ.powersetCard k, f S := by
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => move_sum σ k f
  rw [sum_congr rfl h₁, sum_const, sum_const, card_powersetCard, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h₂
  exact h₂

theorem blockSum_map {m t : ℕ} {G : Type*} [AddCommGroup G] (e : Fin m ↪ Fin n)
    (θ : Finset (Fin n) → G) (B : Finset (Fin m)) :
    blockSum t (fun S => θ (S.map e)) B = blockSum t θ (B.map e) := by
  rw [blockSum, blockSum, powersetCard_map, sum_map]
  rfl

/-- Double counting. -/
theorem choose_double {t q : ℕ} (htq : t ≤ q) (hq : q ≤ n) :
    (n.choose t : ℝ) * topIndex t q n = n.choose q * q.choose t := by
  have := Nat.choose_mul (n := n) htq
  rw [topIndex]
  exact_mod_cast this.symm

/-- **Rounding.** -/
theorem rounding {t q h : ℕ} (htq : t < q) (hh : ∀ i ≤ t, (q - i).choose (t - i) ∣ h) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≥ q + t, ∀ (G : Type) [SeminormedAddCommGroup G]
      (θ : Finset (Fin n) → G),
      topIndex t q n * ∑ a ∈ univ.powersetCard t, ‖h • θ a‖ ^ 2 ≤
        K * ∑ B ∈ univ.powersetCard q, ‖blockSum t θ B‖ ^ 2 := by
  obtain ⟨a, -, ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (q + t)))) (n := t)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨c, hc⟩ := integer_identity htq le_rfl hh a ha
  set P := (univ : Finset (Fin (q + t))).powersetCard q
  set X : ℝ := ∑ B ∈ P, ((c B : ℝ)) ^ 2
  have hX : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨q.choose t * X * P.card + 1, by positivity, fun n hn G _ θ => ?_⟩
  set E := ∑ B ∈ (univ : Finset (Fin n)).powersetCard q, ‖blockSum t θ B‖ ^ 2
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  set D := ∑ a ∈ (univ : Finset (Fin n)).powersetCard t, ‖h • θ a‖ ^ 2
  let e : Fin (q + t) ↪ Fin n := Fin.castLEEmb hn
  have pt : ∀ σ : Equiv.Perm (Fin n), ‖h • θ (move σ (a.map e))‖ ^ 2 ≤
      X * ∑ B ∈ P, ‖blockSum t θ (move σ (B.map e))‖ ^ 2 := by
    intro σ
    have h₁ := hc G fun S => θ (move σ (S.map e))
    have h₂ : ∀ B : Finset (Fin (q + t)), blockSum t (fun S => θ (move σ (S.map e))) B =
        blockSum t θ (move σ (B.map e)) := fun B => by
      have := blockSum_map (t := t) (e.trans σ.toEmbedding) θ B
      simpa only [move, map_map] using this
    simp only [h₂] at h₁
    rw [h₁]
    calc _ ≤ (∑ B ∈ P, |(c B : ℝ)| * ‖blockSum t θ (move σ (B.map e))‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
            (sum_le_sum fun B _ => ?_)) 2
          have := norm_zsmul_le (c B) (blockSum t θ (move σ (B.map e)))
          rwa [Int.norm_eq_abs] at this
      _ ≤ (∑ B ∈ P, |(c B : ℝ)| ^ 2) * ∑ B ∈ P, ‖blockSum t θ (move σ (B.map e))‖ ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by simp only [sq_abs, X]
  have hN : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have hM : (0 : ℝ) < n.choose q := by exact_mod_cast Nat.choose_pos (by omega)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have s₁ := average (by rw [card_map, ha]) (S₀ := a.map e) fun S => ‖h • θ S‖ ^ 2
  have s₂ : ∀ B ∈ P, (n.choose q : ℝ) * ∑ σ : Equiv.Perm (Fin n),
      ‖blockSum t θ (move σ (B.map e))‖ ^ 2 = n.factorial * E := fun B hB =>
    average (by rw [card_map, (mem_powersetCard.mp hB).2]) (S₀ := B.map e)
      fun S => ‖blockSum t θ S‖ ^ 2
  have s₃ := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin n)))) => pt σ
  rw [← mul_sum, sum_comm] at s₃
  -- `M ∑_a ≤ X |P| N ∑_B`
  have s₄ : (n.choose q : ℝ) * D ≤ X * P.card * n.choose t * E := by
    have h₁ : (n.choose q : ℝ) * ((n.choose t : ℝ) * ∑ σ : Equiv.Perm (Fin n),
        ‖h • θ (move σ (a.map e))‖ ^ 2) ≤ n.choose t * (X * (P.card * (n.factorial * E))) := by
      have h₂ : ∑ B ∈ P, (n.choose q : ℝ) * ∑ σ : Equiv.Perm (Fin n),
          ‖blockSum t θ (move σ (B.map e))‖ ^ 2 = P.card * (n.factorial * E) := by
        rw [sum_congr rfl s₂, sum_const, nsmul_eq_mul]
      rw [← h₂, ← mul_sum]
      calc _ = (n.choose t : ℝ) * n.choose q * ∑ σ : Equiv.Perm (Fin n),
            ‖h • θ (move σ (a.map e))‖ ^ 2 := by ring
        _ ≤ (n.choose t : ℝ) * n.choose q * (X * ∑ B ∈ P, ∑ σ : Equiv.Perm (Fin n),
            ‖blockSum t θ (move σ (B.map e))‖ ^ 2) := by gcongr
        _ = _ := by ring
    rw [s₁] at h₁
    refine le_of_mul_le_mul_left ?_ hf
    calc _ = (n.choose q : ℝ) * (n.factorial * D) := by ring
      _ ≤ _ := h₁
      _ = _ := by ring
  have s₅ := choose_double (n := n) htq.le (by omega)
  refine le_of_mul_le_mul_left ?_ hN
  calc (n.choose t : ℝ) * (topIndex t q n * D) = q.choose t * (n.choose q * D) := by
        rw [← mul_assoc, s₅]; ring
    _ ≤ q.choose t * (X * P.card * n.choose t * E) := by gcongr
    _ = n.choose t * (q.choose t * X * P.card * E) := by ring
    _ ≤ n.choose t * ((q.choose t * X * P.card + 1) * E) := by
        refine mul_le_mul_of_nonneg_left ?_ hN.le
        linarith

/-- **Spectral gap.** -/
theorem spectral_gap {t q : ℕ} (htq : t < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≥ q + t, ∀ θ : Finset (Fin n) → ℝ,
      topIndex t q n * ∑ a ∈ univ.powersetCard t, θ a ^ 2 ≤
        K * ∑ B ∈ univ.powersetCard q, blockSum t θ B ^ 2 := by
  set h := ∏ i ∈ range (t + 1), (q - i).choose (t - i) with hh
  have hpos : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i hi => by
    have := mem_range.mp hi
    exact (Nat.choose_pos (by omega)).ne')
  obtain ⟨K, hK, H⟩ := rounding htq (h := h) fun i hi =>
    dvd_prod_of_mem _ (mem_range.mpr (by omega))
  refine ⟨K, hK, fun n hn θ => le_trans ?_ (le_trans (H n hn ℝ θ) (le_of_eq ?_))⟩
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hpos
    rw [Real.norm_eq_abs, sq_abs, nsmul_eq_mul, mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1)
  · simp only [Real.norm_eq_abs, sq_abs]

end

end DesignCount
