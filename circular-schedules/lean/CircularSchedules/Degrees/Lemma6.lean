module

public import CircularSchedules.Degrees.Switch

/-!
# Lemma 6: a new round closes a given round into one cycle with probability `p₀ (1 + o(1))`, whatever the past
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CircularSchedules.Degrees
open Finset Equiv SimpleGraph Sequential Kernel Filter Real
open scoped Classical Topology

noncomputable section

variable {n m : ℕ}

/-- The sum of `|A|` over a class of matchings stable under conjugation. -/
lemma sum_card_A (σ : Fin m → Perm (Fin (2 * n))) (M : Perm (Fin (2 * n))) (S Al : Finset (Perm (Fin (2 * n))))
    (hAl : ∀ B ∈ S, ∀ κ : Perm (Fin (2 * n)), (κ * B * κ⁻¹ ∈ Al ↔ ∀ i v, κ (B v) ≠ σ i (κ v)))
    (inv : ∀ κ : Perm (Fin (2 * n)), (∀ v, κ (M v) = M (κ v)) → ∀ B ∈ S, κ * B * κ⁻¹ ∈ S ∧ κ⁻¹ * B * κ ∈ S) :
    ∑ B ∈ S, (A σ M B).card =
      (univ.filter fun κ : Perm (Fin (2 * n)) => ∀ v, κ (M v) = M (κ v)).card * (S ∩ Al).card := by
  set C := univ.filter fun κ : Perm (Fin (2 * n)) => ∀ v, κ (M v) = M (κ v) with hC
  have h1 : ∀ B ∈ S, (A σ M B).card = (C.filter fun κ => κ * B * κ⁻¹ ∈ Al).card := fun B hB => by
    congr 1
    ext κ
    rw [mem_A, mem_filter, hC, mem_filter, hAl B hB κ]
    simp
  rw [sum_congr rfl h1]
  have h2 : ∑ B ∈ S, (C.filter fun κ => κ * B * κ⁻¹ ∈ Al).card = ∑ κ ∈ C, (S.filter fun B => κ * B * κ⁻¹ ∈ Al).card := by
    simp only [card_filter]
    exact sum_comm
  rw [h2]
  have h3 : ∀ κ ∈ C, (S.filter fun B => κ * B * κ⁻¹ ∈ Al).card = (S ∩ Al).card := fun κ hκ => by
    have κM := (mem_filter.1 hκ).2
    refine card_bij (fun B _ => κ * B * κ⁻¹) (fun B hB => ?_) (fun a _ b _ e => ?_) fun B' hB' => ?_
    · obtain ⟨b1, b2⟩ := mem_filter.1 hB
      exact mem_inter.2 ⟨(inv κ κM B b1).1, b2⟩
    · exact mul_left_cancel (mul_right_cancel e)
    · obtain ⟨b1, b2⟩ := mem_inter.1 hB'
      have e : κ * (κ⁻¹ * B' * κ) * κ⁻¹ = B' := by group
      exact ⟨κ⁻¹ * B' * κ, mem_filter.2 ⟨(inv κ κM B' b1).2, by rw [e]; exact b2⟩, e⟩
  rw [sum_congr rfl h3, sum_const, smul_eq_mul]

lemma conj_matching {N : ℕ} {B : Perm (Fin N)} (hB : IsMatching B) (κ : Perm (Fin N)) : IsMatching (κ * B * κ⁻¹) := by
  refine ⟨fun v h => ?_, fun v => ?_⟩
  · have h1 := congrArg κ.symm h
    simp only [Perm.mul_apply, Perm.coe_inv, symm_apply_apply] at h1
    exact hB.1 _ h1
  · simp only [Perm.mul_apply, Perm.coe_inv, symm_apply_apply, hB.2, apply_symm_apply]

lemma conj_apply {N : ℕ} (κ B : Perm (Fin N)) (v : Fin N) : (κ * B * κ⁻¹) (κ v) = κ (B v) := by
  simp only [Perm.mul_apply, Perm.coe_inv, symm_apply_apply]

lemma conj_con {N : ℕ} {M B κ : Perm (Fin N)} (hM : IsMatching M) (hB : IsMatching B) (κM : ∀ v, κ (M v) = M (κ v))
    (h : con M B) : con M (κ * B * κ⁻¹) := by
  have hB' := conj_matching hB κ
  let f : twoRounds M B →g twoRounds M (κ * B * κ⁻¹) := ⟨κ, fun {a b} hab => by
    rcases (adj_iff hM hB).1 hab with q | q
    · exact (adj_iff hM hB').2 (.inl (by rw [← q, κM]))
    · exact (adj_iff hM hB').2 (.inr (by rw [← q, conj_apply]))⟩
  have : Nonempty (Fin N) := h.nonempty
  refine ⟨fun a b => ?_⟩
  have := (h.preconnected (κ.symm a) (κ.symm b)).map f
  change (twoRounds M (κ * B * κ⁻¹)).Reachable (κ (κ.symm a)) (κ (κ.symm b)) at this
  simpa using this

/-- The exact comparison at finite size. -/
theorem lemma6_finite {σ : Fin m → Perm (Fin (2 * n))} (hσ : IsSchedule σ) (i : Fin m) (hm : 16 * m ≤ 2 * n)
    (hn : 16 ≤ n) (E : ℝ) (hE : ∏ k ∈ range n, (1 + (((1 - 4 * (m:ℝ) / (2 * n : ℕ))⁻¹ - 1) / (2 * k + 1))) ≤ E)
    (r : ℝ) (hD : (Seq.nxt (fun _ : Fin 1 => σ i)).Nonempty)
    (hr : ((Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card : ℝ) = r * (Seq.nxt (fun _ : Fin 1 => σ i)).card) :
    ∃ V : ℝ, 0 < V ∧ V ≤ 1 + r * (E - 1) ∧ 1 ≤ V * (1 + r * (E - 1)) ∧
      (((Seq.nxt σ).filter fun a => con (σ i) a).card : ℝ) * V = pp n * r * (Seq.nxt σ).card := by
  set M := σ i with hMd
  have hM : IsMatching M := hσ.1 i
  set Ω := Om (∅ : Finset (Fin (2 * n) × Fin (2 * n))) with hΩ
  set D := Seq.nxt (fun _ : Fin 1 => M) with hDd
  set H := Ω.filter fun B => con M B with hHd
  set Al := Seq.nxt σ with hAld
  set C := univ.filter fun κ : Perm (Fin (2 * n)) => ∀ v, κ (M v) = M (κ v) with hC
  set q := 1 - 4 * (m:ℝ) / (2 * n : ℕ) with hq
  have N0 : (0:ℝ) < (2 * n : ℕ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have mN : 4 * (m:ℝ) / (2 * n : ℕ) ≤ 1 / 4 := by
    rw [div_le_iff₀ N0]
    have : (16 * m : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast hm
    linarith
  have q0 : 0 < q := by linarith
  have q1 : q ≤ 1 := by
    have : 0 ≤ 4 * (m:ℝ) / (2 * n : ℕ) := by positivity
    linarith
  have memΩ : ∀ B : Perm (Fin (2 * n)), B ∈ Ω ↔ IsMatching B := fun B => by
    rw [hΩ, Om_empty_eq]; exact mem_PM
  have memD : ∀ B : Perm (Fin (2 * n)), B ∈ D ↔ Dj M B := fun B => by
    rw [hDd, Seq.mem_nxt]
    exact ⟨fun h => ⟨h.1, h.2 0⟩, fun h => ⟨h.pm, fun _ => h.ne⟩⟩
  have DΩ : D ⊆ Ω := fun B hB => (memΩ B).2 ((memD B).1 hB).pm
  have HD : H ⊆ D := fun B hB => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hB
    have hB := (memΩ B).1 h1
    exact (memD B).2 ⟨hB, fun v => (con_ne (by omega) h2 hM hB v).symm⟩
  have AlD : Al ⊆ D := fun a ha => by
    obtain ⟨h1, h2⟩ := Seq.mem_nxt.1 ha
    exact (memD a).2 ⟨h1, h2 i⟩
  -- the invariance
  have hAl : ∀ B : Perm (Fin (2 * n)), IsMatching B → ∀ κ : Perm (Fin (2 * n)),
      (κ * B * κ⁻¹ ∈ Al ↔ ∀ j v, κ (B v) ≠ σ j (κ v)) := fun B hB κ => by
    rw [hAld, Seq.mem_nxt]
    constructor
    · intro h j v
      rw [← conj_apply κ B v]; exact h.2 j (κ v)
    · intro h
      refine ⟨conj_matching hB κ, fun j v => ?_⟩
      obtain ⟨w, rfl⟩ := κ.surjective v
      rw [conj_apply]; exact h j w
  have invC : ∀ κ : Perm (Fin (2 * n)), (∀ v, κ (M v) = M (κ v)) → ∀ v, κ⁻¹ (M v) = M (κ⁻¹ v) := fun κ h v => by
    obtain ⟨w, rfl⟩ := κ.surjective v
    rw [← h]
    simp only [Perm.coe_inv, symm_apply_apply]
  have invD : ∀ κ : Perm (Fin (2 * n)), (∀ v, κ (M v) = M (κ v)) → ∀ B ∈ D, κ * B * κ⁻¹ ∈ D := fun κ κM B hB => by
    have b := (memD B).1 hB
    refine (memD _).2 ⟨conj_matching b.pm κ, fun v => ?_⟩
    obtain ⟨w, rfl⟩ := κ.surjective v
    rw [conj_apply, ← κM]
    exact fun e => b.ne w (κ.injective e)
  have invH : ∀ κ : Perm (Fin (2 * n)), (∀ v, κ (M v) = M (κ v)) → ∀ B ∈ H, κ * B * κ⁻¹ ∈ H := fun κ κM B hB => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hB
    have b := (memΩ B).1 h1
    exact mem_filter.2 ⟨(memΩ _).2 (conj_matching b κ), conj_con hM b κM h2⟩
  have back : ∀ (κ B : Perm (Fin (2 * n))), κ⁻¹ * B * κ = κ⁻¹ * B * κ⁻¹⁻¹ := fun κ B => by rw [inv_inv]
  have sD := sum_card_A σ M D Al (fun B hB κ => hAl B ((memD B).1 hB).pm κ) fun κ κM B hB =>
    ⟨invD κ κM B hB, by rw [back]; exact invD κ⁻¹ (invC κ κM) B hB⟩
  have sH := sum_card_A σ M H Al (fun B hB κ => hAl B ((memΩ B).1 (mem_filter.1 hB).1) κ) fun κ κM B hB =>
    ⟨invH κ κM B hB, by rw [back]; exact invH κ⁻¹ (invC κ κM) B hB⟩
  rw [← hC] at sD sH
  rw [inter_eq_right.2 AlD] at sD
  have eH : H ∩ Al = Al.filter fun a => con M a := by
    ext a
    simp only [hHd, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨DΩ (AlD h.1), h.2⟩, h.1⟩⟩
  rw [eH] at sH
  -- the number of Hamiltonian partners
  have Ω0 : (0:ℝ) < Ω.card := by
    have : Ω.Nonempty := hD.mono DΩ
    exact_mod_cast card_pos.2 this
  have cardH : (H.card : ℝ) = pp n * Ω.card := by
    have : H.card = rr n 0 := by
      have := rc_empty (by omega : 2 ≤ n) rfl hM
      exact this
    rw [this, pp]
    exact (div_mul_cancel₀ _ Ω0.ne').symm
  have H0 : H.Nonempty := by
    have : H.card = rr n 0 := rc_empty (by omega : 2 ≤ n) rfl hM
    rw [← card_pos, this]; unfold rr; positivity
  obtain ⟨H1, hH1⟩ := H0
  have dH1 : Dj M H1 := (memD _).1 (HD hH1)
  have cH1 : con M H1 := (mem_filter.1 hH1).2
  set a : ℝ := ((A σ M H1).card : ℝ) with ha
  have constH : ∀ B ∈ H, ((A σ M B).card : ℝ) = a := fun B hB => by
    have h := mem_filter.1 hB
    obtain ⟨τ, t1, t2⟩ := conj_of_con (by omega) hM dH1.pm ((memΩ B).1 h.1) cH1 h.2
    rw [ha, card_A_conj t1 t2]
  have sHR : (H.card : ℝ) * a = C.card * (Al.filter fun a => con M a).card := by
    have : ∑ B ∈ H, ((A σ M B).card : ℝ) = H.card * a := by
      rw [sum_congr rfl constH, sum_const, nsmul_eq_mul]
    rw [← this]; exact_mod_cast sH
  have C0 : (0:ℝ) < C.card := by
    have : C.Nonempty := ⟨1, mem_filter.2 ⟨mem_univ _, fun v => rfl⟩⟩
    exact_mod_cast card_pos.2 this
  have D0 : (0:ℝ) < D.card := by exact_mod_cast card_pos.2 hD
  have qi0 : 0 ≤ q⁻¹ := (inv_pos.2 q0).le
  have qi1 : 1 ≤ q⁻¹ := (one_le_inv₀ q0).2 q1
  have r0 : 0 ≤ r := by
    have h : 0 ≤ r * D.card := hr ▸ Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_left h D0
  have E1 : 1 ≤ E := by
    refine le_trans ?_ hE
    refine le_trans (le_of_eq (prod_const_one (s := range n) (M := ℝ)).symm) (prod_le_prod₀ (fun _ _ => zero_le_one)
      fun k _ => ?_)
    have : 0 ≤ (q⁻¹ - 1) / (2 * (k:ℝ) + 1) := div_nonneg (by linarith) (by positivity)
    linarith
  have dlt : 0 ≤ r * (E - 1) := mul_nonneg r0 (by linarith)
  have sDR : ∑ B ∈ D, ((A σ M B).card : ℝ) = C.card * Al.card := by exact_mod_cast sD
  have comp : ∀ B ∈ D, q ^ cc M B * a ≤ (A σ M B).card ∧ ((A σ M B).card : ℝ) ≤ a * q⁻¹ ^ cc M B := fun B hB => by
    have h := A_compare (σ := σ) (fun j => hσ.1 j) hM hm (by omega) dH1 cH1 B ((memD B).1 hB)
    rw [← hq] at h
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q0.le q1 (Nat.sub_le _ _)) (Nat.cast_nonneg _)) h.2
    · have h1 : ((A σ M B).card : ℝ) ≤ a * q⁻¹ ^ (cc M B - 1) := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos q0 _), mul_comm]
        exact h.1
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ qi1 (Nat.sub_le _ _)) (Nat.cast_nonneg _))
  rcases (show 0 ≤ a from Nat.cast_nonneg _).eq_or_lt with a00 | a0
  · have z : ∑ B ∈ D, ((A σ M B).card : ℝ) = 0 := sum_eq_zero fun B hB => by
      have := (comp B hB).2
      rw [← a00, zero_mul] at this
      exact le_antisymm this (Nat.cast_nonneg _)
    rw [z] at sDR
    have Al0 : (Al.card : ℝ) = 0 := (mul_eq_zero.1 sDR.symm).resolve_left C0.ne'
    have X0 : ((Al.filter fun a => con M a).card : ℝ) = 0 := by
      have : Al = ∅ := card_eq_zero.1 (by exact_mod_cast Al0)
      rw [this, filter_empty, card_empty, Nat.cast_zero]
    refine ⟨1, one_pos, by linarith, by linarith, ?_⟩
    rw [X0, Al0]; ring
  set U := ∑ B ∈ D, q⁻¹ ^ cc M B with hUd
  have sumΩ : ∑ B ∈ Ω, q⁻¹ ^ cc M B ≤ Ω.card * E := by
    have e1 : ∑ B ∈ Ω, q⁻¹ ^ cc M B = ∏ k ∈ range n, (q⁻¹ + 2 * k) := sum_Om_pow_cc hM _
    have e2 : (Ω.card : ℝ) = ∏ k ∈ range n, (1 + 2 * (k:ℝ)) := card_Om_empty n
    have e3 : ∏ k ∈ range n, (q⁻¹ + 2 * (k:ℝ)) =
        (∏ k ∈ range n, (1 + 2 * (k:ℝ))) * ∏ k ∈ range n, (1 + (q⁻¹ - 1) / (2 * k + 1)) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun k _ => ?_
      have : (2 * (k:ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [e1, e3, ← e2]
    exact mul_le_mul_of_nonneg_left hE Ω0.le
  have Uup : U ≤ D.card * (1 + r * (E - 1)) := by
    have h1 : ∑ B ∈ D, (q⁻¹ ^ cc M B - 1) ≤ ∑ B ∈ Ω, (q⁻¹ ^ cc M B - 1) :=
      sum_le_sum_of_subset_of_nonneg DΩ fun B _ _ => sub_nonneg.2 (one_le_pow₀ qi1)
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h1
    rw [← hUd] at h1
    have : (D.card : ℝ) * (1 + r * (E - 1)) = D.card + Ω.card * (E - 1) := by rw [hr]; ring
    rw [this]
    linarith
  have SDup : ∑ B ∈ D, ((A σ M B).card : ℝ) ≤ a * U := by
    rw [hUd, mul_sum]
    exact sum_le_sum fun B hB => (comp B hB).2
  have cs : (D.card : ℝ) ^ 2 ≤ (∑ B ∈ D, q ^ cc M B) * U := by
    have := sum_mul_sq_le_sq_mul_sq D (fun B => √(q ^ cc M B)) (fun B => √(q⁻¹ ^ cc M B))
    have e1 : ∀ B ∈ D, √(q ^ cc M B) * √(q⁻¹ ^ cc M B) = 1 := fun B _ => by
      rw [← sqrt_mul (pow_nonneg q0.le _), ← mul_pow, mul_inv_cancel₀ q0.ne', one_pow, sqrt_one]
    rw [sum_congr rfl e1, sum_const, nsmul_eq_mul, mul_one] at this
    simpa only [sq_sqrt (pow_nonneg q0.le _), sq_sqrt (pow_nonneg qi0 _)] using this
  have SDlo : a * ∑ B ∈ D, q ^ cc M B ≤ ∑ B ∈ D, ((A σ M B).card : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun B hB => by rw [mul_comm]; exact (comp B hB).1
  have U0 : 0 ≤ U := sum_nonneg fun _ _ => pow_nonneg qi0 _
  set V := (∑ B ∈ D, ((A σ M B).card : ℝ)) / (a * D.card) with hV
  have aD : 0 < a * D.card := mul_pos a0 D0
  have Vup : V ≤ 1 + r * (E - 1) := by
    rw [hV, div_le_iff₀ aD]
    refine SDup.trans ((mul_le_mul_of_nonneg_left Uup a0.le).trans (le_of_eq (by ring)))
  have Vlo : 1 ≤ V * (1 + r * (E - 1)) := by
    rw [hV, div_mul_eq_mul_div, le_div_iff₀ aD, one_mul]
    refine le_of_mul_le_mul_right ?_ D0
    calc a * D.card * D.card = a * (D.card : ℝ) ^ 2 := by ring
      _ ≤ a * ((∑ B ∈ D, q ^ cc M B) * U) := mul_le_mul_of_nonneg_left cs a0.le
      _ = (a * ∑ B ∈ D, q ^ cc M B) * U := by ring
      _ ≤ (∑ B ∈ D, ((A σ M B).card : ℝ)) * (D.card * (1 + r * (E - 1))) :=
          mul_le_mul SDlo Uup U0 (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = _ := by ring
  have V0 : 0 < V := by
    by_contra h
    have : V * (1 + r * (E - 1)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by linarith)
    linarith
  refine ⟨V, V0, Vup, Vlo, ?_⟩
  have X : ((Al.filter fun a => con M a).card : ℝ) = H.card * a / C.card := by
    rw [sHR, mul_div_cancel_left₀ _ C0.ne']
  rw [X, hV, sDR, cardH, hr]
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero C0.ne' aD.ne')]
  ring

/-! ## Asymptotics -/

lemma gg_bounds (hn : 2 ≤ n) : (1 - 1 / ((2 * n : ℕ) - 1 : ℝ)) ^ n ≤ Seq.gg (2 * n) 0 ∧
    Seq.gg (2 * n) 0 ≤ (1 - 1 / ((2 * n : ℕ) : ℝ)) ^ n := by
  unfold Seq.gg
  rw [show 2 * n / 2 = n by omega, Nat.sub_zero]
  have N4 : (4:ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (by omega : 4 ≤ 2 * n)
  set x : ℝ := ((2 * n : ℕ) : ℝ) with hx
  have cj : (((2 * n - 1 : ℕ)) : ℝ) = x - 1 := by rw [hx, Nat.cast_sub (by omega), Nat.cast_one]
  have key : ∀ k ∈ range n, 1 - 1 / (x - 1) ≤ Seq.ww (2 * n - 1) k ∧ Seq.ww (2 * n - 1) k ≤ 1 - 1 / x := by
    intro k hk
    have hk := mem_range.1 hk
    unfold Seq.ww
    have k1 : ((2 * k : ℕ) : ℝ) ≤ x - 1 := by
      rw [← cj]; exact_mod_cast (by omega : 2 * k ≤ 2 * n - 1)
    rw [cj]
    have d0 : 0 ≤ ((2 * k : ℕ) : ℝ) / (x - 1) := div_nonneg (Nat.cast_nonneg _) (by linarith)
    have d1 : ((2 * k : ℕ) : ℝ) / (x - 1) ≤ 1 := (div_le_one (by linarith)).2 k1
    rw [inv_eq_one_div]
    constructor
    · have := one_div_le_one_div_of_le (show 0 < x - 1 by linarith)
        (show x - 1 ≤ x - 1 + ((2 * k : ℕ) : ℝ) / (x - 1) by linarith)
      linarith
    · have := one_div_le_one_div_of_le (show 0 < x - 1 + ((2 * k : ℕ) : ℝ) / (x - 1) by linarith)
        (show x - 1 + ((2 * k : ℕ) : ℝ) / (x - 1) ≤ x by linarith)
      linarith
  have p0 : 0 ≤ 1 - 1 / (x - 1) := by
    have : 1 / (x - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  constructor
  · calc _ = ∏ _k ∈ range n, (1 - 1 / (x - 1)) := by rw [prod_const, card_range]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => p0) fun k hk => (key k hk).1
  · calc _ ≤ ∏ _k ∈ range n, (1 - 1 / x) :=
          prod_le_prod₀ (fun k hk => p0.trans (key k hk).1) fun k hk => (key k hk).2
      _ = _ := by rw [prod_const, card_range]

lemma tendsto_gg : Tendsto (fun n : ℕ => Seq.gg (2 * n) 0) atTop (𝓝 (exp (-(1 / 2)))) := by
  have up : Tendsto (fun n : ℕ => (1 - 1 / ((2 * n : ℕ) : ℝ)) ^ n) atTop (𝓝 (exp (-(1 / 2)))) := by
    refine (Real.tendsto_one_add_div_pow_exp (-(1 / 2))).congr fun n => ?_
    congr 1
    push_cast; ring
  have lo : Tendsto (fun n : ℕ => exp (-((n:ℝ) / (2 * n - 2)))) atTop (𝓝 (exp (-(1 / 2)))) := by
    refine (Real.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
    have h1 : Tendsto (fun n : ℕ => 1 / (2 - 2 * (1 / (n:ℝ)))) atTop (𝓝 (1 / (2 - 2 * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat))
        (by norm_num)
    rw [show (1:ℝ) / (2 - 2 * 0) = 1 / 2 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have n0 : (n:ℝ) ≠ 0 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      positivity
    have n1 : (2:ℝ) * n - 2 ≠ 0 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      intro h; linarith
    have n2 : (2:ℝ) - 2 * (1 / n) = (2 * n - 2) / n := by field_simp
    rw [n2, one_div_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    refine le_trans ?_ (gg_bounds hn).1
    have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have e : ((2 * n : ℕ) - 1 : ℝ) = 2 * n - 1 := by push_cast; ring
    rw [e]
    have y0 : (0:ℝ) < 1 - 1 / (2 * n - 1) := by
      have : 1 / (2 * (n:ℝ) - 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      linarith
    have l := one_sub_inv_le_log_of_pos y0
    have e2 : 1 - (1 - 1 / (2 * (n:ℝ) - 1))⁻¹ = -(1 / (2 * n - 2)) := by
      have a : (2 * (n:ℝ) - 1) ≠ 0 := by intro h; linarith
      have b : (2 * (n:ℝ) - 2) ≠ 0 := by intro h; linarith
      have c : 1 - 1 / (2 * (n:ℝ) - 1) = (2 * n - 2) / (2 * n - 1) := by field_simp; ring
      have d : 1 / (2 * (n:ℝ) - 2) * (2 * n - 2) = 1 := one_div_mul_cancel b
      have e3 : (2 * (n:ℝ) - 1) / (2 * n - 2) = 1 + 1 / (2 * n - 2) := by
        linear_combination d
      rw [c, inv_div, e3]
      ring
    rw [e2] at l
    have := exp_le_exp.2 (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n))
    rw [exp_nat_mul (log _), exp_log y0] at this
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    ring
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (gg_bounds hn).2

set_option maxHeartbeats 2000000 in
/-- **Lemma 6.** -/
theorem lemma6 : ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin (2 * n))), IsSchedule σ →
    (m : ℝ) * Real.log (2 * n) ^ 2 ≤ 2 * n → ∀ i,
    |(((Seq.nxt σ).filter fun a => con (σ i) a).card : ℝ) - p0 n * (Seq.nxt σ).card| ≤
      ε * (p0 n * (Seq.nxt σ).card) := by
  intro ε ε0
  -- the sequences
  set L : ℕ → ℝ := fun n => log ((2 * n : ℕ) : ℝ) with hL
  set x : ℕ → ℝ := fun n => Seq.xx (2 * n) 1 with hx
  set g : ℕ → ℝ := fun n => Seq.gg (2 * n) 0 with hg
  set E : ℕ → ℝ := fun n => exp (8 / L n ^ 2 * (1 + log n)) with hE
  set rlo : ℕ → ℝ := fun n => (g n * (1 + x n))⁻¹ with hrlo
  set rhi : ℕ → ℝ := fun n => (g n * (1 - x n))⁻¹ with hrhi
  set δ : ℕ → ℝ := fun n => rhi n * (E n - 1) with hδ
  have tN : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  have tL : Tendsto L atTop atTop := tendsto_log_atTop.comp tN
  have tx : Tendsto x atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => 80000 / ((2 * n : ℕ) : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tN)
    refine this.congr fun n => ?_
    simp only [hx, Seq.xx]; push_cast; ring
  have tg : Tendsto g atTop (𝓝 (exp (-(1 / 2)))) := tendsto_gg
  have tE : Tendsto E atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 16 / L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tL
    have h2 : Tendsto (fun n => 8 / L n ^ 2 * (1 + log n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
        have : 0 ≤ 8 / L n ^ 2 := by positivity
        positivity
      · filter_upwards [eventually_ge_atTop 1, tL.eventually_ge_atTop 1] with n hn hL1
        have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have h1 : log (n:ℝ) ≤ L n := log_le_log n0 (by exact_mod_cast (by omega : n ≤ 2 * n))
        have h2 : 1 + log (n:ℝ) ≤ 2 * L n := by linarith
        refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
        have : L n ≠ 0 := by positivity
        field_simp
        ring
    have := (Real.continuous_exp.tendsto _).comp h2
    rwa [exp_zero] at this
  have e12 : exp (-(1 / 2 : ℝ)) ≠ 0 := (exp_pos _).ne'
  have trlo : Tendsto rlo atTop (𝓝 (exp (-(1 / 2)))⁻¹) := by
    have h := (tg.mul (tx.const_add 1)).inv₀ (by rw [add_zero, mul_one]; exact e12)
    rwa [add_zero, mul_one] at h
  have trhi : Tendsto rhi atTop (𝓝 (exp (-(1 / 2)))⁻¹) := by
    have h := (tg.mul (tx.const_sub 1)).inv₀ (by rw [sub_zero, mul_one]; exact e12)
    rwa [sub_zero, mul_one] at h
  have tδ : Tendsto δ atTop (𝓝 0) := by
    have := trhi.mul (tE.sub_const 1)
    rwa [sub_self, mul_zero] at this
  have tpp : Tendsto (fun n => pp n / p0 n) atTop (𝓝 (exp (-(1 / 2)))) := by
    have c0 : 0 < c := by
      unfold c
      have : (0:ℝ) < √(π / 2) := sqrt_pos.2 (by positivity)
      positivity
    have h := tendsto_pp.div_const c
    have e : √(π / 2) / c = exp (-(1 / 2)) := by
      have : (0:ℝ) < √(π / 2) := sqrt_pos.2 (by positivity)
      rw [c, exp_neg]
      field_simp
    rw [e] at h
    refine h.congr fun n => ?_
    unfold p0
    rw [div_div_eq_mul_div]
  have tlo : Tendsto (fun n => pp n / p0 n * rlo n / (1 + δ n)) atTop (𝓝 1) := by
    have h := (tpp.mul trlo).div (tδ.const_add 1) (by norm_num)
    rwa [add_zero, div_one, mul_inv_cancel₀ e12] at h
  have thi : Tendsto (fun n => pp n / p0 n * rhi n * (1 + δ n)) atTop (𝓝 1) := by
    have h := (tpp.mul trhi).mul (tδ.const_add 1)
    rwa [add_zero, mul_one, mul_inv_cancel₀ e12] at h
  have ev : ∀ᶠ n : ℕ in atTop, 500000 ≤ n ∧ 4 ≤ L n ∧ x n ≤ 1 / 2 ∧ 1 - ε ≤ pp n / p0 n * rlo n / (1 + δ n) ∧
      pp n / p0 n * rhi n * (1 + δ n) ≤ 1 + ε := by
    refine (eventually_ge_atTop _).and ((tL.eventually_ge_atTop _).and ?_)
    refine (tx.eventually (ge_mem_nhds (by norm_num))).and ?_
    exact (tlo.eventually (le_mem_nhds (by linarith))).and (thi.eventually (ge_mem_nhds (by linarith)))
  obtain ⟨n₀, h0⟩ := eventually_atTop.1 ev
  refine ⟨n₀, fun n hn m σ hσ hm i => ?_⟩
  obtain ⟨n5, L4, x12, lo, hi⟩ := h0 n hn
  have N0 : (0:ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hLn : L n = log (2 * (n:ℝ)) := by simp only [hL]; push_cast; ring_nf
  have hm' : (m:ℝ) * L n ^ 2 ≤ ((2 * n : ℕ) : ℝ) := by
    rw [hLn]; push_cast; exact hm
  have m16 : 16 * m ≤ 2 * n := by
    have h1 : (16:ℝ) ≤ L n ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)
    have : ((16 * m : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      push_cast at hm' h2 ⊢; linarith
    exact_mod_cast this
  -- the matchings disjoint from `σ i`
  have x0 : 0 ≤ x n := by simp only [hx, Seq.xx]; positivity
  have M1 : IsSchedule (fun _ : Fin 1 => σ i) := ⟨fun _ => hσ.1 i, fun a b h => absurd (Subsingleton.elim a b) h⟩
  have nc := Seq.nxt_card (N := 2 * n) (n := n) (l := 1) rfl (by omega) (by omega) (by change x n ≤ 1; linarith) 1 le_rfl _ M1
  have zz1 : Seq.zz (2 * n) 1 = (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card * g n := by
    unfold Seq.zz
    rw [prod_range_one]
    have : Seq.nxt (N := 2 * n) (m := 0) Fin.elim0 = Om (∅ : Finset (Fin (2 * n) × Fin (2 * n))) := by
      ext a
      rw [Seq.mem_nxt, mem_Om]
      exact ⟨fun h => ⟨h.1, fun e he => absurd he (notMem_empty e)⟩, fun h => ⟨h.1, fun k => k.elim0⟩⟩
    rw [this]
  rw [zz1, pow_one, pow_one] at nc
  change (_ * g n * (1 - x n) ≤ _ ∧ _ ≤ _ * g n * (1 + x n)) at nc
  set Ω : ℝ := ((Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card : ℝ) with hΩ
  set D : ℝ := ((Seq.nxt (fun _ : Fin 1 => σ i)).card : ℝ) with hD
  have Ω0 : 0 < Ω := by
    rw [hΩ, card_Om_empty]
    exact prod_pos fun _ _ => by positivity
  have g0 : 0 < g n := Seq.gg_pos (by omega)
  have D0 : 0 < D := lt_of_lt_of_le (mul_pos (mul_pos Ω0 g0) (by linarith)) nc.1
  have Dne : (Seq.nxt (fun _ : Fin 1 => σ i)).Nonempty := card_pos.1 (Nat.cast_pos.1 D0)
  set r := Ω / D with hr
  have r0 : 0 ≤ r := div_nonneg Ω0.le D0.le
  have rl : rlo n ≤ r := by
    simp only [hrlo]
    rw [hr, inv_eq_one_div, div_le_div_iff₀ (mul_pos g0 (by linarith)) D0, one_mul, ← mul_assoc]
    exact nc.2
  have rh : r ≤ rhi n := by
    simp only [hrhi]
    rw [hr, inv_eq_one_div, div_le_div_iff₀ D0 (mul_pos g0 (by linarith)), one_mul, ← mul_assoc]
    exact nc.1
  have prodE : ∏ k ∈ range n, (1 + (((1 - 4 * (m:ℝ) / (2 * n : ℕ))⁻¹ - 1) / (2 * k + 1))) ≤ E n := by
    set q := 1 - 4 * (m:ℝ) / (2 * n : ℕ) with hq
    have mN : 4 * (m:ℝ) / (2 * n : ℕ) ≤ 1 / 4 := by
      rw [div_le_iff₀ N0]
      have : (16 * m : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast m16
      linarith
    have mN0 : 0 ≤ 4 * (m:ℝ) / (2 * n : ℕ) := by positivity
    have q0 : 0 < q := by linarith
    have qi : q⁻¹ - 1 ≤ 8 / L n ^ 2 := by
      have h1 : q⁻¹ - 1 ≤ 2 * (4 * (m:ℝ) / (2 * n : ℕ)) := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ q0, hq]
        nlinarith
      have L0 : 0 < L n ^ 2 := by positivity
      refine h1.trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ N0 L0]
      nlinarith
    have qi0 : 0 ≤ q⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ q0).2 (by linarith))
    have harm : ∑ k ∈ range n, (1:ℝ) / (2 * k + 1) ≤ 1 + log n := by
      refine le_trans ?_ (harmonic_le_one_add_log n)
      rw [harmonic]
      push_cast
      refine sum_le_sum fun k _ => ?_
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    calc _ ≤ ∏ k ∈ range n, exp ((q⁻¹ - 1) * (1 / (2 * k + 1))) := by
          refine prod_le_prod₀ (fun k _ => ?_) fun k _ => ?_
          · have : 0 ≤ (q⁻¹ - 1) / (2 * (k:ℝ) + 1) := div_nonneg qi0 (by positivity)
            linarith
          · rw [mul_one_div, add_comm]
            exact add_one_le_exp _
      _ = exp ((q⁻¹ - 1) * ∑ k ∈ range n, (1:ℝ) / (2 * k + 1)) := by rw [← exp_sum, mul_sum]
      _ ≤ E n := by
          simp only [hE]
          rw [exp_le_exp]
          exact mul_le_mul qi harm (sum_nonneg fun _ _ => by positivity) (by positivity)
  have E1 : 1 ≤ E n := by
    simp only [hE]
    refine one_le_exp (mul_nonneg (by positivity) ?_)
    have : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  obtain ⟨V, V0, V1, V2, eq⟩ := lemma6_finite hσ i m16 (by omega) (E n) prodE r Dne (by
    rw [← hΩ, ← hD, hr, div_mul_cancel₀ _ D0.ne'])
  have dl : r * (E n - 1) ≤ δ n := mul_le_mul_of_nonneg_right rh (by linarith)
  have d0 : 0 ≤ r * (E n - 1) := mul_nonneg r0 (by linarith)
  have Vup : V ≤ 1 + δ n := V1.trans (by linarith)
  have Vlo : 1 ≤ V * (1 + δ n) := V2.trans (mul_le_mul_of_nonneg_left (by linarith) V0.le)
  have p00 : 0 < p0 n := by
    unfold p0 c
    have : (0:ℝ) < √(π / 2) := sqrt_pos.2 (by positivity)
    have : (0:ℝ) < √((2 * n : ℕ) : ℝ) := sqrt_pos.2 N0
    positivity
  have pp0 : 0 ≤ pp n := by unfold pp; positivity
  have d1 : 0 < 1 + δ n := by linarith
  set X : ℝ := (((Seq.nxt σ).filter fun a => con (σ i) a).card : ℝ) with hX
  set Y : ℝ := ((Seq.nxt σ).card : ℝ) with hY
  have Y0 : 0 ≤ Y := Nat.cast_nonneg _
  have X0 : 0 ≤ X := Nat.cast_nonneg _
  have key : X = pp n * r / V * Y := by
    rw [div_mul_eq_mul_div, eq_div_iff V0.ne']; exact eq
  have P0 : 0 ≤ pp n / p0 n := div_nonneg pp0 p00.le
  have low : (1 - ε) * p0 n ≤ pp n * r / V := by
    rw [le_div_iff₀ V0]
    have h1 : (1 - ε) * (1 + δ n) ≤ pp n / p0 n * r :=
      ((le_div_iff₀ d1).1 lo).trans (mul_le_mul_of_nonneg_left rl P0)
    have h2 : (1 - ε) * V ≤ pp n / p0 n * r := by
      rcases le_total (1 - ε) 0 with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg h V0.le).trans (mul_nonneg P0 r0)
      · exact (mul_le_mul_of_nonneg_left Vup h).trans h1
    have h3 := mul_le_mul_of_nonneg_right h2 p00.le
    have e : pp n / p0 n * r * p0 n = pp n * r := by have := p00.ne'; field_simp
    rw [e] at h3
    linarith
  have upp : pp n * r / V ≤ (1 + ε) * p0 n := by
    rw [div_le_iff₀ V0]
    have h1 : pp n / p0 n * r ≤ (1 + ε) * V := by
      have h2 : pp n / p0 n * r * (1 + δ n) ≤ 1 + ε :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rh P0) d1.le) hi
      have h3 := mul_le_mul_of_nonneg_left Vlo (mul_nonneg P0 r0)
      have h4 := mul_le_mul_of_nonneg_left h2 V0.le
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 p00.le
    have e : pp n / p0 n * r * p0 n = pp n * r := by have := p00.ne'; field_simp
    rw [e] at h3
    linarith
  rw [key, abs_le]
  have a := mul_le_mul_of_nonneg_right low Y0
  have b := mul_le_mul_of_nonneg_right upp Y0
  constructor <;> linarith

end
end CircularSchedules.Degrees
