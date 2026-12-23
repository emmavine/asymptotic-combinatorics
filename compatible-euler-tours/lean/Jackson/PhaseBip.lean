module

public import Jackson.BipRound

/-! # The two clearing phases in the bipartite setting -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- Edge-ends of the leftover graph on one side of a block. -/
noncomputable def mu (β : V → ℕ) (sd : V → Bool) (U : SimpleGraph V) (B : ℕ) (s : Bool) : ℕ := ∑ x ∈ univ.filter (fun x => β x = B ∧ sd x = s), dg U x

open Classical in
lemma dgU_step {β : V → ℕ} {Fm A : SimpleGraph V} {P J : V → V} (hP : Involutive P) (h1 : ∀ x, J x ≠ x → P x = J x)
    (h2 : ∀ x, (crossF β Fm A).Adj x (P x) → J x = P x) (h3 : ∀ x, J x ≠ x → (crossF β Fm A).Adj x (J x)) (x : V) :
    dg (crossF β Fm (remove A P)) x + (if J x ≠ x then 1 else 0) = dg (crossF β Fm A) x := by
  have hd : ∀ y, (crossF β Fm (remove A P)).Adj x y ↔ (crossF β Fm A).Adj x y ∧ y ≠ P x := fun y =>
    ⟨fun h => ⟨⟨h.1.1, h.2⟩, fun e => h.1.2.1 e.symm⟩, fun h => ⟨⟨h.1.1, fun e => h.2 e.symm, fun e => h.2 (by rw [← e, hP])⟩, h.1.2⟩⟩
  by_cases hx : J x = x
  · rw [if_neg (not_not.2 hx), add_zero]
    unfold dg; congr 1; ext y; rw [mem_filter, mem_filter, hd]
    refine and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, fun e => ?_⟩⟩
    rw [e] at h
    have := h2 x h
    rw [hx] at this; rw [← this] at h; exact h.ne rfl
  · rw [if_pos hx]
    have e : (univ.filter fun y => (crossF β Fm (remove A P)).Adj x y) = (univ.filter fun y => (crossF β Fm A).Adj x y).erase (P x) := by
      ext y; rw [mem_filter, mem_erase, mem_filter, hd]
      exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨c, a, b⟩ => ⟨a, b, c⟩⟩
    unfold dg; rw [e]
    exact card_erase_add_one (mem_filter.2 ⟨mem_univ _, by rw [h1 x hx]; exact h3 x hx⟩)

open Classical in
lemma mu_step {β : V → ℕ} {sd : V → Bool} {Fm A : SimpleGraph V} {P J : V → V} (hP : Involutive P) (h1 : ∀ x, J x ≠ x → P x = J x)
    (h2 : ∀ x, (crossF β Fm A).Adj x (P x) → J x = P x) (h3 : ∀ x, J x ≠ x → (crossF β Fm A).Adj x (J x)) (B : ℕ) (s : Bool) :
    mu β sd (crossF β Fm (remove A P)) B s + side β sd J B s = mu β sd (crossF β Fm A) B s := by
  have e : side β sd J B s = ∑ x ∈ univ.filter (fun x => β x = B ∧ sd x = s), if J x ≠ x then 1 else 0 := by
    rw [← card_filter, side, filter_filter]
  rw [e, mu, mu, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => dgU_step hP h1 h2 h3 x

open Classical in
lemma cdg_leF {β : V → ℕ} {Fm A : SimpleGraph V} (x : V) : cdg β A x ≤ dg (crossF β Fm A) x + dg Fm x := by
  refine (card_le_card fun y hy => ?_).trans (card_union_le (univ.filter fun y => (crossF β Fm A).Adj x y) (univ.filter fun y => Fm.Adj x y))
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
  by_cases h : Fm.Adj x y
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2, h⟩)

lemma crossF_le {β : V → ℕ} {Fm A : SimpleGraph V} (x : V) : dg (crossF β Fm A) x ≤ cdg β A x := by
  classical
  exact card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2.1, (mem_filter.1 hy).2.2.1⟩

lemma cleared_zero' {β : V → ℕ} {U : SimpleGraph V} {b q D₁ W : ℕ} (hU : ∀ x, dg U x ≤ D₁) (hE : ∀ x, ends β U (β x) ≤ W) :
    Cleared β U b q ((b + 3) * (q * D₁ + W)) 0 := fun x N _ hN => by
  rw [mul_zero, add_zero, pen]
  refine (sum_le_card_nsmul _ _ (q * D₁ + W) fun p _ => add_le_add (Nat.mul_le_mul_left _ (hU p)) (hE p)).trans ?_
  rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (by omega))

open Classical in
lemma ends_mu (β : V → ℕ) (sd : V → Bool) (U : SimpleGraph V) (B : ℕ) : ends β U B = mu β sd U B true + mu β sd U B false := by
  rw [ends, mu, mu, ← sum_filter_add_sum_filter_not (univ.filter fun z => β z = B) (fun z => sd z = true), filter_filter, filter_filter]
  congr 1

section
variable {sd : V → Bool} {β : V → ℕ} {k c κ : ℕ} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {s₀ d₀ : ρ → Fin k} {ring : ℕ → Bool → Finset (V × V)}
  {rep : ρ × Bool → Finset (V × V)} {Fm : SimpleGraph V} {dP : V → ℕ} {p₀ : ℕ} {Pot : ∀ B, ℕ → SimpleGraph (Pts β B) → Prop}

set_option maxHeartbeats 2000000 in
open Classical in
theorem phaseBip (v : V) (hk : 1 ≤ k) (hβ : ∀ x, β x < k) (hr : Ring (bip sd) β k c ring) (hR : Rep sd β k c κ s₀ d₀ ring rep Fm)
    (heq : ∀ B, (univ.filter fun x => β x = B ∧ sd x = true).card = (univ.filter fun x => β x = B ∧ sd x = false).card)
    {Pr : SimpleGraph V} {d T₁ T₂ m b sB rs D w l q n₁ I z cc cF : ℕ} (hsB : ∀ j, (univ.filter fun z => β z = j).card ≤ sB)
    (hn : ∀ B s, (univ.filter fun x => β x = B ∧ sd x = s).card ≤ n₁) (hn0 : 0 < n₁) (hD : 0 < D) (hFm : ∀ x, dg Fm x ≤ cF)
    (hrs : ∀ i s, i + 1 < k → rs ≤ (ring i s).card) (hrs' : ∀ l, rs ≤ (rep l).card)
    (hroom : 2 * (T₁ + T₂) + z * T₁ + q * T₂ + 2 * (c * (2 * (cc + κ * (z + q)) + 12)) + (b + 1) * sB < rs)
    (hw : ∀ x, dP x ≤ p₀ + w ∧ p₀ ≤ dP x + w) (hl : D + w ≤ l) (hl' : cc + κ * (z + q) + 4 ≤ l) (hT : T₁ + T₂ ≤ d)
    (hps : ∀ i < T₁ + T₂, ∀ B, PotStep (inside β B (bip sd)) b (Pot B) (d - i) l)
    (nI : 2 * ((b + 2) * n₁) ≤ I) (nz : 2 * I ≤ z * (2 * D) ^ 2) (ncc : 2 * (n₁ * D) + 2 * ((b + 2) * n₁) ≤ cc * (2 * D) ^ 2) (nq : q ≤ cc)
    (nT1 : (1 - 1 / ((2 * D : ℝ) ^ 2)) ^ T₁ * D ≤ 1) (nT2 : (b + 3) * (q * D + 4 * ((b + 2) * n₁)) < q * T₂)
    (hnum : 2 * Real.exp (-(((n₁ : ℝ) / (2 * D) ^ 2) ^ 2 / (8 * (n₁ * (D + 1) : ℕ)))) ≤ 1 / ((n₁ * (D + 1) * (2 * (D + 1)) : ℕ) + 1 : ℝ) ^ 2)
    (last : ∀ A, (∀ x y, A.Adj x y → ¬ Pr.Adj x y) → St (bip sd) β k ring dP p₀ Pot A (d - (T₁ + T₂)) (2 * (T₁ + T₂)) → (∀ x, cdg β A x ≤ b + 1 + cF) →
      Win (bip sd) b m (A ⊔ Pr))
    {A : SimpleGraph V} (hA : ∀ x y, A.Adj x y → ¬ Pr.Adj x y) (h : St (bip sd) β k ring dP p₀ Pot A d 0) (hu : ∀ x, cdg β A x ≤ D)
    (hS0 : ∀ l, spent A (rep l) ≤ 0)
    (hI0 : ∀ B < k, mu β sd (crossF β Fm A) B true ≤ mu β sd (crossF β Fm A) B false + I ∧ mu β sd (crossF β Fm A) B false ≤ mu β sd (crossF β Fm A) B true + I) :
    Win (bip sd) b (T₁ + T₂ + m) (A ⊔ Pr) := by
  set e₀ := (b + 2) * n₁ with he₀
  set Q' : ℕ := (2 * D) ^ 2 with hQ
  have Q1 : 1 ≤ Q' := Nat.one_le_pow _ _ (by omega)
  have Qr : ((Q' : ℕ) : ℝ) = (2 * D : ℝ) ^ 2 := by rw [hQ]; push_cast; ring
  have Q0 : (0:ℝ) < (Q' : ℝ) := by exact_mod_cast Q1
  have mu0 : ∀ B s, ∀ A' : SimpleGraph V, (∀ x, cdg β A' x ≤ D) → mu β sd (crossF β Fm A') B s ≤ n₁ * D := fun B s A' h' => by
    refine (sum_le_card_nsmul _ _ D fun x _ => (crossF_le x).trans (h' x)).trans ?_
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hn B s)
  set ϑ : ℝ := 1 - 1 / (2 * D : ℝ) ^ 2 with hϑ
  have ϑ0 : 0 ≤ ϑ := by
    rw [hϑ, ← Qr, sub_nonneg, div_le_one Q0]; exact_mod_cast Q1
  rw [Nat.add_assoc]
  -- first phase
  refine win_iter (fun i H => ∃ A, H = A ⊔ Pr ∧ (∀ x y, A.Adj x y → ¬ Pr.Adj x y) ∧ St (bip sd) β k ring dP p₀ Pot A (d - i) (2 * i) ∧
    (∀ x, cdg β A x ≤ D) ∧ (∀ l, spent A (rep l) ≤ z * i) ∧
    (∀ B < k, mu β sd (crossF β Fm A) B true ≤ mu β sd (crossF β Fm A) B false + I ∧ mu β sd (crossF β Fm A) B false ≤ mu β sd (crossF β Fm A) B true + I) ∧
    ∀ B < k, ∀ s, (mu β sd (crossF β Fm A) B s : ℝ) ≤ e₀ + ϑ ^ i * (n₁ * D)) T₁ (T₂ + m) ?_ ?_ _
    ⟨A, rfl, hA, h, hu, hS0, hI0, fun B _ s => by
      have h1 : (mu β sd (crossF β Fm A) B s : ℝ) ≤ n₁ * D := by exact_mod_cast mu0 B s A hu
      have h2 : (0:ℝ) ≤ e₀ := Nat.cast_nonneg _
      simp only [pow_zero, one_mul]; linarith⟩
  · rintro i hi H ⟨A, rfl, hA, h, hu, hS, hI, hm⟩ F Z iF bF hZ
    have hUA : ∀ x y, (crossF β Fm A).Adj x y → sd x ≠ sd y := fun x y hxy => h.le x y hxy.1
    obtain ⟨f, J, j1, j2, j3⟩ := nearBal hβ iF bF hUA hZ hD (fun x => (crossF_le x).trans (hu x)) hn hn0 (τ := (n₁ : ℝ) / (2 * D) ^ 2)
      (by rw [← Qr]; exact div_pos (by exact_mod_cast hn0) Q0) hnum
    have cl : ∀ B < k, ∀ s, Q' * side β sd J B s ≤ mu β sd (crossF β Fm A) B s + e₀ ∧ mu β sd (crossF β Fm A) B s ≤ Q' * side β sd J B s + e₀ := fun B hB s => by
      have h1 := j3 B hB s
      have h2 : (2 * D : ℝ) ^ 2 * ((n₁ : ℝ) / (2 * D) ^ 2) + (b + 1) * n₁ = e₀ := by
        rw [← Qr, he₀]; push_cast; field_simp; ring
      rw [h2, ← Qr] at h1
      have h1' : |(Q' : ℝ) * side β sd J B s - mu β sd (crossF β Fm A) B s| ≤ e₀ := h1
      obtain ⟨a1, a2⟩ := abs_le.1 h1'
      constructor
      · have : (Q' : ℝ) * side β sd J B s ≤ mu β sd (crossF β Fm A) B s + e₀ := by linarith
        exact_mod_cast this
      · have : (mu β sd (crossF β Fm A) B s : ℝ) ≤ Q' * side β sd J B s + e₀ := by linarith
        exact_mod_cast this
    obtain ⟨P, g1, g2, g3, g4, g5, g6⟩ := bipRound v hk hβ hr hR heq (S := z * i) (z := z) (c₁ := cc) h hS (by omega) hsB hrs hrs'
      (lt_of_le_of_lt (by
        have a1 : κ * z ≤ κ * (z + q) := Nat.mul_le_mul_left _ (by omega)
        have a2 : c * (2 * (cc + κ * z) + 12) ≤ c * (2 * (cc + κ * (z + q)) + 12) := Nat.mul_le_mul_left _ (by omega)
        omega) hroom)
      (lt_of_le_of_lt (by
        have a1 : κ * z ≤ κ * (z + q) := Nat.mul_le_mul_left _ (by omega)
        have a2 : c * (2 * (cc + κ * z) + 12) ≤ c * (2 * (cc + κ * (z + q)) + 12) := Nat.mul_le_mul_left _ (by omega)
        have a3 : z * i ≤ z * T₁ := Nat.mul_le_mul_left _ hi.le
        omega) hroom)
      hu hw hl (by have a1 : κ * z ≤ κ * (z + q) := Nat.mul_le_mul_left _ (by omega)
                   omega) (hps i (by omega)) hZ bF j1 j2 (fun B hB => by
        have c1 := cl B hB true; have c2 := cl B hB false; have c3 := hI B hB
        constructor
        · refine Nat.le_of_mul_le_mul_left (c := Q') ?_ Q1
          rw [mul_add, mul_comm Q' z]; omega
        · refine Nat.le_of_mul_le_mul_left (c := Q') ?_ Q1
          rw [mul_add, mul_comm Q' z]; omega) (fun B => by
        rw [cov_sides β sd (fun x => (bF x).ne') j1 B]
        by_cases hB : B < k
        · have c1 := cl B hB true; have c2 := cl B hB false
          have c3 := mu0 B true A hu; have c4 := mu0 B false A hu
          refine Nat.le_of_mul_le_mul_left (c := Q') ?_ Q1
          rw [mul_add, mul_comm Q' cc]; omega
        · have : ∀ s, side β sd J B s = 0 := fun s => card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx => hB (hx.1.1 ▸ hβ x))
          rw [this, this]; omega)
    have ms := mu_step (sd := sd) g1.inv g5 g6 (fun x hx => (j2 x hx).1)
    refine ⟨P, g1, fun x => ⟨Or.inl (g2 x).1, (g2 x).2⟩, remove A P, remove_sup g1.inv (fun x => (g2 x).1) hA, fun x y h => hA x y h.1, ?_,
      fun x => (cdg_mono (fun x y (h : (remove A P).Adj x y) => h.1) x).trans (hu x), fun l => by rw [mul_add, mul_one]; exact g4 l, fun B hB => ?_, fun B hB s => ?_⟩
    · rwa [show d - (i + 1) = d - i - 1 by omega, show 2 * (i + 1) = 2 * i + 2 by ring]
    · -- the imbalance does not grow
      have c1 := cl B hB true; have c2 := cl B hB false; have c3 := hI B hB
      have m1 := ms B true; have m2 := ms B false
      have m1' := congrArg (Q' * ·) m1; have m2' := congrArg (Q' * ·) m2
      simp only [mul_add] at m1' m2'
      obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂, Q' = Q₂ + 1 := ⟨Q' - 1, by omega⟩
      set x1 := mu β sd (crossF β Fm A) B true
      set x2 := mu β sd (crossF β Fm A) B false
      set y1 := mu β sd (crossF β Fm (remove A P)) B true
      set y2 := mu β sd (crossF β Fm (remove A P)) B false
      have e1 : Q' * x1 = Q₂ * x1 + x1 := by rw [hQ₂]; ring
      have e2 : Q' * x2 = Q₂ * x2 + x2 := by rw [hQ₂]; ring
      have e3 : Q' * I = Q₂ * I + I := by rw [hQ₂]; ring
      have i1 : Q₂ * x1 ≤ Q₂ * x2 + Q₂ * I := by rw [← mul_add]; exact Nat.mul_le_mul_left _ c3.1
      have i2 : Q₂ * x2 ≤ Q₂ * x1 + Q₂ * I := by rw [← mul_add]; exact Nat.mul_le_mul_left _ c3.2
      constructor
      · refine Nat.le_of_mul_le_mul_left (c := Q') ?_ Q1
        rw [mul_add]; omega
      · refine Nat.le_of_mul_le_mul_left (c := Q') ?_ Q1
        rw [mul_add]; omega
    · -- the mass decreases geometrically
      have c1 := (cl B hB s).2
      have m1 := ms B s
      have r1 : (mu β sd (crossF β Fm A) B s : ℝ) ≤ Q' * side β sd J B s + e₀ := by exact_mod_cast c1
      have r2 : (mu β sd (crossF β Fm (remove A P)) B s : ℝ) + side β sd J B s = mu β sd (crossF β Fm A) B s := by exact_mod_cast m1
      have r3 := hm B hB s
      set x1 : ℝ := (mu β sd (crossF β Fm A) B s : ℝ)
      set y1 : ℝ := (mu β sd (crossF β Fm (remove A P)) B s : ℝ)
      set n : ℝ := (side β sd J B s : ℝ)
      have r4 : (x1 - e₀) / Q' ≤ n := by rw [div_le_iff₀ Q0]; linarith
      have r5 : y1 ≤ e₀ + ϑ * (x1 - e₀) := by
        have : ϑ * (x1 - e₀) = (x1 - e₀) - (x1 - e₀) / Q' := by rw [hϑ, ← Qr]; ring
        rw [this]; linarith
      refine r5.trans ?_
      rw [pow_succ', mul_assoc]
      have := mul_le_mul_of_nonneg_left (show x1 - e₀ ≤ ϑ ^ i * (n₁ * D) by linarith) ϑ0
      linarith
  · -- second phase
    rintro H ⟨A, rfl, hA, h, hu, hS, -, hm⟩
    have hm2 : ∀ B < k, ∀ s, mu β sd (crossF β Fm A) B s ≤ 2 * e₀ := fun B hB s => by
      have h1 := hm B hB s
      have h2 : ϑ ^ T₁ * (n₁ * D) ≤ n₁ := by
        have := mul_le_mul_of_nonneg_left nT1 (show (0:ℝ) ≤ n₁ from Nat.cast_nonneg _)
        calc ϑ ^ T₁ * (n₁ * D) = n₁ * (ϑ ^ T₁ * D) := by ring
          _ ≤ n₁ * 1 := this
          _ = n₁ := mul_one _
      have h3 : (n₁ : ℝ) ≤ e₀ := by
        have : n₁ ≤ e₀ := by rw [he₀]; exact Nat.le_mul_of_pos_left _ (by omega)
        exact_mod_cast this
      have : (mu β sd (crossF β Fm A) B s : ℝ) ≤ 2 * e₀ := by linarith
      exact_mod_cast this
    refine win_iter (fun i H => ∃ A, H = A ⊔ Pr ∧ (∀ x y, A.Adj x y → ¬ Pr.Adj x y) ∧ St (bip sd) β k ring dP p₀ Pot A (d - (T₁ + i)) (2 * (T₁ + i)) ∧
      (∀ x, cdg β A x ≤ D) ∧ (∀ l, spent A (rep l) ≤ z * T₁ + q * i) ∧ Cleared β (crossF β Fm A) b q ((b + 3) * (q * D + 4 * e₀)) i) T₂ m ?_ ?_ _
      ⟨A, rfl, hA, h, hu, hS, cleared_zero' (fun x => (crossF_le x).trans (hu x)) fun x => by
        rw [ends_mu β sd]
        have := hm2 _ (hβ x) true; have := hm2 _ (hβ x) false; omega⟩
    · rintro i hi H ⟨A, rfl, hA, h, hu, hS, hcl⟩ F Z iF bF hZ
      have hUA : ∀ x y, (crossF β Fm A).Adj x y → (bip sd).Adj x y ∧ β x ≠ β y := fun x y hxy => ⟨h.le x y hxy.1, hxy.2.1.symm⟩
      obtain ⟨f, J, j1, j2, j3, j4⟩ := maxJ (isBoard_bip sd) β (crossF β Fm A) Z hUA q iF bF
      have cs := cov_sides β sd (fun x => (bF x).ne') j1
      obtain ⟨P, g1, g2, g3, g4, g5, g6⟩ := bipRound v hk hβ hr hR heq (S := z * T₁ + q * i) (z := q) (c₁ := q) h hS (by omega) hsB hrs hrs'
        (lt_of_le_of_lt (by
          have a1 : κ * q ≤ κ * (z + q) := Nat.mul_le_mul_left _ (by omega)
          have a2 : c * (2 * (q + κ * q) + 12) ≤ c * (2 * (cc + κ * (z + q)) + 12) := Nat.mul_le_mul_left _ (by omega)
          omega) hroom)
        (lt_of_le_of_lt (by
          have a1 : κ * q ≤ κ * (z + q) := Nat.mul_le_mul_left _ (by omega)
          have a2 : c * (2 * (q + κ * q) + 12) ≤ c * (2 * (cc + κ * (z + q)) + 12) := Nat.mul_le_mul_left _ (by omega)
          have a3 : q * i ≤ q * T₂ := Nat.mul_le_mul_left _ hi.le
          omega) hroom)
        hu hw hl (by have a1 : κ * q ≤ κ * (z + q) := Nat.mul_le_mul_left _ (by omega)
                     omega) (hps (T₁ + i) (by omega)) hZ bF j1 j2 (fun B _ => by
          have h1 := j3 B; rw [cs B] at h1; constructor <;> omega) j3
      have cx := fun (x : V) (N : Finset V) (hN : ∀ y ∈ N, (crossF β Fm (remove A P)).Adj x y) (hNc : b + 2 ≤ N.card) => clear_step (β := β) (U := crossF β Fm A) (U' := crossF β Fm (remove A P)) (q := q) hZ j1.finv
        (fun z hz => ((j1.supp z).1 (bF z).ne').resolve_left (not_not.2 hz)) (fun z hz => (j2 z hz).1) (fun x y hxy => ⟨⟨hxy.1.1, hxy.2⟩, fun e => by
          have hz : J x ≠ x := fun e' => hxy.2.1 (by rw [← e, e'])
          exact hxy.1.2.1 (by rw [g5 x hz, e])⟩) j4 hN hNc
      refine ⟨P, g1, fun x => ⟨Or.inl (g2 x).1, (g2 x).2⟩, remove A P, remove_sup g1.inv (fun x => (g2 x).1) hA, fun x y h => hA x y h.1, ?_,
        fun x => (cdg_mono (fun x y (h : (remove A P).Adj x y) => h.1) x).trans (hu x), fun l => by rw [mul_add, mul_one, ← add_assoc]; exact g4 l, fun x N hN hNc => ?_⟩
      · rwa [show d - (T₁ + (i + 1)) = d - (T₁ + i) - 1 by omega, show 2 * (T₁ + (i + 1)) = 2 * (T₁ + i) + 2 by ring]
      · have c1 := cx x N hN hNc.ge
        have c2 := hcl x N (fun y hy => ⟨(hN y hy).1.1, (hN y hy).2⟩) hNc
        rw [mul_add, mul_one]; omega
    · rintro H ⟨A, rfl, hA, h, -, -, hcl⟩
      refine last A hA h fun x => (cdg_leF (Fm := Fm) x).trans ?_
      have := cleared_end hcl nT2 x
      have := hFm x
      omega

end
end Jackson
