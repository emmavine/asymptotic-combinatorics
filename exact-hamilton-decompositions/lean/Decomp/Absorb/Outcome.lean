module

public import Decomp.Absorb.Draw

@[expose] public section

/-!
# Existence of a good outcome of the draw
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Filter Topology ArcMarginals Decomp.Color Decomp.Sector Realization Realization.Slicing Realization.Witness

noncomputable section

section Sizes

variable {V U E S κ : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ] {k n a m : ℕ} {lev : V ⊕ U → Fin (k + 1)} {G : OGraph V E}

/-- The real and the virtual places of a level. -/
lemma card_real (i : Fin (k + 1)) : Fintype.card (Lev lev i) = cV (fun x => lev (.inl x)) i + #{u : U | lev (.inr u) = i} := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter, cV]

lemma card_V_le (hm : ∀ i, Fintype.card (Lev lev i) = m) : Fintype.card V ≤ (k + 1) * m := by
  have h1 : ∑ i, cV (fun x => lev (.inl x : V ⊕ U)) i = Fintype.card V := by
    have := sum_levels_all (fun x : V => lev (.inl x : V ⊕ U)) fun _ => True
    simpa [cV] using this
  rw [← h1]
  refine (sum_le_card_nsmul _ _ m fun i _ => ?_).trans (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
  rw [← hm i, card_real]; omega

lemma card_E_le (hm : ∀ i, Fintype.card (Lev lev i) = m) (ho : ∀ x, #{e | G.tail e = x} = a) : Fintype.card E ≤ a * ((k + 1) * m) := by
  have h1 : Fintype.card E = ∑ x : V, #{e | G.tail e = x} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := G.tail) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  rw [h1, sum_congr rfl fun x _ => ho x, sum_const, card_univ, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (card_V_le hm)

end Sizes

section Parameters

variable {V U E S κ : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ] {k n a j R : ℕ} {lev : V ⊕ U → Fin (k + 1)} {G : OGraph V E} {tl hd : S → V} {sc : S → κ} {Y : κ → V ⊕ U → V ⊕ U → ℝ}
  {a₂ B D F β θ C₀ C₃ ε L₁ A' : ℝ} {nn : ℕ → ℕ}

/-- Consequences of the numerical conditions for the parameters of the problem. -/
structure Params (a₂ C₀ β : ℝ) (n k a p : ℕ) (u : ℕ) (α : ℝ) : Prop where
  p0 : 0 < p
  pp : p ≤ n ^ 2
  kn : k + 1 ≤ n
  un : u ≤ n
  ap : a ≤ p
  an : a ≤ n ^ 2
  α0 : 0 ≤ α
  low : C₀⁻¹ * (n : ℝ) ^ (-β) ≤ α
  room : (k + 2) * α ≤ 1 / 2
  dens : (n : ℝ) ^ (-a₂ / 1000) ≤ α

lemma Absorbable.params (h : Absorbable a₂ B D F β θ C₀ nn n k lev G a tl hd sc Y) (N : Big a₂ F β θ C₀ C₃ ε L₁ A' j R n) (hC : 1 ≤ C₀) (hθ : 0 ≤ θ) :
    Params a₂ C₀ β n k a (Fintype.card κ) (Fintype.card U) (a / Fintype.card κ) := by
  have n1 : 1 ≤ n := by have := N.five; omega
  have pos : ∀ x : ℝ, 0 < (n : ℝ) ^ x := Sector.rpow_pos n1
  have p0 : (0 : ℝ) < Fintype.card κ := (pos _).trans_le h.colours.1
  have low : C₀⁻¹ * (n : ℝ) ^ (-β) ≤ (a : ℝ) / Fintype.card κ := by rw [le_div_iff₀ p0]; exact h.density.1
  have up : (a : ℝ) / Fintype.card κ ≤ C₀ * (n : ℝ) ^ (-β) := by rw [div_le_iff₀ p0]; exact h.density.2
  have α0 : 0 ≤ (a : ℝ) / Fintype.card κ := by positivity
  have k2 : (k + 2 : ℝ) ≤ 2 * (C₀ * (n : ℝ) ^ θ) := by
    have h1 := h.levels
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    push_cast at h1; linarith
  have room : (k + 2 : ℝ) * (a / Fintype.card κ) ≤ 1 / 2 := by
    refine le_trans ?_ N.room
    calc (k + 2 : ℝ) * (a / Fintype.card κ) ≤ 2 * (C₀ * (n : ℝ) ^ θ) * (C₀ * (n : ℝ) ^ (-β)) := mul_le_mul k2 up α0 (by have := pos θ; positivity)
      _ = 2 * C₀ ^ 2 * ((n : ℝ) ^ θ * (n : ℝ) ^ (-β)) := by ring
      _ = _ := by rw [rpow_mul_rpow n1, sub_eq_add_neg]
  have α1 : (a : ℝ) / Fintype.card κ ≤ 1 := by
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have ap : a ≤ Fintype.card κ := by rw [div_le_one p0] at α1; exact_mod_cast α1
  have pp : Fintype.card κ ≤ n ^ 2 := by have := h.colours.2; exact_mod_cast this
  exact ⟨by exact_mod_cast p0, pp, by exact_mod_cast h.levels.trans N.poly, by exact_mod_cast h.virtual.trans N.poly, ap, ap.trans pp, α0, low, room,
    N.dense.trans low⟩

lemma Params.den_mem {p u : ℕ} {α : ℝ} (P : Params a₂ C₀ β n k a p u α) (N : Big a₂ F β θ C₀ C₃ ε L₁ A' j R n) (t : Idx k) :
    (n : ℝ) ^ (-a₂ / 1000) ≤ den k α t ∧ den k α t ≤ 1 := by
  have h0 := P.α0
  have k0 : (0 : ℝ) ≤ k * α := mul_nonneg (Nat.cast_nonneg _) h0
  have h1 := P.room
  have h2 := N.half
  have h3 := P.dens
  rcases t with ⟨⟨i, ν⟩, _⟩ | _
  · simp only [den, Decomp.Absorb.dens]
    split_ifs
    · constructor <;> linarith
    · constructor <;> linarith
  · simp only [den]; constructor <;> linarith

lemma dens_mem {p u : ℕ} {α : ℝ} (P : Params a₂ C₀ β n k a p u α) (ν : Name k) : 0 ≤ dens k α ν ∧ dens k α ν ≤ 1 := by
  have h0 := P.α0
  have k0 : (0 : ℝ) ≤ k * α := mul_nonneg (Nat.cast_nonneg _) h0
  have h1 := P.room
  unfold dens
  split_ifs <;> constructor <;> linarith

end Parameters

set_option maxHeartbeats 1600000 in
/-- **The draw.** For large `n` there is a good outcome. -/
theorem draw (a₂ B D F β θ C₀ L₁ : ℝ) (ha : 0 < a₂) (ha1 : a₂ ≤ 1 / 4) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) (hβ : 0 < β) (hβa : β < a₂ / 1000)
    (hθ : 0 ≤ θ) (hθβ : θ < β) (hC : 1 ≤ C₀) (hL₁ : 0 ≤ L₁) : ∃ Mx : ℝ, ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V U E S κ : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]
      [Fintype κ] [DecidableEq κ] (k : ℕ) (lev : V ⊕ U → Fin (k + 1)) (G : OGraph V E) (a : ℕ) (tl hd : S → V) (sc : S → κ)
      (Y : κ → V ⊕ U → V ⊕ U → ℝ) (m : ℕ), Absorbable a₂ B D F β θ C₀ nn n k lev G a tl hd sc Y → (∀ i, Fintype.card (Lev lev i) = m) →
        (n : ℝ) ^ Mx ≤ m → ∃ φ₀ lab, Drawn a₂ B D F (a₂ / 40) L₁ (a / Fintype.card κ) nn n m lev G Y φ₀ lab := by
  classical
  set j := Mask.radius a₂ B D with hj
  set A' : ℝ := L₁ + B + D + 20 with hA'
  have hε : 0 < a₂ / 40 := by linarith
  obtain ⟨R, C₃, Dc, hcol⟩ := colouringLemma β C₀ A' (F + bexp F j + 3) (a₂ / 40) hβ (by linarith) (by linarith) (by unfold bexp; positivity) hε (by linarith)
  obtain ⟨ρ, hρ, n₁, hcol⟩ := hcol a₂ ha
  have b0 : 0 ≤ bexp F j := by unfold bexp; positivity
  have r0 : 0 ≤ rexp R := by unfold rexp; positivity
  obtain ⟨e, ρJ, he, hρJ, hres⟩ := Mask.restriction_family a₂ B D F A' (rexp R) ρ 5 (rexp R + bexp F j) (a₂ / 40 / 2) 1 ha ha1 hB hD hF (by linarith) r0 hρ
    (by norm_num) (by linarith) (by norm_num)
  refine ⟨3 * rexp R + 2 * (L₁ + 1) + 10 + 1, fun nn => ?_⟩
  obtain ⟨n₂, hres⟩ := hres nn
  obtain ⟨n₃, hcnt⟩ := count_events e (rexp R) (L₁ + 1) 10 hρJ
  obtain ⟨n₄, hbig⟩ := eventually_atTop.1 ((ev_big (F := F) (C₃ := C₃) (L₁ := L₁) ha ha1 hβ hβa hθβ hC hε (show 1 ≤ A' by linarith) j R).and (eventually_ge_atTop (nn 0)))
  refine ⟨max n₁ (max n₂ (max n₃ n₄)), fun n hn V U E S κ _ _ _ _ _ _ _ _ _ _ k lev G a tl hd sc Y m h hm hmx => ?_⟩
  have g1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have g2 : n₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have g3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨N, hnn⟩ := hbig n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have P := h.params N hC hθ
  set p := Fintype.card κ with hp
  set α : ℝ := a / p with hα
  have hκ : Nonempty κ := Fintype.card_pos_iff.1 P.p0
  have n5 := N.five
  have n1 : 1 ≤ n := by omega
  have r5 : (5 : ℝ) ≤ n := by exact_mod_cast n5
  have pos : ∀ x : ℝ, 0 < (n : ℝ) ^ x := Sector.rpow_pos n1
  have hG : G.DegLE a := fun x => ⟨(h.out x).le, (h.inn x).le⟩
  have hG' : (liftG U G).DegLE a := lift_deg hG
  have α2 : (k + 2) * α < 1 := lt_of_le_of_lt P.room (by norm_num)
  have α2' : 2 * α < 1 := by
    have := P.room; have := P.α0; have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) P.α0; linarith
  have q0 : ∀ l b, 0 ≤ lawQ κ α lev l b := lawQ_nonneg P.α0 α2
  have q1 : ∀ l, ∑ b, lawQ κ α lev l b = 1 := lawQ_sum
  have H := hcol n g1 (V ⊕ U) E κ (Name k) (liftG U G) a (lawQ κ α lev) q0 q1 hG' h.colours.1 h.colours.2 h.density.2
  set Pr := space R E (lawQ κ α lev) q0 q1 with hPr
  have rR : (readBd a R : ℝ) ≤ (n : ℝ) ^ rexp R := pow_le_rpow n1 (readBd_le n5 N.rounds P.an) (by unfold rexp; push_cast; linarith)
  have rA : (arcBd a R : ℝ) ≤ (n : ℝ) ^ (3 * R + 4 : ℝ) := pow_le_rpow n1 (arcBd_le n5 N.rounds P.an) (by push_cast; linarith)
  have rA' : (arcBd a R : ℝ) ≤ (n : ℝ) ^ rexp R := rA.trans (rpow_mono n1 (by unfold rexp; linarith))
  -- the balls
  set b := degN F n ^ j with hb
  have ball_b : ∀ c i z, #(ball (stepBlk lev (Y c) i) j z) ≤ b := fun c i z => (h.sector c i).ball_le n1 j z
  have rb : (b : ℝ) ≤ (n : ℝ) ^ bexp F j := degN_pow_le hF (by omega) j
  have a2 : ((2 * a : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := pow_le_rpow n1 (r := 3) (by nlinarith [P.an]) (by norm_num)
  -- the tests
  have T1 : ((b * (2 * a) * arcBd a R : ℕ) : ℝ) ≤ (n : ℝ) ^ (rexp R + bexp F j) := by
    push_cast at a2 ⊢
    calc (b : ℝ) * (2 * a) * arcBd a R ≤ (n : ℝ) ^ bexp F j * (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (3 * R + 4 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (bexp F j + 3 + (3 * R + 4)) := by rw [rpow_mul_rpow n1, rpow_mul_rpow n1]
      _ ≤ _ := rpow_mono n1 (by unfold rexp; linarith)
  have T2 : ((b * (2 * a) : ℕ) : ℝ) ≤ (n : ℝ) ^ (F + bexp F j + 3) := by
    push_cast at a2 ⊢
    calc (b : ℝ) * (2 * a) ≤ (n : ℝ) ^ bexp F j * (n : ℝ) ^ (3 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (bexp F j + 3) := rpow_mul_rpow n1 _ _
      _ ≤ _ := rpow_mono n1 (by linarith)
  have T3 : Real.exp (-(n : ℝ) ^ (a₂ / 40)) ≤ 1 / 2 := by
    have := N.exp; rw [neg_zero, Real.rpow_zero] at this; linarith
  have pk : ((p * (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := pow_le_rpow n1 (r := 3) (by
    calc p * (k + 1) ≤ n ^ 2 * n := Nat.mul_le_mul P.pp P.kn
      _ = n ^ 3 := by ring) (by norm_num)
  have T4 : ((arcBd a R * (2 * (p * ((k + 1) * b))) : ℕ) : ℝ) * Real.exp (-(n : ℝ) ^ (a₂ / 40)) ≤ Real.exp (-(n : ℝ) ^ (a₂ / 40 / 2)) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) N.risk
    have e1 : ((arcBd a R * (2 * (p * ((k + 1) * b))) : ℕ) : ℝ) = arcBd a R * 2 * ((p * (k + 1) : ℕ) : ℝ) * b := by push_cast; ring
    have two : (2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    rw [e1, one_mul]
    calc (arcBd a R : ℝ) * 2 * ((p * (k + 1) : ℕ) : ℝ) * b ≤ (n : ℝ) ^ (3 * R + 4 : ℝ) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ bexp F j := by
          gcongr
      _ = (n : ℝ) ^ (3 * R + 4 + 1 + 3 + bexp F j) := by rw [rpow_mul_rpow n1, rpow_mul_rpow n1, rpow_mul_rpow n1]
      _ ≤ _ := rpow_mono n1 (by unfold rexp; linarith)
  have TT := ballTests_poly (j := j) (q0 := q0) (q1 := q1) H hG h.two ball_b T1 T2 T3 T4
  -- the restrictions
  have NM : MaskNum a₂ F A' A' (F + bexp F j + 3) C₃ (rexp R) nn n a R (Fintype.card κ) := by
    refine ⟨by omega, hnn, le_rfl, by linarith, ?_, by have := N.mean; linarith, rR⟩
    refine le_trans (add_le_add ?_ le_rfl) N.pair
    have p0 : (0 : ℝ) < p := by exact_mod_cast P.p0
    calc C₃ / p ≤ |C₃| / (n : ℝ) ^ (1 / 2 : ℝ) := by
          refine (div_le_div_of_nonneg_right (le_abs_self _) p0.le).trans ?_
          exact div_le_div_of_nonneg_left (abs_nonneg _) (pos _) h.colours.1
      _ = _ := by rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  have cK : (Fintype.card (κ × Idx k) : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) := pow_le_rpow n1 (r := 5) (by
    rw [Fintype.card_prod]
    have h1 := card_idx k
    have h2 : (k + 1) * (2 * (k + 1) + 1) + 1 ≤ n ^ 3 := by
      calc (k + 1) * (2 * (k + 1) + 1) + 1 ≤ n * (2 * n + 1) + 1 := by gcongr <;> exact P.kn
        _ ≤ n ^ 3 := by
          have h3 : 5 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ n5
          nlinarith
    calc Fintype.card κ * Fintype.card (Idx k) ≤ n ^ 2 * n ^ 3 := Nat.mul_le_mul P.pp (h1.trans h2)
      _ = n ^ 5 := by ring) (by norm_num)
  obtain ⟨J, hJ, hpass, hfin⟩ := hres n g2 Pr (κ × Idx k) cK (fun t => Lev lev (lvl t.2)) (fun t => Lev lev (lvl t.2 + 1)) (fun t => stepBlk lev (Y t.1) (lvl t.2))
    (fun t => h.sector t.1 (lvl t.2)) (fun t => den k α t.2) (fun t => den k α t.2) (fun t => ⟨(P.den_mem N t.2).1, le_rfl, (P.den_mem N t.2).2⟩)
    (fun t => actOf (liftG U G) t.1 (ev lev t.2) (pl lev (lvl t.2))) (fun t z => reading (liftG U G) R t.1 (pl lev (lvl t.2) z))
    (fun t => maskData_of H hG' (h.sector t.1 (lvl t.2)) (pl lev (lvl t.2)) (pl_inj h.two _) t.1 (ev lev t.2)
      ((pos _).le.trans (P.den_mem N t.2).1) (P.den_mem N t.2).2 (fun z => nominal_ev h.two h.out h.inn rfl α2' t.1 t.2 z) NM)
    (ballTests lev Y j G (lawQ κ α lev) q0 q1 R ⌈(n : ℝ) ^ (a₂ / 40)⌉₊) TT
  -- the counts
  have m0 : (0 : ℝ) < m := (pos _).trans_le hmx
  have cV' : (Fintype.card V : ℝ) ≤ m * (n : ℝ) ^ rexp R := by
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ rexp R := pow_le_rpow n1 (r := 1) (by simpa using P.kn) (by unfold rexp; push_cast; linarith [Nat.cast_nonneg (α := ℝ) R])
    calc (Fintype.card V : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * m := by exact_mod_cast card_V_le hm
      _ ≤ (n : ℝ) ^ rexp R * m := by gcongr
      _ = _ := mul_comm _ _
  have cE3 : (Fintype.card E : ℝ) ≤ m * (n : ℝ) ^ (3 : ℝ) := by
    have h1 : ((a * (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := pow_le_rpow n1 (r := 3) (by
      calc a * (k + 1) ≤ n ^ 2 * n := Nat.mul_le_mul P.an P.kn
        _ = n ^ 3 := by ring) (by norm_num)
    calc (Fintype.card E : ℝ) ≤ ((a * (k + 1) : ℕ) : ℝ) * m := by
          rw [← Nat.cast_mul, mul_assoc]; exact_mod_cast card_E_le hm h.out
      _ ≤ (n : ℝ) ^ (3 : ℝ) * m := by gcongr
      _ = _ := mul_comm _ _
  have cE' : (Fintype.card E : ℝ) ≤ m * (n : ℝ) ^ rexp R :=
    cE3.trans (mul_le_mul_of_nonneg_left (rpow_mono n1 (by unfold rexp; linarith [Nat.cast_nonneg (α := ℝ) R])) m0.le)
  have big : (n : ℝ) ^ (3 * rexp R + 2 * (L₁ + 1) + 10 + 1) ≤ m := hmx
  set δ : ℝ := m * (n : ℝ) ^ (-(L₁ + 1)) with hδ
  have F1 : ∀ c i ν, finalProb J (fun ω => δ < |(#{x : V | lev (.inl x) = i ∧ Active (liftG U G) c (inBox lev ν) (.inl x) ω} : ℝ) -
      ∑ x : V, Pr.prob (fun ω => lev (.inl x) = i ∧ Active (liftG U G) c (inBox lev ν) (.inl x) ω)|) ≤ (n : ℝ) ^ (-10 : ℝ) := fun c i ν => by
    convert hcnt n g3 Pr J hJ V (fun x ω => lev (.inl x) = i ∧ Active (liftG U G) c (inBox lev ν) (.inl x) ω) (fun x => reading (liftG U G) R c (.inl x)) m
      (fun x => dependsOn_and (active_reads c (inBox lev ν) (.inl x)) _) (poly_reading hG' rR c _ Sum.inl_injective) cV' big
  have F2 : finalProb J (fun ω => δ < |(#{e | colour (liftG U G) (props ω) e = none} : ℝ) - ∑ e, Pr.prob (fun ω => colour (liftG U G) (props ω) e = none)|) ≤
      (n : ℝ) ^ (-10 : ℝ) := by
    convert hcnt n g3 Pr J hJ E (fun e ω => colour (liftG U G) (props ω) e = none) (fun e => arcVars κ (liftG U G) R R e) m
      (fun e ω ω' hω => congrArg (· = none) (colour_reads (q0 := q0) (q1 := q1) e ω ω' hω))
      (poly_arcVars hG' rA' (Nat.le_succ R)) cE' big
  have F3 : ∀ i c c', finalProb J (fun ω => δ < |(#{e | (lev (.inl (G.tail e)) = i + 1 ∧ lev (.inl (G.head e)) = i) ∧ (colour (liftG U G) (props ω) e = some c ∧
      ∀ f, (liftG U G).Adj e f → colour (liftG U G) (props ω) f ≠ some c')} : ℝ) - ∑ e, Pr.prob (fun ω => (lev (.inl (G.tail e)) = i + 1 ∧
        lev (.inl (G.head e)) = i) ∧ (colour (liftG U G) (props ω) e = some c ∧ ∀ f, (liftG U G).Adj e f → colour (liftG U G) (props ω) f ≠ some c'))|) ≤
      (n : ℝ) ^ (-10 : ℝ) := fun i c c' => by
    convert hcnt n g3 Pr J hJ E (fun e ω => (lev (.inl (G.tail e)) = i + 1 ∧ lev (.inl (G.head e)) = i) ∧ (colour (liftG U G) (props ω) e = some c ∧
      ∀ f, (liftG U G).Adj e f → colour (liftG U G) (props ω) f ≠ some c')) (fun e => arcVars κ (liftG U G) R (R + 1) e) m
      (fun e => dependsOn_and (pair_reads e c c') _) (poly_arcVars hG' rA' le_rfl) cE' big
  -- one outcome with all properties
  obtain ⟨s, Gg, s0, hs, G0, hGg, RR⟩ := hJ
  set Bad : Pr.Outcome → Prop := fun ω => (¬ ∀ (t : κ × Idx k) S, Mask.Near (stepBlk lev (Y t.1) (lvl t.2)) j ((n : ℝ) ^ (a₂ / 10)) S
      (actOf (liftG U G) t.1 (ev lev t.2) (pl lev (lvl t.2)) ω) → Mask.Restricted a₂ B D F nn n (stepBlk lev (Y t.1) (lvl t.2)) (den k α t.2) (den k α t.2) S) ∨
    ((∃ t : κ × Fin (k + 1) × Name k, δ < |(#{x : V | lev (.inl x) = t.2.1 ∧ Active (liftG U G) t.1 (inBox lev t.2.2) (.inl x) ω} : ℝ) -
      ∑ x : V, Pr.prob (fun ω => lev (.inl x) = t.2.1 ∧ Active (liftG U G) t.1 (inBox lev t.2.2) (.inl x) ω)|) ∨
    ((δ < |(#{e | colour (liftG U G) (props ω) e = none} : ℝ) - ∑ e, Pr.prob (fun ω => colour (liftG U G) (props ω) e = none)|) ∨
    ∃ t : Fin (k + 1) × κ × κ, δ < |(#{e | (lev (.inl (G.tail e)) = t.1 + 1 ∧ lev (.inl (G.head e)) = t.1) ∧ (colour (liftG U G) (props ω) e = some t.2.1 ∧
      ∀ f, (liftG U G).Adj e f → colour (liftG U G) (props ω) f ≠ some t.2.2)} : ℝ) - ∑ e, Pr.prob (fun ω => (lev (.inl (G.tail e)) = t.1 + 1 ∧
        lev (.inl (G.head e)) = t.1) ∧ (colour (liftG U G) (props ω) e = some t.2.1 ∧ ∀ f, (liftG U G).Adj e f → colour (liftG U G) (props ω) f ≠ some t.2.2))|)) with hBad
  have n10 : (n : ℝ) ^ (5 : ℝ) * (n : ℝ) ^ (-10 : ℝ) ≤ (n : ℝ) ^ (-1 : ℝ) := by rw [rpow_mul_rpow n1]; exact rpow_mono n1 (by norm_num)
  have n1' : (n : ℝ) ^ (-1 : ℝ) ≤ 1 / 5 := by
    rw [Real.rpow_neg_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have B1 : finalProb J Bad < 1 := by
    have b2 := (finalProb_exists RR.nonneg fun (t : κ × Fin (k + 1) × Name k) ω => δ < |(#{x : V | lev (.inl x) = t.2.1 ∧ Active (liftG U G) t.1 (inBox lev t.2.2) (.inl x) ω} : ℝ) -
      ∑ x : V, Pr.prob (fun ω => lev (.inl x) = t.2.1 ∧ Active (liftG U G) t.1 (inBox lev t.2.2) (.inl x) ω)|).trans (sum_le_card_nsmul _ _ _ fun t _ => F1 t.1 t.2.1 t.2.2)
    have b4 := (finalProb_exists RR.nonneg fun (t : Fin (k + 1) × κ × κ) ω => δ < |(#{e | (lev (.inl (G.tail e)) = t.1 + 1 ∧ lev (.inl (G.head e)) = t.1) ∧ (colour (liftG U G) (props ω) e = some t.2.1 ∧
      ∀ f, (liftG U G).Adj e f → colour (liftG U G) (props ω) f ≠ some t.2.2)} : ℝ) - ∑ e, Pr.prob (fun ω => (lev (.inl (G.tail e)) = t.1 + 1 ∧
        lev (.inl (G.head e)) = t.1) ∧ (colour (liftG U G) (props ω) e = some t.2.1 ∧ ∀ f, (liftG U G).Adj e f → colour (liftG U G) (props ω) f ≠ some t.2.2))|).trans
      (sum_le_card_nsmul _ _ _ fun t _ => F3 t.1 t.2.1 t.2.2)
    have c2 : (Fintype.card (κ × Fin (k + 1) × Name k) : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) := pow_le_rpow n1 (r := 5) (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_name]
      calc Fintype.card κ * ((k + 1) * (2 * (k + 1) + 1)) ≤ n ^ 2 * (n * (2 * n + 1)) := by
            have := P.kn; have := P.pp; gcongr
        _ ≤ n ^ 2 * n ^ 3 := Nat.mul_le_mul_left _ (by
            have h3 : 5 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ n5
            nlinarith)
        _ = n ^ 5 := by ring) (by norm_num)
    have c4 : (Fintype.card (Fin (k + 1) × κ × κ) : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) := pow_le_rpow n1 (r := 5) (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      calc (k + 1) * (Fintype.card κ * Fintype.card κ) ≤ n * (n ^ 2 * n ^ 2) := by have := P.kn; have := P.pp; gcongr
        _ = n ^ 5 := by ring) (by norm_num)
    rw [card_univ, nsmul_eq_mul] at b2 b4
    have b2' := b2.trans ((mul_le_mul_of_nonneg_right c2 (pos _).le).trans n10)
    have b4' := b4.trans ((mul_le_mul_of_nonneg_right c4 (pos _).le).trans n10)
    have b3 := F2.trans (rpow_mono n1 (show (-10 : ℝ) ≤ -1 by norm_num))
    refine lt_of_le_of_lt ((finalProb_or RR.nonneg _ _).trans (add_le_add hfin ((finalProb_or RR.nonneg _ _).trans (add_le_add b2'
      ((finalProb_or RR.nonneg _ _).trans (add_le_add b3 b4')))))) ?_
    linarith
  obtain ⟨o, ho, hgood⟩ := RR.exists_outcome (fun ω => ¬ Bad ω) (by simpa only [not_not] using B1)
  simp only [hBad, not_or, not_not, not_exists, not_lt] at hgood
  obtain ⟨k1, k2, k3, k4⟩ := hgood
  have hpass := fun t => hpass o ho t
  set ω := o.2.1 with hω
  -- the real error terms
  have dd : 3 * δ ≤ m * (n : ℝ) ^ (-L₁) := by
    have : m * (n : ℝ) ^ (-L₁) = n * δ := by
      rw [hδ, show -L₁ = 1 + -(L₁ + 1) by ring, ← rpow_mul_rpow n1, Real.rpow_one]; ring
    rw [this]
    have : 0 ≤ δ := mul_nonneg m0.le (pos _).le
    nlinarith
  have nδ : (n : ℝ) ≤ δ := by
    calc (n : ℝ) = (n : ℝ) ^ (L₁ + 2) * (n : ℝ) ^ (-(L₁ + 1)) := by rw [rpow_mul_rpow n1, show L₁ + 2 + -(L₁ + 1) = 1 by ring, Real.rpow_one]
      _ ≤ m * (n : ℝ) ^ (-(L₁ + 1)) := mul_le_mul_of_nonneg_right ((rpow_mono n1 (by linarith)).trans hmx) (pos _).le
  refine ⟨colour (liftG U G) (props ω), label ω, ⟨fun e f c hef h1 => run_proper _ R (lift_adj.2 hef) h1, fun t => not_le.1 (hpass t),
    fun c t S hS => k1 (c, t) S hS, ?_, fun c i ν hν => ?_, fun i c c' hc => ?_⟩⟩
  · have h1 : ∑ e, Pr.prob (fun ω => colour (liftG U G) (props ω) e = none) ≤ δ := by
      refine (sum_le_card_nsmul _ _ _ fun e _ => H.fail e).trans ?_
      rw [card_univ, nsmul_eq_mul]
      calc (Fintype.card E : ℝ) * (n : ℝ) ^ (-A') ≤ m * (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-A') := mul_le_mul_of_nonneg_right cE3 (pos _).le
        _ = m * (n : ℝ) ^ (3 + -A') := by rw [mul_assoc, rpow_mul_rpow n1]
        _ ≤ δ := mul_le_mul_of_nonneg_left (rpow_mono n1 (by linarith)) m0.le
    have h2 := (abs_le.1 k3).2
    have : 0 ≤ δ := mul_nonneg m0.le (pos _).le
    linarith
  · have h1 := k2 (c, i, ν)
    simp only at h1
    have h2 : #{x : V | lev (.inl x) = i ∧ Active (liftG U G) c (inBox lev ν) (.inl x) ω} =
        cB (fun x => lev (.inl x)) (bx0 (fun x => lev (.inl x)) G (fun c x => label ω (.inl x, c)) (colour (liftG U G) (props ω)) c) i ν := by
      unfold cB
      congr 1
      refine filter_congr fun x _ => ?_
      have e1 : Active (liftG U G) c (inBox lev ν) (.inl x) ω ↔
          bx0 (fun x => lev (.inl x)) G (fun c x => label ω (.inl x, c)) (colour (liftG U G) (props ω)) c x = ν := by
        unfold Active inBox bx0
        rw [lift_state]
        exact Iff.rfl
      rw [e1]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    have h3 := sum_prob_close (P := Pr) (fun x : V => lev (.inl x : V ⊕ U) = i) (fun x => Active (liftG U G) c (inBox lev ν) (.inl x)) (x := dens k α ν)
      (δ := (n : ℝ) ^ (-A')) fun x hx => by
        rw [← nominal_box (lev := lev) h.out h.inn rfl α2' c (.inl x) ν (by rw [hx]; exact hν)]
        exact H.mean c (inBox lev ν) (.inl x)
    have h4 := card_real (lev := lev) i
    rw [hm i] at h4
    have h5 : #{u : U | lev (.inr u) = i} ≤ n := (card_le_univ _).trans P.un
    have h4' : (m : ℝ) = #{x : V | lev (.inl x) = i} + #{u : U | lev (.inr u) = i} := by exact_mod_cast h4
    have h5' : (#{u : U | lev (.inr u) = i} : ℝ) ≤ n := by exact_mod_cast h5
    obtain ⟨d0, d1⟩ := dens_mem P ν
    have h6 : (#{x : V | lev (.inl x) = i} : ℝ) * (n : ℝ) ^ (-A') ≤ δ := by
      refine mul_le_mul ?_ (rpow_mono n1 (by linarith)) (pos _).le m0.le
      rw [h4']; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [← h2]
    have h7 : |(#{x : V | lev (.inl x) = i} : ℝ) * dens k α ν - m * dens k α ν| ≤ n := by
      rw [h4', ← sub_mul, abs_mul, abs_of_nonneg d0, sub_add_cancel_left, abs_neg, Nat.abs_cast]
      calc (#{u : U | lev (.inr u) = i} : ℝ) * dens k α ν ≤ n * 1 := mul_le_mul h5' d1 d0 (Nat.cast_nonneg _)
        _ = n := mul_one _
    have h8 := h3.trans h6
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h7.1, h7.2, h8.1, h8.2]
  · have h1 := k4 (i, c, c')
    simp only at h1
    have h2 := sum_prob_ge (P := Pr) (fun e => lev (.inl (G.tail e) : V ⊕ U) = i + 1 ∧ lev (.inl (G.head e) : V ⊕ U) = i)
      (fun e ω => colour (liftG U G) (props ω) e = some c ∧ ∀ f, (liftG U G).Adj e f → colour (liftG U G) (props ω) f ≠ some c')
      (x := 3 / (4 * Fintype.card κ : ℝ)) fun e _ => H.pair e c c' hc
    have h3 := h.back i
    rw [hm i] at h3
    have c0 : 0 < C₀ := by linarith
    have p0 : (0 : ℝ) < p := by exact_mod_cast P.p0
    have h4 : 2 * (m * (n : ℝ) ^ (-1 : ℝ)) ≤ (#{e | lev (.inl (G.tail e) : V ⊕ U) = i + 1 ∧ lev (.inl (G.head e) : V ⊕ U) = i} : ℝ) * (3 / (4 * Fintype.card κ : ℝ)) := by
      have e1 : (a : ℝ) * m / C₀ ≤ #{e | lev (.inl (G.tail e) : V ⊕ U) = i + 1 ∧ lev (.inl (G.head e) : V ⊕ U) = i} := by
        rw [div_le_iff₀ c0, mul_comm _ C₀]; exact h3
      refine le_trans ?_ (mul_le_mul_of_nonneg_right e1 (by positivity))
      have e2 : (a : ℝ) * m / C₀ * (3 / (4 * Fintype.card κ : ℝ)) = m * (3 / (4 * C₀) * α) := by rw [hα, hp]; field_simp
      rw [e2, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ m0.le
      refine N.back.trans ?_
      calc 3 / (4 * C₀ ^ 2) * (n : ℝ) ^ (-β) = 3 / (4 * C₀) * (C₀⁻¹ * (n : ℝ) ^ (-β)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left P.low (by positivity)
    have h5 : δ ≤ m * (n : ℝ) ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left (rpow_mono n1 (by linarith)) m0.le
    have h6 := (abs_le.1 h1).1
    have h7 : #{e | (lev (.inl (G.tail e) : V ⊕ U) = i + 1 ∧ lev (.inl (G.head e) : V ⊕ U) = i) ∧ (colour (liftG U G) (props ω) e = some c ∧
        ∀ f, (liftG U G).Adj e f → colour (liftG U G) (props ω) f ≠ some c')} = #{e | lev (.inl (G.tail e) : V ⊕ U) = i + 1 ∧ lev (.inl (G.head e) : V ⊕ U) = i ∧
          colour (liftG U G) (props ω) e = some c ∧ ∀ f, G.Adj e f → colour (liftG U G) (props ω) f ≠ some c'} := by
      congr 1
      ext e
      simp only [mem_filter, mem_univ, true_and, lift_adj, and_assoc]
    rw [h7] at h6
    linarith

end

end Decomp.Absorb
