module

public import Decomp.Absorb.Outcome
public import Decomp.Absorb.Colour

@[expose] public section

/-!
# The absorption theorem
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Filter Topology Decomp.Color Decomp.Sector Realization Realization.Slicing

noncomputable section

section

variable {V U E S κ : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ] {k n a : ℕ} {lev : V ⊕ U → Fin (k + 1)} {G : OGraph V E} {tl hd : S → V} {sc : S → κ} {Y : κ → V ⊕ U → V ⊕ U → ℝ}
  {a₂ B D F β θ C₀ : ℝ} {nn : ℕ → ℕ}

lemma Absorbable.balanced (h : Absorbable a₂ B D F β θ C₀ nn n k lev G a tl hd sc Y) : Balanced (fun x => lev (.inl x)) G a tl hd κ :=
  ⟨h.out, h.inn, h.skip_bal, h.parity⟩

/-- An edge of a forced arc is not an entry of a private sector. -/
lemma Absorbable.no_arc (h : Absorbable a₂ B D F β θ C₀ nn n k lev G a tl hd sc Y) (c : κ) (e : E) : Y c (.inl (G.head e)) (.inl (G.tail e)) = 0 := by
  by_contra k1
  have inj := h.phys
  have := @inj (.inl e) (.inr (.inr ⟨(c, G.head e, G.tail e), k1⟩)) Sym2.eq_swap
  simp at this

lemma Absorbable.no_skip (h : Absorbable a₂ B D F β θ C₀ nn n k lev G a tl hd sc Y) (c : κ) (s : S) : Y c (.inl (hd s)) (.inl (tl s)) = 0 := by
  by_contra k1
  have inj := h.phys
  have := @inj (.inr (.inl s)) (.inr (.inr ⟨(c, hd s, tl s), k1⟩)) Sym2.eq_swap
  simp at this

/-- **The final assembly** from the circuits of the colours. -/
theorem assemble (h : Absorbable a₂ B D F β θ C₀ nn n k lev G a tl hd sc Y) {φ : E → κ} (hφ : Fine G tl hd sc φ) {box : κ → V → Name k}
    (ho : ∀ c x, box c x = .A (lev (.inl x)) ↔ Outs G tl sc φ c x) (σ : κ → Equiv.Perm V) (hc : ∀ c, Decomp.IsCircuit (σ c))
    (hσ : ∀ c x, (∃ e, φ e = c ∧ G.tail e = x ∧ G.head e = σ c x) ∨ (∃ s, sc s = c ∧ tl s = x ∧ hd s = σ c x) ∨
        (tgtOf (fun x => lev (.inl x)) (box c) (σ c x) ≠ .forced ∧ srcOf (fun x => lev (.inl x)) (box c) x ≠ .forced ∧ Y c (.inl x) (.inl (σ c x)) ≠ 0)) :
    Absorbed G tl hd sc Y σ := by
  refine ⟨hc, fun e => ⟨φ e, ?_⟩, fun s => ?_, fun c x => ?_, fun c c' x x' hx => ?_⟩
  · rcases hσ (φ e) (G.tail e) with ⟨f, h1, h2, h3⟩ | ⟨s, h1, h2, _⟩ | ⟨_, h2, _⟩
    · have : f = e := by
        by_contra k1
        exact hφ.proper f e ⟨k1, _, .inl h2, .inl rfl⟩ h1
      rw [← h3, this]
    · exact absurd (.inl h2.symm) (hφ.skip e s h1.symm).1
    · exact absurd (src_forced.2 ((ho _ _).2 (.inl ⟨e, rfl, rfl⟩))) h2
  · rcases hσ (sc s) (tl s) with ⟨f, h1, h2, _⟩ | ⟨t, h1, h2, h3⟩ | ⟨_, h2, _⟩
    · exact absurd (.inl h2) (hφ.skip f s h1).1
    · have inj := h.skip_inj
      have : t = s := Sum.inl_injective (@inj (.inl t) (.inl s) h2)
      rw [← h3, this]
    · exact absurd (src_forced.2 ((ho _ _).2 (.inr ⟨s, rfl, rfl⟩))) h2
  · rcases hσ c x with ⟨e, _, h2, h3⟩ | h1 | ⟨_, _, h1⟩
    · exact .inl ⟨e, h2, h3⟩
    · exact .inr (.inl h1)
    · exact .inr (.inr h1)
  · let rec' : Item E S Y → κ × V := fun i => match i with
      | .inl e => (φ e, G.tail e)
      | .inr (.inl s) => (sc s, tl s)
      | .inr (.inr q) => (q.1.1, q.1.2.1)
    have key : ∀ c x, ∃ i : Item E S Y, ends G tl hd Y i = s(x, σ c x) ∧ rec' i = (c, x) := fun c x => by
      rcases hσ c x with ⟨e, h1, h2, h3⟩ | ⟨s, h1, h2, h3⟩ | ⟨_, _, h1⟩
      · exact ⟨.inl e, by simp only [ends, h2, h3], by simp only [rec', h1, h2]⟩
      · exact ⟨.inr (.inl s), by simp only [ends, h2, h3], by simp only [rec', h1, h2]⟩
      · exact ⟨.inr (.inr ⟨(c, x, σ c x), h1⟩), rfl, rfl⟩
    obtain ⟨i, i1, i2⟩ := key c x
    obtain ⟨i', i1', i2'⟩ := key c' x'
    have : i = i' := h.phys (i1.trans (hx.trans i1'.symm))
    rw [this, i2'] at i2
    obtain ⟨e1, e2⟩ := Prod.mk.inj i2
    exact ⟨e1.symm, e2.symm⟩

/-- **The number of changes in a ball.** -/
lemma near_final [Nonempty κ] {j : ℕ} {φ₀ : E → Option κ} {lab : (V ⊕ U) × κ → Name k} {box : κ → V → Name k} {φ : E → κ} {τ s : ℕ} {r : ℝ}
    (hB : Boxed (fun x => lev (.inl x)) G tl hd sc (fun c x => lab (.inl x, c)) φ₀ (nbh lev Y j) τ φ box)
    (hT : ∀ t : Centre κ lev, #{e ∈ touch lev Y j G t | φ₀ e = none} < s) (hr : ((2 * s + 26 * τ + 5 + Fintype.card U : ℕ) : ℝ) ≤ r) (hk : 1 ≤ k) (c : κ) (t : Idx k) :
    Mask.Near (stepBlk lev (Y c) (lvl t)) j r (realS lev (box c) t) (act₀ lev G φ₀ lab c t) := by
  classical
  intro z
  refine le_trans ?_ hr
  rw [Nat.cast_le]
  set P : Finset V := univ.filter fun x => (.inl x : V ⊕ U) ∈ bigBall lev Y j c (lvl t) z with hP
  set Ch : Finset V := {x ∈ P | box c x ≠ bx0 (fun x => lev (.inl x)) G (fun c x => lab (.inl x, c)) φ₀ c x} with hCh
  have h1 : (univ.filter fun y => y ∈ ball (stepBlk lev (Y c) (lvl t)) j z ∧ ¬(y ∈ realS lev (box c) t ↔ y ∈ act₀ lev G φ₀ lab c t)).image (pl lev (lvl t)) ⊆
      Ch.image Sum.inl ∪ (univ : Finset U).image Sum.inr := fun w hw => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
    obtain ⟨_, y1, y2⟩ := mem_filter.1 hy
    rcases e : pl lev (lvl t) y with x | u
    · refine mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, e ▸ mem_image_of_mem _ y1⟩, fun k1 => y2 ?_⟩))
      have a1 : y ∈ realS lev (box c) t ↔ Cond (fun x => lev (.inl x)) (box c) t x := by
        simp only [realS, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x', h1, h2⟩
          have : x = x' := Sum.inl_injective (e.symm.trans h1)
          rw [this]; exact h2
        · exact fun h => ⟨x, e, h⟩
      have a2 : y ∈ act₀ lev G φ₀ lab c t ↔ Cond (fun x => lev (.inl x)) (bx0 (fun x => lev (.inl x)) G (fun c x => lab (.inl x, c)) φ₀ c) t x := by
        simp only [act₀, mem_filter, mem_univ, true_and]
        rw [e, lift_state]
        rcases t with t | t <;> exact Iff.rfl
      rw [a1, a2]
      rcases t with t | t <;> simp only [Cond, k1]
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have h2 := card_le_card h1
  rw [card_image_of_injective _ (pl_inj hk _)] at h2
  have h3 : #(Ch.image (Sum.inl : V → V ⊕ U)) ≤ #Ch := card_image_le
  have h4 : #((univ : Finset U).image (Sum.inr : U → V ⊕ U)) ≤ Fintype.card U := card_image_le.trans (by rw [card_univ])
  have h5 : #Ch ≤ 2 * #{e ∈ touch lev Y j G (c, ⟨lvl t, z⟩) | φ₀ e = none} + (26 * τ + 5) := by
    refine le_trans (le_of_eq ?_) ((hB.local_ c P fun x hx y hy => nbh_ball c (lvl t) z x y (mem_filter.1 hx).2 (mem_filter.1 hy).2).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (card_le_card fun e he => ?_)) _))
    · rw [hCh]
    · obtain ⟨_, e1, x, e2, e3⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, x, (mem_filter.1 e2).2, e3⟩, e1⟩
  have h7 := hT (c, ⟨lvl t, z⟩)
  have h8 := card_union_le (Ch.image (Sum.inl : V → V ⊕ U)) ((univ : Finset U).image (Sum.inr : U → V ⊕ U))
  have h9 := h2.trans (h8.trans (Nat.add_le_add h3 h4))
  refine le_trans (le_of_eq ?_) (h9.trans (by omega))
  congr

end

/-- The exponent of the polynomial quantities. -/
def c2 (F : ℝ) (j : ℕ) : ℝ := 2 * bexp F j + 5

/-- The numerical conditions for the finite part. -/
structure Big' (a₂ β θ C₀ : ℝ) (n : ℕ) : Prop where
  sixteen : 256 ≤ n
  low : C₀ * (n : ℝ) ^ (-β) ≤ 1 / 16
  dens : 2 * (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-a₂ / 1000)
  ball : 2 * ((n : ℝ) ^ (a₂ / 40) + 1) + 27 * (C₀ * (n : ℝ) ^ θ) + 5 ≤ (n : ℝ) ^ (a₂ / 10)
  eta : 180 * C₀ ^ 2 * (n : ℝ) ^ (2 * θ) ≤ (n : ℝ) ^ (a₂ / 2)

lemma ev_big' {a₂ β θ C₀ : ℝ} (ha : 0 < a₂) (ha1 : a₂ ≤ 1 / 4) (hβ : 0 < β) (hβa : β < a₂ / 1000) (hθβ : θ < β) (hC : 1 ≤ C₀) :
    ∀ᶠ n : ℕ in atTop, Big' a₂ β θ C₀ n := by
  filter_upwards [eventually_ge_atTop 256, Sector.ev_pow (16 * C₀) (show -β < 0 by linarith), Sector.ev_pow 2 (show (-1 : ℝ) < -a₂ / 1000 by linarith),
    Sector.ev_pow 8 (show a₂ / 40 < a₂ / 10 by linarith), Sector.ev_pow (108 * C₀) (show θ < a₂ / 10 by linarith), Sector.ev_pow 28 (show 0 < a₂ / 10 by linarith),
    Sector.ev_pow (180 * C₀ ^ 2) (show 2 * θ < a₂ / 2 by linarith)] with n h1 h2 h3 h4 h5 h6 h7
  rw [Real.rpow_zero] at h2 h6
  exact ⟨h1, by linarith, h3, by linarith, h7⟩

set_option maxHeartbeats 800000 in
/-- **The absorption theorem** (Theorem 9.2 of the article). -/
theorem absorption : AbsorptionTheorem := by
  intro a₂ B D F β θ C₀ ha ha1 hB hD hF hβ hβa hθ hθβ hC nn
  set j := Mask.radius a₂ B D with hj
  have b0 : 0 ≤ bexp F j := by unfold bexp; positivity
  set C₂ := c2 F j with hC₂
  have C5 : 5 ≤ C₂ := by rw [hC₂, c2]; linarith
  set L₁ : ℝ := 12 * (C₂ + 1) + 3 with hL₁
  obtain ⟨Mx, hdraw⟩ := draw a₂ B D F β θ C₀ L₁ ha ha1 hB hD hF hβ hβa hθ hθβ hC (by linarith)
  obtain ⟨n₁, hdraw⟩ := hdraw nn
  obtain ⟨n₂, hclose⟩ := close_colour a₂ B D F ha hB hD hF nn
  set M : ℕ := ⌈max Mx (L₁ + 2 * (C₂ + 1))⌉₊ with hM
  obtain ⟨n₃, hbig⟩ := eventually_atTop.1 (((ev_big' ha ha1 hβ hβa hθβ hC).and (ev_big (F := F) (C₃ := 0) (ε := 1) (L₁ := 0) (A' := 1) ha ha1 hβ hβa hθβ hC one_pos le_rfl j 0)).and
    (eventually_ge_atTop (nn M)))
  refine ⟨max n₁ (max n₂ n₃), fun n hn V U E S κ _ _ _ _ _ _ _ _ _ _ k lev G a tl hd sc Y h => ?_⟩
  have g1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have g2 : n₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨⟨N', N⟩, hnn⟩ := hbig n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 1, fun c x => hV.elim x, fun e => hV.elim (G.tail e), fun s => hV.elim (tl s), fun c x => hV.elim x, fun c c' x => hV.elim x⟩
  have P := h.params N hC hθ
  have n256 := N'.sixteen
  have n1 : 1 ≤ n := by omega
  have r256 : (256 : ℝ) ≤ n := by exact_mod_cast n256
  have pos : ∀ x : ℝ, 0 < (n : ℝ) ^ x := Sector.rpow_pos n1
  have hκ : Nonempty κ := Fintype.card_pos_iff.1 P.p0
  have c₀ : κ := Classical.choice hκ
  -- the size of the levels
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, Fintype.card (Lev lev i) = m := ⟨_, fun i => card_level (h.sector c₀) i 0⟩
  have big : (n : ℝ) ^ M < m := by
    have : Nonempty (Lev lev (lev (.inl x₀))) := ⟨⟨.inl x₀, rfl⟩⟩
    rw [← hm (lev (.inl x₀))]
    exact (h.sector c₀ _).large ha (by omega) M hnn
  have big' : ∀ x : ℝ, x ≤ max Mx (L₁ + 2 * (C₂ + 1)) → (n : ℝ) ^ x ≤ m := fun x hx => by
    refine le_trans ?_ big.le
    rw [← Real.rpow_natCast]
    exact rpow_mono n1 (hx.trans (Nat.le_ceil _))
  obtain ⟨φ₀, lab, W⟩ := hdraw n g1 V U E S κ k lev G a tl hd sc Y m h hm (big' _ (le_max_left _ _))
  -- the parameters of the finite part
  set q : ℕ := ⌈(n : ℝ) ^ C₂⌉₊ with hq
  have q1 : (n : ℝ) ^ C₂ ≤ q := Nat.le_ceil _
  have one : ∀ x : ℝ, 0 ≤ x → 1 ≤ (n : ℝ) ^ x := fun x hx => Real.one_le_rpow (by exact_mod_cast n1) hx
  have q2 : (q : ℝ) ≤ (n : ℝ) ^ (C₂ + 1) := by
    refine (Nat.ceil_lt_add_one (pos _).le).le.trans ?_
    rw [← rpow_mul_rpow n1, Real.rpow_one]
    have := one C₂ (by linarith)
    nlinarith
  have toq : ∀ (x r : ℕ), x ≤ n ^ r → r ≤ 5 → x ≤ q := fun x r hx hr => by
    have h1 : (x : ℝ) ≤ (n : ℝ) ^ C₂ := pow_le_rpow n1 hx (le_trans (by exact_mod_cast hr) C5)
    exact_mod_cast h1.trans q1
  set τ : ℕ := ⌊C₀ * (n : ℝ) ^ θ⌋₊ with hτ
  have τ0 : 0 ≤ C₀ * (n : ℝ) ^ θ := mul_nonneg (by linarith) (pos _).le
  have τ1 : (τ : ℝ) ≤ C₀ * (n : ℝ) ^ θ := Nat.floor_le τ0
  set b := degN F n ^ j with hb
  have ball_b : ∀ c i z, #(ball (stepBlk lev (Y c) i) j z) ≤ b := fun c i z => (h.sector c i).ball_le n1 j z
  have rb : (b : ℝ) ≤ (n : ℝ) ^ bexp F j := degN_pow_le hF (by omega) j
  have pk : ((Fintype.card κ * (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := pow_le_rpow n1 (r := 3) (by
    calc Fintype.card κ * (k + 1) ≤ n ^ 2 * n := Nat.mul_le_mul P.pp P.kn
      _ = n ^ 3 := by ring) (by norm_num)
  have hΛ : 1 + Fintype.card κ * ((k + 1) * (b * b)) ≤ q := by
    have h1 : ((1 + Fintype.card κ * ((k + 1) * (b * b)) : ℕ) : ℝ) ≤ (n : ℝ) ^ C₂ := by
      have e1 : ((1 + Fintype.card κ * ((k + 1) * (b * b)) : ℕ) : ℝ) = 1 + ((Fintype.card κ * (k + 1) : ℕ) : ℝ) * (b * b) := by push_cast; ring
      have e2 : ((Fintype.card κ * (k + 1) : ℕ) : ℝ) * (b * b) ≤ (n : ℝ) ^ (3 + 2 * bexp F j) := by
        calc ((Fintype.card κ * (k + 1) : ℕ) : ℝ) * (b * b) ≤ (n : ℝ) ^ (3 : ℝ) * ((n : ℝ) ^ bexp F j * (n : ℝ) ^ bexp F j) := by gcongr
          _ = _ := by rw [rpow_mul_rpow n1, rpow_mul_rpow n1]; congr 1; ring
      have e3 : (n : ℝ) ^ C₂ = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (3 + 2 * bexp F j) := by rw [rpow_mul_rpow n1]; congr 1; rw [hC₂, c2]; ring
      have e4 := one (3 + 2 * bexp F j) (by linarith)
      have e5 : (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
        have := Sector.rpow_mono n1 (show (1 : ℝ) ≤ 2 by norm_num)
        rw [Real.rpow_one] at this; linarith
      have e6 := mul_le_mul_of_nonneg_right e5 (show 0 ≤ (n : ℝ) ^ (3 + 2 * bexp F j) by linarith)
      rw [e1, e3]; linarith
    exact_mod_cast h1.trans q1
  set μ : ℝ := m * (n : ℝ) ^ (-L₁) with hμ
  have μq : (n : ℝ) ^ (2 * (C₂ + 1)) ≤ μ := by
    calc (n : ℝ) ^ (2 * (C₂ + 1)) = (n : ℝ) ^ (L₁ + 2 * (C₂ + 1)) * (n : ℝ) ^ (-L₁) := by rw [rpow_mul_rpow n1]; congr 1; ring
      _ ≤ μ := mul_le_mul_of_nonneg_right (big' _ (le_max_right _ _)) (pos _).le
  have μ1 : 1 ≤ μ := (one _ (by linarith)).trans μq
  have m0 : (0 : ℝ) < m := (pos _).trans_le (big' _ (le_max_left _ _))
  set N₀ : ℕ := ⌈μ⌉₊ + 1 with hN₀
  have N1 : μ + 1 ≤ N₀ := by rw [hN₀]; push_cast; linarith [Nat.le_ceil μ]
  have N2 : (N₀ : ℝ) ≤ 3 * μ := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ μ by linarith)).le
    rw [hN₀]; push_cast; linarith
  have hN : q ^ 2 ≤ N₀ := by
    have : ((q ^ 2 : ℕ) : ℝ) ≤ N₀ := by
      push_cast
      calc (q : ℝ) ^ 2 ≤ ((n : ℝ) ^ (C₂ + 1)) ^ 2 := by gcongr
        _ = (n : ℝ) ^ (2 * (C₂ + 1)) := by rw [Sector.rpow_pow]; congr 1; push_cast; ring
        _ ≤ N₀ := μq.trans (by linarith)
    exact_mod_cast this
  have cand : ((q ^ 12 * N₀ : ℕ) : ℝ) ≤ m * (n : ℝ) ^ (-1 : ℝ) := by
    push_cast
    calc (q : ℝ) ^ 12 * N₀ ≤ ((n : ℝ) ^ (C₂ + 1)) ^ 12 * (3 * μ) := by gcongr
      _ = 3 * (m * ((n : ℝ) ^ (12 * (C₂ + 1)) * (n : ℝ) ^ (-L₁))) := by
        rw [Sector.rpow_pow, show (C₂ + 1) * ((12 : ℕ) : ℝ) = 12 * (C₂ + 1) by push_cast; ring, hμ]; ring
      _ = m * (3 * (n : ℝ) ^ (-3 : ℝ)) := by rw [rpow_mul_rpow n1, show 12 * (C₂ + 1) + -L₁ = -3 by rw [hL₁]; ring]; ring
      _ ≤ m * (n : ℝ) ^ (-1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ m0.le
        have e1 : (n : ℝ) ^ (-1 : ℝ) = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by rw [rpow_mul_rpow n1]; norm_num
        have e2 : (3 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
          have := Sector.rpow_mono n1 (show (1 : ℝ) ≤ 2 by norm_num)
          rw [Real.rpow_one] at this; linarith
        rw [e1]; exact mul_le_mul_of_nonneg_right e2 (pos _).le
  set α : ℝ := a / Fintype.card κ with hα
  have hz := Int.floor_le ((m : ℝ) * α)
  have hz' := Int.lt_floor_add_one ((m : ℝ) * α)
  have near : ∀ (y : ℕ), |(y : ℝ) - m * α| ≤ μ → |(y : ℤ) - ⌊(m : ℝ) * α⌋| ≤ N₀ := fun y hy => by
    have : |(y : ℝ) - ⌊(m : ℝ) * α⌋| ≤ N₀ := by
      rw [abs_le] at *; constructor <;> linarith [hy.1, hy.2]
    exact_mod_cast this
  have small : ∀ r : ℝ, 1 ≤ r → (n : ℝ) ^ (-r) ≤ (n : ℝ) ^ (-1 : ℝ) := fun r hr => rpow_mono n1 (by linarith)
  obtain ⟨φ, box, hBox⟩ := finite_part (lv := fun x => lev (.inl x)) (τ := τ) (q := q) (N := N₀) h.balanced h.skip_inj
    (fun c => Nat.le_floor (h.skip_card c)) (by
      have p0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast P.p0
      have e1 : (a : ℝ) ≤ 1 / 16 * Fintype.card κ := h.density.2.trans (mul_le_mul_of_nonneg_right N'.low p0.le)
      have e2 : (16 : ℝ) ≤ Fintype.card κ := by
        refine le_trans ?_ h.colours.1
        calc (16 : ℝ) = (256 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (256 : ℝ) = 16 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) r256 (by norm_num)
      have e3 : (8 * a + 8 : ℝ) ≤ Fintype.card κ := by linarith
      exact_mod_cast e3) φ₀ W.proper (fun c x => lab (.inl x, c)) (nbh lev Y j) nbh_symm nbh_self (card_nbh h.two ball_b)
    (toq 10 1 (by rw [pow_one]; omega) (by norm_num)) hN (toq _ 2 P.pp (by norm_num)) (toq _ 1 (by simpa using P.kn) (by norm_num))
    (toq _ 1 (by
      rw [pow_one]
      have : (τ : ℝ) ≤ n := τ1.trans N.poly
      exact_mod_cast this) (by norm_num)) (toq _ 3 (by nlinarith [P.an, Nat.mul_le_mul_right (n ^ 2) n256]) (by norm_num)) hΛ
    (fun i i' => by
      have e1 := card_real (lev := lev) i
      have e2 := card_real (lev := lev) i'
      rw [hm] at e1 e2
      have e3 : #{u : U | lev (.inr u) = i'} ≤ q := (card_le_univ _).trans (toq _ 1 (by simpa using P.un) (by norm_num))
      omega) (by
      have : ((#{e | φ₀ e = none} : ℕ) : ℝ) ≤ N₀ := W.unc.trans (by linarith)
      exact_mod_cast this) ⌊(m : ℝ) * α⌋
    (fun c i j hij => near _ (by have := W.count c i (.A j) hij; simpa [dens] using this))
    (fun c i j hij => near _ (by have := W.count c i (.B j) hij; simpa [dens] using this)) (fun c i ν hν => by
      have e1 := (abs_le.1 (W.count c i ν hν.ok)).1
      have e2 : (n : ℝ) ^ (-a₂ / 1000) ≤ dens k α ν := by
        have h0 := P.α0
        have h1 := P.room
        have h2 := N.half
        have h3 := P.dens
        unfold Decomp.Absorb.dens
        split_ifs <;> linarith
      have e3 : m * (2 * (n : ℝ) ^ (-1 : ℝ)) ≤ m * dens k α ν := mul_le_mul_of_nonneg_left (N'.dens.trans e2) m0.le
      have e4 : m * (n : ℝ) ^ (-L₁) ≤ m * (n : ℝ) ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left (small L₁ (by linarith)) m0.le
      have e5 : ((q ^ 12 * N₀ : ℕ) : ℝ) ≤ cB (fun x => lev (.inl x)) (bx0 (fun x => lev (.inl x)) G (fun c x => lab (.inl x, c)) φ₀ c) i ν := by linarith
      exact_mod_cast e5) fun i c c' hc => by
      have e5 := cand.trans (W.pairs i c c' hc)
      exact_mod_cast e5
  -- the circuits
  have hr : ((2 * ⌈(n : ℝ) ^ (a₂ / 40)⌉₊ + 26 * τ + 5 + Fintype.card U : ℕ) : ℝ) ≤ (n : ℝ) ^ (a₂ / 10) := by
    refine le_trans ?_ N'.ball
    push_cast
    have e1 := (Nat.ceil_lt_add_one (pos (a₂ / 40)).le).le
    have e2 := h.virtual
    linarith
  have hη : 60 * (((k + 1) * (2 * (k + 1) + 1) : ℕ) : ℝ) * (n : ℝ) ^ (-(a₂ / 2)) ≤ 1 := by
    have e1 : (((k + 1) * (2 * (k + 1) + 1) : ℕ) : ℝ) ≤ 3 * (C₀ * (n : ℝ) ^ θ) ^ 2 := by
      have e2 : (k + 1) * (2 * (k + 1) + 1) ≤ 3 * (k + 1) ^ 2 := by nlinarith
      calc (((k + 1) * (2 * (k + 1) + 1) : ℕ) : ℝ) ≤ ((3 * (k + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast e2
        _ = 3 * ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
        _ ≤ _ := by have := h.levels; gcongr
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, div_le_one (pos _)]
    refine le_trans ?_ N'.eta
    have e3 : (n : ℝ) ^ (2 * θ) = ((n : ℝ) ^ θ) ^ 2 := by rw [Sector.rpow_pow]; congr 1; push_cast; ring
    rw [e3]; nlinarith
  have circ := fun c => hclose n g2 V U E S κ k lev G tl hd sc φ c (box c) (Y c) (den k α) h.two P.kn hη hBox.fine h.skip_inj (hBox.out c) (hBox.inn c) (hBox.ok c)
    (hBox.step c) (hBox.last c) (fun t => W.restr c t _ (near_final hBox W.test hr h.two c t)) (h.no_arc c) (h.no_skip c)
  choose σ s1 s2 using circ
  exact ⟨σ, assemble h hBox.fine hBox.out σ s1 s2⟩

end

end Decomp.Absorb
