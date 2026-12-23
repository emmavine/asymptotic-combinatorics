module

public import ArcMarginals.Realization.OneClassMain.EnergyFree

@[expose] public section

/-!
# Energy of one network: contracted arcs, landmarks and repaired arcs
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClassMain

open Finset Matrix Filter Topology Realization.Slicing Realization.Reduction Realization.OneClass

/-! ## The walk on the places -/

section Walk

variable {V : Type} [Fintype V] [DecidableEq V] {W : V → V → ℝ}

lemma Mw_nonneg (hW : Bistochastic₂ W) (J : ℕ) (u v : V ⊕ V) : 0 ≤ (Mw W ^ J) u v := by
  induction J generalizing u with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ J ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (pw_nonneg hW u z) (ih z)

lemma Mw_row (hW : Bistochastic₂ W) (J : ℕ) (u : V ⊕ V) : ∑ v, (Mw W ^ J) u v = 1 := by
  induction J generalizing u with
  | zero => simp [Matrix.one_apply]
  | succ J ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, ih, mul_one]
    exact pw_sum hW u

/-- The walk of `W` moves along a graph on the pieces that carries all the arcs of `W`. -/
lemma Mw_reach {ι : Type} (φ : V → ι) (Γ : SimpleGraph ι)
    (hΓ : ∀ u v, W u v ≠ 0 → φ u = φ v ∨ Γ.Adj (φ u) (φ v)) (J : ℕ) (w z : V ⊕ V)
    (h : (Mw W ^ J) w z ≠ 0) :
    ∃ p : Γ.Walk (Sum.elim φ φ w) (Sum.elim φ φ z), p.length ≤ J := by
  induction J generalizing w with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with c
    · subst c
      exact ⟨.nil, le_rfl⟩
    · exact absurd rfl h
  | succ J ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 : placeWalk W w y ≠ 0 := left_ne_zero_of_mul hy
    obtain ⟨p, hp⟩ := ih y (right_ne_zero_of_mul hy)
    have step : Sum.elim φ φ w = Sum.elim φ φ y ∨ Γ.Adj (Sum.elim φ φ w) (Sum.elim φ φ y) := by
      rcases w with u | u <;> rcases y with v | v
      · exact absurd (by simp [placeWalk]) h1
      · exact hΓ u v (by simpa [placeWalk] using h1)
      · exact (hΓ v u (by simpa [placeWalk] using h1)).imp Eq.symm fun c => c.symm
      · exact absurd (by simp [placeWalk]) h1
    rcases step with e | e
    · exact ⟨p.copy e.symm rfl, by rw [SimpleGraph.Walk.length_copy]; omega⟩
    · exact ⟨.cons e p, by rw [SimpleGraph.Walk.length_cons]; omega⟩

/-- A slow function has small mass on a set of small walk mass. -/
lemma slow_mass_set (hW : Bistochastic₂ W) {l mx : ℝ} (l0 : 0 < l)
    (hgap : ∀ h : V ⊕ V → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h) (J : ℕ)
    (Z : Finset (V ⊕ V)) (mx0 : 0 ≤ mx) (mass : ∀ w, ∑ z ∈ Z, (Mw W ^ J) w z ≤ mx)
    {s : V ⊕ V → ℝ} (hs : s ∈ slowSpace (placeWalk W) (1 / 2)) :
    ∃ m : ℝ, ∑ z ∈ Z, (s z - m) ^ 2 ≤ mx * 4 ^ J * (Q1 W s / l) := by
  obtain ⟨m, hm⟩ := small_mass hW (β' := 1 / 2) (by norm_num) (by norm_num) l0 hgap J hs
  refine ⟨m, ?_⟩
  have h := hm (fun z => if z ∈ Z then 1 else 0) mx (fun _ => by split_ifs <;> norm_num) mx0 (fun w => by
    refine le_trans (le_of_eq ?_) (mass w)
    change ∑ z, (Mw W ^ J) w z * (if z ∈ Z then (1 : ℝ) else 0) = _
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter])
  simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] at h
  refine h.trans_eq ?_
  rw [show ((1 / 2 : ℝ)⁻¹ ^ J) ^ 2 = 4 ^ J by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  ring

end Walk

/-- Energy of arcs whose two places lie in `Z`. -/
lemma arcs_in_set {V κ : Type} [Fintype V] [DecidableEq V] (s : V ⊕ V → ℝ) (m : ℝ) (Z : Finset (V ⊕ V))
    (E : Finset κ) (f g : κ → V) (fi : Set.InjOn f E) (gi : Set.InjOn g E)
    (fZ : ∀ p ∈ E, Sum.inl (f p) ∈ Z) (gZ : ∀ p ∈ E, Sum.inr (g p) ∈ Z) :
    ∑ p ∈ E, (s (Sum.inl (f p)) - s (Sum.inr (g p))) ^ 2 ≤ 2 * ∑ z ∈ Z, (s z - m) ^ 2 := by
  classical
  have h1 : ∑ p ∈ E, (s (Sum.inl (f p)) - s (Sum.inr (g p))) ^ 2
      ≤ 2 * (∑ p ∈ E, (s (Sum.inl (f p)) - m) ^ 2 + ∑ p ∈ E, (s (Sum.inr (g p)) - m) ^ 2) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun p _ => ?_
    nlinarith [sq_nonneg (s (Sum.inl (f p)) - m + (s (Sum.inr (g p)) - m))]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have i1 : Set.InjOn (fun p => (Sum.inl (f p) : V ⊕ V)) E := fun a ha b hb h => fi ha hb (Sum.inl.inj h)
  have i2 : Set.InjOn (fun p => (Sum.inr (g p) : V ⊕ V)) E := fun a ha b hb h => gi ha hb (Sum.inr.inj h)
  rw [← sum_image (f := fun z => (s z - m) ^ 2) i1, ← sum_image (f := fun z => (s z - m) ^ 2) i2,
    ← sum_union]
  · refine sum_le_sum_of_subset_of_nonneg (union_subset ?_ ?_) fun _ _ _ => sq_nonneg _
    · exact image_subset_iff.2 fZ
    · exact image_subset_iff.2 gZ
  · refine disjoint_left.2 fun z h1 h2 => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 h1
    obtain ⟨b, -, h⟩ := mem_image.1 h2
    exact Sum.inr_ne_inl h

lemma sum_biUnion_le' {κ γ : Type} [DecidableEq γ] (T : Finset κ) (t : κ → Finset γ) (f : γ → ℝ)
    (f0 : ∀ z, 0 ≤ f z) : ∑ z ∈ T.biUnion t, f z ≤ ∑ p ∈ T, ∑ z ∈ t p, f z := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [biUnion_insert, sum_insert hp]
    have h := sum_union_inter (s₁ := t p) (s₂ := T.biUnion t) (f := f)
    have : 0 ≤ ∑ z ∈ t p ∩ T.biUnion t, f z := sum_nonneg fun z _ => f0 z
    linarith

/-- Markov inequality for the touched set of the repair. -/
lemma touched_tail {ι : Type} [Fintype ι] [DecidableEq ι] {R : Finset (ι × ι)} {Ps : ι → ι → ℝ} {n : ℕ}
    {M sx εn : ℝ} {μ : Equiv.Perm ι → ℝ} {J : Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ}
    (rep : RepairOK R Ps n M sx εn μ J) (c : ι → ℝ) {lam δ : ℝ} (lam0 : 0 ≤ lam) (c0 : ∀ p, 0 ≤ c p)
    (small : ∀ p, lam * c p ≤ (n : ℝ) ^ (-sx)) (one : (n : ℝ) ^ (-sx) ≤ 1) :
    prob J (fun x => δ ≤ ∑ p ∈ x.2.2, c p)
      ≤ Real.exp ((n : ℝ) ^ (-M) * (∑ p, lam * c p) - lam * δ / 2) := by
  classical
  have h := rep.touched (fun p => lam * c p) fun p => ⟨mul_nonneg lam0 (c0 p), small p⟩
  have key : prob J (fun x => δ ≤ ∑ p ∈ x.2.2, c p) * Real.exp (lam * δ / 2)
      ≤ ∑ x, J x * ∏ p ∈ x.2.2, (1 + lam * c p) := by
    unfold prob
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    have w0 : ∀ p, 0 ≤ lam * c p := fun p => mul_nonneg lam0 (c0 p)
    split_ifs with e
    · refine mul_le_mul_of_nonneg_left ?_ (rep.nonneg x)
      have each : ∀ p, Real.exp (lam * c p / 2) ≤ 1 + lam * c p := by
        intro p
        have a1 : |lam * c p / 2| ≤ 1 := by
          have := (small p).trans one
          rw [abs_of_nonneg (by linarith [w0 p])]; linarith [w0 p]
        have h2 := (abs_le.1 (Real.abs_exp_sub_one_le a1)).2
        rw [abs_of_nonneg (show 0 ≤ lam * c p / 2 by linarith [w0 p])] at h2
        linarith
      refine le_trans ?_ (Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) fun p _ => each p)
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.2 ?_
      rw [← sum_div, ← mul_sum]
      have := mul_le_mul_of_nonneg_left e lam0
      linarith
    · rw [zero_mul]
      exact mul_nonneg (rep.nonneg x) (prod_nonneg fun p _ => by linarith [w0 p])
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  exact key.trans h

lemma prob_le_add_sum {Ω κ : Type} [Fintype Ω] [Fintype κ] {ν : Ω → ℝ} (ν0 : ∀ x, 0 ≤ ν x)
    (E F : Ω → Prop) (G : κ → Ω → Prop) (h : ∀ x, ν x ≠ 0 → E x → F x ∨ ∃ i, G i x) :
    prob ν E ≤ prob ν F + ∑ i, prob ν (G i) := by
  classical
  unfold prob
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have s0 : 0 ≤ ∑ i, if G i x then ν x else 0 := sum_nonneg fun i _ => by
    split_ifs; exacts [ν0 x, le_rfl]
  have F0 : 0 ≤ if F x then ν x else 0 := by split_ifs; exacts [ν0 x, le_rfl]
  by_cases c : E x
  swap
  · rw [if_neg c]; exact add_nonneg F0 s0
  rw [if_pos c]
  rcases eq_or_ne (ν x) 0 with h0 | h0
  · rw [h0] at F0 s0 ⊢; exact add_nonneg F0 s0
  rcases h x h0 c with hF | ⟨i, hi⟩
  · rw [if_pos hF]; linarith
  · have := single_le_sum (f := fun i => if G i x then ν x else 0)
      (fun i _ => by split_ifs; exacts [ν0 x, le_rfl]) (mem_univ i)
    rw [if_pos hi] at this
    linarith

/-- The arcs on the vertices: those of the pieces (permutation `h`) and the contracted ones (`τ`). -/
def arcEnergy {V ι : Type} [Fintype ι] (o val : ι → V) (Cx : Finset V) (τ : V → V) (s : V ⊕ V → ℝ)
    (h : ι → ι) : ℝ :=
  ∑ p, (s (Sum.inl (o p)) - s (Sum.inr (val (h p)))) ^ 2 + ∑ x ∈ Cx, (s (Sum.inl x) - s (Sum.inr (τ x))) ^ 2

set_option maxHeartbeats 1600000 in
/-- **Energy of one network.** -/
theorem net_energy (a B D : ℝ) (ha : 0 < a) (hD : 1 ≤ D) (k cD : ℕ) (sx L κ : ℝ) (sx0 : 0 < sx)
    (κ0 : 1 ≤ κ) (nn : ℕ → ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] (W : V → V → ℝ) (o val : ι → V)
      (φ : V → ι) (Cx Cy : Finset V) (τ : V → V) (Γ : SimpleGraph ι),
      Bistochastic₂ W → Dispersed a D 1 nn n W → HasBlockGap W univ univ ((n : ℝ) ^ (-B)) →
      Real.log (Fintype.card V) ≤ (n : ℝ) ^ D →
      Function.Injective o → Function.Injective val → (∀ p, φ (o p) = p) → (∀ p, φ (val p) = p) →
      (∀ p, (univ.filter fun v => φ v = p).card ≤ 2) →
      Cx.card ≤ k → Cy.card ≤ k → (∀ x ∈ Cx, τ x ∈ Cy) → Set.InjOn τ Cx →
      (∀ u v, W u v ≠ 0 → φ u = φ v ∨ Γ.Adj (φ u) (φ v)) →
    ∀ (R : Finset (ι × ι)) (P Ps : ι → ι → ℝ) (μ : Equiv.Perm ι → ℝ)
      (J : Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ) (H : Equiv.Perm ι → Equiv.Perm ι) (e : ℝ),
      Outcome R P Ps n (B + D + 6) sx e μ J H →
      (∀ x, (inBall Γ ⌈(B + 4) / a⌉₊ x (touchedBy R)).card ≤ cD) →
      (∀ d : ℕ, (d : ℝ) ≤ Real.exp ((n : ℝ) ^ (D + 1)) → ∀ A : ι → ι → Matrix (Fin d) (Fin d) ℝ,
        (∀ x y, (A x y).PosSemidef ∧ ((n : ℝ) ^ (-L) • 1 - A x y).PosSemidef) →
        (1 - ∑ x, ∑ y, Ps x y • A x y).PosSemidef →
        prob μ (fun h => ¬ ((10 : ℝ) • 1 - ∑ x ∈ univ \ exits R, A x (h x)).PosSemidef) ≤
          Real.exp (-(n : ℝ) ^ (D + 2))) →
      (∀ x y, Ps x y ≤ κ * W (o x) (val y)) → (∀ x y, P x y ≠ 0 → W (o x) (val y) ≠ 0) →
      prob J (fun x => ¬ ∀ s ∈ slowSpace (placeWalk W) (1 / 2),
          arcEnergy o val Cx τ s (H x.2.1) ≤ (20 * κ + 2) * Q1 W s) ≤ (n : ℝ) ^ (-(D + 1)) := by
  classical
  set J0 : ℕ := ⌈(L + B + 1) / a⌉₊ with hJ0
  set J1 : ℕ := ⌈(B + 4) / a⌉₊ with hJ1
  set J2 : ℕ := ⌈(sx + 2 * D + B + 8) / a⌉₊ with hJ2
  have ceil : ∀ y : ℝ, y ≤ a * ⌈y / a⌉₊ := fun y => by
    have := Nat.le_ceil (y / a)
    rw [div_le_iff₀ ha] at this
    linarith
  have aJ0 : L + B + 1 ≤ a * J0 := ceil _
  have aJ1 : B + 4 ≤ a * J1 := ceil _
  have aJ2 : sx + 2 * D + B + 8 ≤ a * J2 := ceil _
  set C1 : ℕ := 16 * (2 * k + 4 * cD) * 4 ^ J1 with hC1
  set N : ℕ := max (max (max 8 (4 ^ (J0 + 1))) (max C1 (16 * 4 ^ J2)))
    (max (nn ⌈(D + 1) * J0⌉₊) (max (nn ⌈(D + 1) * J1⌉₊) (nn ⌈(D + 1) * J2⌉₊))) with hN
  refine ⟨N, fun n hn V ι _ _ _ _ W o val φ Cx Cy τ Γ hW hdisp hgap hsize oi vi φo φv φfib cCx cCy
    τC τi hΓ R P Ps μ J H e oc ball conc hPs hP => ?_⟩
  simp only [hN, ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨⟨n8, n40⟩, nC1, nC2⟩, nn0, nn1, nn2⟩ := hn
  have nR : (8 : ℝ) ≤ n := by exact_mod_cast n8
  have n0 : (0 : ℝ) < n := by linarith
  have n1 : (1 : ℝ) ≤ n := by linarith
  have rp : ∀ x : ℝ, (0 : ℝ) < (n : ℝ) ^ x := fun x => Real.rpow_pos_of_pos n0 x
  have mono : ∀ {x y : ℝ}, x ≤ y → (n : ℝ) ^ x ≤ (n : ℝ) ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le n1 h
  set l : ℝ := (n : ℝ) ^ (-B) with hl
  have l0 : 0 < l := rp _
  have hgap' : ∀ h : V ⊕ V → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h := by
    intro h
    obtain ⟨m, hm⟩ := hgap (fun x => h (Sum.inl x)) (fun y => h (Sum.inr y))
    exact ⟨m, by rw [Q1_elim, Fintype.sum_sum_type]; exact hm⟩
  have card_exp : (Fintype.card V : ℝ) ≤ Real.exp ((n : ℝ) ^ D) := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · rw [h, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have h' : (0 : ℝ) < Fintype.card V := by exact_mod_cast h
      rw [← Real.exp_log h']
      exact Real.exp_le_exp.2 hsize
  have entry : ∀ (j : ℕ), nn ⌈(D + 1) * j⌉₊ ≤ n → ∀ u v, (Mw W ^ j) u v ≤ (n : ℝ) ^ (-(a * j)) := by
    intro j hj u v
    refine (entry_small hW (by linarith) hdisp (by omega) hj u v).trans_eq ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-a)), ← Real.rpow_mul n0.le, neg_mul]
  -- the sets of places
  set TP : ι → Finset (V ⊕ V) := fun p =>
    insert (Sum.inl (o p)) ((univ.filter fun v => W (o p) v ≠ 0).image Sum.inr) with hTP
  set c : V ⊕ V → ι → ℝ := fun w p => ∑ z ∈ TP p, (Mw W ^ J2) w z with hc
  have c0 : ∀ w p, 0 ≤ c w p := fun w p => sum_nonneg fun z _ => Mw_nonneg hW _ _ _
  set δ : ℝ := (n : ℝ) ^ (-(B + 3)) with hδ
  -- the free arcs
  set Bf : Equiv.Perm ι → Prop := fun h => ¬ ∀ f g : V → ℝ,
    ∑ u, (if u ∈ exits R then (0 : ℝ) else 1) * (f (o u) - g (val (h u))) ^ 2 ≤ 20 * κ * QW W f g with hBf
  have free : prob J (fun x => Bf x.1) ≤ Real.exp (-(n : ℝ) ^ (D + 2)) := by
    rw [oc.mass Bf]
    have cardVV : Fintype.card V = Fintype.card V := rfl
    refine energy_fail' hW (a := a) (B := B) (D := D) (L := L) (n := n) (εn := 0) (J := J0) (by linarith) hgap hdisp
      card_exp cardVV (by omega) nn0 n40 aJ0 (V := Ps) oc.prod.nonneg (exits R) conc
      (fun u _ => o u) (fun _ v => val v) (fun u _ => if u ∈ exits R then 0 else 1) (κ := κ)
      (by linarith) (fun u v => by split_ifs <;> norm_num) (fun u hu v => if_pos hu)
      (fun u v => by split_ifs <;> linarith) (fun F F0 => ?_)
      (fun h => ⟨oi, vi.comp h.injective⟩)
    have h1 : ∀ u v, Ps u v * ((if u ∈ exits R then (0 : ℝ) else 1) * F (o u) (val v))
        ≤ κ * (W (o u) (val v) * F (o u) (val v)) := by
      intro u v
      have F00 := F0 (o u) (val v)
      rw [← mul_assoc κ]
      refine mul_le_mul (hPs u v) ?_ (mul_nonneg (by split_ifs <;> norm_num) F00)
        (mul_nonneg (by linarith) (hW.nonneg _ _))
      split_ifs
      · rw [zero_mul]; exact F00
      · rw [one_mul]
    refine (sum_le_sum fun u _ => sum_le_sum fun v _ => h1 u v).trans ?_
    simp only [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have G0 : ∀ x y, 0 ≤ W x y * F x y := fun x y => mul_nonneg (hW.nonneg _ _) (F0 _ _)
    refine le_trans ?_ (sum_comp_le_of_injective o oi (fun x => ∑ y, W x y * F x y)
      fun x => sum_nonneg fun y _ => G0 _ _)
    exact sum_le_sum fun u _ => sum_comp_le_of_injective val vi (fun y => W (o u) y * F (o u) y)
      fun y => G0 _ _
  -- the arcs changed by the repair
  have act : ∀ w, prob J (fun x => δ ≤ ∑ p ∈ x.2.2, c w p) ≤ Real.exp (-(n : ℝ) ^ (D + 2)) := by
    intro w
    set lam : ℝ := (n : ℝ) ^ (a * J2 - D - sx) / 2 with hlam
    have lam0 : 0 ≤ lam := by have := rp (a * J2 - D - sx); simp only [hlam]; linarith
    have nD1 : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow n1 (by linarith)
    have TPc : ∀ p, ((TP p).card : ℝ) ≤ 2 * (n : ℝ) ^ D := by
      intro p
      have h1 : (TP p).card ≤ (univ.filter fun v => W (o p) v ≠ 0).card + 1 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
      have h2 := hdisp.row_deg (o p)
      have h3 : ((TP p).card : ℝ) ≤ ((univ.filter fun v => W (o p) v ≠ 0).card : ℝ) + 1 := by
        exact_mod_cast h1
      linarith
    have cle : ∀ p, c w p ≤ 2 * (n : ℝ) ^ D * (n : ℝ) ^ (-(a * J2)) := by
      intro p
      refine (sum_le_sum fun z _ => entry J2 nn2 w z).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (TPc p) (rp _).le
    have small : ∀ p, lam * c w p ≤ (n : ℝ) ^ (-sx) := by
      intro p
      refine (mul_le_mul_of_nonneg_left (cle p) lam0).trans_eq ?_
      have e1 : (n : ℝ) ^ (-sx) = (n : ℝ) ^ (a * J2 - D - sx) * (n : ℝ) ^ D * (n : ℝ) ^ (-(a * J2)) := by
        rw [← Real.rpow_add n0, ← Real.rpow_add n0]; congr 1; ring
      rw [e1, hlam]; ring
    have csum : ∑ p, c w p ≤ 2 * (n : ℝ) ^ D := by
      have h1 : ∑ p, c w p = ∑ z, (Mw W ^ J2) w z * ((univ.filter fun p => z ∈ TP p).card : ℝ) := by
        have h2 : ∀ p, c w p = ∑ z, if z ∈ TP p then (Mw W ^ J2) w z else 0 := fun p => by
          rw [sum_ite_mem, univ_inter]
        simp only [h2]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have mult : ∀ z, ((univ.filter fun p => z ∈ TP p).card : ℝ) ≤ 2 * (n : ℝ) ^ D := by
        rintro (u | v)
        · have h : (univ.filter fun p => Sum.inl u ∈ TP p).card ≤ 1 := by
            refine card_le_one.2 fun p hp q hq => oi ?_
            simp only [hTP, mem_filter, mem_univ, true_and, mem_insert, Sum.inl.injEq, mem_image,
              reduceCtorEq, and_false, exists_false, or_false] at hp hq
            rw [← hp, ← hq]
          have : ((univ.filter fun p => Sum.inl u ∈ TP p).card : ℝ) ≤ 1 := by exact_mod_cast h
          linarith
        · have h : (univ.filter fun p => Sum.inr v ∈ TP p).card ≤ (univ.filter fun u => W u v ≠ 0).card := by
            refine card_le_card_of_injOn o (fun p hp => ?_) oi.injOn
            simp only [hTP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_insert, reduceCtorEq,
              false_or, mem_image, Sum.inr.injEq, mem_filter, exists_eq_right] at hp ⊢
            exact hp
          have h2 := hdisp.col_deg v
          have : ((univ.filter fun p => Sum.inr v ∈ TP p).card : ℝ)
              ≤ ((univ.filter fun u => W u v ≠ 0).card : ℝ) := by exact_mod_cast h
          linarith
      rw [h1]
      refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mult z) (Mw_nonneg hW _ _ _)).trans_eq ?_
      rw [← sum_mul, Mw_row hW, one_mul]
    have one : (n : ℝ) ^ (-sx) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
    refine (touched_tail oc.rep (c w) (δ := δ) lam0 (c0 w) small one).trans (Real.exp_le_exp.2 ?_)
    have h1 : (n : ℝ) ^ (-(B + D + 6)) * ∑ p, lam * c w p ≤ lam * δ / 4 := by
      rw [← mul_sum]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left csum lam0) (rp (-(B + D + 6))).le
      refine h2.trans ?_
      have e1 : (n : ℝ) ^ (-(B + D + 6)) * (n : ℝ) ^ D = δ * (n : ℝ) ^ (-(3 : ℝ)) := by
        rw [hδ, ← Real.rpow_add n0, ← Real.rpow_add n0]; congr 1; ring
      have e2 : (n : ℝ) ^ (-(3 : ℝ)) ≤ 1 / 8 := by
        refine (mono (show (-(3 : ℝ)) ≤ -1 by norm_num)).trans ?_
        rw [Real.rpow_neg_one, one_div]
        exact inv_anti₀ (by norm_num) nR
      have d0 : 0 ≤ δ := (rp _).le
      have e3 : (n : ℝ) ^ (-(B + D + 6)) * (lam * (2 * (n : ℝ) ^ D))
          = 2 * lam * ((n : ℝ) ^ (-(B + D + 6)) * (n : ℝ) ^ D) := by ring
      rw [e3, e1]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 d0) (show 0 ≤ 2 * lam by linarith)
      linarith
    have h3 : (n : ℝ) ^ (D + 2) ≤ lam * δ / 4 := by
      have e1 : lam * δ = (n : ℝ) ^ (a * J2 - D - sx + -(B + 3)) / 2 := by
        rw [hlam, hδ, Real.rpow_add n0]; ring
      have e2 : (n : ℝ) ^ (D + 3) ≤ (n : ℝ) ^ (a * J2 - D - sx + -(B + 3)) := mono (by linarith)
      have e3 : (n : ℝ) ^ (D + 3) = (n : ℝ) ^ (D + 2) * n := by
        rw [show D + 3 = D + 2 + 1 by ring, Real.rpow_add n0, Real.rpow_one]
      have e4 := mul_le_mul_of_nonneg_left nR (rp (D + 2)).le
      rw [e1]; linarith
    linarith
  -- the good outcomes
  have good : ∀ x, J x ≠ 0 →
      (¬ ∀ s ∈ slowSpace (placeWalk W) (1 / 2),
        arcEnergy o val Cx τ s (H x.2.1) ≤ (20 * κ + 2) * Q1 W s) →
      Bf x.1 ∨ ∃ w, δ ≤ ∑ p ∈ x.2.2, c w p := by
    intro x hx bad
    by_contra hh
    rw [not_or, not_exists] at hh
    obtain ⟨hf, ha'⟩ := hh
    have hf' := not_not.1 hf
    apply bad
    intro s hs
    have Q0 := Q1_nonneg hW s
    obtain ⟨h₀, h₁, T⟩ := x
    simp only at hf' ha' ⊢
    have cir := oc.circuit h₀ h₁ T hx
    have rs := oc.rep.supp (h₀, h₁, T) hx
    simp only at rs
    set g := H h₁ with hg
    set E := exits R with hE
    -- landmarks go to landmarks
    have gex : ∀ p ∈ E, g p ∈ entries R := by
      intro p hp
      by_contra hne
      obtain ⟨y, hy⟩ := h₁.surjective (g p)
      have yE : y ∉ exits R := by
        intro c'
        obtain ⟨q, hq, rfl⟩ := mem_image.1 c'
        exact hne (mem_image.2 ⟨q, hq, by rw [← hy, rs.1 q hq]⟩)
      have : g y = g p := by rw [cir.2.2 y yE, hy]
      exact yE (g.injective this ▸ hp)
    -- places of the contracted arcs and of the landmarks
    set Z1 : Finset (V ⊕ V) := Cx.image Sum.inl ∪ Cy.image Sum.inr ∪
      univ.filter fun z => Sum.elim φ φ z ∈ touchedBy R with hZ1
    set Z2 : Finset (V ⊕ V) := T.biUnion TP with hZ2
    set mx1 : ℝ := (2 * k + 4 * cD : ℕ) * (n : ℝ) ^ (-(a * J1)) with hmx1
    have mass1 : ∀ w, ∑ z ∈ Z1, (Mw W ^ J1) w z ≤ mx1 := by
      intro w
      rw [← sum_filter_ne_zero]
      have cnt : (Z1.filter fun z => (Mw W ^ J1) w z ≠ 0).card ≤ 2 * k + 4 * cD := by
        set F := (inBall Γ J1 (Sum.elim φ φ w) (touchedBy R)).biUnion fun p => univ.filter fun v => φ v = p
          with hF
        have Fc : F.card ≤ cD * 2 :=
          (card_biUnion_le_card_mul _ _ 2 fun p _ => φfib p).trans (Nat.mul_le_mul_right _ (ball _))
        have sub : (Z1.filter fun z => (Mw W ^ J1) w z ≠ 0) ⊆
            Cx.image Sum.inl ∪ Cy.image Sum.inr ∪ (F.image Sum.inl ∪ F.image Sum.inr) := by
          intro z hz
          rw [mem_filter, hZ1, mem_union] at hz
          rcases hz.1 with h | h
          · exact mem_union_left _ h
          refine mem_union_right _ ?_
          rw [mem_filter] at h
          have reach := Mw_reach φ Γ hΓ J1 w z hz.2
          have mem : Sum.elim φ φ z ∈ inBall Γ J1 (Sum.elim φ φ w) (touchedBy R) := by
            unfold inBall
            exact mem_filter.2 ⟨h.2, reach⟩
          rcases z with u | u
          · exact mem_union_left _ (mem_image_of_mem _
              (mem_biUnion.2 ⟨_, mem, mem_filter.2 ⟨mem_univ _, rfl⟩⟩))
          · exact mem_union_right _ (mem_image_of_mem _
              (mem_biUnion.2 ⟨_, mem, mem_filter.2 ⟨mem_univ _, rfl⟩⟩))
        refine (card_le_card sub).trans ?_
        have u1 := card_union_le (Cx.image Sum.inl ∪ Cy.image Sum.inr : Finset (V ⊕ V))
          (F.image Sum.inl ∪ F.image Sum.inr)
        have u2 := card_union_le (Cx.image Sum.inl : Finset (V ⊕ V)) (Cy.image Sum.inr)
        have u3 := card_union_le (F.image Sum.inl : Finset (V ⊕ V)) (F.image Sum.inr)
        have i1 : (Cx.image (Sum.inl : V → V ⊕ V)).card ≤ Cx.card := card_image_le
        have i2 : (Cy.image (Sum.inr : V → V ⊕ V)).card ≤ Cy.card := card_image_le
        have i3 : (F.image (Sum.inl : V → V ⊕ V)).card ≤ F.card := card_image_le
        have i4 : (F.image (Sum.inr : V → V ⊕ V)).card ≤ F.card := card_image_le
        omega
      refine (sum_le_sum fun z _ => entry J1 nn1 w z).trans ?_
      rw [sum_const, nsmul_eq_mul, hmx1]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (rp _).le
    have mass2 : ∀ w, ∑ z ∈ Z2, (Mw W ^ J2) w z ≤ δ := fun w =>
      (sum_biUnion_le' T TP _ fun z => Mw_nonneg hW _ _ _).trans (not_le.1 (ha' w)).le
    have mx10 : 0 ≤ mx1 := mul_nonneg (Nat.cast_nonneg _) (rp _).le
    obtain ⟨m1, h1⟩ := slow_mass_set hW l0 hgap' J1 Z1 mx10 mass1 hs
    obtain ⟨m2, h2⟩ := slow_mass_set hW l0 hgap' J2 Z2 (rp _).le mass2 hs
    have Ql : Q1 W s / l = (n : ℝ) ^ B * Q1 W s := by
      rw [hl, Real.rpow_neg n0.le, div_inv_eq_mul, mul_comm]
    have coef : ∀ (mx : ℝ) (j : ℕ), mx * 4 ^ j * (n : ℝ) ^ B ≤ 1 / 8 →
        mx * 4 ^ j * (Q1 W s / l) ≤ Q1 W s / 8 := by
      intro mx j h
      rw [Ql, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h Q0).trans_eq (by ring)
    have small1 : ∑ z ∈ Z1, (s z - m1) ^ 2 ≤ Q1 W s / 8 := by
      refine h1.trans (coef _ _ ?_)
      have e1 : (n : ℝ) ^ (-(a * J1)) * (n : ℝ) ^ B ≤ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_add n0, ← Real.rpow_neg_one]
        exact mono (by linarith)
      have e2 : ((C1 : ℕ) : ℝ) ≤ n := by exact_mod_cast nC1
      rw [hC1] at e2
      push_cast at e2
      have e3 : mx1 * 4 ^ J1 * (n : ℝ) ^ B
          = ((2 * k + 4 * cD : ℕ) * 4 ^ J1) * ((n : ℝ) ^ (-(a * J1)) * (n : ℝ) ^ B) := by
        rw [hmx1]; ring
      rw [e3]
      refine (mul_le_mul_of_nonneg_left e1 (by positivity)).trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ n0]
      push_cast
      linarith
    have small2 : ∑ z ∈ Z2, (s z - m2) ^ 2 ≤ Q1 W s / 8 := by
      refine h2.trans (coef _ _ ?_)
      have e1 : δ * (n : ℝ) ^ B ≤ (n : ℝ)⁻¹ := by
        rw [hδ, ← Real.rpow_add n0, ← Real.rpow_neg_one]
        exact mono (by linarith)
      have e2 : ((16 * 4 ^ J2 : ℕ) : ℝ) ≤ n := by exact_mod_cast nC2
      push_cast at e2
      have e3 : δ * 4 ^ J2 * (n : ℝ) ^ B = 4 ^ J2 * (δ * (n : ℝ) ^ B) := by ring
      rw [e3]
      refine (mul_le_mul_of_nonneg_left e1 (by positivity)).trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ n0]
      linarith
    -- free arcs
    set F : ι → ℝ := fun p => (s (Sum.inl (o p)) - s (Sum.inr (val (g p)))) ^ 2 with hF
    have split : ∑ p, F p ≤ 20 * κ * Q1 W s + ∑ p ∈ E, F p + ∑ p ∈ T \ E, F p := by
      have h3 : ∀ p, F p ≤ (if p ∈ exits R then (0 : ℝ) else 1) * (s (Sum.inl (o p))
          - s (Sum.inr (val (h₀ p)))) ^ 2 + (if p ∈ E then F p else 0) + (if p ∈ T \ E then F p else 0) := by
        intro p
        have F0 : 0 ≤ F p := sq_nonneg _
        by_cases pE : p ∈ E
        · have pT : p ∉ T \ E := fun c' => (mem_sdiff.1 c').2 pE
          rw [if_pos (hE ▸ pE), if_pos pE, if_neg pT]
          linarith
        by_cases pT : p ∈ T
        · rw [if_neg (hE ▸ pE), if_neg pE, if_pos (mem_sdiff.2 ⟨pT, pE⟩)]
          linarith [sq_nonneg (s (Sum.inl (o p)) - s (Sum.inr (val (h₀ p))))]
        · have pTE : p ∉ T \ E := fun c' => pT (mem_sdiff.1 c').1
          rw [if_neg (hE ▸ pE), if_neg pE, if_neg pTE]
          have eg : g p = h₀ p := by rw [cir.2.2 p (hE ▸ pE), rs.2.2.2.1 p pT]
          simp only [hF, eg]
          linarith
      refine (sum_le_sum fun p _ => h3 p).trans ?_
      rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter]
      refine add_le_add_left (add_le_add_left ?_ _) _
      have h4 := hf' (fun x => s (Sum.inl x)) (fun y => s (Sum.inr y))
      rwa [← Q1_elim] at h4
    have part1 : ∑ p ∈ E, F p ≤ 2 * ∑ z ∈ Z1, (s z - m1) ^ 2 := by
      refine arcs_in_set s m1 Z1 E o (fun p => val (g p)) oi.injOn (vi.comp g.injective).injOn
        (fun p hp => ?_) (fun p hp => ?_)
      · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [Sum.elim_inl, φo]; exact mem_union_left _ hp
      · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [Sum.elim_inr, φv]; exact mem_union_right _ (gex p hp)
    have part2 : ∑ p ∈ T \ E, F p ≤ 2 * ∑ z ∈ Z2, (s z - m2) ^ 2 := by
      refine arcs_in_set s m2 Z2 (T \ E) o (fun p => val (g p)) oi.injOn (vi.comp g.injective).injOn
        (fun p hp => ?_) (fun p hp => ?_)
      · exact mem_biUnion.2 ⟨p, (mem_sdiff.1 hp).1, mem_insert_self _ _⟩
      · refine mem_biUnion.2 ⟨p, (mem_sdiff.1 hp).1, mem_insert_of_mem (mem_image_of_mem _ ?_)⟩
        exact mem_filter.2 ⟨mem_univ _, hP _ _ (cir.2.1 p)⟩
    have part3 : ∑ x ∈ Cx, (s (Sum.inl x) - s (Sum.inr (τ x))) ^ 2 ≤ 2 * ∑ z ∈ Z1, (s z - m1) ^ 2 := by
      refine arcs_in_set s m1 Z1 Cx id τ Function.injective_id.injOn τi (fun x hx => ?_) (fun x hx => ?_)
      · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hx))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (τC x hx)))
    change ∑ p, F p + ∑ x ∈ Cx, (s (Sum.inl x) - s (Sum.inr (τ x))) ^ 2 ≤ _
    linarith
  -- conclusion
  refine (prob_le_add_sum oc.rep.nonneg _ (fun x => Bf x.1) (fun w x => δ ≤ ∑ p ∈ x.2.2, c w p)
    good).trans ?_
  refine (add_le_add free (sum_le_sum fun w _ => act w)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_sum, Nat.cast_add]
  set X : ℝ := (n : ℝ) ^ (D + 1) with hX
  have X8 : 8 ≤ X := by
    refine nR.trans ?_
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact mono (by linarith)
  have gapX : (n : ℝ) ^ D + X ≤ (n : ℝ) ^ (D + 2) := by
    have e1 : (n : ℝ) ^ (D + 2) = X * n := by
      rw [hX, show D + 2 = D + 1 + 1 by ring, Real.rpow_add n0 (D + 1), Real.rpow_one]
    have e2 : (n : ℝ) ^ D ≤ X := mono (by linarith)
    have e3 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ n by linarith) (show 0 ≤ X by linarith)
    linarith
  have eD : 1 ≤ Real.exp ((n : ℝ) ^ D) := Real.one_le_exp (rp _).le
  have tot : Real.exp (-(n : ℝ) ^ (D + 2)) + ((Fintype.card V : ℝ) + Fintype.card V)
      * Real.exp (-(n : ℝ) ^ (D + 2)) ≤ 3 * Real.exp (-X) := by
    have h1 : Real.exp ((n : ℝ) ^ D) * Real.exp (-(n : ℝ) ^ (D + 2)) ≤ Real.exp (-X) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_right (show 1 + ((Fintype.card V : ℝ) + Fintype.card V)
      ≤ 3 * Real.exp ((n : ℝ) ^ D) by linarith) (Real.exp_pos (-(n : ℝ) ^ (D + 2))).le
    linarith
  refine tot.trans ?_
  have q := Real.quadratic_le_exp_of_nonneg (show 0 ≤ X by linarith)
  have eX : (n : ℝ) ^ (-(D + 1)) = X⁻¹ := Real.rpow_neg n0.le _
  rw [eX, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
    le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left X8 (show 0 ≤ X by linarith)
  nlinarith

end Realization.OneClassMain
