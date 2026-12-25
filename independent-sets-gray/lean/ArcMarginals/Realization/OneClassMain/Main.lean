module

public import ArcMarginals.Realization.OneClassMain.Tools
public import ArcMarginals.Realization.OneClassMain.Energy
public import ArcMarginals.Realization.OneClassMain.Reduced

@[expose] public section

/-!
# The one-class theorem

Proof of `OneClassRaw`, hence of `StepOneClass`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClassMain

open Finset Filter Topology ArcMarginals Realization Realization.OneClass Realization.Slicing
  Realization.Reduction Realization.System

set_option maxHeartbeats 3000000 in
/-- **The law of the circuit on the vertices.** -/
theorem oneClassRaw : OneClassRaw := by
  classical
  intro _ hSys a B D ha ha1 hB hD
  obtain ⟨k0, cD, sx, sx0, LC⟩ := level_circuit' hSys a (B + 2) (D + 1) 4 (B + D + 6) ⌈(B + 4) / a⌉₊
    ha ha1 (by linarith) (by linarith) (by norm_num) (by linarith)
  obtain ⟨k, hk, k3⟩ : ∃ k, k0 ≤ k ∧ 3 ≤ k := ⟨max k0 3, le_max_left _ _, le_max_right _ _⟩
  haveI : NeZero k := ⟨by omega⟩
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast k3
  refine ⟨20 * (16 * k) + 2, by positivity, fun nn => ?_⟩
  obtain ⟨εc, hεc, Lm, nm, nv, nc, LC⟩ := LC k hk nn
  obtain ⟨ηr, ηt, ηr0, nr, Red⟩ := reduced a B D ha ha1 hB hD k nn
  obtain ⟨ne, NE⟩ := net_energy a B D ha hD k cD sx (Lm (D + 1) (D + 2)) (16 * k) sx0 (by linarith) nn
  set ρ : ℕ → ℝ := fun n => Real.log (3 * k * Real.log n + 1) / Real.log n with hρ
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ρt : Tendsto ρ atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      simpa using h
    have h2 : Tendsto (fun x : ℝ => 3 * (k : ℝ) * x + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
    have h3 : Tendsto (fun x : ℝ => Real.log (3 * k * x + 1) / (3 * k * x + 1) * (3 * k + x⁻¹)) atTop
        (𝓝 (0 * (3 * k + 0))) :=
      (h1.comp h2).mul (tendsto_inv_atTop_zero.const_add (3 * (k : ℝ)))
    rw [zero_mul] at h3
    have h4 : Tendsto (fun x : ℝ => Real.log (3 * k * x + 1) / x) atTop (𝓝 0) := by
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have : (0 : ℝ) < 3 * k * x + 1 := by positivity
      field_simp
    exact h4.comp hlog
  set ε : ℕ → ℝ := fun n => 6 * k * |εc n| + |ρ n| + 2 * ηr n + (D * k + k + 8) * (n : ℝ)⁻¹ with hε
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have εt : Tendsto ε atTop (𝓝 0) := by
    have := (((hεc.abs.const_mul (6 * (k : ℝ))).add ρt.abs).add (ηt.const_mul 2)).add
      (hinv.const_mul (D * k + k + 8))
    simpa [hε] using this
  set C₁ : ℕ := ⌈2 * D + 3⌉₊ with hC₁
  have ev : ∀ᶠ n : ℕ in atTop, (nc ≤ n ∧ nr ≤ n ∧ ne ≤ n) ∧ (8 ≤ n ∧ 40 * k ≤ n) ∧
      (nn C₁ ≤ n ∧ nv 1 1 ≤ n ∧ nm (D + 1) (D + 2) ≤ n) ∧ |εc n| ≤ 1 / 2 ∧ ηr n ≤ 1 / 2 ∧
      5 ≤ Real.log n := by
    have h1 : ∀ᶠ n : ℕ in atTop, |εc n| ≤ 1 / 2 :=
      (show Tendsto (fun n => |εc n|) atTop (𝓝 0) by simpa using hεc.abs).eventually_le_const (by norm_num)
    filter_upwards [eventually_ge_atTop nc, eventually_ge_atTop nr, eventually_ge_atTop ne,
      eventually_ge_atTop 8, eventually_ge_atTop (40 * k), eventually_ge_atTop (nn C₁),
      eventually_ge_atTop (nv 1 1), eventually_ge_atTop (nm (D + 1) (D + 2)), h1,
      ηt.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), hlog.eventually_ge_atTop 5]
      with n b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    exact ⟨⟨b1, b2, b3⟩, ⟨b4, b5⟩, ⟨b6, b7, b8⟩, b9, b10, b11⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨n₀, ε, εt, fun n hn V _ _ _ W cls hW => ?_⟩
  obtain ⟨⟨cnc, cnr, cne⟩, ⟨n8, nk⟩, ⟨cnn, cnv, cnm⟩, εh, ηh, log5⟩ := hn₀ n hn
  have nR : (8 : ℝ) ≤ n := by exact_mod_cast n8
  have n0 : (0 : ℝ) < n := by linarith
  have n1 : (1 : ℝ) ≤ n := by linarith
  have nkR : 40 * (k : ℝ) ≤ n := by exact_mod_cast nk
  have rp : ∀ z : ℝ, (0 : ℝ) < (n : ℝ) ^ z := fun z => Real.rpow_pos_of_pos n0 z
  have mono : ∀ {p q : ℝ}, p ≤ q → (n : ℝ) ^ p ≤ (n : ℝ) ^ q := fun h =>
    Real.rpow_le_rpow_of_exponent_le n1 h
  have logn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos n0).trans (by linarith)
  have hW2 : Bistochastic₂ W := ⟨hW.bisto.nonneg, hW.bisto.row, hW.bisto.col⟩
  have W0 := hW.bisto.nonneg
  have nD1 : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow n1 (by linarith)
  have cls0 : ∀ i : ZMod 1, classOf cls i = univ := fun i =>
    filter_true_of_mem fun x _ => Subsingleton.elim _ _
  have deg : ∀ (f : V → ℝ), (∀ v, 0 ≤ f v) → ∑ v, f v = 1 → (∀ v, f v ≠ 0 → (n : ℝ) ^ (-D) ≤ f v) →
      ((univ.filter fun v => f v ≠ 0).card : ℝ) ≤ (n : ℝ) ^ D := by
    intro f f0 f1 fl
    have h1 : ((univ.filter fun v => f v ≠ 0).card : ℝ) * (n : ℝ) ^ (-D) ≤ 1 := by
      rw [← nsmul_eq_mul, ← sum_const, ← f1]
      refine (sum_le_sum fun v hv => fl v (mem_filter.1 hv).2).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => f0 v
    rw [Real.rpow_neg n0.le, ← div_eq_mul_inv, div_le_one (rp _)] at h1
    exact h1
  have disp : Dispersed a D 1 nn n W :=
    { row_deg := fun x => deg (W x) (W0 x) (hW.bisto.row x) (hW.floor x)
      col_deg := fun y => deg (fun x => W x y) (fun x => W0 x y) (hW.bisto.col y) fun x => hW.floor x y
      localNorm := fun C hC S T hS hT => by rw [one_mul]; exact hW.localNorm C hC S T hS hT }
  have gap : HasBlockGap W univ univ ((n : ℝ) ^ (-B)) := by
    have h := hW.gap 0
    rwa [cls0, cls0] at h
  have colW : ∀ y, (univ.filter fun x => W x y ≠ 0).card ≤ ⌊(n : ℝ) ^ D⌋₊ := fun y =>
    Nat.le_floor (disp.col_deg y)
  have rowW : ∀ x, (univ.filter fun y => W x y ≠ 0).card ≤ ⌊(n : ℝ) ^ D⌋₊ := fun x =>
    Nat.le_floor (disp.row_deg x)
  set Δ := ⌊(n : ℝ) ^ D⌋₊ with hΔ
  have ΔR : (Δ : ℝ) ≤ (n : ℝ) ^ D := Nat.floor_le (by linarith)
  -- the type is huge
  have huge : (n : ℝ) ^ (2 * D + 3) ≤ Fintype.card V := by
    have h := big_card hW2 ha disp (by omega : 2 ≤ n) cnn
    have h' : (n : ℝ) ^ C₁ ≤ Fintype.card V := by exact_mod_cast h.le
    refine le_trans ?_ h'
    rw [← Real.rpow_natCast (n : ℝ) C₁]
    exact mono (Nat.le_ceil _)
  have huge' : (n : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ) ^ D) ≤ Fintype.card V := by
    refine le_trans ?_ huge
    have e : (n : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ) ^ D) = (n : ℝ) ^ (D + 3) := by
      rw [show D + 3 = D + 1 + 2 by ring, Real.rpow_add n0 (D + 1), Real.rpow_add n0 D, Real.rpow_one,
        Real.rpow_two]
      ring
    rw [e]; exact mono (by linarith)
  have nD0 : (n : ℝ) * 1 ≤ (n : ℝ) * (n : ℝ) ^ D := mul_le_mul_of_nonneg_left nD1 n0.le
  have V2 : (n : ℝ) ^ 2 ≤ Fintype.card V := by
    refine le_trans (le_mul_of_one_le_right (sq_nonneg _) ?_) huge'
    linarith
  -- the pool of contracted arcs
  set T : ℕ := ⌈(n : ℝ) ^ (D + 1)⌉₊ with hT
  have TR : (n : ℝ) ^ (D + 1) ≤ T := Nat.le_ceil _
  have TR2 : (T : ℝ) ≤ 2 * (n : ℝ) ^ (D + 1) := by
    have h := Nat.ceil_lt_add_one (rp (D + 1)).le
    have : (1 : ℝ) ≤ (n : ℝ) ^ (D + 1) := Real.one_le_rpow n1 (by linarith)
    rw [← hT] at h; linarith
  have T0 : 0 < T := Nat.ceil_pos.2 (rp _)
  have poolbig : 2 * (T * k) * (Δ + 1) < Fintype.card V := by
    have e1 : (n : ℝ) ^ (D + 1) * (n : ℝ) ^ D = (n : ℝ) ^ (2 * D + 1) := by
      rw [← Real.rpow_add n0]; congr 1; ring
    have e2 : (n : ℝ) ^ (2 * D + 3) = (n : ℝ) ^ (2 * D + 1) * (n : ℝ) ^ 2 := by
      rw [show 2 * D + 3 = 2 * D + 1 + 2 by ring, Real.rpow_add n0, Real.rpow_two]
    have h1 : (2 * ((T : ℝ) * k) * (Δ + 1)) ≤ 8 * k * (n : ℝ) ^ (2 * D + 1) := by
      have h2 : (Δ : ℝ) + 1 ≤ 2 * (n : ℝ) ^ D := by linarith
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right TR2
        (show (0 : ℝ) ≤ k by positivity)) zero_le_two) h2 (by positivity)
        (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg zero_le_two (rp _).le) (by positivity)))
      refine h3.trans_eq ?_
      rw [← e1]; ring
    have h4 : 8 * (k : ℝ) < (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left nR n0.le
      linarith
    have h5 := mul_lt_mul_of_pos_right h4 (rp (2 * D + 1))
    have : (2 * ((T : ℝ) * k) * (Δ + 1)) < Fintype.card V := by linarith
    exact_mod_cast this
  obtain ⟨X, Y, inj, arc⟩ := exists_arcs hW2 hW.diag colW (T * k) poolbig
  set s := Fintype.card V % k with hs
  have sk : s < k := Nat.mod_lt _ (by omega)
  set f : Fin T → Fin s → Fin (T * k) := fun t i => finProdFinEquiv (t, Fin.castLE sk.le i) with hf
  have finj : ∀ t t' i i', f t i = f t' i' → t = t' ∧ i = i' := by
    intro t t' i i' h
    have := finProdFinEquiv.injective h
    rw [Prod.mk.injEq] at this
    exact ⟨this.1, Fin.castLE_injective _ this.2⟩
  set x : Fin T → Fin s → V := fun t i => X (f t i) with hx
  set y : Fin T → Fin s → V := fun t i => Y (f t i) with hy
  have ends : ∀ t, Ends (x t) (y t) := by
    intro t
    have e : Sum.elim (x t) (y t) = Sum.elim X Y ∘ Sum.map (f t) (f t) := by
      funext z; cases z <;> rfl
    unfold Ends
    rw [e]
    have fi : Function.Injective (f t) := fun i i' h => (finj t t i i' h).2
    exact inj.comp (Sum.map_injective.2 ⟨fi, fi⟩)
  set En : Fin T → Finset V := fun t => univ.image (x t) ∪ univ.image (y t) with hEn
  have bad2 : ∀ u : V, (univ.filter fun t => u ∈ En t).card ≤ 1 := by
    intro u
    have key : ∀ t, u ∈ En t → ∃ i, Sum.elim X Y (Sum.map (f t) (f t) i) = u := by
      intro t h
      rcases mem_union.1 h with h | h
      · obtain ⟨i, -, hi⟩ := mem_image.1 h
        exact ⟨Sum.inl i, hi⟩
      · obtain ⟨i, -, hi⟩ := mem_image.1 h
        exact ⟨Sum.inr i, hi⟩
    refine card_le_one.2 fun t ht t' ht' => ?_
    obtain ⟨i, hi⟩ := key t (mem_filter.1 ht).2
    obtain ⟨i', hi'⟩ := key t' (mem_filter.1 ht').2
    have h := inj (hi.trans hi'.symm)
    rcases i with i | i <;> rcases i' with i' | i' <;> simp only [Sum.map_inl, Sum.map_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;> exact (finj _ _ _ _ h).1
  set errD : ℝ := ε n with herr
  have εn0 : 0 ≤ ε n := by
    simp only [hε]
    have h1 := ηr0 n
    have h2 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 n0.le
    have h3 : 0 ≤ D * k + k + 8 := by
      have : 0 ≤ D * (k : ℝ) := mul_nonneg (by linarith) (by positivity)
      linarith
    have := mul_nonneg h3 h2
    have : 0 ≤ 6 * (k : ℝ) * |εc n| := by positivity
    linarith [abs_nonneg (ρ n)]
  -- one configuration of contracted arcs
  have one : ∀ t : Fin T, ∃ π : Equiv.Perm V → ℝ, CircuitLaw W π ∧
      (∀ σ, π σ ≤ Real.exp (Fintype.card V + ε n * Fintype.card V) * weight W σ) ∧
      (∀ u v, u ∉ En t → v ∉ En t → W u v ≠ 0 →
        |marg π u v - W u v| ≤ (ηr n + 6 * k * |εc n| + (2 * k + 4) * (n : ℝ)⁻¹) * W u v) ∧
      prob π (fun σ => ¬ SlowEnergy W (20 * (16 * k) + 2) σ) ≤ (n : ℝ) ^ (-(D + 1)) := by
    intro t
    have he := ends t
    obtain ⟨W', bi, diag', close, up4, gap', disp', floor'⟩ := Red n cnr V W hW2 hW.diag disp gap hW.size
      hW.floor s sk.le (x t) (y t) he
    set L := Fintype.card V / k with hL
    have cardι : Fintype.card (Piece (y t)) = k * L := by
      have h1 := card_piece he
      have h2 := Nat.div_add_mod (Fintype.card V) k
      rw [← hs, ← hL] at h2
      change Fintype.card (Piece (y t)) = _
      omega
    have cardle : Fintype.card (Piece (y t)) ≤ Fintype.card V := by
      have h1 := card_piece he
      change Fintype.card (Piece (y t)) ≤ _
      omega
    have cardge : (Fintype.card V : ℝ) - k ≤ Fintype.card (Piece (y t)) := by
      have h1 := card_piece he
      have : Fintype.card V ≤ Fintype.card (Piece (y t)) + k := by
        change _ ≤ Fintype.card (Piece (y t)) + k
        omega
      have : (Fintype.card V : ℝ) ≤ Fintype.card (Piece (y t)) + k := by exact_mod_cast this
      linarith
    have W'supp : ∀ p q, W' p q ≠ 0 → W ((ov he) p) q.1 ≠ 0 := fun p q h c => h (by
      have := up4 p q
      rw [c, mul_zero] at this
      exact le_antisymm this (bi.nonneg p q))
    -- packets
    set m := ⌈Real.log n⌉₊ with hm
    have mR : Real.log n ≤ m := Nat.le_ceil _
    have mR2 : (m : ℝ) ≤ Real.log n + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have m0 : 0 < m := Nat.ceil_pos.2 (by linarith)
    have mn : (m : ℝ) ≤ 2 * n := by linarith
    have bigV : (n : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ) ^ D) - k ≤ Fintype.card (Piece (y t)) := by linarith
    have nnD : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ D := by linarith
    have packbig : k * (2 * m + 1) + 2 * (k * (2 * m + 1) * (2 * Δ)) < Fintype.card (Piece (y t)) := by
      have h1 : (k : ℝ) * (2 * m + 1) ≤ 5 * k * n := by
        have := mul_le_mul_of_nonneg_left (show 2 * (m : ℝ) + 1 ≤ 5 * n by linarith)
          (show (0 : ℝ) ≤ k by positivity)
        linarith
      have h2 : 1 + 2 * (2 * (Δ : ℝ)) ≤ 5 * (n : ℝ) ^ D := by linarith
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : (26 : ℝ) * k < (n : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left nR n0.le
        have : (n : ℝ) * 8 ≤ (n : ℝ) ^ 2 := by rw [sq]; exact this
        linarith
      have h5 := mul_lt_mul_of_pos_right h4 (mul_pos n0 (rp D))
      have h6 : (k : ℝ) ≤ (k : ℝ) * ((n : ℝ) * (n : ℝ) ^ D) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      have : (k : ℝ) * (2 * m + 1) + 2 * (k * (2 * m + 1) * (2 * Δ)) < Fintype.card (Piece (y t)) := by
        have e : (k : ℝ) * (2 * m + 1) + 2 * (k * (2 * m + 1) * (2 * Δ))
            = (k * (2 * m + 1)) * (1 + 2 * (2 * (Δ : ℝ))) := by ring
        rw [e]
        linarith
      exact_mod_cast this
    have mL : m ≤ L := by
      have h1 : k * m ≤ k * L := by
        rw [← cardι]
        refine le_trans ?_ packbig.le
        exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    set adj : (Piece (y t)) → (Piece (y t)) → Prop := fun p q => W' p q ≠ 0 ∨ W' q p ≠ 0 with hadj
    have adjdeg : ∀ p, (univ.filter fun q => adj p q).card ≤ 2 * Δ := by
      intro p
      have sub : (univ.filter fun q => adj p q) ⊆ (univ.filter fun q => W' p q ≠ 0) ∪
          (univ.filter fun q => W' q p ≠ 0) := by
        intro q hq
        rcases (mem_filter.1 hq).2 with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
      have h1 : (univ.filter fun q => W' p q ≠ 0).card ≤ Δ := by
        refine le_trans (card_le_card_of_injOn Subtype.val (fun q hq => ?_) Subtype.val_injective.injOn)
          (rowW ((ov he) p))
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq ⊢
        exact W'supp p q hq
      have h2 : (univ.filter fun q => W' q p ≠ 0).card ≤ Δ := by
        refine le_trans (card_le_card_of_injOn (ov he) (fun q hq => ?_) (ov_inj he).injOn) (colW p.1)
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq ⊢
        exact W'supp q p hq
      have := (card_le_card sub).trans (card_union_le _ _)
      omega
    obtain ⟨G, Gm, grp, hdiv, gsize, gind⟩ := exists_packets (ι := Piece (y t)) (k := k) (L := L) (m := m)
      (Δ := 2 * Δ) (by omega) m0 cardι mL adj (fun _ _ h => h.symm) (fun p h => by
        rcases h with h | h <;> exact h (diag' p)) (fun p => by convert adjdeg p) packbig
    have gsize' : ∀ g, (Fintype.card (Mem grp g) : ℝ) ≤ 3 * k * Real.log n := by
      intro g
      have h1 : (Fintype.card (Mem grp g) : ℝ) ≤ k * (2 * m + 1) := by exact_mod_cast gsize g
      have h2 := mul_le_mul_of_nonneg_left (show 2 * (m : ℝ) + 1 ≤ 3 * Real.log n by linarith)
        (show (0 : ℝ) ≤ k by positivity)
      linarith
    -- the graph
    let Γ : SimpleGraph (Piece (y t)) :=
      { Adj := fun p q => p ≠ q ∧ ∃ u v, (pc he) u = p ∧ (pc he) v = q ∧ (W u v ≠ 0 ∨ W v u ≠ 0)
        symm := ⟨fun p q ⟨h, u, v, hu, hv, hw⟩ => ⟨h.symm, v, u, hv, hu, hw.symm⟩⟩
        loopless := ⟨fun p h => h.1 rfl⟩ }
    have Γdeg : ∀ p, (Nat.card {q // Γ.Adj p q} : ℝ) ≤ (n : ℝ) ^ (D + 1 + 1) := by
      intro p
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      set F := univ.filter fun v => (pc he) v = p with hF
      set N : V → Finset (Piece (y t)) := fun u =>
        ((univ.filter fun v => W u v ≠ 0) ∪ (univ.filter fun v => W v u ≠ 0)).image (pc he) with hN
      have sub : (univ.filter fun q => Γ.Adj p q) ⊆ F.biUnion N := by
        intro q hq
        obtain ⟨-, u, v, hu, hv, hw⟩ := (mem_filter.1 hq).2
        refine mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩, mem_image.2 ⟨v, ?_, hv⟩⟩
        rcases hw with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
      have Nc : ∀ u, (N u).card ≤ 2 * Δ := fun u => by
        refine card_image_le.trans ((card_union_le _ _).trans ?_)
        have := rowW u
        have := colW u
        omega
      have h1 : (univ.filter fun q => Γ.Adj p q).card ≤ 2 * (2 * Δ) :=
        (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ fun u _ => Nc u).trans
          (Nat.mul_le_mul_right _ (pc_fiber he p)))
      have h2 : ((univ.filter fun q => Γ.Adj p q).card : ℝ) ≤ 2 * (2 * (Δ : ℝ)) := by exact_mod_cast h1
      have e : (n : ℝ) ^ (D + 1 + 1) = (n : ℝ) ^ D * (n : ℝ) ^ 2 := by
        rw [show D + 1 + 1 = D + 2 by ring, Real.rpow_add n0, Real.rpow_two]
      have h3 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have := mul_le_mul nR nR (by norm_num) n0.le
        rw [sq]; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (rp D).le
      rw [e]; linarith
    have Γcont : ∀ p q, W' p q ≠ 0 → Γ.Adj p q := by
      intro p q h
      refine ⟨fun c => h (by rw [c, diag']), (ov he) p, q.1, pc_ov he p, pc_val he q, Or.inl (W'supp p q h)⟩
    have sizeι : Real.log (Fintype.card (Piece (y t))) ≤ (n : ℝ) ^ (D + 1) := by
      refine le_trans ?_ (hW.size.trans (mono (by linarith)))
      rcases Nat.eq_zero_or_pos (Fintype.card (Piece (y t))) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := V))
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast cardle)
    obtain ⟨q, q0, q1, dens, tv, outc⟩ := LC n cnc (Piece (y t)) (Fin G) W' Γ grp hdiv bi disp' gap' sizeι gsize'
      (fun p r h => gind p r (Or.inl h)) Γdeg Γcont floor'
    haveI : Nonempty ((Piece (y t)) → (Piece (y t)) → ℝ) := ⟨fun _ _ => 0⟩
    haveI : Nonempty (Equiv.Perm (Piece (y t)) → ℝ) := ⟨fun _ => 0⟩
    have outc' : ∀ ω, q ω ≠ 0 → ∃ (P : (Piece (y t)) → (Piece (y t)) → ℝ) (ν : Equiv.Perm (Piece (y t)) → ℝ),
        (∀ p r, |P p r - (if lev hdiv ω r = lev hdiv ω p + 1 then k * W' p r else 0)|
          ≤ εc n * (k * W' p r)) ∧ (∀ p r, P p r ≠ 0 → lev hdiv ω r = lev hdiv ω p + 1) ∧
        PieceLaw P (εc n) (4 * (n : ℝ) ^ (-(B + D + 6))) ν ∧
        NetData P Γ ⌈(B + 4) / a⌉₊ cD n (B + D + 6) sx Lm nm ν := by
      intro ω hω
      obtain ⟨P, h1, h2, ν, h3, h4⟩ := outc ω hω
      exact ⟨P, ν, h1, h2, h3, h4⟩
    choose! P ν hclose hPlev hlaw hnet using outc'
    set νb : Equiv.Perm (Piece (y t)) → ℝ := fun τ => ∑ ω, q ω * ν ω τ with hνb
    set π : Equiv.Perm V → ℝ := push (lift he) νb with hπ
    have ιne : Nonempty (Piece (y t)) := by
      refine Fintype.card_pos_iff.1 ?_
      exact lt_of_le_of_lt (Nat.zero_le _) packbig
    have νnn : ∀ ω, q ω ≠ 0 → ∀ τ, 0 ≤ ν ω τ := fun ω h => (hlaw ω h).law.nonneg
    have νbnn : ∀ τ, 0 ≤ νb τ := fun τ => sum_nonneg fun ω _ => by
      rcases eq_or_ne (q ω) 0 with h | h
      · simp [h]
      · exact mul_nonneg (q0 ω) (νnn ω h τ)
    have νbsum : ∑ τ, νb τ = 1 := by
      simp only [hνb]
      rw [sum_comm, ← q1]
      refine sum_congr rfl fun ω _ => ?_
      rcases eq_or_ne (q ω) 0 with h | h
      · simp [h]
      · rw [← mul_sum, (hlaw ω h).law.sum_one, mul_one]
    -- what a circuit in the support looks like
    have sup : ∀ ω, q ω ≠ 0 → ∀ τ, ν ω τ ≠ 0 → IsCircuit τ ∧ ∀ p, P ω p (τ p) ≠ 0 := fun ω h τ hτ =>
      (hlaw ω h).law.supp τ hτ
    have PW' : ∀ ω, q ω ≠ 0 → ∀ p r, P ω p r ≠ 0 → W' p r ≠ 0 := by
      intro ω h p r hp hw
      have := hclose ω h p r
      rw [hw, mul_zero, mul_zero, if_pos (hPlev ω h p r hp), sub_zero] at this
      exact hp (abs_nonpos_iff.1 this)
    have Pabs : ∀ ω, q ω ≠ 0 → ∀ p r, |P ω p r| ≤ (1 + |εc n|) * (k * W' p r) := by
      intro ω h p r
      have kW : 0 ≤ (k : ℝ) * W' p r := mul_nonneg (by positivity) (bi.nonneg _ _)
      have h1 := hclose ω h p r
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self (εc n)) kW
      have h3 : |(if lev hdiv ω r = lev hdiv ω p + 1 then k * W' p r else 0)| ≤ k * W' p r := by
        split_ifs
        · rw [abs_of_nonneg kW]
        · rw [abs_zero]; exact kW
      have := abs_sub_abs_le_abs_sub (P ω p r) (if lev hdiv ω r = lev hdiv ω p + 1 then k * W' p r else 0)
      linarith
    have law : CircuitLaw W π := by
      refine ⟨fun σ => sum_nonneg fun τ _ => by split_ifs <;> first | exact le_rfl | exact νbnn τ,
        (sum_push _ _).trans νbsum, fun σ hσ => ?_⟩
      obtain ⟨τ, rfl, hτ⟩ := push_ne_zero hσ
      obtain ⟨ω, -, hω⟩ := exists_ne_zero_of_sum_ne_zero hτ
      have hq : q ω ≠ 0 := left_ne_zero_of_mul hω
      obtain ⟨circ, arcs⟩ := sup ω hq τ (right_ne_zero_of_mul hω)
      refine ⟨lift_circuit he circ, fun v => ?_⟩
      obtain ⟨z, rfl⟩ := (vEquiv he).surjective v
      by_cases c : vEquiv he z ∈ univ.image (x t)
      · obtain ⟨i, -, hi⟩ := mem_image.1 c
        rw [← hi, lift_x]
        exact arc _
      · obtain ⟨p, hp⟩ := ov_cover he _ c
        rw [← hp, lift_ov]
        exact W'supp p (τ p) (PW' ω hq _ _ (arcs p))
    refine ⟨π, law, fun σ => ?_, fun u v hu hv hW0 => ?_, ?_⟩
    · -- density
      have w0σ : 0 ≤ weight W σ := prod_nonneg fun _ _ => W0 _ _
      by_cases hσ : π σ = 0
      · rw [hσ]; exact mul_nonneg (Real.exp_pos _).le w0σ
      obtain ⟨τ, rfl, hτ⟩ := push_ne_zero hσ
      rw [hπ, push_apply (lift_inj he)]
      obtain ⟨ω1, -, hω1⟩ := exists_ne_zero_of_sum_ne_zero hτ
      have circ : IsCircuit τ := (sup ω1 (left_ne_zero_of_mul hω1) τ (right_ne_zero_of_mul hω1)).1
      set N : ℝ := (Fintype.card (Piece (y t)) : ℝ) with hN
      have N0 : 0 ≤ N := by positivity
      set Pw : ℝ := ∏ p, W' p (τ p) with hPw
      have Pw0 : 0 ≤ Pw := prod_nonneg fun _ _ => bi.nonneg _ _
      set A : ℝ := Real.exp ((1 + 2 * |εc n|) * N) * (k : ℝ) ^ Fintype.card (Piece (y t)) * Pw with hA
      have A0 : 0 ≤ A := mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) Pw0
      set S : Finset (levelProd grp k hdiv).Outcome :=
        univ.filter fun ω => ∀ p, lev hdiv ω (τ p) = lev hdiv ω p + 1 with hS
      set c0 : ℝ := Real.exp (|εc n| * N) * w0 grp k with hc0
      have w00 : 0 ≤ w0 grp k := prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
      have c00 : 0 ≤ c0 := mul_nonneg (Real.exp_pos _).le w00
      have each : ∀ ω, q ω * ν ω τ ≤ if ω ∈ S then c0 * A else 0 := by
        intro ω
        have R0 : 0 ≤ if ω ∈ S then c0 * A else 0 := by
          split_ifs; exacts [mul_nonneg c00 A0, le_rfl]
        rcases eq_or_ne (q ω) 0 with h | h
        · rw [h, zero_mul]; exact R0
        rcases eq_or_ne (ν ω τ) 0 with h' | h'
        · rw [h', mul_zero]; exact R0
        obtain ⟨-, arcs⟩ := sup ω h τ h'
        have mem : ω ∈ S := mem_filter.2 ⟨mem_univ _, fun p => hPlev ω h _ _ (arcs p)⟩
        rw [if_pos mem]
        have h1 : q ω ≤ c0 := by
          refine (dens ω).trans ?_
          rw [weight_eq hdiv]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_right (le_abs_self _) N0)) w00
        have h2 : ν ω τ ≤ A := by
          refine ((hlaw ω h).density τ).trans ?_
          have h3 : ∏ p, P ω p (τ p) ≤ Real.exp (|εc n| * N) * (k : ℝ) ^ Fintype.card (Piece (y t)) * Pw := by
            have h4 : ∀ p, |P ω p (τ p)| ≤ Real.exp |εc n| * k * W' p (τ p) := fun p => by
              refine (Pabs ω h p (τ p)).trans ?_
              rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
                (bi.nonneg _ _)
              rw [add_comm]; exact Real.add_one_le_exp _
            refine (le_abs_self _).trans ?_
            rw [abs_prod]
            refine (Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) fun p _ => h4 p).trans_eq ?_
            rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, ← Real.exp_nat_mul,
              mul_comm (Fintype.card (Piece (y t)) : ℝ)]
          have h5 : Real.exp ((1 + εc n) * N) ≤ Real.exp ((1 + |εc n|) * N) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (add_le_add_right (le_abs_self _) _) N0)
          refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
          refine (mul_le_mul_of_nonneg_right h5 (mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (by positivity)) Pw0)).trans_eq ?_
          rw [hA, show (1 + 2 * |εc n|) * N = (1 + |εc n|) * N + |εc n| * N by ring, Real.exp_add]
          ring
        exact mul_le_mul h1 h2 (νnn ω h τ) c00
      have sum1 : νb τ ≤ k * (c0 * A) := by
        refine (sum_le_sum fun ω _ => each ω).trans ?_
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg c00 A0)
        exact_mod_cast card_compatible hdiv circ S fun ω hω => (mem_filter.1 hω).2
      -- the level density
      have countG : Fintype.card (Fin G) * k * m ≤ Fintype.card (Piece (y t)) := by
        rw [Fintype.card_fin, cardι, Nat.mul_comm G k, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ Gm
      have T00 : 0 ≤ 3 * (k : ℝ) * Real.log n := mul_nonneg (by positivity) (by linarith)
      have wk : w0 grp k * (k : ℝ) ^ Fintype.card (Piece (y t)) ≤ Real.exp (|ρ n| * N) := by
        have h := w0_le (grp := grp) (k := k) (m := m) hdiv gsize' T00 countG
        rw [pow_zero, mul_one] at h
        refine h.trans ?_
        have pos : 0 < 3 * (k : ℝ) * Real.log n + 1 := by linarith
        rw [← Real.exp_log pos, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have lg : Real.log (3 * k * Real.log n + 1) = ρ n * Real.log n := by
          simp only [hρ]
          rw [div_mul_cancel₀]
          linarith
        have lg0 : 0 ≤ Real.log (3 * k * Real.log n + 1) := Real.log_nonneg (by linarith)
        have ρ0 : 0 ≤ ρ n := div_nonneg lg0 (by linarith)
        have h1 : ((Fintype.card (Fin G) * k : ℕ) : ℝ) * Real.log n ≤ N := by
          have h2 : ((Fintype.card (Fin G) * k : ℕ) : ℝ) * m ≤ N := by
            rw [hN]; exact_mod_cast countG
          exact le_trans (mul_le_mul_of_nonneg_left mR (Nat.cast_nonneg _)) h2
        rw [abs_of_nonneg ρ0, lg]
        have := mul_le_mul_of_nonneg_left h1 ρ0
        linarith
      -- the arcs of the pieces and of the vertices
      have PwW : Pw ≤ Real.exp (ηr n * N) * ∏ p, W ((ov he) p) (τ p).1 := by
        have h1 : ∀ p, W' p (τ p) ≤ Real.exp (ηr n) * W ((ov he) p) (τ p).1 := by
          intro p
          have w := W0 ((ov he) p) (τ p).1
          rcases eq_or_ne p (τ p) with h | h
          · rw [← h, diag']; exact mul_nonneg (Real.exp_pos _).le (W0 _ _)
          · have c := (abs_le.1 (close p (τ p) h)).2
            refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (ηr n)) w)
            linarith
        refine (Finset.prod_le_prod₀ (fun p _ => bi.nonneg _ _) fun p _ => h1 p).trans_eq ?_
        rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_nat_mul, mul_comm (Fintype.card (Piece (y t)) : ℝ)]
      have WW : ∏ p, W ((ov he) p) (τ p).1 ≤ Real.exp (D * k * Real.log n) * weight W (lift he τ) := by
        have split : weight W (lift he τ) = (∏ p, W ((ov he) p) (τ p).1) * ∏ i, W (x t i) (y t i) := by
          unfold weight
          rw [prod_vertices he]
          simp only [lift_x]
          congr 1
          exact prod_congr rfl fun p _ => by rw [lift_ov]
        have low : ((n : ℝ) ^ (-D)) ^ s ≤ ∏ i, W (x t i) (y t i) := by
          have h := Finset.prod_le_prod₀ (s := (univ : Finset (Fin s)))
            (f := fun _ => (n : ℝ) ^ (-D)) (g := fun i => W (x t i) (y t i))
            (fun _ _ => (rp _).le) fun i _ => hW.floor _ _ (arc _)
          rwa [prod_const, card_univ, Fintype.card_fin] at h
        have big : 1 ≤ Real.exp (D * k * Real.log n) * ((n : ℝ) ^ (-D)) ^ s := by
          have e : ((n : ℝ) ^ (-D)) ^ s = Real.exp ((s : ℝ) * (Real.log n * -D)) := by
            rw [Real.rpow_def_of_pos n0, ← Real.exp_nat_mul]
          rw [e, ← Real.exp_add]
          refine Real.one_le_exp ?_
          have sk' : (s : ℝ) ≤ k := by exact_mod_cast sk.le
          have := mul_le_mul_of_nonneg_right sk' (show 0 ≤ Real.log n * D from
            mul_nonneg (by linarith) (by linarith))
          linarith
        have p0 : 0 ≤ ∏ p, W ((ov he) p) (τ p).1 := prod_nonneg fun _ _ => W0 _ _
        rw [split]
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low p0)
          (Real.exp_pos (D * k * Real.log n)).le
        have h2 := mul_le_mul_of_nonneg_right big p0
        linarith
      have total : νb τ ≤ Real.exp (Real.log k + |εc n| * N + |ρ n| * N + (1 + 2 * |εc n|) * N + ηr n * N
          + D * k * Real.log n) * weight W (lift he τ) := by
        refine sum1.trans ?_
        have e1 : (k : ℝ) * (c0 * A) = k * Real.exp (|εc n| * N) * Real.exp ((1 + 2 * |εc n|) * N)
            * (w0 grp k * (k : ℝ) ^ Fintype.card (Piece (y t))) * Pw := by
          rw [hc0, hA]; ring
        have h1 := mul_le_mul wk (PwW.trans (mul_le_mul_of_nonneg_left WW (Real.exp_pos _).le)) Pw0
          (Real.exp_pos _).le
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k : ℝ) * Real.exp (|εc n| * N)
          * Real.exp ((1 + 2 * |εc n|) * N) from mul_nonneg (mul_nonneg (by positivity)
            (Real.exp_pos _).le) (Real.exp_pos _).le)
        rw [e1]
        refine le_trans (le_of_eq (by ring)) (h2.trans_eq ?_)
        have ek : (k : ℝ) = Real.exp (Real.log k) := (Real.exp_log (by linarith)).symm
        conv_lhs => arg 1; arg 1; arg 1; rw [ek]
        simp only [Real.exp_add]
        ring
      refine total.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) w0σ)
      have NV : N ≤ Fintype.card V := by rw [hN]; exact_mod_cast cardle
      set M : ℝ := (Fintype.card V : ℝ) with hM
      have M0 : 0 ≤ M := by positivity
      have coef : 0 ≤ 3 * |εc n| + |ρ n| + ηr n := by
        have := ηr0 n
        positivity
      have h1 := mul_le_mul_of_nonneg_left NV (show 0 ≤ 1 + (3 * |εc n| + |ρ n| + ηr n) by linarith)
      have h2 : Real.log k + D * k * Real.log n ≤ (D * k + k) * (n : ℝ)⁻¹ * M := by
        have a1 : Real.log k ≤ k * n := by
          have := (Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by linarith))
          have := le_mul_of_one_le_right (show (0 : ℝ) ≤ k by positivity) n1
          linarith
        have a2 : D * k * Real.log n ≤ D * k * n :=
          mul_le_mul_of_nonneg_left logn (mul_nonneg (by linarith) (by positivity))
        have a3 : (n : ℝ) ≤ (n : ℝ)⁻¹ * M := by
          rw [inv_mul_eq_div, le_div_iff₀ n0, ← sq]
          exact V2
        have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ D * k + k by
          have : 0 ≤ D * (k : ℝ) := mul_nonneg (by linarith) (by positivity)
          linarith)
        linarith
      have h3 : (3 * |εc n| + |ρ n| + ηr n) + (D * k + k) * (n : ℝ)⁻¹ ≤ ε n := by
        simp only [hε]
        have a1 := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ 6 * k by linarith) (abs_nonneg (εc n))
        have a2 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 n0.le
        have := ηr0 n
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 M0
      linarith
    · -- marginals
      have huv : u ∉ univ.image (x t) ∧ v ∉ univ.image (y t) := by
        exact ⟨fun c => hu (mem_union_left _ c), fun c => hv (mem_union_right _ c)⟩
      obtain ⟨p, hp⟩ := ov_cover he u huv.1
      set r : (Piece (y t)) := ⟨v, huv.2⟩ with hr
      have e1 : marg π u v = prob νb (fun τ => τ p = r) := by
        unfold marg
        rw [hπ, prob_push]
        congr 1
        funext τ
        rw [← hp, lift_ov]
        exact propext ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
      have e2 : prob νb (fun τ => τ p = r) = ∑ ω, q ω * marg (ν ω) p r := prob_mix q ν _
      set I : (levelProd grp k hdiv).Outcome → Prop := fun ω => lev hdiv ω r = lev hdiv ω p + 1 with hI
      have W'0 := bi.nonneg p r
      set τ0 : ℝ := 4 * (n : ℝ) ^ (-(B + D + 6)) with hτ0
      have bound : ∀ ω, q ω ≠ 0 → |marg (ν ω) p r - (if I ω then k * W' p r else 0)|
          ≤ 3 * |εc n| * (k * W' p r) + τ0 := by
        intro ω h
        have kW : 0 ≤ (k : ℝ) * W' p r := mul_nonneg (by positivity) W'0
        have h1 := (hlaw ω h).marginal p r
        have h2 := hclose ω h p r
        have h3 := Pabs ω h p r
        have h4 : εc n * P ω p r ≤ |εc n| * (2 * (k * W' p r)) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (by linarith) kW
        have h5 : |P ω p r - (if I ω then k * W' p r else 0)| ≤ |εc n| * (k * W' p r) :=
          h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) kW)
        have tri := abs_sub_le (marg (ν ω) p r) (P ω p r) (if I ω then k * W' p r else 0)
        linarith
      have avg : |∑ ω, q ω * marg (ν ω) p r - (k * W' p r) * (levelProd grp k hdiv |> fun _ => prob q I)|
          ≤ 3 * |εc n| * (k * W' p r) + τ0 := by
        have e3 : (k * W' p r) * prob q I = ∑ ω, q ω * (if I ω then k * W' p r else 0) := by
          unfold prob
          rw [mul_sum]
          refine sum_congr rfl fun ω _ => ?_
          split_ifs <;> ring
        change |∑ ω, q ω * marg (ν ω) p r - (k * W' p r) * prob q I| ≤ _
        rw [e3, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum (g := fun ω => q ω * (3 * |εc n| * (k * W' p r) + τ0)) fun ω _ => ?_).trans_eq
          (by rw [← sum_mul, q1, one_mul])
        rw [← mul_sub, abs_mul, abs_of_nonneg (q0 ω)]
        rcases eq_or_ne (q ω) 0 with h | h
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (bound ω h) (q0 ω)
      have lvl : |(k * W' p r) * prob q I - W' p r| ≤ k * (n : ℝ)⁻¹ * W' p r := by
        rcases eq_or_ne (W' p r) 0 with h | h
        · rw [h]; simp
        have gne : grp p ≠ grp r := gind p r (Or.inl h)
        have h1 := tv 1 1 cnv {grp p, grp r} I (by
          rw [Real.rpow_one]
          have : ({grp p, grp r} : Finset (Fin G)).card ≤ 2 := card_le_two
          have : (({grp p, grp r} : Finset (Fin G)).card : ℝ) ≤ 2 := by exact_mod_cast this
          linarith) (fun ω ω' hω => by
          have a1 : lev hdiv ω p = lev hdiv ω' p := by
            unfold lev; rw [show ω (grp p) = ω' (grp p) from hω _ (mem_insert_self _ _)]
          have a2 : lev hdiv ω r = lev hdiv ω' r := by
            unfold lev
            rw [show ω (grp r) = ω' (grp r) from hω _ (mem_insert_of_mem (mem_singleton_self _))]
          simp only [hI, a1, a2])
        have h2 : (levelProd grp k hdiv).prob I = 1 / k := by
          have e : I = fun ω => lev hdiv ω r - lev hdiv ω p = 1 := by
            funext ω
            exact propext ⟨fun h => by rw [h]; ring, fun h => by linear_combination h⟩
          rw [e]
          exact prob_lev_diff hdiv p r gne 1
        rw [h2, Real.rpow_neg_one] at h1
        have e : (k * W' p r) * prob q I - W' p r = (k * W' p r) * (prob q I - 1 / k) := by
          have : (k : ℝ) ≠ 0 := by positivity
          field_simp
        have kW : 0 ≤ (k : ℝ) * W' p r := mul_nonneg (by positivity) W'0
        rw [e, abs_mul, abs_of_nonneg kW]
        exact (mul_le_mul_of_nonneg_left h1 kW).trans_eq (by ring)
      have pr : p ≠ r := by
        intro c
        apply hW0
        have h1 : (pc he) u = p := by rw [← hp]; exact pc_ov he p
        have h2 : (pc he) v = r := pc_val he r
        -- then `u` is the exit and `v` the entrance of the same piece
        by_cases cc : ∃ i, cpc he i = p
        · obtain ⟨i, hi⟩ := cc
          refine absurd ?_ hv
          have : v = x t i := by
            have := congrArg Subtype.val (hi.trans c)
            exact this.symm
          exact mem_union_left _ (this ▸ mem_image_of_mem _ (mem_univ i))
        · rw [ov_free he cc] at hp
          have : u = v := hp.symm.trans (congrArg Subtype.val c)
          rw [this]; exact hW.diag v
      have cl : |W' p r - W u v| ≤ ηr n * W u v := by
        have h := close p r pr
        rwa [hp] at h
      have Wuv := W0 u v
      have W'le : W' p r ≤ 2 * W u v := by
        have h := (abs_le.1 cl).2
        have := mul_le_mul_of_nonneg_right (show ηr n ≤ 1 by linarith) Wuv
        linarith
      have τle : τ0 ≤ 4 * (n : ℝ)⁻¹ * W u v := by
        have fl := hW.floor u v hW0
        have h1 : (n : ℝ) ^ (-(B + D + 6)) ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ (-D) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add n0]
          exact mono (by linarith)
        have h2 := mul_le_mul_of_nonneg_left fl (show 0 ≤ (n : ℝ)⁻¹ from inv_nonneg.2 n0.le)
        rw [hτ0]; linarith
      rw [e1, e2]
      change |∑ ω, q ω * marg (ν ω) p r - (k * W' p r) * prob q I| ≤ _ at avg
      have tri1 := abs_sub_le (∑ ω, q ω * marg (ν ω) p r) ((k * W' p r) * prob q I) (W' p r)
      have tri2 := abs_sub_le (∑ ω, q ω * marg (ν ω) p r) (W' p r) (W u v)
      have h1 : (3 * |εc n| * k + k * (n : ℝ)⁻¹) * W' p r
          ≤ (3 * |εc n| * k + k * (n : ℝ)⁻¹) * (2 * W u v) := by
        refine mul_le_mul_of_nonneg_left W'le (add_nonneg (by positivity) ?_)
        exact mul_nonneg (by positivity) (inv_nonneg.2 n0.le)
      linarith
    · -- energy
      rw [hπ, prob_push]
      rw [show prob νb (fun τ => ¬ SlowEnergy W (20 * (16 * k) + 2) (lift he τ))
          = ∑ ω, q ω * prob (ν ω) (fun τ => ¬ SlowEnergy W (20 * (16 * k) + 2) (lift he τ))
        from prob_mix q ν _]
      refine (sum_le_sum (g := fun ω => q ω * (n : ℝ) ^ (-(D + 1))) fun ω _ => ?_).trans_eq
        (by rw [← sum_mul, q1, one_mul])
      rcases eq_or_ne (q ω) 0 with hω | hω
      · simp [hω]
      refine mul_le_mul_of_nonneg_left ?_ (q0 ω)
      obtain ⟨Ω, _, q', R, Ps, μ, J, H, q'0, q'1, net, transfer⟩ := hnet ω hω
      refine transfer _ _ fun ω' hω' => ?_
      obtain ⟨ball, ⟨e, e0, e1, oc⟩, mc, Psupp⟩ := net ω' hω'
      set τc : V → V := fun v => if h : ∃ i, x t i = v then y t h.choose else v with hτc
      have τx : ∀ i, τc (x t i) = y t i := by
        intro i
        have h : ∃ j, x t j = x t i := ⟨i, rfl⟩
        simp only [hτc, dif_pos h]
        rw [x_inj he h.choose_spec]
      have hPs : ∀ p r, Ps ω' p r ≤ (16 * k) * W ((ov he) p) r.1 := by
        intro p r
        have w := W0 ((ov he) p) r.1
        rcases eq_or_ne (Ps ω' p r) 0 with h | h
        · rw [h]; exact mul_nonneg (by positivity) w
        have h1 := (abs_le.1 (oc.close p r (Psupp _ _ h).1 (Psupp _ _ h).2)).2
        have h2 := Pabs ω hω p r
        have h3 : e * P ω p r ≤ |P ω p r| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_of_nonneg e0]
          exact mul_le_of_le_one_left (abs_nonneg _) e1
        have h4 : (1 + |εc n|) * (k * W' p r) ≤ 2 * (k * (4 * W ((ov he) p) r.1)) := by
          refine mul_le_mul (by linarith) ?_ (mul_nonneg (by positivity) (bi.nonneg _ _)) zero_le_two
          exact mul_le_mul_of_nonneg_left (up4 p r) (by positivity)
        have h5 := le_abs_self (P ω p r)
        linarith
      have key := NE n cne V (Piece (y t)) W (ov he) Subtype.val (pc he) (univ.image (x t)) (univ.image (y t)) τc Γ hW2 disp gap
        hW.size (ov_inj he) Subtype.val_injective (pc_ov he) (pc_val he) (pc_fiber he)
        (card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact sk.le))
        (card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact sk.le))
        (fun v hv => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 hv
          rw [τx]; exact mem_image_of_mem _ (mem_univ i))
        (fun v hv w hw h => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 hv
          obtain ⟨j, -, rfl⟩ := mem_image.1 hw
          rw [τx, τx] at h
          rw [y_inj he h])
        (fun u v h => by
          rcases eq_or_ne ((pc he) u) ((pc he) v) with c | c
          · exact Or.inl c
          · exact Or.inr ⟨c, u, v, rfl, rfl, Or.inl h⟩)
        (R ω') (P ω) (Ps ω') (μ ω') (J ω') (H ω') e oc ball
        (fun d hd A h1 h2 => mc (D + 1) (D + 2) cnm d hd A h1 h2) hPs
        (fun p r h => W'supp p r (PW' ω hω p r h))
      refine le_trans (le_of_eq ?_) key
      congr 1
      funext z
      refine congrArg Not (propext ?_)
      unfold SlowEnergy
      refine forall₂_congr fun s' _ => ?_
      have e : ∑ v, (s' (Sum.inl v) - s' (Sum.inr (lift he (H ω' z.2.1) v))) ^ 2
          = arcEnergy (ov he) Subtype.val (univ.image (x t)) τc s' (H ω' z.2.1) := by
        unfold arcEnergy
        rw [sum_vertices he]
        congr 1
        · exact sum_congr rfl fun p _ => by rw [lift_ov]
        · rw [sum_image fun _ _ _ _ h => x_inj he h]
          exact sum_congr rfl fun i _ => by rw [lift_x, τx]
      rw [e]
  -- average over the configurations
  choose πt law dens marg_t rare using one
  have TT : (0 : ℝ) < T := by exact_mod_cast T0
  set π : Equiv.Perm V → ℝ := fun σ => ∑ t, (T : ℝ)⁻¹ * πt t σ with hπ
  have Tsum : ∑ _t : Fin T, (T : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ TT.ne']
  have Ti : (0 : ℝ) ≤ (T : ℝ)⁻¹ := inv_nonneg.2 TT.le
  have mix : ∀ E, prob π E = ∑ t, (T : ℝ)⁻¹ * prob (πt t) E := fun E => prob_mix _ _ _
  have plaw : CircuitLaw W π := by
    refine ⟨fun σ => sum_nonneg fun t _ => mul_nonneg Ti ((law t).nonneg σ), ?_, fun σ h => ?_⟩
    · simp only [hπ]
      rw [sum_comm]
      simp only [← mul_sum, (law _).sum_one, mul_one]
      exact Tsum
    · obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero h
      exact (law t).supp σ (right_ne_zero_of_mul ht)
  refine ⟨π, plaw, fun σ => ?_, fun u v => ?_, ?_⟩
  · refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (dens t σ) Ti).trans_eq ?_
    rw [← sum_mul, Tsum, one_mul]
  · have Wuv := W0 u v
    have m0 : ∀ t, W u v = 0 → marg (πt t) u v = 0 := by
      intro t h
      refine sum_eq_zero fun σ _ => ?_
      split_ifs with c
      · by_contra hσ
        exact ((law t).supp σ hσ).2 u (c ▸ h)
      · rfl
    have e : marg π u v - W u v = ∑ t, (T : ℝ)⁻¹ * (marg (πt t) u v - W u v) := by
      unfold marg
      rw [mix]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, Tsum, one_mul]
    rcases eq_or_ne (W u v) 0 with h | h
    · rw [e]
      simp [m0 _ h, h]
    set c1 : ℝ := ηr n + 6 * k * |εc n| + (2 * k + 4) * (n : ℝ)⁻¹ with hc1
    have c10 : 0 ≤ c1 := by
      have := ηr0 n
      have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 n0.le
      positivity
    set Bd : Finset (Fin T) := univ.filter fun t => u ∈ En t ∨ v ∈ En t with hBd
    have Bc : (Bd.card : ℝ) ≤ 2 := by
      have h1 : Bd ⊆ (univ.filter fun t => u ∈ En t) ∪ (univ.filter fun t => v ∈ En t) := by
        intro t ht
        rcases (mem_filter.1 ht).2 with c | c
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, c⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, c⟩)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have := bad2 u
      have := bad2 v
      exact_mod_cast (show Bd.card ≤ 2 by omega)
    have marg01 : ∀ t, |marg (πt t) u v - W u v| ≤ 1 := by
      intro t
      have a0 : 0 ≤ marg (πt t) u v := sum_nonneg fun σ _ => by
        split_ifs <;> first | exact le_rfl | exact (law t).nonneg σ
      have a1 : marg (πt t) u v ≤ 1 := by
        rw [← (law t).sum_one]
        exact sum_le_sum fun σ _ => by split_ifs <;> first | exact le_rfl | exact (law t).nonneg σ
      have b1 : W u v ≤ 1 :=
        (single_le_sum (f := fun v => W u v) (fun v _ => W0 u v) (mem_univ v)).trans_eq (hW.bisto.row u)
      rw [abs_le]; constructor <;> linarith
    have each : ∀ t, |(T : ℝ)⁻¹ * (marg (πt t) u v - W u v)|
        ≤ (T : ℝ)⁻¹ * (c1 * W u v) + (if t ∈ Bd then (T : ℝ)⁻¹ else 0) := by
      intro t
      rw [abs_mul, abs_of_nonneg Ti]
      have cw : 0 ≤ c1 * W u v := mul_nonneg c10 Wuv
      split_ifs with c
      · have := mul_le_mul_of_nonneg_left (marg01 t) Ti
        have := mul_nonneg Ti cw
        linarith
      · rw [add_zero]
        refine mul_le_mul_of_nonneg_left (marg_t t u v (fun d => c ?_) (fun d => c ?_) h) Ti
        · exact mem_filter.2 ⟨mem_univ _, Or.inl d⟩
        · exact mem_filter.2 ⟨mem_univ _, Or.inr d⟩
    have badsum : ∑ t : Fin T, (if t ∈ Bd then (T : ℝ)⁻¹ else 0) ≤ 2 * (n : ℝ)⁻¹ * W u v := by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right Bc Ti).trans ?_
      have h1 : (T : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ (-D) := by
        refine (inv_anti₀ (rp _) TR).trans_eq ?_
        rw [← Real.rpow_neg n0.le, ← Real.rpow_neg_one, ← Real.rpow_add n0]
        congr 1; ring
      have h2 := mul_le_mul_of_nonneg_left (hW.floor u v h) (show 0 ≤ (n : ℝ)⁻¹ from inv_nonneg.2 n0.le)
      linarith
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => each t).trans ?_)
    rw [sum_add_distrib, ← sum_mul, Tsum, one_mul]
    have fin : c1 + 2 * (n : ℝ)⁻¹ ≤ ε n := by
      simp only [hε, hc1]
      have a2 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 n0.le
      have a3 := mul_le_mul_of_nonneg_right (show 2 * (k : ℝ) + 6 ≤ D * k + k + 8 by
        have := mul_le_mul_of_nonneg_right hD (show (0 : ℝ) ≤ k by positivity)
        linarith) a2
      have := ηr0 n
      linarith [abs_nonneg (ρ n)]
    have := mul_le_mul_of_nonneg_right fin Wuv
    linarith
  · rw [mix]
    refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (rare t) Ti).trans_eq ?_
    rw [← sum_mul, Tsum, one_mul]

/-- The one-class step. -/
theorem stepOneClass : StepOneClass := stepOneClass_of_raw oneClassRaw

/-- The realization theorem, from the assembly of theorem S alone. -/
theorem realization_of_system (hSys : StepSystemAssembly) : RealizationTheorem :=
  realization_of_system_and_raw hSys oneClassRaw

end Realization.OneClassMain
