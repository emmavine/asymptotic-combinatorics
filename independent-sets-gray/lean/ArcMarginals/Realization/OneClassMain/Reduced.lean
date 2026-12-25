module

public import ArcMarginals.Realization.OneClassMain.Prepare
public import ArcMarginals.Realization.OneClassMain.Pieces
public import ArcMarginals.Realization.Reduction.Loops
public import ArcMarginals.Realization.OneClass.LevelSystem

@[expose] public section

/-!
# The weight on the pieces
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace Realization.OneClassMain

open Finset Matrix Filter Topology Realization.Slicing Realization.Reduction Realization.System

/-- In a dispersed block with a gap, any two places are close in energy. -/
lemma resistance {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {W : α → β → ℝ}
    (hW : Bistochastic₂ W) {l e : ℝ} (l0 : 0 < l) (hgap : HasBlockGap W univ univ l) {J : ℕ} (e0 : 0 ≤ e)
    (he : ∀ u w, (Mw W ^ J) u w ≤ e) (small : 4 * e * 4 ^ J / l ≤ 1) (φ : α ⊕ β → ℝ) (u v : α ⊕ β) :
    (φ u - φ v) ^ 2 ≤ 8 * Q1 W φ := by
  have hgap' : ∀ h : α ⊕ β → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h := by
    intro h
    obtain ⟨m, hm⟩ := hgap (fun x => h (Sum.inl x)) (fun y => h (Sum.inr y))
    exact ⟨m, by rw [Q1_elim, Fintype.sum_sum_type]; exact hm⟩
  obtain ⟨E⟩ := exists_basis W
  set c : α ⊕ β → ℝ := (star E.U) *ᵥ φ with hc
  have eφ : E.U *ᵥ c = φ := by rw [hc, mulVec_mulVec, E.right, one_mulVec]
  obtain ⟨s, f, hsf, hs, hQ, hf⟩ := fast_part hW E c
  rw [eφ] at hsf hQ
  have Qs := Q1_nonneg hW s
  have Qf := Q1_nonneg hW f
  have slow : (s u - s v) ^ 2 ≤ Q1 W s := by
    have h := small_point hW (β' := 1 / 2) (e := e) (by norm_num) (by norm_num) l0 hgap' e0 he hs u v
    rw [show ((1 / 2 : ℝ)⁻¹ ^ J) ^ 2 = 4 ^ J by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at h
    exact h.trans (mul_le_of_le_one_left Qs small)
  have fast : (f u - f v) ^ 2 ≤ 4 * Q1 W f := by
    rcases eq_or_ne u v with h | h
    · rw [h, sub_self]; linarith
    have two : f u ^ 2 + f v ^ 2 ≤ ∑ z, f z ^ 2 := by
      have := sum_le_sum_of_subset_of_nonneg (subset_univ ({u, v} : Finset (α ⊕ β)))
        fun z _ _ => sq_nonneg (f z)
      rwa [sum_pair h] at this
    nlinarith [sq_nonneg (f u + f v)]
  have split : φ u - φ v = (s u - s v) + (f u - f v) := by
    rw [hsf, Pi.add_apply, Pi.add_apply]; ring
  rw [split, ← hQ]
  nlinarith [sq_nonneg ((s u - s v) - (f u - f v))]

/-- Local norm of a block dominated through two injections. -/
lemma localNorm_comap {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {W : β → β → ℝ} {P : α → α → ℝ}
    {f g : α → β} (fi : Function.Injective f) (gi : Function.Injective g) {M b : ℝ} (M0 : 0 ≤ M)
    (P0 : ∀ p q, 0 ≤ P p q) (W0 : ∀ u v, 0 ≤ W u v) (le : ∀ p q, P p q ≤ M * W (f p) (g q))
    {S T : Finset α} (h : LocalNormLE W (S.image f) (T.image g) b) : LocalNormLE P S T (M * b) := by
  refine Realization.OneClass.localNorm_dom (W := fun p q => W (f p) (g q)) P0 le (fun _ _ => W0 _ _) M0 ?_
  intro φ ψ
  have key := h (Function.extend f φ 0) (Function.extend g ψ 0)
  simpa only [sum_image fun _ _ _ _ e => fi e, sum_image fun _ _ _ _ e => gi e, fi.extend_apply,
    gi.extend_apply] using key

/-- **The weight on the pieces.** -/
theorem reduced (a B D : ℝ) (ha : 0 < a) (ha1 : a < 1) (hB : 1 ≤ B) (hD : 1 ≤ D) (k : ℕ) (nn : ℕ → ℕ) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ (∀ n, 0 ≤ η n) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ),
      Bistochastic₂ W → (∀ v, W v v = 0) → Dispersed a D 1 nn n W →
      HasBlockGap W univ univ ((n : ℝ) ^ (-B)) → Real.log (Fintype.card V) ≤ (n : ℝ) ^ D →
      (∀ u v, W u v ≠ 0 → (n : ℝ) ^ (-D) ≤ W u v) →
    ∀ (s : ℕ), s ≤ k → ∀ (x y : Fin s → V) (he : Ends x y),
    ∃ W' : Piece y → Piece y → ℝ, Bistochastic₂ W' ∧ (∀ p, W' p p = 0) ∧
      (∀ p q, p ≠ q → |W' p q - W (ov he p) q.1| ≤ η n * W (ov he p) q.1) ∧
      (∀ p q, W' p q ≤ 4 * W (ov he p) q.1) ∧
      HasBlockGap W' univ univ ((n : ℝ) ^ (-(B + 2)) / 2) ∧
      Dispersed a (D + 1) 4 nn n W' ∧
      (∀ p q, W' p q ≠ 0 → (n : ℝ) ^ (-(D + 1)) / 2 ≤ W' p q) := by
  classical
  obtain ⟨ηr, ηt, ηr0, nr, rem⟩ := remove_few a B D ha ha1 (by linarith) hD k nn
  set J : ℕ := ⌈2 * (B + 3) / a⌉₊ with hJ
  have aJ : 2 * (B + 3) ≤ a * J := by
    have := Nat.le_ceil (2 * (B + 3) / a)
    rw [← hJ, div_le_iff₀ ha] at this
    linarith
  set θ : ℕ → ℝ := fun n => 16 * k * (n : ℝ) ^ (-a) with hθ
  have θ0 : ∀ n, 0 ≤ θ n := fun n => mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have θt : Tendsto θ atTop (𝓝 0) := tendsto_const_rpow (16 * (k : ℝ)) (show -a < 0 by linarith)
  set η : ℕ → ℝ := fun n => ηr n + 4 * θ n with hη
  have ηt' : Tendsto η atTop (𝓝 0) := by simpa using ηt.add (θt.const_mul 4)
  have pow2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (a / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have ev : ∀ᶠ n : ℕ in atTop, nr ≤ n ∧ 8 ≤ n ∧ ηr n ≤ 1 / 2 ∧ θ n ≤ 1 / 3 ∧ 2 ≤ (n : ℝ) ^ (a / 2) ∧
      nn ⌈(D + 1) * J⌉₊ ≤ n ∧ 4 ^ (J + 1) ≤ n ∧ nn 0 ≤ n := by
    filter_upwards [eventually_ge_atTop nr, eventually_ge_atTop 8,
      ηt.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      θt.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3), pow2.eventually_ge_atTop 2,
      eventually_ge_atTop (nn ⌈(D + 1) * J⌉₊), eventually_ge_atTop (4 ^ (J + 1)),
      eventually_ge_atTop (nn 0)] with n a b c d e f g h
    exact ⟨a, b, c, d, e, f, g, h⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨η, ηt', fun n => add_nonneg (ηr0 n) (mul_nonneg (by norm_num) (θ0 n)), n₀,
    fun n hn V _ _ W hW diag hdisp hgap hsize floor s sk x y he => ?_⟩
  obtain ⟨c1, n8, ηh, θh, two, cnn, c4, cn0⟩ := hn₀ n hn
  have nR : (8 : ℝ) ≤ n := by exact_mod_cast n8
  have n0 : (0 : ℝ) < n := by linarith
  have n1 : (1 : ℝ) ≤ n := by linarith
  have rp : ∀ z : ℝ, (0 : ℝ) < (n : ℝ) ^ z := fun z => Real.rpow_pos_of_pos n0 z
  have mono : ∀ {p q : ℝ}, p ≤ q → (n : ℝ) ^ p ≤ (n : ℝ) ^ q := fun h =>
    Real.rpow_le_rpow_of_exponent_le n1 h
  have cEx : (univ.image x).card = s := by
    rw [card_image_of_injective _ (x_inj he), card_univ, Fintype.card_fin]
  have cEn : (univ.image y).card = s := by
    rw [card_image_of_injective _ (y_inj he), card_univ, Fintype.card_fin]
  obtain ⟨Z, Z0, Zs, Zr, Zc, Zb, Zg⟩ := rem n c1 V W hW hdisp hgap hsize (univ.image x) (univ.image y)
    (by rw [cEx]; exact sk) (by rw [cEn, cEx])
  -- the block on the pieces
  set W0 : Piece y → Piece y → ℝ := fun p q => Z (ov he p) q.1 with hW0
  have ovn := ov_notin he
  have W00 : ∀ p q, 0 ≤ W0 p q := fun p q => Z0 _ _
  have row : ∀ p, ∑ q, W0 p q = 1 := fun p => by
    rw [← Zr _ (ovn p)]
    exact sum_sub (fun v => v ∉ univ.image y) (fun v => Z (ov he p) v) fun v h => (Zs _ _ h).2
  have col : ∀ q : Piece y, ∑ p, W0 p q = 1 := fun q => by
    rw [← Zc _ q.2, sum_vertices he (fun v => Z v q.1)]
    have h : ∑ i, Z (x i) q.1 = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_contra h
      exact (Zs _ _ h).1 (mem_image_of_mem _ (mem_univ i))
    rw [h, add_zero]
  have bi0 : Bistochastic₂ W0 := ⟨W00, row, col⟩
  have near0 : ∀ p (q : Piece y), |W0 p q - W (ov he p) q.1| ≤ ηr n * W (ov he p) q.1 := fun p q =>
    Zb _ _ (ovn p) q.2
  have up0 : ∀ p q, W0 p q ≤ 2 * W (ov he p) q.1 := fun p q => by
    have h := (abs_le.1 (near0 p q)).2
    have := mul_le_mul_of_nonneg_right (show ηr n ≤ 1 by linarith) (hW.nonneg (ov he p) q.1)
    linarith
  have low0 : ∀ p q, W (ov he p) q.1 / 2 ≤ W0 p q := fun p q => by
    have h := (abs_le.1 (near0 p q)).1
    have := mul_le_mul_of_nonneg_right ηh (hW.nonneg (ov he p) q.1)
    linarith
  -- gap
  have gap0 : HasBlockGap W0 univ univ ((n : ℝ) ^ (-(B + 1))) := by
    intro f g
    set F : V → ℝ := Function.extend (ov he) f 0 with hF
    set G : V → ℝ := Function.extend Subtype.val g 0 with hG
    obtain ⟨m, hm⟩ := Zg F G
    refine ⟨m, ?_⟩
    have im : univ \ univ.image x = univ.image (ov he) := by
      ext v
      rw [Finset.mem_sdiff]
      constructor
      · intro h
        obtain ⟨p, hp⟩ := ov_cover he v h.2
        exact mem_image.2 ⟨p, mem_univ _, hp⟩
      · intro h
        obtain ⟨p, -, rfl⟩ := mem_image.1 h
        exact ⟨mem_univ _, ovn p⟩
    have sx : ∀ h : V → ℝ, ∑ v ∈ univ \ univ.image x, h v = ∑ p, h (ov he p) := fun h => by
      rw [im, sum_image fun _ _ _ _ e => ov_inj he e]
    have sy : ∀ h : V → ℝ, ∑ v ∈ univ \ univ.image y, h v = ∑ q : Piece y, h q.1 := fun h =>
      sum_subtype _ (fun v => by simp) h
    have Fp : ∀ p, F (ov he p) = f p := fun p => (ov_inj he).extend_apply _ _ _
    have Gq : ∀ q : Piece y, G q.1 = g q := fun q => Subtype.val_injective.extend_apply _ _ _
    simp only [sx, sy, Fp, Gq] at hm
    exact hm
  -- local norm of `W0`
  have disp0 : Dispersed (a / 2) D 1 nn n W0 := by
    have supp : ∀ p q, W0 p q ≠ 0 → W (ov he p) q.1 ≠ 0 := fun p q h c => h (by
      have := up0 p q
      rw [c, mul_zero] at this
      exact le_antisymm this (W00 p q))
    refine ⟨fun p => ?_, fun q => ?_, fun C hC S T hS hT => ?_⟩
    · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Subtype.val (fun q hq => ?_)
        Subtype.val_injective.injOn)) (hdisp.row_deg (ov he p))
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq ⊢
      exact supp p q hq
    · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (ov he) (fun p hp => ?_) (ov_inj he).injOn))
        (hdisp.col_deg q.1)
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp ⊢
      exact supp p q hp
    · have h := hdisp.localNorm C hC (S.image (ov he)) (T.image Subtype.val)
        (le_trans (by exact_mod_cast card_image_le) hS) (le_trans (by exact_mod_cast card_image_le) hT)
      have h' := localNorm_comap (P := W0) (ov_inj he) Subtype.val_injective two_pos.le W00 hW.nonneg up0 h
      have le : 2 * (1 * (n : ℝ) ^ (-a)) ≤ 1 * (n : ℝ) ^ (-(a / 2)) := by
        have e1 : (n : ℝ) ^ (-(a / 2)) = (n : ℝ) ^ (-a) * (n : ℝ) ^ (a / 2) := by
          rw [← Real.rpow_add n0]; congr 1; ring
        rw [one_mul, one_mul, e1, mul_comm]
        exact mul_le_mul_of_nonneg_left two (rp _).le
      intro φ ψ
      refine (h' φ ψ).trans ?_
      have p0 := rp (-a)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) le 2) (sum_nonneg fun _ _ => sq_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _)
  -- the loops
  have entry : ∀ u v, W u v ≤ (n : ℝ) ^ (-a) := by
    intro u v
    have h := hdisp.localNorm 0 cn0 {u} {v} (by simp) (by simp) 1 1
    simp only [sum_singleton, Pi.one_apply, mul_one, one_pow, one_mul] at h
    exact (abs_le_of_sq_le_sq' h (rp _).le).2
  have loopz : ∀ p, (¬ ∃ i, cpc he i = p) → W0 p p = 0 := by
    intro p hp
    have h := up0 p p
    rw [ov_free he hp, diag, mul_zero] at h
    exact le_antisymm h (W00 p p)
  have res : ∀ (f g : Piece y → ℝ) (p : Piece y), (f p - g p) ^ 2 ≤ 8 * QW W0 f g := by
    intro f g p
    have hsm : 4 * ((n : ℝ) ^ (-(a / 2))) ^ J * 4 ^ J / (n : ℝ) ^ (-(B + 1)) ≤ 1 := by
      rw [div_le_one (rp _)]
      have e1 : ((n : ℝ) ^ (-(a / 2))) ^ J ≤ (n : ℝ) ^ (-(B + 3)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(a / 2))), ← Real.rpow_mul n0.le]
        refine mono ?_
        have : -(a / 2) * (J : ℝ) = -(a * J / 2) := by ring
        rw [this]; linarith
      have e2 : (4 : ℝ) ^ (J + 1) ≤ n := by exact_mod_cast c4
      have e3 : (n : ℝ) * (n : ℝ) ^ (-(B + 3)) = (n : ℝ) ^ (-(B + 2)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add n0]; congr 1; ring
      have e4 : (n : ℝ) ^ (-(B + 2)) ≤ (n : ℝ) ^ (-(B + 1)) := mono (by linarith)
      have e5 := mul_le_mul e2 e1 (pow_nonneg (rp _).le _) n0.le
      rw [pow_succ] at e5
      linarith
    have h := resistance bi0 (rp (-(B + 1))) gap0 (J := J) (e := ((n : ℝ) ^ (-(a / 2))) ^ J)
      (pow_nonneg (rp _).le _) (fun u w => by
        have := entry_small bi0 (by linarith : (0 : ℝ) ≤ D) disp0 (J := J) (by omega) cnn u w
        exact this) hsm (Sum.elim f g) (Sum.inl p) (Sum.inr p)
    rwa [Q1_elim] at h
  have loops : ∀ f g, ∑ p, W0 p ((Equiv.refl _) p) * (f p - g ((Equiv.refl _) p)) ^ 2 ≤ θ n * QW W0 f g := by
    intro f g
    simp only [Equiv.refl_apply]
    have Q0 : 0 ≤ QW W0 f g := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (W00 _ _) (sq_nonneg _)
    have h1 : ∑ p, W0 p p * (f p - g p) ^ 2 = ∑ i, W0 (cpc he i) (cpc he i) * (f (cpc he i) - g (cpc he i)) ^ 2 := by
      rw [← sum_map univ (cpc he) (fun p => W0 p p * (f p - g p) ^ 2)]
      refine (sum_subset (subset_univ _) fun p _ hp => ?_).symm
      rw [loopz p fun ⟨i, hi⟩ => hp (mem_map.2 ⟨i, mem_univ _, hi⟩), zero_mul]
    rw [h1]
    have h2 : ∀ i : Fin s, W0 (cpc he i) (cpc he i) * (f (cpc he i) - g (cpc he i)) ^ 2
        ≤ (2 * (n : ℝ) ^ (-a)) * (8 * QW W0 f g) := by
      intro i
      refine mul_le_mul ((up0 _ _).trans (mul_le_mul_of_nonneg_left (entry _ _) zero_le_two))
        (res f g _) (sq_nonneg _) (mul_nonneg zero_le_two (rp _).le)
    refine (sum_le_sum fun i _ => h2 i).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have sk' : (s : ℝ) ≤ k := by exact_mod_cast sk
    have := mul_le_mul_of_nonneg_right sk' (show 0 ≤ (2 * (n : ℝ) ^ (-a)) * (8 * QW W0 f g) from
      mul_nonneg (mul_nonneg zero_le_two (rp _).le) (by linarith))
    refine this.trans_eq ?_
    simp only [hθ]; ring
  obtain ⟨W', bi', loop', η', η'0, η'2, η'1, close⟩ := remove_loops bi0 (Equiv.refl _) (θ0 n) θh loops
  have diag' : ∀ p, W' p p = 0 := fun p => loop' p
  have close' : ∀ p q, p ≠ q → (1 - η') * W0 p q ≤ W' p q ∧ W' p q ≤ (1 + η') * W0 p q := fun p q h =>
    close p q fun c => h c.symm
  have up' : ∀ p q, W' p q ≤ 2 * W0 p q := by
    intro p q
    rcases eq_or_ne p q with h | h
    · rw [h, diag']; exact mul_nonneg zero_le_two (W00 _ _)
    · refine (close' p q h).2.trans (mul_le_mul_of_nonneg_right (by linarith) (W00 _ _))
  have up4 : ∀ p q, W' p q ≤ 4 * W (ov he p) q.1 := fun p q => by
    have h1 := up' p q
    have h2 := up0 p q
    linarith
  have supp' : ∀ p q, W' p q ≠ 0 → p ≠ q ∧ W (ov he p) q.1 ≠ 0 := by
    intro p q h
    refine ⟨fun c => h (by rw [c, diag']), fun c => h ?_⟩
    have := up4 p q
    rw [c, mul_zero] at this
    exact le_antisymm this (bi'.nonneg p q)
  refine ⟨W', bi', diag', fun p q h => ?_, up4, ?_, ⟨fun p => ?_, fun q => ?_, fun C hC S T hS hT => ?_⟩,
    fun p q h => ?_⟩
  · have w0 := hW.nonneg (ov he p) q.1
    have c := close' p q h
    have d0 : |W' p q - W0 p q| ≤ η' * W0 p q := by
      rw [abs_le]; constructor <;> linarith [c.1, c.2]
    have d1 : η' * W0 p q ≤ 4 * θ n * W (ov he p) q.1 := by
      have := mul_le_mul (show η' ≤ 2 * θ n from η'2) (up0 p q) (W00 p q)
        (mul_nonneg zero_le_two (θ0 n))
      linarith
    have tri := abs_sub_le (W' p q) (W0 p q) (W (ov he p) q.1)
    have := near0 p q
    simp only [hη]
    linarith
  · -- gap after removing the loops
    intro f g
    obtain ⟨m, hm⟩ := gap0 f g
    refine ⟨m, ?_⟩
    have key : QW W0 f g ≤ 3 * QW W' f g := by
      have h1 : (1 - η') * (QW W0 f g - ∑ p, W0 p p * (f p - g p) ^ 2) ≤ QW W' f g := by
        have each : ∀ p, (1 - η') * (∑ q, W0 p q * (f p - g q) ^ 2 - W0 p p * (f p - g p) ^ 2)
            ≤ ∑ q, W' p q * (f p - g q) ^ 2 := by
          intro p
          rw [← sum_erase_add univ _ (mem_univ p), add_sub_cancel_right, mul_sum,
            ← sum_erase_add univ (fun q => W' p q * (f p - g q) ^ 2) (mem_univ p), diag', zero_mul,
            add_zero]
          refine sum_le_sum fun q hq => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (close' p q (ne_of_mem_erase hq).symm).1 (sq_nonneg _)
        unfold QW
        rw [← sum_sub_distrib, mul_sum]
        exact sum_le_sum fun p _ => each p
      have h2 := loops f g
      simp only [Equiv.refl_apply] at h2
      have Q0 : 0 ≤ QW W0 f g := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (W00 _ _) (sq_nonneg _)
      have h3 : 2 / 3 * QW W0 f g ≤ QW W0 f g - ∑ p, W0 p p * (f p - g p) ^ 2 := by
        have := mul_le_mul_of_nonneg_right θh Q0
        linarith
      have h4 := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - η' by linarith) h3 (by positivity) (by linarith)
      linarith
    have S0 : 0 ≤ ∑ p, (f p - m) ^ 2 + ∑ q, (g q - m) ^ 2 :=
      add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have le : (n : ℝ) ^ (-(B + 2)) / 2 ≤ (n : ℝ) ^ (-(B + 1)) / 3 := by
      have := mono (show -(B + 2) ≤ -(B + 1) by linarith)
      have := rp (-(B + 1))
      have e : (n : ℝ) ^ (-(B + 2)) = (n : ℝ) ^ (-(B + 1)) * (n : ℝ)⁻¹ := by
        rw [show -(B + 2) = -(B + 1) + -1 by ring, Real.rpow_add n0, Real.rpow_neg_one]
      have i : (n : ℝ)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) nR
      have := mul_le_mul_of_nonneg_left i (rp (-(B + 1))).le
      linarith
    change _ * (_ + _) ≤ QW W0 f g at hm
    change _ * (_ + _) ≤ QW W' f g
    have := mul_le_mul_of_nonneg_right le S0
    linarith
  · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Subtype.val (fun q hq => ?_)
      Subtype.val_injective.injOn)) ((hdisp.row_deg (ov he p)).trans (mono (by linarith)))
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq ⊢
    exact (supp' p q hq).2
  · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (ov he) (fun p hp => ?_) (ov_inj he).injOn))
      ((hdisp.col_deg q.1).trans (mono (by linarith)))
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp ⊢
    exact (supp' p q hp).2
  · have h := hdisp.localNorm C hC (S.image (ov he)) (T.image Subtype.val)
      (le_trans (by exact_mod_cast card_image_le) hS) (le_trans (by exact_mod_cast card_image_le) hT)
    have h' := localNorm_comap (P := W') (ov_inj he) Subtype.val_injective (by norm_num : (0 : ℝ) ≤ 4)
      bi'.nonneg hW.nonneg up4 h
    rwa [one_mul] at h'
  · have h1 := supp' p q h
    have h2 := (close' p q h1.1).1
    have h3 := low0 p q
    have h4 := floor _ _ h1.2
    have e1 : (n : ℝ) ^ (-(D + 1)) = (n : ℝ) ^ (-D) * (n : ℝ)⁻¹ := by
      rw [neg_add, Real.rpow_add n0, Real.rpow_neg_one]
    have i : (n : ℝ)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) nR
    have h5 := mul_le_mul_of_nonneg_left i (rp (-D)).le
    have h6 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - η' by linarith) (W00 p q)
    have := rp (-D)
    linarith

end Realization.OneClassMain
