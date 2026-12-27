module

public import CircularSchedules.Kernel.Numbers
public import CircularSchedules.Kernel.Assemble

/-! # The kernel "the union is one cycle", with prescribed edges on both sides -/

@[expose] public section

namespace CircularSchedules.Kernel
open Finset Equiv Sequential Mult
open scoped Classical

noncomputable section

section Action
variable {N : ℕ} {T : Finset (Fin N × Fin N)} {X : Finset (Fin N)}

lemma ofSubtype_fix (g : Perm {v // v ∉ X}) (v : Fin N) (hv : v ∈ X) : Perm.ofSubtype g v = v :=
  Perm.ofSubtype_apply_of_not_mem g (by simpa using hv)

/-- The permutations of the unmarked vertices act by conjugation. -/
@[reducible] def actOm (hT : vt T ⊆ X) : MulAction (Perm {v // v ∉ X}) (Om T) where
  smul g σ := ⟨cj (Perm.ofSubtype g) σ.1, cj_mem (ofSubtype_fix g) hT σ.2⟩
  one_smul σ := Subtype.ext (by change cj (Perm.ofSubtype 1) σ.1 = σ.1; rw [map_one]; simp [cj])
  mul_smul g h σ := Subtype.ext (by
    change cj (Perm.ofSubtype (g * h)) σ.1 = cj (Perm.ofSubtype g) (cj (Perm.ofSubtype h) σ.1)
    rw [map_mul]; unfold cj; group)

lemma smul_val (hT : vt T ⊆ X) (g : Perm {v // v ∉ X}) (σ : Om T) :
    letI := actOm hT; ((g • σ : Om T) : Perm (Fin N)) = cj (Perm.ofSubtype g) σ.1 := rfl

lemma ofSubtype_swap (a b : {v // v ∉ X}) : Perm.ofSubtype (swap a b) = swap (a : Fin N) b := by
  rw [Perm.ofSubtype_swap_eq]

/-- Invariant functions are constant on the generic matchings. -/
lemma const_gen (hT : vt T ⊆ X) (φ : Om T → ℝ) (hφ : letI := actOm hT; ∀ (g : Perm {v // v ∉ X}) σ, φ (g • σ) = φ σ)
    (σ τ : Om T) (h1 : Gen X T σ.1) (h2 : Gen X T τ.1) : φ σ = φ τ := by
  let _ := actOm hT
  have := gen_connected hT (fun ρ => ∀ h : ρ ∈ Om T, φ ⟨ρ, h⟩ = φ σ) (fun ρ hρ a b ha hb hR h => by
    have h3 := hφ (swap ⟨a, ha⟩ ⟨b, hb⟩) ⟨ρ, hρ⟩
    rw [hR hρ] at h3
    rw [← h3]
    congr 1
    exact Subtype.ext (by rw [smul_val, ofSubtype_swap])) τ.2 h2 _ σ.1 σ.2 h1 rfl (fun _ => rfl)
  exact (this τ.2).symm

/-- Every matching is fixed by a transposition of unmarked vertices which avoids two given vertices. -/
lemma fix_gen (hT : vt T ⊆ X) (hX : 2 * X.card + 4 < N) (σ : Om T) (a b : {v // v ∉ X}) :
    letI := actOm hT
    ∃ c d : {v // v ∉ X}, c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ swap c d • σ = σ := by
  let _ := actOm hT
  obtain ⟨s1, s2⟩ := (mem_Om.1 σ.2).1
  let bad : Finset (Fin N) := (X ∪ X.image σ.1) ∪ {a.1, b.1, σ.1 a.1, σ.1 b.1}
  have hb : bad.card < N := by
    have h1 : bad.card ≤ (X.card + X.card) + 4 :=
      (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add le_rfl card_image_le)) card_le_four)
    omega
  obtain ⟨c, hc⟩ : ∃ c, c ∉ bad := by
    by_contra h
    push Not at h
    have : bad = univ := eq_univ_of_forall h
    rw [this, card_univ, Fintype.card_fin] at hb; omega
  simp only [bad, mem_union, mem_image, mem_insert, mem_singleton, not_or, not_exists, not_and] at hc
  obtain ⟨⟨c1, c2⟩, c3, c4, c5, c6⟩ := hc
  have d1 : σ.1 c ∉ X := fun h => c2 _ h (s2 c)
  refine ⟨⟨c, c1⟩, ⟨σ.1 c, d1⟩, fun q => s1 c (congrArg Subtype.val q).symm, fun q => c3 (congrArg Subtype.val q).symm,
    fun q => c5 (by rw [congrArg Subtype.val q]; exact (s2 c).symm), fun q => c4 (congrArg Subtype.val q).symm,
    fun q => c6 (by rw [congrArg Subtype.val q]; exact (s2 c).symm), Subtype.ext ?_⟩
  rw [smul_val, ofSubtype_swap]
  unfold cj
  rw [mul_inv_eq_iff_eq_mul, mul_swap_eq_swap_mul, s2, swap_comm]

end Action

/-- The kernel. -/
def kk {N : ℕ} (σ τ : Perm (Fin N)) : ℝ := if con σ τ then 1 else 0

lemma kk_comm {N : ℕ} (σ τ : Perm (Fin N)) : kk σ τ = kk τ σ := by unfold kk; rw [con_comm]

variable {n : ℕ} {S T : Finset (Fin (2 * n) × Fin (2 * n))}

lemma sum_kk (σ : Perm (Fin (2 * n))) (T : Finset (Fin (2 * n) × Fin (2 * n))) : ∑ τ ∈ Om T, kk σ τ = rc σ T := by
  unfold kk rc; rw [sum_boole]

/-- The mean of the kernel. -/
def mean (S T : Finset (Fin (2 * n) × Fin (2 * n))) : ℝ := (∑ σ ∈ Om S, ∑ τ ∈ Om T, kk σ τ) / ((Om S).card * (Om T).card)

lemma row_le (hn : 2 ≤ n) {σ : Perm (Fin (2 * n))} (hσ : IsMatching σ) (hT : Valid T) (ha : 2 * T.card + 2 ≤ n)
    (h0 : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).Nonempty) :
    (rc σ T : ℝ) ≤ (1 + 2 * T.card / n) * (pp n * (Om T).card) :=
  (by exact_mod_cast rc_le hn rfl hσ hT (by omega) : (rc σ T : ℝ) ≤ rr n T.card).trans (rr_bounds hT ha h0).2

lemma row_le_two (hn : 2 ≤ n) {σ : Perm (Fin (2 * n))} (hσ : IsMatching σ) (hT : Valid T) (ha : 2 * T.card + 2 ≤ n)
    (h0 : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).Nonempty) : (rc σ T : ℝ) ≤ 2 * pp n * (Om T).card := by
  refine (row_le hn hσ hT ha h0).trans ?_
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : 2 * (T.card : ℝ) / n ≤ 1 := (div_le_one n0).2 (by exact_mod_cast (by omega : 2 * T.card ≤ n))
  have h2 : 0 ≤ pp n * (Om T).card := by unfold pp; positivity
  nlinarith

/-- Few partners are not generic. -/
lemma rowN_le (hn : 2 ≤ n) {σ : Perm (Fin (2 * n))} (hσ : IsMatching σ) (hT : Valid T) (ha : 2 * T.card + 4 ≤ n)
    (h0 : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).Nonempty) (X : Finset (Fin (2 * n))) :
    (((Om T).filter fun τ => ¬ Gen X T τ ∧ con σ τ).card : ℝ) ≤ 2 * pp n * ((X.card : ℝ) ^ 2 / n) * (Om T).card := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := nongen_card (X := X) hT (con σ) (r := rr n (T.card + 1)) fun x y hx hy hxy => by
    rw [← card_insert_new (y := y) hx]
    exact rc_le hn rfl hσ (valid_insert hT hx hy hxy) (by rw [card_insert_new hx]; omega)
  have h2 : (n : ℝ) * rr n (T.card + 1) ≤ rr n T.card := by
    rw [rr_succ (by omega : T.card + 1 < n)]
    exact_mod_cast Nat.mul_le_mul_right _ (by omega : n ≤ 2 * n - 2 * T.card - 2)
  have h3 : (rr n T.card : ℝ) ≤ 2 * (pp n * (Om T).card) := by
    refine (rr_bounds hT (by omega) h0).2.trans ?_
    have h1 : 2 * (T.card : ℝ) / n ≤ 1 := (div_le_one n0).2 (by exact_mod_cast (by omega : 2 * T.card ≤ n))
    have h2 : 0 ≤ pp n * (Om T).card := by unfold pp; positivity
    nlinarith
  calc _ ≤ (X.card : ℝ) ^ 2 * rr n (T.card + 1) := by exact_mod_cast h1
    _ = (X.card : ℝ) ^ 2 / n * (n * rr n (T.card + 1)) := by field_simp
    _ ≤ (X.card : ℝ) ^ 2 / n * (2 * (pp n * (Om T).card)) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = _ := by ring

/-- Few matchings are not generic. -/
lemma nongen_le (hT : Valid T) (ha : 2 * T.card + 4 ≤ n) (X : Finset (Fin (2 * n))) :
    (((Om T).filter fun τ => ¬ Gen X T τ).card : ℝ) ≤ ((X.card : ℝ) ^ 2 / n) * (Om T).card := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := nongen_card (X := X) hT (fun _ => True) (r := (Om T).card / n) fun x y hx hy hxy => by
    rw [filter_true, Nat.le_div_iff_mul_le (by omega), ← card_Om_insert hT hx hy hxy]
    exact Nat.mul_le_mul_left _ (by omega)
  simp only [and_true] at h1
  calc _ ≤ (X.card : ℝ) ^ 2 * (((Om T).card / n : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ (X.card : ℝ) ^ 2 * ((Om T).card / n) := mul_le_mul_of_nonneg_left Nat.cast_div_le (sq_nonneg _)
    _ = _ := by ring

lemma card_marked (hS : Valid S) (hT : Valid T) : (vt S ∪ vt T).card ≤ 2 * S.card + 2 * T.card :=
  (card_union_le _ _).trans (by rw [card_vt hS, card_vt hT])

/-- **The kernel is close to its mean, with prescribed edges on both sides.** -/
theorem kernel_bound {L : ℕ} (hS : Valid S) (hT : Valid T) (sL : S.card ≤ L) (tL : T.card ≤ L)
    (hn : 64 * (L + 1) ^ 2 ≤ n) (f g : Perm (Fin (2 * n)) → ℝ) :
    |∑ σ ∈ Om S, ∑ τ ∈ Om T, (kk σ τ - mean S T) * f σ * g τ| ≤
      pp n * (Real.sqrt (2 / (pp n * (n / 2))) + 48 * Real.sqrt (16 * L ^ 2 / n)) * Real.sqrt ((Om S).card * (Om T).card) *
        (Real.sqrt (∑ σ ∈ Om S, f σ ^ 2) * Real.sqrt (∑ τ ∈ Om T, g τ ^ 2)) := by
  rcases (Om S).eq_empty_or_nonempty with e | neS
  · simp [e]
  rcases (Om T).eq_empty_or_nonempty with e | neT
  · simp [e]
  have h0 : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).Nonempty :=
    neS.imp fun σ h => mem_Om.2 ⟨(mem_Om.1 h).1, by simp⟩
  have hL : 64 * L + 64 ≤ n := by nlinarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p0 := pp_pos h0
  set X := vt S ∪ vt T with hX
  have cX : X.card ≤ 4 * L := (card_marked hS hT).trans (by omega)
  have XS : vt S ⊆ X := subset_union_left
  have XT : vt T ⊆ X := subset_union_right
  let _ := actOm XS
  let _ := actOm XT
  set δ : ℝ := 16 * L ^ 2 / n with hδ
  have dX : (X.card : ℝ) ^ 2 / n ≤ δ := by
    rw [hδ]
    refine div_le_div_of_nonneg_right ?_ n0.le
    have : (X.card : ℝ) ≤ 4 * L := by exact_mod_cast cX
    calc _ ≤ (4 * (L : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      _ = _ := by ring
  have δ0 : 0 ≤ δ := by positivity
  have δ1 : δ ≤ 1 / 4 := by
    rw [hδ, div_le_iff₀ n0]
    have : ((64 * (L + 1) ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have cS : Fintype.card (Om S) = (Om S).card := Fintype.card_coe _
  have cT : Fintype.card (Om T) = (Om T).card := Fintype.card_coe _
  have filt : ∀ (W : Finset (Fin (2 * n) × Fin (2 * n))) (P : Perm (Fin (2 * n)) → Prop),
      ((univ.filter fun y : Om W => ¬ P y.1).card : ℝ) = ((Om W).filter fun y => ¬ P y).card := by
    intro W P
    rw [card_filter, card_filter]
    exact_mod_cast (sum_coe_sort (Om W) fun y => if ¬ P y then 1 else 0)
  have small : ∀ (W : Finset (Fin (2 * n) × Fin (2 * n))) (hW : Valid W) (wL : W.card ≤ L) (σ : Perm (Fin (2 * n)))
      (hσ : IsMatching σ), ∑ y : Om W, (if Gen X W y.1 then 0 else kk σ y.1) ≤ 2 * pp n * δ * (Om W).card := by
    intro W hW wL σ hσ
    have h1 := rowN_le (by omega) hσ hW (by omega) h0 X
    rw [sum_coe_sort (Om W) fun y => if Gen X W y then 0 else kk σ y]
    calc _ = (((Om W).filter fun τ => ¬ Gen X W τ ∧ con σ τ).card : ℝ) := by
          rw [card_filter, Nat.cast_sum]
          exact sum_congr rfl fun τ _ => by unfold kk; by_cases a : Gen X W τ <;> by_cases b : con σ τ <;> simp [a, b]
      _ ≤ _ := h1
      _ ≤ 2 * pp n * δ * (Om W).card := by gcongr
  have h := kernel_close (U := {v // v ∉ X}) (k := fun (y : Om S) (z : Om T) => kk y.1 z.1) (h := n / 2 + 2) (p := pp n) (δ := δ)
    (m := mean S T)
    (fun g y z => by
      change kk (cj _ y.1) (cj _ z.1) = _
      unfold kk; rw [con_cj])
    (fun y z => by unfold kk; split_ifs <;> simp) (by omega)
    (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; omega)
    (fun z a b => fix_gen XT (by omega) z a b)
    (fun y => Gen X S y.1) (fun z => Gen X T z.1) (fun φ hφ x y => const_gen XS φ hφ x y) (fun φ hφ x y => const_gen XT φ hφ x y)
    p0 δ0 δ1 (by rw [cS]; exact card_pos.2 neS) (by rw [cT]; exact card_pos.2 neT)
    (by
      rw [cS, filt S (Gen X S)]
      exact (nongen_le hS (by omega) X).trans (mul_le_mul_of_nonneg_right dX (Nat.cast_nonneg _)))
    (by
      rw [cT, filt T (Gen X T)]
      exact (nongen_le hT (by omega) X).trans (mul_le_mul_of_nonneg_right dX (Nat.cast_nonneg _)))
    (fun y => by
      rw [cT, sum_coe_sort (Om T) fun z => kk y.1 z, sum_kk]
      exact row_le_two (by omega) (mem_Om.1 y.2).1 hT (by omega) h0)
    (fun z => by
      rw [cS, sum_coe_sort (Om S) fun y => kk y z.1, sum_congr rfl fun y _ => kk_comm y z.1, sum_kk]
      exact row_le_two (by omega) (mem_Om.1 z.2).1 hS (by omega) h0)
    (fun y => by rw [cT]; exact small T hT tL y.1 (mem_Om.1 y.2).1)
    (fun z => by
      rw [cS, sum_congr rfl fun y _ => by rw [kk_comm]]
      exact small S hS sL z.1 (mem_Om.1 z.2).1)
    (by
      rw [cS, cT, sum_coe_sort (Om S) fun y => ∑ z : Om T, kk y z.1, sum_congr rfl fun y _ => sum_coe_sort (Om T) fun z => kk y z]
      unfold mean
      have a0 : ((Om S).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 neS).ne'
      have b0 : ((Om T).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 neT).ne'
      field_simp)
    (fun y => f y.1) (fun z => g z.1)
  have e1 : ∑ y : Om S, ∑ z : Om T, (kk y.1 z.1 - mean S T) * f y.1 * g z.1 =
      ∑ σ ∈ Om S, ∑ τ ∈ Om T, (kk σ τ - mean S T) * f σ * g τ := by
    rw [sum_coe_sort (Om S) fun y => ∑ z : Om T, (kk y z.1 - mean S T) * f y * g z.1]
    exact sum_congr rfl fun y _ => sum_coe_sort (Om T) fun z => (kk y z - mean S T) * f y * g z
  have e2 : nn (fun y : Om S => f y.1) = Real.sqrt (∑ σ ∈ Om S, f σ ^ 2) := by
    unfold nn; rw [ip_sq, sum_coe_sort (Om S) fun y => f y ^ 2]
  have e3 : nn (fun y : Om T => g y.1) = Real.sqrt (∑ σ ∈ Om T, g σ ^ 2) := by
    unfold nn; rw [ip_sq, sum_coe_sort (Om T) fun y => g y ^ 2]
  rw [e1, e2, e3, cS, cT] at h
  refine h.trans ?_
  have hh : (n : ℝ) / 2 ≤ ((n / 2 + 2 : ℕ) : ℝ) - 1 := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    push_cast; linarith
  gcongr

/-- The mean is at most `(1 + 2L/n) pp n`. -/
theorem mean_le {L : ℕ} (hT : Valid T) (tL : T.card ≤ L) (hn : 64 * (L + 1) ^ 2 ≤ n)
    (h0 : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).Nonempty) : mean S T ≤ (1 + 2 * L / n) * pp n := by
  have hL : 64 * L + 64 ≤ n := by nlinarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p0 := pp_pos h0
  unfold mean
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  calc _ ≤ ∑ _σ ∈ Om S, (1 + 2 * L / n) * (pp n * (Om T).card) := sum_le_sum fun σ hσ => by
        rw [sum_kk]
        refine (row_le (by omega) (mem_Om.1 hσ).1 hT (by omega) h0).trans ?_
        gcongr
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

lemma mean_nonneg : 0 ≤ mean S T := by
  unfold mean kk
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)

/-- If the prescribed edges of the two sides have no common vertex, the mean is at least `(1 - 48L²/n) pp n`. -/
theorem le_mean {L : ℕ} (hS : Valid S) (hT : Valid T) (sL : S.card ≤ L) (tL : T.card ≤ L) (hn : 64 * (L + 1) ^ 2 ≤ n)
    (hd : Disjoint (vt S) (vt T)) (neS : (Om S).Nonempty) (neT : (Om T).Nonempty) :
    (1 - 48 * L ^ 2 / n) * pp n ≤ mean S T := by
  have h0 : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).Nonempty :=
    neS.imp fun σ h => mem_Om.2 ⟨(mem_Om.1 h).1, by simp⟩
  have hL : 64 * L + 64 ≤ n := by nlinarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p0 := pp_pos h0
  set P := pp n with hP
  set b : ℝ := (((Om T).card : ℕ) : ℝ) with hb
  have b0 : 0 < b := by rw [hb]; exact_mod_cast card_pos.2 neT
  set δ : ℝ := 16 * L ^ 2 / n with hδ
  have δ0 : 0 ≤ δ := by positivity
  have dX : ∀ X : Finset (Fin (2 * n)), X.card ≤ 4 * L → (X.card : ℝ) ^ 2 / n ≤ δ := by
    intro X cX
    rw [hδ]
    refine div_le_div_of_nonneg_right ?_ n0.le
    have : (X.card : ℝ) ≤ 4 * L := by exact_mod_cast cX
    calc _ ≤ (4 * (L : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      _ = _ := by ring
  set X := vt S ∪ vt T with hX
  have cX : X.card ≤ 4 * L := (card_marked hS hT).trans (by omega)
  have cT : (vt T).card ≤ 4 * L := by rw [card_vt hT]; omega
  -- a generic row
  obtain ⟨σ₀, hσ₀, gσ₀⟩ : ∃ σ₀ ∈ Om S, Gen X S σ₀ := by
    by_contra hc
    push Not at hc
    have h1 := nongen_le hS (by omega) X
    rw [filter_true_of_mem fun σ hσ => hc σ hσ] at h1
    have h2 : (0 : ℝ) < (Om S).card := by exact_mod_cast card_pos.2 neS
    have h3 : δ ≤ 1 / 4 := by
      rw [hδ, div_le_iff₀ n0]
      have : ((64 * (L + 1) ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this
      nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    nlinarith [dX X cX]
  -- all generic rows have the same sum
  have toG : ∀ σ ∈ Om S, Gen X S σ → σ ∈ Om (∅ : Finset (Fin (2 * n) × Fin (2 * n))) ∧ Gen (vt T) ∅ σ := by
    intro σ hσ g
    refine ⟨mem_Om.2 ⟨(mem_Om.1 hσ).1, by simp⟩, fun x hx _ h => ?_⟩
    exact g x (mem_union_right _ hx) (Finset.disjoint_right.1 hd hx) (mem_union_right _ h)
  have same : ∀ σ ∈ Om (∅ : Finset (Fin (2 * n) × Fin (2 * n))), Gen (vt T) ∅ σ → rc σ T = rc σ₀ T := by
    intro σ hσ g
    obtain ⟨h1, h2⟩ := toG σ₀ hσ₀ gσ₀
    refine gen_connected (X := vt T) (T := ∅) (by simp [vt_empty]) (fun ρ => rc ρ T = rc σ₀ T) (fun ρ hρ a b ha hb hR => ?_)
      hσ g _ σ₀ h1 h2 rfl rfl
    rw [← hR]
    unfold rc
    refine (card_bij (fun τ _ => cj (swap a b) τ) (fun τ hτ => ?_) (fun τ _ τ' _ e => ?_) fun τ hτ => ?_).symm
    · obtain ⟨h3, h4⟩ := mem_filter.1 hτ
      exact mem_filter.2 ⟨cj_mem (fun x hx => swap_fix ha hb hx) subset_rfl h3, (con_cj _).2 h4⟩
    · have := congrArg (cj (swap a b)⁻¹) e
      rwa [cj_inv, cj_inv] at this
    · obtain ⟨h3, h4⟩ := mem_filter.1 hτ
      refine ⟨cj (swap a b)⁻¹ τ, mem_filter.2 ⟨cj_mem (fun x hx => by rw [swap_inv]; exact swap_fix ha hb hx) subset_rfl h3, ?_⟩,
        cj_inv' _ _⟩
      rw [← con_cj (swap a b), cj_inv']; exact h4
  -- double counting
  have tot : ∑ σ ∈ Om (∅ : Finset (Fin (2 * n) × Fin (2 * n))), (rc σ T : ℝ) = b * (P * (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card) := by
    have O0 : ((Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 h0).ne'
    have e : P * (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card = rr n 0 := div_mul_cancel₀ _ O0
    rw [e, sum_congr rfl fun σ _ => (sum_kk σ T).symm, sum_comm, hb, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun τ hτ => ?_
    rw [sum_congr rfl fun σ _ => kk_comm σ τ, sum_kk, rc_empty (by omega) rfl (mem_Om.1 hτ).1]
    simp [rr]
  set O : ℝ := (((Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card : ℕ) : ℝ) with hO
  have O0 : 0 < O := by rw [hO]; exact_mod_cast card_pos.2 h0
  have r0 : (1 - 2 * δ) * (P * b) ≤ rc σ₀ T := by
    have h1 : ∑ σ ∈ Om (∅ : Finset (Fin (2 * n) × Fin (2 * n))), (rc σ T : ℝ) ≤ O * rc σ₀ T + δ * O * (2 * P * b) := by
      calc _ ≤ ∑ σ ∈ Om (∅ : Finset (Fin (2 * n) × Fin (2 * n))), ((rc σ₀ T : ℝ) + if ¬ Gen (vt T) ∅ σ then 2 * P * b else 0) :=
            sum_le_sum fun σ hσ => by
              by_cases g : Gen (vt T) ∅ σ
              · rw [same σ hσ g, if_neg (not_not.2 g), add_zero]
              · rw [if_pos g]
                have := row_le_two (by omega) (mem_Om.1 hσ).1 hT (by omega) h0
                have h2 : (0 : ℝ) ≤ rc σ₀ T := Nat.cast_nonneg _
                linarith
        _ = O * rc σ₀ T + ((Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).filter fun σ => ¬ Gen (vt T) ∅ σ).card * (2 * P * b) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          have h2 := nongen_le (T := ∅) (n := n) valid_empty (by simp; omega) (vt T)
          have h3 : (((Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).filter fun σ => ¬ Gen (vt T) ∅ σ).card : ℝ) ≤ δ * O :=
            h2.trans (mul_le_mul_of_nonneg_right (dX _ cT) O0.le)
          gcongr
    rw [tot] at h1
    refine le_of_mul_le_mul_left ?_ O0
    linarith
  unfold mean
  have a0 : (0 : ℝ) < (Om S).card := by exact_mod_cast card_pos.2 neS
  rw [le_div_iff₀ (by positivity)]
  have h1 : ((Om S).card : ℝ) * (1 - δ) ≤ ((Om S).filter fun σ => Gen X S σ).card := by
    have h2 := (nongen_le hS (by omega) X).trans (mul_le_mul_of_nonneg_right (dX X cX) a0.le)
    have h3 : (((Om S).filter fun σ => Gen X S σ).card : ℝ) + ((Om S).filter fun σ => ¬ Gen X S σ).card = (Om S).card := by
      exact_mod_cast card_filter_add_card_filter_not (s := Om S) (Gen X S)
    linarith
  calc (1 - 48 * L ^ 2 / n) * P * ((Om S).card * b) = (1 - 3 * δ) * ((Om S).card * (P * b)) := by rw [hδ]; ring
    _ ≤ ((Om S).card * (1 - δ)) * ((1 - 2 * δ) * (P * b)) := by
      have : 0 ≤ δ ^ 2 * ((Om S).card * (P * b)) := by positivity
      nlinarith
    _ ≤ ((Om S).filter fun σ => Gen X S σ).card * (rc σ₀ T : ℝ) := by
      by_cases hs : 0 ≤ (1 - 2 * δ) * (P * b)
      · exact mul_le_mul h1 r0 hs (Nat.cast_nonneg _)
      · have h2 : (1 - 2 * δ) < 0 := by
          by_contra h3; exact hs (mul_nonneg (not_lt.1 h3) (by positivity))
        have h4 : δ ≤ 1 / 4 := by
          rw [hδ, div_le_iff₀ n0]
          have : ((64 * (L + 1) ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
          push_cast at this
          nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
        linarith
    _ = ∑ σ ∈ (Om S).filter fun σ => Gen X S σ, ∑ τ ∈ Om T, kk σ τ := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun σ hσ => ?_
      obtain ⟨h2, h3⟩ := mem_filter.1 hσ
      obtain ⟨h4, h5⟩ := toG σ h2 h3
      rw [sum_kk, same σ h4 h5]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun σ _ _ =>
      sum_nonneg fun τ _ => by unfold kk; split_ifs <;> norm_num

end
end CircularSchedules.Kernel
