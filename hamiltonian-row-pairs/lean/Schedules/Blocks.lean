module

public import Schedules.Process
public import Schedules.Limit

@[expose] public section

/-!
# Blocks of rounds: the combinatorics of the blocks, and some elementary lemmas
-/

namespace Schedules

open Finset Equiv Filter
open scoped Topology

variable {N l : ℕ}

/-- Number of colours of `A` among the first `k`. -/
def aA (A : Finset ℕ) (k : ℕ) : ℝ := ((range k).filter (· ∈ A)).card

theorem two_mul_sum_rel (s : Finset ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ a b, g a b = g b a) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (h1 : ∀ a b, R a b → ¬ R b a) (h2 : ∀ a b, a ≠ b → R a b ∨ R b a) :
    2 * ∑ a ∈ s, ∑ b ∈ s, (if R a b then g a b else 0) = ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then g a b else 0 := by
  rw [two_mul]
  conv_lhs => rw [add_comm]; lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    have : ¬ R a a := fun h => h1 a a h h
    simp [this]
  · rcases h2 a b hab with h | h
    · simp [h, h1 a b h, hab]
    · simp [h, h1 b a h, hab, hg b a]

/-- Number of colours `a, a + K, a + 2 K, ...` below `D`. -/
def sz (K D a : ℕ) : ℕ := (D + K - 1 - a) / K

theorem lt_sz {K D a i : ℕ} (ha : a < K) : i < sz K D a ↔ a + i * K < D := by
  unfold sz
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul]
  omega

theorem sum_blocks {M : Type*} [AddCommMonoid M] {K : ℕ} (hK : 0 < K) (D : ℕ) (φ : ℕ → M) :
    ∑ c ∈ range D, φ c = ∑ a : Fin K, ∑ i ∈ range (sz K D a), φ (a + i * K) := by
  rw [sum_sigma']
  refine sum_nbij' (fun c => ⟨⟨c % K, Nat.mod_lt c hK⟩, c / K⟩) (fun p => p.1 + p.2 * K) (fun c hc => ?_) (fun p hp => ?_)
    (fun c _ => ?_) (fun p hp => ?_) fun c _ => ?_
  · rw [mem_sigma, mem_range, lt_sz (Nat.mod_lt c hK)]
    exact ⟨mem_univ _, by rw [mul_comm, Nat.mod_add_div]; exact mem_range.1 hc⟩
  · rw [mem_sigma, mem_range, lt_sz p.1.2] at hp
    exact mem_range.2 hp.2
  · dsimp only; rw [mul_comm, Nat.mod_add_div]
  · obtain ⟨a, i⟩ := p
    have h1 : ((a : ℕ) + i * K) % K = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
    have h2 : ((a : ℕ) + i * K) / K = i := by rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt a.2, zero_add]
    simp only [h1, h2]
  · dsimp only; rw [mul_comm, Nat.mod_add_div]

theorem sum_sz {K : ℕ} (hK : 0 < K) (D : ℕ) : ∑ a : Fin K, sz K D a = D := by
  have h := sum_blocks hK D fun _ => 1
  simpa using h.symm

/-- Any two injective tuples are exchanged by a permutation. -/
theorem exists_perm_comp {κ I : Type*} [Fintype κ] [Fintype I] [DecidableEq I] (p q : κ ↪ I) :
    ∃ π : Perm I, ∀ k, π (p k) = q k := by
  classical
  let e : {x // x ∈ Set.range p} ≃ {x // x ∈ Set.range q} :=
    (Equiv.ofInjective p p.injective).symm.trans (Equiv.ofInjective q q.injective)
  refine ⟨e.extendSubtype, fun k => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self k)]
  simp [e, Equiv.ofInjective_symm_apply]

theorem blockStart_add_le {l : ℕ} (ℓ : Fin l → ℕ) (a : Fin l) : blockStart ℓ a + ℓ a ≤ ∑ b, ℓ b := by
  have h : blockStart ℓ a + ℓ a = ∑ b ∈ insert a (Iio a), ℓ b := by
    rw [sum_insert (by simp), add_comm]; rfl
  rw [h]
  exact sum_le_sum_of_subset (subset_univ _)

theorem blockStart_add_le_of_lt {l : ℕ} (ℓ : Fin l → ℕ) {a b : Fin l} (h : a < b) :
    blockStart ℓ a + ℓ a ≤ blockStart ℓ b := by
  have e : blockStart ℓ a + ℓ a = ∑ b ∈ insert a (Iio a), ℓ b := by
    rw [sum_insert (by simp), add_comm]; rfl
  rw [e]
  refine sum_le_sum_of_subset fun c hc => ?_
  rcases mem_insert.1 hc with rfl | hc
  · exact mem_Iio.2 h
  · exact mem_Iio.2 ((mem_Iio.1 hc).trans h)

theorem exists_placement {D l : ℕ} (ℓ : Fin l → ℕ) (hT : ∑ a, ℓ a ≤ D) (φ : Fin l → ℕ → ℕ)
    (hφ : ∀ a i, i < ℓ a → φ a i < D)
    (hinj : ∀ a i b k, i < ℓ a → k < ℓ b → φ a i = φ b k → a = b ∧ i = k) :
    ∃ ρ : Perm (Fin D), ∀ a i, i < ℓ a → ∃ h : blockStart ℓ a + i < D, (ρ ⟨blockStart ℓ a + i, h⟩ : ℕ) = φ a i := by
  have hb : ∀ a i, i < ℓ a → blockStart ℓ a + i < D := fun a i hi => by
    have := blockStart_add_le ℓ a; omega
  let p : (Σ a : Fin l, Fin (ℓ a)) ↪ Fin D := ⟨fun z => ⟨blockStart ℓ z.1 + z.2, hb _ _ z.2.2⟩, by
    rintro ⟨a, i⟩ ⟨b, k⟩ e
    have e : blockStart ℓ a + i = blockStart ℓ b + k := congrArg Fin.val e
    have hi := i.2
    have hk := k.2
    rcases lt_trichotomy a b with h | h | h
    · have := blockStart_add_le_of_lt ℓ h; omega
    · subst h
      have : i = k := Fin.ext (by omega)
      rw [this]
    · have := blockStart_add_le_of_lt ℓ h; omega⟩
  let q : (Σ a : Fin l, Fin (ℓ a)) ↪ Fin D := ⟨fun z => ⟨φ z.1 z.2, hφ _ _ z.2.2⟩, by
    rintro ⟨a, i⟩ ⟨b, k⟩ e
    obtain ⟨h1, h2⟩ := hinj a i b k i.2 k.2 (congrArg Fin.val e)
    subst h1
    have : i = k := Fin.ext h2
    rw [this]⟩
  obtain ⟨ρ, hρ⟩ := exists_perm_comp p q
  exact ⟨ρ, fun a i hi => ⟨hb a i hi, congrArg Fin.val (hρ ⟨a, ⟨i, hi⟩⟩)⟩⟩

theorem sum_orderEmb {K : ℕ} (J : Finset (Fin K)) (G : Fin K → Fin K → ℝ) :
    ∑ a : Fin J.card, ∑ b ∈ Ici a, G (J.orderEmbOfFin rfl a) (J.orderEmbOfFin rfl b) =
      ∑ x ∈ J, ∑ y ∈ J, if x ≤ y then G x y else 0 := by
  have e : ∀ h : Fin K → ℝ, ∑ x ∈ J, h x = ∑ a : Fin J.card, h (J.orderEmbOfFin rfl a) := by
    intro h
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ J rfl]
    exact sum_image fun a _ b _ hab => (J.orderEmbOfFin rfl).injective hab
  rw [e]
  refine sum_congr rfl fun a _ => ?_
  rw [e]
  simp only [OrderEmbedding.le_iff_le]
  rw [← sum_filter]
  exact sum_congr (by ext b; simp) fun _ _ => rfl

/-- The rounds of the block `a`. -/
def blk (ℓ : Fin l → ℕ) (a : Fin l) : Finset ℕ := Ico (blockStart ℓ a) (blockStart ℓ a + ℓ a)

theorem blk_end_le (ℓ : Fin l → ℕ) {a b : Fin l} (ab : a < b) : blockStart ℓ a + ℓ a ≤ blockStart ℓ b := by
  have h : insert a (Iio a) ⊆ Iio b := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact mem_Iio.2 ab
    · exact mem_Iio.2 ((mem_Iio.1 hc).trans ab)
  have := sum_le_sum_of_subset (f := ℓ) h
  rw [sum_insert (by simp)] at this
  unfold blockStart
  omega

theorem blk_le_total (ℓ : Fin l → ℕ) (b : Fin l) : blockStart ℓ b + ℓ b ≤ ∑ a, ℓ a := by
  have := sum_le_sum_of_subset (f := ℓ) (subset_univ (insert b (Iio b)))
  rw [sum_insert (by simp)] at this
  unfold blockStart
  omega

theorem blk_disj (ℓ : Fin l → ℕ) {a b : Fin l} {t : ℕ} (ha : t ∈ blk ℓ a) (hb : t ∈ blk ℓ b) : a = b := by
  unfold blk at ha hb
  rw [mem_Ico] at ha hb
  rcases lt_trichotomy a b with q | q | q
  · have := blk_end_le ℓ q; omega
  · exact q
  · have := blk_end_le ℓ q; omega

theorem blk_Disjoint (ℓ : Fin l → ℕ) {a b : Fin l} (ne : a ≠ b) : Disjoint (blk ℓ a) (blk ℓ b) :=
  disjoint_left.2 fun _ ha hb => ne (blk_disj ℓ ha hb)

theorem aA_blk (s len t : ℕ) : aA (Ico s (s + len)) t = ((min t (s + len) - s : ℕ) : ℝ) := by
  unfold aA
  have : (range t).filter (· ∈ Ico s (s + len)) = Ico s (min t (s + len)) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]

theorem aA_blk_at (ℓ : Fin l → ℕ) {a b : Fin l} (ab : a ≤ b) {k : ℕ} (hk : k < ℓ b) :
    aA (blk ℓ a) (blockStart ℓ b + k) = if a < b then (ℓ a : ℝ) else k := by
  unfold blk
  rw [aA_blk]
  split_ifs with q
  · have := blk_end_le ℓ q
    congr 1; omega
  · obtain rfl : a = b := le_antisymm ab (not_lt.1 q)
    congr 1; omega

/-- `Σ_t a_a(t)` over the block `b`. -/
noncomputable def Pab (ℓ : Fin l → ℕ) (a b : Fin l) : ℝ :=
  if a < b then (ℓ a : ℝ) * ℓ b else (ℓ b : ℝ) * ((ℓ b : ℝ) - 1) / 2

theorem sum_aA_blk (ℓ : Fin l → ℕ) {a b : Fin l} (ab : a ≤ b) :
    ∑ k ∈ range (ℓ b), aA (blk ℓ a) (blockStart ℓ b + k) = Pab ℓ a b := by
  rw [sum_congr rfl fun k hk => aA_blk_at ℓ ab (mem_range.1 hk)]
  unfold Pab
  split_ifs with q
  · rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  · have gauss : ∀ m : ℕ, ∑ k ∈ range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
    exact gauss _

theorem sum_range_blk (ℓ : Fin l → ℕ) (b : Fin l) (f : ℕ → ℝ) :
    ∑ t ∈ range (∑ a, ℓ a), (if t ∈ blk ℓ b then f t else 0) = ∑ k ∈ range (ℓ b), f (blockStart ℓ b + k) := by
  rw [sum_ite_mem]
  have : range (∑ a, ℓ a) ∩ blk ℓ b = blk ℓ b := by
    refine inter_eq_right.2 fun t ht => ?_
    unfold blk at ht
    rw [mem_Ico] at ht
    rw [mem_range]
    have := blk_le_total ℓ b
    omega
  rw [this]
  unfold blk
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem sq_one (s : Finset (Fin l)) (P : Fin l → Prop) [DecidablePred P] (uniq : ∀ b b', P b → P b' → b = b')
    (f : Fin l → ℝ) : (∑ b ∈ s, if P b then f b else 0) ^ 2 = ∑ b ∈ s, if P b then f b ^ 2 else 0 := by
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun b hb => ?_
  by_cases q : P b
  · rw [sum_eq_single b]
    · rw [if_pos q, if_pos q, sq]
    · intro b' _ ne
      rw [if_neg fun q' => ne (uniq _ _ q' q), mul_zero]
    · exact fun c => absurd hb c
  · simp only [if_neg q, zero_mul, sum_const_zero]

theorem norm_cexp_sub (x y : ℝ) : ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have e : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem four_bound {s : Finset (Fin l)} (mu z : Fin l → ℝ) {M : ℝ} (hM : ∑ a ∈ s, |mu a| ≤ M) :
    (∑ a ∈ s, mu a * z a) ^ 4 ≤ M ^ 4 * ∑ a ∈ s, z a ^ 4 := by
  have M0 : 0 ≤ M := (sum_nonneg fun _ _ => abs_nonneg _).trans hM
  rcases s.eq_empty_or_nonempty with e | ne
  · subst e; simp
  obtain ⟨m, ms, mx⟩ := s.exists_max_image (fun a => |z a|) ne
  have b : |∑ a ∈ s, mu a * z a| ≤ M * |z m| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum fun a ha => ?_) (le_trans (le_of_eq (sum_mul s (fun a => |mu a|) |z m|).symm)
      (mul_le_mul_of_nonneg_right hM (abs_nonneg _)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (mx a ha) (abs_nonneg _)
  have even4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => Even.pow_abs (by decide) x
  have p := pow_le_pow_left₀ (abs_nonneg _) b 4
  rw [mul_pow, even4, even4] at p
  refine p.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg M0 _))
  exact single_le_sum (f := fun a => z a ^ 4) (fun a _ => by positivity) ms

theorem sum_quad {K : ℕ} (s : Fin K → ℝ) :
    ∑ x, ∑ y, (if x ≤ y then (if x = y then s x ^ 2 / 8 else s x * s y / 4) else 0) = (∑ x, s x) ^ 2 / 8 := by
  have h1 : ∑ x, ∑ y, (if x ≤ y then (if x = y then s x ^ 2 / 8 else s x * s y / 4) else 0) =
      ∑ x, ∑ y, (if y ≤ x then (if x = y then s x ^ 2 / 8 else s x * s y / 4) else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : x = y
    · subst h; rfl
    · have h' : ¬ y = x := fun e => h e.symm
      simp only [h, h', if_false, mul_comm]
  have h2 : ∑ x, ∑ y, (if x ≤ y then (if x = y then s x ^ 2 / 8 else s x * s y / 4) else 0) +
      ∑ x, ∑ y, (if y ≤ x then (if x = y then s x ^ 2 / 8 else s x * s y / 4) else 0) = (∑ x, s x) ^ 2 / 4 := by
    rw [sq, sum_mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with h | h | h
    · simp [h.le, not_le.2 h, h.ne]
    · subst h; simp; ring
    · simp [h.le, not_le.2 h, h.ne']
  linarith

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- If `exp (i t d n) → 1` for every `t`, then `d n → 0`. -/
theorem tendsto_zero_of_exp {d : ℕ → ℝ}
    (h : ∀ t : ℝ, Tendsto (fun n => Complex.exp (Complex.I * (t * d n : ℝ))) atTop (𝓝 1)) : Tendsto d atTop (𝓝 0) := by
  let ν : ℕ → ProbabilityMeasure ℝ := fun n => ⟨Measure.dirac (d n), inferInstance⟩
  let ν₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have h1 : Tendsto ν atTop (𝓝 ν₀) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    have e : ∀ x : ℝ, charFun (Measure.dirac x) t = Complex.exp (Complex.I * (t * x : ℝ)) := by
      intro x
      rw [charFun_apply_real, integral_dirac]
      congr 1; push_cast; ring
    simp only [ν, ν₀, ProbabilityMeasure.coe_mk, e]
    simpa using h t
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1)
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => min 1 |x|) (by fun_prop) 1 fun x => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg x))]; exact min_le_left _ _)
  simp only [ν, ν₀, ProbabilityMeasure.coe_mk, BoundedContinuousFunction.coe_ofNormedAddCommGroup, integral_dirac,
    abs_zero, min_eq_right zero_le_one] at h2
  rw [Metric.tendsto_nhds] at h2 ⊢
  intro ε hε
  filter_upwards [h2 (min ε 1) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))] at hn
  rcases min_lt_iff.1 (lt_of_lt_of_le hn (le_refl _)) with h3 | h3
  · exact absurd h3 (not_lt.2 (min_le_right _ _))
  · exact h3.trans_le (min_le_left _ _)

end

end Schedules
