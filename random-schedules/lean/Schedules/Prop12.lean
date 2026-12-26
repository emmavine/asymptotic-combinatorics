module

public import Schedules.Lemma11J

/-!
# Proposition 12
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix Filter
open scoped Topology

variable {N l : ℕ}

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

/-- Coefficient of `Y^{I_a}` at the round `t`. -/
noncomputable def muc (N : ℕ) (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) (a : Fin l) (t : ℕ) : ℝ :=
  (∑ b ∈ Ici a, if t ∈ blk ℓ b then lam a b else 0) / (4 * N)

noncomputable def phi (N : ℕ) (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) (g : List (Perm (Fin N)))
    (σ : Perm (Fin N)) : ℝ :=
  ∑ a, muc N ℓ lam a g.length * YA (blk ℓ a) g σ

/-- The centred increment. -/
noncomputable def xi (N : ℕ) (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) (g : List (Perm (Fin N)))
    (σ : Perm (Fin N)) : ℝ :=
  phi N ℓ lam g σ - (qKern N).mean (phi N ℓ lam g) g

theorem mean_xi (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) (g : List (Perm (Fin N))) :
    (qKern N).mean (xi N ℓ lam g) g = 0 := by
  unfold xi
  rw [(qKern N).mean_sub, (qKern N).mean_const, sub_self]

theorem xi_good {ℓ : Fin l → ℕ} {lam : Fin l → Fin l → ℝ} {g : List (Perm (Fin N))} (hg : Sched g)
    (ne : (nextSet g).Nonempty) (σ : Perm (Fin N)) :
    xi N ℓ lam g σ = ∑ a, muc N ℓ lam a g.length * (YA (blk ℓ a) g σ - Bst (blk ℓ a) g) := by
  unfold xi
  rw [mean_ex ne]
  have : ex (hostGraph g) (phi N ℓ lam g) = ∑ a, muc N ℓ lam a g.length * Bst (blk ℓ a) g := by
    unfold phi
    rw [ex_sum]
    exact sum_congr rfl fun a _ => by rw [ex_const_mul, Bst_eq]
  rw [this]
  unfold phi
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

theorem sum_abs_muc (hN : 0 < N) (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) (t : ℕ) :
    ∑ a, |muc N ℓ lam a t| ≤ (∑ a, ∑ b, |lam a b|) / (4 * N) := by
  have c : (0 : ℝ) < 4 * N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    linarith
  unfold muc
  simp only [abs_div, abs_of_pos c]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) c.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun b _ => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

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

/-- The limit variance at finite size. -/
theorem sum_w (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) :
    ∑ t ∈ range (∑ a, ℓ a), ∑ a, muc N ℓ lam a t ^ 2 * (4 * aA (blk ℓ a) t) =
      ∑ a, ∑ b ∈ Ici a, lam a b ^ 2 * (Pab ℓ a b / (4 * (N : ℝ) ^ 2)) := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have e : ∀ t, muc N ℓ lam a t ^ 2 * (4 * aA (blk ℓ a) t) =
      ∑ b ∈ Ici a, (if t ∈ blk ℓ b then lam a b ^ 2 / (4 * (N : ℝ) ^ 2) * aA (blk ℓ a) t else 0) := by
    intro t
    unfold muc
    rw [div_pow, sq_one (Ici a) (fun b => t ∈ blk ℓ b) (fun b b' h h' => blk_disj ℓ h h'), sum_div, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    split_ifs
    · ring
    · ring
  rw [sum_congr rfl fun t _ => e t, sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_range_blk ℓ b (fun t => lam a b ^ 2 / (4 * (N : ℝ) ^ 2) * aA (blk ℓ a) t), ← mul_sum,
    sum_aA_blk ℓ (mem_Ici.1 hb)]
  ring

theorem rnd_take {h : List (Perm (Fin N))} {i t : ℕ} (it : i < t) : rnd (h.take t) i = rnd h i := by
  unfold rnd
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt it]

theorem pathSum_range (ξ : List (Perm (Fin N)) → Perm (Fin N) → ℝ) (h : List (Perm (Fin N))) :
    pathSum ξ h = ∑ t ∈ range h.length, ξ (h.take t) (rnd h t) := by
  unfold pathSum
  rw [← Fin.sum_univ_eq_sum_range (fun t => ξ (h.take t) (rnd h t))]
  refine sum_congr rfl fun t _ => ?_
  unfold rnd
  rw [List.getD_eq_getElem _ _ t.2, List.get_eq_getElem]

theorem blockStat_eq {ℓ : Fin l → ℕ} {h : List (Perm (Fin N))} (hh : Sched h) (hl : h.length = ∑ a, ℓ a)
    {a b : Fin l} (ab : a ≤ b) :
    (blockStat h ℓ a b : ℝ) = ∑ k ∈ range (ℓ b),
      YA (blk ℓ a) (h.take (blockStart ℓ b + k)) (rnd h (blockStart ℓ b + k)) / 4 := by
  unfold blockStat
  rw [sum_comm]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  set t := blockStart ℓ b + k with ht
  have tl : t < h.length := by
    have := blk_le_total ℓ b
    omega
  have len : (h.take t).length = t := by rw [List.length_take]; omega
  have atI : At (blk ℓ a) (h.take t) =
      ((range (ℓ a)).filter fun i => a < b ∨ i < k).image fun i => blockStart ℓ a + i := by
    ext m
    unfold At blk
    rw [len]
    simp only [mem_filter, mem_range, mem_Ico, mem_image]
    rcases lt_or_eq_of_le ab with q | q
    · have := blk_end_le ℓ q
      constructor
      · rintro ⟨-, m1, m2⟩
        exact ⟨m - blockStart ℓ a, ⟨by omega, Or.inl q⟩, by omega⟩
      · rintro ⟨i, ⟨i1, -⟩, rfl⟩
        exact ⟨by omega, by omega, by omega⟩
    · subst q
      constructor
      · rintro ⟨m0, m1, m2⟩
        exact ⟨m - blockStart ℓ a, ⟨by omega, Or.inr (by omega)⟩, by omega⟩
      · rintro ⟨i, ⟨i1, i2⟩, rfl⟩
        have i3 : i < k := i2.resolve_left (lt_irrefl _)
        exact ⟨by omega, by omega, by omega⟩
  unfold YA
  rw [atI, sum_image fun x _ y _ e => by omega, sum_filter, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  split_ifs with q
  swap
  · simp
  have it : blockStart ℓ a + i < t := by
    rcases q with q | q
    · have := blk_end_le ℓ q; omega
    · rcases lt_or_eq_of_le ab with q' | q'
      · have := blk_end_le ℓ q'; omega
      · subst q'; omega
  have il : blockStart ℓ a + i < h.length := it.trans tl
  have m1 := rnd_matching hh il
  have m2 := rnd_matching hh tl
  have d : ∀ v, rnd h (blockStart ℓ a + i) v ≠ rnd h t v := rnd_ne hh il tl it.ne
  have f := four_mul_fourCycles m1 m2 d
  change (fourCycles (rnd h (blockStart ℓ a + i)) (rnd h t) : ℝ) = _
  rw [rnd_take it, ← f]
  push_cast
  ring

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

set_option maxHeartbeats 1600000 in
theorem proposition12 : Proposition12 := by
  refine ⟨1000000, fun l x ℓ x0 hsum hlim => ?_⟩
  set c : ℕ → Fin l → Fin l → ℝ := fun n a b =>
    ∑ k ∈ range (ℓ n b), bst (2 * n) (blk (ℓ n) a) (blockStart (ℓ n) b + k) / 4 with hc
  have big : ∀ᶠ n in atTop, Big (2 * n) := by
    have t : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
    filter_upwards [t.eventually eventually_big] with n h
    exact h (even_two_mul n)
  have tot : ∀ n, ∑ a, ℓ n a ≤ 2 * n / 1000 := fun n => by
    have := hsum n
    omega
  refine ⟨c, fun lam => ?_, fun ε ε0 => ?_⟩
  swap
  · obtain ⟨n₀, H⟩ := eventually_atTop.1 big
    refine ⟨n₀, fun n hn a b ab => ?_⟩
    have b' := H n hn
    have N0 : (0 : ℝ) < (2 * n : ℕ) := by
      have := b'.large
      exact_mod_cast (show 0 < 2 * n by omega)
    set N := 2 * n with hN
    have main : blockMain N (ℓ n) a b = ∑ k ∈ range (ℓ n b),
        aA (blk (ℓ n) a) (blockStart (ℓ n) b + k) * (1 + 2 / (N : ℝ)) / 4 := by
      rw [← sum_div, ← sum_mul, sum_aA_blk (ℓ n) ab]
      unfold blockMain Pab
      rcases lt_or_eq_of_le ab with q | q
      · rw [if_neg q.ne, if_pos q]; ring
      · subst q
        rw [if_pos rfl, if_neg (lt_irrefl _)]; ring
    have err : |c n a b - blockMain N (ℓ n) a b| ≤
        1000000 * ((ℓ n a : ℝ) * ℓ n b * (∑ a', ℓ n a' : ℕ) / (N : ℝ) ^ 2) := by
      have each : ∀ k ∈ range (ℓ n b), |bst N (blk (ℓ n) a) (blockStart (ℓ n) b + k) / 4 -
          aA (blk (ℓ n) a) (blockStart (ℓ n) b + k) * (1 + 2 / (N : ℝ)) / 4| ≤
          1000000 * ((ℓ n a : ℝ) * (∑ a', ℓ n a' : ℕ) / (N : ℝ) ^ 2) := by
        intro k hk
        rw [mem_range] at hk
        set t := blockStart (ℓ n) b + k with ht
        have tT : t < ∑ a', ℓ n a' := by
          have := blk_le_total (ℓ n) b
          omega
        have tN : t ≤ N / 1000 := by
          have := tot n
          omega
        have s := sizes_of b' tN
        have r := abs_bst_sub (blk (ℓ n) a) s b'.even
        have al : aA (blk (ℓ n) a) t ≤ ℓ n a := by
          unfold blk
          rw [aA_blk]
          exact_mod_cast (show min t (blockStart (ℓ n) a + ℓ n a) - blockStart (ℓ n) a ≤ ℓ n a by omega)
        have tt : (t : ℝ) + 1 ≤ (∑ a', ℓ n a' : ℕ) := by exact_mod_cast (show t + 1 ≤ ∑ a', ℓ n a' by omega)
        have m := mul_le_mul al tt (by positivity) (Nat.cast_nonneg _)
        have m2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left m (show (0 : ℝ) ≤ 1000000 by norm_num))
          (sq_nonneg (N : ℝ))
        rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        have z := (abs_nonneg _).trans r
        have r' := r.trans m2
        rw [mul_div_assoc] at r'
        have a0 := abs_nonneg (bst N (blk (ℓ n) a) t - aA (blk (ℓ n) a) t * (1 + 2 / (N : ℝ)))
        linarith
      rw [main]
      simp only [hc, ← hN]
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_))
      rw [card_range, nsmul_eq_mul]; ring
    have : 0 ≤ ε * (N : ℝ) := mul_nonneg ε0.le N0.le
    linarith
  -- the central limit theorem
  set v : ℝ := ∑ a, ∑ b ∈ Ici a, lam a b ^ 2 * blockVar x a b with hv
  set Lam : ℝ := ∑ a, ∑ b, |lam a b| with hLam
  have Lam0 : 0 ≤ Lam := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have v0 : 0 ≤ v := by
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) ?_
    unfold blockVar
    have := (x0 a).le
    have := (x0 b).le
    split_ifs <;> positivity
  have cast : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id)
  have inv0 : Tendsto (fun n : ℕ => 1 / ((2 * n : ℕ) : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]; exact cast.inv_tendsto_atTop
  have RN0 : Tendsto (fun n : ℕ => Rn (2 * n) / ((2 * n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have t := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 5 by norm_num)).comp cast
    refine t.congr' ?_
    filter_upwards [big] with n b
    have N0 : (0 : ℝ) < (2 * n : ℕ) := by
      have := b.large
      exact_mod_cast (show 0 < 2 * n by omega)
    simp only [Function.comp, Rn]
    rw [show -(2 / 5 : ℝ) = 3 / 5 - 1 by norm_num, Real.rpow_sub N0, Real.rpow_one]
  have lpos : ∀ᶠ n in atTop, ∀ a, 0 < ℓ n a := by
    rw [eventually_all]
    intro a
    filter_upwards [(hlim a).eventually (lt_mem_nhds (x0 a))] with n h
    rcases Nat.eq_zero_or_pos (ℓ n a) with q | q
    · rw [q, Nat.cast_zero, zero_div] at h; exact absurd h (lt_irrefl _)
    · exact q
  set w : ℕ → ℕ → ℝ := fun n t => ∑ a, muc (2 * n) (ℓ n) lam a t ^ 2 * (4 * aA (blk (ℓ n) a) t) with hw
  have wlim : Tendsto (fun n => ∑ t ∈ range (∑ a, ℓ n a), w n t) atTop (𝓝 v) := by
    have e : (fun n => ∑ t ∈ range (∑ a, ℓ n a), w n t) = fun n => ∑ a, ∑ b ∈ Ici a,
        lam a b ^ 2 * (Pab (ℓ n) a b / (4 * ((2 * n : ℕ) : ℝ) ^ 2)) := by
      funext n; exact sum_w (ℓ n) lam
    rw [e, hv]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b hb => Tendsto.const_mul _ ?_
    rcases lt_or_eq_of_le (mem_Ici.1 hb) with q | q
    · have e1 : blockVar x a b = x a * x b / 4 := by unfold blockVar; rw [if_neg q.ne]
      rw [e1]
      refine (((hlim a).mul (hlim b)).div_const 4).congr fun n => ?_
      unfold Pab; rw [if_pos q]; ring
    · subst q
      have e1 : blockVar x a a = x a * (x a - 0) / 8 := by unfold blockVar; rw [if_pos rfl]; ring
      rw [e1]
      refine (((hlim a).mul ((hlim a).sub inv0)).div_const 8).congr fun n => ?_
      unfold Pab; rw [if_neg (lt_irrefl _)]; ring
  -- conditional variances and fourth moments
  set cv : ∀ n, List (Perm (Fin (2 * n))) → ℝ := fun n g =>
    (qKern (2 * n)).mean (fun σ => xi (2 * n) (ℓ n) lam g σ ^ 2) g with hcv
  set cf : ∀ n, List (Perm (Fin (2 * n))) → ℝ := fun n g =>
    (qKern (2 * n)).mean (fun σ => xi (2 * n) (ℓ n) lam g σ ^ 4) g with hcf
  have step : ∀ᶠ n in atTop, ∀ t < ∑ a, ℓ n a,
      (qKern (2 * n)).E t (fun g => |cv n g - w n t|) [] ≤
        (Lam / (4 * ((2 * n : ℕ) : ℝ))) ^ 2 * ((l : ℝ) ^ 2 * (2000000000000000000000000000 * Rn (2 * n))) ∧
      (qKern (2 * n)).E t (cf n) [] ≤
        (Lam / (4 * ((2 * n : ℕ) : ℝ))) ^ 4 *
          ((l : ℝ) * (20000000000000000000000000 * (((2 * n : ℕ) : ℝ) ^ 2 * Rn (2 * n)))) := by
    filter_upwards [big, lpos] with n b lp t tT
    set N := 2 * n with hN
    have N0 : 0 < N := by have := b.large; omega
    have NR : (0 : ℝ) < N := by exact_mod_cast N0
    have tN : t < N / 1000 := lt_of_lt_of_le tT (tot n)
    have s := sizes_of b tN.le
    have mus := sum_abs_muc N0 (ℓ n) lam t
    rw [← hLam] at mus
    set M := Lam / (4 * (N : ℝ)) with hM
    have M0 : 0 ≤ M := div_nonneg Lam0 (by positivity)
    have good : ∀ g : List (Perm (Fin N)), g.length = t → Sched g → (nextSet g).Nonempty := fun g gl gs =>
      nextSet_nonempty gs (gl ▸ s) b.even
    constructor
    · have pt : ∀ g : List (Perm (Fin N)), g.length = t → Sched g → |cv n g - w n t| ≤
          ∑ a, ∑ a', M ^ 2 * |covY (blk (ℓ n) a) (blk (ℓ n) a') g -
            (if blk (ℓ n) a = blk (ℓ n) a' then 4 * aA (blk (ℓ n) a) t else 0)| := by
        intro g gl gs
        have ne := good g gl gs
        set mu : Fin l → ℝ := fun a => muc N (ℓ n) lam a t with hmu
        have v1 : cv n g = ∑ a, ∑ a', mu a * mu a' * covY (blk (ℓ n) a) (blk (ℓ n) a') g := by
          simp only [hcv, ← hN]
          rw [mean_ex ne]
          have e : (fun σ => xi N (ℓ n) lam g σ ^ 2) = fun σ => ∑ a, ∑ a',
              mu a * mu a' * ((YA (blk (ℓ n) a) g σ - Bst (blk (ℓ n) a) g) *
                (YA (blk (ℓ n) a') g σ - Bst (blk (ℓ n) a') g)) := by
            funext σ
            rw [xi_good gs ne, gl, sq, sum_mul_sum]
            exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by simp only [hmu]; ring
          rw [e, ex_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [ex_sum]
          exact sum_congr rfl fun a' _ => ex_const_mul _ _
        have eqb : ∀ a a', blk (ℓ n) a = blk (ℓ n) a' ↔ a = a' := by
          refine fun a a' => ⟨fun q => ?_, fun q => q ▸ rfl⟩
          have m : blockStart (ℓ n) a ∈ blk (ℓ n) a := by
            unfold blk
            have := lp a
            rw [mem_Ico]; omega
          exact blk_disj (ℓ n) m (q ▸ m)
        have v2 : w n t = ∑ a, ∑ a', mu a * mu a' *
            (if blk (ℓ n) a = blk (ℓ n) a' then 4 * aA (blk (ℓ n) a) t else 0) := by
          simp only [hw, ← hN]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_eq_single a]
          · rw [if_pos rfl]; simp only [hmu]; ring
          · intro a' _ q
            rw [if_neg fun e => q ((eqb a a').1 e).symm, mul_zero]
          · exact fun q => absurd (mem_univ _) q
        rw [v1, v2, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a' _ => ?_)
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_mul, sq]
        have one : ∀ a, |mu a| ≤ M := fun a =>
          (single_le_sum (f := fun a => |mu a|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans mus
        exact mul_le_mul (one a) (one a') (abs_nonneg _) M0
      refine (E_mono_sched' s b.even pt).trans ?_
      rw [(qKern N).E_sum]
      have each : ∀ a a' : Fin l, (qKern N).E t (fun g => M ^ 2 * |covY (blk (ℓ n) a) (blk (ℓ n) a') g -
          (if blk (ℓ n) a = blk (ℓ n) a' then 4 * aA (blk (ℓ n) a) t else 0)|) [] ≤
          M ^ 2 * (2000000000000000000000000000 * Rn N) := by
        intro a a'
        rw [(qKern N).E_mul]
        refine mul_le_mul_of_nonneg_left (E_cov_le b _ _ ?_ tN) (sq_nonneg _)
        rcases eq_or_ne a a' with q | q
        · exact Or.inl (q ▸ rfl)
        · exact Or.inr (blk_Disjoint (ℓ n) q)
      refine le_trans (sum_le_sum (g := fun _ => (l : ℝ) * (M ^ 2 * (2000000000000000000000000000 * Rn N)))
        fun a _ => ?_) (le_of_eq ?_)
      · rw [(qKern N).E_sum]
        refine (sum_le_sum fun a' _ => each a a').trans (le_of_eq ?_)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · have pt : ∀ g : List (Perm (Fin N)), g.length = t → Sched g → cf n g ≤
          ∑ a, M ^ 4 * ex (hostGraph g) (fun σ => (YA (blk (ℓ n) a) g σ - Bst (blk (ℓ n) a) g) ^ 4) := by
        intro g gl gs
        have ne := good g gl gs
        simp only [hcf, ← hN]
        rw [mean_ex ne, sum_congr rfl fun a _ => (ex_const_mul _ _).symm, ← ex_sum]
        refine ex_mono fun σ _ => ?_
        rw [xi_good gs ne, gl, ← mul_sum]
        exact four_bound _ _ mus
      refine (E_mono_sched' s b.even pt).trans ?_
      rw [(qKern N).E_sum]
      refine le_trans (sum_le_sum (g := fun _ => M ^ 4 *
        (20000000000000000000000000 * ((N : ℝ) ^ 2 * Rn N))) fun a _ => ?_) (le_of_eq ?_)
      · rw [(qKern N).E_mul]
        exact mul_le_mul_of_nonneg_left (E_fourth_le b _ tN) (pow_nonneg M0 _)
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hV : Tendsto (fun n => (qKern (2 * n)).E (∑ a, ℓ n a)
      (fun h => |(∑ t ∈ range (∑ a, ℓ n a), cv n (h.take t)) - v|) []) atTop (𝓝 0) := by
    set K : ℝ := Lam ^ 2 * (l : ℝ) ^ 2 * 2000000000000000000000000000 / 16000 with hK
    have lim : Tendsto (fun n => K * (Rn (2 * n) / ((2 * n : ℕ) : ℝ)) +
        |(∑ t ∈ range (∑ a, ℓ n a), w n t) - v|) atTop (𝓝 0) := by
      have a := RN0.const_mul K
      have b := (wlim.sub_const v).abs
      rw [sub_self, abs_zero] at b
      have := a.add b
      rwa [mul_zero, add_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun n => (qKern (2 * n)).E_nonneg fun _ => abs_nonneg _) ?_ lim
    filter_upwards [big, step] with n b st
    have N0 : 0 < 2 * n := by have := b.large; omega
    have NR : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast N0
    have tri : ∀ h : List (Perm (Fin (2 * n))), |(∑ t ∈ range (∑ a, ℓ n a), cv n (h.take t)) - v| ≤
        (∑ t ∈ range (∑ a, ℓ n a), |cv n (h.take t) - w n t|) +
          |(∑ t ∈ range (∑ a, ℓ n a), w n t) - v| := by
      intro h
      refine (abs_sub_le _ (∑ t ∈ range (∑ a, ℓ n a), w n t) _).trans (add_le_add ?_ le_rfl)
      rw [← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    refine ((qKern (2 * n)).E_mono fun h _ => tri h).trans ?_
    rw [(qKern (2 * n)).E_add, (qKern (2 * n)).E_const, (qKern (2 * n)).E_sum]
    refine add_le_add ?_ le_rfl
    set B := (Lam / (4 * ((2 * n : ℕ) : ℝ))) ^ 2 * ((l : ℝ) ^ 2 * (2000000000000000000000000000 * Rn (2 * n)))
      with hB
    have B0 : 0 ≤ B := by
      have := (Rn_bounds b).1
      have : 0 ≤ Rn (2 * n) := by linarith
      positivity
    have le : ∑ t ∈ range (∑ a, ℓ n a), (qKern (2 * n)).E (∑ a, ℓ n a) (fun h => |cv n (h.take t) - w n t|) [] ≤
        ∑ _t ∈ range (∑ a, ℓ n a), B := by
      refine sum_le_sum fun t ht => ?_
      rw [mem_range] at ht
      rw [(qKern (2 * n)).E_take ht.le (fun g => |cv n g - w n t|)]
      exact (st t ht).1
    refine le.trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have T : ((∑ a, ℓ n a : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) / 1000 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hsum n
      exact_mod_cast (show (∑ a, ℓ n a) * 1000 ≤ 2 * n by omega)
    refine (mul_le_mul_of_nonneg_right T B0).trans (le_of_eq ?_)
    rw [hB, hK]
    field_simp
    ring
  have hF : Tendsto (fun n => (qKern (2 * n)).E (∑ a, ℓ n a)
      (fun h => ∑ t ∈ range (∑ a, ℓ n a), cf n (h.take t)) []) atTop (𝓝 0) := by
    set K : ℝ := Lam ^ 4 * (l : ℝ) * 20000000000000000000000000 / 256000 with hK
    have lim : Tendsto (fun n => K * (Rn (2 * n) / ((2 * n : ℕ) : ℝ))) atTop (𝓝 0) := by
      have a := RN0.const_mul K
      rwa [mul_zero] at a
    have cf0 : ∀ n g, 0 ≤ cf n g := fun n g => (qKern (2 * n)).mean_nonneg (fun _ => by positivity) g
    refine squeeze_zero' (Eventually.of_forall fun n => (qKern (2 * n)).E_nonneg fun _ =>
      sum_nonneg fun _ _ => cf0 _ _) ?_ lim
    filter_upwards [big, step] with n b st
    have N0 : 0 < 2 * n := by have := b.large; omega
    have NR : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast N0
    rw [(qKern (2 * n)).E_sum]
    set B := (Lam / (4 * ((2 * n : ℕ) : ℝ))) ^ 4 *
      ((l : ℝ) * (20000000000000000000000000 * (((2 * n : ℕ) : ℝ) ^ 2 * Rn (2 * n)))) with hB
    have B0 : 0 ≤ B := by
      have := (Rn_bounds b).1
      have : 0 ≤ Rn (2 * n) := by linarith
      positivity
    have le : ∑ t ∈ range (∑ a, ℓ n a), (qKern (2 * n)).E (∑ a, ℓ n a) (fun h => cf n (h.take t)) [] ≤
        ∑ _t ∈ range (∑ a, ℓ n a), B := by
      refine sum_le_sum fun t ht => ?_
      rw [mem_range] at ht
      rw [(qKern (2 * n)).E_take ht.le (cf n)]
      exact (st t ht).2
    refine le.trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have T : ((∑ a, ℓ n a : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) / 1000 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hsum n
      exact_mod_cast (show (∑ a, ℓ n a) * 1000 ≤ 2 * n by omega)
    refine (mul_le_mul_of_nonneg_right T B0).trans (le_of_eq ?_)
    rw [hB, hK]
    field_simp
    ring
  have clt := martingaleCLT (fun n => Perm (Fin (2 * n))) (fun n => qKern (2 * n)) (fun n => ∑ a, ℓ n a)
    (fun n => xi (2 * n) (ℓ n) lam) v v0 (fun n g _ => mean_xi (ℓ n) lam g) hV hF 1
  -- the statistic differs from the martingale by a negligible term
  set S : ∀ n, List (Perm (Fin (2 * n))) → ℝ := fun n h => ∑ a, ∑ b ∈ Ici a,
    lam a b * (((blockStat h (ℓ n) a b : ℝ) - c n a b) / ((2 * n : ℕ) : ℝ)) with hS
  set D : ∀ n, List (Perm (Fin (2 * n))) → ℝ := fun n h => ∑ a, ∑ b ∈ Ici a,
    |lam a b| / (4 * ((2 * n : ℕ) : ℝ)) * ∑ k ∈ range (ℓ n b),
      |Bst (blk (ℓ n) a) (h.take (blockStart (ℓ n) b + k)) -
        bst (2 * n) (blk (ℓ n) a) (blockStart (ℓ n) b + k)| with hD
  have close : ∀ᶠ n in atTop, ∀ h : List (Perm (Fin (2 * n))), h.length = ∑ a, ℓ n a → Sched h →
      |S n h - pathSum (xi (2 * n) (ℓ n) lam) h| ≤ D n h := by
    filter_upwards [big] with n b
    have N0 : 0 < 2 * n := by have := b.large; omega
    have NR : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast N0
    have tot' := tot n
    simp only [hS, hD]
    generalize hcn : c n = cn
    have hcn' : ∀ a b, cn a b = ∑ k ∈ range (ℓ n b), bst (2 * n) (blk (ℓ n) a) (blockStart (ℓ n) b + k) / 4 :=
      fun a b => by rw [← hcn]
    generalize hN : 2 * n = N at b N0 NR tot' hcn' ⊢
    intro h hl hh
    have P : pathSum (xi N (ℓ n) lam) h = ∑ a, ∑ b ∈ Ici a, lam a b / (4 * (N : ℝ)) *
        ∑ k ∈ range (ℓ n b), (YA (blk (ℓ n) a) (h.take (blockStart (ℓ n) b + k)) (rnd h (blockStart (ℓ n) b + k)) -
          Bst (blk (ℓ n) a) (h.take (blockStart (ℓ n) b + k))) := by
      rw [pathSum_range, hl]
      have e : ∀ t ∈ range (∑ a, ℓ n a), xi N (ℓ n) lam (h.take t) (rnd h t) =
          ∑ a, ∑ b ∈ Ici a, (if t ∈ blk (ℓ n) b then lam a b / (4 * (N : ℝ)) *
            (YA (blk (ℓ n) a) (h.take t) (rnd h t) - Bst (blk (ℓ n) a) (h.take t)) else 0) := by
        intro t ht
        rw [mem_range] at ht
        have len : (h.take t).length = t := by rw [List.length_take]; omega
        have tN : t ≤ N / 1000 := by omega
        have s := sizes_of b tN
        have ne := nextSet_nonempty (sched_take hh t) (len.symm ▸ s) b.even
        rw [xi_good (sched_take hh t) ne, len]
        refine sum_congr rfl fun a _ => ?_
        unfold muc
        rw [sum_div, sum_mul]
        refine sum_congr rfl fun b _ => ?_
        split_ifs
        · rfl
        · rw [zero_div, zero_mul]
      rw [sum_congr rfl e, sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_range_blk (ℓ n) b (fun t => lam a b / (4 * (N : ℝ)) *
        (YA (blk (ℓ n) a) (h.take t) (rnd h t) - Bst (blk (ℓ n) a) (h.take t))), ← mul_sum]
    have Se : (∑ a, ∑ b ∈ Ici a, lam a b * (((blockStat h (ℓ n) a b : ℝ) - cn a b) / (N : ℝ))) =
        ∑ a, ∑ b ∈ Ici a, lam a b / (4 * (N : ℝ)) *
        ∑ k ∈ range (ℓ n b), (YA (blk (ℓ n) a) (h.take (blockStart (ℓ n) b + k)) (rnd h (blockStart (ℓ n) b + k)) -
          bst N (blk (ℓ n) a) (blockStart (ℓ n) b + k)) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
      rw [blockStat_eq hh hl (mem_Ici.1 hb), hcn']
      rw [← sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div, sum_sub_distrib]
      ring
    rw [Se, P, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [← mul_sub, abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (N : ℝ) by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) (by linarith))
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => le_of_eq ?_)
    rw [sub_sub_sub_cancel_left]
  have small : Tendsto (fun n => (qKern (2 * n)).E (∑ a, ℓ n a)
      (fun h => Complex.exp (Complex.I * (S n h : ℝ))) [] - (qKern (2 * n)).E (∑ a, ℓ n a)
      (fun h => Complex.exp (Complex.I * ((1 * pathSum (xi (2 * n) (ℓ n) lam) h : ℝ)))) []) atTop (𝓝 0) := by
    set K : ℝ := (l : ℝ) * Lam * 20000000 / 4000 with hK
    have lim : Tendsto (fun n => K * Real.sqrt (Rn (2 * n) / ((2 * n : ℕ) : ℝ))) atTop (𝓝 0) := by
      have a := (RN0.sqrt).const_mul K
      rwa [Real.sqrt_zero, mul_zero] at a
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [big, close] with n b cl
    have N0 : 0 < 2 * n := by have := b.large; omega
    have NR : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast N0
    have s := sizes_of b (tot n)
    rw [← (qKern (2 * n)).E_sub]
    refine ((qKern (2 * n)).norm_E_le _ _ _).trans ?_
    have le : ∀ h : List (Perm (Fin (2 * n))), h.length = ∑ a, ℓ n a → Sched h →
        ‖Complex.exp (Complex.I * (S n h : ℝ)) -
          Complex.exp (Complex.I * ((1 * pathSum (xi (2 * n) (ℓ n) lam) h : ℝ)))‖ ≤ D n h := by
      intro h hl hh
      refine (norm_cexp_sub _ _).trans ?_
      rw [one_mul]; exact cl h hl hh
    refine (E_mono_sched' s b.even le).trans ?_
    set e : ℝ := 20000000 * Real.sqrt (((2 * n : ℕ) : ℝ) ^ 3 * Rn (2 * n)) / ((2 * n : ℕ) : ℝ) ^ 2 with he
    have e0 : 0 ≤ e := by positivity
    have one : ∀ a, ∀ b' : Fin l, (qKern (2 * n)).E (∑ a, ℓ n a) (fun h => |lam a b'| / (4 * ((2 * n : ℕ) : ℝ)) *
        ∑ k ∈ range (ℓ n b'), |Bst (blk (ℓ n) a) (h.take (blockStart (ℓ n) b' + k)) -
          bst (2 * n) (blk (ℓ n) a) (blockStart (ℓ n) b' + k)|) [] ≤
        |lam a b'| / (4 * ((2 * n : ℕ) : ℝ)) * ((ℓ n b' : ℝ) * e) := by
      intro a b'
      rw [(qKern (2 * n)).E_mul, (qKern (2 * n)).E_sum]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) (by positivity))
      have r : ∀ k ∈ range (ℓ n b'), (qKern (2 * n)).E (∑ a, ℓ n a) (fun h =>
          |Bst (blk (ℓ n) a) (h.take (blockStart (ℓ n) b' + k)) -
            bst (2 * n) (blk (ℓ n) a) (blockStart (ℓ n) b' + k)|) [] ≤ e := by
        intro k hk
        rw [mem_range] at hk
        have tT : blockStart (ℓ n) b' + k < ∑ a, ℓ n a := by
          have := blk_le_total (ℓ n) b'
          omega
        rw [(qKern (2 * n)).E_take tT.le (fun g => |Bst (blk (ℓ n) a) g -
          bst (2 * n) (blk (ℓ n) a) (blockStart (ℓ n) b' + k)|)]
        exact E_Bst_le b _ (lt_of_lt_of_le tT (tot n))
      refine (sum_le_card_nsmul _ _ _ r).trans (le_of_eq ?_)
      rw [card_range, nsmul_eq_mul]
    have ED : (qKern (2 * n)).E (∑ a, ℓ n a) (D n) [] ≤ (l : ℝ) * (Lam / (4 * ((2 * n : ℕ) : ℝ)) *
        (((2 * n : ℕ) : ℝ) / 1000 * e)) := by
      simp only [hD]
      rw [(qKern (2 * n)).E_sum]
      have row : ∀ a : Fin l, (qKern (2 * n)).E (∑ a, ℓ n a) (fun h => ∑ b' ∈ Ici a,
          |lam a b'| / (4 * ((2 * n : ℕ) : ℝ)) * ∑ k ∈ range (ℓ n b'),
            |Bst (blk (ℓ n) a) (h.take (blockStart (ℓ n) b' + k)) -
              bst (2 * n) (blk (ℓ n) a) (blockStart (ℓ n) b' + k)|) [] ≤
          Lam / (4 * ((2 * n : ℕ) : ℝ)) * (((2 * n : ℕ) : ℝ) / 1000 * e) := by
        intro a
        rw [(qKern (2 * n)).E_sum]
        have T : ∀ b' : Fin l, (ℓ n b' : ℝ) ≤ ((2 * n : ℕ) : ℝ) / 1000 := by
          intro b'
          rw [le_div_iff₀ (by norm_num)]
          have h1 := single_le_sum (f := ℓ n) (fun _ _ => Nat.zero_le _) (mem_univ b')
          have := hsum n
          exact_mod_cast (show ℓ n b' * 1000 ≤ 2 * n by omega)
        have each : ∀ b' ∈ Ici a, (qKern (2 * n)).E (∑ a, ℓ n a) (fun h =>
            |lam a b'| / (4 * ((2 * n : ℕ) : ℝ)) * ∑ k ∈ range (ℓ n b'),
              |Bst (blk (ℓ n) a) (h.take (blockStart (ℓ n) b' + k)) -
                bst (2 * n) (blk (ℓ n) a) (blockStart (ℓ n) b' + k)|) [] ≤
            |lam a b'| / (4 * ((2 * n : ℕ) : ℝ)) * (((2 * n : ℕ) : ℝ) / 1000 * e) := fun b' _ =>
          (one a b').trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (T b') e0)
            (div_nonneg (abs_nonneg _) (by positivity)))
        refine (sum_le_sum each).trans ?_
        rw [← sum_mul, ← sum_div]
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
          (mul_nonneg (by positivity) e0)
        refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _) ?_
        exact single_le_sum (f := fun a => ∑ b, |lam a b|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          (mem_univ a)
      refine (sum_le_sum fun a _ => row a).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine ED.trans (le_of_eq ?_)
    have R0 : 0 ≤ Rn (2 * n) := by
      have := (Rn_bounds b).1
      linarith
    have sq : Real.sqrt (((2 * n : ℕ) : ℝ) ^ 3 * Rn (2 * n)) =
        ((2 * n : ℕ) : ℝ) ^ 2 * Real.sqrt (Rn (2 * n) / ((2 * n : ℕ) : ℝ)) := by
      have e1 : ((2 * n : ℕ) : ℝ) ^ 3 * Rn (2 * n) =
          (((2 * n : ℕ) : ℝ) ^ 2) ^ 2 * (Rn (2 * n) / ((2 * n : ℕ) : ℝ)) := by
        field_simp
      rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    rw [he, sq, hK]
    field_simp
    ring
  have final := clt.add small
  rw [add_zero] at final
  have ev : ((1 : ℝ) ^ 2 * v / 2) = v / 2 := by ring
  rw [ev] at final
  refine final.congr fun n => ?_
  simp only [hS]
  ring

end Schedules
