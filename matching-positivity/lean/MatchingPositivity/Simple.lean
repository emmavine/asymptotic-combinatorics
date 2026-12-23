module

public import MatchingPositivity.LogBound

/-! # The configuration is simple with probability bounded below -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

variable {n d : ℕ}

/-- no two parallel edges -/
def Simple (π : Equiv.Perm (Pt n d)) : Prop :=
  ∀ u a a', a ≠ a' → (π (u, a)).1 ≠ (π (u, a')).1

instance (π : Equiv.Perm (Pt n d)) : Decidable (Simple π) := by unfold Simple; infer_instance

lemma fin1 (x : Fin ((0 : Fin 1) + 1)) : x = 0 :=
  Fin.ext (by have h : (x : ℕ) < 0 + 1 := x.2; change (x : ℕ) = 0; omega)

/-- the rooted cycle of a pair of parallel edges -/
def dbl (u w : Fin n) (a a' b b' : Fin d) : RC 1 n d :=
  ⟨0, ((fun _ => u, fun _ => (a, a')), (fun _ => w, fun _ => (b, b')))⟩

lemma dbl_val {u w : Fin n} {a a' b b' : Fin d} (ha : a ≠ a') (hb : b ≠ b') :
    Val (dbl u w a a' b b') := by
  constructor
  · exact mem_hp.2 ⟨fun x y _ => (fin1 x).trans (fin1 y).symm, fun _ => ha⟩
  · exact mem_hp.2 ⟨fun x y _ => (fin1 x).trans (fin1 y).symm, fun _ => hb⟩

lemma dbl_EE (u w : Fin n) (a a' b b' : Fin d) :
    EE (dbl u w a a' b b') = {((u, a), (w, b)), ((u, a'), (w, b'))} := by
  ext x
  simp only [EE, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j | j, rfl⟩
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨Sum.inl 0, rfl⟩
    · exact ⟨Sum.inr 0, rfl⟩

lemma eq_dbl (c : RC 1 n d) : ∃ u w a a' b b', c = dbl u w a a' b b' := by
  obtain ⟨ℓ, ⟨u, a⟩, ⟨w, b⟩⟩ := c
  obtain rfl : ℓ = 0 := Subsingleton.elim _ _
  refine ⟨u 0, w 0, (a 0).1, (a 0).2, (b 0).1, (b 0).2, ?_⟩
  unfold dbl
  congr 1
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext x <;> rw [fin1 x]

lemma simple_iff (π : Equiv.Perm (Pt n d)) : Simple π ↔ pr 1 π = ∅ := by
  constructor
  · intro h
    rw [eq_empty_iff_forall_notMem]
    intro c hc
    obtain ⟨u, w, a, a', b, b', rfl⟩ := eq_dbl c
    obtain ⟨hv, hp⟩ := (mem_filter.1 hc).2
    have ha : a ≠ a' := (mem_hp.1 hv.1).2 0
    rw [dbl_EE] at hp
    have h1 := hp _ (mem_insert_self _ _)
    have h2 := hp _ (mem_insert_of_mem (mem_singleton_self _))
    exact h u a a' ha (by rw [h1, h2])
  · intro h u a a' ha he
    have hb : (π (u, a)).2 ≠ (π (u, a')).2 := fun h' =>
      ha (congrArg Prod.snd (π.injective (Prod.ext he h')))
    have : dbl u (π (u, a)).1 a a' (π (u, a)).2 (π (u, a')).2 ∈ pr 1 π := by
      refine mem_filter.2 ⟨mem_univ _, dbl_val ha hb, ?_⟩
      rw [dbl_EE]
      intro e he'
      rcases mem_insert.1 he' with rfl | he'
      · rfl
      · rw [mem_singleton.1 he']; exact Prod.ext he.symm rfl
    rw [h] at this; simp at this

/-- a pair of parallel edges gives exactly two rooted cycles -/
lemma gg_one (π : Equiv.Perm (Pt n d)) {C : Finset (Pt n d × Pt n d)} (hC : C ∈ CL 1 π) :
    gg (b := 1) (fun _ => 1) π C = 1 := by
  obtain ⟨ℓ, θ, h0, h1, h⟩ := gg_eq π hC
  refine le_antisymm (by rw [h, mul_one]; exact h1) ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hC
  obtain ⟨u, w, a, a', b, b', rfl⟩ := eq_dbl c
  obtain ⟨hv, hp⟩ := (mem_filter.1 hc).2
  have ha : a ≠ a' := (mem_hp.1 hv.1).2 0
  have hb : b ≠ b' := (mem_hp.1 hv.2).2 0
  have hE : EE (dbl u w a' a b' b) = EE (dbl u w a a' b b') := by
    rw [dbl_EE, dbl_EE, pair_comm]
  have hne : dbl u w a a' b b' ≠ dbl u w a' a b' b := by
    intro he
    have h2 := congrArg (fun c : RC 1 n d => pts c.2.1 (Sum.inl 0)) he
    exact ha (congrArg Prod.snd h2)
  have hs : ({dbl u w a a' b b', dbl u w a' a b' b} : Finset (RC 1 n d)) ⊆
      (pr 1 π).filter fun c => EE c = EE (dbl u w a a' b b') := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨hc, rfl⟩
    · rw [mem_singleton.1 hx]
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, dbl_val ha.symm hb.symm, hE ▸ hp⟩, hE⟩
  have ho : ∀ c : RC 1 n d, om (fun _ => 1) c = 1 / 2 := by
    intro c
    have : ((c.1 : Fin 1) : ℕ) = 0 := by omega
    rw [om, this]; norm_num
  calc (1 : ℝ) = ∑ c ∈ ({dbl u w a a' b b', dbl u w a' a b' b} : Finset (RC 1 n d)),
        om (fun _ => 1) c := by
        rw [sum_congr rfl fun c _ => ho c, sum_const, card_pair hne]; norm_num
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun c _ _ => by rw [ho]; norm_num

/-- Bonferroni -/
lemma bonf (x M : ℕ) : ∑ s ∈ range (2 * M + 2), (-1 : ℝ) ^ s * x.choose s ≤
    if x = 0 then 1 else 0 := by
  have h : ∀ x m : ℕ, ∑ s ∈ range (m + 1), (-1 : ℝ) ^ s * (x + 1).choose s =
      (-1) ^ m * x.choose m := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.choose_succ_succ, pow_succ]; push_cast; ring
  rcases x with _ | x
  · rw [sum_eq_single 0]
    · simp
    · intro s _ hs; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · intro h; simp at h
  · rw [show 2 * M + 2 = (2 * M + 1) + 1 by ring, h, if_neg (by omega), pow_succ, pow_mul]
    have : (0 : ℝ) ≤ x.choose (2 * M + 1) := by positivity
    simp

lemma simple_lower (hd : 3 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c ≤ avg (n := n) (d := d) (fun π => if Simple π then 1 else 0) := by
  set x := la d 0 with hx
  -- choice of the truncation
  obtain ⟨M, hM⟩ : ∃ M : ℕ, Real.exp (-x) / 2 < ex (2 * M + 2) (-x) := by
    have h1 := (tendsto_ex (-x)).eventually_const_lt
      (show Real.exp (-x) / 2 < Real.exp (-x) by have := Real.exp_pos (-x); linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    exact ⟨N, hN _ (by omega)⟩
  set w : ℕ → ℝ := fun _ => 1 with hw
  have hT : ∀ s, Tendsto (fun n => avg (n := n) (d := d) (fun π => Ts 1 s w π)) atTop (𝓝 (x ^ s)) := by
    intro s
    have := avg_Ts_null hd (w := fun _ => w) (w₀ := w) 1 s fun _ => tendsto_const_nhds
    simpa [hw, hx] using this
  have h1 : Tendsto (fun n => ∑ s ∈ range (2 * M + 2),
      (-1 : ℝ) ^ s / s.factorial * avg (n := n) (d := d) (fun π => Ts 1 s w π)) atTop
      (𝓝 (ex (2 * M + 2) (-x))) := by
    have : ex (2 * M + 2) (-x) = ∑ s ∈ range (2 * M + 2), (-1 : ℝ) ^ s / s.factorial * x ^ s := by
      rw [ex]; exact sum_congr rfl fun s _ => by rw [neg_pow]; ring
    rw [this]
    exact tendsto_finsetSum _ fun s _ => (hT s).const_mul _
  have h2 : Tendsto (fun n => avg (n := n) (d := d) (fun π => bad 1 π *
      √(psi 1 (2 * M + 2) w π) ^ 2)) atTop (𝓝 0) := by
    refine bad_negligible hd 1 (2 * M + 2) (A := (2 * M + 2 : ℕ) + 1) (B := 1) zero_le_one
      (Eventually.of_forall fun n π => ?_)
    have a1 := psi_poly (m := 2 * M + 2) (b := 1) (w := w) (fun _ => zero_le_one) (B := 1)
      zero_le_one (fun _ _ => le_rfl) π
    have a2 := psi_nonneg (b := 1) (2 * M + 2) (w := w) (fun _ => zero_le_one) π
    rw [abs_of_nonneg a2] at a1
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have a3 : (1 : ℝ) ≤ (1 + 1 * YY 1 π) ^ (2 * M + 2) :=
      one_le_pow₀ (by have := YY_nonneg (b := 1) π; linarith)
    calc √(psi 1 (2 * M + 2) w π) ≤ 1 + psi 1 (2 * M + 2) w π :=
          Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      _ ≤ _ := by linarith
  refine ⟨Real.exp (-x) / 4, by positivity, ?_⟩
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  filter_upwards [h3.eventually_const_lt (show Real.exp (-x) / 4 < ex (2 * M + 2) (-x) by
    have := Real.exp_pos (-x); linarith)] with n hn
  refine hn.le.trans ?_
  have e : ∑ s ∈ range (2 * M + 2), (-1 : ℝ) ^ s / s.factorial *
      avg (n := n) (d := d) (fun π => Ts 1 s w π) = avg (n := n) (d := d) (fun π =>
        ∑ s ∈ range (2 * M + 2), (-1 : ℝ) ^ s / s.factorial * Ts 1 s w π) := by
    rw [avg_sum]; exact sum_congr rfl fun s _ => (avg_smul _ _).symm
  rw [e, ← avg_sub]
  refine avg_mono fun π => ?_
  have a2 := psi_nonneg (b := 1) (2 * M + 2) (w := w) (fun _ => zero_le_one) π
  rw [Real.sq_sqrt a2]
  have hi : (0 : ℝ) ≤ if Simple π then 1 else 0 := by split_ifs <;> norm_num
  rcases bad_cases (b := 1) π with h | h
  · rw [h.1, zero_mul, sub_zero]
    have a3 : ∀ s, (-1 : ℝ) ^ s / s.factorial * Ts 1 s w π = (-1) ^ s * (#(CL 1 π)).choose s := by
      intro s
      rw [Ts_good h.2, sum_congr rfl (g := fun _ => (1 : ℝ))]
      · rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
        have : (s.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · intro A hA
        exact prod_eq_one fun C hC => gg_one π ((mem_powersetCard.1 hA).1 hC)
    rw [sum_congr rfl fun s _ => a3 s]
    refine (bonf _ M).trans (le_of_eq ?_)
    have : #(CL 1 π) = 0 ↔ Simple π := by
      rw [simple_iff, card_eq_zero, CL, image_eq_empty]
    simp only [this]
  · rw [h, one_mul]
    refine le_trans ?_ hi
    rw [sub_nonpos, psi]
    refine sum_le_sum fun s _ => ?_
    have a4 : 0 ≤ Ts 1 s w π := sum_nonneg fun t _ => prod_nonneg fun i _ =>
      div_nonneg zero_le_one (by positivity)
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rcases neg_one_pow_eq_or ℝ s with h' | h' <;> rw [h'] <;> linarith

end MatchingPositivity
