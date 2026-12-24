module

public import GrayFine.Cycles.Number

/-!
# Section 8.4: concentrated openings are predictable

A set of edges is represented by its flags `(v, i)`: a vertex and a direction. If `Φ` is large, many edges are close to
heavy edges. A small random sample of the set touches almost all the heavy edges, so it predicts many elements.
-/

@[expose] public section

open SimpleGraph Finset Filter
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Cycles

abbrev Flag (d : ℕ) := V d × Fin d

variable {d : ℕ}

/-- Translation by one bit. -/
def shift (j : Fin d) (f : Flag d) : Flag d := (bitFlip j f.1, f.2)

lemma shift_shift (j : Fin d) (f : Flag d) : shift j (shift j f) = f := by
  rw [shift, shift, RuskeySavage.flip_flip]

lemma shift_inj {j j' : Fin d} {f : Flag d} (h : shift j f = shift j' f) : j = j' :=
  RuskeySavage.flip_inj_left (congrArg Prod.fst h)

/-- Number of translates in `F`. -/
def cnt (F : Finset (Flag d)) (f : Flag d) : ℕ := (univ.filter fun j => shift j f ∈ F).card

/-- `Φ`, without normalization. -/
def phiF (F : Finset (Flag d)) : ℝ := ∑ f, (cnt F f : ℝ) * Real.log (1 + cnt F f)

/-- The translates of `f` in `F`. -/
def near (F : Finset (Flag d)) (f : Flag d) : Finset (Flag d) := (univ.filter fun j => shift j f ∈ F).image fun j => shift j f

lemma near_card (F : Finset (Flag d)) (f : Flag d) : (near F f).card = cnt F f :=
  card_image_of_injective _ fun _ _ h => shift_inj h

lemma near_sub (F : Finset (Flag d)) (f : Flag d) : near F f ⊆ F := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hg
  exact (mem_filter.mp hj).2

lemma cnt_le (F : Finset (Flag d)) (f : Flag d) : cnt F f ≤ d :=
  (card_filter_le _ _).trans_eq (by simp)

/-- Double counting. -/
lemma cnt_swap (F G : Finset (Flag d)) : ∑ f ∈ G, cnt F f = ∑ f ∈ F, cnt G f := by
  have h (F G : Finset (Flag d)) : ∑ f ∈ G, cnt F f = ∑ j : Fin d, (G.filter fun f => shift j f ∈ F).card := by
    simp only [cnt, card_filter]
    rw [sum_comm]
  rw [h, h]
  refine sum_congr rfl fun j _ => card_bij (fun f _ => shift j f) (fun f hf => ?_) (fun f _ g _ h => ?_) fun g hg => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨h2, by rwa [shift_shift]⟩
  · rw [← shift_shift j f, h, shift_shift]
  · obtain ⟨h1, h2⟩ := mem_filter.mp hg
    exact ⟨shift j g, mem_filter.mpr ⟨h2, by rwa [shift_shift]⟩, shift_shift j g⟩

lemma cnt_univ (f : Flag d) : cnt univ f = d := by simp [cnt]

lemma cnt_sum (F : Finset (Flag d)) : ∑ f, cnt F f = d * F.card := by
  rw [cnt_swap F univ, sum_congr rfl fun f _ => cnt_univ f, sum_const, smul_eq_mul, mul_comm]

/-- Adding edges increases `Φ` by a controlled amount. -/
lemma phiF_union (F G : Finset (Flag d)) : phiF (F ∪ G) ≤ phiF F + d * G.card * (Real.log (1 + d) + 1) := by
  have h1 (f : Flag d) : (cnt (F ∪ G) f : ℝ) * Real.log (1 + cnt (F ∪ G) f) ≤
      cnt F f * Real.log (1 + cnt F f) + cnt G f * (Real.log (1 + d) + 1) := by
    set x := (cnt F f : ℝ)
    set y := (cnt G f : ℝ)
    set z := (cnt (F ∪ G) f : ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have hy : 0 ≤ y := Nat.cast_nonneg _
    have hxz : x ≤ z := by
      simp only [x, z]
      exact_mod_cast card_le_card (monotone_filter_right _ fun j _ h => mem_union_left _ h)
    have hz : z ≤ x + y := by
      have : cnt (F ∪ G) f ≤ cnt F f + cnt G f := by
        refine (card_le_card fun j hj => ?_).trans (card_union_le _ _)
        rcases mem_union.mp (mem_filter.mp hj).2 with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp only [x, y, z]
      exact_mod_cast this
    have hzd : z ≤ d := by simp only [z]; exact_mod_cast cnt_le _ _
    have h2 : Real.log (1 + z) ≤ Real.log (1 + d) := Real.log_le_log (by linarith) (by linarith)
    have h3 : Real.log (1 + z) - Real.log (1 + x) ≤ (z - x) / (1 + x) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans_eq ?_
      field_simp
      ring
    have h4 : x * (Real.log (1 + z) - Real.log (1 + x)) ≤ z - x := by
      refine (mul_le_mul_of_nonneg_left h3 hx).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have h5 : (z - x) * Real.log (1 + z) ≤ y * Real.log (1 + d) :=
      mul_le_mul (by linarith) h2 (Real.log_nonneg (by linarith)) hy
    nlinarith
  refine (sum_le_sum fun f _ => h1 f).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul]
  congr 2
  exact_mod_cast cnt_sum G

/-- Heavy flags. -/
def heavy (F : Finset (Flag d)) (a : ℝ) : Finset (Flag d) := univ.filter fun f => a ≤ cnt F f

/-- If `Φ` is large, the heavy edges carry a large part of the mass. -/
lemma phiF_heavy (F : Finset (Flag d)) {a : ℝ} (ha : 0 ≤ a) :
    phiF F ≤ Real.log (1 + a) * (d * F.card) + (Real.log (1 + d) - Real.log (1 + a)) * ∑ f ∈ heavy F a, (cnt F f : ℝ) := by
  have h1 (f : Flag d) : (cnt F f : ℝ) * Real.log (1 + cnt F f) ≤
      Real.log (1 + a) * cnt F f + (Real.log (1 + d) - Real.log (1 + a)) * (if a ≤ cnt F f then (cnt F f : ℝ) else 0) := by
    have hx : 0 ≤ (cnt F f : ℝ) := Nat.cast_nonneg _
    have hxd : (cnt F f : ℝ) ≤ d := by exact_mod_cast cnt_le F f
    split
    · have h2 : Real.log (1 + cnt F f) ≤ Real.log (1 + d) := Real.log_le_log (by linarith) (by linarith)
      nlinarith
    · next h =>
      have h2 : Real.log (1 + cnt F f) ≤ Real.log (1 + a) := Real.log_le_log (by linarith) (by linarith)
      nlinarith
  refine (sum_le_sum fun f _ => h1 f).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
  congr 2
  exact_mod_cast cnt_sum F

/-! ### The sample -/

/-- The flags with a translate in `F`. -/
def hit (F : Finset (Flag d)) : Finset (Flag d) := univ.filter fun f => ∃ j, shift j f ∈ F

/-- The predicted flags. -/
def pred (F : Finset (Flag d)) : Finset (Flag d) := univ.filter fun f => (1 / 20 : ℝ) * d ≤ cnt (hit F) f

lemma hit_card (F : Finset (Flag d)) : (hit F).card ≤ d * F.card := by
  rw [← cnt_sum, card_eq_sum_ones]
  refine (sum_le_sum fun f hf => ?_).trans (sum_le_sum_of_subset (subset_univ _))
  obtain ⟨j, hj⟩ := (mem_filter.mp hf).2
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩

lemma pred_card (hd : 0 < d) (F : Finset (Flag d)) : ((pred F).card : ℝ) ≤ 20 * d * F.card := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (pred F).card * ((1 / 20 : ℝ) * d) ≤ ∑ f ∈ pred F, (cnt (hit F) f : ℝ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun f hf => (mem_filter.mp hf).2
  have h2 : ∑ f ∈ pred F, (cnt (hit F) f : ℝ) ≤ d * (hit F).card := by
    have : ∑ f ∈ pred F, cnt (hit F) f ≤ d * (hit F).card := by
      rw [← cnt_sum]
      exact sum_le_sum_of_subset (subset_univ _)
    exact_mod_cast this
  have h3 : ((hit F).card : ℝ) ≤ d * F.card := by exact_mod_cast hit_card F
  have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hdr.le))
  have h5 : d * ((pred F).card : ℝ) ≤ d * (20 * d * F.card) := by linarith
  exact le_of_mul_le_mul_left h5 hdr

lemma hit_mono {F G : Finset (Flag d)} (h : F ⊆ G) : hit F ⊆ hit G :=
  monotone_filter_right _ fun _ _ ⟨j, hj⟩ => ⟨j, h hj⟩

lemma pred_mono {F G : Finset (Flag d)} (h : F ⊆ G) : pred F ⊆ pred G := by
  refine monotone_filter_right _ fun f _ hf => hf.trans ?_
  exact_mod_cast card_le_card (monotone_filter_right _ fun j _ hj => hit_mono h hj)

/-- A sample of `m` elements misses only a small part of the heavy flags. -/
lemma sample (F : Finset (Flag d)) (hF : F.Nonempty) (a : ℝ) (m : ℕ) : ∃ F₀ ⊆ F, F₀.card ≤ m ∧
    ∑ f ∈ (heavy F a).filter (fun f => f ∉ hit F₀), (cnt F f : ℝ) ≤ d * F.card * Real.exp (-(m * a / F.card)) := by
  have hn : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  let Ω := Fintype.piFinset fun _ : Fin m => F
  have hΩ : (Ω.card : ℝ) = (F.card : ℝ) ^ m := by simp [Ω]
  let miss (g : Fin m → Flag d) : ℝ := ∑ f ∈ (heavy F a).filter (fun f => f ∉ hit (univ.image g)), (cnt F f : ℝ)
  have hsum : ∑ g ∈ Ω, miss g ≤ ∑ _g ∈ Ω, d * F.card * Real.exp (-(m * a / F.card)) := by
    simp only [miss]
    simp_rw [sum_filter]
    rw [sum_comm, sum_const, nsmul_eq_mul, hΩ]
    have h1 : ∀ f ∈ heavy F a, ∑ g ∈ Ω, (if f ∉ hit (univ.image g) then (cnt F f : ℝ) else 0) ≤
        cnt F f * ((F.card : ℝ) ^ m * Real.exp (-(m * a / F.card))) := by
      intro f hf
      have ha : a ≤ cnt F f := (mem_filter.mp hf).2
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h2 : Ω.filter (fun g => f ∉ hit (univ.image g)) ⊆ Fintype.piFinset fun _ : Fin m => F \ near F f := by
        intro g hg
        obtain ⟨hg, hf'⟩ := mem_filter.mp hg
        rw [Fintype.mem_piFinset] at hg ⊢
        intro i
        refine mem_sdiff.mpr ⟨hg i, fun hi => hf' ?_⟩
        obtain ⟨j, hj, he⟩ := mem_image.mp hi
        exact mem_filter.mpr ⟨mem_univ _, j, he ▸ mem_image_of_mem g (mem_univ i)⟩
      have h3 : ((F \ near F f).card : ℝ) = F.card - cnt F f := by
        rw [← near_card, card_sdiff_of_subset (near_sub F f), Nat.cast_sub (card_le_card (near_sub F f))]
      have h4 : ((F \ near F f).card : ℝ) ≤ F.card * Real.exp (-(a / F.card)) := by
        have h5 := Real.add_one_le_exp (-(a / (F.card : ℝ)))
        calc ((F \ near F f).card : ℝ) ≤ F.card - a := by rw [h3]; linarith
          _ = F.card * (-(a / F.card) + 1) := by field_simp; ring
          _ ≤ _ := by gcongr
      calc ((Ω.filter fun g => f ∉ hit (univ.image g)).card : ℝ) ≤ ((F \ near F f).card : ℝ) ^ m := by
            have := card_le_card h2
            rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ ≤ (F.card * Real.exp (-(a / F.card))) ^ m := by gcongr
        _ = _ := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul]
    have h6 : ∑ f ∈ heavy F a, (cnt F f : ℝ) ≤ d * F.card := by
      have : ∑ f ∈ heavy F a, cnt F f ≤ d * F.card := by
        rw [← cnt_sum]
        exact sum_le_sum_of_subset (subset_univ _)
      exact_mod_cast this
    calc _ ≤ d * F.card * ((F.card : ℝ) ^ m * Real.exp (-(m * a / F.card))) := by gcongr
      _ = _ := by ring
  obtain ⟨g, hg, hm⟩ := exists_le_of_sum_le (Fintype.piFinset_nonempty.mpr fun _ => hF) hsum
  refine ⟨univ.image g, fun f hf => ?_, card_image_le.trans (by simp), hm⟩
  obtain ⟨i, _, rfl⟩ := mem_image.mp hf
  exact Fintype.mem_piFinset.mp hg i

/-- The size of the sample. -/
def sampleSize (d : ℕ) : ℕ := ⌈T d * (d : ℝ) ^ (-(3 / 5) : ℝ)⌉₊

set_option maxHeartbeats 1000000 in
/-- **Concentrated sets are predictable.** -/
theorem predict : ∀ᶠ d : ℕ in atTop, ∀ F : Finset (Flag d), (F.card : ℝ) ≤ 238 / 100 * T d →
    198 / 100 * (d * Real.log d * T d) ≤ phiF F →
    196 / 100 * T d ≤ F.card ∧ ∃ F₀ ⊆ F, F₀.card ≤ sampleSize d ∧ 87 / 100 * T d ≤ (F ∩ pred F₀).card := by
  filter_upwards [eventually_ge_atTop 1, ev_log_large 200, ev_exp (a := 1 / 10) (c := 100 / 238) (-1) (by norm_num) (by norm_num),
    ev_large 1000 (b := 1) (by norm_num)] with d hd e1 e2 e3
  intro F hF hphi
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT := T_pos (d := d) hd
  rw [Real.rpow_one] at e3
  set L := Real.log d
  set n := (F.card : ℝ)
  have hl1 : Real.log (1 + d) ≤ L + 1 := by
    have h1 : 1 + (d : ℝ) ≤ d * Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    refine (Real.log_le_log (by linarith) h1).trans_eq ?_
    rw [Real.log_mul hdr.ne' (Real.exp_pos _).ne', Real.log_exp]
  set a := (d : ℝ) ^ (7 / 10 : ℝ) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hd1 (by norm_num)
  have hl2 : Real.log (1 + a) ≤ 7 / 10 * L + 1 := by
    have h1 : 1 + a ≤ a * Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    refine (Real.log_le_log (by linarith) h1).trans_eq ?_
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp, ha, Real.log_rpow hdr]
  have hla : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  set χ := ∑ f ∈ heavy F a, (cnt F f : ℝ)
  have hχ0 : 0 ≤ χ := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hχd : χ ≤ d * n := by
    have : ∑ f ∈ heavy F a, cnt F f ≤ d * F.card := by
      rw [← cnt_sum]
      exact sum_le_sum_of_subset (subset_univ _)
    simp only [χ, n]
    exact_mod_cast this
  have h1 := phiF_heavy F (a := a) (by linarith)
  have hdT : 0 < d * T d := by positivity
  have h2 : phiF F ≤ 7 / 10 * L * (d * n) + d * n + 3 / 10 * L * χ := by
    have h3 : phiF F ≤ Real.log (1 + a) * (d * n - χ) + Real.log (1 + d) * χ := by
      refine h1.trans_eq ?_
      ring
    have h4 : Real.log (1 + a) * (d * n - χ) ≤ (7 / 10 * L + 1) * (d * n - χ) :=
      mul_le_mul_of_nonneg_right hl2 (by linarith)
    have h5 : Real.log (1 + d) * χ ≤ (L + 1) * χ := mul_le_mul_of_nonneg_right hl1 hχ0
    linarith
  have hdn : d * n ≤ 238 / 100 * (d * T d) := by
    have := mul_le_mul_of_nonneg_left hF hdr.le
    linarith
  -- lower bound of the size
  have hsize : 196 / 100 * T d ≤ n := by
    have h3 : phiF F ≤ (L + 1) * (d * n) := by
      have h4 : L * χ ≤ L * (d * n) := mul_le_mul_of_nonneg_left hχd (by linarith)
      linarith
    have h5 : 198 / 100 * (d * L * T d) ≤ (L + 1) * (d * n) := hphi.trans h3
    have h6 : d * (198 / 100 * L * T d) ≤ d * ((L + 1) * n) := by linarith
    have h7 := le_of_mul_le_mul_left h6 hdr
    by_contra hlt
    push Not at hlt
    have h8 : (L + 1) * n < (L + 1) * (196 / 100 * T d) := mul_lt_mul_of_pos_left hlt (by linarith)
    have h9 : 200 * T d ≤ L * T d := mul_le_mul_of_nonneg_right e1 hT.le
    linarith
  refine ⟨hsize, ?_⟩
  -- the mass of the heavy flags
  have hχ : d * T d ≤ χ := by
    have h3 : 198 / 100 * (d * L * T d) ≤ 7 / 10 * L * (238 / 100 * (d * T d)) + 238 / 100 * (d * T d) + 3 / 10 * L * χ := by
      have : 7 / 10 * L * (d * n) ≤ 7 / 10 * L * (238 / 100 * (d * T d)) := mul_le_mul_of_nonneg_left hdn (by linarith)
      linarith
    by_contra hlt
    push Not at hlt
    have h8 : L * χ ≤ L * (d * T d) := mul_le_mul_of_nonneg_left hlt.le (by linarith)
    have h9 : 200 * (d * T d) ≤ L * (d * T d) := mul_le_mul_of_nonneg_right e1 hdT.le
    linarith
  have hne : F.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < F.card := by linarith
    exact_mod_cast this
  obtain ⟨F₀, hF₀, hcard, hmiss⟩ := sample F hne a (sampleSize d)
  refine ⟨F₀, hF₀, hcard, ?_⟩
  have hn0 : 0 < n := by linarith
  have hmiss' : ∑ f ∈ (heavy F a).filter (fun f => f ∉ hit F₀), (cnt F f : ℝ) ≤ 1 / 100 * (d * T d) := by
    refine hmiss.trans ?_
    have h3 : Real.exp (-(sampleSize d * a / n)) ≤ 1 / 1000 := by
      have h4 : 100 / 238 * (d : ℝ) ^ (1 / 10 : ℝ) ≤ sampleSize d * a / n := by
        rw [le_div_iff₀ hn0]
        have h5 : T d * (d : ℝ) ^ (-(3 / 5) : ℝ) ≤ sampleSize d := Nat.le_ceil _
        calc 100 / 238 * (d : ℝ) ^ (1 / 10 : ℝ) * n ≤ 100 / 238 * (d : ℝ) ^ (1 / 10 : ℝ) * (238 / 100 * T d) := by gcongr
          _ = T d * (d : ℝ) ^ (1 / 10 : ℝ) := by ring
          _ = T d * (d : ℝ) ^ (-(3 / 5) : ℝ) * a := by
            rw [ha, mul_assoc, ← Real.rpow_add hdr]; norm_num
          _ ≤ _ := by gcongr
      refine (Real.exp_le_exp.mpr (neg_le_neg h4)).trans (e2.trans ?_)
      rw [Real.rpow_neg_one]
      calc (d : ℝ)⁻¹ ≤ (1000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) e3
        _ = _ := by norm_num
    calc _ ≤ d * n * (1 / 1000) := by gcongr
      _ ≤ _ := by linarith
  have hsplit : ∑ f ∈ (heavy F a).filter (fun f => f ∈ hit F₀), (cnt F f : ℝ) +
      ∑ f ∈ (heavy F a).filter (fun f => f ∉ hit F₀), (cnt F f : ℝ) = χ := sum_filter_add_sum_filter_not _ _ _
  have h3 : ∑ f ∈ (heavy F a).filter (fun f => f ∈ hit F₀), (cnt F f : ℝ) ≤ ∑ f ∈ F, (cnt (hit F₀) f : ℝ) := by
    have h4 : ∑ f ∈ (heavy F a).filter (fun f => f ∈ hit F₀), cnt F f ≤ ∑ f ∈ F, cnt (hit F₀) f := by
      rw [← cnt_swap F (hit F₀)]
      exact sum_le_sum_of_subset fun f hf => (mem_filter.mp hf).2
    exact_mod_cast h4
  have h4 : ∑ f ∈ F, (cnt (hit F₀) f : ℝ) ≤ d * (F ∩ pred F₀).card + 1 / 20 * d * n := by
    have h5 (f : Flag d) (hf : f ∈ F) : (cnt (hit F₀) f : ℝ) ≤ d * (if f ∈ pred F₀ then 1 else 0) + 1 / 20 * d := by
      split
      · have : (cnt (hit F₀) f : ℝ) ≤ d := by exact_mod_cast cnt_le _ _
        linarith
      · next h =>
        have : ¬ (1 / 20 : ℝ) * d ≤ cnt (hit F₀) f := fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)
        linarith
    refine (sum_le_sum h5).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, filter_mem_eq_inter]
    ring
  have h6 : d * (87 / 100 * T d) ≤ d * ((F ∩ pred F₀).card : ℝ) := by linarith
  exact le_of_mul_le_mul_left h6 hdr

end GrayFine.Cycles
