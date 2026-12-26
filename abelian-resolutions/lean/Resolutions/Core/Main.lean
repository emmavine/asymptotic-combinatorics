module

public import Resolutions.Core.Family
public import Groups.Core.Main

/-!
# The lower bound for every system which has exchanges

`StepCore` (statement in `Steps.lean`): section 7 of the article.
-/

@[expose] public section

namespace Resolutions.Cor

open Finset Filter Inst
open Groups (bb qq pp tt)
open scoped Classical

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {V : Finset W} {E : Finset (Finset W)} {U : ι → Finset W} {d : Draw W ι} {P : ι → Finset (Finset W)} {K : ℕ}

/-! ## Counting -/

omit [AddCommGroup W] [Fintype W] in
/-- A family contains few of the sets `A`. -/
theorem count_le {S : ι → Finset W} {𝓜 : Finset (Finset (ι × {e // e ∈ E}))} {m N : ℕ}
    (comp : ∀ A ∈ 𝓜, ∃ f : E → ι, IsFamily E S f ∧ ∀ p ∈ A, f p.2 = p.1) (hN : E.card ≤ N)
    (hm : ∀ A ∈ 𝓜, E.card ≤ A.card + m) : 𝓜.card ≤ (N + 1) ^ m * numFamilies E S := by
  rcases 𝓜.eq_empty_or_nonempty with e | ⟨A₀, hA₀⟩
  · rw [e, card_empty]; exact Nat.zero_le _
  have : Nonempty (E → ι) := ⟨(comp A₀ hA₀).choose⟩
  choose! f hf using comp
  have num : numFamilies E S = (univ.filter fun f : E → ι => IsFamily E S f).card := by
    unfold numFamilies
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [num]
  refine card_le_mul_card_image_of_maps_to (f := f) (fun A hA => mem_filter.2 ⟨mem_univ _, (hf A hA).1⟩) _ fun g _ => ?_
  set G : Finset (ι × {e // e ∈ E}) := univ.image fun e : {e // e ∈ E} => (g e, e) with hG
  have cG : G.card ≤ E.card := card_image_le.trans (by rw [card_univ, Fintype.card_coe])
  have sub : ∀ A ∈ 𝓜.filter (fun A => f A = g), A ⊆ G := by
    intro A hA p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hA
    have e := (hf A h1).2 p hp
    refine mem_image.2 ⟨p.2, mem_univ _, Prod.ext ?_ rfl⟩
    rw [← h2]; exact e
  calc _ ≤ (G.powerset.filter fun B => B.card ≤ m).card := by
        refine card_le_card_of_injOn (fun A => G \ A) (fun A hA => ?_) fun A hA A' hA' e => ?_
        · refine mem_filter.2 ⟨mem_powerset.2 sdiff_subset, ?_⟩
          have h1 := hm A (mem_filter.1 hA).1
          change (G \ A).card ≤ m
          rw [card_sdiff_of_subset (sub A hA)]; omega
        · have e : G \ A = G \ A' := e
          rw [← Finset.sdiff_sdiff_eq_self (sub A hA), e, Finset.sdiff_sdiff_eq_self (sub A' hA')]
    _ ≤ (G.card + 1) ^ m := Groups.Cor.subsets_le G m
    _ ≤ (N + 1) ^ m := Nat.pow_le_pow_left (by omega) m

/-! ## The number of indices and of blocks -/

/-- `n - K ≤ 2 |ι| ≤ n + 2 K`, `|ι| ≤ n`, and `|E|` is about `n² / 6`. -/
theorem sizes (SE : Setting K V E U) (big : 16 * K + 16 ≤ Fintype.card W) :
    Fintype.card W ≤ 2 * Fintype.card ι + K ∧ Fintype.card ι ≤ Fintype.card W ∧
      (Fintype.card W : ℝ) ^ 2 / 8 ≤ E.card ∧ (E.card : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := by
  have G : Geo E := geo_of fun t ht => (SE.sys.triple t ht).2
  have cV : Fintype.card W ≤ V.card + K := by
    have h1 := SE.sys.points
    have h2 := card_add_card_compl V
    omega
  obtain ⟨v, hv⟩ : V.Nonempty := card_pos.1 (by omega)
  have h1 := SE.gaps.name v hv
  have h2 := SE.gaps.name_le v hv
  have h3 := two_deg G v
  have h4 := SE.sys.degree v hv
  have h5 := sum_deg G (Subset.refl E)
  have low : V.card * (Fintype.card W - K) ≤ 6 * E.card := by
    calc V.card * (Fintype.card W - K) ≤ ∑ v ∈ V, 2 * deg E v := by
          rw [← smul_eq_mul]
          exact card_nsmul_le_sum _ _ _ fun v hv => by have := SE.sys.degree v hv; omega
      _ ≤ ∑ v, 2 * deg E v := sum_le_sum_of_subset (subset_univ _)
      _ = 6 * E.card := by rw [← mul_sum, h5]; ring
  have upp : 6 * E.card ≤ Fintype.card W * Fintype.card W := by
    calc 6 * E.card = ∑ v, 2 * deg E v := by rw [← mul_sum, h5]; ring
      _ ≤ ∑ _v : W, Fintype.card W := sum_le_sum fun v _ => by have := two_deg G v; omega
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have a : (Fintype.card W : ℝ) * (15 / 16) ≤ V.card := by
      have a1 : (Fintype.card W : ℝ) ≤ V.card + K := by exact_mod_cast cV
      have a2 : 16 * (K : ℝ) + 16 ≤ Fintype.card W := by exact_mod_cast big
      linarith
    have b : (Fintype.card W : ℝ) * (15 / 16) ≤ (Fintype.card W - K : ℕ) := by
      rw [Nat.cast_sub (by omega)]
      have a2 : 16 * (K : ℝ) + 16 ≤ Fintype.card W := by exact_mod_cast big
      linarith
    have c : ((V.card : ℝ)) * (Fintype.card W - K : ℕ) ≤ 6 * E.card := by exact_mod_cast low
    have e := mul_le_mul a b (by positivity) (Nat.cast_nonneg _)
    nlinarith [sq_nonneg (Fintype.card W : ℝ)]
  · have c : 6 * (E.card : ℝ) ≤ (Fintype.card W : ℝ) * Fintype.card W := by exact_mod_cast upp
    have : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    rw [sq]; linarith

/-- `log |ι|` is almost `log (n / 2)`. -/
theorem log_index (SE : Setting K V E U) (big : 16 * K + 16 ≤ Fintype.card W) :
    (E.card : ℝ) * (Real.log (Fintype.card W / 2) - 3) - 2 * K * Fintype.card W ≤ E.card * (Real.log (Fintype.card ι) - 3) := by
  obtain ⟨h1, -, -, h4⟩ := sizes SE big
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card W := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = K := ⟨_, rfl⟩
  have a1 : n ≤ 2 * m + κ := by rw [hn, hm, hκ]; exact_mod_cast h1
  have a2 : 16 * κ + 16 ≤ n := by rw [hn, hκ]; exact_mod_cast big
  have κ0 : 0 ≤ κ := by rw [hκ]; exact Nat.cast_nonneg _
  rw [← hn] at h4
  rw [← hn, ← hm, ← hκ]
  have np : 0 < n := by linarith
  have mp : 0 < m := by linarith
  have l1 : Real.log (n / 2) - Real.log m ≤ 2 * κ / n := by
    rw [← Real.log_div (by positivity) mp.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_div, div_sub_one (by positivity), div_le_div_iff₀ (by positivity) np]
    nlinarith
  have E0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  have l2 : (E.card : ℝ) * (Real.log (n / 2) - Real.log m) ≤ n ^ 2 * (2 * κ / n) :=
    (mul_le_mul_of_nonneg_left l1 E0).trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have l3 : n ^ 2 * (2 * κ / n) = 2 * κ * n := by field_simp
  rw [l3] at l2
  linarith

/-! ## What is needed about `n` -/

structure Num (a C₂ CW : ℝ) (K n : ℕ) : Prop where
  old : Groups.Cor.Num a C₂ C₂ K n
  big : 16 * K + 16 ≤ n
  xi : CW * (2 * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4) : ℝ)
  many : (n : ℝ) ^ (19 / 10 : ℝ) ≤ (n : ℝ) ^ 2 / 8

theorem ev_num {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) (C₂ CW : ℝ) (K : ℕ) : ∀ᶠ n : ℕ in atTop, Num a C₂ CW K n := by
  filter_upwards [Groups.Cor.ev_num ha ha1 C₂ C₂ K, eventually_ge_atTop (16 * K + 16),
    Groups.Labels.log_pow_mul_le (2 * CW) 0 (show (-(1 / 3) : ℝ) < -(1 / 4) by norm_num),
    Groups.Labels.log_pow_mul_le 8 0 (show (19 / 10 : ℝ) < 2 by norm_num)] with n h1 h2 h3 h4
  simp only [pow_zero, mul_one] at h3 h4
  refine ⟨h1, h2, by linarith, ?_⟩
  have e : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by rw [← Real.rpow_natCast]; norm_num
  rw [e] at h4; linarith

/-- For each point, the numbers of remaining indices and of remaining blocks almost agree. -/
theorem im1 {a : ℝ} (B : Base K V E U d P) (Sz : d.Sizes a V) (np : (0 : ℝ) < Fintype.card W) {v : W} (hv : v ∈ V) :
    |((univ.filter fun i : ι => (.inr (i, v) : Res E ι) ∈ RS V E U d P).card : ℝ) -
      (univ.filter fun e : {e // e ∈ E} => v ∈ e.1 ∧ (.inl e : Res E ι) ∈ RS V E U d P).card| ≤
      2 * (Fintype.card W : ℝ) ^ (-(1 / 3) : ℝ) * Fintype.card W := by
  have h1 := count_cells B v
  have h2 := count_indices B hv
  have h3 := B.set.gaps.name v hv
  have h4 := abs_le.1 (Sz.blocks v hv)
  have h5 := abs_le.1 (Sz.points v hv)
  have h1 : ((univ.filter fun e : {e // e ∈ E} => v ∈ e.1 ∧ (.inl e : Res E ι) ∈ RS V E U d P).card : ℝ) +
    (deg d.E₀ v + (∑ i, deg (P i) v : ℕ)) = deg E v := by exact_mod_cast h1
  have h2 : ((univ.filter fun i : ι => (.inr (i, v) : Res E ι) ∈ RS V E U d P).card : ℝ) + (univ.filter fun i => v ∈ U i).card +
    (univ.filter fun i => v ∈ d.R i).card + (∑ i, deg (P i) v : ℕ) = Fintype.card ι + (univ.filter fun i => v ∈ d.T i).card := by
    exact_mod_cast h2
  have h3 : ((univ.filter fun i => v ∈ U i).card : ℝ) + deg E v = Fintype.card ι := by exact_mod_cast h3
  have third : 2 * (Fintype.card W : ℝ) ^ (-(1 / 3) : ℝ) * Fintype.card W = 2 * (Fintype.card W : ℝ) ^ (2 / 3 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add_one np.ne']; norm_num
  rw [third, abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-! ## The theorem -/

set_option maxHeartbeats 1000000 in
theorem stepCore : StepCore := by
  intro HC HW HG HI
  have ha : Groups.Small (1 / 10 ^ 7) := ⟨by norm_num, le_rfl⟩
  obtain ⟨a, haa⟩ : ∃ a : ℝ, a = 1 / 10 ^ 7 := ⟨_, rfl⟩
  rw [← haa] at ha
  obtain ⟨CW, CW1, HW⟩ := family HW
  obtain ⟨CG, nG, HG⟩ := greedyAt HG ha
  obtain ⟨Ck, HI⟩ := HI a ha
  refine ⟨a / 27, by linarith [ha.1], Ck, fun Cp K => ?_⟩
  obtain ⟨CI₀, nI, HI⟩ := HI Cp K
  obtain ⟨nC, HC⟩ := HC a ha K
  obtain ⟨nW, HW⟩ := HW K
  -- the constants
  obtain ⟨CI, hCI⟩ : ∃ CI : ℝ, CI = max CI₀ 0 := ⟨_, rfl⟩
  have CI0 : 0 ≤ CI := by rw [hCI]; exact le_max_right _ _
  have CIle : CI₀ ≤ CI := by rw [hCI]; exact le_max_left _ _
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 24 + 16 * CI := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = CW * C₁ := ⟨_, rfl⟩
  obtain ⟨CG', hCG⟩ : ∃ CG' : ℝ, CG' = max CG 0 := ⟨_, rfl⟩
  have CG0 : 0 ≤ CG' := by rw [hCG]; exact le_max_right _ _
  have CGle : CG ≤ CG' := by rw [hCG]; exact le_max_left _ _
  have C₁1 : 1 ≤ C₁ := by rw [hC₁]; linarith
  have C₂1 : C₁ ≤ C₂ := by rw [hC₂]; exact le_mul_of_one_le_left (by linarith) CW1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ev_num ha.1 (ha.2.trans (by norm_num)) C₂ CW K)
  refine ⟨4 * CG' * C₂ + 2 * K, max (max n₀ nG) (max (max nI nC) nW), ?_⟩
  intro W _ _ _ V E hn HP ι _ _ U SE bal
  have N' := hn₀ (Fintype.card W) ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have N := N'.old
  have Gr := HG (Fintype.card W) ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn2 : max nI nC ≤ Fintype.card W := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨d, Vd, Sz, Cl⟩ := HC W ι V E U ((le_max_right _ _).trans hn2) SE
  obtain ⟨P, I⟩ := HI W V E ((le_max_left _ _).trans hn2) HP ι U d SE Vd Sz
  obtain ⟨z1, z2, z3, z4⟩ := sizes SE N'.big
  have logi := log_index SE N'.big
  have B : Base K V E U d P := ⟨SE, Vd, I.blocks, I.disj, I.zero, I.two, I.one⟩
  have im := fun (v : W) (hv : v ∈ V) => im1 B Sz (by exact_mod_cast (by have := N.two; omega : 0 < Fintype.card W)) hv
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, n = Fintype.card W := ⟨_, rfl⟩
  have np : (0 : ℝ) < Fintype.card W := by exact_mod_cast (by have := N.two; omega : 0 < Fintype.card W)
  have n1 : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast (by have := N.two; omega : 1 ≤ Fintype.card W)
  have n2 : (2 : ℝ) ≤ Fintype.card W := by exact_mod_cast N.two
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (Fintype.card W : ℝ) ^ (-(a / 26)) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have sqr : Real.sqrt (qq a (Fintype.card W)) = s := by
    have : qq a (Fintype.card W) = s * s := by unfold Groups.qq; rw [hs, ← Real.rpow_add np]; congr 1; ring
    rw [this, Real.sqrt_mul_self s0.le]
  have Nbt := N.bt; have Ntq := N.tq; have Nkn := N.kn; have Npn := N.pn; have Nc1 := N.c1; have Nxi := N.xi
  have Nc2 := N.c2; have Nsl := N.sl
  rw [← hs] at Nbt Ntq Nkn Npn Nc1 Nxi Nc2 Nsl
  have sn0 : 0 ≤ s * Fintype.card W := by positivity
  have CIs : CI₀ * Real.sqrt (qq a (Fintype.card W)) * Fintype.card W ≤ CI * (s * Fintype.card W) := by
    rw [sqr, mul_assoc]; exact mul_le_mul_of_nonneg_right CIle sn0
  have tn : 6 * tt a (Fintype.card W) * Fintype.card W ≤ s * Fintype.card W := mul_le_mul_of_nonneg_right Ntq np.le
  have D2 : (Fintype.card ι : ℝ) ≤ Fintype.card W := by exact_mod_cast z2
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have big : 16 * (K : ℝ) + 16 ≤ Fintype.card W := by exact_mod_cast N'.big
  have D1 : (Fintype.card W : ℝ) / 4 ≤ Fintype.card ι := by
    have : (Fintype.card W : ℝ) ≤ 2 * Fintype.card ι + K := by exact_mod_cast z1
    linarith
  have p0 : 0 ≤ pp a (Fintype.card W) := by unfold Groups.pp Groups.tt; positivity
  have X := miss B (e₀ := ⌊s * Fintype.card W⌋₊) (r := ⌊s * Fintype.card W⌋₊) (pc := ⌊CI * (s * Fintype.card W)⌋₊)
    (pn := ⌊CI * (s * Fintype.card W)⌋₊)
    (fun v hv => Nat.le_floor (by
      have h1 := (abs_le.1 (Sz.blocks v hv)).2
      have h2 := mul_le_mul_of_nonneg_left D2 p0
      linarith))
    (fun v => Nat.le_floor (((Nat.cast_le.2 (card_le_card fun i hi =>
      mem_filter.2 ⟨mem_univ _, mem_union_left _ (mem_filter.1 hi).2⟩)).trans (Sz.le_point v)).trans tn))
    (fun i => Nat.le_floor (((Nat.cast_le.2 (card_le_card subset_union_left)).trans (Sz.le_class i)).trans tn))
    (fun i => Nat.le_floor ((I.size_class i).trans CIs)) (fun v => Nat.le_floor ((I.size_point v).trans CIs))
  have f1 : (⌊s * Fintype.card W⌋₊ : ℝ) ≤ s * Fintype.card W := Nat.floor_le sn0
  have f2 : (⌊CI * (s * Fintype.card W)⌋₊ : ℝ) ≤ CI * (s * Fintype.card W) := Nat.floor_le (mul_nonneg CI0 sn0)
  have CIsn : 0 ≤ CI * (s * Fintype.card W) := mul_nonneg CI0 sn0
  have L1 : 0 < Real.log (Fintype.card W) := Real.log_pos (by linarith)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = C₂ * s := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; exact mul_nonneg (by linarith) s0.le
  have C₁s : 6 * (s * Fintype.card W) + 4 * (CI * (s * Fintype.card W)) ≤ C₁ * s * Fintype.card ι := by
    have e : C₁ * s * (Fintype.card W / 4) = 6 * (s * Fintype.card W) + 4 * (CI * (s * Fintype.card W)) := by rw [hC₁]; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left D1 (mul_nonneg (by linarith) s0.le)
  obtain ⟨𝓜, g1, g2⟩ := HW W ι V E U d P _ _ _ a CG (C₁ * s) (2 * (Fintype.card W : ℝ) ^ (-(1 / 3) : ℝ)) θ
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) Gr B X
    (by positivity) (Nxi.trans (le_mul_of_one_le_left s0.le C₁1)) (by rw [← mul_assoc, ← hC₂]; linarith) (by
      push_cast; linarith) (by
      push_cast; linarith) im N'.xi (by rw [hθ, ← mul_assoc, ← hC₂]) (by
      push_cast
      have h1 : (⌊s * Fintype.card W⌋₊ : ℝ) + ⌊CI * (s * Fintype.card W)⌋₊ + (K + ⌊s * Fintype.card W⌋₊ + 3 * ⌊CI * (s * Fintype.card W)⌋₊) ≤
          3 * (s * Fintype.card W) + 4 * (CI * (s * Fintype.card W)) := by linarith
      have h2 : 3 * (s * Fintype.card W) + 4 * (CI * (s * Fintype.card W)) ≤ θ * (Fintype.card W / 2) := by
        have h3 := mul_le_mul_of_nonneg_right C₂1 (show 0 ≤ s * Fintype.card W / 2 by positivity)
        have e1 : θ * ((Fintype.card W : ℝ) / 2) = C₂ * (s * Fintype.card W / 2) := by rw [hθ]; ring
        have e2 : C₁ * (s * Fintype.card W / 2) = 12 * (s * Fintype.card W) + 8 * (CI * (s * Fintype.card W)) := by rw [hC₁]; ring
        rw [e1]; linarith
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) np.le
      have h4 := mul_le_mul_of_nonneg_right z3 θ0
      linarith)
    (Nbt.trans (by rw [hθ]; exact le_mul_of_one_le_left s0.le (C₁1.trans C₂1))) (by rw [hθ]; exact Nc2)
    (by unfold Groups.bb Groups.tt; positivity) (N'.many.trans z3) z4 (by linarith) z2 N.two
  -- the counting
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊CG' * θ * (Fintype.card W : ℝ) ^ 2⌋₊ := ⟨_, rfl⟩
  have m1 : (m : ℝ) ≤ CG' * θ * (Fintype.card W : ℝ) ^ 2 := by rw [hm]; exact Nat.floor_le (by positivity)
  have cE : E.card ≤ Fintype.card W ^ 2 := by exact_mod_cast z4
  have cnt := count_le (E := E) (S := fun i => V \ U i) (N := Fintype.card W ^ 2) (m := m)
    (fun A hA => complete B (g2 A hA).1 bal Cl I (g2 A hA).2.2.1 (g2 A hA).2.2.2) cE (fun A hA => by
      have h1 := (g2 A hA).2.1
      have h3 : (E.card : ℝ) * (CG * θ) ≤ CG' * θ * (Fintype.card W : ℝ) ^ 2 := by
        have a1 : CG * θ ≤ CG' * θ := mul_le_mul_of_nonneg_right CGle θ0
        have a2 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) E.card)
        have a3 := mul_le_mul_of_nonneg_right z4 (mul_nonneg CG0 θ0)
        linarith
      have h4 : E.card - A.card ≤ m := by
        rw [hm]
        refine Nat.le_floor ?_
        rcases Nat.le_total A.card E.card with q | q
        · rw [Nat.cast_sub q]; linarith
        · rw [Nat.sub_eq_zero_of_le q, Nat.cast_zero]; positivity
      omega)
  have pos𝓜 : (0 : ℝ) < 𝓜.card := (Real.exp_pos _).trans_le g1
  have cnt' : (𝓜.card : ℝ) ≤ ((Fintype.card W : ℝ) ^ 2 + 1) ^ m * numFamilies E fun i => V \ U i := by exact_mod_cast cnt
  have posN : 0 < numFamilies E fun i => V \ U i := by
    rcases Nat.eq_zero_or_pos (numFamilies E fun i => V \ U i) with z | z
    · rw [z, Nat.cast_zero, mul_zero] at cnt'; linarith
    · exact z
  refine ⟨posN, ?_⟩
  have posN' : (0 : ℝ) < numFamilies E fun i => V \ U i := by exact_mod_cast posN
  have l1 := (Real.le_log_iff_exp_le pos𝓜).2 g1
  have l2 := Real.log_le_log pos𝓜 cnt'
  rw [Real.log_mul (by positivity) posN'.ne', Real.log_pow] at l2
  have l3 : Real.log ((Fintype.card W : ℝ) ^ 2 + 1) ≤ 3 * Real.log (Fintype.card W) := by
    have : (Fintype.card W : ℝ) ^ 2 + 1 ≤ (Fintype.card W : ℝ) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left n2 (sq_nonneg (Fintype.card W : ℝ))]
    refine (Real.log_le_log (by positivity) this).trans (le_of_eq ?_)
    rw [Real.log_pow]; norm_num
  have l4 : (m : ℝ) * Real.log ((Fintype.card W : ℝ) ^ 2 + 1) ≤ CG' * θ * (Fintype.card W : ℝ) ^ 2 * (3 * Real.log (Fintype.card W)) :=
    mul_le_mul m1 l3 (Real.log_nonneg (by nlinarith)) (by positivity)
  have l5 : CG * θ * (Fintype.card W : ℝ) ^ 2 * Real.log (Fintype.card W) ≤ CG' * θ * (Fintype.card W : ℝ) ^ 2 * Real.log (Fintype.card W) := by
    gcongr
  have e1 : (Fintype.card W : ℝ) ^ (2 - a / 27) = (Fintype.card W : ℝ) ^ 2 * (Fintype.card W : ℝ) ^ (-(a / 27)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add np]; congr 1
  have l6 : 4 * (CG' * θ * (Fintype.card W : ℝ) ^ 2 * Real.log (Fintype.card W)) ≤ 4 * CG' * C₂ * (Fintype.card W : ℝ) ^ (2 - a / 27) := by
    have e2 : 4 * (CG' * θ * (Fintype.card W : ℝ) ^ 2 * Real.log (Fintype.card W)) =
        4 * CG' * C₂ * (Fintype.card W : ℝ) ^ 2 * (s * Real.log (Fintype.card W)) := by
      rw [hθ]; ring
    have C₂0 : 0 ≤ C₂ := by linarith
    have p := mul_le_mul_of_nonneg_left Nsl (show 0 ≤ 4 * CG' * C₂ * (Fintype.card W : ℝ) ^ 2 by positivity)
    rw [e1, e2]
    exact p.trans (le_of_eq (by ring))
  have l7 : 2 * (K : ℝ) * Fintype.card W ≤ 2 * K * (Fintype.card W : ℝ) ^ (2 - a / 27) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (Fintype.card W : ℝ) = (Fintype.card W : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1 (by have := ha.2; linarith)
  linarith

end Resolutions.Cor
