module

public import Decomp.Place.Spread
public import Decomp.Place.Quota
public import Decomp.Sector.Counts

@[expose] public section

/-!
# The simultaneous placement: proof
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset Filter Topology Matrix ArcMarginals Realization Realization.Witness Decomp.Sector Decomp.Mask
open Realization.Slicing hiding ind

noncomputable section

lemma nat_dev {x q : ℕ} {X : ℝ} (h : |(x : ℝ) - q| ≤ X) : x ≤ q + ⌊X⌋₊ ∧ q ≤ x + ⌊X⌋₊ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · by_cases c : x ≤ q
    · omega
    · have : x - q ≤ ⌊X⌋₊ := Nat.le_floor (by rw [Nat.cast_sub (by omega)]; exact h2)
      omega
  · by_cases c : q ≤ x
    · omega
    · have : q - x ≤ ⌊X⌋₊ := Nat.le_floor (by rw [Nat.cast_sub (by omega)]; linarith)
      omega

/-- No test. -/
def noTest (P : FinProd) : Tests P where
  T := Empty
  vars t := t.elim
  fails t := t.elim
  local_ t := t.elim

lemma noTest_poly {P : FinProd} (e ρ : ℝ) (n : ℕ) : PolyTests e ρ n (noTest P) := by
  refine ⟨fun t => t.elim, fun t => t.elim, fun i => ?_⟩
  refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
  exact sum_eq_zero fun t _ => t.elim

section

variable {V σ B : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B] [Nonempty B]
  {a β D F C₁ c₀ c₁ : ℝ} {nn : ℕ → ℕ} {n d M : ℕ} {G : SimpleGraph V} {pt : V → σ} {i₀ j₀ : σ} {I J : Finset V}
  {Arc : B → B → Prop} {sB : B → σ} {ν : (B → V) → ℝ} {R : Plan σ B}

/-- The exponent of the deviations. -/
def devE (F c₁ : ℝ) (j₁ : ℕ) : ℝ := 3 * c₁ + (F + 1) * (2 * j₁ : ℕ) + 4

/-- The numerical conditions of `retouch`. -/
lemma retouch_num (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (P : R.Good c₀ c₁ n M sB) (N : Num (Fintype.card B) a F c₀ c₁ n) (hF : 0 ≤ F)
    (hc₁ : 0 ≤ c₁) (h16 : 16 ≤ n) (j₁ : ℕ) (hM : (n : ℝ) ^ devE F c₁ j₁ ≤ M) :
    (∀ c, 3 * Fintype.card R.Cell * (Fintype.card R.Ty + 1) * (⌊Fintype.card V * (n : ℝ) ^ (-devE F c₁ j₁)⌋₊ + 1) * Fintype.card B * (d + 1) ^ (2 * j₁) ≤ R.q c) ∧
      (2 * Fintype.card B * (Fintype.card R.Ty * ⌊Fintype.card V * (n : ℝ) ^ (-devE F c₁ j₁)⌋₊ * (Fintype.card B * (d + 1) ^ (2 * j₁)) +
        (∑ t, R.qT t + Fintype.card R.Ty * ⌊Fintype.card V * (n : ℝ) ^ (-devE F c₁ j₁)⌋₊) * Fintype.card B : ℕ) : ℝ) < M := by
  have n1 : 1 ≤ n := by omega
  have r16 : (16 : ℝ) ≤ n := by exact_mod_cast h16
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  have M0 := H.M0
  set A' := devE F c₁ j₁ with hA'
  set lam : ℝ := (F + 1) * (2 * j₁ : ℕ) with hlam
  have lam0 : 0 ≤ lam := by positivity
  set X := (Fintype.card V : ℝ) * (n : ℝ) ^ (-A') with hX
  have X0 : 0 ≤ X := by have := pp (-A'); positivity
  have X2 : X ≤ 2 * (M * (n : ℝ) ^ (-A')) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (card_V H).2 (pp _).le
  have one : 1 ≤ M * (n : ℝ) ^ (-A') := by
    have := mul_le_mul_of_nonneg_right hM (pp (-A')).le
    rwa [rpow_mul_rpow n1, add_neg_cancel, Real.rpow_zero] at this
  set Dv := ⌊X⌋₊
  have D1 : (Dv : ℝ) ≤ 2 * (M * (n : ℝ) ^ (-A')) := (Nat.floor_le X0).trans X2
  have hd : ((d : ℝ) + 1) ≤ (n : ℝ) ^ (F + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ F := Real.one_le_rpow (by linarith) hF
    rw [Real.rpow_add r0, Real.rpow_one]
    nlinarith [H.deg_le]
  have hΛ : ((d : ℝ) + 1) ^ (2 * j₁) ≤ (n : ℝ) ^ lam := by
    refine (pow_le_pow_left₀ (by positivity) hd _).trans (le_of_eq ?_)
    rw [rpow_pow]
  have Λ1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (2 * j₁) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hb : (Fintype.card B : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact_mod_cast N.bn
  have q1 : (1 : ℝ) ≤ (n : ℝ) ^ c₁ := Real.one_le_rpow (by linarith) hc₁
  constructor
  · intro c
    refine Nat.cast_le (α := ℝ).1 (le_trans ?_ (P.low c))
    push_cast
    calc _ ≤ 3 * (n : ℝ) ^ c₁ * (2 * (n : ℝ) ^ c₁) * (3 * (M * (n : ℝ) ^ (-A'))) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ lam := by
          have h1 := P.cells
          have h2 : (Fintype.card R.Ty : ℝ) + 1 ≤ 2 * (n : ℝ) ^ c₁ := by linarith [P.types]
          have h3 : (Dv : ℝ) + 1 ≤ 3 * (M * (n : ℝ) ^ (-A')) := by linarith
          have := pp (-A')
          gcongr
      _ = 18 * (n : ℝ) ^ (c₁ + c₁ + -A' + 1 + lam) * M := by simp only [← rpow_mul_rpow n1]; ring
      _ = 18 * (n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ (-c₁) * M := by
          rw [mul_assoc 18 ((n : ℝ) ^ (-3 : ℝ)), rpow_mul_rpow n1]; congr 3; rw [hA', devE]; ring
      _ ≤ 1 * (n : ℝ) ^ (-c₁) * M := by
          have : 18 * (n : ℝ) ^ (-3 : ℝ) ≤ 1 := by
            have e : (n : ℝ) ^ (-3 : ℝ) = ((n : ℝ) ^ 3)⁻¹ := by rw [Real.rpow_neg r0.le]; norm_cast
            rw [e, ← div_eq_mul_inv, div_le_one (by positivity)]
            nlinarith [mul_pos r0 r0]
          have := pp (-c₁)
          gcongr
      _ = _ := by ring
  · push_cast
    set b := (Fintype.card B : ℝ)
    have b0 : 0 ≤ b := Nat.cast_nonneg _
    set y := (Fintype.card R.Ty : ℝ) * Dv with hy
    have y0 : 0 ≤ y := by positivity
    have T1 : y * (b * ((d : ℝ) + 1) ^ (2 * j₁)) ≤ 2 * (M * (n : ℝ) ^ (c₁ + -A' + 1 + lam)) := by
      calc _ ≤ (n : ℝ) ^ c₁ * (2 * (M * (n : ℝ) ^ (-A'))) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ lam) := by
            have h1 : y ≤ (n : ℝ) ^ c₁ * (2 * (M * (n : ℝ) ^ (-A'))) := mul_le_mul P.types D1 (Nat.cast_nonneg _) (pp _).le
            have := pp (-A')
            gcongr
        _ = _ := by simp only [← rpow_mul_rpow n1]; ring
    have T2 : y * b ≤ y * (b * ((d : ℝ) + 1) ^ (2 * j₁)) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right b0 Λ1) y0
    have T3 : b * (2 * (M * (n : ℝ) ^ (c₁ + -A' + 1 + lam))) ≤ 2 * M * (n : ℝ) ^ (-2 : ℝ) := by
      calc _ ≤ (n : ℝ) ^ (1 : ℝ) * (2 * (M * (n : ℝ) ^ (c₁ + -A' + 1 + lam))) := mul_le_mul_of_nonneg_right hb (by have := pp (c₁ + -A' + 1 + lam); positivity)
        _ = 2 * M * (n : ℝ) ^ (1 + (c₁ + -A' + 1 + lam)) := by rw [← rpow_mul_rpow n1 1]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mono n1 (by rw [hA', devE]; linarith)) (by positivity)
    have T4 : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / 256 := by
      have e : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg r0.le]; norm_cast
      rw [e, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have T5 : b * ((∑ t, (R.qT t : ℝ)) * b) ≤ 1 / 8 * M := by
      calc _ ≤ b * ((n : ℝ) ^ (-c₀) * M * b) := by have := P.load; gcongr
        _ = b ^ 2 * (n : ℝ) ^ (-c₀) * M := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [N.load]) M0.le
    have T6 := mul_le_mul_of_nonneg_left (T2.trans T1) b0
    have T7 := mul_le_mul_of_nonneg_left T1 b0
    have T8 : 2 * M * (n : ℝ) ^ (-2 : ℝ) ≤ 2 * M * (1 / 256) := mul_le_mul_of_nonneg_left T4 (by positivity)
    calc _ = 2 * (b * (y * (b * ((d : ℝ) + 1) ^ (2 * j₁)))) + 2 * (b * ((∑ t, (R.qT t : ℝ)) * b)) + 2 * (b * (y * b)) := by ring
      _ < M := by linarith

end

set_option maxHeartbeats 1000000 in
/-- **Simultaneous placement** (Proposition 11.2 of the article, polynomial degree). -/
theorem placementTheorem : PlacementTheorem := by
  intro σ B _ _ _ _ _ Arc sB i₀ j₀ a β D F A c₀ c₁ C₁ ha ha1 hβ hD hF hA hc₀ hc₁ hC₁ nn
  set b := Fintype.card B with hb
  set E := readE b F c₁ with hE
  have E0 : 0 ≤ E := readE_nonneg b hF hc₁
  set j₁ : ℕ := max (radius a β D) ⌈4 / 3 * (β + 6) / a⌉₊ with hj₁
  have j1 : β + 6 ≤ 3 / 4 * (a * j₁) := by
    have h1 : 4 / 3 * (β + 6) / a ≤ j₁ := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ ha] at h1; linarith
  set A' := devE F c₁ j₁ with hA'
  have A0 : 0 ≤ A' := by rw [hA', devE]; positivity
  obtain ⟨e, ρ, e0, ρ0, hres⟩ := restriction_family a β D F A E (a / 200) c₁ 0 1 1 ha ha1 hβ hD hF hA E0 (by positivity) hc₁ one_pos zero_le_one
  obtain ⟨n₁, h₁⟩ := hres nn
  obtain ⟨n₂, h₂⟩ := slow_forms a β D F E e ρ 2 (c₁ + 1) ha hβ hD.le hF E0 e0 ρ0 (by norm_num) (by linarith) nn
  obtain ⟨n₃, h₃⟩ := global_count e E A' (c₁ + 1) ρ0
  set Cs : ℕ := ⌈3 * E + 2 * A' + (c₁ + 1) + 1 + A'⌉₊ with hCs
  obtain ⟨n₄, h₄⟩ := eventually_atTop.1 ((num_ev b ha hc₀ hF hc₁).and ((ev_ge (4 * b) (show 0 < a / 10 by positivity)).and
    (eventually_ge_atTop (max 16 (max (nn 0) (max (nn ⌈(F + 1) * j₁⌉₊) (nn Cs)))))))
  refine ⟨max (max n₁ n₂) (max n₃ n₄), fun n hn V _ _ G d M pt I J ν R H L P κ _ _ U U' p₀ pₛ hκ Dm η _ 𝒜 θ hη h𝒜 hθ hθ1 => ?_⟩
  have g1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have g2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have g3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have g4 : n₄ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨N, rb, big⟩ := h₄ n g4
  have h16 : 16 ≤ n := (le_max_left _ _).trans big
  have nn0 : nn 0 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans big)
  have nn1 : nn ⌈(F + 1) * j₁⌉₊ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans big))
  have nn2 : nn Cs ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans big))
  have n1 : 1 ≤ n := by omega
  have r16 : (16 : ℝ) ≤ n := by exact_mod_cast h16
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  have h : SG R ν pt a c₀ n d := sys_good H L P n1 ha.le N.load N.pair
  have hh1 : 2 * Fintype.card B * (n : ℝ) ^ (-c₀) ≤ 1 := by
    have b1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
    have := N.load; have := pp (-c₀); nlinarith
  have hs : ∀ s, 0 < R.freeSum s := fun s => (by have := H.M0; positivity : (0 : ℝ) < M / 2).trans_le (freeSum_pos P H.M0 hh1 s)
  have hAa : a ≤ A := by linarith
  -- the size
  have cardI : Fintype.card I = M := by
    rw [Fintype.card_coe, ← H.part i₀]; congr 1; ext x; simp [H.mem_I]
  have neI : Nonempty I := Fintype.card_pos_iff.1 (by rw [cardI]; exact H.size_pos)
  have large : (n : ℝ) ^ (3 * E + 2 * A' + (c₁ + 1) + 1 + A') ≤ M := by
    have h1 := H.sector.toIsWeakSector.large ha (by omega) Cs nn2
    rw [cardI] at h1
    refine le_trans ?_ h1.le
    rw [← Real.rpow_natCast]; exact rpow_mono n1 (Nat.le_ceil _)
  have cV := (card_V H).1
  -- the final law
  obtain ⟨Jl, PL, -, F1⟩ := h₁ n g1 ((sys R ν pt).space h) κ hκ (fun _ => I) (fun _ => J) (fun _ => blk G d I J) (fun _ => H.sector) p₀ pₛ
    (fun k => ⟨(Dm k).low, (Dm k).le, (Dm k).le_one⟩) (fun k ω => active I J (Sys.lab ω) (U k) (U' k)) (fun _ => readsP h)
    (fun k => maskData H L P h N hAa ha hF hc₁ nn0 (Dm k)) (noTest _) (noTest_poly 0 1 n)
  have PL' := PL
  obtain ⟨s, Gg, -, -, -, -, RS⟩ := PL'
  classical
  set Y := blk G d I J with hY
  have F2 : ∀ e : η, finalProb Jl (fun ω => ¬ ∀ g ∈ slowSpace (placeWalk Y) θ, ∑ x, g x = 0 →
      |∑ z : Cnd R ν, qf (cform (I := I) (J := J) (𝒜 e) z.1 z.2.1 (Sys.kp ω z)) g - ∑ z : Cnd R ν, ((sys R ν pt).space h).expect fun ω => qf (cform (I := I) (J := J) (𝒜 e) z.1 z.2.1 (Sys.kp ω z)) g|
        ≤ (n : ℝ) ^ (-2 : ℝ) * En Y g) ≤ (n : ℝ) ^ (-(c₁ + 1)) := fun e =>
    h₂ n g2 I J Y H.sector ((sys R ν pt).space h) Jl PL (Cnd R ν) _ _ _ (local_copies H P N hF hc₁ h (𝒜 e)) θ hθ hθ1
  set X := (Fintype.card V : ℝ) * (n : ℝ) ^ (-A') with hX
  have NV : (n : ℝ) ^ (3 * E + 2 * A' + (c₁ + 1) + 1) ≤ Fintype.card V := ((rpow_mono n1 (by linarith)).trans large).trans cV
  have F3 : ∀ t, finalProb Jl (fun ω => X < |∑ z, kt h t z ω - R.qT t|) ≤ (n : ℝ) ^ (-(c₁ + 1)) := fun t => by
    have := h₃ n g3 ((sys R ν pt).space h) Jl PL (Cnd R ν) (kt h t) _ (Fintype.card V) (fun z ω => (kt01 t z ω).1) (fun z ω => (kt01 t z ω).2)
      (fun z ω ω' q => by
        have : Sys.kp ω z = Sys.kp ω' z := Sys.kp_dep z ω ω' q
        unfold kt; rw [this]) (local_copies (I := I) (J := J) H P N hF hc₁ h ∅).poly (cnd_card H P N hF hc₁ h) NV
    rwa [expect_types L h t] at this
  have F4 : ∀ c, finalProb Jl (fun ω => X < |∑ v ∈ univ.filter (fun v => pt v = R.side c), Sys.mark {c} v ω - R.q c|) ≤ (n : ℝ) ^ (-(c₁ + 1)) := fun c => by
    have := h₃ n g3 ((sys R ν pt).space h) Jl PL V (fun v ω => if pt v = R.side c then Sys.mark {c} v ω else 0) (Sys.rd h) (Fintype.card V)
      (fun v ω => by split_ifs; exacts [(mark01 _ _ ω).1, le_rfl]) (fun v ω => by split_ifs; exacts [(mark01 _ _ ω).2, zero_le_one])
      (fun v ω ω' q => by
        have : Sys.lab ω v = Sys.lab ω' v := Sys.lab_dep v ω ω' q
        simp only [Sys.mark, this]) (polyReads_vertices H P N hF hc₁ h) (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow (by linarith) E0)) NV
    simp only [← sum_filter] at this
    rwa [expect_cells H L P h hs c] at this
  -- an outcome with all the properties
  have union : ∀ {κ' : Type} [Fintype κ'], (Fintype.card κ' : ℝ) ≤ (n : ℝ) ^ c₁ → ∀ Ev : κ' → ((sys R ν pt).space h).Outcome → Prop,
      (∀ k, finalProb Jl (Ev k) ≤ (n : ℝ) ^ (-(c₁ + 1))) → finalProb Jl (fun ω => ∃ k, Ev k ω) ≤ (n : ℝ) ^ (-1 : ℝ) := by
    intro κ' _ hκ' Ev hEv
    refine (finalProb_exists RS.nonneg Ev).trans ((sum_le_sum fun k _ => hEv k).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hκ' (pp _).le).trans (le_of_eq ?_)
    rw [rpow_mul_rpow n1]; congr 1; ring
  have small : (n : ℝ) ^ (-1 : ℝ) ≤ 1 / 16 := by
    rw [Real.rpow_neg_one, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) r16
  obtain ⟨o, ho, ⟨o1, o2, o3, o4⟩⟩ := RS.exists_outcome (fun ω => (∀ k S, Mask.Near Y (radius a β D) ((n : ℝ) ^ (a / 10)) S (active I J (Sys.lab ω) (U k) (U' k)) →
      Restricted a β D F nn n Y (p₀ k) (pₛ k) S) ∧ (∀ e : η, ∀ g ∈ slowSpace (placeWalk Y) θ, ∑ x, g x = 0 →
      |∑ z : Cnd R ν, qf (cform (I := I) (J := J) (𝒜 e) z.1 z.2.1 (Sys.kp ω z)) g - ∑ z : Cnd R ν, ((sys R ν pt).space h).expect fun ω => qf (cform (I := I) (J := J) (𝒜 e) z.1 z.2.1 (Sys.kp ω z)) g|
        ≤ (n : ℝ) ^ (-2 : ℝ) * En Y g) ∧ (∀ t, |∑ z, kt h t z ω - R.qT t| ≤ X) ∧ ∀ c, |∑ v ∈ univ.filter (fun v => pt v = R.side c), Sys.mark {c} v ω - R.q c| ≤ X) (by
    have u2 := union hη _ F2
    have u3 := union P.types _ F3
    have u4 := union P.cells _ F4
    refine lt_of_le_of_lt ((finalProb_mono RS.nonneg fun o _ q => ?_).trans ((finalProb_or RS.nonneg _ _).trans (add_le_add F1 ((finalProb_or RS.nonneg _ _).trans
      (add_le_add u2 ((finalProb_or RS.nonneg _ _).trans (add_le_add u3 u4))))))) (by linarith)
    by_contra q'
    simp only [not_or, not_exists, not_not, not_lt] at q'
    exact q q')
  set ω := o.2.1 with hω
  have wω := RS.weight o ho
  have legal := fl_legal ω wω
  obtain ⟨pk, lk⟩ := lab_eq L ω
  have hsd : ∀ v, R.side (Sys.lab ω v) = pt v := fun v => by rw [lk]; exact labOf_side L P pk (fun v => (legal v).2) v
  obtain ⟨num1, num2⟩ := retouch_num H P N hF hc₁ h16 j₁ ((rpow_mono n1 (by linarith)).trans large)
  obtain ⟨cell, K', ch, Pl, pk', Ch, hch⟩ := retouch H L P n1 ha.le ω wω (gb G (2 * j₁)) (Dv := ⌊X⌋₊) (fun u v => gb_sym _ u v) (fun v => gb_card H _ v)
    (fun v => Realization.Families.mem_ball.2 (Realization.Families.Near.refl _ _ _)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
    (fun t => nat_dev (by rw [← sum_kt]; exact o3 t)) (fun c _ => (nat_dev (by rw [← sum_mark c ω hsd]; exact o4 c)).1) num1 num2
  refine ⟨cell, _, Pl, fun k S hS => o1 k S (near_active Ch (le_max_left _ _) (U k) (U' k) (by rw [← hb]; linarith) hS), fun e => ?_⟩
  refine slow_of_centred H.sector.bisto hθ1 (fun g => En (copyEdges I J (fun t => (ofTy K' t).image fun e => e.2.1) (𝒜 e)) g ≤
    (C₁ * (∑ z ∈ 𝒜 e, (R.qT z.1 : ℝ)) / M + (n : ℝ) ^ (-1 : ℝ)) * En Y g) (fun g m hg => by rwa [En_shift, En_shift] at hg) fun g hg g0 => ?_
  have En0 := En_nonneg H.sector.bisto.nonneg g
  have k1 := final_energy H L ω pk' hch (h𝒜 e) g
  have k2 := (abs_le.1 (o2 e g hg g0)).2
  have k3 := mean_energy H L h (h𝒜 e) g
  have k4 := chPl_mass H.sector Ch (by omega) hF nn1 hθ hg g0
  have k5 : 4 * (b : ℝ) ^ 2 * (2 * b * (n : ℝ) ^ (β - 3 / 4 * (a * j₁))) ≤ 8 * (n : ℝ) ^ (-2 : ℝ) := by
    have bn : (b : ℝ) ≤ n := by exact_mod_cast N.bn
    have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have e3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by norm_cast
    calc _ = 8 * ((b : ℝ) ^ 3 * (n : ℝ) ^ (β - 3 / 4 * (a * j₁))) := by ring
      _ ≤ 8 * ((n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-6 : ℝ)) := by
          rw [e3]
          have := rpow_mono n1 (show β - 3 / 4 * (a * j₁) ≤ -6 by linarith)
          have := pp (β - 3 / 4 * (a * j₁))
          gcongr
      _ ≤ _ := by rw [rpow_mul_rpow n1]; exact mul_le_mul_of_nonneg_left (rpow_mono n1 (by norm_num)) (by norm_num)
  have k6 : 9 * (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-1 : ℝ) := by
    have : (n : ℝ) ^ (-1 : ℝ) = n * (n : ℝ) ^ (-2 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (n : ℝ)]; rw [rpow_mul_rpow n1]; norm_num
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (pp _).le
  have k7 : 4 * (Fintype.card B : ℝ) ^ 2 * ∑ z ∈ chPl I J ch, g z ^ 2 ≤ 8 * (n : ℝ) ^ (-2 : ℝ) * En Y g := by
    calc _ ≤ 4 * (b : ℝ) ^ 2 * (2 * b * (n : ℝ) ^ (β - 3 / 4 * (a * j₁)) * En Y g) := mul_le_mul_of_nonneg_left k4 (by positivity)
      _ = 4 * (b : ℝ) ^ 2 * (2 * b * (n : ℝ) ^ (β - 3 / 4 * (a * j₁))) * En Y g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k5 En0
  have k8 := mul_le_mul_of_nonneg_right k6 En0
  linarith

end

end Decomp.Place
