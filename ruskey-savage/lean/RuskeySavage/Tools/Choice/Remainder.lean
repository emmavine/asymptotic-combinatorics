module

public import RuskeySavage.Tools.Choice.Transport

@[expose] public section

/-!
# The choice theorem: what remains after `J` steps

"Conditioning on the variables outside the color `g`" is written as resampling: `mixAt c g ω η` takes the
coordinates of color `g` from `ω` and the others from `η`, and `prob_le_of_resample` says that a bound
that holds for every fixed `η` holds for the full product. The transition matrix reads only `η`, and
the defect `e` has mean zero for every `η` (`expect_e_mix`): this is where `c_{uv}` is used.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

/-! ## Resampling -/

section Resample

variable (P : FinProd) (c : P.ι → Bool) (g : Bool)

/-- Coordinates of color `g` from `ω`, the others from `η`. -/
def mixAt (ω η : P.Outcome) : P.Outcome := fun i => if c i = g then ω i else η i

variable {P c g}

lemma mixAt_eq {i : P.ι} (h : c i = g) (ω η : P.Outcome) : mixAt P c g ω η i = ω i := if_pos h

lemma mixAt_ne {i : P.ι} (h : c i ≠ g) (ω η : P.Outcome) : mixAt P c g ω η i = η i := if_neg h

lemma expect_resample (F : P.Outcome → ℝ) :
    P.expect (fun η => P.expect (fun ω => F (mixAt P c g ω η))) = P.expect F := by
  -- the exchange of the coordinates of color `g` preserves the product weight
  let ex : P.Outcome × P.Outcome → P.Outcome × P.Outcome := fun q =>
    (mixAt P c g q.2 q.1, mixAt P c g q.1 q.2)
  have hex : Function.Involutive ex := fun q => by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [ex, mixAt] <;> split_ifs <;> rfl
  have hw : ∀ q : P.Outcome × P.Outcome,
      P.weight (ex q).1 * P.weight (ex q).2 = P.weight q.1 * P.weight q.2 := fun q => by
    unfold FinProd.weight
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [ex, mixAt]; split_ifs <;> ring
  unfold FinProd.expect
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type' fun η ω => P.weight η * (P.weight ω * F (mixAt P c g ω η)),
    ← hex.bijective.sum_comp]
  have h1 : ∀ q : P.Outcome × P.Outcome,
      P.weight (ex q).1 * (P.weight (ex q).2 * F (mixAt P c g (ex q).2 (ex q).1)) =
      P.weight q.1 * F q.1 * P.weight q.2 := fun q => by
    have h2 : mixAt P c g (ex q).2 (ex q).1 = q.1 := congrArg Prod.fst (hex q)
    rw [h2, ← mul_assoc, hw]; ring
  simp only [h1]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  change ∑ η, P.weight ω * F ω * P.weight η = _
  rw [← mul_sum, P.sum_weight, mul_one]

lemma prob_le_of_resample {A : P.Outcome → Prop} {δ : ℝ}
    (h : ∀ η, P.prob (fun ω => A (mixAt P c g ω η)) ≤ δ) : P.prob A ≤ δ := by
  classical
  rw [P.prob_eq_expect, ← expect_resample (c := c) (g := g), ← P.expect_const δ]
  refine expect_mono P fun η => ?_
  have := h η
  rwa [P.prob_eq_expect] at this

end Resample

namespace ChoiceSys

variable {n : ℕ} {α Λ : Type} [Fintype α] [DecidableEq α] {S : ChoiceSys n α Λ} {a A C : ℝ}

/-! ## What is read -/

/-- The transition matrix reads only variables of the other color. -/
lemma T_congr (hS : S.Hyp a A C) {g : Bool} {ω η : S.Pr.Outcome}
    (h : ∀ i, S.c i ≠ g → ω i = η i) : S.T g ω = S.T g η := by
  classical
  have hel : ∀ v u, Adm S.ix S.lab S.c g v u → S.el u ω = S.el u η := fun v u hu =>
    hS.data.el_dep u ω η fun i hi => by rw [Set.mem_singleton_iff.1 hi]; exact h _ hu.1
  have hB : S.B g ω = S.B g η := funext fun v => sum_congr rfl fun u hu => by
    rw [hel v u (mem_filter.1 hu).2]
  funext v u
  unfold T den
  rw [hB]
  split_ifs with hu
  · rw [hel v u hu]
  · rfl

section

variable (hS : S.Hyp a A C)

include hS

lemma el_congr {ω η : S.Pr.Outcome} {u : α} (h : ω (S.ix u) = η (S.ix u)) : S.el u ω = S.el u η :=
  hS.data.el_dep u ω η fun i hi => by rw [Set.mem_singleton_iff.1 hi]; exact h

lemma B_dep (g : Bool) (v : α) :
    S.Pr.DependsOn (fun ω => S.B g ω v) (rd S.E S.ix 1 v) := fun ω η h => by
  classical
  refine sum_congr rfl fun u _ => ?_
  by_cases hY : S.Y s(v, u) = 0
  · rw [hY, zero_mul, zero_mul]
  · rw [el_congr hS (h _ (mem_coe.2 (ix_nbr_mem_rd S.ix (cd_mem_of_ne hS.data hY))))]

lemma gap_dep (g : Bool) (v : α) :
    S.Pr.DependsOn (fun ω => S.gap g ω v) (rd S.E S.ix 1 v) := fun ω η h => by
  classical
  refine sum_congr rfl fun u _ => ?_
  by_cases hY : S.Y s(v, u) = 0
  · rw [hY, zero_mul, zero_mul]
  · rw [el_congr hS (h _ (mem_coe.2 (ix_nbr_mem_rd S.ix (cd_mem_of_ne hS.data hY))))]

lemma e_dep (g : Bool) (v : α) :
    S.Pr.DependsOn (fun ω => S.e g ω v) (rd S.E S.ix 1 v) := fun ω η h => by
  simp only [e]
  have h1 := gap_dep hS g v ω η h
  simp only at h1
  rw [h1, el_congr hS (h _ (mem_coe.2 (ix_mem_rd S.E S.ix 1 v)))]

lemma T_dep (g : Bool) (v u : α) :
    S.Pr.DependsOn (fun ω => S.T g ω v u) (rd S.E S.ix 1 v) := fun ω η h => by
  simp only [T, den]
  have h1 := B_dep hS g v ω η h
  simp only at h1
  rw [h1]
  by_cases hY : S.Y s(v, u) = 0
  · rw [hY]; simp
  · rw [el_congr hS (h _ (mem_coe.2 (ix_nbr_mem_rd S.ix (cd_mem_of_ne hS.data hY))))]

/-- `(e T^j)_z` reads the variables of a ball of radius `j + 1`. -/
lemma x_dep (g : Bool) (j : ℕ) (z : α) :
    S.Pr.DependsOn (fun ω => S.x g ω j z) (rd S.E S.ix (j + 1) z) := by
  induction j generalizing z with
  | zero =>
    intro ω η h
    simp only [x_zero]
    exact e_dep hS g z ω η h
  | succ j ih =>
    intro ω η h
    simp only [x_succ]
    refine sum_congr rfl fun v _ => ?_
    by_cases hY : s(z, v) ∈ S.E
    · have h1 : S.x g ω j v = S.x g η j v := ih v ω η fun i hi =>
        h i (mem_coe.2 (rd_step S.ix hY (mem_coe.1 hi)))
      have h2 : S.T g ω v z = S.T g η v z := T_dep hS g v z ω η fun i hi =>
        h i (mem_coe.2 (rd_mono S.E S.ix (by omega : 2 ≤ j + 1 + 1) z
          (rd_step S.ix hY (mem_coe.1 hi))))
      rw [h1, h2]
    · have h1 : ∀ ω, S.T g ω v z = 0 := fun ω => by
        have h2 : S.Y s(v, z) = 0 := hS.data.weight.off _ (by rwa [Sym2.eq_swap])
        unfold T; rw [h2]; simp
      rw [h1, h1, mul_zero, mul_zero]

/-! ## The defect is centered, conditionally -/

/-- For every choice `η` of the variables outside the color `g`, the defect has mean zero. -/
lemma expect_e_mix (g : Bool) (η : S.Pr.Outcome) (v : α) :
    S.Pr.expect (fun ω => S.e g (mixAt S.Pr S.c g ω η) v) = 0 := by
  classical
  have h1 : ∀ ω, S.e g (mixAt S.Pr S.c g ω η) v =
      ∑ u ∈ univ.filter (fun u => S.c (S.ix u) = g), sgn (S.pos v) * S.Y s(v, u) *
        (S.el v (mixAt S.Pr S.c g ω η) - S.el v (mixAt S.Pr S.c g ω η) * S.el u ω / S.cc s(v, u)) := by
    intro ω
    unfold e gap
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have h2 : S.el u (mixAt S.Pr S.c g ω η) = S.el u ω :=
      el_congr hS (mixAt_eq (mem_filter.1 hu).2 ω η)
    rw [h2]; ring
  simp only [h1]
  rw [expect_sum]
  refine sum_eq_zero fun u hu => ?_
  rw [expect_smul]
  by_cases hY : S.Y s(v, u) = 0
  · rw [hY]; ring
  · have hcu := (mem_filter.1 hu).2
    obtain ⟨hc, hc1⟩ := hS.data.cc_eq v u hY
    have hc0 : S.cc s(v, u) ≠ 0 := by linarith [hc1] |> fun h : (0 : ℝ) < S.cc s(v, u) => h.ne'
    have hdiv : ∀ F : S.Pr.Outcome → ℝ, S.Pr.expect (fun ω => F ω / S.cc s(v, u)) =
        S.Pr.expect F / S.cc s(v, u) := fun F => by
      rw [div_eq_inv_mul, ← expect_smul]
      exact S.Pr.expect_congr fun ω => by rw [div_eq_inv_mul]
    have h3 : S.Pr.expect (fun ω => S.el v (mixAt S.Pr S.c g ω η) -
        S.el v (mixAt S.Pr S.c g ω η) * S.el u ω / S.cc s(v, u)) = 0 := by
      rw [expect_sub, hdiv]
      by_cases hcv : S.c (S.ix v) = g
      · -- both variables are resampled: this is the definition of `c_{vu}`
        have h4 : ∀ ω, S.el v (mixAt S.Pr S.c g ω η) = S.el v ω := fun ω =>
          el_congr hS (mixAt_eq hcv ω η)
        simp only [h4]
        rw [hS.data.el_mean, ← hc, div_self hc0, sub_self]
      · -- the variable of `v` is fixed, and `c_{vu} = 1`
        have h4 : ∀ ω, S.el v (mixAt S.Pr S.c g ω η) = S.el v η := fun ω =>
          el_congr hS (mixAt_ne hcv ω η)
        have h5 : S.cc s(v, u) = 1 := cd_cc_eq_one hS.data fun h => hcv (by rw [h, hcu])
        simp only [h4]
        rw [S.Pr.expect_const, expect_smul, hS.data.el_mean, h5, mul_one, div_one, sub_self]
    rw [h3, mul_zero]

/-- Polynomial bound for the defect. -/
lemma abs_e_le (hn : 1 ≤ n) (hC : 1 ≤ C) (hA : 0 ≤ A) (g : Bool) (ω : S.Pr.Outcome) (v : α) :
    |S.e g ω v| ≤ 2 * C ^ 3 * (n : ℝ) ^ (2 * A) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set M := C * (n : ℝ) ^ A with hM
  have hM1 : 1 ≤ M := by have := Real.one_le_rpow hn1 hA; rw [hM]; nlinarith
  have hel : ∀ u, S.el u ω ≤ M := fun u => cd_el_le hS.data hn u ω
  have hgap : |S.gap g ω v| ≤ 2 * M * C := by
    calc |S.gap g ω v| ≤ ∑ u ∈ univ.filter (fun u => S.c (S.ix u) = g),
          |S.Y s(v, u) * (1 - S.el u ω / S.cc s(v, u))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ univ.filter (fun u => S.c (S.ix u) = g), S.Y s(v, u) * (2 * M) :=
          sum_le_sum fun u _ => by
            have h0 := hS.data.el_nonneg u ω
            have hc := cd_cc_one_le hS.data s(v, u)
            have h1 : S.el u ω / S.cc s(v, u) ≤ S.el u ω := div_le_self h0 hc
            have h2 : 0 ≤ S.el u ω / S.cc s(v, u) := div_nonneg h0 (by linarith)
            rw [abs_mul, abs_of_nonneg (hS.data.weight.nonneg _)]
            refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (hS.data.weight.nonneg _)
            · linarith [hel u]
            · linarith
      _ ≤ ∑ u, S.Y s(v, u) * (2 * M) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun u _ _ => mul_nonneg (hS.data.weight.nonneg _) (by linarith)
      _ = wdeg S.Y v * (2 * M) := by rw [← sum_mul]; rfl
      _ ≤ C * (2 * M) := mul_le_mul_of_nonneg_right (cd_deg_le hS.data v) (by linarith)
      _ = _ := by ring
  have hs : |sgn (S.pos v)| = 1 := by
    rcases sgn_eq (S.pos v) with h | h <;> rw [h] <;> norm_num
  unfold e
  rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (hS.data.el_nonneg v ω)]
  calc S.el v ω * |S.gap g ω v| ≤ M * (2 * M * C) :=
        mul_le_mul (hel v) hgap (abs_nonneg _) (by linarith)
    _ = 2 * C ^ 3 * ((n : ℝ) ^ A * (n : ℝ) ^ A) := by rw [hM]; ring
    _ = _ := by rw [← Real.rpow_add hn0]; congr 2; ring

/-! ## The bound -/

/-- Exponent `κ = 2A + 2C + 1` of all the polynomial bounds; it does not depend on the number of
steps. -/
theorem prob_x_le (hn : 8 ≤ n) (ha : 0 < a) (hC : 1 ≤ C) (hA : 0 ≤ A) (hn2 : 4 * C ^ 3 ≤ (n : ℝ))
    {p : ℝ} (hp : 0 < p) {J : ℕ}
    (hJ : J = ⌊2 * ((5 * (2 * A + 2 * C + 1) + 2 * p + 5) + 1) / a⌋₊ + 1)
    (hnJ : (8 * J * (4 * C)) ^ ((J : ℝ) / 2) ≤ (n : ℝ)) (g : Bool) (z : α) :
    S.Pr.prob (fun ω => (n : ℝ) ^ (-p) < |S.x g ω J z|) ≤ 2 * Real.exp (-(n : ℝ) ^ 2) := by
  classical
  have hn1N : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1N
  have hn0 : (0 : ℝ) < n := by linarith
  set κ : ℝ := 2 * A + 2 * C + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  have hle : ∀ q : ℝ, q ≤ κ → (n : ℝ) ^ q ≤ (n : ℝ) ^ κ := fun q hq =>
    Real.rpow_le_rpow_of_exponent_le hn1 hq
  have hC2 : 4 * C ^ 2 ≤ (n : ℝ) := by nlinarith [sq_nonneg C]
  refine prob_le_of_resample (c := S.c) (g := g) fun η => ?_
  have hK : ∀ ω, S.K g (mixAt S.Pr S.c g ω η) = S.K g η := fun ω => by
    unfold K; rw [T_congr hS fun i hi => mixAt_ne hi ω η]
  have hx : ∀ ω, S.x g (mixAt S.Pr S.c g ω η) J z =
      ∑ v, S.K g η J v z * S.e g (mixAt S.Pr S.c g ω η) v := fun ω => by
    unfold x; rw [hK]; exact sum_congr rfl fun v _ => mul_comm _ _
  simp only [hx]
  have hdegE := hS.data.degree
  have hΔ : (0 : ℝ) ≤ (n : ℝ) ^ C := by positivity
  have hpw := pow_succ_le (by omega : 2 ≤ n) (by linarith : (0 : ℝ) ≤ C) 1
  rw [Nat.cast_one, mul_one] at hpw
  refine mean_explicit hn hκ0 hp S.Pr (fun v ω => S.e g (mixAt S.Pr S.c g ω η) v)
    (fun v => rd S.E S.ix 1 v) (fun v => S.K g η J v z) (fun v ω => ?_) (fun v ω ω' h => ?_)
    (fun v => ?_) (fun i => ?_) ?_ ?_ (fun v => ?_)
  · refine (abs_e_le hS hn1N hC hA g _ v).trans ?_
    calc 2 * C ^ 3 * (n : ℝ) ^ (2 * A) ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 * A) := by
          rw [Real.rpow_one]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ C ^ 3 := by positivity
          linarith
      _ = (n : ℝ) ^ (1 + 2 * A) := by rw [← Real.rpow_add hn0]
      _ ≤ _ := hle _ (by rw [hκ]; linarith)
  · refine e_dep hS g v _ _ fun i hi => ?_
    unfold mixAt; rw [h i hi]
  · exact ((card_rd_le hΔ hdegE S.ix 1 v).trans hpw).trans (hle _ (by rw [hκ]; linarith))
  · refine (card_rd_mult_le hΔ hdegE S.ix hS.data.var_card 1 i).trans
      ((mul_le_mul_of_nonneg_left hpw hΔ).trans ?_)
    rw [← Real.rpow_add hn0]; exact hle _ (by rw [hκ]; linarith)
  · have : (univ.filter fun v => S.Pr.expect (fun ω => S.e g (mixAt S.Pr S.c g ω η) v) ≠ 0) = ∅ :=
      filter_eq_empty_iff.2 fun v _ => not_not.2 (expect_e_mix hS g η v)
    rw [this]; simp; positivity
  · have h1 : ∑ v, |S.K g η J v z| = ∑ v, S.K g η J v z :=
      sum_congr rfl fun v _ => abs_of_nonneg (K_nonneg hS hn1N g η J v z)
    rw [h1, hJ]
    refine (sum_K_le hS hn1N hC hA g η _ z).trans ?_
    calc (n : ℝ) ^ C * (4 * C ^ 2 * (n : ℝ) ^ (2 * A))
        ≤ (n : ℝ) ^ C * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 * A)) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC2 (by positivity)) hΔ
      _ = (n : ℝ) ^ (C + (1 + 2 * A)) := by rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      _ ≤ _ := hle _ (by rw [hκ]; linarith)
  · rw [abs_of_nonneg (K_nonneg hS hn1N g η J v z)]
    refine (K_le hS hn1N hC ha (L := 5 * κ + 2 * p + 5) (by positivity) hJ hnJ g η v z).trans_eq ?_
    congr 1; ring

end

end ChoiceSys

end Combined.Proofs
