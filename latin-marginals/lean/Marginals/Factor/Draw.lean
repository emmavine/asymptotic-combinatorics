module

public import Marginals.Factor.Signs

@[expose] public section

/-! # The law on the free perfect matchings -/

namespace Marginals.Factor
open Finset Marginals.Full

variable {h : ℕ}

/-! ## Rows and columns of a bipartition -/

/-- Signed differences between twins, except at the index `i`. -/
def dd (z : Vtx h → ℝ) (i j : Fin h) : ℝ := if j = i then 0 else z (j, true) - z (j, false)

/-- Signed differences between twins. -/
def dt (z : Vtx h → ℝ) (j : Fin h) : ℝ := z (j, true) - z (j, false)

/-- The cross matrix of the bipartition `ε`: twice the aimed probability, once for twins. -/
def xi (z : Vtx h → Vtx h → ℝ) (ε : Fin h → Bool) (i j : Fin h) : ℝ := (if i = j then 1 else 2) * z (i, ε i) (j, !ε j)

theorem sum_vtx (z : Vtx h → ℝ) : ∑ u, z u = ∑ j, (z (j, true) + z (j, false)) := by
  rw [Fintype.sum_prod_type]; exact sum_congr rfl fun j _ => Fintype.sum_bool _

theorem row_term (z : Vtx h → ℝ) (ε : Fin h → Bool) (i j : Fin h) (h0 : z (i, ε i) = 0) :
    (if i = j then 1 else 2) * z (j, !ε j) = z (j, true) + z (j, false) + sgn (ε j) * dd z i j := by
  by_cases hij : i = j
  · subst hij
    cases hε : ε i <;> rw [hε] at h0 <;> simp [dd, h0]
  · have hji : j ≠ i := fun e => hij e.symm
    cases hε : ε j <;> simp [dd, hij, hji, sgn] <;> ring

theorem col_term (z : Vtx h → ℝ) (ε : Fin h → Bool) (i j : Fin h) (h0 : z (j, !ε j) = 0) :
    (if i = j then 1 else 2) * z (i, ε i) = z (i, true) + z (i, false) - sgn (ε i) * dd z j i := by
  by_cases hij : i = j
  · subst hij
    cases hε : ε i <;> rw [hε] at h0 <;> simp at h0 <;> simp [dd, h0]
  · cases hε : ε i <;> simp [dd, hij, sgn] <;> ring

theorem xi_row {z : Vtx h → Vtx h → ℝ} (h0 : ∀ x, z x x = 0) (ε : Fin h → Bool) (i : Fin h) :
    ∑ j, xi z ε i j = ∑ u, z (i, ε i) u + signSum ε (dd (z (i, ε i)) i) := by
  rw [sum_vtx, signSum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => row_term _ ε i j (h0 _)

theorem xi_col {z : Vtx h → Vtx h → ℝ} (h0 : ∀ x, z x x = 0) (hs : ∀ x u, z x u = z u x) (ε : Fin h → Bool) (j : Fin h) :
    ∑ i, xi z ε i j = ∑ u, z (j, !ε j) u - signSum ε (dd (z (j, !ε j)) j) := by
  rw [sum_vtx, signSum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [xi, hs]
  exact col_term _ ε i j (h0 _)

theorem half_col (g : Vtx h → ℝ) (ε : Fin h → Bool) : ∑ j, g (j, !ε j) = (∑ u, g u + signSum ε (dt g)) / 2 := by
  rw [sum_vtx, signSum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  cases hε : ε j <;> simp [dt, sgn] <;> ring

theorem half_row (g : Vtx h → ℝ) (ε : Fin h → Bool) : ∑ j, g (j, ε j) = (∑ u, g u - signSum ε (dt g)) / 2 := by
  rw [sum_vtx, signSum, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  cases hε : ε j <;> simp [dt, sgn] <;> ring

/-! ## Good sign vectors -/

/-- Aimed probability that the edge `x u` is used at time `k`. -/
noncomputable def use (S : Setup) (Y : Vtx h → Vtx h → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) (x u : Vtx h) : ℝ :=
  Y x u k * dens Y S.tgt S.m σ k x u

/-- Indicator of the common free neighbours. -/
def common (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) (x x' u : Vtx h) : ℝ := if Free σ k x u ∧ Free σ k x' u then 1 else 0

structure GoodSign (S : Setup) (Y : Vtx h → Vtx h → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) (ε : Fin h → Bool) : Prop where
  line : ∀ x : Vtx h, |signSum ε (dd (use S Y σ k x) x.1)| ≤ S.P.θ
  com : ∀ x x' : Vtx h, |signSum ε (dt (common σ k x x'))| ≤ S.γ ^ 2 * h / 4

section
variable {S : Setup} {a₀ ω₀ : ℝ} {Y : Vtx h → Vtx h → ℕ → ℝ} {σ : ℕ → Equiv.Perm (Vtx h)} {k : ℕ}

theorem gamma_le_one (H : S.Valid h a₀ ω₀) : S.γ ≤ 1 := by
  have h1 := H.beta_eq
  have h2 := H.gamma_le
  have h3 : (S.q : ℝ) ≤ 2 * h - 1 := by
    have := H.total
    have h4 : S.q + 1 ≤ 2 * h := by omega
    have : ((S.q + 1 : ℕ) : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at this; linarith
  have h4 : (1 : ℝ) ≤ h := by exact_mod_cast H.h_pos
  by_contra hc
  push Not at hc
  have h5 : (h : ℝ) * S.γ ≤ h * S.β := by gcongr
  nlinarith

theorem theta_small (H : S.Valid h a₀ ω₀) : S.P.θ ≤ S.γ ^ 2 / 100 := by
  have hs := H.pars.s_pos
  have hθ := H.pars.theta_pos
  have hd : 0 < S.P.ε * S.P.s ^ 2 := mul_pos H.pars.eps_pos (pow_pos hs 2)
  have h1 := H.pars.phi_ge.trans H.pars.phi_le_s
  rw [div_le_iff₀ hd] at h1
  have h2 : 0 < 54 / (S.P.ε * S.P.s ^ 2) := div_pos (by norm_num) hd
  have h3 : 1 ≤ Real.exp S.P.K := Real.one_le_exp (by linarith [H.pars.K_ge])
  have hs2 := s_le_half H.pars
  have h4 : S.P.ε * S.P.s ^ 2 ≤ 1 := by
    have : S.P.s ^ 2 ≤ 1 := by nlinarith
    have := H.pars.eps_le; have := H.pars.eps_pos
    nlinarith
  have h5 : S.P.θ ≤ S.P.s ^ 2 / 100 := by
    have h6 : S.P.θ ≤ S.P.θ * Real.exp S.P.K := le_mul_of_one_le_right hθ.le h3
    have h7 : S.P.s ^ 2 / 100 * (S.P.ε * S.P.s ^ 2) ≤ S.P.s ^ 2 / 100 * 1 := by gcongr
    linarith
  have h6 : S.P.s ^ 2 ≤ S.γ ^ 2 := pow_le_pow_left₀ hs.le H.s_le 2
  linarith

theorem use_self (H : S.Valid h a₀ ω₀) (x : Vtx h) : use S Y σ k x x = 0 := by simp [use, dens_self]

theorem use_symm (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hσ : Compatible σ k) (x u : Vtx h) :
    use S Y σ k x u = use S Y σ k u x := by unfold use; rw [hY.symm, dens_symm H hY hσ]

theorem use_row (H : S.Valid h a₀ ω₀) (hk : k < S.m) (hg : Good S Y σ k) (x : Vtx h) :
    |∑ u, use S Y σ k x u - 1| ≤ S.P.env (2 * h) k := hg.row x k hk

/-- Two vertices, equal or not, have many common free neighbours. -/
theorem common_ge (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hk : k < S.m) (hg : Good S Y σ k)
    (x x' : Vtx h) : S.γ ^ 2 * h / 2 ≤ ∑ u, common σ k x x' u := by
  have hγ := H.gamma_pos
  have hγ1 := gamma_le_one H
  have hh : (0 : ℝ) < h := by exact_mod_cast H.h_pos
  rcases eq_or_ne x x' with rfl | hx
  · have h1 : ∑ u, common σ k x x u = ((2 * h - 1 - k : ℕ) : ℝ) := by
      rw [← card_free hg.compatible x, card_filter]; push_cast
      exact sum_congr rfl fun u _ => by simp [common]
    have h2 : S.q ≤ 2 * h - 1 - k := by have := H.total; omega
    have h3 : (S.q : ℝ) ≤ ((2 * h - 1 - k : ℕ) : ℝ) := by exact_mod_cast h2
    have h4 := H.beta_eq
    have h5 : (h : ℝ) * S.γ ≤ h * S.β := by gcongr; exact H.gamma_le
    have h6 : (1 : ℝ) ≤ h := by exact_mod_cast H.h_pos
    have h7 : S.γ ^ 2 ≤ S.γ := by nlinarith
    have h8 : 0 ≤ ((h : ℝ) - 1) * S.γ := by nlinarith
    rw [h1]
    nlinarith
  · have h1 : ∑ b, coDeg Y S.tgt S.m σ k b x x' ≤ 1 / S.γ ^ 2 * ∑ u, common σ k x x' u := by
      have e : ∑ b, coDeg Y S.tgt S.m σ k b x x' = ∑ u, dens Y S.tgt S.m σ k x u * dens Y S.tgt S.m σ k x' u := by
        simp only [coDeg]
        exact sum_fiberwise _ _ _
      rw [e, mul_sum]
      refine sum_le_sum fun u _ => ?_
      by_cases hf : Free σ k x u ∧ Free σ k x' u
      · rw [common, if_pos hf, mul_one]
        calc _ ≤ 1 / S.γ * (1 / S.γ) := mul_le_mul (dens_le_gamma H hY x u) (dens_le_gamma H hY x' u)
              (dens_nonneg H hY x' u) (by positivity)
          _ = _ := by ring
      · rw [common, if_neg hf, mul_zero]
        rcases not_and_or.1 hf with hf | hf <;> simp [dens, hf]
    have h2 : (h : ℝ) / 2 ≤ ∑ b, coDeg Y S.tgt S.m σ k b x x' := by
      rw [Fintype.sum_bool]
      linarith [hg.codeg true x x' hx, hg.codeg false x x' hx]
    calc S.γ ^ 2 * h / 2 = S.γ ^ 2 * (h / 2) := by ring
      _ ≤ S.γ ^ 2 * (1 / S.γ ^ 2 * ∑ u, common σ k x x' u) := by gcongr; exact h2.trans h1
      _ = _ := by field_simp

/-- The proportion of bad sign vectors is tiny. -/
theorem card_bad (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hk : k < S.m) (hg : Good S Y σ k) :
    ∃ B : Finset (Fin h → Bool), (∀ ε, ε ∉ B → GoodSign S Y σ k ε) ∧
      (B.card : ℝ) ≤ 4 * ((2 * h : ℕ) : ℝ) ^ 2 * Real.exp (-(S.P.L * S.P.θ / 2)) * 2 ^ h := by
  classical
  have hs := H.pars.s_pos
  have hs1 := s_le_half H.pars
  have hL := H.pars.L_pos
  have hω := H.pars.omega_nonneg
  have hθ := H.pars.theta_pos
  have hn := H.n_pos
  have hh : (0 : ℝ) < h := by exact_mod_cast H.h_pos
  have hE : S.P.env (2 * h) k ≤ 1 / 2 := env_le_half H.pars (by have := H.m_lt; omega)
  set X : ℝ := 2 * 2 ^ h * Real.exp (-(S.P.L * S.P.θ / 2)) with hX
  -- the linear statistics
  have b1 : ∀ x : Vtx h, ((univ.filter fun ε : Fin h → Bool => S.P.θ < |signSum ε (dd (use S Y σ k x) x.1)|).card : ℝ) ≤ X := by
    intro x
    have hu0 : ∀ u, 0 ≤ use S Y σ k x u := use_nonneg H hY hk x
    have huω : ∀ u, use S Y σ k x u ≤ S.P.ω / S.P.s := use_le H hY hk x
    have hsum : ∑ u, use S Y σ k x u ≤ 3 / 2 := by linarith [(abs_le.1 (use_row H hk hg x)).2]
    have hV : ∑ j, dd (use S Y σ k x) x.1 j ^ 2 ≤ S.P.ω / S.P.s * (3 / 2) := by
      calc _ ≤ ∑ j, S.P.ω / S.P.s * (use S Y σ k x (j, true) + use S Y σ k x (j, false)) := by
            refine sum_le_sum fun j _ => ?_
            have p1 := hu0 (j, true); have p2 := hu0 (j, false); have p3 := huω (j, true); have p4 := huω (j, false)
            have p5 : 0 ≤ S.P.ω / S.P.s := by positivity
            unfold dd; split_ifs
            · rw [zero_pow two_ne_zero]; positivity
            · rcases le_total (use S Y σ k x (j, false)) (use S Y σ k x (j, true)) with hle | hle <;> nlinarith
        _ = S.P.ω / S.P.s * ∑ u, use S Y σ k x u := by rw [sum_vtx, mul_sum]
        _ ≤ _ := by gcongr
    refine (card_large_signSum _ hL.le hV).trans ?_
    rw [hX]; gcongr
    have h1 := H.pars.omega_le
    have h2 : S.P.L ^ 2 * (S.P.ω / S.P.s * (3 / 2)) / 2 ≤ S.P.L * S.P.θ / 2 := by
      have e : S.P.L ^ 2 * (S.P.ω / S.P.s * (3 / 2)) / 2 = S.P.L * (3 / 4 * (S.P.L * S.P.ω) / S.P.s) := by ring
      have h5 : 3 / 4 * (S.P.L * S.P.ω) / S.P.s ≤ S.P.θ / 2 := by
        rw [div_le_iff₀ hs]
        have h3 : S.P.s ^ 3 ≤ S.P.s := by nlinarith [pow_pos hs 2]
        have h4 : S.P.θ * S.P.s ^ 3 ≤ S.P.θ * S.P.s := by gcongr
        nlinarith
      rw [e, mul_div_assoc S.P.L]
      exact mul_le_mul_of_nonneg_left h5 hL.le
    linarith
  -- the common neighbours
  have b2 : ∀ x x' : Vtx h,
      ((univ.filter fun ε : Fin h → Bool => S.γ ^ 2 * h / 4 < |signSum ε (dt (common σ k x x'))|).card : ℝ) ≤ X := by
    intro x x'
    have hV : ∑ j, dt (common σ k x x') j ^ 2 ≤ h := by
      calc _ ≤ ∑ _j : Fin h, (1 : ℝ) := by
            refine sum_le_sum fun j _ => ?_
            unfold dt common; split_ifs <;> norm_num
        _ = h := by simp
    refine (card_large_signSum _ (t := S.P.L / h) (by positivity) hV).trans ?_
    rw [hX]; gcongr
    have h1 := H.pars.L_le
    have h2 := theta_small H
    have h3 : S.P.s ^ 2 ≤ S.γ ^ 2 := pow_le_pow_left₀ hs.le H.s_le 2
    have h4 : S.P.L / h ≤ S.γ ^ 2 / 6 := by
      rw [div_le_iff₀ hh]; push_cast at h1; nlinarith
    have e : -(S.P.L / h * (S.γ ^ 2 * h / 4)) + (S.P.L / h) ^ 2 * h / 2 = S.P.L * (-(S.γ ^ 2 / 4) + S.P.L / h / 2) := by
      field_simp
    have e2 : -(S.P.L * S.P.θ / 2) = S.P.L * -(S.P.θ / 2) := by ring
    rw [e, e2]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    linarith [sq_nonneg S.γ]
  refine ⟨(univ.biUnion fun x : Vtx h => univ.filter fun ε => S.P.θ < |signSum ε (dd (use S Y σ k x) x.1)|) ∪
    (univ.biUnion fun x : Vtx h => univ.biUnion fun x' : Vtx h =>
      univ.filter fun ε => S.γ ^ 2 * h / 4 < |signSum ε (dt (common σ k x x'))|), fun ε hε => ?_, ?_⟩
  · simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and, not_or, not_exists, not_lt] at hε
    exact ⟨hε.1, hε.2⟩
  · have hX0 : 0 ≤ X := by positivity
    have c1 : ((univ.biUnion fun x : Vtx h =>
        univ.filter fun ε : Fin h → Bool => S.P.θ < |signSum ε (dd (use S Y σ k x) x.1)|).card : ℝ) ≤ (2 * h : ℕ) * X := by
      calc _ ≤ ∑ x : Vtx h, ((univ.filter fun ε : Fin h → Bool => S.P.θ < |signSum ε (dd (use S Y σ k x) x.1)|).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _x : Vtx h, X := sum_le_sum fun x _ => b1 x
        _ = _ := by simp [mul_comm]
    have c2 : ((univ.biUnion fun x : Vtx h => univ.biUnion fun x' : Vtx h =>
        univ.filter fun ε : Fin h → Bool => S.γ ^ 2 * h / 4 < |signSum ε (dt (common σ k x x'))|).card : ℝ) ≤
        (2 * h : ℕ) * ((2 * h : ℕ) * X) := by
      calc _ ≤ ∑ x : Vtx h, ((univ.biUnion fun x' : Vtx h =>
              univ.filter fun ε : Fin h → Bool => S.γ ^ 2 * h / 4 < |signSum ε (dt (common σ k x x'))|).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _x : Vtx h, (2 * h : ℕ) * X := by
            refine sum_le_sum fun x _ => ?_
            calc _ ≤ ∑ x' : Vtx h, ((univ.filter fun ε : Fin h → Bool =>
                    S.γ ^ 2 * h / 4 < |signSum ε (dt (common σ k x x'))|).card : ℝ) := by exact_mod_cast card_biUnion_le
              _ ≤ ∑ _x' : Vtx h, X := sum_le_sum fun x' _ => b2 x x'
              _ = _ := by simp [mul_comm]
        _ = _ := by simp [mul_comm]
    have c3 : (1 : ℝ) ≤ (2 * h : ℕ) := by exact_mod_cast (by have := H.h_pos; omega : 1 ≤ 2 * h)
    calc _ ≤ ((2 * h : ℕ) : ℝ) * X + (2 * h : ℕ) * ((2 * h : ℕ) * X) :=
          (by exact_mod_cast card_union_le _ _ : _ ≤ _).trans (add_le_add c1 c2)
      _ ≤ (2 * h : ℕ) * ((2 * h : ℕ) * X) + (2 * h : ℕ) * ((2 * h : ℕ) * X) := by
          gcongr; exact le_mul_of_one_le_left hX0 c3
      _ = _ := by rw [hX]; ring

/-- Size of the correction for one bipartition. -/
noncomputable def fsize (S : Setup) (h k : ℕ) : ℝ := 2304 / S.γ ^ 4 * S.P.env (2 * h) k / (2 * h : ℕ)

theorem theta_le_env (H : S.Valid h a₀ ω₀) (k : ℕ) : S.P.θ ≤ S.P.env (2 * h) k := by
  have hθ := H.pars.theta_pos
  have hd : 0 < S.P.ε * S.P.s ^ 2 := mul_pos H.pars.eps_pos (pow_pos H.pars.s_pos 2)
  have h2 : 0 < 54 / (S.P.ε * S.P.s ^ 2) := div_pos (by norm_num) hd
  have h3 : 0 ≤ S.P.K / (2 * h : ℕ) := div_nonneg (by linarith [H.pars.K_ge]) (Nat.cast_nonneg _)
  exact le_mul_of_one_le_right hθ.le (one_le_pow₀ (by linarith))

theorem fsize_add_le (H : S.Valid h a₀ ω₀) (k : ℕ) :
    fsize S h k + S.P.env (2 * h) k / (2 * h : ℕ) ≤ S.P.corr (2 * h) k / (2 * h : ℕ) := by
  have hE := env_nonneg H.pars k
  have h1 := mul_le_mul_of_nonneg_right H.corr_ge hE
  have e1 : fsize S h k + S.P.env (2 * h) k / (2 * h : ℕ) = (2304 / S.γ ^ 4 + 1) * S.P.env (2 * h) k / (2 * h : ℕ) := by
    unfold fsize; ring
  have e2 : S.P.corr (2 * h) k = 18 / (S.P.ε * S.P.s ^ 2) * S.P.env (2 * h) k := by unfold Pars.corr; ring
  rw [e1, e2]; gcongr

/-- The law for one good bipartition (correction, then Birkhoff). -/
theorem law_of_good (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hk : k < S.m) (hg : Good S Y σ k)
    {ε : Fin h → Bool} (hε : GoodSign S Y σ k ε) : ∃ (X : Fin h → Fin h → ℝ) (p : Equiv.Perm (Fin h) → ℝ),
      (∀ π, 0 ≤ p π) ∧ ∑ π, p π = 1 ∧ (∀ i j, ∑ π with π i = j, p π = X i j) ∧
      (∀ i j, |X i j - xi (use S Y σ k) ε i j| ≤ fsize S h k) ∧ ∀ i j, ¬ Free σ k (i, ε i) (j, !ε j) → X i j = 0 := by
  have hγ := H.gamma_pos
  have hh : (0 : ℝ) < h := by exact_mod_cast H.h_pos
  have hn := H.n_pos
  have hE := env_nonneg H.pars k
  have hθE := theta_le_env H k
  have hσ := hg.compatible
  have hself := use_self (Y := Y) (σ := σ) (k := k) H
  have hsymm := use_symm H hY hσ
  have ha := H.pars.a_pos
  -- hypotheses of the correction lemma
  have hrow : ∀ i i' : Fin h, S.γ ^ 2 / 8 * h ≤
      ((univ.filter fun j : Fin h => Free σ k (i, ε i) (j, !ε j) ∧ Free σ k (i', ε i') (j, !ε j)).card : ℝ) := by
    intro i i'
    have h1 := half_col (common σ k (i, ε i) (i', ε i')) ε
    have h2 := (abs_le.1 (hε.com (i, ε i) (i', ε i'))).1
    have h3 := common_ge H hY hk hg (i, ε i) (i', ε i')
    rw [card_filter]; push_cast
    calc S.γ ^ 2 / 8 * h ≤ (∑ u, common σ k (i, ε i) (i', ε i') u + signSum ε (dt (common σ k (i, ε i) (i', ε i')))) / 2 := by
          linarith
      _ = _ := h1.symm
      _ = _ := rfl
  have hcol : ∀ j : Fin h, S.γ ^ 2 / 8 * h ≤ ((univ.filter fun i : Fin h => Free σ k (i, ε i) (j, !ε j)).card : ℝ) := by
    intro j
    have h1 := half_row (common σ k (j, !ε j) (j, !ε j)) ε
    have h2 := (abs_le.1 (hε.com (j, !ε j) (j, !ε j))).2
    have h3 := common_ge H hY hk hg (j, !ε j) (j, !ε j)
    rw [card_filter]; push_cast
    calc S.γ ^ 2 / 8 * h ≤ (∑ u, common σ k (j, !ε j) (j, !ε j) u - signSum ε (dt (common σ k (j, !ε j) (j, !ε j)))) / 2 := by
          linarith
      _ = _ := h1.symm
      _ = _ := by
          refine sum_congr rfl fun i _ => ?_
          have : (Free σ k (j, !ε j) (i, ε i) ∧ Free σ k (j, !ε j) (i, ε i)) ↔ Free σ k (i, ε i) (j, !ε j) :=
            ⟨fun hf => free_symm hσ hf.1, fun hf => ⟨free_symm hσ hf, free_symm hσ hf⟩⟩
          simp only [common, this]
  obtain ⟨f, hf0, hfr, hfc, hfb⟩ := correction h (fun i j => Free σ k (i, ε i) (j, !ε j)) (S.γ ^ 2 / 8) (S.γ ^ 2 / 8)
    (S.P.env (2 * h) k + S.P.θ) (by positivity) (by positivity) hrow hcol
    (fun i => 1 - ∑ j, xi (use S Y σ k) ε i j) (fun j => 1 - ∑ i, xi (use S Y σ k) ε i j)
    (by simp only [sum_sub_distrib]; rw [sum_comm (f := fun i j => xi (use S Y σ k) ε i j)])
    (fun i => by
      have h1 := abs_le.1 (use_row H hk hg (i, ε i))
      have h2 := abs_le.1 (hε.line (i, ε i))
      rw [xi_row hself, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    (fun j => by
      have h1 := abs_le.1 (use_row H hk hg (j, !ε j))
      have h2 := abs_le.1 (hε.line (j, !ε j))
      rw [xi_col hself hsymm, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  have hfs : ∀ i j, |f i j| ≤ fsize S h k := by
    intro i j
    refine (hfb i j).trans ?_
    have e : fsize S h k = 9 * (S.P.env (2 * h) k + S.P.env (2 * h) k) / (S.γ ^ 2 / 8 * (S.γ ^ 2 / 8) * h) := by
      unfold fsize; push_cast; field_simp; ring
    rw [e]; gcongr
  have hxi0 : ∀ i j, ¬ Free σ k (i, ε i) (j, !ε j) → xi (use S Y σ k) ε i j = 0 := by
    intro i j hf; simp [xi, use, dens, hf]
  have hX0 : ∀ i j, 0 ≤ xi (use S Y σ k) ε i j + f i j := by
    intro i j
    by_cases hf : Free σ k (i, ε i) (j, !ε j)
    · have h1 : S.P.a / (2 * h : ℕ) ≤ use S Y σ k (i, ε i) (j, !ε j) := by
        calc S.P.a / (2 * h : ℕ) = S.P.a / (2 * h : ℕ) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul (hY.lower _ _ hf.1 k hk) (one_le_dens H hY hf) zero_le_one (weight_nonneg H hY hk _ _)
      have h2 : use S Y σ k (i, ε i) (j, !ε j) ≤ xi (use S Y σ k) ε i j := by
        have := use_nonneg H hY hk (σ := σ) (i, ε i) (j, !ε j)
        change 0 ≤ use S Y σ k (i, ε i) (j, !ε j) at this
        unfold xi; split_ifs <;> linarith
      have h3 := fsize_add_le H k
      have h4 : S.P.corr (2 * h) k / (2 * h : ℕ) ≤ S.P.a / (2 * h : ℕ) := by
        gcongr; exact (corr_le H.pars (by have := H.m_lt; omega)).trans H.pars.phi_le_a
      have h5 : 0 ≤ S.P.env (2 * h) k / (2 * h : ℕ) := by positivity
      have h6 := (abs_le.1 (hfs i j)).1
      linarith
    · rw [hxi0 i j hf, hf0 i j hf]; norm_num
  obtain ⟨p, hp0, hp1, hp⟩ := exists_law hX0
    (fun i => by rw [sum_add_distrib, hfr]; ring) (fun j => by rw [sum_add_distrib, hfc]; ring)
  exact ⟨_, p, hp0, hp1, hp, fun i j => by rw [add_sub_cancel_left]; exact hfs i j, fun i j hf => by
    rw [hxi0 i j hf, hf0 i j hf, add_zero]⟩

/-- Marginal of the perfect matching of a random permutation, for a fixed bipartition. -/
theorem marginal_matchPerm (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hg : Good S Y σ k)
    {ε : Fin h → Bool} {X : Fin h → Fin h → ℝ} {p : Equiv.Perm (Fin h) → ℝ} (hp : ∀ i j, ∑ π with π i = j, p π = X i j)
    {F : ℝ} (hF : 0 ≤ F) (hX : ∀ i j, |X i j - xi (use S Y σ k) ε i j| ≤ F) (x u : Vtx h) :
    |∑ π with matchPerm ε π x = u, p π - (if Sep ε x u then (if x.1 = u.1 then 1 else 2) * use S Y σ k x u else 0)| ≤ F := by
  obtain ⟨i, s⟩ := x
  obtain ⟨j, r⟩ := u
  by_cases hs : s = ε i
  · subst hs
    by_cases hr : r = ε j
    · -- same side
      have h1 : ¬ Sep ε (i, ε i) (j, r) := by simp [Sep, hr]
      rw [if_neg h1, sub_zero, sum_eq_zero, abs_zero]
      · exact hF
      · intro π hπ
        have := (mem_filter.1 hπ).2
        rw [matchPerm_row, Prod.mk.injEq] at this
        rw [← this.1] at hr
        rw [hr] at this; simp at this
    · have hr' : r = !ε j := by cases r <;> cases h' : ε j <;> simp_all
      subst hr'
      have h1 : Sep ε (i, ε i) (j, !ε j) := by simp [Sep]
      rw [if_pos h1]
      have h2 : ∑ π with matchPerm ε π (i, ε i) = (j, !ε j), p π = X i j := by
        rw [← hp i j]
        refine sum_congr (filter_congr fun π _ => ?_) fun _ _ => rfl
        rw [matchPerm_row, Prod.mk.injEq]
        exact ⟨fun e => e.1, fun e => ⟨e, by rw [e]⟩⟩
      rw [h2]; exact hX i j
  · have hs' : s = !ε i := by cases s <;> cases h' : ε i <;> simp_all
    subst hs'
    by_cases hr : r = ε j
    · subst hr
      have h1 : Sep ε (i, !ε i) (j, ε j) := by simp [Sep]
      rw [if_pos h1]
      have h2 : ∑ π with matchPerm ε π (i, !ε i) = (j, ε j), p π = X j i := by
        rw [← hp j i]
        refine sum_congr (filter_congr fun π _ => ?_) fun _ _ => rfl
        rw [matchPerm_col, Prod.mk.injEq]
        constructor
        · intro e; rw [← e.1, Equiv.apply_symm_apply]
        · intro e; rw [← e, Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
      rw [h2, use_symm H hY hg.compatible]
      have h3 := hX j i
      simp only [xi] at h3
      simpa [eq_comm] using h3
    · have h1 : ¬ Sep ε (i, !ε i) (j, r) := by simp [Sep, hr]
      rw [if_neg h1, sub_zero, sum_eq_zero, abs_zero]
      · exact hF
      · intro π hπ
        have := (mem_filter.1 hπ).2
        rw [matchPerm_col, Prod.mk.injEq] at this
        rw [this.1] at this
        exact absurd this.2.symm hr

theorem omega_div_le {L ω θ s : ℝ} (h1 : 32 * L * ω ≤ θ * s ^ 3) (hθ2 : θ ≤ 1 / 2) (hs1 : s ≤ 1 / 2) (hs : 0 < s)
    (hω : 0 ≤ ω) (hθ : 0 < θ) (hL : 1 ≤ L * θ / 2) : ω / s ≤ θ := by
  have h3 : 4 ≤ L := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hθ
    linarith
  have h2 : 4 * ω ≤ L * ω := mul_le_mul_of_nonneg_right h3 hω
  have h5 : s ^ 3 ≤ s := by nlinarith [pow_pos hs 2]
  have h6 : θ * s ^ 3 ≤ θ * s := by gcongr
  rw [div_le_iff₀ hs]
  linarith

theorem draw : Draw := by
  classical
  intro h S a₀ ω₀ H Y hY σ k hk hg
  have hn := H.n_pos
  have hs := H.pars.s_pos
  have ha := H.pars.a_pos
  have hθ := H.pars.theta_pos
  have hL := H.pars.L_pos
  have hω := H.pars.omega_nonneg
  have hE := env_nonneg H.pars (n := 2 * h) k
  have hσ := hg.compatible
  obtain ⟨B, hB, hBc⟩ := card_bad H hY hk hg
  -- the proportion of bad sign vectors
  set e₀ : ℝ := Real.exp (-(S.P.L * S.P.θ / 2)) with he₀
  set p₀ : ℝ := 4 * ((2 * h : ℕ) : ℝ) ^ 2 * e₀ with hp₀
  have he0 : 0 < e₀ := Real.exp_pos _
  have hn32 : (32 : ℝ) ≤ (2 * h : ℕ) := by exact_mod_cast (by have := H.h_ge; omega : 32 ≤ 2 * h)
  have ha2 := H.pars.a_le
  have hstart : ((2 * h : ℕ) : ℝ) ^ 2 * e₀ ≤ S.P.a / (400 * (2 * h : ℕ)) := by
    have h1 := H.pars.start_small
    rw [← he₀] at h1
    rw [le_div_iff₀ (by positivity)]
    have e : 4 * (2 * h : ℕ) / S.P.a * (5 * ((2 * h : ℕ) : ℝ) ^ 2 * e₀) =
        20 * ((2 * h : ℕ) * (((2 * h : ℕ) : ℝ) ^ 2 * e₀)) / S.P.a := by ring
    rw [e, div_le_iff₀ ha] at h1
    linarith
  have hp₀le : p₀ ≤ S.P.a / (100 * (2 * h : ℕ)) := by
    have e : S.P.a / (100 * (2 * h : ℕ)) = 4 * (S.P.a / (400 * (2 * h : ℕ))) := by field_simp; norm_num
    rw [e, hp₀]; linarith
  have hp₀0 : 0 ≤ p₀ := by positivity
  have hp₀2 : p₀ ≤ 1 / 100 := by
    refine hp₀le.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hL2 : 1 ≤ S.P.L * S.P.θ / 2 := by
    by_contra hc
    push Not at hc
    have h1 : Real.exp (-1) < e₀ := Real.exp_lt_exp.2 (by linarith)
    have h2 : (1 : ℝ) / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
    have h3 : 4 * (32 : ℝ) ^ 2 * e₀ ≤ p₀ := by rw [hp₀]; gcongr
    linarith
  set T : ℝ := 2 ^ h with hT
  have hT0 : 0 < T := by positivity
  set G := univ \ B with hG
  have hGgood : ∀ ε ∈ G, GoodSign S Y σ k ε := fun ε hε => hB ε (mem_sdiff.1 hε).2
  have hcardU : ((univ : Finset (Fin h → Bool)).card : ℝ) = T := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hGc : (G.card : ℝ) = T - B.card := by
    rw [hG, card_sdiff_of_subset (subset_univ _), Nat.cast_sub (card_le_card (subset_univ _)), hcardU]
  have hGpos : (0 : ℝ) < G.card := by rw [hGc]; nlinarith
  -- the laws
  choose! X p hp0 hp1 hp hX hXf using fun ε (hε : ε ∈ G) => law_of_good H hY hk hg (hGgood ε hε)
  let P : Equiv.Perm (Vtx h) → ℝ := fun τ => (∑ ε ∈ G, ∑ π with matchPerm ε π = τ, p ε π) / G.card
  have hP0 : ∀ τ, 0 ≤ P τ := fun τ => div_nonneg (sum_nonneg fun ε hε => sum_nonneg fun π _ => hp0 ε hε π) hGpos.le
  have hPsupp : ∀ τ, P τ ≠ 0 → IsMatching τ ∧ ∀ x, Free σ k x (τ x) := by
    intro τ hτ
    have h1 : ∑ ε ∈ G, ∑ π with matchPerm ε π = τ, p ε π ≠ 0 := fun e => hτ (by simp only [P, e, zero_div])
    obtain ⟨ε, hε, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨π, hπ, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    obtain rfl := (mem_filter.1 hπ).2
    have hfree : ∀ i, Free σ k (i, ε i) (π i, !ε (π i)) := by
      intro i
      by_contra hf
      have h4 := hp ε hε i (π i)
      rw [hXf ε hε i (π i) hf] at h4
      exact h3 ((sum_eq_zero_iff_of_nonneg fun π _ => hp0 ε hε π).1 h4 π (by simp))
    refine ⟨matchPerm_isMatching ε π, fun x => ?_⟩
    obtain ⟨i, s⟩ := x
    by_cases hs' : s = ε i
    · subst hs'; rw [matchPerm_row]; exact hfree i
    · have : s = !ε i := by cases s <;> cases h' : ε i <;> simp_all
      subst this
      rw [matchPerm_col]
      have h5 := hfree (π.symm i)
      rw [Equiv.apply_symm_apply] at h5
      exact free_symm hσ h5
  have hmarg : ∀ x u, ∑ τ with τ x = u, P τ = (∑ ε ∈ G, ∑ π with matchPerm ε π x = u, p ε π) / G.card := by
    intro x u
    simp only [P, ← sum_div]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun ε _ => ?_
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun π => matchPerm ε π x = u)
      (t := univ.filter fun τ : Equiv.Perm (Vtx h) => τ x = u) (g := matchPerm ε)
      (fun π hπ => by simpa using hπ)]
    refine sum_congr rfl fun τ hτ => sum_congr ?_ fun _ _ => rfl
    have hτ := (mem_filter.1 hτ).2
    ext π
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun e => ⟨by rw [e]; exact hτ, e⟩, fun e => e.2⟩
  have htot : ∑ τ, P τ = 1 := by
    simp only [P, ← sum_div]
    rw [sum_comm, div_eq_one_iff_eq hGpos.ne']
    calc _ = ∑ ε ∈ G, (1 : ℝ) := sum_congr rfl fun ε hε => by rw [sum_fiberwise, hp1 ε hε]
      _ = _ := by simp
  -- the size of the correction
  have hF0 : 0 ≤ fsize S h k := by
    unfold fsize; have := H.gamma_pos; positivity
  have hBG : (B.card : ℝ) ≤ 2 * p₀ * G.card := by rw [hGc]; nlinarith
  have hratio : ∀ x u : Vtx h, |(∑ ε ∈ G, if Sep ε x u then (if x.1 = u.1 then 1 else 2) * use S Y σ k x u else 0) / G.card -
      use S Y σ k x u| ≤ 2 * p₀ * use S Y σ k x u := by
    intro x u
    have hu0 : 0 ≤ use S Y σ k x u := use_nonneg H hY hk x u
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases h1 : x.1 = u.1
    · by_cases h2 : x = u
      · subst h2; rw [use_self H]; simp
      · have h3 : (G.filter fun ε => Sep ε x u) = G := by
          refine filter_true_of_mem fun ε _ => ?_
          have h4 : x.2 ≠ u.2 := fun e => h2 (Prod.ext h1 e)
          unfold Sep; rw [← h1]
          revert h4
          cases x.2 <;> cases u.2 <;> cases ε x.1 <;> simp
        rw [h3, if_pos h1, one_mul, mul_div_assoc, mul_div_cancel₀ _ hGpos.ne', sub_self, abs_zero]
        positivity
    · rw [if_neg h1]
      have h3 := card_sep (h := h) h1
      have h3' : 2 * ((univ.filter fun ε : Fin h → Bool => Sep ε x u).card : ℝ) = T := by rw [hT]; exact_mod_cast h3
      have h4 : ((G.filter fun ε => Sep ε x u).card : ℝ) ≤ ((univ.filter fun ε : Fin h → Bool => Sep ε x u).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
      have h5 : ((univ.filter fun ε : Fin h → Bool => Sep ε x u).card : ℝ) ≤ ((G.filter fun ε => Sep ε x u).card : ℝ) + B.card := by
        have : (univ.filter fun ε : Fin h → Bool => Sep ε x u) ⊆ (G.filter fun ε => Sep ε x u) ∪ B := by
          intro ε hε
          by_cases hb : ε ∈ B
          · exact mem_union_right _ hb
          · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hb⟩, (mem_filter.1 hε).2⟩)
        exact_mod_cast (card_le_card this).trans (card_union_le _ _)
      have e : ((G.filter fun ε => Sep ε x u).card : ℝ) * (2 * use S Y σ k x u) / G.card - use S Y σ k x u =
          (2 * ((G.filter fun ε => Sep ε x u).card : ℝ) - G.card) / G.card * use S Y σ k x u := by
        field_simp
      rw [e, abs_mul, abs_of_nonneg hu0]
      refine mul_le_mul_of_nonneg_right ?_ hu0
      rw [abs_div, abs_of_pos hGpos, div_le_iff₀ hGpos]
      refine le_trans ?_ hBG
      rw [abs_le]; constructor <;> linarith
  have hsmall : 2 * p₀ * (S.P.ω / S.P.s) ≤ S.P.env (2 * h) k / (2 * h : ℕ) := by
    have h4 : S.P.ω / S.P.s ≤ S.P.θ := omega_div_le H.pars.omega_le H.pars.theta_le (s_le_half H.pars) hs hω hθ hL2
    calc 2 * p₀ * (S.P.ω / S.P.s) ≤ 2 * (S.P.a / (100 * (2 * h : ℕ))) * S.P.θ := by gcongr
      _ = S.P.a / 50 * S.P.θ / (2 * h : ℕ) := by field_simp; norm_num
      _ ≤ 1 * S.P.env (2 * h) k / (2 * h : ℕ) := by
          gcongr
          · linarith
          · exact theta_le_env H k
      _ = _ := by rw [one_mul]
  refine ⟨fun x u => ∑ τ with τ x = u, P τ - use S Y σ k x u, P, hP0, ?_, hPsupp, fun x u => by unfold use; ring, ?_, ?_⟩
  · exact htot
  · intro x u
    change |∑ τ with τ x = u, P τ - use S Y σ k x u| ≤ _
    rw [hmarg]
    have h1 : |(∑ ε ∈ G, ∑ π with matchPerm ε π x = u, p ε π) / G.card -
        (∑ ε ∈ G, if Sep ε x u then (if x.1 = u.1 then 1 else 2) * use S Y σ k x u else 0) / G.card| ≤ fsize S h k := by
      rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hGpos, div_le_iff₀ hGpos]
      calc _ ≤ ∑ ε ∈ G, fsize S h k := (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun ε hε => marginal_matchPerm H hY hg (hp ε hε) hF0 (hX ε hε) x u)
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    have h2 := hratio x u
    have h3 : 2 * p₀ * use S Y σ k x u ≤ 2 * p₀ * (S.P.ω / S.P.s) := by gcongr; exact use_le H hY hk x u
    refine le_trans (abs_sub_le _ _ _) ((add_le_add h1 (h2.trans (h3.trans hsmall))).trans (fsize_add_le H k))
  · intro x u hf
    have h1 : use S Y σ k x u = 0 := by simp [use, dens, hf]
    rw [h1, sub_zero]
    refine sum_eq_zero fun τ hτ => ?_
    by_contra hne
    have := (hPsupp τ hne).2 x
    rw [(mem_filter.1 hτ).2] at this
    exact hf this

end

end Marginals.Factor
