module

public import Marginals.Factor.Signs

@[expose] public section

/-! # The potential is a supermartingale, tiny at the start, and controls the state -/

namespace Marginals.Factor
open Finset Marginals.Full

variable {h : ℕ}

/-! ## Linear statistics -/

theorem lineStep : LineStep := by
  intro h S a₀ ω₀ H Y hY σ k hk hg f p hp e he W x hW0 hWω hW1
  let E : Vtx h ≃ Fin (2 * h) := Fintype.equivOfCardEq (by simp [mul_comm])
  have hE : S.P.env (2 * h) k ≤ 1 / 2 := env_le_half H.pars (by have := H.m_lt; omega)
  have hsum : ∀ F : Vtx h → ℝ, ∑ u : Fin (2 * h), F (E.symm u) = ∑ u, F u := fun F => Equiv.sum_comp E.symm F
  have key := line_pot (n := 2 * h) H.pars (k := k) (hk.trans_le H.m_le) (q := p) (J := fun τ => E (τ x))
    (yk := fun u => Y x (E.symm u) k) (yc := fun u => W (E.symm u)) (h := fun u => dens Y S.tgt S.m σ k x (E.symm u))
    (f := fun u => f x (E.symm u)) (A := fun u => tail Y S.tgt S.m k x (E.symm u))
    (A' := fun u => tail Y S.tgt S.m (k + 1) x (E.symm u)) (e := e)
    (S' := fun τ => lineSum Y S.tgt S.m (Function.update σ k τ) (k + 1) W x)
    hp.nonneg hp.total
    (fun F => by
      have h1 := hp.mean x fun u => F (E u)
      rw [h1, ← hsum fun u => (Y x u k * dens Y S.tgt S.m σ k x u + f x u) * F (E u)]
      simp only [Equiv.apply_symm_apply])
    (fun u => weight_nonneg H hY hk _ _) (fun u => hW0 _) (fun u => hWω _) (fun u => dens_nonneg H hY _ _)
    (fun u => dens_le H hY _ _) (fun u => use_le_half H hY hk _ _) (fun u => tail_succ Y S.tgt hk _ _)
    (by
      rw [hsum fun u => Y x u k * dens Y S.tgt S.m σ k x u]
      have := (abs_le.1 (hg.row x k hk)).2
      unfold lineSum at this; linarith)
    (by rw [hsum fun u => W u * dens Y S.tgt S.m σ k x u]; exact hW1)
    (fun u => hp.small _ _)
    (fun τ => by
      rw [lineSum, ← hsum]
      refine sum_congr rfl fun u _ => ?_
      rw [dens_update H hY hk]
      have : (τ x = E.symm u) = (E (τ x) = u) := propext ⟨fun e => by rw [e, Equiv.apply_symm_apply], fun e => by
        rw [← e, Equiv.symm_apply_apply]⟩
      simp only [this])
    he
  simp only [linePot, lineVar]
  rw [hsum fun u => tail Y S.tgt S.m (k + 1) x u * W u ^ 2, hsum fun u => tail Y S.tgt S.m k x u * W u ^ 2,
    hsum fun u => W u * dens Y S.tgt S.m σ k x u] at key
  exact key

/-! ## Codegrees -/

theorem sum_off_pair' {a b : Vtx h} (hab : a ≠ b) (G : Vtx h → ℝ) :
    ∑ u, (if a = u then 0 else if b = u then 0 else G u) = ∑ u, G u - G a - G b := by
  have h : ∀ u, (if a = u then 0 else if b = u then 0 else G u) =
      G u - (if a = u then G u else 0) - (if b = u then G u else 0) := by
    intro u
    by_cases h1 : a = u
    · have h2 : b ≠ u := fun e => hab (h1.trans e.symm)
      simp [h1, h2]
    · by_cases h2 : b = u <;> simp [h1, h2]
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]

theorem codegreeStep : CodegreeStep := by
  intro h₀ S a₀ ω₀ H Y hY σ k hk hg f p hp b x x' hx
  have hs := H.pars.s_pos
  have hn := H.n_pos
  have hω := H.pars.omega_nonneg
  have hL := H.pars.L_pos
  have hkn : k ≤ 2 * h₀ := by have := H.m_lt; omega
  have hE : S.P.env (2 * h₀) k ≤ 1 / 2 := env_le_half H.pars hkn
  have hcorrφ : S.P.corr (2 * h₀) k ≤ S.P.φ := corr_le H.pars hkn
  have hcorr := corr_nonneg H.pars (n := 2 * h₀) k
  set N : ℝ := ((2 * h₀ : ℕ) : ℝ) with hN
  let d : Vtx h₀ → Vtx h₀ → ℝ := dens Y S.tgt S.m σ k
  let z : Vtx h₀ → Vtx h₀ → ℝ := fun y u => Y y u k * d y u
  have hz0 : ∀ y u, 0 ≤ z y u := use_nonneg H hY hk
  have hz1 : ∀ y u, z y u ≤ 1 / 2 := use_le_half H hY hk
  have hd : ∀ y u, 0 < 1 - z y u := fun y u => by have := hz1 y u; linarith
  have hzs : ∀ y, ∑ u, z y u ≤ 3 / 2 := fun y => by
    have := (abs_le.1 (hg.row y k hk)).2
    unfold lineSum at this
    calc ∑ u, z y u = ∑ u, Y y u k * dens Y S.tgt S.m σ k y u := rfl
      _ ≤ 3 / 2 := by linarith
  have hh0 : ∀ y u, 0 ≤ d y u := dens_nonneg H hY
  have hhs : ∀ y u, d y u ≤ 1 / S.P.s := dens_le H hY
  let r : Vtx h₀ → Vtx h₀ → ℝ := fun y u => d y u / (1 - z y u)
  have hr0 : ∀ y u, 0 ≤ r y u := fun y u => div_nonneg (hh0 y u) (hd y u).le
  have hrs : ∀ y u, r y u ≤ 2 / S.P.s := fun y u => by
    have h1 := hz1 y u
    calc r y u ≤ 2 * d y u := by
          simp only [r]; rw [div_le_iff₀ (hd y u)]; nlinarith [hh0 y u]
      _ ≤ 2 * (1 / S.P.s) := by gcongr; exact hhs y u
      _ = _ := by ring
  have hrz : ∀ y u, r y u * (1 - z y u) = d y u := fun y u => div_mul_cancel₀ _ (hd y u).ne'
  let G : Vtx h₀ → ℝ := fun u => if u.2 = b then r x u * r x' u else 0
  have hG0 : ∀ u, 0 ≤ G u := fun u => by
    simp only [G]; split_ifs
    · exact mul_nonneg (hr0 x u) (hr0 x' u)
    · exact le_rfl
  have hG4 : ∀ u, G u ≤ 4 / S.P.s ^ 2 := fun u => by
    simp only [G]; split_ifs
    · calc r x u * r x' u ≤ 2 / S.P.s * (2 / S.P.s) := mul_le_mul (hrs x u) (hrs x' u) (hr0 x' u) (by positivity)
        _ = _ := by ring
    · positivity
  let A : ℝ := ∑ u, G u * (z x u + z x' u - z x u * z x' u)
  have hold : coDeg Y S.tgt S.m σ k b x x' = ∑ u, G u - A := by
    simp only [coDeg, A, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    have e1 := hrz x u; have e2 := hrz x' u
    by_cases hu : u.2 = b
    · simp only [G, if_pos hu]
      calc dens Y S.tgt S.m σ k x u * dens Y S.tgt S.m σ k x' u = d x u * d x' u := rfl
        _ = _ := by rw [← e1, ← e2]; ring
    · simp only [G, if_neg hu]; ring
  have hnew : ∀ τ : Equiv.Perm (Vtx h₀), coDeg Y S.tgt S.m (Function.update σ k τ) (k + 1) b x x' =
      coDeg Y S.tgt S.m σ k b x x' + (A - G (τ x) - G (τ x')) := by
    intro τ
    have e1 : coDeg Y S.tgt S.m (Function.update σ k τ) (k + 1) b x x' =
        ∑ u, (if τ x = u then 0 else if τ x' = u then 0 else G u) := by
      simp only [coDeg, dens_update H hY hk, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases h1 : τ x = u <;> by_cases h2 : τ x' = u <;> by_cases h3 : u.2 = b <;> simp [h1, h2, h3, G, r, d, z]
    rw [e1, sum_off_pair' (fun e => hx (τ.injective e)), hold]; ring
  have hA0 : 0 ≤ A := sum_nonneg fun u _ => mul_nonneg (hG0 u) (by nlinarith [hz0 x u, hz0 x' u, hz1 x u, hz1 x' u])
  have hA12 : A ≤ 12 / S.P.s ^ 2 := by
    calc A ≤ ∑ u, 4 / S.P.s ^ 2 * (z x u + z x' u) := sum_le_sum fun u _ =>
          mul_le_mul (hG4 u) (by have := mul_nonneg (hz0 x u) (hz0 x' u); linarith)
            (by nlinarith [hz0 x u, hz0 x' u, hz1 x u, hz1 x' u]) (by positivity)
      _ = 4 / S.P.s ^ 2 * (∑ u, z x u + ∑ u, z x' u) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ 4 / S.P.s ^ 2 * (3 / 2 + 3 / 2) := by gcongr <;> exact hzs _
      _ = _ := by ring
  have habs : ∀ τ : Equiv.Perm (Vtx h₀), |A - G (τ x) - G (τ x')| ≤ 12 / S.P.s ^ 2 := by
    intro τ
    have h1 := hG0 (τ x); have h2 := hG0 (τ x'); have h3 := hG4 (τ x); have h4 := hG4 (τ x')
    have h5 : 12 / S.P.s ^ 2 = 4 / S.P.s ^ 2 + 4 / S.P.s ^ 2 + 4 / S.P.s ^ 2 := by ring
    have h6 : 0 < 4 / S.P.s ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  have hmean : -(4 * S.P.ω / S.P.s ^ 4 + 8 * S.P.φ / S.P.s ^ 2) ≤ ∑ τ, p τ * (A - G (τ x) - G (τ x')) := by
    have e1 : ∑ τ, p τ * (A - G (τ x) - G (τ x')) =
        -(∑ u, G u * (z x u * z x' u)) - ∑ u, G u * (f x u + f x' u) := by
      have m1 := hp.mean x G
      have m2 := hp.mean x' G
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.total, one_mul, m1, m2]
      simp only [A, ← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      simp only [z, d]; ring
    have e2 : ∑ u, G u * (z x u * z x' u) ≤ 4 * S.P.ω / S.P.s ^ 4 := by
      calc _ ≤ ∑ u, 4 / S.P.s ^ 4 * S.P.ω * Y x' u k := sum_le_sum fun u _ => by
            have y0 := weight_nonneg H hY hk x u
            have y0' := weight_nonneg H hY hk x' u
            have b1 : z x u ≤ S.P.ω * (1 / S.P.s) := mul_le_mul (hY.upper x u k hk) (hhs x u) (hh0 x u) hω
            have b2 : z x' u ≤ Y x' u k * (1 / S.P.s) := mul_le_mul_of_nonneg_left (hhs x' u) y0'
            calc G u * (z x u * z x' u) ≤ 4 / S.P.s ^ 2 * (S.P.ω * (1 / S.P.s) * (Y x' u k * (1 / S.P.s))) :=
                  mul_le_mul (hG4 u) (mul_le_mul b1 b2 (hz0 x' u) (by positivity))
                    (mul_nonneg (hz0 x u) (hz0 x' u)) (by positivity)
              _ = _ := by field_simp
        _ = _ := by rw [← mul_sum, hY.row x' k hk]; ring
    have e3 : ∑ u, G u * (f x u + f x' u) ≤ 8 * S.P.φ / S.P.s ^ 2 := by
      calc _ ≤ ∑ _u : Vtx h₀, 4 / S.P.s ^ 2 * (2 * (S.P.φ / N)) := sum_le_sum fun u _ => by
            have b1 := (le_abs_self _).trans (hp.small x u)
            have b2 := (le_abs_self _).trans (hp.small x' u)
            have b3 : S.P.corr (2 * h₀) k / N ≤ S.P.φ / N := by gcongr
            have b4 : 0 ≤ S.P.φ / N := (div_nonneg hcorr hn.le).trans b3
            calc G u * (f x u + f x' u) ≤ G u * (2 * (S.P.φ / N)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (hG0 u)
              _ ≤ _ := mul_le_mul_of_nonneg_right (hG4 u) (by positivity)
        _ = _ := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            have : ((Fintype.card (Vtx h₀) : ℕ) : ℝ) = N := by rw [hN]; simp [mul_comm]
            rw [this]; field_simp; ring
    rw [e1]; linarith
  have key := exp_mean_le (q := p) (X := fun τ => -(S.P.L / N) * (A - G (τ x) - G (τ x')))
    (μ := S.P.L * (4 * S.P.ω / S.P.s ^ 4 + 8 * S.P.φ / S.P.s ^ 2) / N) (v := 144 * S.P.L ^ 2 / (S.P.s ^ 4 * N ^ 2))
    hp.nonneg hp.total
    (fun τ _ => by
      have h1 := H.pars.L_le
      rw [← hN] at h1
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc S.P.L / N * |A - G (τ x) - G (τ x')| ≤ S.P.L / N * (12 / S.P.s ^ 2) := by gcongr; exact habs τ
        _ = 12 * S.P.L / (S.P.s ^ 2 * N) := by field_simp
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h1)
    (by
      calc _ = S.P.L / N * -(∑ τ, p τ * (A - G (τ x) - G (τ x'))) := by
            rw [← sum_neg_distrib, mul_sum]; exact sum_congr rfl fun τ _ => by ring
        _ ≤ S.P.L / N * (4 * S.P.ω / S.P.s ^ 4 + 8 * S.P.φ / S.P.s ^ 2) := by gcongr; linarith
        _ = _ := by ring)
    (by
      calc _ ≤ ∑ τ, p τ * (144 * S.P.L ^ 2 / (S.P.s ^ 4 * N ^ 2)) := sum_le_sum fun τ _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg τ)
            calc (-(S.P.L / N) * (A - G (τ x) - G (τ x'))) ^ 2 = (S.P.L / N) ^ 2 * |A - G (τ x) - G (τ x')| ^ 2 := by
                  rw [sq_abs]; ring
              _ ≤ (S.P.L / N) ^ 2 * (12 / S.P.s ^ 2) ^ 2 := by gcongr; exact habs τ
              _ = _ := by field_simp; norm_num
        _ = _ := by rw [← sum_mul, hp.total, one_mul])
  set c' : ℝ := S.P.L * (1 / 8 - coDeg Y S.tgt S.m σ k b x x' / N) + (N - (k + 1 : ℕ)) * coStep S.P (2 * h₀) with hc'
  calc ∑ τ, p τ * coPot S Y (Function.update σ k τ) (k + 1) b x x'
      = Real.exp c' * ∑ τ, p τ * Real.exp (-(S.P.L / N) * (A - G (τ x) - G (τ x'))) := by
        rw [mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        rw [mul_left_comm, ← Real.exp_add, coPot, hnew τ]
        congr 2
        rw [hc']; ring
    _ ≤ Real.exp c' * _ := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add, coPot]
        congr 1
        rw [hc']; unfold coStep; rw [← hN]; push_cast; ring

/-! ## The potential controls the state -/

section
variable {S : Setup} {a₀ ω₀ : ℝ} {Y : Vtx h → Vtx h → ℕ → ℝ}

theorem lineVar_nonneg (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) {k : ℕ} (hk : k ≤ 2 * h) (W : Vtx h → ℝ)
    (x : Vtx h) : 0 ≤ lineVar S Y k W x := by
  have hs := H.pars.s_pos
  have hn := H.n_pos
  have hφ := H.pars.phi_pos
  have hω := H.pars.omega_nonneg
  have h1 : (0 : ℝ) ≤ ((2 * h : ℕ) : ℝ) - k := by
    have : (k : ℝ) ≤ (2 * h : ℕ) := by exact_mod_cast hk
    linarith
  unfold lineVar
  refine add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun u _ => mul_nonneg ?_ (sq_nonneg _))) (by positivity)
  exact H.gamma_pos.le.trans (gamma_le_tail H hY k x u)

theorem coStep_nonneg (H : S.Valid h a₀ ω₀) : 0 ≤ coStep S.P (2 * h) := by
  have hs := H.pars.s_pos
  have hn := H.n_pos
  have hφ := H.pars.phi_pos
  have hω := H.pars.omega_nonneg
  have hL := H.pars.L_pos
  unfold coStep; positivity

theorem line_of_pot (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) {k : ℕ} (hk : k ≤ 2 * h)
    {σ : ℕ → Equiv.Perm (Vtx h)} {e : ℝ} {W : Vtx h → ℝ} {x : Vtx h} (hp : linePot S Y e σ k W x ≤ 1) :
    e * (lineSum Y S.tgt S.m σ k W x - 1) ≤ S.P.env (2 * h) k := by
  have h1 := Real.exp_le_one_iff.1 hp
  have h2 := lineVar_nonneg H hY hk W x
  have hL := H.pars.L_pos
  have h3 : S.P.L * (e * (lineSum Y S.tgt S.m σ k W x - 1) - S.P.env (2 * h) k) ≤ 0 := by
    have : 0 ≤ S.P.L ^ 2 * lineVar S Y k W x := by positivity
    linarith
  have := nonpos_of_mul_nonpos_right h3 hL
  linarith

end

theorem potentialGood : PotentialGood := by
  intro h S a₀ ω₀ H Y hY σ k hk hσ hpot
  have hkn : k ≤ 2 * h := by have := H.m_lt; omega
  have hL := H.pars.L_pos
  have hn := H.n_pos
  have l0 : ∀ e W x, 0 ≤ linePot S Y e σ k W x := fun e W x => (Real.exp_pos _).le
  have c0 : ∀ b x x', 0 ≤ if x ≠ x' then coPot S Y σ k b x x' else 0 := fun b x x' => by
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have s1 : 0 ≤ ∑ x, ∑ c ∈ range S.m, (linePot S Y 1 σ k (fun u => Y x u c) x + linePot S Y (-1) σ k (fun u => Y x u c) x) :=
    sum_nonneg fun x _ => sum_nonneg fun c _ => add_nonneg (l0 _ _ _) (l0 _ _ _)
  have s2 : 0 ≤ ∑ x, linePot S Y 1 σ k (sideWeight x) x := sum_nonneg fun x _ => l0 _ _ _
  have s3 : 0 ≤ ∑ b, ∑ x, ∑ x', if x ≠ x' then coPot S Y σ k b x x' else 0 :=
    sum_nonneg fun b _ => sum_nonneg fun x _ => sum_nonneg fun x' _ => c0 b x x'
  unfold pot at hpot
  have t1 : ∀ x, ∀ c < S.m, linePot S Y 1 σ k (fun u => Y x u c) x + linePot S Y (-1) σ k (fun u => Y x u c) x ≤ 1 := by
    intro x c hc
    have h1 := single_le_sum (f := fun c => linePot S Y 1 σ k (fun u => Y x u c) x + linePot S Y (-1) σ k (fun u => Y x u c) x)
      (fun c _ => add_nonneg (l0 _ _ _) (l0 _ _ _)) (mem_range.2 hc)
    have h2 := single_le_sum (f := fun x => ∑ c ∈ range S.m, (linePot S Y 1 σ k (fun u => Y x u c) x +
      linePot S Y (-1) σ k (fun u => Y x u c) x)) (fun x _ => sum_nonneg fun c _ => add_nonneg (l0 _ _ _) (l0 _ _ _))
      (mem_univ x)
    linarith
  refine ⟨hσ, fun x c hc => ?_, fun x => ?_, fun b x x' hx => ?_⟩
  · have h1 := t1 x c hc
    have h2 := l0 1 (fun u => Y x u c) x
    have h3 := l0 (-1) (fun u => Y x u c) x
    have h4 := line_of_pot H hY hkn (σ := σ) (e := 1) (W := fun u => Y x u c) (x := x) (by linarith)
    have h5 := line_of_pot H hY hkn (σ := σ) (e := -1) (W := fun u => Y x u c) (x := x) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · have h1 := single_le_sum (f := fun x => linePot S Y 1 σ k (sideWeight x) x) (fun x _ => l0 _ _ _) (mem_univ x)
    have h4 := line_of_pot H hY hkn (σ := σ) (e := 1) (W := sideWeight x) (x := x) (by linarith)
    linarith
  · have h1 := single_le_sum (f := fun x' => if x ≠ x' then coPot S Y σ k b x x' else 0) (fun x' _ => c0 b x x') (mem_univ x')
    have h2 := single_le_sum (f := fun x => ∑ x', if x ≠ x' then coPot S Y σ k b x x' else 0)
      (fun x _ => sum_nonneg fun x' _ => c0 b x x') (mem_univ x)
    have h3 := single_le_sum (f := fun b => ∑ x, ∑ x', if x ≠ x' then coPot S Y σ k b x x' else 0)
      (fun b _ => sum_nonneg fun x _ => sum_nonneg fun x' _ => c0 b x x') (mem_univ b)
    simp only [if_pos hx] at h1 h2 h3
    have h4 : coPot S Y σ k b x x' ≤ 1 := by linarith
    have h5 := Real.exp_le_one_iff.1 h4
    have h6 : (0 : ℝ) ≤ (((2 * h : ℕ) : ℝ) - k) * coStep S.P (2 * h) := by
      have : (k : ℝ) ≤ (2 * h : ℕ) := by exact_mod_cast hkn
      exact mul_nonneg (by linarith) (coStep_nonneg H)
    have h7 : S.P.L * (1 / 8 - coDeg Y S.tgt S.m σ k b x x' / (2 * h : ℕ)) ≤ 0 := by linarith
    have h8 := nonpos_of_mul_nonpos_right h7 hL
    have h9 : 1 / 8 ≤ coDeg Y S.tgt S.m σ k b x x' / (2 * h : ℕ) := by linarith
    rw [le_div_iff₀ hn] at h9
    push_cast at h9; linarith

/-! ## The start -/

theorem potentialStart : PotentialStart := by
  intro h S a₀ ω₀ H Y hY σ
  have hs := H.pars.s_pos
  have hs1 := s_le_half H.pars
  have hn := H.n_pos
  have hh : (16 : ℝ) ≤ h := by exact_mod_cast H.h_ge
  have hφ := H.pars.phi_pos
  have hω := H.pars.omega_nonneg
  have hL := H.pars.L_pos
  have hθ := H.pars.theta_pos
  have hφ1 : S.P.φ ≤ 1 := by have := H.pars.phi_le_a; have := H.pars.a_le; linarith
  set e₀ : ℝ := Real.exp (-(S.P.L * S.P.θ / 2)) with he₀
  -- values at time zero
  have ht0 : ∀ x u, x ≠ u → tail Y S.tgt S.m 0 x u = 1 := fun x u hx => by
    rw [tail, ← range_eq_Ico, hY.cell x u hx]; ring
  have hγ1 : S.γ ≤ 1 := by
    have h1 : (⟨0, H.h_pos⟩, false) ≠ ((⟨1, by have := H.h_ge; omega⟩, false) : Vtx h) := by simp
    exact (gamma_le_tail H hY 0 _ _).trans (tail_le_one H hY 0 h1)
  have ht1 : ∀ x u, tail Y S.tgt S.m 0 x u ≤ 1 := fun x u => by
    by_cases hx : x = u
    · subst hx
      have : ∑ j ∈ Ico 0 S.m, Y x x j = 0 := sum_eq_zero fun j _ => hY.diag x j
      rw [tail, this, add_zero]; simpa [Setup.tgt, target] using hγ1
    · exact (ht0 x u hx).le
  have hd0 : ∀ x u, dens Y S.tgt S.m σ 0 x u = if x = u then 0 else 1 := fun x u => by
    by_cases hx : x = u
    · subst hx; rw [dens_self, if_pos rfl]
    · rw [dens, if_pos ⟨hx, fun j hj => absurd hj (by omega)⟩, ht0 x u hx, if_neg hx, div_one]
  have henv0 : S.P.env (2 * h) 0 = S.P.θ := by simp [Pars.env]
  -- linear statistics
  have line : ∀ (e : ℝ) (W : Vtx h → ℝ) (x : Vtx h), (∀ u, 0 ≤ W u) → (∀ u, W u ≤ S.P.ω) → ∑ u, W u ≤ 1 →
      e * (lineSum Y S.tgt S.m σ 0 W x - 1) ≤ 0 → linePot S Y e σ 0 W x ≤ e₀ := by
    intro e W x hW0 hWω hW1 he
    refine Real.exp_le_exp.2 ?_
    have hv : lineVar S Y 0 W x ≤ 16 * S.P.ω / S.P.s ^ 3 := by
      have h1 : ∑ u, tail Y S.tgt S.m 0 x u * W u ^ 2 ≤ S.P.ω := by
        calc _ ≤ ∑ u, S.P.ω * W u := sum_le_sum fun u _ => by
              have h2 := H.gamma_pos.le.trans (gamma_le_tail H hY 0 x u)
              calc tail Y S.tgt S.m 0 x u * W u ^ 2 ≤ 1 * W u ^ 2 := mul_le_mul_of_nonneg_right (ht1 x u) (sq_nonneg _)
                _ = W u * W u := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right (hWω u) (hW0 u)
          _ = S.P.ω * ∑ u, W u := (mul_sum _ _ _).symm
          _ ≤ S.P.ω * 1 := by gcongr
          _ = _ := mul_one _
      have h2 : 6 * S.P.φ * S.P.ω * (((2 * h : ℕ) : ℝ) - (0 : ℕ)) / (S.P.s * (2 * h : ℕ)) ≤ 6 * S.P.ω / S.P.s ^ 3 := by
        have e1 : 6 * S.P.φ * S.P.ω * (((2 * h : ℕ) : ℝ) - (0 : ℕ)) / (S.P.s * (2 * h : ℕ)) = S.P.φ * (6 * S.P.ω / S.P.s) := by
          push_cast; field_simp; ring
        rw [e1]
        calc _ ≤ 1 * (6 * S.P.ω / S.P.s) := by gcongr
          _ ≤ 6 * S.P.ω / S.P.s ^ 3 := by
              rw [one_mul]
              have : S.P.s ^ 3 ≤ S.P.s := by nlinarith [pow_pos hs 2]
              gcongr
      calc lineVar S Y 0 W x ≤ 10 / S.P.s ^ 3 * S.P.ω + 6 * S.P.ω / S.P.s ^ 3 := by
            unfold lineVar; exact add_le_add (by gcongr) h2
        _ = _ := by ring
    have h3 : S.P.L ^ 2 * lineVar S Y 0 W x ≤ S.P.L * (S.P.θ / 2) := by
      calc _ ≤ S.P.L ^ 2 * (16 * S.P.ω / S.P.s ^ 3) := by gcongr
        _ = S.P.L * (16 * (S.P.L * S.P.ω) / S.P.s ^ 3) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ hL.le
            rw [div_le_iff₀ (by positivity)]
            have := H.pars.omega_le; linarith
    have h4 : S.P.L * (e * (lineSum Y S.tgt S.m σ 0 W x - 1) - S.P.θ) ≤ S.P.L * -S.P.θ :=
      mul_le_mul_of_nonneg_left (by linarith) hL.le
    rw [henv0]
    calc _ ≤ S.P.L * -S.P.θ + S.P.L * (S.P.θ / 2) := add_le_add h4 h3
      _ = _ := by ring
  have hrow : ∀ x, ∀ c < S.m, lineSum Y S.tgt S.m σ 0 (fun u => Y x u c) x = 1 := by
    intro x c hc
    rw [← hY.row x c hc, lineSum]
    refine sum_congr rfl fun u _ => ?_
    rw [hd0]; split_ifs with hx
    · subst hx; rw [hY.diag, mul_zero]
    · rw [mul_one]
  have hside0 : ∀ x u : Vtx h, 0 ≤ sideWeight x u := fun x u => by unfold sideWeight; split_ifs <;> positivity
  have hside1 : ∀ x : Vtx h, ∑ u, sideWeight x u = 1 := by
    intro x
    simp only [sideWeight, ← sum_filter, sum_const, nsmul_eq_mul]
    have h1 : (univ.filter fun u : Vtx h => u.2 = x.2).card = h := by
      have : (univ.filter fun u : Vtx h => u.2 = x.2) = univ.image fun i : Fin h => (i, x.2) := by
        ext ⟨i, b⟩; simp [eq_comm]
      rw [this, card_image_of_injective _ fun i j e => (Prod.mk.inj e).1, card_univ, Fintype.card_fin]
    rw [h1]; field_simp
  -- codegrees
  have hθ8 : S.P.θ ≤ 1 / 8 := by
    have hd : 0 < S.P.ε * S.P.s ^ 2 := mul_pos H.pars.eps_pos (pow_pos hs 2)
    have h1 := H.pars.phi_ge.trans hφ1
    rw [div_le_iff₀ hd] at h1
    have h2 : 0 < 54 / (S.P.ε * S.P.s ^ 2) := div_pos (by norm_num) hd
    have h3 : 1 ≤ Real.exp S.P.K := Real.one_le_exp (by linarith [H.pars.K_ge])
    have h4 : S.P.ε * S.P.s ^ 2 ≤ 1 := by
      have : S.P.s ^ 2 ≤ 1 := by nlinarith
      have := H.pars.eps_le; have := H.pars.eps_pos
      nlinarith
    have h6 : S.P.θ ≤ S.P.θ * Real.exp S.P.K := le_mul_of_one_le_right hθ.le h3
    linarith
  have hco : ∀ b (x x' : Vtx h), coPot S Y σ 0 b x x' ≤ e₀ := by
    intro b x x'
    refine Real.exp_le_exp.2 ?_
    have h1 : (h : ℝ) - 2 ≤ coDeg Y S.tgt S.m σ 0 b x x' := by
      have h2 : coDeg Y S.tgt S.m σ 0 b x x' = ∑ u : Vtx h with u.2 = b, (if x = u then 0 else 1) * (if x' = u then 0 else 1) := by
        unfold coDeg; exact sum_congr rfl fun u _ => by rw [hd0, hd0]
      have h3 : ∀ u : Vtx h, (1 : ℝ) - (if x = u then 1 else 0) - (if x' = u then 1 else 0) ≤
          (if x = u then 0 else 1) * (if x' = u then 0 else 1) := fun u => by split_ifs <;> norm_num
      have h4 : (univ.filter fun u : Vtx h => u.2 = b).card = h := by
        have : (univ.filter fun u : Vtx h => u.2 = b) = univ.image fun i : Fin h => (i, b) := by
          ext ⟨i, b'⟩; simp [eq_comm]
        rw [this, card_image_of_injective _ fun i j e => (Prod.mk.inj e).1, card_univ, Fintype.card_fin]
      have h5 : ∀ y : Vtx h, ∑ u : Vtx h with u.2 = b, (if y = u then (1 : ℝ) else 0) ≤ 1 := fun y => by
        rw [sum_ite_eq]; split_ifs <;> norm_num
      rw [h2]
      calc (h : ℝ) - 2 ≤ ∑ u : Vtx h with u.2 = b, ((1 : ℝ) - (if x = u then 1 else 0) - (if x' = u then 1 else 0)) := by
            rw [sum_sub_distrib, sum_sub_distrib, sum_const, h4, nsmul_eq_mul, mul_one]
            linarith [h5 x, h5 x']
        _ ≤ _ := sum_le_sum fun u _ => h3 u
    have h6 : ((h : ℝ) - 2) / (2 * h : ℕ) ≤ coDeg Y S.tgt S.m σ 0 b x x' / (2 * h : ℕ) := by gcongr
    have h7 : (7 : ℝ) / 16 ≤ ((h : ℝ) - 2) / (2 * h : ℕ) := by
      rw [le_div_iff₀ hn]; push_cast; linarith
    have h8 : (((2 * h : ℕ) : ℝ) - (0 : ℕ)) * coStep S.P (2 * h) ≤ S.P.L / 4 := by
      have h9 := mul_le_mul_of_nonneg_left H.pars.codeg_le hL.le
      calc _ = S.P.L * (4 * S.P.ω / S.P.s ^ 4 + 8 * S.P.φ / S.P.s ^ 2 + 144 * S.P.L / (S.P.s ^ 4 * (2 * h : ℕ))) := by
            unfold coStep; push_cast; field_simp; ring
        _ ≤ _ := h9
        _ = _ := by ring
    have h10 : S.P.L * (1 / 8 - coDeg Y S.tgt S.m σ 0 b x x' / (2 * h : ℕ)) ≤ S.P.L * (-(5 / 16)) :=
      mul_le_mul_of_nonneg_left (by linarith) hL.le
    calc _ ≤ S.P.L * (-(5 / 16)) + S.P.L / 4 := add_le_add h10 h8
      _ = S.P.L * (-(1 / 16)) := by ring
      _ ≤ S.P.L * (-(S.P.θ / 2)) := mul_le_mul_of_nonneg_left (by linarith) hL.le
      _ = _ := by ring
  -- counting
  have he0 : 0 < e₀ := Real.exp_pos _
  have hcardV : ((Fintype.card (Vtx h) : ℕ) : ℝ) = (2 * h : ℕ) := by simp [mul_comm]
  set N : ℝ := ((2 * h : ℕ) : ℝ) with hN
  have hmN : (S.m : ℝ) ≤ N - 1 := by
    have := H.m_lt
    have h1 : S.m + 1 ≤ 2 * h := by omega
    have h2 : ((S.m + 1 : ℕ) : ℝ) ≤ N := by rw [hN]; exact_mod_cast h1
    push_cast at h2; linarith
  have c1 : ∑ x, ∑ c ∈ range S.m, (linePot S Y 1 σ 0 (fun u => Y x u c) x + linePot S Y (-1) σ 0 (fun u => Y x u c) x) ≤
      N * ((N - 1) * (2 * e₀)) := by
    calc _ ≤ ∑ _x : Vtx h, ∑ _c ∈ range S.m, 2 * e₀ := by
          refine sum_le_sum fun x _ => sum_le_sum fun c hc => ?_
          have hc := mem_range.1 hc
          have h1 := line 1 (fun u => Y x u c) x (fun u => weight_nonneg H hY hc x u) (fun u => hY.upper x u c hc)
            (hY.row x c hc).le (by rw [hrow x c hc]; norm_num)
          have h2 := line (-1) (fun u => Y x u c) x (fun u => weight_nonneg H hY hc x u) (fun u => hY.upper x u c hc)
            (hY.row x c hc).le (by rw [hrow x c hc]; norm_num)
          linarith
      _ = N * (S.m * (2 * e₀)) := by
          simp only [sum_const, card_range, nsmul_eq_mul, card_univ, hcardV]
      _ ≤ _ := by gcongr
  have c2 : ∑ x, linePot S Y 1 σ 0 (sideWeight x) x ≤ N * e₀ := by
    calc _ ≤ ∑ _x : Vtx h, e₀ := by
          refine sum_le_sum fun x _ => line 1 _ x (hside0 x) (fun u => ?_) (hside1 x).le ?_
          · unfold sideWeight; split_ifs
            · exact H.side
            · exact hω
          · have : lineSum Y S.tgt S.m σ 0 (sideWeight x) x ≤ 1 := by
              rw [← hside1 x, lineSum]
              refine sum_le_sum fun u _ => ?_
              rw [hd0]; split_ifs
              · rw [mul_zero]; exact hside0 x u
              · rw [mul_one]
            linarith
      _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, hcardV]
  have c3 : ∑ b, ∑ x, ∑ x', (if x ≠ x' then coPot S Y σ 0 b x x' else 0) ≤ 2 * (N * (N * e₀)) := by
    calc _ ≤ ∑ _b : Bool, ∑ _x : Vtx h, ∑ _x' : Vtx h, e₀ := by
          refine sum_le_sum fun b _ => sum_le_sum fun x _ => sum_le_sum fun x' _ => ?_
          split_ifs
          · exact hco b x x'
          · exact he0.le
      _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, hcardV, Fintype.card_bool]; push_cast; ring
  unfold pot
  calc _ ≤ N * ((N - 1) * (2 * e₀)) + N * e₀ + 2 * (N * (N * e₀)) := add_le_add (add_le_add c1 c2) c3
    _ ≤ 5 * N ^ 2 * e₀ := by nlinarith [mul_pos hn he0, mul_pos (mul_pos hn hn) he0]

end Marginals.Factor
