module

public import OneFactorizations.ClusterExpansion.Bounds

@[expose] public section

/-!
# The cluster estimate

`E W φ = E_W[∏ φ_a(ξ_a)]` for power series `φ_a`. The hierarchy of the correlations is closed by
interpolating the covariance between a set `T` and its complement, by induction on `T` only.
-/

namespace OneFactorizations.ClusterExpansion

open Finset Set
open scoped Classical

noncomputable section

variable {N : ℕ} {ρ δ : ℝ}

/-- `E_W[∏ φ_a(ξ_a)]`, the `φ_a` given by their coefficients. -/
def E (W : Fin N → Fin N → ℂ) (φ : Fin N → ℕ → ℂ) : ℂ :=
  ∑' n : Fin N → ℕ, (∏ a, φ a (n a)) * haf W n

/-- Absolute convergence at weight `ρ`. -/
def Adm (ρ : ℝ) (f : ℕ → ℂ) : Prop := Summable fun m => ‖f m‖ * beta ρ m

/-- The derivative of a power series. -/
def der (f : ℕ → ℂ) : ℕ → ℂ := fun m => (m + 1) * f (m + 1)

lemma summable_pi_prod : ∀ {N : ℕ} (g : Fin N → ℕ → ℝ), (∀ a m, 0 ≤ g a m) →
    (∀ a, Summable (g a)) → Summable fun n : Fin N → ℕ => ∏ a, g a (n a) := by
  intro N
  induction N with
  | zero => intro g _ _; exact Summable.of_finite
  | succ N ih =>
    intro g h0 hs
    have h1 := Summable.mul_of_nonneg (hs 0)
      (ih (fun a => g a.succ) (fun a => h0 _) fun a => hs _) (h0 0)
      (fun n => prod_nonneg fun a _ => h0 _ _)
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) => ℕ).summable_iff]
    refine h1.congr fun x => ?_
    simp [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv]

lemma norm_term_le {W : Fin N → Fin N → ℂ} (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (φ : Fin N → ℕ → ℂ) (n : Fin N → ℕ) :
    ‖(∏ a, φ a (n a)) * haf W n‖ ≤ ∏ a, ‖φ a (n a)‖ * beta ρ (n a) := by
  rw [norm_mul, norm_prod, prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (haf_bound hδ hW hρ n) (prod_nonneg fun a _ => norm_nonneg _)

lemma summable_weights (hρ0 : 0 ≤ ρ) {φ : Fin N → ℕ → ℂ} (hφ : ∀ a, Adm ρ (φ a)) :
    Summable fun n : Fin N → ℕ => ∏ a, ‖φ a (n a)‖ * beta ρ (n a) :=
  summable_pi_prod (fun a m => ‖φ a m‖ * beta ρ m)
    (fun _ _ => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)) hφ

lemma E_summable {W : Fin N → Fin N → ℂ} (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) {φ : Fin N → ℕ → ℂ} (hφ : ∀ a, Adm ρ (φ a)) :
    Summable fun n : Fin N → ℕ => (∏ a, φ a (n a)) * haf W n :=
  Summable.of_norm_bounded (summable_weights ((Real.sqrt_nonneg _).trans hρ) hφ)
    (norm_term_le hδ hW hρ φ)

lemma Adm_single (ρ : ℝ) (k : ℕ) : Adm ρ (Pi.single k 1) := by
  refine summable_of_ne_finset_zero (s := {k}) fun m hm => ?_
  rw [Finset.mem_singleton] at hm
  simp [Pi.single_eq_of_ne hm]

/-- Expansion of one factor in monomials. -/
lemma E_split {W : Fin N → Fin N → ℂ} (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (φ : Fin N → ℕ → ℂ) (d : Fin N) (b : ℕ → ℂ)
    (hφ : ∀ a, a ≠ d → Adm ρ (φ a)) (hb : Adm ρ b) :
    E W (Function.update φ d b) = ∑' m, b m * E W (Function.update φ d (Pi.single m 1)) := by
  set R : (Fin N → ℕ) → ℂ := fun n => (∏ a ∈ univ.erase d, φ a (n a)) * haf W n with hR
  have hterm : ∀ (f : ℕ → ℂ) (n : Fin N → ℕ),
      (∏ a, Function.update φ d f a (n a)) * haf W n = f (n d) * R n := by
    intro f n
    rw [← mul_prod_erase _ _ (mem_univ d), Function.update_self, hR, mul_assoc]
    congr 2
    exact prod_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
  set F : ℕ → (Fin N → ℕ) → ℂ := fun m n => if n d = m then b m * R n else 0 with hF
  have hs : Summable (Function.uncurry F) := by
    have hinj : Function.Injective fun n : Fin N → ℕ => (n d, n) :=
      fun a b h => congrArg Prod.snd h
    rw [← hinj.summable_iff]
    · have h1 := E_summable hδ hW hρ (φ := Function.update φ d b) fun a => by
        by_cases ha : a = d
        · subst ha; simpa using hb
        · rw [Function.update_of_ne ha]; exact hφ a ha
      refine h1.congr fun n => ?_
      rw [hterm]
      simp [hF, Function.uncurry]
    · rintro ⟨m, n⟩ h
      have : n d ≠ m := fun e => h ⟨n, by simp [e]⟩
      simp [Function.uncurry, hF, this]
  have h1 : E W (Function.update φ d b) = ∑' n, ∑' m, F m n := by
    refine tsum_congr fun n => ?_
    rw [hterm, tsum_eq_single (n d) fun m hm => by simp [hF, Ne.symm hm]]
    simp [hF]
  rw [h1, Summable.tsum_comm hs]
  refine tsum_congr fun m => ?_
  unfold E
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [hterm]
  by_cases h : n d = m
  · simp [hF, h]
  · simp [hF, h]

/-! ## Interpolation -/

lemma Bd_Ws {W : Fin N → Fin N → ℂ} (hW : Bd W δ) (T : Finset (Fin N)) {s : ℝ} (hs : |s| ≤ 1) :
    Bd (Ws W T s) δ := by
  intro t
  set t' : Fin N → ℂ := fun a => if a ∈ T then t a else -t a with ht'
  have e : ∑ a, ∑ b, Ws W T s a b * (t a * t b) =
      (((1 + s) / 2 : ℝ) : ℂ) * ∑ a, ∑ b, W a b * (t a * t b) +
      (((1 - s) / 2 : ℝ) : ℂ) * ∑ a, ∑ b, W a b * (t' a * t' b) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold Ws
    simp only [ht']
    by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [ha, hb] <;> ring
  have hn : ∑ a, ‖t' a‖ ^ 2 = ∑ a, ‖t a‖ ^ 2 :=
    sum_congr rfl fun a _ => by simp only [ht']; split_ifs <;> simp
  rw [abs_le] at hs
  have h1 : (0 : ℝ) ≤ (1 + s) / 2 := by linarith
  have h2 : (0 : ℝ) ≤ (1 - s) / 2 := by linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1,
    Real.norm_of_nonneg h2]
  have h3 := mul_le_mul_of_nonneg_left (hW t) h1
  have h4 := mul_le_mul_of_nonneg_left (hW t') h2
  rw [hn] at h4
  refine (add_le_add h3 h4).trans_eq ?_
  ring

/-- `φ` differentiated at the two sites `c` and `d`. -/
def der2 (φ : Fin N → ℕ → ℂ) (c d : Fin N) : Fin N → ℕ → ℂ :=
  Function.update (Function.update φ c (der (φ c))) d (der (φ d))

lemma prod_der2 (φ : Fin N → ℕ → ℂ) {c d : Fin N} (hcd : c ≠ d) (m : Fin N → ℕ) :
    ∏ a, der2 φ c d a (m a) =
      (∏ a, φ a ((m + e1 c + e1 d) a)) * (m c + 1) * (m d + 1) := by
  have h : ∀ a, der2 φ c d a (m a) = φ a ((m + e1 c + e1 d) a) *
      (if a = c then (m c : ℂ) + 1 else 1) * (if a = d then (m d : ℂ) + 1 else 1) := by
    intro a
    unfold der2 der
    by_cases had : a = d
    · subst had
      simp [e1, hcd.symm, Pi.single_eq_of_ne hcd.symm, mul_comm]
    · rw [Function.update_of_ne had, if_neg had, mul_one]
      by_cases hac : a = c
      · subst hac
        simp [e1, Pi.single_eq_of_ne had, mul_comm]
      · simp [e1, Pi.single_eq_of_ne had, Pi.single_eq_of_ne hac, hac]
  simp only [h, prod_mul_distrib, Finset.prod_ite_eq']
  rw [if_pos (Finset.mem_univ c), if_pos (Finset.mem_univ d)]

lemma Adm_der2 {φ : Fin N → ℕ → ℂ} (h1 : ∀ a, Adm ρ (φ a)) (h2 : ∀ a, Adm ρ (der (φ a)))
    (c d a : Fin N) : Adm ρ (der2 φ c d a) := by
  unfold der2
  simp only [Function.update_apply]
  split_ifs
  exacts [h2 _, h2 _, h1 _]

lemma range_shift {c d : Fin N} (hcd : c ≠ d) (n : Fin N → ℕ) (hc : n c ≠ 0) (hd : n d ≠ 0) :
    ∃ m : Fin N → ℕ, m + e1 c + e1 d = n := by
  have h : (n - e1 d) c ≠ 0 := by simpa [e1, Pi.single_eq_of_ne hcd] using hc
  exact ⟨n - e1 d - e1 c, by rw [sub_add_e1 h, sub_add_e1 hd]⟩

lemma shift_inj (c d : Fin N) : Function.Injective fun m : Fin N → ℕ => m + e1 c + e1 d :=
  fun _ _ h => add_right_cancel (add_right_cancel h)

lemma shift_sub (c d : Fin N) (m : Fin N → ℕ) : m + e1 c + e1 d - e1 c - e1 d = m := by
  funext a; simp only [Pi.sub_apply, Pi.add_apply]; omega

lemma shift_c {c d : Fin N} (hcd : c ≠ d) (m : Fin N → ℕ) : (m + e1 c + e1 d) c = m c + 1 := by
  simp [e1, Pi.single_eq_of_ne hcd]

lemma shift_d {c d : Fin N} (hcd : c ≠ d) (m : Fin N → ℕ) : (m + e1 c + e1 d) d = m d + 1 := by
  simp [e1, Pi.single_eq_of_ne hcd.symm]

/-- The `s`-derivative of `E`. -/
lemma E_deriv {W : Fin N → Fin N → ℂ} (hsym : ∀ a b, W a b = W b a) (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (T : Finset (Fin N)) (φ : Fin N → ℕ → ℂ)
    (h1 : ∀ a, Adm ρ (φ a)) (h2 : ∀ a, Adm ρ (der (φ a))) :
    ContinuousOn (fun s => E (Ws W T s) φ) (Icc 0 1) ∧
      ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun s => E (Ws W T s) φ)
        (∑ c ∈ Tᶜ, ∑ d ∈ T, W c d * E (Ws W T s) (der2 φ c d)) s := by
  have hρ0 : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hρ
  have hne : ∀ c ∈ Tᶜ, ∀ d ∈ T, c ≠ d := fun c hc d hd e => Finset.mem_compl.1 hc (e ▸ hd)
  set P : (Fin N → ℕ) → ℂ := fun n => ∏ a, φ a (n a) with hP
  have hB : ∀ s : ℝ, |s| ≤ 1 → ∀ n, ‖P n * haf (Ws W T s) n‖ ≤
      ∏ a, ‖φ a (n a)‖ * beta ρ (n a) :=
    fun s hs n => norm_term_le hδ (Bd_Ws hW T hs) hρ φ n
  refine ⟨?_, fun s hs => ?_⟩
  · refine continuousOn_tsum (fun n => ?_) (summable_weights hρ0 h1) fun n s hs => ?_
    · refine (continuous_const.mul ?_).continuousOn
      exact continuous_iff_continuousAt.2 fun s => (hasDerivAt_haf hsym T n s).continuousAt
    · exact hB s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) n
  -- the dominating series
  set g : Fin N → Fin N → (Fin N → ℕ) → ℝ :=
    fun c d n => ‖P n‖ * n c * n d * ∏ a, beta ρ ((n - e1 c - e1 d) a) with hg
  have hgs : ∀ c ∈ Tᶜ, ∀ d ∈ T, Summable (g c d) := by
    intro c hc d hd
    rw [← (shift_inj c d).summable_iff]
    · refine (summable_weights hρ0 (Adm_der2 h1 h2 c d)).congr fun m => ?_
      have e : ‖∏ a, der2 φ c d a (m a)‖ = ‖P (m + e1 c + e1 d)‖ * (m c + 1) * (m d + 1) := by
        rw [prod_der2 φ (hne c hc d hd), norm_mul, norm_mul]
        congr 2 <;> exact_mod_cast Complex.norm_natCast _
      rw [prod_mul_distrib, ← norm_prod, e]
      simp only [Function.comp_apply, hg]
      rw [shift_sub, shift_c (hne c hc d hd), shift_d (hne c hc d hd)]
      push_cast
      ring
    · intro n hn
      by_cases h : n c = 0 ∨ n d = 0
      · rcases h with h | h <;> simp [hg, h]
      · rw [not_or] at h
        exact absurd (range_shift (hne c hc d hd) n h.1 h.2) hn
  have habs : ∀ y ∈ Ioo (-1 : ℝ) 1, |y| ≤ 1 := fun y hy => by
    rw [abs_le]; exact ⟨hy.1.le, hy.2.le⟩
  set D : (Fin N → ℕ) → ℝ → ℂ := fun n y =>
    ∑ c ∈ Tᶜ, ∑ d ∈ T, W c d * (P n * n c * n d * haf (Ws W T y) (n - e1 c - e1 d)) with hD
  have hder : HasDerivAt (fun s => ∑' n, P n * haf (Ws W T s) n) (∑' n, D n s) s := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-1 : ℝ) 1)
      (u := fun n => ∑ c ∈ Tᶜ, ∑ d ∈ T, ‖W c d‖ * g c d n)
      (summable_sum fun c hc => summable_sum fun d hd => (hgs c hc d hd).mul_left _)
      isOpen_Ioo isPreconnected_Ioo (fun n y _ => ?_) (fun n y hy => ?_) (y₀ := 0)
      (by constructor <;> norm_num) (E_summable hδ (Bd_Ws hW T (by simp)) hρ h1) hs
    · refine ((hasDerivAt_haf hsym T n y).const_mul (P n)).congr_deriv ?_
      simp only [hD, mul_sum]
      exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
    · refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, hg]
      exact mul_le_mul_of_nonneg_left (haf_bound hδ (Bd_Ws hW T (habs y hy)) hρ _)
        (by positivity)
  refine hder.congr_deriv ?_
  have hsum : ∀ c ∈ Tᶜ, ∀ d ∈ T,
      Summable fun n => P n * n c * n d * haf (Ws W T s) (n - e1 c - e1 d) := by
    intro c hc d hd
    refine Summable.of_norm_bounded (hgs c hc d hd) fun n => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, hg]
    exact mul_le_mul_of_nonneg_left (haf_bound hδ (Bd_Ws hW T (habs s hs)) hρ _) (by positivity)
  simp only [hD]
  rw [Summable.tsum_finsetSum fun c hc => summable_sum fun d hd => (hsum c hc d hd).mul_left _]
  refine sum_congr rfl fun c hc => ?_
  rw [Summable.tsum_finsetSum fun d hd => (hsum c hc d hd).mul_left _]
  refine sum_congr rfl fun d hd => ?_
  rw [tsum_mul_left]
  congr 1
  unfold E
  rw [← (shift_inj c d).tsum_eq]
  · refine tsum_congr fun m => ?_
    rw [shift_sub, shift_c (hne c hc d hd), shift_d (hne c hc d hd),
      prod_der2 φ (hne c hc d hd)]
    simp only [hP, Nat.cast_add, Nat.cast_one]
  · intro n hn
    rw [Function.mem_support] at hn
    by_cases h : n c = 0 ∨ n d = 0
    · rcases h with h | h <;> simp [h] at hn
    · rw [not_or] at h
      exact range_shift (hne c hc d hd) n h.1 h.2

/-! ## The induction -/

/-- The site functions: `u` on `T`, the monomial `ξ^{k_a}` elsewhere. -/
def phi (u : ℕ → ℂ) (T : Finset (Fin N)) (k : Fin N → ℕ) : Fin N → ℕ → ℂ :=
  fun a => if a ∈ T then u else Pi.single (k a) 1

/-- `Ξ(T) = E_Γ ∏_{a ∈ T} u(ξ_a)`. -/
def Xi (Γ : Fin N → Fin N → ℂ) (u : ℕ → ℂ) (T : Finset (Fin N)) : ℂ := E Γ (phi u T 0)

/-- The weight of the marked sites. -/
def wt (ρ : ℝ) (T : Finset (Fin N)) (k : Fin N → ℕ) (l : Fin N → ℝ) : ℝ :=
  ∏ a ∈ Tᶜ, beta ρ (k a) * (1 + l a) ^ k a

/-- The covariances reachable from `Γ` which agree with `Γ` on `T`. -/
structure Good (Γ : Fin N → Fin N → ℂ) (δ : ℝ) (W : Fin N → Fin N → ℂ) (T : Finset (Fin N)) :
    Prop where
  symm : ∀ a b, W a b = W b a
  bd : Bd W δ
  le : ∀ a b, ‖W a b‖ ≤ ‖Γ a b‖
  eq : ∀ a ∈ T, ∀ b ∈ T, W a b = Γ a b

/-- The data and the smallness conditions. -/
structure Setup (N : ℕ) where
  Γ : Fin N → Fin N → ℂ
  u : ℕ → ℂ
  δ : ℝ
  ρ : ℝ
  L : ℝ
  B : ℝ
  θ : ℝ
  symm : ∀ a b, Γ a b = Γ b a
  bd : Bd Γ δ
  δ_pos : 0 < δ
  ρ_ge : Real.sqrt (Real.exp 1 * δ) ≤ ρ
  ρ_pos : 0 < ρ
  row : ∀ c, ∑ d, ‖Γ c d‖ ≤ L
  u_zero : u 0 = 1
  u_sum : Summable fun m => ‖u m‖ * beta ρ m * 2 ^ m
  b_sum : Summable fun m => ‖der u m‖ * beta ρ m * 2 ^ m
  b_adm : Adm ρ (der (der u))
  u_small : ∑' m, ‖u m - (Pi.single 0 1 : ℕ → ℂ) m‖ * beta ρ m * 2 ^ m ≤ θ
  θ_le : θ ≤ 1 / 2
  b_small : ∑' m, ‖der u m‖ * beta ρ m * 2 ^ m ≤ B
  LB : 2 * L * B ≤ ρ

namespace Setup

variable (S : Setup N)

lemma adm_of_two {f : ℕ → ℂ} (h : Summable fun m => ‖f m‖ * beta S.ρ m * 2 ^ m) :
    Adm S.ρ f :=
  h.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (beta_nonneg S.ρ_pos.le _)) fun m =>
    le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (beta_nonneg S.ρ_pos.le _))
      (one_le_pow₀ one_le_two)

lemma adm_u : Adm S.ρ S.u := S.adm_of_two S.u_sum

lemma adm_b : Adm S.ρ (der S.u) := S.adm_of_two S.b_sum

lemma adm_der_single (k : ℕ) : Adm S.ρ (der (Pi.single k 1)) := by
  refine summable_of_ne_finset_zero (s := range k) fun m hm => ?_
  rw [Finset.mem_range, not_lt] at hm
  have : m + 1 ≠ k := by omega
  simp [der, Pi.single_eq_of_ne this]

lemma adm_phi (T : Finset (Fin N)) (k : Fin N → ℕ) (a : Fin N) : Adm S.ρ (phi S.u T k a) := by
  unfold phi; split_ifs
  exacts [S.adm_u, Adm_single _ _]

lemma adm_der_phi (T : Finset (Fin N)) (k : Fin N → ℕ) (a : Fin N) :
    Adm S.ρ (der (phi S.u T k a)) := by
  unfold phi; split_ifs
  exacts [S.adm_b, S.adm_der_single _]

lemma good_self (T : Finset (Fin N)) : Good S.Γ S.δ S.Γ T :=
  ⟨S.symm, S.bd, fun _ _ => le_rfl, fun _ _ _ _ => rfl⟩

/-- The two statements proved together. -/
def Bound (T : Finset (Fin N)) : Prop :=
  ∀ (W : Fin N → Fin N → ℂ) (k : Fin N → ℕ) (l : Fin N → ℝ), Good S.Γ S.δ W T →
    (∀ a, 0 ≤ l a) → (∀ c ∉ T, ∀ d ∈ T, ‖W c d‖ ≤ l c * ‖S.Γ c d‖) →
    ‖E W (phi S.u T k)‖ ≤ ‖Xi S.Γ S.u T‖ * wt S.ρ T k l

/-- Removing one site changes `Ξ` by a small relative amount. -/
lemma ratio (T : Finset (Fin N)) (a : Fin N) (ha : a ∈ T) (h : S.Bound (T.erase a)) :
    ‖Xi S.Γ S.u T - Xi S.Γ S.u (T.erase a)‖ ≤ S.θ * ‖Xi S.Γ S.u (T.erase a)‖ := by
  set T' := T.erase a with hT'
  have haT : a ∉ T' := Finset.notMem_erase _ _
  set φ := phi S.u T' 0 with hφ
  have e1' : phi S.u T 0 = Function.update φ a S.u := by
    funext x
    by_cases hx : x = a
    · subst hx; simp [phi, ha]
    · rw [Function.update_of_ne hx]; simp [hφ, phi, hT', hx]
  have e2 : ∀ m, Function.update φ a (Pi.single m 1) = phi S.u T' (Pi.single a m) := by
    intro m
    funext x
    by_cases hx : x = a
    · subst hx; simp [phi, haT]
    · rw [Function.update_of_ne hx]; simp [hφ, phi, Pi.single_eq_of_ne hx]
  set C : ℕ → ℂ := fun m => E S.Γ (phi S.u T' (Pi.single a m)) with hC
  have hC0 : C 0 = Xi S.Γ S.u T' := by simp [hC, Xi]
  have hCle : ∀ m, ‖C m‖ ≤ ‖Xi S.Γ S.u T'‖ * (beta S.ρ m * 2 ^ m) := by
    intro m
    refine (h S.Γ (Pi.single a m) (fun _ => 1) (S.good_self _) (fun _ => zero_le_one)
      (fun c _ d _ => by rw [one_mul])).trans_eq ?_
    congr 1
    unfold wt
    rw [prod_eq_single a]
    · simp [one_add_one_eq_two]
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx, beta_zero]
    · exact fun hc => absurd (Finset.mem_compl.2 haT) hc
  have hsplit : Xi S.Γ S.u T = ∑' m, S.u m * C m := by
    unfold Xi
    rw [e1', E_split S.δ_pos S.bd S.ρ_ge φ a S.u (fun x _ => S.adm_phi _ _ x) S.adm_u]
    exact tsum_congr fun m => by rw [e2]
  have hsum : Summable fun m => S.u m * C m := by
    refine Summable.of_norm_bounded (S.u_sum.mul_left ‖Xi S.Γ S.u T'‖) fun m => ?_
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hCle m) (norm_nonneg _)).trans_eq ?_
    ring
  have h0 : Xi S.Γ S.u T' = ∑' m, (Pi.single 0 1 : ℕ → ℂ) m * C m := by
    rw [tsum_eq_single 0 fun m hm => by simp [Pi.single_eq_of_ne hm]]
    simp [hC0]
  have h0s : Summable fun m => (Pi.single 0 1 : ℕ → ℂ) m * C m :=
    summable_of_ne_finset_zero (s := {0}) fun m hm => by
      rw [Finset.mem_singleton] at hm
      simp [Pi.single_eq_of_ne hm]
  have hd : Summable fun m => ‖S.u m - (Pi.single 0 1 : ℕ → ℂ) m‖ * beta S.ρ m * 2 ^ m := by
    refine (summable_nat_add_iff 1).1 (((summable_nat_add_iff 1).2 S.u_sum).congr fun m => ?_)
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero m), sub_zero]
  have hdiff : Xi S.Γ S.u T - Xi S.Γ S.u T' =
      ∑' m, (S.u m - (Pi.single 0 1 : ℕ → ℂ) m) * C m := by
    conv_lhs => rw [hsplit, h0]
    rw [← Summable.tsum_sub hsum h0s]
    exact tsum_congr fun m => by ring
  rw [hdiff]
  refine (tsum_of_norm_bounded (hd.hasSum.mul_right ‖Xi S.Γ S.u T'‖) fun m => ?_).trans
    (mul_le_mul_of_nonneg_right S.u_small (norm_nonneg _))
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hCle m) (norm_nonneg _)).trans_eq ?_
  ring

lemma hasDerivAt_wt (T : Finset (Fin N)) (k : Fin N → ℕ) (l : Fin N → ℝ) (hl : ∀ a, 0 ≤ l a)
    (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun s => wt S.ρ T k fun a => s * l a)
      (∑ c ∈ Tᶜ, (wt S.ρ T k fun a => s * l a) * (k c * l c / (1 + s * l c))) s := by
  have h : ∀ a ∈ Tᶜ, HasDerivAt (fun s => beta S.ρ (k a) * (1 + s * l a) ^ k a)
      (beta S.ρ (k a) * (k a * (1 + s * l a) ^ (k a - 1) * l a)) s := by
    intro a _
    have h1 : HasDerivAt (fun s => 1 + s * l a) (l a) s := by
      simpa using ((hasDerivAt_id s).mul_const (l a)).const_add 1
    exact (h1.pow (k a)).const_mul _
  refine (HasDerivAt.fun_finsetProd h).congr_deriv (sum_congr rfl fun c hc => ?_)
  unfold wt
  rw [← prod_erase_mul _ _ hc, smul_eq_mul]
  have h1 : 0 < 1 + s * l c := by have := mul_nonneg hs (hl c); linarith
  rcases Nat.eq_zero_or_pos (k c) with h0 | h0
  · simp [h0]
  · have e : (1 + s * l c) ^ k c = (1 + s * l c) ^ (k c - 1) * (1 + s * l c) := by
      rw [← pow_succ]; congr 1; omega
    rw [e]
    field_simp

lemma bound_step (T : Finset (Fin N)) (IH : ∀ d ∈ T, S.Bound (T.erase d))
    (hX : ∀ d ∈ T, ‖Xi S.Γ S.u (T.erase d)‖ ≤ 2 * ‖Xi S.Γ S.u T‖) : S.Bound T := by
  intro W k l hW hl hc
  have hρ0 := S.ρ_pos
  set X := ‖Xi S.Γ S.u T‖ with hXd
  set F : ℝ → ℝ := fun s => wt S.ρ T k fun a => s * l a with hF
  have hFnn : ∀ s, 0 ≤ s → 0 ≤ F s := fun s hs => prod_nonneg fun a _ =>
    mul_nonneg (beta_nonneg hρ0.le _) (pow_nonneg (by have := mul_nonneg hs (hl a); linarith) _)
  set f : ℝ → ℂ := fun s => E (Ws W T s) (phi S.u T k) - E (Ws W T 0) (phi S.u T k) with hf
  obtain ⟨hcont, hder⟩ := E_deriv hW.symm S.δ_pos hW.bd S.ρ_ge T (phi S.u T k)
    (S.adm_phi T k) (S.adm_der_phi T k)
  -- each term of the derivative
  have hterm : ∀ s ∈ Ico (0 : ℝ) 1, ∀ c ∈ Tᶜ, ∀ d ∈ T,
      ‖E (Ws W T s) (der2 (phi S.u T k) c d)‖ ≤
        2 * X * S.B / S.ρ * (F s * (k c / (1 + s * l c))) := by
    intro s hs c hcT d hd
    have hcT' : c ∉ T := Finset.mem_compl.1 hcT
    have hcd : c ≠ d := fun e => hcT' (e ▸ hd)
    have hs1 : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hB : 0 ≤ S.B := le_trans (tsum_nonneg fun m =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hρ0.le _)) (by positivity)) S.b_small
    have hpos : 0 < 1 + s * l c := by have := mul_nonneg hs.1 (hl c); linarith
    have hFs := hFnn s hs.1
    rcases Nat.eq_zero_or_pos (k c) with h0 | h0
    · have : der2 (phi S.u T k) c d c = 0 := by
        unfold der2
        rw [Function.update_of_ne hcd, Function.update_self]
        funext m
        simp [der, phi, hcT', h0]
      have : E (Ws W T s) (der2 (phi S.u T k) c d) = 0 := by
        unfold E
        refine (tsum_congr fun n => ?_).trans tsum_zero
        rw [prod_eq_zero (mem_univ c) (by rw [this]; rfl), zero_mul]
      rw [this, norm_zero]
      simp [h0]
    obtain ⟨j, hj⟩ : ∃ j, k c = j + 1 := ⟨k c - 1, by omega⟩
    set T' := T.erase d with hT'
    have hdT' : d ∉ T' := Finset.notMem_erase _ _
    have hcT'' : c ∉ T' := fun h => hcT' (mem_of_mem_erase h)
    set k' : ℕ → Fin N → ℕ := fun m => Function.update (Function.update k c j) d m with hk'
    set φ := der2 (phi S.u T k) c d with hφ
    have hφd : φ d = der S.u := by
      rw [hφ, der2, Function.update_self]; simp [phi, hd]
    have hφc : φ c = fun m => (k c : ℂ) * (Pi.single j 1 : ℕ → ℂ) m := by
      rw [hφ, der2, Function.update_of_ne hcd, Function.update_self]
      funext m
      simp only [der, phi, if_neg hcT']
      by_cases hm : m = j
      · subst hm; simp [hj]
      · rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne (by omega), mul_zero, mul_zero]
    have hφo : ∀ x, x ≠ c → x ≠ d → φ x = phi S.u T k x := by
      intro x h1 h2
      rw [hφ, der2, Function.update_of_ne h2, Function.update_of_ne h1]
    have eφ : ∀ m, E (Ws W T s) (Function.update φ d (Pi.single m 1)) =
        (k c : ℂ) * E (Ws W T s) (phi S.u T' (k' m)) := by
      intro m
      unfold E
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [← mul_assoc]
      congr 1
      have h1 : ∀ x, Function.update φ d (Pi.single m 1) x (n x) =
          (if x = c then (k c : ℂ) else 1) * phi S.u T' (k' m) x (n x) := by
        intro x
        by_cases hxd : x = d
        · subst hxd
          rw [Function.update_self, if_neg hcd.symm, one_mul]
          simp [phi, hdT', hk']
        rw [Function.update_of_ne hxd]
        by_cases hxc : x = c
        · subst hxc
          rw [hφc, if_pos rfl]
          simp [phi, hcT'', hk', hxd]
        · rw [hφo x hxc hxd, if_neg hxc, one_mul]
          simp [phi, hT', hk', hxd, hxc]
      simp only [h1, prod_mul_distrib, Finset.prod_ite_eq']
      rw [if_pos (Finset.mem_univ c)]
    have hsplit : E (Ws W T s) φ = ∑' m, der S.u m * E (Ws W T s) (Function.update φ d
        (Pi.single m 1)) := by
      conv_lhs => rw [← Function.update_eq_self d φ, hφd]
      refine E_split S.δ_pos (Bd_Ws hW.bd T hs1) S.ρ_ge φ d _ (fun x hx => ?_) S.adm_b
      by_cases hxc : x = c
      · subst hxc
        rw [hφc]
        refine summable_of_ne_finset_zero (s := {j}) fun m hm => ?_
        rw [Finset.mem_singleton] at hm
        simp [Pi.single_eq_of_ne hm]
      · rw [hφo x hxc hx]; exact S.adm_phi _ _ _
    set l' : Fin N → ℝ := Function.update (fun a => s * l a) d 1 with hl'
    have hgood : Good S.Γ S.δ (Ws W T s) T' := by
      refine ⟨Ws_symm hW.symm _ _, Bd_Ws hW.bd T hs1, fun a b => ?_, fun a ha b hb => ?_⟩
      · refine le_trans ?_ (hW.le a b)
        unfold Ws
        rw [norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        split_ifs
        · simp
        · rwa [Complex.norm_real, Real.norm_eq_abs]
      · have h1 := mem_of_mem_erase ha
        have h2 := mem_of_mem_erase hb
        rw [Ws, if_pos (iff_of_true h1 h2), one_mul, hW.eq a h1 b h2]
    have hl'0 : ∀ a, 0 ≤ l' a := by
      intro a
      rw [hl', Function.update_apply]
      split_ifs
      exacts [zero_le_one, mul_nonneg hs.1 (hl a)]
    have hcp : ∀ a ∉ T', ∀ b ∈ T', ‖Ws W T s a b‖ ≤ l' a * ‖S.Γ a b‖ := by
      intro a ha b hb
      have hbT := mem_of_mem_erase hb
      by_cases had : a = d
      · subst had
        rw [hl', Function.update_self, one_mul]
        exact hgood.le _ _
      have haT : a ∉ T := fun h => ha (mem_erase.2 ⟨had, h⟩)
      rw [hl', Function.update_of_ne had, Ws, if_neg (by simp [haT, hbT]), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hs.1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc a haT b hbT) hs.1
    have hwt : ∀ m, (k c : ℝ) * wt S.ρ T' (k' m) l' ≤
        (beta S.ρ m * 2 ^ m) * (F s * (k c / (1 + s * l c))) / S.ρ := by
      intro m
      have hcompl : T'ᶜ = insert d Tᶜ := by rw [hT', compl_erase]
      have hdc : d ∉ Tᶜ := by simpa using hd
      set R := ∏ a ∈ Tᶜ.erase c, beta S.ρ (k a) * (1 + s * l a) ^ k a with hR
      have hR0 : 0 ≤ R := prod_nonneg fun a _ => mul_nonneg (beta_nonneg hρ0.le _)
        (pow_nonneg (by have := mul_nonneg hs.1 (hl a); linarith) _)
      have h1 : wt S.ρ T' (k' m) l' = (beta S.ρ m * 2 ^ m) *
          (beta S.ρ j * (1 + s * l c) ^ j * R) := by
        unfold wt
        rw [hcompl, prod_insert hdc, ← mul_prod_erase _ _ hcT]
        have e1' : k' m d = m := by simp [hk']
        have e2 : l' d = 1 := by simp [hl']
        have e3 : k' m c = j := by simp [hk', hcd]
        have e4 : l' c = s * l c := by simp [hl', hcd]
        rw [e1', e2, e3, e4, one_add_one_eq_two, hR]
        congr 2
        refine prod_congr rfl fun a ha => ?_
        have hac := ne_of_mem_erase ha
        have had : a ≠ d := fun e => hdc (e ▸ mem_of_mem_erase ha)
        simp [hk', hl', hac, had]
      have h2 : F s = beta S.ρ (j + 1) * (1 + s * l c) ^ (j + 1) * R := by
        simp only [hF, wt]
        rw [← mul_prod_erase _ _ hcT, hj]
      have hsq : (1 : ℝ) ≤ Real.sqrt (j + 1) :=
        Real.one_le_sqrt.2 (le_add_of_nonneg_left (Nat.cast_nonneg _))
      have h3 : F s * (k c / (1 + s * l c)) =
          (beta S.ρ j * (1 + s * l c) ^ j * R) * (S.ρ * Real.sqrt (j + 1) * k c) := by
        rw [h2, beta_succ, pow_succ]
        field_simp
      rw [h1, h3, le_div_iff₀ hρ0]
      set Q := beta S.ρ j * (1 + s * l c) ^ j * R with hQ
      have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (beta_nonneg hρ0.le _)
        (pow_nonneg hpos.le _)) hR0
      have h4 : 0 ≤ (beta S.ρ m * 2 ^ m) * Q * (S.ρ * k c) :=
        mul_nonneg (mul_nonneg (mul_nonneg (beta_nonneg hρ0.le _) (by positivity)) hQ0)
          (mul_nonneg hρ0.le (Nat.cast_nonneg _))
      have h5 := mul_le_mul_of_nonneg_left hsq h4
      linear_combination h5
    have hbnd : ∀ m, ‖der S.u m * E (Ws W T s) (Function.update φ d (Pi.single m 1))‖ ≤
        (‖der S.u m‖ * beta S.ρ m * 2 ^ m) *
          (2 * X / S.ρ * (F s * (k c / (1 + s * l c)))) := by
      intro m
      rw [norm_mul, eφ, norm_mul, Complex.norm_natCast]
      have h1 := IH d hd (Ws W T s) (k' m) l' hgood hl'0 hcp
      have h2 := hwt m
      have h3 := hX d hd
      have h4 : 0 ≤ wt S.ρ T' (k' m) l' := prod_nonneg fun a _ =>
        mul_nonneg (beta_nonneg hρ0.le _) (pow_nonneg (by have := hl'0 a; linarith) _)
      have h5 : (k c : ℝ) * ‖E (Ws W T s) (phi S.u T' (k' m))‖ ≤
          (2 * X) * ((beta S.ρ m * 2 ^ m) * (F s * (k c / (1 + s * l c))) / S.ρ) := by
        refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h3 h4))
          (Nat.cast_nonneg _)).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      refine (mul_le_mul_of_nonneg_left h5 (norm_nonneg _)).trans_eq ?_
      ring
    rw [hsplit]
    refine (tsum_of_norm_bounded (S.b_sum.hasSum.mul_right _) hbnd).trans ?_
    have h6 : 0 ≤ 2 * X / S.ρ * (F s * (k c / (1 + s * l c))) := by
      have := hpos.le
      positivity
    refine (mul_le_mul_of_nonneg_right S.b_small h6).trans_eq ?_
    ring
  -- the derivative of `f` is bounded by that of the weight
  have key : ‖f 1‖ ≤ X * (F 1 - F 0) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
      (f := f) (f' := fun s => ∑ c ∈ Tᶜ, ∑ d ∈ T, W c d *
        E (Ws W T s) (der2 (phi S.u T k) c d))
      (B := fun s => X * (F s - F 0))
      (B' := fun s => X * ∑ c ∈ Tᶜ, F s * (k c * l c / (1 + s * l c)))
      (hcont.sub continuousOn_const) (fun s hs => ?_) (by simp [hf]) ?_ (fun s hs => ?_)
      (fun s hs => ?_) (right_mem_Icc.2 zero_le_one)
    · exact ((hder s ⟨by linarith [hs.1], hs.2⟩).sub_const _).hasDerivWithinAt
    · exact fun s hs => (((S.hasDerivAt_wt T k l hl s hs.1).sub_const _).const_mul
        X).continuousAt.continuousWithinAt
    · exact (((S.hasDerivAt_wt T k l hl s hs.1).sub_const _).const_mul X).hasDerivWithinAt
    · rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun c hcT => ?_)
      have hcT' : c ∉ T := Finset.mem_compl.1 hcT
      have hpos : 0 < 1 + s * l c := by have := mul_nonneg hs.1 (hl c); linarith
      set V := F s * (k c / (1 + s * l c)) with hV
      have hV0 : 0 ≤ V := mul_nonneg (hFnn s hs.1) (div_nonneg (Nat.cast_nonneg _) hpos.le)
      have hB : 0 ≤ S.B := le_trans (tsum_nonneg fun m =>
        mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hρ0.le _)) (by positivity)) S.b_small
      have h1 : ‖∑ d ∈ T, W c d * E (Ws W T s) (der2 (phi S.u T k) c d)‖ ≤
          (∑ d ∈ T, ‖S.Γ c d‖) * (l c * (2 * X * S.B / S.ρ * V)) := by
        rw [sum_mul]
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
        rw [norm_mul]
        refine (mul_le_mul (hc c hcT' d hd) (hterm s hs c hcT d hd) (norm_nonneg _)
          (mul_nonneg (hl c) (norm_nonneg _))).trans_eq ?_
        ring
      have h2 : ∑ d ∈ T, ‖S.Γ c d‖ ≤ S.L :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => norm_nonneg _).trans (S.row c)
      have h3 : 0 ≤ l c * (2 * X * S.B / S.ρ * V) :=
        mul_nonneg (hl c) (mul_nonneg (div_nonneg (by positivity) hρ0.le) hV0)
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 h3).trans ?_)
      have h4 : 2 * S.L * S.B / S.ρ ≤ 1 := (div_le_one hρ0).2 S.LB
      have h5 : 0 ≤ X * (l c * V) := mul_nonneg (norm_nonneg _) (mul_nonneg (hl c) hV0)
      calc S.L * (l c * (2 * X * S.B / S.ρ * V))
          = (2 * S.L * S.B / S.ρ) * (X * (l c * V)) := by ring
        _ ≤ 1 * (X * (l c * V)) := mul_le_mul_of_nonneg_right h4 h5
        _ = X * (F s * (k c * l c / (1 + s * l c))) := by rw [hV]; ring
  -- at `s = 0` the marked sites are independent of `T`
  have h0 : E (Ws W T 0) (phi S.u T k) = Xi S.Γ S.u T * haf (Ws W T 0) (rst Tᶜ k) := by
    have hsym0 := Ws_symm hW.symm T 0
    have hblock : ∀ a b, ¬(a ∈ T ↔ b ∈ T) → Ws W T 0 a b = 0 := fun a b h => by
      simp [Ws, h]
    have hsupp : ∀ (j n : Fin N → ℕ), ∏ a, phi S.u T j a (n a) ≠ 0 → rst Tᶜ n = rst Tᶜ j := by
      intro j n h
      funext a
      unfold rst
      split_ifs with ha
      · have h1 := prod_ne_zero_iff.1 h a (mem_univ a)
        rw [phi, if_neg (Finset.mem_compl.1 ha)] at h1
        by_contra h2
        exact h1 (Pi.single_eq_of_ne h2 _)
      · rfl
    have hXi : Xi S.Γ S.u T = E (Ws W T 0) (phi S.u T 0) := by
      have e : ∀ n : Fin N → ℕ, (∏ a, phi S.u T 0 a (n a)) * haf S.Γ n =
          (∏ a, phi S.u T 0 a (n a)) * haf (Ws W T 0) n := by
        intro n
        by_cases h : ∏ a, phi S.u T 0 a (n a) = 0
        · rw [h, zero_mul, zero_mul]
        have hn : ∀ a ∉ T, n a = 0 := fun a ha => by
          have h2 := congrFun (hsupp 0 n h) a
          rw [rst, rst, if_pos (Finset.mem_compl.2 ha), if_pos (Finset.mem_compl.2 ha)] at h2
          exact h2
        have hag : ∀ a ∈ T, ∀ b ∈ T, S.Γ a b = Ws W T 0 a b := fun a ha b hb => by
          rw [Ws, if_pos (iff_of_true ha hb), one_mul, hW.eq a ha b hb]
        rw [haf_congr S.Γ (Ws W T 0) S.symm hsym0 T hag n hn]
      exact tsum_congr e
    set v : Fin N → ℕ := rst Tᶜ k with hv
    have hvT : ∀ a ∈ T, v a = 0 := fun a ha => by simp [hv, rst, ha]
    have hsub : ∀ n : Fin N → ℕ, (∀ a ∉ T, n a = 0) →
        rst T (n + v) = n ∧ rst Tᶜ (n + v) = v ∧
          ∏ a, phi S.u T k a ((n + v) a) = ∏ a, phi S.u T 0 a (n a) := by
      intro n hn
      refine ⟨?_, ?_, prod_congr rfl fun a _ => ?_⟩
      · funext a
        by_cases ha : a ∈ T
        · simp [rst, ha, hvT a ha]
        · simp [rst, ha, hn a ha]
      · funext a
        by_cases ha : a ∈ T
        · simp [rst, ha, hvT a ha]
        · simp [rst, ha, hn a ha, hv]
      · by_cases ha : a ∈ T
        · simp [phi, ha, hvT a ha]
        · have e1' : v a = k a := by simp [hv, rst, ha]
          simp [phi, ha, hn a ha, e1', Pi.single_apply]
    have hn0 : ∀ n : Fin N → ℕ, (∏ a, phi S.u T 0 a (n a)) * haf (Ws W T 0) n ≠ 0 →
        ∀ a ∉ T, n a = 0 := by
      intro n h a ha
      have := congrFun (hsupp 0 n (left_ne_zero_of_mul h)) a
      simpa [rst, ha] using this
    rw [hXi]
    unfold E
    rw [← tsum_mul_right]
    refine tsum_eq_tsum_of_ne_zero_bij (fun x => (x : Fin N → ℕ) + v) ?_ ?_ ?_
    · intro x y h
      exact Subtype.ext (add_right_cancel h)
    · intro n hn
      rw [Function.mem_support] at hn
      have h1 := hsupp k n (left_ne_zero_of_mul hn)
      have h2 : ∀ a ∉ T, rst T n a = 0 := fun a ha => by simp [rst, ha]
      have h3 : rst T n + v = n := by
        funext a
        by_cases ha : a ∈ T
        · simp [rst, ha, hvT a ha]
        · have := congrFun h1 a
          simp only [rst, Finset.mem_compl, ha, not_false_eq_true, if_true] at this
          simp [rst, ha, hv, this]
      obtain ⟨-, -, hp⟩ := hsub _ h2
      rw [h3] at hp
      have hf1 : haf (Ws W T 0) n = haf (Ws W T 0) (rst T n) * haf (Ws W T 0) v := by
        have := haf_factor _ hsym0 T hblock n
        rwa [h1] at this
      refine ⟨⟨rst T n, ?_⟩, h3⟩
      rw [Function.mem_support]
      intro hz
      apply hn
      rw [hp, hf1, ← mul_assoc, hz]
    · rintro ⟨n, hn⟩
      rw [Function.mem_support] at hn
      have h1 := hn0 n (left_ne_zero_of_mul hn)
      obtain ⟨e1', e2, e3⟩ := hsub n h1
      have hf1 : haf (Ws W T 0) (n + v) = haf (Ws W T 0) n * haf (Ws W T 0) v := by
        have := haf_factor _ hsym0 T hblock (n + v)
        rwa [e1', e2] at this
      simp only
      rw [e3, hf1, mul_assoc]
  have hF0 : F 0 = ∏ a ∈ Tᶜ, beta S.ρ (k a) := by
    simp [hF, wt]
  have hhaf : ‖haf (Ws W T 0) (rst Tᶜ k)‖ ≤ F 0 := by
    refine (haf_bound S.δ_pos (Bd_Ws hW.bd T (by simp)) S.ρ_ge _).trans_eq ?_
    rw [hF0, ← prod_mul_prod_compl T]
    rw [prod_eq_one, one_mul]
    · exact prod_congr rfl fun a ha => by simp [rst, ha]
    · intro a ha
      simp [rst, ha, beta_zero]
  have hF1 : F 1 = wt S.ρ T k l := by simp [hF]
  have h1 : E W (phi S.u T k) = f 1 + E (Ws W T 0) (phi S.u T k) := by
    simp [hf, Ws_one]
  have h2 : ‖E (Ws W T 0) (phi S.u T k)‖ ≤ X * F 0 := by
    rw [h0, norm_mul]
    exact mul_le_mul_of_nonneg_left hhaf (norm_nonneg _)
  rw [h1, ← hF1]
  refine (norm_add_le _ _).trans ((add_le_add key h2).trans_eq ?_)
  ring

/-- The main induction. -/
lemma main (T : Finset (Fin N)) : Xi S.Γ S.u T ≠ 0 ∧ S.Bound T := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    have hr : ∀ a ∈ T, ‖Xi S.Γ S.u T - Xi S.Γ S.u (T.erase a)‖ ≤
        1 / 2 * ‖Xi S.Γ S.u (T.erase a)‖ := fun a ha =>
      (S.ratio T a ha (ih _ (erase_ssubset ha)).2).trans
        (mul_le_mul_of_nonneg_right S.θ_le (norm_nonneg _))
    have hX : ∀ a ∈ T, ‖Xi S.Γ S.u (T.erase a)‖ ≤ 2 * ‖Xi S.Γ S.u T‖ := by
      intro a ha
      have h1 := hr a ha
      have h2 := norm_sub_norm_le (Xi S.Γ S.u (T.erase a)) (Xi S.Γ S.u T)
      rw [norm_sub_rev] at h2
      linarith
    refine ⟨?_, S.bound_step T (fun d hd => (ih _ (erase_ssubset hd)).2) hX⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have : Xi S.Γ S.u ∅ = 1 := by
        unfold Xi E
        rw [tsum_eq_single 0]
        · simp [phi, haf_zero]
        · intro n hn
          obtain ⟨a, ha⟩ := Function.ne_iff.1 hn
          have : phi S.u ∅ 0 a (n a) = 0 := by
            simp only [phi, Finset.notMem_empty, if_false]
            exact Pi.single_eq_of_ne ha _
          rw [prod_eq_zero (mem_univ a) this, zero_mul]
      rw [this]; exact one_ne_zero
    · intro h0
      have h1 := hX a ha
      rw [h0, norm_zero, mul_zero] at h1
      exact (ih _ (erase_ssubset ha)).1 (norm_le_zero_iff.1 h1)

lemma Xi_ne_zero (T : Finset (Fin N)) : Xi S.Γ S.u T ≠ 0 := (S.main T).1

lemma Xi_ratio (T : Finset (Fin N)) (a : Fin N) (ha : a ∈ T) :
    ‖Xi S.Γ S.u T - Xi S.Γ S.u (T.erase a)‖ ≤ S.θ * ‖Xi S.Γ S.u (T.erase a)‖ :=
  S.ratio T a ha (S.main _).2

end Setup

end

end OneFactorizations.ClusterExpansion
