module

public import DenseHost.Blocks.PermField

@[expose] public section

/-!
# `StepPerm`, part 2: the integral representation, the far region, and the reduction to `FieldNear`
-/

namespace DenseHost.Blocks

open Finset Equiv MeasureTheory Filter Matrix OneFactorizations OneFactorizations.Common OneFactorizations.Sequential
open OneFactorizations.ClusterExpansion OneFactorizations.GaussEstimate
open scoped Nat Topology Classical Matrix.Norms.L2Operator

noncomputable section

variable {N k n g : ℕ}

/-- **The remaining estimate**: the field near the constant point `1`. -/
def FieldNear : Prop := Unif fun _ δ ε n g G k => 3 ≤ k → ∀ y : Mat k,
  (∀ p, |y p - 1| ≤ ((2 * n : ℕ) : ℝ) ^ (-(δ / 8))) →
    |Phi (fun u v => (k : ℝ) * centred G g u v) y - Real.exp (k / (2 * pp n g)) * per y ^ (2 * n)| ≤
      ε * (Real.exp (k / (2 * pp n g)) * per y ^ (2 * n))

/-! ## The cells -/

/-- The perfect matchings for `labP σ` are a product over the cells. -/
lemma card_pms_cells (G : SimpleGraph (Fin N)) (σ : Fin N → Perm (Fin k)) :
    ((pms G (labP σ)).card : ℝ) =
      ∏ c : Fin k × Fin k, mhr (fun u v => if G.Adj u v then (1 : ℝ) else 0) (cell σ c.1 c.2) := by
  set W : Fin (N * k) → Fin (N * k) → ℂ := fun a b =>
    if LK G (labP σ) (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) then 1 else 0 with hW
  have Wsym : ∀ a b, W a b = W b a := fun a b => by
    have : LK G (labP σ) (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) ↔
        LK G (labP σ) (finProdFinEquiv.symm b) (finProdFinEquiv.symm a) :=
      ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
    simp only [hW, this]
  set col : Fin (N * k) → Fin k × Fin k := fun a => labP σ (finProdFinEquiv.symm a) with hcol
  have hsplit := mh_split W Wsym col (fun a b h => by
    simp only [hW]; rw [if_neg]; exact fun h' => h h'.1) univ univ (fun _ _ => mem_univ _)
  have hcell : ∀ c : Fin k × Fin k, mh W (univ.filter fun a => col a = c) =
      mh (fun u v => (((if G.Adj u v then (1 : ℝ) else 0) : ℝ) : ℂ)) (cell σ c.1 c.2) := by
    intro c
    set e : Fin N → Fin (N * k) := fun v => finProdFinEquiv (v, c.1) with he
    have einj : Function.Injective e := fun u v h => (Prod.ext_iff.1 (finProdFinEquiv.injective h)).1
    have himg : (univ.filter fun a => col a = c) = (cell σ c.1 c.2).image e := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_image, cell, hcol, labP, he]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        dsimp only at h1 h2
        refine ⟨(finProdFinEquiv.symm a).1, by rw [← h1]; exact h2, ?_⟩
        rw [← h1, Prod.mk.eta, apply_symm_apply]
      · rintro ⟨v, hv, rfl⟩
        rw [symm_apply_apply]
        exact Prod.ext rfl hv
    rw [himg, mh_relabel W Wsym e einj]
    unfold mh
    refine sum_congr rfl fun τ hτ => prod_congr rfl fun v hv => ?_
    have hv' : v ∈ cell σ c.1 c.2 := (mem_filter.1 hv).1
    have hτv := mOn_apply_mem hτ hv'
    have h1 : σ v c.1 = c.2 := (mem_filter.1 hv').2
    have h2 : σ (τ v) c.1 = c.2 := (mem_filter.1 hτv).2
    have : LK G (labP σ) (finProdFinEquiv.symm (e v)) (finProdFinEquiv.symm (e (τ v))) ↔ G.Adj v (τ v) := by
      simp only [he, symm_apply_apply, LK, labP, h1, h2, true_and]
    simp only [hW]
    push_cast [apply_ite Complex.ofReal]
    exact if_congr this rfl rfl
  have h := card_pms_lab G (labP σ)
  rw [← hW, hsplit] at h
  have h2 : ((pms G (labP σ)).card : ℂ) =
      ∏ c : Fin k × Fin k, (mhr (fun u v => if G.Adj u v then (1 : ℝ) else 0) (cell σ c.1 c.2) : ℂ) := by
    rw [h]
    refine prod_congr (by congr) fun c _ => ?_
    rw [← mh_ofReal]
    convert hcell c
  exact_mod_cast h2

lemma sum_card_cell (σ : Fin N → Perm (Fin k)) (i : Fin k) : ∑ j, (cell σ i j).card = N := by
  have := card_eq_sum_card_fiberwise (f := fun v => σ v i) (s := univ) (t := univ) fun _ _ => mem_univ _
  rw [card_univ, Fintype.card_fin] at this
  exact this.symm

lemma sum_card_cells (σ : Fin N → Perm (Fin k)) : ∑ c : Fin k × Fin k, (cell σ c.1 c.2).card = N * k := by
  rw [Fintype.sum_prod_type]
  simp only [sum_card_cell, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-! ## One cell as a Gaussian integral -/

lemma sym_centred (G : SimpleGraph (Fin N)) (g : ℕ) (u v : Fin N) : centred G g u v = centred G g v u := by
  simp only [centred, adj, of_apply, G.adj_comm]

/-- The expansion of the adjacency matrix `p J + g R`. -/
lemma mhr_adj (G : SimpleGraph (Fin N)) (hN : 0 < N) (hg : 0 < g) (S : Finset (Fin N)) :
    mhr (fun u v => if G.Adj u v then (1 : ℝ) else 0) S =
      Real.sqrt ((g : ℝ) / N) ^ S.card *
        ∑ T ∈ S.powerset, GaussEstimate.mom (S \ T).card * mhr (fun u v => (N : ℝ) * centred G g u v) T := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have gR : (0 : ℝ) < g := by exact_mod_cast hg
  set p : ℝ := (g : ℝ) / N with hp
  set s : ℝ := Real.sqrt p with hs
  have s2 : s ^ 2 = p := Real.sq_sqrt (div_pos gR NR).le
  set V : Fin N → Fin N → ℂ := fun _ _ => ((s ^ 2 : ℝ) : ℂ) with hV
  set W : Fin N → Fin N → ℝ := fun u v => s ^ 2 * ((N : ℝ) * centred G g u v) with hW
  have eA : (fun u v => (((if G.Adj u v then (1 : ℝ) else 0) : ℝ) : ℂ)) =
      fun u v => V u v + (W u v : ℂ) := by
    funext u v
    have e : (if G.Adj u v then (1 : ℝ) else 0) = s ^ 2 + W u v := by
      simp only [hW, s2, hp, centred, adj, of_apply]
      field_simp
      ring
    rw [e]; push_cast [hV]; rfl
  have h := mh_add V (fun u v => (W u v : ℂ)) (fun _ _ => rfl)
    (fun u v => by simp only [hW, sym_centred G g u v]) S
  rw [← eA, mh_ofReal] at h
  have h1 : ∀ T ∈ S.powerset, mh V (S \ T) * mh (fun u v => (W u v : ℂ)) T =
      ((s ^ S.card * (GaussEstimate.mom (S \ T).card *
        mhr (fun u v => (N : ℝ) * centred G g u v) T) : ℝ) : ℂ) := by
    intro T hT
    have hc : (S \ T).card + T.card = S.card := card_sdiff_add_card_eq_card (mem_powerset.1 hT)
    have e1 : mh V (S \ T) = ((s ^ (S \ T).card * GaussEstimate.mom (S \ T).card : ℝ) : ℂ) := by
      rw [hV, mh_const]
      unfold GaussEstimate.mom
      split_ifs with he
      · rw [Complex.ofReal_pow, ← pow_mul, Nat.two_mul_div_two_of_even he]
        push_cast; ring
      · simp
    rw [e1, mh_ofReal, hW, mhr_scale, ← Complex.ofReal_mul, ← hc, pow_add]
    congr 1; ring
  rw [sum_congr rfl h1, ← Complex.ofReal_sum] at h
  rw [mul_sum]
  exact_mod_cast h

lemma integrable_pow_gauss (m : ℕ) : Integrable fun t : ℝ => t ^ m * Real.exp (-(1 / 2) * t ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := m)
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m))
  simpa only [Real.rpow_natCast] using h

lemma integrable_cellK (W : Fin N → Fin N → ℝ) (S : Finset (Fin N)) :
    Integrable fun t : ℝ => cellK t W S * Real.exp (-(1 / 2) * t ^ 2) := by
  unfold cellK
  simp only [sum_mul]
  refine integrable_finsetSum _ fun T _ => ?_
  refine ((integrable_pow_gauss (S \ T).card).mul_const (mhr W T)).congr (Eventually.of_forall fun t => ?_)
  show _ = _
  ring

lemma integral_cellK (W : Fin N → Fin N → ℝ) (S : Finset (Fin N)) :
    ∫ t : ℝ, cellK t W S * Real.exp (-(1 / 2) * t ^ 2) =
      Real.sqrt (2 * Real.pi) * ∑ T ∈ S.powerset, GaussEstimate.mom (S \ T).card * mhr W T := by
  unfold cellK
  simp only [sum_mul]
  rw [integral_finsetSum, mul_sum]
  · refine sum_congr rfl fun T _ => ?_
    have e : (fun t : ℝ => t ^ (S \ T).card * mhr W T * Real.exp (-(1 / 2) * t ^ 2)) =
        fun t => mhr W T * (t ^ (S \ T).card * Real.exp (-(1 / 2) * t ^ 2)) := by
      funext t; ring
    rw [e, integral_const_mul, integral_moment]
    ring
  · intro T _
    refine ((integrable_pow_gauss (S \ T).card).mul_const (mhr W T)).congr (Eventually.of_forall fun t => ?_)
    show _ = _
    ring

/-! ## The representation -/

lemma gw_prod (x : Mat k) : gw x = ∏ p : Fin k × Fin k, Real.exp (-(1 / 2) * x p ^ 2) := by
  unfold gw GaussEstimate.sq
  rw [mul_sum, Real.exp_sum]

lemma sum_pms_integral (G : SimpleGraph (Fin N)) (hNn : N = 2 * n) (hN : 0 < N) (hg : 0 < g) :
    Real.sqrt (2 * Real.pi) ^ (k * k) * ∑ σ : Fin N → Perm (Fin k), ((pms G (labP σ)).card : ℝ) =
      ((g : ℝ) / N) ^ (n * k) *
        ∫ x : Mat k, Phi (fun u v => (N : ℝ) * centred G g u v) x * gw x := by
  set W : Fin N → Fin N → ℝ := fun u v => (N : ℝ) * centred G g u v with hW
  set p : ℝ := (g : ℝ) / N with hp
  have p0 : 0 ≤ p := by positivity
  have fi : ∀ σ : Fin N → Perm (Fin k), Integrable fun x : Mat k =>
      ∏ c : Fin k × Fin k, (cellK (x c) W (cell σ c.1 c.2) * Real.exp (-(1 / 2) * x c ^ 2)) := fun σ =>
    Integrable.fintype_prod (f := fun c : Fin k × Fin k => fun t : ℝ =>
      cellK t W (cell σ c.1 c.2) * Real.exp (-(1 / 2) * t ^ 2)) fun c => integrable_cellK W _
  have e : (fun x : Mat k => Phi W x * gw x) = fun x => ∑ σ : Fin N → Perm (Fin k),
      ∏ c : Fin k × Fin k, (cellK (x c) W (cell σ c.1 c.2) * Real.exp (-(1 / 2) * x c ^ 2)) := by
    funext x
    unfold Phi
    rw [sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [gw_prod, prod_mul_distrib]
  rw [e, integral_finsetSum _ fun σ _ => fi σ, mul_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin k × Fin k)
    (fun c t => cellK t W (cell σ c.1 c.2) * Real.exp (-(1 / 2) * t ^ 2))
  rw [h, prod_congr rfl fun c _ => integral_cellK W (cell σ c.1 c.2), prod_mul_distrib, prod_const,
    card_univ, Fintype.card_prod, Fintype.card_fin, card_pms_cells,
    prod_congr rfl fun c _ => mhr_adj (g := g) G hN hg (cell σ c.1 c.2), prod_mul_distrib,
    prod_pow_eq_pow_sum, sum_card_cells]
  have e2 : Real.sqrt p ^ (N * k) = p ^ (n * k) := by
    rw [show N * k = 2 * (n * k) by rw [hNn, mul_assoc], pow_mul, Real.sq_sqrt p0]
  rw [← hp, ← hW, e2]
  ring

/-! ## Scaling -/

lemma Phi_scale (W : Fin N → Fin N → ℝ) (s : ℝ) (y : Mat k) :
    Phi (fun u v => s ^ 2 * W u v) (s • y) = s ^ (N * k) * Phi W y := by
  unfold Phi
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have h : ∀ c : Fin k × Fin k, cellK ((s • y) c) (fun u v => s ^ 2 * W u v) (cell σ c.1 c.2) =
      s ^ (cell σ c.1 c.2).card * cellK (y c) W (cell σ c.1 c.2) := by
    intro c
    unfold cellK
    rw [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have hc : (cell σ c.1 c.2 \ T).card + T.card = (cell σ c.1 c.2).card :=
      card_sdiff_add_card_eq_card (mem_powerset.1 hT)
    rw [mhr_scale, Pi.smul_apply, smul_eq_mul, mul_pow, ← hc, pow_add]
    ring
  rw [prod_congr rfl fun c _ => h c, prod_mul_distrib, prod_pow_eq_pow_sum, sum_card_cells]

/-- The normalised integrand. -/
def wF (W : Fin N → Fin N → ℝ) (y : Mat k) : ℝ :=
  Phi W y / (k ! : ℝ) ^ N * Real.exp (-(N : ℝ) * ((GaussEstimate.sq y - k ^ 2) / (2 * k)))

lemma integral_Phi_gw (R : Fin N → Fin N → ℝ) (hN0 : 0 < N) (hk : 0 < k) :
    ∫ x : Mat k, Phi (fun u v => (N : ℝ) * R u v) x * gw x =
      Real.sqrt (N / k) ^ (k * N + k * k) * Real.exp (-((N : ℝ) * k / 2)) * (k ! : ℝ) ^ N *
        ∫ y : Mat k, wF (fun u v => (k : ℝ) * R u v) y := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  set c := Real.sqrt (N / k) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (div_pos NR kR)
  have c2 : c ^ 2 = N / k := Real.sq_sqrt (div_pos NR kR).le
  have h := Measure.integral_comp_smul (volume : Measure (Mat k))
    (fun x => Phi (fun u v => (N : ℝ) * R u v) x * gw x) c
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
    abs_of_pos (inv_pos.2 (pow_pos c0 _)), smul_eq_mul] at h
  have h' : ∫ x : Mat k, Phi (fun u v => (N : ℝ) * R u v) x * gw x =
      c ^ (k * k) * ∫ x : Mat k, Phi (fun u v => (N : ℝ) * R u v) (c • x) * gw (c • x) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_pos c0 _).ne', one_mul]
  have eW : (fun u v => (N : ℝ) * R u v) = fun u v => c ^ 2 * ((k : ℝ) * R u v) := by
    funext u v; rw [c2]; field_simp
  have F0 : (k ! : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos k).ne')
  have pt : ∀ y : Mat k, Phi (fun u v => (N : ℝ) * R u v) (c • y) * gw (c • y) =
      (c ^ (k * N) * Real.exp (-((N : ℝ) * k / 2)) * (k ! : ℝ) ^ N) * wF (fun u v => (k : ℝ) * R u v) y := by
    intro y
    have eg : gw (c • y) = Real.exp (-((N : ℝ) * k / 2)) *
        Real.exp (-(N : ℝ) * ((GaussEstimate.sq y - k ^ 2) / (2 * k))) := by
      unfold gw
      rw [sq_smul, c2, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [eW, Phi_scale, eg, mul_comm N k]
    unfold wF
    field_simp
  rw [h', integral_congr_ae (Eventually.of_forall pt), integral_const_mul, pow_add]
  ring

/-! ## Signs -/

lemma cellK_neg (W : Fin N → Fin N → ℝ) (c : ℝ) (S : Finset (Fin N)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    cellK (ε * c) W S = ε ^ S.card * cellK c W S := by
  unfold cellK
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hc : (S \ T).card + T.card = S.card := card_sdiff_add_card_eq_card (mem_powerset.1 hT)
  by_cases he : Even T.card
  · have h1 : ε ^ T.card = 1 := by
      rcases hε with rfl | rfl
      · exact one_pow _
      · exact he.neg_one_pow
    rw [mul_pow, ← hc, pow_add, h1]; ring
  · rw [mhr_odd W he]; ring

lemma Phi_sign (W : Fin N → Fin N → ℝ) (hN : Even N) (e d : Fin k → Bool) (y : Mat k) :
    Phi W (sg (pat e d) * y) = Phi W y := by
  unfold Phi
  refine sum_congr rfl fun σ _ => ?_
  set a : Fin k → ℝ := fun i => if e i then 1 else -1 with ha
  set b : Fin k → ℝ := fun j => if d j then 1 else -1 with hb
  have pm : ∀ p : Fin k × Fin k, sg (pat e d) p = a p.1 * b p.2 := by
    intro p
    simp only [sg, pat, ha, hb]
    by_cases h1 : e p.1 = true <;> by_cases h2 : d p.2 = true <;> simp [h1, h2]
  have h1 : ∀ p : Fin k × Fin k, sg (pat e d) p = 1 ∨ sg (pat e d) p = -1 := by
    intro p; unfold sg; split_ifs <;> simp
  have h : ∀ p : Fin k × Fin k, cellK ((sg (pat e d) * y) p) W (cell σ p.1 p.2) =
      (a p.1 ^ (cell σ p.1 p.2).card * b p.2 ^ (cell σ p.1 p.2).card) * cellK (y p) W (cell σ p.1 p.2) := by
    intro p
    rw [Pi.mul_apply, cellK_neg W _ _ (h1 p), pm, mul_pow]
  have ev : ∀ x : ℝ, (x = 1 ∨ x = -1) → x ^ N = 1 := by
    rintro x (rfl | rfl)
    · exact one_pow _
    · exact hN.neg_one_pow
  have A : ∏ p : Fin k × Fin k, a p.1 ^ (cell σ p.1 p.2).card = 1 := by
    rw [Fintype.prod_prod_type]
    refine prod_eq_one fun i _ => ?_
    dsimp only
    rw [prod_pow_eq_pow_sum, sum_card_cell]
    exact ev _ (by simp only [ha]; split_ifs <;> simp)
  have B : ∏ p : Fin k × Fin k, b p.2 ^ (cell σ p.1 p.2).card = 1 := by
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    refine prod_eq_one fun j _ => ?_
    dsimp only
    rw [prod_pow_eq_pow_sum]
    have : ∑ i, (cell σ i j).card = N := by
      have h := card_eq_sum_card_fiberwise (f := fun v => (σ v).symm j) (s := univ) (t := univ)
        fun _ _ => mem_univ _
      rw [card_univ, Fintype.card_fin] at h
      refine (sum_congr rfl fun i _ => congrArg card ?_).trans h.symm
      refine filter_congr fun v _ => ?_
      rw [Equiv.symm_apply_eq, eq_comm]
    rw [this]
    exact ev _ (by simp only [hb]; split_ifs <;> simp)
  rw [prod_congr rfl fun p _ => h p, prod_mul_distrib, prod_mul_distrib, A, B, one_mul, one_mul]

end

end DenseHost.Blocks
