module

public import DenseHost.Switch.Spectral

@[expose] public section

/-!
# The norm of a random subgraph of the host

Keep each edge of `G` with probability `p`. Then `P(‖A_W - p A_G‖ > τ) ≤ (8N+1)^(2N) e^(-τ²/32)` (`norm_tail`), by
a net of integer vectors and an exponential moment.
-/

namespace DenseHost.Motifs

open Finset Matrix OneFactorizations DenseHost.Switch
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- `A_W - p A_G`. -/
def devM (G : SimpleGraph (Fin N)) (p : ℝ) (W : Finset (Sym2 (Fin N))) : Matrix (Fin N) (Fin N) ℝ :=
  of fun u v => (if s(u, v) ∈ W then 1 else 0) - p * adj G u v

/-- The weight of a set of edges. -/
def wt (G : SimpleGraph (Fin N)) (p : ℝ) (W : Finset (Sym2 (Fin N))) : ℝ :=
  p ^ W.card * (1 - p) ^ (G.edgeFinset.card - W.card)

lemma wt_nonneg (G : SimpleGraph (Fin N)) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (W : Finset (Sym2 (Fin N))) :
    0 ≤ wt G p W := mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

lemma exp_le_add_exp_sq (t : ℝ) : Real.exp t ≤ t + Real.exp (t ^ 2) := by
  have h1 := Real.add_one_le_exp (t ^ 2)
  by_cases h : |t| ≤ 1
  · have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h)).2
    linarith
  · rw [not_le, lt_abs] at h
    rcases h with h | h
    · have : Real.exp t ≤ Real.exp (t ^ 2) := Real.exp_le_exp.2 (by nlinarith)
      linarith
    · have h2 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith

/-- The exponential moment. -/
lemma exp_moment (G : SimpleGraph (Fin N)) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Sym2 (Fin N) → ℝ) :
    ∑ W ∈ G.edgeFinset.powerset, wt G p W * Real.exp (∑ e ∈ G.edgeFinset, ((if e ∈ W then 1 else 0) - p) * b e) ≤
      Real.exp (∑ e ∈ G.edgeFinset, b e ^ 2) := by
  set E := G.edgeFinset with hE
  have hfac : ∀ a : ℝ, p * Real.exp ((1 - p) * a) + (1 - p) * Real.exp ((0 - p) * a) ≤ Real.exp (a ^ 2) := by
    intro a
    have a1 := exp_le_add_exp_sq ((1 - p) * a)
    have a2 := exp_le_add_exp_sq ((0 - p) * a)
    have b1 : Real.exp (((1 - p) * a) ^ 2) ≤ Real.exp (a ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have b2 : Real.exp (((0 - p) * a) ^ 2) ≤ Real.exp (a ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have c1 := mul_le_mul_of_nonneg_left (a1.trans (add_le_add le_rfl b1)) h0
    have c2 := mul_le_mul_of_nonneg_left (a2.trans (add_le_add le_rfl b2)) (show 0 ≤ 1 - p by linarith)
    nlinarith
  have e : ∑ W ∈ E.powerset, wt G p W * Real.exp (∑ e ∈ E, ((if e ∈ W then 1 else 0) - p) * b e) =
      ∏ e ∈ E, (p * Real.exp ((1 - p) * b e) + (1 - p) * Real.exp ((0 - p) * b e)) := by
    rw [prod_add]
    refine sum_congr rfl fun W hW => ?_
    have hWE := mem_powerset.1 hW
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset hWE, Real.exp_sum]
    unfold wt
    rw [← hE, ← prod_sdiff hWE]
    have f1 : ∏ x ∈ W, Real.exp (((if x ∈ W then 1 else 0) - p) * b x) = ∏ x ∈ W, Real.exp ((1 - p) * b x) :=
      prod_congr rfl fun x hx => by rw [if_pos hx]
    have f2 : ∏ x ∈ E \ W, Real.exp (((if x ∈ W then 1 else 0) - p) * b x) = ∏ x ∈ E \ W, Real.exp ((0 - p) * b x) :=
      prod_congr rfl fun x hx => by rw [if_neg (mem_sdiff.1 hx).2]
    rw [f1, f2]; ring
  rw [e, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun x _ => ?_) fun x _ => hfac _
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- The coefficient of an edge in the bilinear form. -/
def coef (G : SimpleGraph (Fin N)) (x y : Fin N → ℝ) (e : Sym2 (Fin N)) : ℝ :=
  ∑ d ∈ univ.filter (fun d : Fin N × Fin N => G.Adj d.1 d.2 ∧ s(d.1, d.2) = e), x d.1 * y d.2

lemma bil_eq (G : SimpleGraph (Fin N)) (p : ℝ) {W : Finset (Sym2 (Fin N))} (hW : W ⊆ G.edgeFinset) (x y : Fin N → ℝ) :
    ∑ u, ∑ v, x u * devM G p W u v * y v =
      ∑ e ∈ G.edgeFinset, ((if e ∈ W then 1 else 0) - p) * coef G x y e := by
  have e1 : ∑ u, ∑ v, x u * devM G p W u v * y v =
      ∑ d ∈ univ.filter (fun d : Fin N × Fin N => G.Adj d.1 d.2), ((if s(d.1, d.2) ∈ W then 1 else 0) - p) * (x d.1 * y d.2) := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp only
    unfold devM adj
    rw [Matrix.of_apply, Matrix.of_apply]
    by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h]; ring
    · have h' : s(u, v) ∉ W := fun c => h (by simpa using hW c)
      rw [if_neg h, if_neg h, if_neg h']; ring
  rw [e1, ← sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := fun d : Fin N × Fin N => s(d.1, d.2))
    (fun d hd => by simpa using (mem_filter.1 hd).2)]
  refine sum_congr rfl fun e _ => ?_
  unfold coef
  rw [mul_sum, filter_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [(mem_filter.1 hd).2.2]

lemma coef_sq (G : SimpleGraph (Fin N)) (x y : Fin N → ℝ) :
    ∑ e ∈ G.edgeFinset, coef G x y e ^ 2 ≤ 2 * ((∑ u, x u ^ 2) * ∑ v, y v ^ 2) := by
  have h1 : ∀ e ∈ G.edgeFinset, coef G x y e ^ 2 ≤
      2 * ∑ d ∈ univ.filter (fun d : Fin N × Fin N => s(d.1, d.2) = e), (x d.1 * y d.2) ^ 2 := by
    intro e _
    unfold coef
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    have hsub : univ.filter (fun d : Fin N × Fin N => G.Adj d.1 d.2 ∧ s(d.1, d.2) = e) ⊆
        univ.filter (fun d : Fin N × Fin N => s(d.1, d.2) = e) :=
      monotone_filter_right _ fun _ _ h => h.2
    have hc : (univ.filter (fun d : Fin N × Fin N => G.Adj d.1 d.2 ∧ s(d.1, d.2) = e)).card ≤ 2 := by
      refine (card_le_card hsub).trans ?_
      induction e using Sym2.ind with
      | _ a b =>
        have : (univ.filter fun p : Fin N × Fin N => s(p.1, p.2) = s(a, b)) ⊆ {(a, b), (b, a)} := by
          intro p hp
          rw [mem_insert, mem_singleton]
          rcases Sym2.eq_iff.1 (mem_filter.1 hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h1 h2)
        exact (card_le_card this).trans card_le_two
    exact mul_le_mul (by exact_mod_cast hc) (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h2 : ∑ e ∈ G.edgeFinset, ∑ d ∈ univ.filter (fun d : Fin N × Fin N => s(d.1, d.2) = e), (x d.1 * y d.2) ^ 2 ≤
      ∑ d : Fin N × Fin N, (x d.1 * y d.2) ^ 2 := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  refine h2.trans_eq ?_
  rw [Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- The tail for one pair of vectors. -/
lemma pair_tail (G : SimpleGraph (Fin N)) {p τ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hτ : 0 ≤ τ) {x y : Fin N → ℝ}
    (hx : ∑ u, x u ^ 2 ≤ 1) (hy : ∑ u, y u ^ 2 ≤ 1) :
    ∑ W ∈ G.edgeFinset.powerset.filter (fun W => τ / 2 < ∑ u, ∑ v, x u * devM G p W u v * y v), wt G p W ≤
      Real.exp (-(τ ^ 2 / 32)) := by
  set t : ℝ := τ / 8 with ht
  have ht0 : 0 ≤ t := by positivity
  have hm := exp_moment G h0 h1 (fun e => t * coef G x y e)
  have hb : ∑ e ∈ G.edgeFinset, (t * coef G x y e) ^ 2 ≤ 2 * t ^ 2 := by
    simp only [mul_pow, ← mul_sum]
    have := coef_sq G x y
    have h2 : (∑ u, x u ^ 2) * ∑ v, y v ^ 2 ≤ 1 := mul_le_one₀ hx (sum_nonneg fun _ _ => sq_nonneg _) hy
    nlinarith [sq_nonneg t]
  have h3 : ∑ W ∈ G.edgeFinset.powerset.filter (fun W => τ / 2 < ∑ u, ∑ v, x u * devM G p W u v * y v),
      wt G p W * Real.exp (t * (τ / 2)) ≤ Real.exp (2 * t ^ 2) := by
    refine le_trans ?_ (hm.trans (Real.exp_le_exp.2 hb))
    refine (sum_le_sum fun W hW => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun W _ _ => mul_nonneg (wt_nonneg G h0 h1 W) (Real.exp_pos _).le)
    obtain ⟨hW1, hW2⟩ := mem_filter.1 hW
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (wt_nonneg G h0 h1 W)
    have e : ∑ e ∈ G.edgeFinset, ((if e ∈ W then 1 else 0) - p) * (t * coef G x y e) =
        t * ∑ u, ∑ v, x u * devM G p W u v * y v := by
      rw [bil_eq G p (mem_powerset.1 hW1), mul_sum]
      exact sum_congr rfl fun e _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hW2.le ht0
  rw [← sum_mul] at h3
  have h4 := (le_div_iff₀ (Real.exp_pos (t * (τ / 2)))).2 h3
  refine h4.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  rw [ht]; ring

/-! ## The net -/

/-- The bilinear form is at most `‖M‖ ‖a‖ ‖b‖`. -/
lemma bil_le (M : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N → ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : ∑ u, a u ^ 2 ≤ α ^ 2) (hb : ∑ u, b u ^ 2 ≤ β ^ 2) :
    ∑ u, ∑ v, a u * M u v * b v ≤ α * opNorm M * β := by
  have h1 := (opNorm_le_iff M (opNorm_nonneg M)).1 le_rfl b
  have e : ∑ u, ∑ v, a u * M u v * b v = ∑ u, a u * ∑ v, M u v * b v := by
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  have h0 : 0 ≤ α * opNorm M * β := mul_nonneg (mul_nonneg hα (opNorm_nonneg _)) hβ
  rw [e]
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ h0)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  calc _ ≤ α ^ 2 * (opNorm M ^ 2 * ∑ t, b t ^ 2) :=
        mul_le_mul ha h1 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ ≤ α ^ 2 * (opNorm M ^ 2 * β ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

/-- The integer vectors of the net. -/
def netZ (N : ℕ) : Finset (Fin N → ℤ) :=
  (Fintype.piFinset fun _ : Fin N => Icc (-(4 * N : ℤ)) (4 * N)).filter fun m => ∑ u, m u ^ 2 ≤ 16 * (N : ℤ)

def netV (m : Fin N → ℤ) : Fin N → ℝ := fun u => (m u : ℝ) / (4 * Real.sqrt N)

lemma card_netZ : (netZ N).card ≤ (8 * N + 1) ^ N := by
  refine (card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  refine Nat.pow_le_pow_left ?_ _
  omega

lemma netV_norm (hN : 0 < N) {m : Fin N → ℤ} (hm : m ∈ netZ N) : ∑ u, netV m u ^ 2 ≤ 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h := (mem_filter.1 hm).2
  have h' : ∑ u, (m u : ℝ) ^ 2 ≤ 16 * N := by exact_mod_cast h
  have e : ∑ u, netV m u ^ 2 = (∑ u, (m u : ℝ) ^ 2) / (16 * N) := by
    rw [sum_div]
    refine sum_congr rfl fun u _ => ?_
    unfold netV
    rw [div_pow, mul_pow, Real.sq_sqrt hNr.le]; norm_num
  rw [e, div_le_one (by positivity)]; exact h'

lemma net_approx (hN : 0 < N) {x : Fin N → ℝ} (hx : ∑ u, x u ^ 2 ≤ 1) :
    ∃ m ∈ netZ N, ∑ u, (x u - netV m u) ^ 2 ≤ (1 / 4) ^ 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set r : ℝ := 4 * Real.sqrt N with hr
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (by norm_num) (Real.sqrt_pos.2 hNr)
  have hr2 : r ^ 2 = 16 * N := by rw [hr, mul_pow, Real.sq_sqrt hNr.le]; norm_num
  -- truncation towards zero
  set m : Fin N → ℤ := fun u => if 0 ≤ x u then ⌊r * x u⌋ else ⌈r * x u⌉ with hm
  have h1 : ∀ u, ((m u : ℝ)) ^ 2 ≤ (r * x u) ^ 2 ∧ (r * x u - m u) ^ 2 ≤ 1 := by
    intro u
    rw [hm]; dsimp only
    split_ifs with h
    · have a1 : (0 : ℝ) ≤ ⌊r * x u⌋ := by
        exact_mod_cast Int.floor_nonneg.2 (mul_nonneg hr0.le h)
      have a2 := Int.floor_le (r * x u)
      have a3 := Int.lt_floor_add_one (r * x u)
      exact ⟨by nlinarith, by nlinarith⟩
    · have hn : r * x u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le (not_le.1 h).le
      have a1 : (⌈r * x u⌉ : ℝ) ≤ 0 := by
        exact_mod_cast Int.ceil_le.2 (by simpa using hn)
      have a2 := Int.le_ceil (r * x u)
      have a3 := Int.ceil_lt_add_one (r * x u)
      exact ⟨by nlinarith, by nlinarith⟩
  have h2 : ∑ u, (m u : ℝ) ^ 2 ≤ 16 * N := by
    refine (sum_le_sum fun u _ => (h1 u).1).trans ?_
    simp only [mul_pow, ← mul_sum]
    rw [hr2]
    exact mul_le_of_le_one_right (by positivity) hx
  have hmem : m ∈ netZ N := by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun u => ?_, by exact_mod_cast h2⟩
    have h3 : (m u : ℝ) ^ 2 ≤ 16 * N :=
      (single_le_sum (f := fun u => (m u : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ u)).trans h2
    have h4 : (m u : ℝ) ^ 2 ≤ (4 * N) ^ 2 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have h5 := abs_le_of_sq_le_sq' h4 (by positivity)
    rw [mem_Icc]
    exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
  refine ⟨m, hmem, ?_⟩
  have h6 : ∀ u, (x u - netV m u) ^ 2 ≤ 1 / (16 * N) := by
    intro u
    have e : x u - netV m u = (r * x u - m u) / r := by
      unfold netV; rw [← hr]; field_simp
    rw [e, div_pow, hr2]
    exact div_le_div_of_nonneg_right (h1 u).2 (by positivity)
  refine (sum_le_sum fun u _ => h6 u).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  norm_num

/-- If the form is small on the net, the norm is small. -/
lemma opNorm_of_net (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ m ∈ netZ N, ∀ m' ∈ netZ N, ∑ u, ∑ v, netV m u * M u v * netV m' v ≤ τ / 2) : opNorm M ≤ τ := by
  set L := opNorm M with hL
  have hL0 : 0 ≤ L := opNorm_nonneg _
  set β : ℝ := τ / 2 + L / 2 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hall : ∀ a b : Fin N → ℝ, ∑ u, a u ^ 2 ≤ 1 → ∑ u, b u ^ 2 ≤ 1 → ∑ u, ∑ v, a u * M u v * b v ≤ β := by
    intro a b ha hb
    obtain ⟨m, hm, ham⟩ := net_approx hN ha
    obtain ⟨m', hm', hbm⟩ := net_approx hN hb
    have e : ∑ u, ∑ v, a u * M u v * b v = (∑ u, ∑ v, netV m u * M u v * netV m' v) +
        (∑ u, ∑ v, (a u - netV m u) * M u v * b v) + ∑ u, ∑ v, netV m u * M u v * (b v - netV m' v) := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    have h1 := bil_le M (fun u => a u - netV m u) b (α := 1 / 4) (β := 1) (by norm_num) zero_le_one ham (by simpa using hb)
    have h2 := bil_le M (netV m) (fun v => b v - netV m' v) (α := 1) (β := 1 / 4) zero_le_one (by norm_num)
      (by simpa using netV_norm hN hm) hbm
    have h3 := h m hm m' hm'
    rw [e, hβ]
    rw [← hL] at h1 h2
    linarith
  have hnorm : L ≤ β := by
    refine (opNorm_le_iff M hβ0).2 fun x => ?_
    set S := ∑ u, x u ^ 2 with hS
    have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
    set y : Fin N → ℝ := fun u => ∑ v, M u v * x v with hy
    set T := ∑ u, y u ^ 2 with hT
    have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
    change T ≤ β ^ 2 * S
    rcases hS0.lt_or_eq with hSp | hS00
    swap
    · have hx0 : ∀ u, x u = 0 := by
        intro u
        have := (sum_eq_zero_iff_of_nonneg fun w (_ : w ∈ univ) => sq_nonneg (x w)).1 hS00.symm u (mem_univ u)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      have : T = 0 := sum_eq_zero fun u _ => by rw [hy]; simp [hx0]
      rw [this, ← hS00]; simp
    rcases hT0.lt_or_eq with hTp | hT00
    swap
    · rw [← hT00]; positivity
    set a : Fin N → ℝ := fun u => y u / Real.sqrt T with ha
    set b : Fin N → ℝ := fun u => x u / Real.sqrt S with hb
    have ha1 : ∑ u, a u ^ 2 ≤ 1 := by
      simp only [ha, div_pow, ← sum_div]
      rw [Real.sq_sqrt hT0, div_self hTp.ne']
    have hb1 : ∑ u, b u ^ 2 ≤ 1 := by
      simp only [hb, div_pow, ← sum_div]
      rw [Real.sq_sqrt hS0, div_self hSp.ne']
    have h1 := hall a b ha1 hb1
    have e : ∑ u, ∑ v, a u * M u v * b v = T / (Real.sqrt T * Real.sqrt S) := by
      rw [hT, sum_div]
      refine sum_congr rfl fun u _ => ?_
      have : y u ^ 2 = ∑ v, y u * (M u v * x v) := by rw [sq, ← mul_sum]
      rw [← hT, this, sum_div]
      refine sum_congr rfl fun v _ => ?_
      simp only [ha, hb]; field_simp
    rw [e, div_le_iff₀ (mul_pos (Real.sqrt_pos.2 hTp) (Real.sqrt_pos.2 hSp))] at h1
    have h2 : T ^ 2 ≤ (β * (Real.sqrt T * Real.sqrt S)) ^ 2 := pow_le_pow_left₀ hT0 h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hT0, Real.sq_sqrt hS0] at h2
    have h3 : T * T ≤ T * (β ^ 2 * S) := by nlinarith
    exact le_of_mul_le_mul_left h3 hTp
  rw [hβ] at hnorm
  linarith

/-- **The tail of the norm** of a random subgraph. -/
theorem norm_tail (hN : 0 < N) (G : SimpleGraph (Fin N)) {p τ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hτ : 0 ≤ τ) :
    ∑ W ∈ G.edgeFinset.powerset.filter (fun W => τ < opNorm (devM G p W)), wt G p W ≤
      (8 * (N : ℝ) + 1) ^ (2 * N) * Real.exp (-(τ ^ 2 / 32)) := by
  set bad : (Fin N → ℤ) × (Fin N → ℤ) → Finset (Finset (Sym2 (Fin N))) := fun mm =>
    G.edgeFinset.powerset.filter fun W => τ / 2 < ∑ u, ∑ v, netV mm.1 u * devM G p W u v * netV mm.2 v with hbad
  have hsub : G.edgeFinset.powerset.filter (fun W => τ < opNorm (devM G p W)) ⊆ (netZ N ×ˢ netZ N).biUnion bad := by
    intro W hW
    obtain ⟨hW1, hW2⟩ := mem_filter.1 hW
    by_contra hcon
    refine absurd (opNorm_of_net hN _ hτ fun m hm m' hm' => ?_) (not_le.2 hW2)
    by_contra hlt
    exact hcon (mem_biUnion.2 ⟨(m, m'), mem_product.2 ⟨hm, hm'⟩, mem_filter.2 ⟨hW1, not_le.1 hlt⟩⟩)
  have hun : ∀ s : Finset ((Fin N → ℤ) × (Fin N → ℤ)), ∑ W ∈ s.biUnion bad, wt G p W ≤ ∑ mm ∈ s, ∑ W ∈ bad mm, wt G p W := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [biUnion_insert, sum_insert ha]
      have h2 := sum_union_inter (s₁ := bad a) (s₂ := s.biUnion bad) (f := wt G p)
      have h3 : 0 ≤ ∑ W ∈ bad a ∩ s.biUnion bad, wt G p W := sum_nonneg fun W _ => wt_nonneg G h0 h1 W
      linarith
  refine (sum_le_sum_of_subset_of_nonneg hsub fun W _ _ => wt_nonneg G h0 h1 W).trans ((hun _).trans ?_)
  have h4 : ∀ mm ∈ netZ N ×ˢ netZ N, ∑ W ∈ bad mm, wt G p W ≤ Real.exp (-(τ ^ 2 / 32)) := by
    intro mm hmm
    obtain ⟨a, b⟩ := mem_product.1 hmm
    exact pair_tail G h0 h1 hτ (netV_norm hN a) (netV_norm hN b)
  refine (sum_le_sum h4).trans ?_
  rw [sum_const, nsmul_eq_mul, card_product]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h5 := Nat.mul_le_mul (card_netZ (N := N)) (card_netZ (N := N))
  rw [← pow_add, ← two_mul] at h5
  exact_mod_cast h5

end

end DenseHost.Motifs
