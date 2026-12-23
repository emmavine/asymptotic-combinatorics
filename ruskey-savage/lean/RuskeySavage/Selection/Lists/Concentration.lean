module

public import RuskeySavage.Selection.Lists.Certificates
public import RuskeySavage.Selection.Lists.TreeBits
public import RuskeySavage.Selection.IntervalEntropy

@[expose] public section

/-!
# The two concentration steps of the list proposition

* `IData.equal_rank`: under the interval law, `∑ y e * ell u * ell v ≥ ∑ y e - z` except with probability
  `exp (-q^4 z^2 / (648 |L|))`, for a free matching `L` whose edges each read one block (equal ranks).
* `SForest.cert_mgf`: the certificates of one forest concentrate (the certificate bound, one level).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset RuskeySavage Combined

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))} {par : V n → Sym2 (V n)}

lemma prodEnds_ellOf (hD : DrawData B₀ M o k x Y BB) (hpar : ParentOK x par) {G : Finset (Sym2 (V n))}
    (hG : G ⊆ wsupp x) (e : Sym2 (V n)) :
    prodEnds (ellOf M G Y) e = prodEnds (fun v => ellF M Y x v G) e := by
  have : ellOf M G Y = fun v => ellF M Y x v G := by
    funext v
    unfold ellOf dOf ellF
    rw [dg_deg hD hpar hG]
  rw [this]

theorem IData.equal_rank {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A] {D : IData N A}
    (h : D.Good) (hD : DrawData B₀ M o k x Y BB) (hpar : ParentOK x par)
    (hq : qP n ≤ 1 / 36) (hw : 10 * deltaP n ≤ 1) (hd : 0 < deltaP n)
    (out : (Fin N → A) → Finset (Sym2 (V n))) (sub : ∀ ω, out ω ⊆ wsupp x)
    (law : ∀ g : Finset (Sym2 (V n)) → ℝ,
      ∑ ω, D.Pi ω * g (out ω) = ∑ S ∈ (wsupp x).powerset, treeW x par S * g S)
    (L : Finset (Sym2 (V n))) (hL : L ⊆ freeE M) (hm : ∀ v, deg L v ≤ 1) (hne : L.Nonempty)
    (rk : Sym2 (V n) → ℕ) (hrk : ∀ e ∈ L, rk e ∈ univ.image D.blk)
    (dep : ∀ e ∈ L, Dep (univ.filter fun p => D.blk p = rk e)
      (fun ω => prodEnds (ellOf M (out ω) Y) e))
    (y : Sym2 (V n) → ℝ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1) (z : ℝ) (hz : 0 < z) :
    ∑ ω, D.law ω * (if ∑ e ∈ L, y e * prodEnds (ellOf M (out ω) Y) e < ∑ e ∈ L, y e - z
        then (1 : ℝ) else 0) ≤
      Real.exp (-(qP n ^ 4 * z ^ 2 / (648 * L.card))) := by
  classical
  have q0 := qP_pos n
  set Λ : ℝ := (3 / qP n) ^ 4 with hΛ
  have Λ0 : 0 < Λ := by rw [hΛ]; positivity
  have l0 : (0 : ℝ) < L.card := by exact_mod_cast card_pos.2 hne
  set t : ℝ := z / (4 * Λ * L.card) with ht
  have t0 : 0 < t := by rw [ht]; positivity
  set m : Sym2 (V n) → ℝ := fun e =>
    ∑ T ∈ (wsupp x).powerset, treeW x par T * prodEnds (fun v => ellF M Y x v T) e with hmm
  have m1 : ∀ e ∈ L, 1 ≤ m e := by
    intro e he
    have hf := hL he
    induction e using Sym2.ind with
    | h a b => exact treeW_mean_ell_mul hD hpar hd hf
  set P : (Fin N → A) → Sym2 (V n) → ℝ := fun ω e => prodEnds (ellOf M (out ω) Y) e with hP
  set Lr : ℕ → Finset (Sym2 (V n)) := fun r => L.filter fun e => rk e = r with hLr
  set F : ℕ → (Fin N → A) → ℝ := fun r ω => Real.exp (∑ e ∈ Lr r, -(t * y e) * (P ω e - m e)) with hF
  have Fdep : ∀ r, Dep (univ.filter fun p => D.blk p = r) (F r) := by
    intro r ω ω' a
    simp only [hF]
    congr 1
    refine sum_congr rfl fun e he => ?_
    obtain ⟨eL, er⟩ := mem_filter.1 he
    rw [show P ω e = P ω' e from dep e eL ω ω' (er ▸ a)]
  have split : ∀ f : Sym2 (V n) → ℝ, ∑ r ∈ univ.image D.blk, ∑ e ∈ Lr r, f e = ∑ e ∈ L, f e :=
    fun f => sum_fiberwise_of_maps_to hrk f
  have prodF : ∀ ω, ∏ r ∈ univ.image D.blk, F r ω = Real.exp (∑ e ∈ L, -(t * y e) * (P ω e - m e)) := by
    intro ω
    simp only [hF]
    rw [← Real.exp_sum, split fun e => -(t * y e) * (P ω e - m e)]
  have block : ∀ r ∈ univ.image D.blk, Real.sqrt (∑ ω, D.Pi ω * F r ω ^ 2) ≤
      Real.exp (∑ e ∈ Lr r, 2 * (t * y e) ^ 2 * Λ) := by
    intro r _
    have sq : ∀ ω, D.Pi ω * F r ω ^ 2 = D.Pi ω * (fun S => Real.exp (∑ e ∈ Lr r,
        -(2 * (t * y e)) * (prodEnds (fun v => ellF M Y x v S) e - m e))) (out ω) := by
      intro ω
      simp only [hF]
      rw [sq (Real.exp _), ← Real.exp_add, ← sum_add_distrib]
      refine congrArg _ (congrArg _ (sum_congr rfl fun e _ => ?_))
      rw [show P ω e = prodEnds (fun v => ellF M Y x v (out ω)) e from
        prodEnds_ellOf hD hpar (sub ω) e]
      ring
    have le : ∑ ω, D.Pi ω * F r ω ^ 2 ≤ Real.exp (∑ e ∈ Lr r, (-(2 * (t * y e)) * (3 / qP n) ^ 2) ^ 2) := by
      rw [sum_congr rfl fun ω _ => sq ω, law (fun S => Real.exp (∑ e ∈ Lr r,
        -(2 * (t * y e)) * (prodEnds (fun v => ellF M Y x v S) e - m e)))]
      refine treeW_prod_mgf hD hpar hq hw hd (Lr r) ((filter_subset _ _).trans hL) (fun v => ?_) _
      refine le_trans ?_ (hm v)
      unfold deg
      exact card_le_card (filter_subset_filter _ (filter_subset _ _))
    refine (Real.sqrt_le_sqrt le).trans (le_of_eq ?_)
    rw [← Real.exp_half, sum_div]
    refine congrArg _ (sum_congr rfl fun e _ => ?_)
    rw [hΛ]; ring
  have mgf : ∑ ω, D.law ω * Real.exp (∑ e ∈ L, -(t * y e) * (P ω e - m e)) ≤
      Real.exp (∑ e ∈ L, 2 * (t * y e) ^ 2 * Λ) := by
    have := IData.product_le h F (fun r ω => (Real.exp_pos _).le) Fdep
    rw [sum_congr rfl fun ω _ => by rw [prodF ω]] at this
    refine this.trans ((prod_le_prod₀ (fun r _ => Real.sqrt_nonneg _) block).trans (le_of_eq ?_))
    rw [← Real.exp_sum, split fun e => 2 * (t * y e) ^ 2 * Λ]
  have bound : ∑ e ∈ L, 2 * (t * y e) ^ 2 * Λ ≤ 2 * t ^ 2 * Λ * L.card := by
    refine (sum_le_card_nsmul L _ (2 * t ^ 2 * Λ) fun e _ => ?_).trans (le_of_eq ?_)
    · have : (t * y e) ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg t0.le (hy e).1) (mul_le_of_le_one_right t0.le (hy e).2) 2
      have := mul_le_mul_of_nonneg_right this Λ0.le
      linarith
    · rw [nsmul_eq_mul]; ring
  have markov : ∀ ω, D.law ω * (if ∑ e ∈ L, y e * P ω e < ∑ e ∈ L, y e - z then (1 : ℝ) else 0) ≤
      Real.exp (-(t * z)) * (D.law ω * Real.exp (∑ e ∈ L, -(t * y e) * (P ω e - m e))) := by
    intro ω
    have e : Real.exp (-(t * z)) * (D.law ω * Real.exp (∑ e ∈ L, -(t * y e) * (P ω e - m e))) =
        D.law ω * Real.exp (∑ e ∈ L, -(t * y e) * (P ω e - m e) - t * z) := by
      rw [sub_eq_neg_add, Real.exp_add]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (IData.law_nonneg h ω)
    split_ifs with c
    swap
    · exact (Real.exp_pos _).le
    refine Real.one_le_exp ?_
    have s : ∑ e ∈ L, -(t * y e) * (P ω e - m e) = t * (∑ e ∈ L, y e * m e - ∑ e ∈ L, y e * P ω e) := by
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by ring
    have ym : ∑ e ∈ L, y e ≤ ∑ e ∈ L, y e * m e :=
      sum_le_sum fun e he => le_mul_of_one_le_right (hy e).1 (m1 e he)
    rw [s, ← mul_sub]
    exact mul_nonneg t0.le (by linarith)
  refine (sum_le_sum fun ω _ => markov ω).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mgf.trans (Real.exp_le_exp.2 bound)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  apply le_of_eq
  have e81 : Λ = 81 / qP n ^ 4 := by rw [hΛ, div_pow]; norm_num
  rw [ht, e81]
  have q4 := (pow_pos q0 4).ne'
  field_simp
  ring

/-! ## The certificates of one forest -/

namespace SForest

variable {V : Type*} [Fintype V] [DecidableEq V] (F : SForest V)

/-- **The certificate bound, one level**: the certified indicators `[v ∈ c]`, `v` of parity `Q`, concentrate around
`(1 - z) E (bit v)`, under the joint law of certificates and edges (`certFam_joint`). -/
theorem cert_mgf (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (a : V → ℝ) (aP : ∀ v, F.isP v = true → a v = 0) :
    ∑ S ∈ F.edges.powerset, F.law0 S * ∑ c : Finset V,
        (∏ v, F.gfac z v (decide (v ∈ c)) (S ∩ inc F.edges v).card) *
          Real.exp (∑ v, a v * ((if v ∈ c then 1 else 0) -
            (1 - z) * ∑ T ∈ F.edges.powerset, F.law0 T * F.bit v T)) ≤
      Real.exp (∑ v, a v ^ 2) := by
  classical
  set mean : V → ℝ := fun v => ∑ T ∈ F.edges.powerset, F.law0 T * F.bit v T with hmean
  set s := F.edges.powerset.filter (fun S => F.law0 S ≠ 0) with hs
  have sums : ∀ f : Finset (Sym2 V) → ℝ, ∑ S ∈ s, F.law0 S * f S = ∑ S ∈ F.edges.powerset, F.law0 S * f S :=
    fun f => sum_filter_of_ne fun S _ h c => h (by rw [c, zero_mul])
  have total : ∑ S ∈ s, F.law0 S = 1 := by
    have := sums (fun _ => 1)
    simp only [mul_one] at this
    rw [this, F.law0_sum]
  -- given the edges, the certificates are independent coins
  have coins : ∀ S ∈ s, ∑ c : Finset V,
      (∏ v, F.gfac z v (decide (v ∈ c)) (S ∩ inc F.edges v).card) *
        Real.exp (∑ v, a v * ((if v ∈ c then 1 else 0) - (1 - z) * mean v)) ≤
      Real.exp (∑ v, a v ^ 2 / 8) * Real.exp (∑ v, a v * (1 - z) * (F.bit v S - mean v)) := by
    intro S hS
    have law := (mem_filter.1 hS).2
    set g : V → Bool → ℝ := fun v b => F.gfac z v b (S ∩ inc F.edges v).card with hg
    set ex : V → Bool → ℝ := fun v b => Real.exp (a v * ((if b then 1 else 0) - (1 - z) * mean v)) with hex
    have fac : ∑ c : Finset V, (∏ v, g v (decide (v ∈ c))) *
          Real.exp (∑ v, a v * ((if v ∈ c then 1 else 0) - (1 - z) * mean v)) =
        ∏ v, (g v true * ex v true + g v false * ex v false) := by
      rw [prod_add, powerset_univ]
      refine sum_congr rfl fun c _ => ?_
      have e : Real.exp (∑ v, a v * ((if v ∈ c then 1 else 0) - (1 - z) * mean v)) =
          ∏ v, ex v (decide (v ∈ c)) := by
        rw [Real.exp_sum]
        refine prod_congr rfl fun v _ => ?_
        simp only [hex, decide_eq_true_eq]
      rw [e, ← prod_mul_distrib, ← prod_sdiff (subset_univ c)]
      refine (mul_comm _ _).trans (congrArg₂ (· * ·) ?_ ?_)
      · exact prod_congr rfl fun v hv => by rw [decide_eq_true hv]
      · exact prod_congr rfl fun v hv => by rw [decide_eq_false (mem_sdiff.1 hv).2]
    change ∑ c : Finset V, (∏ v, g v (decide (v ∈ c))) * _ ≤ _
    rw [fac, ← Real.exp_add, ← sum_add_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun v _ => add_nonneg (mul_nonneg (F.gfac_nonneg _ _ _ _) (Real.exp_pos _).le)
      (mul_nonneg (F.gfac_nonneg _ _ _ _) (Real.exp_pos _).le)) fun v _ => ?_
    cases hP : F.isP v
    swap
    · rw [aP v hP]
      have e1 : ∀ b, ex v b = 1 := fun b => by simp only [hex, aP v hP, zero_mul, Real.exp_zero]
      rw [e1, e1, mul_one, mul_one]
      simp only [hg]
      rw [F.gfac_P z hP, F.gfac_P z hP]
      simp
    have b := F.bit_01 law v
    have b' : F.bitc v (S ∩ inc F.edges v).card = 0 ∨ F.bitc v (S ∩ inc F.edges v).card = 1 := b
    set p := (1 - z) * F.bit v S with hp
    have gt : g v true = p := by
      simp only [hg]
      rw [F.gfac_Q z hP true hz hz1 b', if_pos rfl]; rfl
    have gf : g v false = 1 - p := by
      simp only [hg]
      rw [F.gfac_Q z hP false hz hz1 b']; rfl
    have p0 : 0 ≤ p := by
      rw [hp]
      rcases b with e | e <;> rw [e]
      · simp
      · rw [mul_one]; linarith
    have p1 : p ≤ 1 := by
      rw [hp]
      rcases b with e | e <;> rw [e]
      · simp
      · rw [mul_one]; linarith
    have tp := two_point p (a v) p0 p1
    have eq : g v true * ex v true + g v false * ex v false =
        Real.exp (a v * (1 - z) * (F.bit v S - mean v)) *
          ((1 - p) * Real.exp (-p * a v) + p * Real.exp ((1 - p) * a v)) := by
      rw [gt, gf]
      have e1 : ex v true = Real.exp (a v * (1 - z) * (F.bit v S - mean v)) * Real.exp ((1 - p) * a v) := by
        simp only [hex, if_true]
        rw [← Real.exp_add, hp]; ring_nf
      have e0 : ex v false = Real.exp (a v * (1 - z) * (F.bit v S - mean v)) * Real.exp (-p * a v) := by
        simp only [hex, Bool.false_eq_true, if_false]
        rw [← Real.exp_add, hp]; ring_nf
      rw [e1, e0]; ring
    rw [eq, add_comm (a v ^ 2 / 8), Real.exp_add]
    exact mul_le_mul_of_nonneg_left tp (Real.exp_pos _).le
  -- the bits concentrate
  have nc : ∀ (U : Finset V) (β : V → ℝ) (u v : V), u ≠ v →
      wcov s (Combined.Draw.cw F.law0 F.bit U β) (F.bit u) (F.bit v) ≤ 0 := by
    intro U β u v huv
    set g : V → ℕ → ℝ := fun w d => if w ∉ U → F.bitc w d = β w then 1 else 0 with hg
    have g0 : ∀ w d, 0 ≤ g w d := fun w d => by simp only [hg]; split_ifs <;> norm_num
    have gw' : ∀ S, gw F.edges (fun w T => F.phi w T * g w T.card) S = Combined.Draw.cw F.law0 F.bit U β S := by
      intro S
      have a1 : gw F.edges (fun w T => F.phi w T * g w T.card) S =
          F.law0 S * ∏ w, g w (S ∩ inc F.edges w).card := by
        rw [← F.gw_phi]; simp only [gw, prod_mul_distrib]
      have b1 : ∏ w, g w (S ∩ inc F.edges w).card = if (∀ w ∉ U, F.bit w S = β w) then 1 else 0 := by
        simp only [hg]
        rw [prod_boole]
        simp only [mem_univ, forall_true_left]
        rfl
      rw [a1, b1]
      unfold Combined.Draw.cw
      split_ifs <;> ring
    have ext : wcov s (Combined.Draw.cw F.law0 F.bit U β) (F.bit u) (F.bit v) =
        wcov F.edges.powerset (gw F.edges (fun w T => F.phi w T * g w T.card)) (F.bit u) (F.bit v) := by
      have e : ∀ h : Finset (Sym2 V) → ℝ, ∑ S ∈ s, Combined.Draw.cw F.law0 F.bit U β S * h S =
          ∑ S ∈ F.edges.powerset, gw F.edges (fun w T => F.phi w T * g w T.card) S * h S := by
        intro h
        rw [sum_congr rfl fun S (_ : S ∈ F.edges.powerset) => by rw [gw' S]]
        refine sum_subset (filter_subset _ _) fun S hS hn => ?_
        have : F.law0 S = 0 := by
          by_contra c
          exact hn (mem_filter.2 ⟨hS, c⟩)
        unfold Combined.Draw.cw
        rw [this, ite_self, zero_mul]
      have e1 := e (fun _ => 1)
      simp only [mul_one] at e1
      unfold wcov
      rw [e1, e (F.bit u), e (F.bit v), e (fun S => F.bit u S * F.bit v S)]
    rw [ext]
    exact F.bit_cov g g0 huv
  have key := reveal (s := s) (w := F.law0) (X := F.bit) (fun S _ => F.law0_nonneg)
    (fun u S hS => F.bit_01 (mem_filter.1 hS).2 u)
    (fun S hS _ => F.bit_total (mem_powerset.1 (mem_filter.1 hS).1)) nc (fun v => a v * (1 - z))
  rw [total, one_mul] at key
  simp only [div_one, sums] at key
  rw [← sums]
  refine (sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (coins S hS) F.law0_nonneg).trans ?_
  have : ∑ S ∈ s, F.law0 S * (Real.exp (∑ v, a v ^ 2 / 8) *
        Real.exp (∑ v, a v * (1 - z) * (F.bit v S - mean v))) =
      Real.exp (∑ v, a v ^ 2 / 8) *
        ∑ S ∈ s, F.law0 S * Real.exp (∑ v, a v * (1 - z) * (F.bit v S - mean v)) := by
    rw [mul_sum]; exact sum_congr rfl fun S _ => by ring
  rw [this, sums]
  refine (mul_le_mul_of_nonneg_left key (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have zz : (1 - z) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left zz (sq_nonneg (a v))
  rw [mul_pow]
  linarith [sq_nonneg (a v)]

end SForest

end Combined.Draw
