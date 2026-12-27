module

public import HamBip.Low.Chain
public import HamBip.Low.TwoBlocks
public import LatinSeq.Theorem

/-!
# The lower bound (9.2)
-/

@[expose] public section

namespace HamBip.Low

open Finset Filter Equiv HamBip.Conc LatinSeq.Counting
open LatinSeq (Bip regs Emu Z zbar bsize tendsto_bsize)
open scoped Classical Topology

noncomputable section

variable {n t j k m : ℕ}

/-! ## The first and the last step of the product -/

/-- The prefixes by the graph which remains. -/
def W (n t m : ℕ) (G : Bip n) : ℕ := (univ.filter fun w : Pre n t m => Adm w ∧ rm w = G).card

theorem sum_W (g : Bip n → ℝ) : ∑ G, (W n t m G : ℝ) * g G = ∑ w ∈ univ.filter (fun w : Pre n t m => Adm w), g (rm w) := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun w : Pre n t m => Adm w) (t := univ) (g := rm)
    fun w _ => mem_univ _]
  refine sum_congr rfl fun G _ => ?_
  have val : ∀ w ∈ (univ.filter fun w : Pre n t m => Adm w).filter (fun w => rm w = G), g (rm w) = g G := fun w hw => by
    rw [(mem_filter.1 hw).2]
  rw [sum_congr rfl val, sum_const, nsmul_eq_mul, filter_filter]
  rfl

/-- The base of the product inequality: the average of `f` over the graphs after the single matchings. -/
theorem base {L : ℕ} (h : t + 2 * L = n) : ∑ G, rho0 n t G * gf n L G = (Dn n : ℝ) / Pn n ∨ t ≠ n % 2 := by
  by_cases ht : t = n % 2
  swap
  · exact .inr ht
  left
  have hL : L = n / 2 := by omega
  have Phpos : 0 < Ph n L := Ph_pos (by omega)
  have e : ∑ G, rho0 n t G * gf n L G =
      ((n.factorial : ℝ) ^ t)⁻¹ * (∑ G, (W n t 0 G : ℝ) * (HC L G : ℝ)) / Ph n L := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun G _ => ?_
    unfold rho0 gf W
    ring
  have c : ∑ w ∈ univ.filter (fun w : Pre n t 0 => Adm w), (HC L (rm w) : ℝ) = (full n t (0 + L)).card := by
    have v : ∀ w ∈ univ.filter (fun w : Pre n t 0 => Adm w), (HC L (rm w) : ℝ) = (compl w L).card := fun w hw => by
      rw [HC_rm (k := 0) (by omega) (mem_filter.1 hw).2]
    rw [sum_congr rfl v]
    have s := sum_compl (n := n) (t := t) (k := 0) (b := L) (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at s
    rw [← s, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with a
    · rfl
    · have : compl w L = ∅ := filter_eq_empty_iff.2 fun Q _ hQ => a (adm_append.1 hQ).1
      rw [this, card_empty, Nat.cast_zero]
  have d : (full n t (0 + L)).card = Dn n := by
    unfold Dn
    rw [Nat.zero_add, ht, hL]
  rw [e, sum_W fun G => (HC L G : ℝ), c, d]
  unfold Pn
  rw [← ht, ← hL, inv_mul_eq_div, div_div]

theorem sum_rho_le (n2 : 2 ≤ n) (ht : t = n % 2) {L : ℕ} (h : t + 2 * L = n) : ∀ m ≤ L,
    ∑ G, rho n t m G * gf n (L - m) G ≤ (Dn n : ℝ) / Pn n := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [Nat.sub_zero]
    exact le_of_eq ((base h).resolve_right fun q => q ht)
  | succ m ih =>
    intro hm
    refine le_trans ?_ (ih (by omega))
    obtain ⟨i, hi⟩ : ∃ i, L - m = i + 1 := ⟨L - m - 1, by omega⟩
    have hi' : L - (m + 1) = i := by omega
    have d : n - t - 2 * m = 2 * (i + 1) := by omega
    rw [hi', hi]
    change ∑ G, T (fun H => wt n (n - t - 2 * m) H * rho n t m H) G * gf n i G ≤ _
    rw [sum_T_mul, d]
    refine sum_le_sum fun G _ => ?_
    have hz : 0 < hbar n (2 * (i + 1)) := hbar_pos (by omega) (by omega)
    have hP : 0 < Ph n i := Ph_pos (by omega)
    have hPs : Ph n (i + 1) = Ph n i * hbar n (2 * (i + 1)) := by
      unfold Ph; rw [prod_Icc_succ_top (by omega)]
    have hsum : ∑ q ∈ hpIn G, gf n i (del G q) = hbar n (2 * (i + 1)) * gf n (i + 1) G := by
      unfold gf
      rw [← sum_div, hPs, HC_succ, Nat.cast_sum]
      field_simp
    rw [hsum]
    have hff : 0 ≤ gf n (i + 1) G := by
      unfold gf; rw [hPs]; positivity
    have key : wt n (2 * (i + 1)) G / HP G * hbar n (2 * (i + 1)) ≤ 1 := by
      rcases eq_or_ne (HP G) 0 with h0 | h0
      · simp [wt_of_zero h0]
      have hZ : (0 : ℝ) < HP G := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hw : wt n (2 * (i + 1)) G ≤ HP G / hbar n (2 * (i + 1)) := by
        refine max_le (by positivity) ?_
        have := le_abs_self (1 - (HP G : ℝ) / hbar n (2 * (i + 1)))
        rw [abs_sub_comm] at this
        linarith
      rw [div_mul_eq_mul_div, div_le_one hZ]
      rwa [le_div_iff₀ hz] at hw
    have hmul := mul_le_mul_of_nonneg_right key (mul_nonneg (rho_nonneg (n := n) (t := t) m G) hff)
    rw [one_mul] at hmul
    refine le_trans (le_of_eq ?_) hmul
    ring

/-! ## The first steps -/

theorem mass_zero (n2 : 2 ≤ n) (ht : t ≤ 1) : mass n t 0 = 1 := by
  unfold mass
  have e : ∀ G, rho n t 0 G = ((n.factorial : ℝ) ^ t)⁻¹ * (W n t 0 G : ℝ) := fun G => rfl
  simp only [e]
  rw [← mul_sum]
  have c : (∑ G, (W n t 0 G : ℝ)) = (n.factorial : ℝ) ^ t := by
    have h := sum_W (n := n) (t := t) (m := 0) fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h
    rw [h]
    have all : (univ.filter fun w : Pre n t 0 => Adm w) = univ := by
      refine filter_true_of_mem fun w _ => ⟨?_, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun _ j => j.elim0⟩
      intro i j ij
      exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) ij
    have card : Fintype.card (Pre n t 0) = n.factorial ^ t := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_perm, Fintype.card_fin, pow_zero, mul_one]
    rw [all, card_univ, card, Nat.cast_pow]
  have f : (0 : ℝ) < (n.factorial : ℝ) ^ t := by
    have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    positivity
  rw [c, inv_mul_cancel₀ f.ne']

/-- The lower bounds of the number of choices. -/
def Cm (n t : ℕ) (ε : ℝ) (m : ℕ) : ℝ :=
  ((n.factorial : ℝ) ^ t)⁻¹ * ∏ i ∈ range m, (Real.exp (-(2 * ((t + 2 * i : ℕ) : ℝ)) - ε) * Fn n)⁻¹

theorem Cm_nonneg (ε : ℝ) : 0 ≤ Cm n t ε m := by
  unfold Cm
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => inv_nonneg.2 (mul_pos (Real.exp_pos _) (Fn_pos n)).le)

theorem sum_W_le (K : Bip n) : ∑ q ∈ hpIn Kᶜ, W n t m (K ⊔ Pg q) ≤ W n t (m + 1) K := by
  unfold W
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p => (p.2.1, Fin.snoc (α := fun _ => Pr n) p.2.2 p.1)) (fun p hp' => ?_)
    fun p _ p' _ h => ?_
  · obtain ⟨hq, hw⟩ := mem_sigma.1 (mem_coe.1 hp')
    obtain ⟨-, a, b⟩ := mem_filter.1 hw
    have m' : p.1 ∈ hpIn (rm ((p.2.1, p.2.2) : Pre n t m)) := by
      change p.1 ∈ hpIn (rm p.2)
      rw [b]; exact (del_sup hq).1
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, adm_snoc.2 ⟨a, m'⟩, ?_⟩)
    have r : rm ((p.2.1, Fin.snoc (α := fun _ => Pr n) p.2.2 p.1) : Pre n t (m + 1)) = del (rm p.2) p.1 := by
      funext c s
      refine propext ?_
      change (_ ∧ ∀ i, ¬edg (Fin.snoc (α := fun _ => Pr n) p.2.2 p.1 i) c s) ↔ (_ ∧ ∀ i, _) ∧ _
      rw [Fin.forall_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact and_assoc.symm
    rw [r, b, (del_sup hq).2]
  · obtain ⟨q, w⟩ := p
    obtain ⟨q', w'⟩ := p'
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨x, y⟩ := Fin.snoc_inj.1 h2
    have : w = w' := Prod.ext h1 x
    subst this y
    rfl

theorem rho_le (n2 : 2 ≤ n) {ε : ℝ} (M : ℕ) (hM : t + 2 * M ≤ n)
    (low : ∀ i < M, ∀ G ∈ regs n (n - (t + 2 * i)), Real.exp (-(2 * ((t + 2 * i : ℕ) : ℝ)) - ε) * Fn n ≤ HP G) :
    ∀ m ≤ M, ∀ G, rho n t m G ≤ Cm n t ε m * W n t m G := by
  intro m
  induction m with
  | zero =>
    intro _ G
    unfold Cm
    rw [prod_range_zero, mul_one]
    exact le_rfl
  | succ m ih =>
    intro hm K
    refine (T_mono (ρ' := rho n t m) (fun G => mul_le_of_le_one_left (rho_nonneg m G) (wt_le_one G)) K).trans ?_
    rw [T_eq_sum]
    have hC : Cm n t ε (m + 1) = Cm n t ε m * (Real.exp (-(2 * ((t + 2 * m : ℕ) : ℝ)) - ε) * Fn n)⁻¹ := by
      unfold Cm; rw [prod_range_succ, mul_assoc]
    have each : ∀ q ∈ hpIn Kᶜ, rho n t m (K ⊔ Pg q) / HP (K ⊔ Pg q) ≤ Cm n t ε (m + 1) * W n t m (K ⊔ Pg q) := by
      intro q _
      by_cases hG : K ⊔ Pg q ∈ regs n (n - t - 2 * m)
      swap
      · rw [rho_support n2 m (by omega) _ hG, zero_div]
        exact mul_nonneg (Cm_nonneg _) (Nat.cast_nonneg _)
      rw [show n - t - 2 * m = n - (t + 2 * m) by omega] at hG
      have h1 := low m (by omega) _ hG
      have pos := mul_pos (Real.exp_pos (-(2 * ((t + 2 * m : ℕ) : ℝ)) - ε)) (Fn_pos n)
      rw [hC, div_eq_mul_inv]
      refine (mul_le_mul (ih (by omega) (K ⊔ Pg q)) (inv_anti₀ pos h1) (by positivity)
        (mul_nonneg (Cm_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
      ring
    refine (sum_le_sum each).trans ?_
    rw [← mul_sum, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast sum_W_le K) (Cm_nonneg _)

theorem mass_first (n2 : 2 ≤ n) (ht : t ≤ 1) {ε : ℝ} (ε0 : 0 ≤ ε) (ε4 : 4 * ε ≤ 1) (M : ℕ) (hM : t + 2 * M ≤ n)
    (two : ∀ i < M, ∀ G ∈ regs n (n - (t + 2 * i)),
      Real.exp (-(2 * ((t + 2 * i : ℕ) : ℝ)) - ε) * Fn n ≤ HP G ∧
        (HP G : ℝ) ≤ Real.exp (-(2 * ((t + 2 * i : ℕ) : ℝ)) + ε) * Fn n) :
    ∀ m ≤ M, (1 - 4 * ε) ^ m ≤ mass n t m := by
  intro m
  induction m with
  | zero => intro _; rw [mass_zero n2 ht, pow_zero]
  | succ m ih =>
    intro hm
    rw [pow_succ', mass_succ]
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans ?_
    unfold mass
    rw [mul_sum]
    refine sum_le_sum fun G _ => ?_
    by_cases hG : G ∈ regs n (n - t - 2 * m)
    swap
    · rw [rho_support n2 m (by omega) G hG]; simp
    refine mul_le_mul_of_nonneg_right ?_ (rho_nonneg m G)
    have e : n - t - 2 * m = n - (t + 2 * m) := by omega
    rw [e] at hG ⊢
    have h1 := two m (by omega) G hG
    set i := t + 2 * m with hi
    have h2 := hbar_bounds (n := n) (i := i) (ε := ε) (by omega) (two m (by omega))
    set A : ℝ := Real.exp (-(2 * (i : ℝ))) * Fn n with hA
    have A0 : 0 < A := mul_pos (Real.exp_pos _) (Fn_pos n)
    have split : ∀ e : ℝ, Real.exp (-(2 * (i : ℝ)) + e) * Fn n = Real.exp e * A := fun e => by
      rw [hA, Real.exp_add]; ring
    have q1 : Real.exp (-ε) * A ≤ HP G ∧ (HP G : ℝ) ≤ Real.exp ε * A := by
      rw [← split, ← split, ← sub_eq_add_neg]; exact h1
    have q2 : Real.exp (-ε) * A ≤ hbar n (n - i) ∧ hbar n (n - i) ≤ Real.exp ε * A := by
      rw [← split, ← split, ← sub_eq_add_neg]; exact h2
    clear h1 h2
    have h1 := q1
    have h2 := q2
    have hz : 0 < hbar n (n - i) := lt_of_lt_of_le (mul_pos (Real.exp_pos _) A0) h2.1
    have hup : (HP G : ℝ) / hbar n (n - i) ≤ Real.exp (2 * ε) := by
      rw [div_le_iff₀ hz]
      refine h1.2.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2.1 (Real.exp_pos _).le))
      have e1 : Real.exp (2 * ε) * Real.exp (-ε) = Real.exp ε := by rw [← Real.exp_add]; congr 1; ring
      rw [← e1]; ring
    have hlo : Real.exp (-(2 * ε)) ≤ (HP G : ℝ) / hbar n (n - i) := by
      rw [le_div_iff₀ hz]
      refine (mul_le_mul_of_nonneg_left h2.2 (Real.exp_pos _).le).trans (le_trans (le_of_eq ?_) h1.1)
      have e2 : Real.exp (-(2 * ε)) * Real.exp ε = Real.exp (-ε) := by rw [← Real.exp_add]; congr 1; ring
      rw [← e2]; ring
    have hc : Real.exp (2 * ε) - 1 ≤ 4 * ε := by
      have h := Real.abs_exp_sub_one_le (x := 2 * ε) (by rw [abs_of_nonneg] <;> linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ 2 * ε)] at h
      linarith [le_abs_self (Real.exp (2 * ε) - 1)]
    have hlo' := Real.add_one_le_exp (-(2 * ε))
    refine le_trans ?_ (le_max_right _ _)
    have : |(HP G : ℝ) / hbar n (n - i) - 1| ≤ 4 * ε := by
      rw [abs_le]; constructor <;> linarith
    linarith

/-! ## Telescoping -/

theorem telescope (n2 : 2 ≤ n) {L b s : ℕ} (h : t + 2 * L = n) (ht : t ≤ 1) (hb : b + b ≤ L) (hs : s ≤ 2 * b) :
    ex n t (L - b) - mass n t (L - b) ≤ ex n t b - mass n t b + 3 * ∑ i ∈ Icc s n, er1 n i := by
  have key : ∀ m, b ≤ m → m ≤ L - b → ex n t m - mass n t m ≤ ex n t b - mass n t b +
      ∑ i ∈ Ico b m, (2 * er1 n (n - t - 2 * i) + er1 n (n - (n - t - 2 * (i + 1)))) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      intro h'
      rw [sum_Ico_succ_top hm]
      linarith [ih (by omega), step (t := t) n2 (m := m) (by omega)]
  refine (key _ (by omega) le_rfl).trans (add_le_add le_rfl ?_)
  have reindex : ∀ f : ℕ → ℕ, Set.InjOn f (Ico b (L - b)) → (∀ i ∈ Ico b (L - b), f i ∈ Icc s n) →
      ∑ i ∈ Ico b (L - b), er1 n (f i) ≤ ∑ i ∈ Icc s n, er1 n i := by
    intro f hf hmem
    rw [← sum_image hf]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hmem) fun _ _ _ => er1_nonneg _ _
  have h1 := reindex (fun i => n - t - 2 * i)
    (fun x hx y hy q => by
      simp only [coe_Ico, Set.mem_Ico] at hx hy q
      omega)
    (fun i hi => by rw [mem_Ico] at hi; rw [mem_Icc]; omega)
  have h2 := reindex (fun i => n - (n - t - 2 * (i + 1)))
    (fun x hx y hy q => by
      simp only [coe_Ico, Set.mem_Ico] at hx hy q
      omega)
    (fun i hi => by rw [mem_Ico] at hi; rw [mem_Icc]; omega)
  rw [sum_add_distrib, ← mul_sum]
  linarith

/-! ## The end of the chain -/

theorem final_bound (n2 : 2 ≤ n) (ht : t = n % 2) {L b : ℕ} (h : t + 2 * L = n) (hb : b ≤ L) {δ v : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hv : Emu n (2 * b) (fun G => (gf n b G - 1) ^ 2) = v) :
    (1 - δ) * (mass n t (L - b) - (v / δ ^ 2 + ex n t (L - b))) ≤ (Dn n : ℝ) / Pn n := by
  have hdb : L - (L - b) = b := by omega
  have d : n - t - 2 * (L - b) = 2 * b := by omega
  have q := sum_rho_le n2 ht h (L - b) (Nat.sub_le _ _)
  rw [hdb] at q
  refine le_trans ?_ q
  have hff : ∀ G, 0 ≤ gf n b G := by
    intro G
    have : 0 < Ph n b := Ph_pos (by omega)
    unfold gf; positivity
  set bad : Bip n → ℝ := fun G => (gf n b G - 1) ^ 2 / δ ^ 2 with hbad
  have hbad0 : ∀ G, 0 ≤ bad G := fun G => by positivity
  have hpt : ∀ G, (1 - δ) * (rho n t (L - b) G -
        (mu n (2 * b) G * bad G + max 0 (rho n t (L - b) G - mu n (2 * b) G)))
      ≤ rho n t (L - b) G * gf n b G := by
    intro G
    have hr := rho_nonneg (n := n) (t := t) (L - b) G
    have hmu := mu_nonneg (n := n) (j := 2 * b) G
    have hR := mul_nonneg hr (hff G)
    have hex := le_max_left 0 (rho n t (L - b) G - mu n (2 * b) G)
    have hmb := mul_nonneg hmu (hbad0 G)
    rcases le_or_gt (1 - δ) (gf n b G) with hg | hg
    · have h1 := mul_le_mul_of_nonneg_left hg hr
      have h2 := mul_nonneg (sub_nonneg.2 hδ1) (add_nonneg hmb hex)
      linarith
    · have h1 : 1 ≤ bad G := by
        simp only [hbad]
        rw [one_le_div (by positivity)]
        nlinarith
      have h2 : rho n t (L - b) G ≤ mu n (2 * b) G * bad G + max 0 (rho n t (L - b) G - mu n (2 * b) G) := by
        have := le_mul_of_one_le_right hmu h1
        linarith [le_max_right 0 (rho n t (L - b) G - mu n (2 * b) G)]
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hδ1) ?_) hR
      linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum fun G _ => hpt G)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_mu_mul]
  have e1 : Emu n (2 * b) bad = v / δ ^ 2 := by
    unfold Emu at hv ⊢
    simp only [hbad]
    rw [← sum_div, div_right_comm, hv]
  have e2 : ex n t (L - b) = ∑ G, max 0 (rho n t (L - b) G - mu n (2 * b) G) := by
    unfold ex; rw [d]
  rw [e1, e2]
  rfl

/-! ## The excess after the first `b` pairs -/

theorem abs_avg_le (s : Finset (Bip n)) (g : Bip n → ℝ) :
    (∑ G ∈ s, |g G|) / s.card ≤ Real.sqrt ((∑ G ∈ s, g G ^ 2) / s.card) :=
  LatinSeq.Lower.abs_avg_le s g

/-- The excess is bounded by the distance between the upper bound of `rho` and the uniform law, on the complements. -/
theorem ex_le (n2 : 2 ≤ n) {ε : ℝ} {b : ℕ} (hb : t + 2 * b ≤ n)
    (le : ∀ G, rho n t b G ≤ Cm n t ε b * W n t b G) :
    ex n t b ≤ ∑ H ∈ regs n (t + 2 * b), |Cm n t ε b * W n t b Hᶜ - ((regs n (t + 2 * b)).card : ℝ)⁻¹| := by
  have d : n - t - 2 * b = n - (t + 2 * b) := by omega
  have pt : ∀ G, max 0 (rho n t b G - mu n (n - t - 2 * b) G) ≤
      if G ∈ regs n (n - (t + 2 * b)) then |Cm n t ε b * W n t b G - ((regs n (t + 2 * b)).card : ℝ)⁻¹| else 0 := by
    intro G
    split_ifs with hG
    swap
    · rw [rho_support n2 b hb G (d ▸ hG), mu, if_neg (d ▸ hG), sub_self, max_self]
    refine max_le (abs_nonneg _) ?_
    rw [mu, if_pos (d ▸ hG), d, ← card_regs_compl hb]
    exact (sub_le_sub_right (le G) _).trans (le_abs_self _)
  unfold ex
  refine (sum_le_sum fun G _ => pt G).trans (le_of_eq ?_)
  rw [sum_ite_mem, univ_inter]
  exact (LatinSeq.Lower.sum_compl_regs (n := n) (j := t + 2 * b) hb
    fun G => |Cm n t ε b * W n t b G - ((regs n (t + 2 * b)).card : ℝ)⁻¹|).symm

/-- The remaining graph is the complement of `H` exactly when the union is `H`. -/
theorem rm_compl_iff (w : Pre n t m) (H : Bip n) :
    rm w = Hᶜ ↔ ∀ c s, H c s ↔ (∃ i, w.1 i c = s) ∨ ∃ a, edg (w.2 a) c s := by
  have key : rm w = Hᶜ ↔ ∀ c s, rm w c s ↔ ¬H c s :=
    ⟨fun h c s => by rw [h]; rfl, fun h => funext fun c => funext fun s => propext (h c s)⟩
  rw [key]
  refine forall_congr' fun c => forall_congr' fun s => ?_
  unfold rm
  have e : ((∀ i, w.1 i c ≠ s) ∧ ∀ i, ¬edg (w.2 i) c s) ↔ ¬((∃ i, w.1 i c = s) ∨ ∃ a, edg (w.2 a) c s) := by
    rw [not_or, not_exists, not_exists]
  rw [e, not_iff_not]
  exact Iff.comm

theorem W_zero (H : Bip n) : W n 0 m Hᶜ = HC m H := by
  unfold W HC
  refine card_bij (fun w _ => w.2) (fun w hw => ?_) (fun a _ b _ h => Prod.ext (funext fun i => i.elim0) h)
    fun P hP => ?_
  · obtain ⟨-, a, r⟩ := mem_filter.1 hw
    have q := (rm_compl_iff w H).1 r
    refine mem_filter.2 ⟨mem_univ _, a.2.1, fun c s => (q c s).trans ?_⟩
    exact ⟨fun x => x.resolve_left fun ⟨i, _⟩ => i.elim0, Or.inr⟩
  · obtain ⟨-, g, u⟩ := mem_filter.1 hP
    refine ⟨(Fin.elim0, P), mem_filter.2 ⟨mem_univ _, ⟨fun i => i.elim0, g, fun i => i.elim0⟩, ?_⟩, rfl⟩
    refine (rm_compl_iff _ H).2 fun c s => (u c s).trans ?_
    exact ⟨Or.inr, fun x => x.resolve_left fun ⟨i, _⟩ => i.elim0⟩

theorem W_one (H : Bip n) : W n 1 m Hᶜ = ∑ σ ∈ LatinSeq.Lower.PM H, HC m (H \ LatinSeq.Counting.mg σ) := by
  unfold W HC
  rw [← card_sigma]
  have sd : ∀ (σ : Perm (Fin n)) (c s : Fin n), (H \ LatinSeq.Counting.mg σ) c s ↔ H c s ∧ ¬σ c = s := fun _ _ _ => Iff.rfl
  refine card_bij (fun w _ => ⟨w.1 0, w.2⟩) (fun w hw => ?_) (fun a _ b _ h => ?_) fun p hp' => ?_
  · obtain ⟨-, a, r⟩ := mem_filter.1 hw
    have q := (rm_compl_iff w H).1 r
    refine mem_sigma.2 ⟨LatinSeq.Lower.mem_PM.2 fun c => (q c _).2 (.inl ⟨0, rfl⟩),
      mem_filter.2 ⟨mem_univ _, a.2.1, fun c s => ?_⟩⟩
    dsimp only
    rw [sd, q]
    constructor
    · rintro ⟨x | x, ne⟩
      · obtain ⟨i, hi⟩ := x
        rw [Subsingleton.elim i 0] at hi
        exact absurd hi ne
      · exact x
    · rintro ⟨i, hi⟩
      refine ⟨.inr ⟨i, hi⟩, fun e => a.2.2 0 i c ?_⟩
      rw [e]; exact hi
  · have h1 : a.1 0 = b.1 0 := congrArg Sigma.fst h
    have h2 : a.2 = b.2 := by
      have := (Sigma.mk.inj h).2
      exact eq_of_heq this
    refine Prod.ext (funext fun i => ?_) h2
    rw [Subsingleton.elim i 0, h1]
  · obtain ⟨hσ, hP⟩ := mem_sigma.1 hp'
    obtain ⟨-, g, u⟩ := mem_filter.1 hP
    have hσ := LatinSeq.Lower.mem_PM.1 hσ
    have dis : ∀ j c, ¬edg (p.2 j) c (p.1 c) := fun j c e => ((u c (p.1 c)).2 ⟨j, e⟩).2 rfl
    refine ⟨(fun _ => p.1, p.2), mem_filter.2 ⟨mem_univ _, ⟨?_, g, fun _ j c => dis j c⟩, ?_⟩, rfl⟩
    · intro i j ij
      exact absurd (Subsingleton.elim i j) ij
    refine (rm_compl_iff _ H).2 fun c s => ?_
    have x := u c s
    rw [sd] at x
    constructor
    · intro h
      by_cases e : p.1 c = s
      · exact .inl ⟨0, e⟩
      · exact .inr (x.1 ⟨h, e⟩)
    · rintro (⟨_, e⟩ | e)
      · exact e ▸ hσ c
      · exact (x.2 e).1

/-- Removing a perfect matching. -/
theorem sum_match {b : ℕ} (hb : 2 * b + 1 ≤ n) (g : Bip n → ℝ) :
    ∑ H ∈ regs n (2 * b + 1), ∑ σ ∈ LatinSeq.Lower.PM H, g (H \ LatinSeq.Counting.mg σ) =
      ∑ K ∈ regs n (2 * b), (Z Kᶜ : ℝ) * g K := by
  have r : ∀ K : Bip n, (Z Kᶜ : ℝ) * g K = ∑ _σ ∈ LatinSeq.Lower.PM Kᶜ, g K := fun K => by
    rw [sum_const, nsmul_eq_mul]; rfl
  simp only [r]
  rw [sum_sigma' (regs n (2 * b + 1)) fun H => LatinSeq.Lower.PM H,
    sum_sigma' (regs n (2 * b)) fun K => LatinSeq.Lower.PM Kᶜ]
  refine sum_bij' (fun p _ => ⟨p.1 \ LatinSeq.Counting.mg p.2, p.2⟩) (fun p _ => ⟨p.1 ⊔ LatinSeq.Counting.mg p.2, p.2⟩)
    (fun p hp' => ?_) (fun p hp' => ?_) (fun p hp' => ?_) (fun p hp' => ?_) fun p _ => rfl
  all_goals obtain ⟨a, c⟩ := mem_sigma.1 hp'
  · exact mem_sigma.2 ⟨LatinSeq.Lower.sdiff_regs a c, (LatinSeq.Lower.sdiff_mg_mem c).1⟩
  · exact mem_sigma.2 ⟨LatinSeq.Lower.sup_regs a c, (LatinSeq.Lower.sup_sdiff_mg c).1⟩
  · have e := (LatinSeq.Lower.sdiff_mg_mem c).2
    change (⟨(p.1 \ LatinSeq.Counting.mg p.2) ⊔ LatinSeq.Counting.mg p.2, p.2⟩ : Σ _ : Bip n, Perm (Fin n)) = p
    rw [e]
  · have e := (LatinSeq.Lower.sup_sdiff_mg c).2
    change (⟨(p.1 ⊔ LatinSeq.Counting.mg p.2) \ LatinSeq.Counting.mg p.2, p.2⟩ : Σ _ : Bip n, Perm (Fin n)) = p
    rw [e]

end

end HamBip.Low
