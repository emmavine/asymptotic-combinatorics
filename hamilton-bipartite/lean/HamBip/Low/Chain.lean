module

public import HamBip.Low.Counts
public import HamBip.Traj.Basic
public import LatinSeq.Lower.Chain

/-!
# The sequential process, seen on graphs
-/

@[expose] public section

namespace HamBip.Low

open Finset Filter Equiv HamBip.Conc LatinSeq.Counting
open LatinSeq (Bip regs Emu bsize)
open scoped Classical Topology

noncomputable section

variable {n j k m : ℕ}

/-- Remove a uniform Hamiltonian pair. -/
def T (ρ : Bip n → ℝ) (K : Bip n) : ℝ := ∑ G, ∑ q ∈ hpIn G, if del G q = K then ρ G / HP G else 0

theorem sup_del {G : Bip n} {q : Pr n} (hq : q ∈ hpIn G) :
    q ∈ hpIn (del G q)ᶜ ∧ del G q ⊔ Pg q = G := by
  obtain ⟨h, sub⟩ := mem_filter.1 hq
  refine ⟨mem_filter.2 ⟨h, fun c s e x => x.2 e⟩, ?_⟩
  funext c s
  refine propext ⟨fun x => x.elim (fun y => y.1) (sub c s), fun g => ?_⟩
  by_cases y : edg q c s
  exacts [.inr y, .inl ⟨g, y⟩]

theorem del_sup {K : Bip n} {q : Pr n} (hq : q ∈ hpIn Kᶜ) : q ∈ hpIn (K ⊔ Pg q) ∧ del (K ⊔ Pg q) q = K := by
  obtain ⟨h, sub⟩ := mem_filter.1 hq
  refine ⟨mem_filter.2 ⟨h, fun c s e => .inr e⟩, ?_⟩
  funext c s
  exact propext ⟨fun ⟨a, x⟩ => a.resolve_right x, fun a => ⟨.inl a, fun e => sub c s e a⟩⟩

theorem T_eq_sum (ρ : Bip n → ℝ) (K : Bip n) : T ρ K = ∑ q ∈ hpIn Kᶜ, ρ (K ⊔ Pg q) / HP (K ⊔ Pg q) := by
  unfold T
  rw [sum_sigma' univ fun G : Bip n => hpIn G, ← sum_filter]
  refine sum_bij' (fun p _ => p.2) (fun q _ => ⟨K ⊔ Pg q, q⟩) (fun p hp' => ?_) (fun q hq => ?_) (fun p hp' => ?_)
    (fun _ _ => rfl) fun p hp' => ?_
  · obtain ⟨a, b⟩ := mem_filter.1 hp'
    rw [← b]
    exact (sup_del (mem_sigma.1 a).2).1
  · exact mem_filter.2 ⟨mem_sigma.2 ⟨mem_univ _, (del_sup hq).1⟩, (del_sup hq).2⟩
  · obtain ⟨a, b⟩ := mem_filter.1 hp'
    have e : K ⊔ Pg p.2 = p.1 := by rw [← b]; exact (sup_del (mem_sigma.1 a).2).2
    change (⟨K ⊔ Pg p.2, p.2⟩ : Σ _ : Bip n, Pr n) = p
    rw [e]
  · obtain ⟨a, b⟩ := mem_filter.1 hp'
    have e : K ⊔ Pg p.2 = p.1 := by rw [← b]; exact (sup_del (mem_sigma.1 a).2).2
    rw [e]

theorem sum_T_mul (ρ g : Bip n → ℝ) : ∑ K, T ρ K * g K = ∑ G, ρ G / HP G * ∑ q ∈ hpIn G, g (del G q) := by
  simp only [T, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_ite_eq univ, if_pos (mem_univ _)]

theorem T_mono {ρ ρ' : Bip n → ℝ} (h : ∀ G, ρ G ≤ ρ' G) (K : Bip n) : T ρ K ≤ T ρ' K := by
  unfold T
  refine sum_le_sum fun G _ => sum_le_sum fun q _ => ?_
  split
  · exact div_le_div_of_nonneg_right (h G) (Nat.cast_nonneg _)
  · exact le_rfl

theorem T_nonneg {ρ : Bip n → ℝ} (h : ∀ G, 0 ≤ ρ G) (K : Bip n) : 0 ≤ T ρ K := by
  unfold T
  refine sum_nonneg fun G _ => sum_nonneg fun q _ => ?_
  split
  · exact div_nonneg (h G) (Nat.cast_nonneg _)
  · exact le_rfl

theorem T_add (ρ ρ' : Bip n → ℝ) (K : Bip n) : T (fun G => ρ G + ρ' G) K = T ρ K + T ρ' K := by
  simp only [T_eq_sum, add_div, sum_add_distrib]

theorem card_q (G : Bip n) : ∑ _q ∈ hpIn G, (1 : ℝ) = HP G := by
  rw [sum_const, nsmul_eq_mul, mul_one]; rfl

theorem sum_T_le {ρ : Bip n → ℝ} (h : ∀ G, 0 ≤ ρ G) : ∑ K, T ρ K ≤ ∑ G, ρ G := by
  have e := sum_T_mul ρ (fun _ => 1)
  simp only [mul_one, card_q] at e
  rw [e]
  refine sum_le_sum fun G _ => ?_
  rcases eq_or_ne (HP G : ℝ) 0 with h0 | h0
  · rw [h0, mul_zero]; exact h G
  · rw [div_mul_cancel₀ _ h0]

theorem sum_T_eq {ρ : Bip n → ℝ} (h : ∀ G, HP G = 0 → ρ G = 0) : ∑ K, T ρ K = ∑ G, ρ G := by
  have e := sum_T_mul ρ (fun _ => 1)
  simp only [mul_one, card_q] at e
  rw [e]
  refine sum_congr rfl fun G _ => ?_
  rcases eq_or_ne (HP G) 0 with h0 | h0
  · rw [h G h0, zero_div, zero_mul]
  · rw [div_mul_cancel₀ _ (by exact_mod_cast h0)]

theorem T_support (n2 : 2 ≤ n) (hj : j + 2 ≤ n) {ρ : Bip n → ℝ} (h : ∀ G, G ∉ regs n (j + 2) → ρ G = 0) {K : Bip n}
    (hK : K ∉ regs n j) : T ρ K = 0 := by
  refine sum_eq_zero fun G _ => sum_eq_zero fun q hq => ?_
  split
  · rename_i e
    by_cases hG : G ∈ regs n (j + 2)
    · exact absurd (e ▸ (del_mem n2 hj hG hq).1) hK
    · rw [h G hG, zero_div]
  · rfl

/-! ## The uniform law and the weights -/

def mu (n j : ℕ) (G : Bip n) : ℝ := if G ∈ regs n j then ((regs n j).card : ℝ)⁻¹ else 0

def wt (n j : ℕ) (G : Bip n) : ℝ := max 0 (1 - |(HP G : ℝ) / hbar n j - 1|)

/-- `E_{μ_j} |HP / y_j - 1|`. -/
def er1 (n j : ℕ) : ℝ := Emu n j fun G => |(HP G : ℝ) / hbar n j - 1|

theorem wt_nonneg (G : Bip n) : 0 ≤ wt n j G := le_max_left _ _

theorem wt_le_one (G : Bip n) : wt n j G ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg ((HP G : ℝ) / hbar n j - 1)])

theorem wt_of_zero {G : Bip n} (h : HP G = 0) : wt n j G = 0 := by simp [wt, h]

theorem mu_nonneg (G : Bip n) : 0 ≤ mu n j G := by unfold mu; split <;> positivity

theorem sum_mu_mul (g : Bip n → ℝ) : ∑ G, mu n j G * g G = Emu n j g := by
  unfold mu Emu
  simp only [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, ← mul_sum, inv_mul_eq_div]

theorem er1_nonneg (n j : ℕ) : 0 ≤ er1 n j := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

/-- The image of the uniform law is close to the uniform law two degrees below. -/
theorem T_mu (n2 : 2 ≤ n) {i : ℕ} (hi : i + 2 ≤ n) :
    ∑ K, |T (mu n (i + 2)) K - mu n i K| ≤ er1 n (i + 2) + er1 n (n - i) := by
  have hz : 0 < hbar n (i + 2) := hbar_pos (by omega) hi
  have hz' : 0 < hbar n (n - i) := hbar_pos (by omega) (Nat.sub_le _ _)
  have hR : ∀ d ≤ n, ((regs n d).card : ℝ) ≠ 0 := fun d hd => (regs_card_pos hd).ne'
  set A : Bip n → ℝ := fun G => mu n (i + 2) G * ((HP G : ℝ) / hbar n (i + 2)) with hA
  have hmean : ∀ d ≤ n, ∑ G ∈ regs n d, (HP G : ℝ) = (regs n d).card * hbar n d := fun d hd => by
    unfold hbar Emu
    rw [mul_div_cancel₀ _ (hR d hd)]
  have hA1 : ∑ G, A G = 1 := by
    rw [hA, sum_mu_mul]
    unfold Emu
    rw [← sum_div, hmean _ hi]
    have := hR _ hi
    have := hz.ne'
    field_simp
  have hTA : ∀ K, T A K = if K ∈ regs n i then
      (HP Kᶜ : ℝ) / (((regs n (i + 2)).card : ℝ) * hbar n (i + 2)) else 0 := by
    intro K
    rw [T_eq_sum]
    split
    · rename_i hK
      have : ∀ q ∈ hpIn Kᶜ, A (K ⊔ Pg q) / HP (K ⊔ Pg q) =
          (((regs n (i + 2)).card : ℝ) * hbar n (i + 2))⁻¹ := by
        intro q hq
        have hmem := (add_mem n2 hi hK hq).1
        have hZ : (HP (K ⊔ Pg q) : ℝ) ≠ 0 := by
          exact_mod_cast (card_pos.2 ⟨q, (del_sup hq).1⟩).ne'
        simp only [hA, mu, if_pos hmem]
        rw [mul_inv]
        field_simp
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rfl
    · rename_i hK
      refine sum_eq_zero fun q hq => ?_
      have hmem : K ⊔ Pg q ∉ regs n (i + 2) := by
        intro h
        have := (del_mem n2 hi h (del_sup hq).1).1
        rw [(del_sup hq).2] at this
        exact hK this
      simp [hA, mu, hmem]
  have compl : ∑ K ∈ regs n i, (HP Kᶜ : ℝ) = ∑ H ∈ regs n (n - i), (HP H : ℝ) :=
    LatinSeq.Lower.sum_compl_regs (n := n) (j := i) (by omega) fun H => (HP H : ℝ)
  have hcard : (regs n i).card = (regs n (n - i)).card := card_regs_compl (by omega)
  have htot : ∑ K ∈ regs n i, (HP Kᶜ : ℝ) = ((regs n (i + 2)).card : ℝ) * hbar n (i + 2) := by
    have h := sum_T_eq (ρ := A) (fun G h => by simp [hA, h])
    rw [hA1] at h
    simp only [hTA] at h
    rw [sum_ite_mem, univ_inter, ← sum_div, div_eq_one_iff_eq] at h
    · exact h
    · exact mul_ne_zero (hR _ hi) hz.ne'
  have htot' : ((regs n (i + 2)).card : ℝ) * hbar n (i + 2) = ((regs n (n - i)).card : ℝ) * hbar n (n - i) := by
    rw [← htot, compl, hmean _ (Nat.sub_le _ _)]
  have h2 : ∑ K, |T A K - mu n i K| = er1 n (n - i) := by
    have hpt : ∀ K, |T A K - mu n i K| = if K ∈ regs n i then
        ((regs n (n - i)).card : ℝ)⁻¹ * |(HP Kᶜ : ℝ) / hbar n (n - i) - 1| else 0 := by
      intro K
      rw [hTA]
      unfold mu
      split
      · rw [htot', hcard]
        have hRpos : (0 : ℝ) < ((regs n (n - i)).card : ℝ)⁻¹ := inv_pos.2 (regs_card_pos (Nat.sub_le _ _))
        rw [← abs_of_pos hRpos, ← abs_mul, abs_of_pos hRpos]
        congr 1
        rw [mul_sub, mul_one, inv_mul_eq_div, div_div, mul_comm (hbar _ _)]
      · simp
    simp only [hpt]
    rw [sum_ite_mem, univ_inter, ← mul_sum,
      LatinSeq.Lower.sum_compl_regs (n := n) (j := i) (by omega) (fun H => |(HP H : ℝ) / hbar n (n - i) - 1|)]
    unfold er1 Emu
    rw [inv_mul_eq_div]
  have h1 : ∑ K, |T (mu n (i + 2)) K - T A K| ≤ er1 n (i + 2) := by
    set D : Bip n → ℝ := fun G => |mu n (i + 2) G - A G| with hD
    have hpt : ∀ K, |T (mu n (i + 2)) K - T A K| ≤ T D K := by
      intro K
      rw [abs_sub_le_iff]
      constructor
      · rw [sub_le_iff_le_add', ← T_add]
        refine T_mono (fun G => ?_) K
        have := le_abs_self (mu n (i + 2) G - A G)
        simp only [hD]; linarith
      · rw [sub_le_iff_le_add', ← T_add]
        refine T_mono (fun G => ?_) K
        have := neg_abs_le (mu n (i + 2) G - A G)
        simp only [hD]; linarith
    refine (sum_le_sum fun K _ => hpt K).trans ((sum_T_le fun G => abs_nonneg _).trans_eq ?_)
    unfold er1
    rw [← sum_mu_mul]
    refine sum_congr rfl fun G _ => ?_
    have : D G = mu n (i + 2) G * |1 - (HP G : ℝ) / hbar n (i + 2)| := by
      conv_rhs => arg 1; rw [← abs_of_nonneg (mu_nonneg (n := n) (j := i + 2) G)]
      rw [← abs_mul, mul_sub, mul_one]
    change D G = _
    rw [this, abs_sub_comm]
  calc ∑ K, |T (mu n (i + 2)) K - mu n i K|
      ≤ ∑ K, (|T (mu n (i + 2)) K - T A K| + |T A K - mu n i K|) := sum_le_sum fun K _ => abs_sub_le _ _ _
    _ ≤ er1 n (i + 2) + er1 n (n - i) := by rw [sum_add_distrib, h2]; linarith

/-! ## The chain -/

/-- The law of the graph after the single matchings. -/
def rho0 (n t : ℕ) (G : Bip n) : ℝ := ((n.factorial : ℝ) ^ t)⁻¹ *
  ((univ.filter fun w : Pre n t 0 => Adm w ∧ rm w = G).card : ℝ)

/-- The weighted law of the graph after `m` pairs have been removed. -/
def rho (n t : ℕ) : ℕ → Bip n → ℝ
  | 0 => rho0 n t
  | m + 1 => T fun G => wt n (n - t - 2 * m) G * rho n t m G

def mass (n t m : ℕ) : ℝ := ∑ G, rho n t m G

def ex (n t m : ℕ) : ℝ := ∑ G, max 0 (rho n t m G - mu n (n - t - 2 * m) G)

variable {t : ℕ}

theorem rho_nonneg : ∀ (m : ℕ) (G : Bip n), 0 ≤ rho n t m G
  | 0, G => by simp only [rho, rho0]; positivity
  | m + 1, G => T_nonneg (fun H => mul_nonneg (wt_nonneg H) (rho_nonneg m H)) G

theorem rho_support (n2 : 2 ≤ n) : ∀ m, t + 2 * m ≤ n → ∀ G, G ∉ regs n (n - t - 2 * m) → rho n t m G = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ G hG
    simp only [rho, rho0]
    rw [card_eq_zero.2, Nat.cast_zero, mul_zero]
    refine filter_eq_empty_iff.2 fun w _ h => hG ?_
    have := Traj.rm_regs n2 h.1
    rwa [h.2] at this
  | succ m ih =>
    intro hm G hG
    refine T_support n2 (j := n - t - 2 * (m + 1)) (by omega) (fun H hH => ?_) hG
    rw [show n - t - 2 * (m + 1) + 2 = n - t - 2 * m by omega] at hH
    rw [ih (by omega) H hH, mul_zero]

theorem mass_succ (m : ℕ) : mass n t (m + 1) = ∑ G, wt n (n - t - 2 * m) G * rho n t m G := by
  refine sum_T_eq fun G h => ?_
  rw [wt_of_zero h, zero_mul]

theorem mass_antitone (m : ℕ) : mass n t (m + 1) ≤ mass n t m := by
  rw [mass_succ]
  exact sum_le_sum fun G _ => mul_le_of_le_one_left (rho_nonneg m G) (wt_le_one G)

theorem step (n2 : 2 ≤ n) {m : ℕ} (hm : t + 2 * (m + 1) ≤ n) :
    ex n t (m + 1) - mass n t (m + 1) ≤
      ex n t m - mass n t m + (2 * er1 n (n - t - 2 * m) + er1 n (n - (n - t - 2 * (m + 1)))) := by
  obtain ⟨i, hi⟩ : ∃ i, n - t - 2 * m = i + 2 := ⟨n - t - 2 * m - 2, by omega⟩
  have hi' : n - t - 2 * (m + 1) = i := by omega
  set ν : Bip n → ℝ := fun G => wt n (i + 2) G * rho n t m G with hν
  have hmass : mass n t (m + 1) = ∑ G, ν G := by rw [mass_succ, hi]
  have hrho : rho n t (m + 1) = T ν := by simp only [rho, hi, hν]
  have a : (∑ G, max 0 (ν G - mu n (i + 2) G)) + (mass n t m - mass n t (m + 1)) ≤ ex n t m + er1 n (i + 2) := by
    rw [hmass]
    unfold mass ex er1
    rw [← sum_mu_mul, hi, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun G _ => ?_
    have h1 := rho_nonneg (n := n) (t := t) m G
    have h2 := mu_nonneg (n := n) (j := i + 2) G
    have h3 := wt_nonneg (n := n) (j := i + 2) G
    have h4 := wt_le_one (n := n) (j := i + 2) G
    have h5 : 1 - wt n (i + 2) G ≤ |(HP G : ℝ) / hbar n (i + 2) - 1| := by
      have := le_max_right 0 (1 - |(HP G : ℝ) / hbar n (i + 2) - 1|)
      unfold wt; linarith
    have h6 := le_max_left 0 (rho n t m G - mu n (i + 2) G)
    have h7 := le_max_right 0 (rho n t m G - mu n (i + 2) G)
    have h8 := mul_le_mul_of_nonneg_left h5 h2
    have h9 := mul_le_mul_of_nonneg_left (show rho n t m G ≤
      mu n (i + 2) G + max 0 (rho n t m G - mu n (i + 2) G) by linarith) (sub_nonneg.2 h4)
    have h10 := mul_nonneg h3 h6
    have h11 := mul_nonneg h2 (abs_nonneg ((HP G : ℝ) / hbar n (i + 2) - 1))
    simp only [hν]
    rcases le_total (wt n (i + 2) G * rho n t m G - mu n (i + 2) G) 0 with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]
      have := mul_le_of_le_one_left h1 h4
      linarith
  have b : ex n t (m + 1) ≤ (∑ G, max 0 (ν G - mu n (i + 2) G)) + (er1 n (i + 2) + er1 n (n - i)) := by
    have hT := T_mu n2 (i := i) (by omega)
    refine le_trans ?_ (add_le_add
      (sum_T_le (ρ := fun G => max 0 (ν G - mu n (i + 2) G)) fun G => le_max_left _ _) hT)
    unfold ex
    rw [hi', hrho, ← sum_add_distrib]
    refine sum_le_sum fun K _ => ?_
    have h1 : T ν K ≤ T (mu n (i + 2)) K + T (fun G => max 0 (ν G - mu n (i + 2) G)) K := by
      rw [← T_add]
      refine T_mono (fun G => ?_) K
      have := le_max_right 0 (ν G - mu n (i + 2) G)
      linarith
    refine max_le (add_nonneg (T_nonneg (fun G => le_max_left _ _) K) (abs_nonneg _)) ?_
    have := le_abs_self (T (mu n (i + 2)) K - mu n i K)
    linarith
  rw [hi, hi']
  linarith

end

end HamBip.Low
