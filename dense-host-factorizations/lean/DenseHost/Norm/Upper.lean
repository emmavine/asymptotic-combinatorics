module

public import DenseHost.Norm.Lower
public import DenseHost.Norm.Entropy

@[expose] public section

/-!
# The upper bound of Section 11 (entropy argument)
-/

namespace DenseHost

open Finset Filter Matrix Equiv OneFactorizations OneFactorizations.Sequential DenseHost.Reference
  DenseHost.Exceptional DenseHost.Host
open scoped Classical Topology

noncomputable section

namespace Host

variable {N g i j l : ℕ} {G : SimpleGraph (Fin N)}

/-- The law of the union of `l` colours of a uniform factorization. -/
def wm (G : SimpleGraph (Fin N)) (g l : ℕ) (H : SimpleGraph (Fin N)) : ℝ :=
  (Col l H : ℝ) * Col (g - l) (G \ H) / Col g G

lemma wm_nonneg (H : SimpleGraph (Fin N)) : 0 ≤ wm G g l H := by
  unfold wm; positivity

lemma wm_pos {H : SimpleGraph (Fin N)} (h : 0 < wm G g l H) : 0 < Col l H ∧ 0 < Col (g - l) (G \ H) := by
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.pos_of_ne_zero fun h0 => ?_⟩ <;>
    · unfold wm at h; simp [h0] at h

lemma sum_wm (hG : IsRegular G g) (hl : l ≤ g) (hC : 0 < Col g G) : ∑ H ∈ factors G l, wm G g l H = 1 := by
  unfold wm
  rw [← sum_div, ← Col_split hG hl, div_self]
  exact_mod_cast hC.ne'

lemma regular_compl (hG : IsRegular G g) (hi : i ≤ g) {K : SimpleGraph (Fin N)} (hK : K ∈ factors G i) :
    G \ K ∈ factors G (g - i) := by
  have h := mem_factors.1 hK
  exact mem_factors.2 ⟨isRegular_iff.1 (deg_sdiff hG (isRegular_iff.2 h.1) h.2), sdiff_le⟩

lemma wm_compl (hG : IsRegular G g) (hj : j ≤ g) (f : SimpleGraph (Fin N) → ℝ) :
    ∑ H ∈ factors G j, wm G g j H * f (G \ H) = ∑ K ∈ factors G (g - j), wm G g (g - j) K * f K := by
  rw [← sum_compl hG hj fun K => wm G g (g - j) K * f K]
  refine sum_congr rfl fun H hH => ?_
  congr 1
  unfold wm
  rw [show g - (g - j) = j by omega, sdiff_sdiff_right_self, inf_eq_right.2 (mem_factors.1 hH).2, mul_comm]

/-- Relative entropy of `wm` against the uniform law. -/
def Dv (G : SimpleGraph (Fin N)) (g l : ℕ) : ℝ :=
  ∑ H ∈ factors G l, wm G g l H * Real.log (wm G g l H * (factors G l).card)

def av (G : SimpleGraph (Fin N)) (g l : ℕ) : ℝ := ∑ H ∈ factors G l, wm G g l H * Real.log (Col l H)

def zl (G : SimpleGraph (Fin N)) (g l : ℕ) : ℝ := ∑ H ∈ factors G l, wm G g l H * Real.log (Z H)

lemma log_Col_exact (hG : IsRegular G g) (hj : j ≤ g) (hC : 0 < Col g G) (hne : 0 < (factors G j).card) :
    Real.log (Col g G) = Real.log (factors G j).card - Dv G g j + av G g j + av G g (g - j) := by
  have hCr : (0 : ℝ) < Col g G := by exact_mod_cast hC
  have hm : (0 : ℝ) < (factors G j).card := by exact_mod_cast hne
  have hav : av G g (g - j) = ∑ H ∈ factors G j, wm G g j H * Real.log (Col (g - j) (G \ H)) := by
    unfold av
    exact (wm_compl hG hj fun K => Real.log (Col (g - j) K)).symm
  have key : ∀ H ∈ factors G j, wm G g j H * Real.log (wm G g j H * (factors G j).card) =
      wm G g j H * (Real.log (factors G j).card - Real.log (Col g G)) +
        wm G g j H * Real.log (Col j H) + wm G g j H * Real.log (Col (g - j) (G \ H)) := by
    intro H _
    rcases (wm_nonneg (G := G) (g := g) (l := j) H).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    obtain ⟨h1, h2⟩ := wm_pos h0
    have h1r : (0 : ℝ) < Col j H := by exact_mod_cast h1
    have h2r : (0 : ℝ) < Col (g - j) (G \ H) := by exact_mod_cast h2
    have e : Real.log (wm G g j H * (factors G j).card) =
        Real.log (Col j H) + Real.log (Col (g - j) (G \ H)) - Real.log (Col g G) + Real.log (factors G j).card := by
      rw [Real.log_mul h0.ne' hm.ne']
      unfold wm
      rw [Real.log_div (mul_pos h1r h2r).ne' hCr.ne', Real.log_mul h1r.ne' h2r.ne']
    rw [e]; ring
  have h := sum_congr rfl key
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_wm hG hj hC, one_mul, ← hav] at h
  unfold Dv
  rw [h]
  unfold av
  ring

/-- Removing one colour. -/
lemma av_step (hG : IsRegular G g) (hi : i + 1 ≤ g) : av G g (i + 1) ≤ zl G g (i + 1) + av G g i := by
  have h1 : av G g (i + 1) ≤ zl G g (i + 1) + ∑ H ∈ factors G (i + 1), ∑ σ ∈ PM H,
      (Col (g - (i + 1)) (G \ H) : ℝ) / Col g G *
        ((Col i (H \ Sequential.mg σ) : ℝ) * Real.log (Col i (H \ Sequential.mg σ))) := by
    unfold av zl
    rw [← sum_add_distrib]
    refine sum_le_sum fun H _ => ?_
    have h := log_sum_le (PM H) (fun σ => (Col i (H \ Sequential.mg σ) : ℝ)) fun _ _ => Nat.cast_nonneg _
    have e : ∑ σ ∈ PM H, (Col i (H \ Sequential.mg σ) : ℝ) = Col (i + 1) H := by
      rw [Col_succ, Nat.cast_sum]
    rw [e, card_PM] at h
    have hf : 0 ≤ (Col (g - (i + 1)) (G \ H) : ℝ) / Col g G := by positivity
    have h2 := mul_le_mul_of_nonneg_left h hf
    rw [← mul_sum]
    unfold wm
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
  refine h1.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [sum_switch2 G i fun H σ => (Col (g - (i + 1)) (G \ H) : ℝ) / Col g G *
    ((Col i (H \ Sequential.mg σ) : ℝ) * Real.log (Col i (H \ Sequential.mg σ)))]
  unfold av
  refine sum_congr rfl fun K hK => ?_
  have hKm := mem_factors.1 hK
  have hsub : ∀ σ ∈ PM (G \ K), σ ∈ PM Kᶜ := by
    intro σ hσ
    have h := mem_PM.1 hσ
    exact mem_PM.2 ⟨h.1, fun v => ⟨(h.2 v).1.ne, (h.2 v).2⟩⟩
  have e : ∀ σ ∈ PM (G \ K), (Col (g - (i + 1)) (G \ (K ⊔ Sequential.mg σ)) : ℝ) / Col g G *
      ((Col i ((K ⊔ Sequential.mg σ) \ Sequential.mg σ) : ℝ) *
        Real.log (Col i ((K ⊔ Sequential.mg σ) \ Sequential.mg σ))) =
      (Col (g - (i + 1)) ((G \ K) \ Sequential.mg σ) : ℝ) * ((Col i K : ℝ) / Col g G * Real.log (Col i K)) := by
    intro σ hσ
    have e1 : (G \ K) \ Sequential.mg σ = G \ (K ⊔ Sequential.mg σ) := sdiff_sdiff_left
    rw [(sup_sdiff_mg (hsub σ hσ)).2, e1]
    ring
  rw [sum_congr rfl e, ← sum_mul, ← Nat.cast_sum, ← Col_succ,
    show g - (i + 1) + 1 = g - i by omega]
  unfold wm
  ring

lemma av_chain (hG : IsRegular G g) {b : ℕ} : ∀ j, b ≤ j → j ≤ g → av G g j ≤ ∑ l ∈ Ioc b j, zl G g l + av G g b := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    intro h
    rw [sum_Ioc_succ_top hj]
    have h1 := av_step hG (i := j) h
    have h2 := ih (by omega)
    linarith only [h1, h2]

/-- Nonnegativity of the relative entropy. -/
lemma Dv_nonneg (hG : IsRegular G g) (hl : l ≤ g) (hC : 0 < Col g G) (hne : 0 < (factors G l).card) :
    0 ≤ Dv G g l := by
  have hm : (0 : ℝ) < (factors G l).card := by exact_mod_cast hne
  have h := dv (factors G l) (wm G g l) (fun _ => ((factors G l).card : ℝ)⁻¹) (fun _ => 0)
    (fun _ _ => wm_nonneg _) (sum_wm hG hl hC) (fun _ _ => inv_nonneg.2 hm.le) fun _ _ _ => inv_pos.2 hm
  simp only [mul_zero, sum_const_zero, Real.exp_zero, mul_one, sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hm.ne', Real.log_one, add_zero, div_inv_eq_mul] at h
  exact h

lemma sum_range_Ioc (f : ℕ → ℝ) {m t : ℕ} (h : m ≤ t) : ∑ k ∈ range m, f (t - k) = ∑ l ∈ Ioc (t - m) t, f l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih (by omega)]
    have e : Ioc (t - (m + 1)) t = insert (t - m) (Ioc (t - m) t) := by
      ext x
      rw [mem_insert, mem_Ioc, mem_Ioc]
      omega
    rw [e, sum_insert (by rw [mem_Ioc]; omega), add_comm]

lemma factors_zero (H : SimpleGraph (Fin N)) : factors H 0 = {⊥} := by
  ext K
  rw [mem_singleton, mem_factors, Entropy.regs_zero, mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, h ▸ bot_le⟩⟩

/-- The number of tuples of `m` matchings, from bounds on `Z` along the process. -/
lemma tuples_bounds (H : SimpleGraph (Fin N)) (h m : ℕ) (hH : IsRegular H h) (hm : m ≤ h) (lr σ : ℕ → ℝ)
    (hZ : ∀ k < m, ∀ J ∈ factors H (h - k), 0 < Z J ∧ |Real.log (Z J) - lr k| ≤ σ k) :
    ∀ k ≤ m, Real.exp (∑ t ∈ range k, (lr t - σ t)) ≤ ∑ K ∈ factors H k, (Col k K : ℝ) ∧
      ∑ K ∈ factors H k, (Col k K : ℝ) ≤ Real.exp (∑ t ∈ range k, (lr t + σ t)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : Col 0 (⊥ : SimpleGraph (Fin N)) = 1 := by
      unfold Col
      rw [card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext F
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun u v => ?_⟩⟩
      simp
    rw [factors_zero, sum_singleton, h0]
    simp
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hb : ∀ K ∈ factors H k, Real.exp (lr k - σ k) ≤ (Z (H \ K) : ℝ) ∧
        (Z (H \ K) : ℝ) ≤ Real.exp (lr k + σ k) := by
      intro K hK
      obtain ⟨hz, hlz⟩ := hZ k (by omega) _ (regular_compl hH (by omega) hK)
      have hzr : (0 : ℝ) < Z (H \ K) := by exact_mod_cast hz
      rw [abs_le] at hlz
      constructor
      · rw [← Real.le_log_iff_exp_le hzr]; linarith only [hlz.1]
      · rw [← Real.log_le_iff_le_exp hzr]; linarith only [hlz.2]
    rw [sum_Col_succ, sum_range_succ, sum_range_succ, Real.exp_add, Real.exp_add]
    constructor
    · refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
      rw [sum_mul]
      exact sum_le_sum fun K hK => mul_le_mul_of_nonneg_left (hb K hK).1 (Nat.cast_nonneg _)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      rw [sum_mul]
      exact sum_le_sum fun K hK => mul_le_mul_of_nonneg_left (hb K hK).2 (Nat.cast_nonneg _)

lemma log_near {x y s : ℝ} (hx : 0 < x) (hs : s ≤ 1 / 2) (h : |x / y - 1| ≤ s) :
    0 < y ∧ |Real.log x - Real.log y| ≤ 2 * s := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans h
  rw [abs_le] at h
  have hq : 0 < x / y := by linarith only [h.1, hs]
  have hy : 0 < y := by
    rcases div_pos_iff.1 hq with h | h
    · exact h.2
    · linarith only [h.1, hx]
  refine ⟨hy, ?_⟩
  rw [← Real.log_div hx.ne' hy.ne', abs_le]
  have h1 := Real.log_le_sub_one_of_pos hq
  have h2 := Real.one_sub_inv_le_log_of_pos hq
  have h3 : (x / y)⁻¹ ≤ 1 + 2 * s := by
    rw [inv_le_iff_one_le_mul₀ hq]
    have h4 := mul_le_mul_of_nonneg_left (show 1 - s ≤ x / y by linarith only [h.1])
      (show 0 ≤ 1 + 2 * s by linarith only [hs0])
    have h5 : s * s ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left hs hs0
    nlinarith only [h4, h5]
  constructor
  · linarith only [h2, h3]
  · linarith only [h1, h.2, hs0]

/-- The factorization of `K` of degree `2b` into two halves. -/
lemma sum_pairs_union {g b : ℕ} (hG : IsRegular G g) (f : SimpleGraph (Fin N) → SimpleGraph (Fin N) → ℝ) :
    ∑ A ∈ factors G b, ∑ B ∈ factors (G \ A) b, f A B =
      ∑ K ∈ factors G (b + b), ∑ A ∈ factors K b, f A (K \ A) := by
  rw [sum_sigma', sum_sigma']
  have hdis : ∀ A B : SimpleGraph (Fin N), B ≤ G \ A → Disjoint A B := fun A B h =>
    (disjoint_sdiff_self_right (x := A) (y := G)).mono_right h
  have h1 : ∀ x ∈ (factors G b).sigma fun A => factors (G \ A) b,
      x.1 ⊔ x.2 ∈ factors G (b + b) ∧ x.1 ∈ factors (x.1 ⊔ x.2) b ∧ (x.1 ⊔ x.2) \ x.1 = x.2 := by
    rintro ⟨A, B⟩ hx
    obtain ⟨hA, hB⟩ := mem_sigma.1 hx
    have hA' := mem_factors.1 hA
    have hB' : B ∈ factors (G \ A) b := hB
    have hB'' := mem_factors.1 hB'
    have hd := hdis A B hB''.2
    refine ⟨mem_factors.2 ⟨?_, sup_le hA'.2 (hB''.2.trans sdiff_le)⟩, mem_factors.2 ⟨hA'.1, le_sup_left⟩,
      hd.sup_sdiff_cancel_left⟩
    rw [mem_regs]
    intro v
    have e : univ.filter ((A ⊔ B).Adj v) = univ.filter (A.Adj v) ∪ univ.filter (B.Adj v) := by
      ext w; simp
    have hdv : Disjoint (univ.filter (A.Adj v)) (univ.filter (B.Adj v)) :=
      disjoint_filter.2 fun w _ p q => hd.le_bot (show (A ⊓ B).Adj v w from ⟨p, q⟩)
    have h := card_union_of_disjoint hdv
    have p1 := (mem_regs.1 hA'.1) v
    have p2 := (mem_regs.1 hB''.1) v
    have p3 : (univ.filter ((A ⊔ B).Adj v)).card = b + b := by
      rw [e, h]
      congr 1
    convert p3
  have h2 : ∀ y ∈ (factors G (b + b)).sigma fun K => factors K b,
      y.2 ∈ factors G b ∧ y.1 \ y.2 ∈ factors (G \ y.2) b ∧ y.2 ⊔ y.1 \ y.2 = y.1 := by
    rintro ⟨K, A⟩ hy
    obtain ⟨hK, hA⟩ := mem_sigma.1 hy
    have hK' := mem_factors.1 hK
    have hA' : A ∈ factors K b := hA
    have hA'' := mem_factors.1 hA'
    have hr := deg_sdiff (isRegular_iff.2 hK'.1) (isRegular_iff.2 hA''.1) hA''.2
    rw [Nat.add_sub_cancel] at hr
    exact ⟨mem_factors.2 ⟨hA''.1, hA''.2.trans hK'.2⟩,
      mem_factors.2 ⟨isRegular_iff.1 hr, sdiff_le_sdiff_right hK'.2⟩, sup_sdiff_cancel_right hA''.2⟩
  refine sum_bij' (fun x _ => ⟨x.1 ⊔ x.2, x.1⟩) (fun y _ => ⟨y.2, y.1 \ y.2⟩)
    (fun x hx => mem_sigma.2 ⟨(h1 x hx).1, (h1 x hx).2.1⟩)
    (fun y hy => mem_sigma.2 ⟨(h2 y hy).1, (h2 y hy).2.1⟩) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
  · have h := (h1 x hx).2.2
    obtain ⟨A, B⟩ := x
    exact Sigma.ext rfl (heq_of_eq h)
  · have h := (h2 y hy).2.2
    obtain ⟨K, A⟩ := y
    exact Sigma.ext h HEq.rfl
  · have h := (h1 x hx).2.2
    obtain ⟨A, B⟩ := x
    simp only at h ⊢
    rw [h]

lemma sum_pairs_swap {b : ℕ} (f : SimpleGraph (Fin N) → SimpleGraph (Fin N) → ℝ) :
    ∑ A ∈ factors G b, ∑ B ∈ factors (G \ A) b, f A B =
      ∑ A ∈ factors G b, ∑ B ∈ factors (G \ A) b, f B A := by
  rw [sum_sigma', sum_sigma']
  have h : ∀ x ∈ (factors G b).sigma fun A => factors (G \ A) b,
      (⟨x.2, x.1⟩ : Σ _ : SimpleGraph (Fin N), SimpleGraph (Fin N)) ∈
        (factors G b).sigma fun A => factors (G \ A) b := by
    rintro ⟨A, B⟩ hx
    obtain ⟨hA, hB⟩ := mem_sigma.1 hx
    have hA' := mem_factors.1 hA
    have hB' : B ∈ factors (G \ A) b := hB
    have hB'' := mem_factors.1 hB'
    have hd : Disjoint A B := (disjoint_sdiff_self_right (x := A) (y := G)).mono_right hB''.2
    exact mem_sigma.2 ⟨mem_factors.2 ⟨hB''.1, hB''.2.trans sdiff_le⟩,
      mem_factors.2 ⟨hA'.1, le_sdiff.2 ⟨hA'.2, hd⟩⟩⟩
  exact sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ⟨x.2, x.1⟩) h h (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)

end Host

set_option maxHeartbeats 6000000 in
/-- **The upper bound of Section 11**, with the relative entropy of the union of a set of colours. -/
theorem upperHost_entropy (h4b : Section4b) (h5 : Section5) : ∀ ε > (0 : ℝ), Uniformly fun _ δ n g G =>
    (Col g G : ℝ) / Rstar n g G ≤ 1 + ε ∧ ∀ l, blk δ n ≤ l → l ≤ g - blk δ n → Dv G g l ≤ ε := by
  intro ε hε c₀ hc δ hδ hδ'
  have h93 : Prop93 := Reference.prop93 h4b h5
  have s6 := step6 h5 known_smallBlock
  have s9 := step9'_of_prop93 h93 section4a h4b
  have s10 := section10 h5 s9
  have low := lowerHost h4b h5
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min ε 1 / 10000 := ⟨_, rfl⟩
  have hs0 : 0 < s := hsdef ▸ div_pos (lt_min hε one_pos) (by norm_num)
  have hs1 : s ≤ 1 / 10000 := hsdef ▸ div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hsε : 10000 * s ≤ ε := by
    have := min_le_left ε 1
    linarith only [this, hsdef]
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min c₀ 1 / 4 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact div_pos (lt_min hc one_pos) (by norm_num)
  have hc1 : c ≤ 1 / 4 := by
    rw [hcdef]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hc4 : 4 * c ≤ c₀ := by rw [hcdef]; linarith only [min_le_left c₀ 1]
  have hc11 : c ≤ 1 := by linarith only [hc1]
  have hc2 : (0 : ℝ) < c₀ / 2 := by positivity
  have hδ2 : (0 : ℝ) < δ / 2 := by positivity
  have hδ2' : δ / 2 < 1 / 10 := by linarith only [hδ, hδ']
  have hκ : 0 < kap δ := by unfold kap; positivity
  have hκδ : kap δ ≤ δ / 10 := by unfold kap; linarith only [hδ]
  obtain ⟨ρ, hρ, hρδ, L, -, C9, hC9, -, hcol, h3⟩ := s9 c₀ hc δ hδ hδ' (δ / 2) hδ2 0
  obtain ⟨n3, h3⟩ := h3 s hs0
  obtain ⟨C', n9, h9⟩ := hcol 10
  obtain ⟨ω, hω, h8⟩ := section8 L c₀ hc δ hδ hδ'
  obtain ⟨C8, j8, n8, h8⟩ := h8 1
  obtain ⟨n10, h10⟩ := s10 s hs0 c₀ hc δ hδ hδ'
  obtain ⟨n6, h6⟩ := s6 s hs0 c₀ hc δ hδ hδ'
  obtain ⟨n5, k0, h5'⟩ := h5 (c₀ / 2) hc2 (δ / 2) hδ2 hδ2' s hs0
  obtain ⟨nl, hlow⟩ := low s hs0 c₀ hc δ hδ hδ'
  obtain ⟨Cg, hCg⟩ := gam_bound h4b h93 c₀ hc δ hδ hδ'
  obtain ⟨Cd, hCd0, hCd⟩ := begin_dev L hc0 hc11
  obtain ⟨B8, hB8⟩ : ∃ B8 : ℝ, B8 = max C8 1 := ⟨_, rfl⟩
  have hB81 : 1 ≤ B8 := hB8 ▸ le_max_right _ _
  have hlB : 0 ≤ Real.log B8 := Real.log_nonneg hB81
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℝ, Z0 = ∑' k : ℕ, (k : ℝ) ^ (-(1 + ω / 2)) := ⟨_, rfl⟩
  have hsumm : Summable fun k : ℕ => (k : ℝ) ^ (-(1 + ω / 2)) :=
    Real.summable_nat_rpow.2 (by linarith only [hω])
  have hZ00 : 0 ≤ Z0 := hZ0 ▸ tsum_nonneg fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id_eq]; omega) tendsto_id)
  have hbt : Tendsto (fun n : ℕ => blk δ n) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop hκ).comp hNt)
  have hdec : ∀ a : ℝ, 0 < a → ∀ A e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, A * ((2 * n : ℕ) : ℝ) ^ (-a) ≤ e := by
    intro a ha A e he
    have h1 : Tendsto (fun n : ℕ => A * ((2 * n : ℕ) : ℝ) ^ (-a)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop ha).comp hNt).const_mul A
      rwa [mul_zero] at this
    exact h1.eventually_le_const he
  have hbdec : ∀ᶠ n : ℕ in atTop, C9 * (1 + Real.log B8) * Z0 * (blk δ n : ℝ) ^ (-(ω / 2)) ≤ s := by
    have h1 : Tendsto (fun n : ℕ => C9 * (1 + Real.log B8) * Z0 * (blk δ n : ℝ) ^ (-(ω / 2))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (show 0 < ω / 2 by positivity)).comp
        (tendsto_natCast_atTop_atTop.comp hbt)).const_mul (C9 * (1 + Real.log B8) * Z0)
      rwa [mul_zero] at this
    exact h1.eventually_le_const hs0
  have hev : ∀ᶠ n : ℕ in atTop, (0 < n ∧ n3 ≤ n ∧ n9 ≤ n ∧ n8 ≤ n ∧ n10 ≤ n ∧ n6 ≤ n ∧ n5 ≤ n ∧ nl ≤ n) ∧
      (1 ≤ blk δ n ∧ k0 ≤ blk δ n ∧ j8 ≤ blk δ n) ∧
      (2 * c⁻¹ ≤ ((2 * n : ℕ) : ℝ) ^ (1 - kap δ) ∧ 4 ≤ ((2 * n : ℕ) : ℝ) ^ (δ - kap δ) ∧
        5 / c ≤ ((2 * n : ℕ) : ℝ) ^ (δ / 2)) ∧
      (4 * C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ s ∧ 2 * |Cg| * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ s ∧
        5 / c * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ 3 ∧ 4 * |C'| * ((2 * n : ℕ) : ℝ) ^ (-(7 : ℝ)) ≤ s) ∧
      C9 * (1 + Real.log B8) * Z0 * (blk δ n : ℝ) ^ (-(ω / 2)) ≤ s := by
    refine (((eventually_gt_atTop 0).and ((eventually_ge_atTop n3).and ((eventually_ge_atTop n9).and
      ((eventually_ge_atTop n8).and ((eventually_ge_atTop n10).and ((eventually_ge_atTop n6).and
      ((eventually_ge_atTop n5).and (eventually_ge_atTop nl)))))))).and
      (((hbt.eventually_ge_atTop 1).and ((hbt.eventually_ge_atTop k0).and (hbt.eventually_ge_atTop j8))).and
      (((((tendsto_rpow_atTop (show 0 < 1 - kap δ by linarith only [hκδ, hδ'])).comp hNt).eventually_ge_atTop _).and
        ((((tendsto_rpow_atTop (show 0 < δ - kap δ by linarith only [hκδ, hδ])).comp hNt).eventually_ge_atTop 4).and
          (((tendsto_rpow_atTop hδ2).comp hNt).eventually_ge_atTop _))).and
      (((hdec _ hδ2 _ s hs0).and ((hdec _ hδ2 _ s hs0).and ((hdec _ hδ2 _ 3 (by norm_num)).and
        (hdec 7 (by norm_num) _ s hs0)))).and hbdec))))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and hCg)
  refine ⟨n₀, fun n hn g G hG => ?_⟩
  obtain ⟨⟨⟨hnpos, hnn3, hnn9, hnn8, hnn10, hnn6, hnn5, hnnl⟩, ⟨hb1, hbk0, hbj8⟩, ⟨hbc, hbδ, h5c⟩,
    ⟨hsC, hsg, h53, hsC'⟩, hsb⟩, hCgn⟩ := hn₀ n hn
  obtain ⟨b, hbdef⟩ : ∃ b, b = blk δ n := ⟨_, rfl⟩
  rw [← hbdef] at hb1 hbk0 hbj8 hsb
  have hNr : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hN1r : (1 : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
  have hGr : IsRegular G g := hG.regular
  obtain ⟨hg1, hgN1⟩ := host_degree hc hnpos hG
  have hgN : g ≤ 2 * n := by omega
  have hbr : (b : ℝ) ≤ 2 * ((2 * n : ℕ) : ℝ) ^ kap δ := by
    have h1 : (b : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ kap δ + 1 := by
      rw [hbdef]; exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hNr.le _)).le
    have h2 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ kap δ := Real.one_le_rpow hN1r hκ.le
    linarith only [h1, h2]
  have hbcN : (b : ℝ) ≤ c * (2 * n : ℕ) := by
    refine hbr.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hbc (mul_nonneg hc0.le (Real.rpow_nonneg hNr.le (kap δ)))
    have e1 : c * ((2 * n : ℕ) : ℝ) ^ kap δ * ((2 * n : ℕ) : ℝ) ^ (1 - kap δ) = c * (2 * n : ℕ) := by
      rw [mul_assoc, ← Real.rpow_add hNr, add_sub_cancel, Real.rpow_one]
    have e2 : c * ((2 * n : ℕ) : ℝ) ^ kap δ * (2 * c⁻¹) = 2 * ((2 * n : ℕ) : ℝ) ^ kap δ := by
      field_simp
    rwa [e1, e2] at h1
  have h4cg : 4 * c * (2 * n : ℕ) ≤ (g : ℝ) := (mul_le_mul_of_nonneg_right hc4 hNr.le).trans hG.dense
  have hcN0 : 0 ≤ c * (2 * n : ℕ) := (mul_pos hc0 hNr).le
  have h4b' : 4 * b ≤ g := by
    have : 4 * (b : ℝ) ≤ g := by linarith only [hbcN, h4cg]
    exact_mod_cast this
  have hbg : b ≤ g := by omega
  have hbN : 2 * (b : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (1 - δ) := by
    refine (mul_le_mul_of_nonneg_left hbr zero_le_two).trans ?_
    have h1 : (4 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (1 - δ - kap δ) :=
      hbδ.trans (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith only [hδ, hδ']))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNr.le (kap δ))
    rw [← Real.rpow_add hNr, sub_add_cancel] at h2
    linear_combination h2
  have hbNδ : ∀ A : ℝ, 0 ≤ A → (b : ℝ) * (A * ((2 * n : ℕ) : ℝ) ^ (-δ)) ≤ 2 * A * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) := by
    intro A hA
    have h1 : ((2 * n : ℕ) : ℝ) ^ kap δ * ((2 * n : ℕ) : ℝ) ^ (-δ) ≤ ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) := by
      rw [← Real.rpow_add hNr]
      exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith only [hκδ, hδ])
    have h2 := mul_le_mul_of_nonneg_right hbr (mul_nonneg hA (Real.rpow_nonneg hNr.le (-δ)))
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * A by linarith only [hA])
    linear_combination h2 + h3
  -- the data
  obtain ⟨hne, hsum10⟩ := h10 n hnn10 g G hG
  rw [← hbdef] at hsum10
  obtain ⟨-, hEf, hEf2⟩ := h6 n hnn6 g G hG
  rw [← hbdef] at hEf hEf2
  obtain ⟨e, he0, hesum, he⟩ := h3 n hnn3 g G hG
  rw [← hbdef] at hesum he
  obtain ⟨aa, haa⟩ : ∃ aa : ℕ → ℝ, aa = fun j => |zs G j / rref n g G j - 1| := ⟨_, rfl⟩
  have haa0 : ∀ j, 0 ≤ aa j := fun j => by rw [haa]; exact abs_nonneg _
  have haaS : ∑ j ∈ Icc b g, aa j ≤ s := by
    refine le_trans (le_add_of_nonneg_left (sum_nonneg fun j (_ : j ∈ Icc b g) => er_nonneg (G := G) (j := j))) ?_
    rw [← sum_add_distrib, haa]
    exact hsum10
  have herS : ∑ j ∈ Icc b g, er G j ≤ s := by
    refine le_trans (le_add_of_nonneg_right (sum_nonneg fun j (_ : j ∈ Icc b g) => haa0 j)) ?_
    rw [← sum_add_distrib, haa]
    exact hsum10
  have hr : ∀ j, 1 ≤ j → j ≤ g → 0 < rref n g G j := by
    intro j h1 h2
    unfold rref
    exact mul_pos (zbar_pos hnpos h1 (show j ≤ 2 * n - 1 by omega)) (Real.exp_pos _)
  have hP : ∀ k ≤ g, 0 < Pz (2 * n) k := fun k hk => Pz_pos hnpos (by omega)
  have hγ : (b : ℝ) * |gam n g G| ≤ s := by
    have h1 := hCgn g G hG
    have h2 : |gam n g G| ≤ |Cg| * ((2 * n : ℕ) : ℝ) ^ (-δ) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hNr.le _))
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ((hbNδ _ (abs_nonneg _)).trans hsg)
  have hRs0 : 0 < Rstar n g G := Rstar_pos hnpos (by omega) G
  have hLow := hlow n hnnl g G hG
  have hC : 0 < Col g G := by
    have h1 : (0 : ℝ) < (Col g G : ℝ) / Rstar n g G := lt_of_lt_of_le (by linarith only [hs1]) hLow
    have h2 : (0 : ℝ) < Col g G := by
      rcases div_pos_iff.1 h1 with h | h
      · exact h.1
      · linarith only [h.2, hRs0]
    exact_mod_cast h2
  have hCr : (0 : ℝ) < Col g G := by exact_mod_cast hC
  -- the beginning of the process
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun m => e (g - m) + C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-δ) := ⟨_, rfl⟩
  have hCd' : 0 ≤ C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-δ) := mul_nonneg (mul_nonneg hC9 hCd0) (Real.rpow_nonneg hNr.le _)
  have hσ0 : ∀ m, 0 ≤ σ m := fun m => by rw [hσ]; exact add_nonneg (he0 _) hCd'
  have hσsum : ∀ m0 m, m0 + m ≤ 2 * b → ∑ t ∈ range m, σ (m0 + t) ≤ 3 * s := by
    intro m0 m hm
    have h1 : ∑ t ∈ range m, σ (m0 + t) ≤ ∑ t ∈ range (2 * b), σ t := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hm) fun t _ _ => hσ0 t)
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun t _ => hσ0 t)
    have h2 : ∑ t ∈ range (2 * b), e (g - t) ≤ s := by
      have hinj : Set.InjOn (fun t => g - t) (range (2 * b)) := by
        intro x hx y hy h
        simp only [coe_range, Set.mem_Iio] at hx hy h
        omega
      refine le_trans ?_ hesum
      rw [← sum_image (f := e) hinj]
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun t ht => ?_) fun _ _ _ => he0 _
      rw [mem_range] at ht
      exact mem_Icc.2 ⟨by omega, by omega⟩
    have h3 : ((2 * b : ℕ) : ℝ) * (C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-δ)) ≤ s := by
      have h4 := mul_le_mul_of_nonneg_left (hbNδ _ (mul_nonneg hC9 hCd0)) (zero_le_two (α := ℝ))
      push_cast
      push_cast at h4 hsC
      linear_combination h4 + hsC
    have h4 : ∑ t ∈ range (2 * b), σ t = ∑ t ∈ range (2 * b), e (g - t) +
        ((2 * b : ℕ) : ℝ) * (C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-δ)) := by
      rw [hσ, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith only [h1, h2, h3, h4, hs0]
  have hbegin : ∀ m ≤ 2 * b, ∀ H ∈ factors G (g - m),
      opNorm (centred H (g - m)) ≤ 5 / c * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
    intro m hm H hH
    have hmg : m ≤ g := by omega
    have hmr : (m : ℝ) ≤ 2 * b := by exact_mod_cast hm
    have hhc : c * (2 * n : ℕ) ≤ ((g - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmg]
      linarith only [hmr, hbcN, h4cg, hcN0]
    exact begin_norm hc0 (by omega) hGr hH hmg hg1 hgN hhc (hmr.trans hbN) hG.norm_le
  have hZr : ∀ m < 2 * b, ∀ H ∈ factors G (g - m),
      0 < Z H ∧ |Real.log (Z H) - Real.log (rref n g G (g - m))| ≤ σ m := by
    intro m hm H hH
    have hmg : m ≤ g := by omega
    have hmr : (m : ℝ) ≤ 2 * b := by exact_mod_cast hm.le
    have hhc : c * (2 * n : ℕ) ≤ ((g - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmg]
      linarith only [hmr, hbcN, h4cg, hcN0]
    have hj1 : 1 ≤ g - m := by omega
    have hbj : b ≤ g - m := by omega
    have hhr : (0 : ℝ) < ((g - m : ℕ) : ℝ) := by exact_mod_cast hj1
    have hnm : opNorm (centred H (g - m)) ≤ 3 * ((g - m : ℕ) : ℝ) ^ (-ρ) := by
      refine (hbegin m hm.le H hH).trans ?_
      have h2 : ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ ((g - m : ℕ) : ℝ) ^ (-ρ) := by
        have h3 : ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ ((2 * n : ℕ) : ℝ) ^ (-ρ) :=
          Real.rpow_le_rpow_of_exponent_le hN1r (by linarith only [hρδ])
        exact h3.trans (Real.rpow_le_rpow_of_nonpos hhr (by exact_mod_cast (show g - m ≤ 2 * n by omega))
          (by linarith only [hρ]))
      have h4 : ((2 * n : ℕ) : ℝ) ^ (-δ) =
          ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) := by
        rw [← Real.rpow_add hNr]; congr 1; ring
      rw [h4, ← mul_assoc]
      exact mul_le_mul h53 h2 (Real.rpow_nonneg hNr.le _) (by norm_num)
    obtain ⟨hZ, hlog⟩ := he (g - m) hbj (Nat.sub_le _ _) H hH hnm
    have hD := hCd (2 * n) g m G H δ hδ.le (by linarith only [hδ']) (by omega) hGr hH hmg hgN hhc
      ((show (m : ℝ) ≤ 2 * b from hmr).trans hbN) hG.norm_le
    refine ⟨hZ, ?_⟩
    have hrj := hr (g - m) hj1 (Nat.sub_le _ _)
    rw [← Real.log_div (by exact_mod_cast hZ.ne') hrj.ne', hσ]
    refine hlog.trans (add_le_add le_rfl ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hD hC9
  -- numbers of tuples
  obtain ⟨lr, hlr⟩ : ∃ lr : ℕ → ℝ, lr = fun l => Real.log (rref n g G l) := ⟨_, rfl⟩
  have htup : ∀ m0 m, m0 + m ≤ 2 * b → ∀ H ∈ factors G (g - m0), 0 < tuples H m ∧
      |Real.log (tuples H m) - ∑ l ∈ Ioc (g - m0 - m) (g - m0), lr l| ≤ 3 * s := by
    intro m0 m hm H hH
    have hH' := mem_factors.1 hH
    have hHr : IsRegular H (g - m0) := isRegular_iff.2 hH'.1
    have hZ : ∀ k < m, ∀ J ∈ factors H (g - m0 - k), 0 < Z J ∧
        |Real.log (Z J) - lr (g - (m0 + k))| ≤ σ (m0 + k) := by
      intro k hk J hJ
      have hJ' := mem_factors.1 hJ
      have hJG : J ∈ factors G (g - (m0 + k)) := by
        rw [Nat.sub_add_eq]
        exact mem_factors.2 ⟨hJ'.1, hJ'.2.trans hH'.2⟩
      have h := hZr (m0 + k) (by omega) J hJG
      rw [hlr]
      exact h
    obtain ⟨h1, h2⟩ := tuples_bounds H (g - m0) m hHr (by omega) (fun k => lr (g - (m0 + k)))
      (fun k => σ (m0 + k)) hZ m le_rfl
    have e1 : ∑ K ∈ factors H m, (Col m K : ℝ) = tuples H m := by
      rw [tuples_eq_sum_Col, Nat.cast_sum]
    rw [e1] at h1 h2
    have hpos : (0 : ℝ) < tuples H m := lt_of_lt_of_le (Real.exp_pos _) h1
    refine ⟨by exact_mod_cast hpos, ?_⟩
    have e2 : ∑ t ∈ range m, lr (g - (m0 + t)) = ∑ l ∈ Ioc (g - m0 - m) (g - m0), lr l := by
      rw [← sum_range_Ioc lr (show m ≤ g - m0 by omega)]
      exact sum_congr rfl fun t _ => by rw [Nat.sub_add_eq]
    rw [← Real.le_log_iff_exp_le hpos, sum_sub_distrib, e2] at h1
    rw [← Real.log_le_iff_le_exp hpos, sum_add_distrib, e2] at h2
    have h3 := hσsum m0 m hm
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3]
  -- first and second moments of the hosts
  have hS5 : ∀ H ∈ (insert G (factors G (g - b))), ∀ h : ℕ, IsHost (c₀ / 2) (δ / 2) H h →
      0 < tuples H b → |Real.log (∑ F ∈ factors H b, (Col b F : ℝ) ^ 2) - Real.log (tuples H b) -
        (Real.log (Ik (2 * n) b) - b * Real.log (matchings (2 * n)).card - b / 4)| ≤ 4 * s := by
    intro H _ h hH htpos
    have hk2 : (b : ℝ) ≤ 2 * ((2 * n : ℕ) : ℝ) ^ (δ / 2 / 10 ^ 6) := by
      refine hbr.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      refine Real.rpow_le_rpow_of_exponent_le hN1r ?_
      unfold kap
      linarith only [hδ]
    obtain ⟨q1, -, q3⟩ := h5' n hnn5 h H hH b hb1 hk2
    have q3' := q3 hbk0
    obtain ⟨-, hh1, -⟩ : True ∧ (1 ≤ h) ∧ True := ⟨trivial, (host_degree hc2 hnpos hH).1, trivial⟩
    have hp : (0 : ℝ) < (h : ℝ) / (2 * n : ℕ) := div_pos (by exact_mod_cast hh1) hNr
    have hM : (0 : ℝ) < (matchings (2 * n)).card := by exact_mod_cast Entropy.card_matchings_pos hnpos
    have htr : (0 : ℝ) < tuples H b := by exact_mod_cast htpos
    have hSpos : (0 : ℝ) < ∑ F ∈ factors H b, (Col b F : ℝ) ^ 2 := by
      have h1 : 0 < ∑ F ∈ factors H b, Col b F := tuples_eq_sum_Col H b ▸ htpos
      obtain ⟨F, hF, h0⟩ := (sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).1 h1
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨F, hF, pow_pos (by exact_mod_cast h0) 2⟩
    obtain ⟨y1, a1⟩ := log_near (s := s) htr (by linarith only [hs1]) q1
    obtain ⟨y3, a3⟩ := log_near (s := s) hSpos (by linarith only [hs1]) q3'
    have hpn : (0 : ℝ) < ((h : ℝ) / (2 * n : ℕ)) ^ (n * b) := pow_pos hp _
    have hI : (0 : ℝ) < Ik (2 * n) b := by
      have h1 := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 y3
      exact (mul_pos_iff_of_pos_right hpn).1 h1
    rw [Real.log_mul (mul_pos (pow_pos hM _) hpn).ne' (Real.exp_pos _).ne', Real.log_mul (pow_pos hM _).ne' hpn.ne',
      Real.log_pow, Real.log_exp] at a1
    rw [Real.log_mul (mul_pos hI hpn).ne' (Real.exp_pos _).ne', Real.log_mul hI.ne' hpn.ne', Real.log_exp] at a3
    rw [abs_le] at a1 a3 ⊢
    constructor <;> linarith only [a1.1, a1.2, a3.1, a3.2]
  have hhostG : IsHost (c₀ / 2) (δ / 2) G g := hG.mono (by omega) (by linarith only [hc]) (by linarith only [hδ])
  have hhostF : ∀ F1 ∈ factors G b, IsHost (c₀ / 2) (δ / 2) (G \ F1) (g - b) ∧ G \ F1 ∈ factors G (g - b) := by
    intro F1 hF1
    have hm := regular_compl hGr hbg hF1
    have hbr' : (b : ℝ) ≤ (g - b : ℕ) := by exact_mod_cast (show b ≤ g - b by omega)
    refine ⟨⟨isRegular_iff.2 (mem_factors.1 hm).1, ?_, ?_⟩, hm⟩
    · rw [Nat.cast_sub hbg]
      have h1 : 4 * (b : ℝ) ≤ c₀ * (2 * n : ℕ) := by
        have := mul_le_mul_of_nonneg_right hc4 hNr.le
        linarith only [hbcN, this]
      have h2 := hG.dense
      have h3 : (0 : ℝ) ≤ c₀ * (2 * n : ℕ) := (mul_pos hc hNr).le
      linarith only [h1, h2, h3]
    · refine (hbegin b (by omega) _ hm).trans ?_
      have h4 : ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) = ((2 * n : ℕ) : ℝ) ^ (δ / 2) * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add hNr]; congr 1; ring
      rw [h4]
      exact mul_le_mul_of_nonneg_right h5c (Real.rpow_nonneg hNr.le _)
  -- the block
  have hFb : (0 : ℝ) < (factors G b).card := by exact_mod_cast hne b hbg
  have hPb := hP b hbg
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = Enu G b (ff (2 * n) b) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2 : ℝ, E2 = Enu G b (fun H => ff (2 * n) b H ^ 2) := ⟨_, rfl⟩
  rw [← hE1] at hEf
  rw [← hE2] at hEf2
  have hE1p : 0 < E1 := by linarith only [(abs_le.1 hEf).1, hs1]
  have hE2p : 0 < E2 := by linarith only [(abs_le.1 hEf2).1, hs1]
  have hlE1 : |Real.log E1| ≤ 2 * s := by
    have h := (log_near (x := E1) (y := 1) (s := s) hE1p (by linarith only [hs1]) (by rwa [div_one])).2
    rwa [Real.log_one, sub_zero] at h
  have hlE2 : |Real.log E2| ≤ 2 * s := by
    have h := (log_near (x := E2) (y := 1) (s := s) hE2p (by linarith only [hs1]) (by rwa [div_one])).2
    rwa [Real.log_one, sub_zero] at h
  have hCb : (tuples G b : ℝ) = (factors G b).card * Pz (2 * n) b * E1 := by
    rw [hE1, tuples_eq_sum_Col, Nat.cast_sum]
    unfold Enu ff
    rw [← sum_div]
    field_simp
  have hSb : ∑ F ∈ factors G b, (Col b F : ℝ) ^ 2 = (factors G b).card * Pz (2 * n) b ^ 2 * E2 := by
    rw [hE2]
    unfold Enu ff
    simp only [div_pow]
    rw [← sum_div]
    field_simp
  have hlCb : Real.log (tuples G b) = Real.log (factors G b).card + Real.log (Pz (2 * n) b) + Real.log E1 := by
    rw [hCb, Real.log_mul (mul_pos hFb hPb).ne' hE1p.ne', Real.log_mul hFb.ne' hPb.ne']
  have hlSb : Real.log (∑ F ∈ factors G b, (Col b F : ℝ) ^ 2) =
      Real.log (factors G b).card + 2 * Real.log (Pz (2 * n) b) + Real.log E2 := by
    rw [hSb, Real.log_mul (mul_pos hFb (pow_pos hPb _)).ne' hE2p.ne',
      Real.log_mul hFb.ne' (pow_pos hPb _).ne', Real.log_pow]
    norm_num
  -- the relative entropies
  obtain ⟨jm, hjm, hmax⟩ := exists_max_image (Icc b (g - b)) (Dv G g) ⟨b, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  obtain ⟨Dm, hDm⟩ : ∃ Dm : ℝ, Dm = Dv G g jm := ⟨_, rfl⟩
  have hD0 : ∀ l ≤ g, 0 ≤ Dv G g l := fun l hl => Dv_nonneg hGr hl hC (hne l hl)
  have hjm' := mem_Icc.1 hjm
  have hDm0 : 0 ≤ Dm := hDm ▸ hD0 jm (by omega)
  have hDle : ∀ l, b ≤ l → l ≤ g - b → Dv G g l ≤ Dm := fun l h1 h2 => hDm ▸ hmax l (mem_Icc.2 ⟨h1, h2⟩)
  -- one colour
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, β = fun l => e l + C9 * ((Dm + Real.log B8) * (l : ℝ) ^ (-(1 + ω))) +
      4 * |C'| * ((2 * n : ℕ) : ℝ) ^ (-(8 : ℝ)) := ⟨_, rfl⟩
  have hβ0 : ∀ l, 0 ≤ β l := fun l => by
    rw [hβ]
    dsimp only
    have := he0 l
    have h1 : 0 ≤ C9 * ((Dm + Real.log B8) * (l : ℝ) ^ (-(1 + ω))) :=
      mul_nonneg hC9 (mul_nonneg (by linarith only [hDm0, hlB]) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h2 : 0 ≤ 4 * |C'| * ((2 * n : ℕ) : ℝ) ^ (-(8 : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.rpow_nonneg hNr.le _)
    linarith only [this, h1, h2]
  obtain ⟨F0, hF0⟩ : (fz G g).Nonempty := card_pos.1 (by rw [card_fz]; exact hC)
  have halpha : ∀ l ∈ Ioc b (g - b), zl G g l - lr l ≤ β l := by
    intro l hl
    rw [mem_Ioc] at hl
    have hlg : l ≤ g := by omega
    have hl1 : 1 ≤ l := by omega
    have hlr0 : (0 : ℝ) < l := by exact_mod_cast hl1
    have hlκ : blk δ n ≤ l := by omega
    have hm : (0 : ℝ) < (factors G l).card := by exact_mod_cast hne l hlg
    obtain ⟨bad, hbad⟩ : ∃ bad : SimpleGraph (Fin (2 * n)) → ℝ,
        bad = fun H => if opNorm (centred H l) ≤ 2 * (l : ℝ) ^ (-ρ) then 0 else 1 := ⟨_, rfl⟩
    have hbad0 : ∀ H, 0 ≤ bad H := fun H => by rw [hbad]; dsimp only; split <;> norm_num
    -- the colours
    have hbadsum : ∑ H ∈ factors G l, wm G g l H * bad H ≤ |C'| * (((2 * n : ℕ) : ℝ) ^ 10)⁻¹ := by
      have h1 : ∀ F ∈ fz G g, avgSub l F bad ≤ |C'| * (((2 * n : ℕ) : ℝ) ^ 10)⁻¹ := by
        intro F hF
        obtain ⟨p1, p2⟩ := colourGraph_fz hF
        rw [hbad]
        refine (h9 n hnn9 g G hG F p1 p2 l hlκ hlg).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      have h2 := sum_le_sum h1
      rw [sum_fz_avgSub hGr hlg, sum_const, card_fz, nsmul_eq_mul] at h2
      have e1 : ∑ H ∈ factors G l, wm G g l H * bad H =
          (∑ H ∈ factors G l, bad H * ((Col l H : ℝ) * Col (g - l) (G \ H))) / Col g G := by
        rw [sum_div]
        exact sum_congr rfl fun H _ => by unfold wm; ring
      rw [e1, div_le_iff₀ hCr]
      exact h2.trans (le_of_eq (mul_comm _ _))
    -- the deviation
    have hDev : ∑ H ∈ factors G l, wm G g l H * Dev L G g l H ≤ (Dv G g l + Real.log B8) * (l : ℝ) ^ (-(1 + ω)) := by
      obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (l : ℝ) ^ (1 + ω) := ⟨_, rfl⟩
      have hlam0 : 0 < lam := hlam ▸ Real.rpow_pos_of_pos hlr0 _
      have h := dv (factors G l) (wm G g l) (fun _ => ((factors G l).card : ℝ)⁻¹) (fun H => lam * Dev L G g l H)
        (fun _ _ => wm_nonneg _) (sum_wm hGr hlg hC) (fun _ _ => inv_nonneg.2 hm.le) fun _ _ _ => inv_pos.2 hm
      simp only [div_inv_eq_mul] at h
      have h8' := h8 n hnn8 g G hG l (le_trans hbj8 (by omega)) hlg
      unfold Enu at h8'
      have h1 : ∑ H ∈ factors G l, ((factors G l).card : ℝ)⁻¹ * Real.exp (lam * Dev L G g l H) =
          (∑ H ∈ factors G l, Real.exp (1 * (l : ℝ) ^ (1 + ω) * Dev L G g l H)) / (factors G l).card := by
        rw [← mul_sum, inv_mul_eq_div, one_mul, hlam]
      have h2 : Real.log (∑ H ∈ factors G l, ((factors G l).card : ℝ)⁻¹ * Real.exp (lam * Dev L G g l H)) ≤
          Real.log B8 := by
        refine Real.log_le_log (sum_pos (fun _ _ => mul_pos (inv_pos.2 hm) (Real.exp_pos _))
          (card_pos.1 (hne l hlg))) ?_
        rw [h1, hB8]
        exact h8'.trans (le_max_left _ _)
      have e1 : ∑ H ∈ factors G l, wm G g l H * (lam * Dev L G g l H) =
          lam * ∑ H ∈ factors G l, wm G g l H * Dev L G g l H := by
        rw [mul_sum]; exact sum_congr rfl fun H _ => by ring
      rw [e1] at h
      have h3 : lam * ∑ H ∈ factors G l, wm G g l H * Dev L G g l H ≤ Dv G g l + Real.log B8 :=
        h.trans (add_le_add le_rfl h2)
      rw [Real.rpow_neg hlr0.le, ← hlam, ← div_eq_mul_inv, le_div_iff₀ hlam0, mul_comm]
      exact h3
    -- pointwise
    have hN2 : (0 : ℝ) ≤ 4 * ((2 * n : ℕ) : ℝ) ^ 2 := by positivity
    have hpt : ∀ H ∈ factors G l, wm G g l H * (Real.log (Z H) - lr l) ≤
        wm G g l H * e l + C9 * (wm G g l H * Dev L G g l H) + 4 * ((2 * n : ℕ) : ℝ) ^ 2 * (wm G g l H * bad H) := by
      intro H hH
      rcases (wm_nonneg (G := G) (g := g) (l := l) H).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      have hZ : 0 < Z H := by
        have h1 := (wm_pos h0).1
        obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
        rw [hk, Col_succ] at h1
        obtain ⟨τ, hτ, -⟩ := (sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).1 h1
        rw [← card_PM]
        exact card_pos.2 ⟨τ, hτ⟩
      have hDev0 : 0 ≤ Dev L G g l H := by unfold Dev; exact sum_nonneg fun _ _ => abs_nonneg _
      have key : Real.log (Z H) - lr l ≤ e l + C9 * Dev L G g l H + 4 * ((2 * n : ℕ) : ℝ) ^ 2 * bad H := by
        by_cases hg' : opNorm (centred H l) ≤ 2 * (l : ℝ) ^ (-ρ)
        · have h3' : opNorm (centred H l) ≤ 3 * (l : ℝ) ^ (-ρ) := by
            have := Real.rpow_nonneg hlr0.le (-ρ)
            linarith only [hg', this]
          obtain ⟨-, hlog⟩ := he l (by omega) hlg H hH h3'
          rw [Real.log_div (by exact_mod_cast hZ.ne') (hr l hl1 hlg).ne'] at hlog
          have h1 := (le_abs_self _).trans hlog
          have h2 := mul_nonneg hN2 (hbad0 H)
          rw [hlr]
          linarith only [h1, h2]
        · have hb' : bad H = 1 := by rw [hbad]; exact if_neg hg'
          rw [hb', mul_one]
          have hZN : (Z H : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n) := by
            have h1 : Z H ≤ (2 * n) ^ (2 * n) := by
              rw [← card_PM]
              refine (card_le_univ _).trans ?_
              rw [Fintype.card_perm, Fintype.card_fin]
              exact Nat.factorial_le_pow _
            exact_mod_cast h1
          have h1 : Real.log (Z H) ≤ ((2 * n : ℕ) : ℝ) ^ 2 := by
            refine (Real.log_le_log (by exact_mod_cast hZ) hZN).trans ?_
            rw [Real.log_pow, sq]
            exact mul_le_mul_of_nonneg_left (Real.log_le_self hNr.le) hNr.le
          have h2 : -(((2 * n : ℕ) : ℝ) ^ 2) - 1 ≤ lr l := by
            have hz := zbar_pos hnpos hl1 (show l ≤ 2 * n - 1 by omega)
            have hz1 : (1 : ℝ) ≤ zbar (2 * n) l * (2 : ℝ) ^ ((2 * n) * (2 * n)) := by
              have hcard : (regs (2 * n) l).card ≤ 2 ^ ((2 * n) * (2 * n)) := by
                refine (card_le_univ _).trans ?_
                have h1 : Fintype.card (SimpleGraph (Fin (2 * n))) ≤ Fintype.card (Fin (2 * n) → Fin (2 * n) → Bool) := by
                  refine Fintype.card_le_of_injective (fun H u v => decide (H.Adj u v)) fun A B h => ?_
                  ext u v
                  have := congrFun (congrFun h u) v
                  simpa using this
                refine h1.trans (le_of_eq ?_)
                simp [← pow_mul]
              have hsum : (1 : ℝ) ≤ ∑ J ∈ regs (2 * n) l, (Z J : ℝ) := by
                have h1 : 0 < ∑ J ∈ regs (2 * n) l, Z J := by
                  refine Nat.pos_of_ne_zero fun h0 => hz.ne' ?_
                  unfold zbar Emu
                  rw [← Nat.cast_sum, h0]
                  simp
                have h2 : (1 : ℕ) ≤ ∑ J ∈ regs (2 * n) l, Z J := h1
                exact_mod_cast h2
              have hrc : (0 : ℝ) < (regs (2 * n) l).card := by
                have : (regs (2 * n) l).Nonempty := by
                  obtain ⟨J, hJ⟩ := card_pos.1 (hne l hlg)
                  exact ⟨J, mem_regs.2 (mem_regs.1 (mem_factors.1 hJ).1)⟩
                exact_mod_cast card_pos.2 this
              have e1 : zbar (2 * n) l * (regs (2 * n) l).card = ∑ J ∈ regs (2 * n) l, (Z J : ℝ) := by
                unfold zbar Emu
                rw [div_mul_cancel₀ _ hrc.ne']
              refine hsum.trans (e1 ▸ mul_le_mul_of_nonneg_left ?_ hz.le)
              exact_mod_cast hcard
            have h3 := Real.log_nonneg hz1
            rw [Real.log_mul hz.ne' (pow_ne_zero _ two_ne_zero), Real.log_pow] at h3
            have h4 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
              linarith only [this]
            have h5 : (((2 * n) * (2 * n) : ℕ) : ℝ) * Real.log 2 ≤ ((2 * n : ℕ) : ℝ) ^ 2 := by
              rw [sq, Nat.cast_mul]
              exact mul_le_of_le_one_right (mul_nonneg hNr.le hNr.le) h4
            have h6 : |gam n g G| ≤ 1 := by
              have h7 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ b by exact_mod_cast hb1) (abs_nonneg (gam n g G))
              linarith only [h7, hγ, hs1]
            have h8'' := (abs_le.1 h6).1
            rw [hlr]
            dsimp only
            unfold rref
            rw [Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp]
            linarith only [h3, h5, h8'']
          have h3 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 2 := one_le_pow₀ hN1r
          have h4' := he0 l
          have h5'' := mul_nonneg hC9 hDev0
          linarith only [h1, h2, h3, h4', h5'']
      refine (mul_le_mul_of_nonneg_left key h0.le).trans_eq ?_
      ring
    have h1 := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_wm hGr hlg hC, one_mul, ← mul_sum, ← mul_sum] at h1
    have e1 : ∑ H ∈ factors G l, wm G g l H * (Real.log (Z H) - lr l) = zl G g l - lr l := by
      unfold zl
      simp only [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, sum_wm hGr hlg hC, one_mul]
    rw [e1] at h1
    refine h1.trans ?_
    rw [hβ]
    dsimp only
    refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDev.trans ?_) hC9)) ?_
    · exact mul_le_mul_of_nonneg_right (add_le_add (hDle l (by omega) hl.2) le_rfl) (Real.rpow_nonneg hlr0.le _)
    · refine (mul_le_mul_of_nonneg_left hbadsum hN2).trans_eq ?_
      have h8 : ((2 * n : ℕ) : ℝ) ^ (-(8 : ℝ)) = ((2 * n : ℕ) : ℝ) ^ 2 * (((2 * n : ℕ) : ℝ) ^ 10)⁻¹ := by
        rw [Real.rpow_neg hNr.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : ((2 * n : ℕ) : ℝ) ≠ 0 := hNr.ne'
        field_simp
      rw [h8]
      ring
  have hβsum : ∑ l ∈ Ioc b (g - b), β l ≤ 3 * s + s * Dm := by
    have h1 : ∑ l ∈ Ioc b (g - b), e l ≤ s := by
      refine le_trans ?_ hesum
      refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun _ _ _ => he0 _
      rw [mem_Ioc] at hl
      exact mem_Icc.2 ⟨by omega, by omega⟩
    have h2 : ∑ l ∈ Ioc b (g - b), (l : ℝ) ^ (-(1 + ω)) ≤ (b : ℝ) ^ (-(ω / 2)) * Z0 := by
      have hbr0 : (0 : ℝ) < b := by exact_mod_cast hb1
      have h3 : ∀ l ∈ Ioc b (g - b), (l : ℝ) ^ (-(1 + ω)) ≤ (b : ℝ) ^ (-(ω / 2)) * (l : ℝ) ^ (-(1 + ω / 2)) := by
        intro l hl
        rw [mem_Ioc] at hl
        have hlr0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
        have e1 : (l : ℝ) ^ (-(1 + ω)) = (l : ℝ) ^ (-(ω / 2)) * (l : ℝ) ^ (-(1 + ω / 2)) := by
          rw [← Real.rpow_add hlr0]; congr 1; ring
        rw [e1]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlr0.le _)
        exact Real.rpow_le_rpow_of_nonpos hbr0 (by exact_mod_cast hl.1.le) (by linarith only [hω])
      refine (sum_le_sum h3).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hbr0.le _)
      rw [hZ0]
      exact hsumm.sum_le_tsum _ fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h3 : ∑ l ∈ Ioc b (g - b), C9 * ((Dm + Real.log B8) * (l : ℝ) ^ (-(1 + ω))) ≤ s + s * Dm := by
      rw [← mul_sum, ← mul_sum]
      have hbω : 0 ≤ (b : ℝ) ^ (-(ω / 2)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h4 : Dm + Real.log B8 ≤ (1 + Real.log B8) * (1 + Dm) := by
        have := mul_nonneg hlB hDm0
        linarith only [this]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h4 h2
        (sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (by linarith only [hlB]) (by linarith only [hDm0]))) hC9).trans ?_
      have h5 := mul_le_mul_of_nonneg_right hsb (show 0 ≤ 1 + Dm by linarith only [hDm0])
      linear_combination h5
    have h4 : ∑ _l ∈ Ioc b (g - b), 4 * |C'| * ((2 * n : ℕ) : ℝ) ^ (-(8 : ℝ)) ≤ s := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
      have h5 : ((g - b - b : ℕ) : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (show g - b - b ≤ 2 * n by omega)
      have h6 : ((2 * n : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ (-(8 : ℝ)) = ((2 * n : ℕ) : ℝ) ^ (-(7 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one ((2 * n : ℕ) : ℝ)]
        rw [← Real.rpow_add hNr]; norm_num
      refine (mul_le_mul_of_nonneg_right h5 (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
        (Real.rpow_nonneg hNr.le _))).trans ?_
      refine le_trans (le_of_eq ?_) hsC'
      rw [← h6]; ring
    have e1 : ∑ l ∈ Ioc b (g - b), β l = ∑ l ∈ Ioc b (g - b), e l +
        ∑ l ∈ Ioc b (g - b), C9 * ((Dm + Real.log B8) * (l : ℝ) ^ (-(1 + ω))) +
        ∑ _l ∈ Ioc b (g - b), 4 * |C'| * ((2 * n : ℕ) : ℝ) ^ (-(8 : ℝ)) := by
      rw [hβ, sum_add_distrib, sum_add_distrib]
    linarith only [e1, h1, h3, h4]
  have hzsum : ∀ j ≤ g - b, ∑ l ∈ Ioc b j, zl G g l ≤ ∑ l ∈ Ioc b j, lr l + (3 * s + s * Dm) := by
    intro j hj
    have h1 : ∑ l ∈ Ioc b j, zl G g l ≤ ∑ l ∈ Ioc b j, (lr l + β l) := by
      refine sum_le_sum fun l hl => ?_
      rw [mem_Ioc] at hl
      have := halpha l (mem_Ioc.2 ⟨hl.1, hl.2.trans hj⟩)
      linarith only [this]
    rw [sum_add_distrib] at h1
    have h2 : ∑ l ∈ Ioc b j, β l ≤ ∑ l ∈ Ioc b (g - b), β l :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hj) fun _ _ _ => hβ0 _
    linarith only [h1, h2, hβsum]
  -- the block entropy
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ∑ H ∈ factors G b, wm G g b H * Real.log (ff (2 * n) b H) := ⟨_, rfl⟩
  have hColff : ∀ H : SimpleGraph (Fin (2 * n)), 0 < Col b H → 0 < ff (2 * n) b H ∧
      Real.log (Col b H) = Real.log (ff (2 * n) b H) + Real.log (Pz (2 * n) b) := by
    intro H h
    have h1 : (0 : ℝ) < Col b H := by exact_mod_cast h
    have h2 : 0 < ff (2 * n) b H := by unfold ff; exact div_pos h1 hPb
    refine ⟨h2, ?_⟩
    rw [← Real.log_mul h2.ne' hPb.ne']
    unfold ff
    rw [div_mul_cancel₀ _ hPb.ne']
  have hav : av G g b = Λ + Real.log (Pz (2 * n) b) := by
    have h1 : ∀ H ∈ factors G b, wm G g b H * Real.log (Col b H) =
        wm G g b H * Real.log (ff (2 * n) b H) + wm G g b H * Real.log (Pz (2 * n) b) := by
      intro H _
      rcases (wm_nonneg (G := G) (g := g) (l := b) H).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      rw [(hColff H (wm_pos h0).1).2, mul_add]
    unfold av
    rw [sum_congr rfl h1, sum_add_distrib, ← sum_mul, sum_wm hGr hbg hC, one_mul, hΛ]
  have hbeta : 2 * Λ ≤ Dm + s * 4 := by
    obtain ⟨S, hS⟩ : ∃ S : Finset (SimpleGraph (Fin (2 * n))), S = (factors G b).filter fun H => 0 < Col b H :=
      ⟨_, rfl⟩
    have hsub : S ⊆ factors G b := hS ▸ filter_subset _ _
    have hout : ∀ H ∈ factors G b, H ∉ S → wm G g b H = 0 := by
      intro H hH hn'
      have h0 : Col b H = 0 := by
        by_contra h
        exact hn' (hS ▸ mem_filter.2 ⟨hH, Nat.pos_of_ne_zero h⟩)
      unfold wm; simp [h0]
    have h1 := dv S (wm G g b) (fun _ => ((factors G b).card : ℝ)⁻¹) (fun H => 2 * Real.log (ff (2 * n) b H))
      (fun _ _ => wm_nonneg _) (by rw [sum_subset hsub hout, sum_wm hGr hbg hC])
      (fun _ _ => inv_nonneg.2 hFb.le) fun _ _ _ => inv_pos.2 hFb
    simp only [div_inv_eq_mul] at h1
    have e1 : ∑ H ∈ S, wm G g b H * (2 * Real.log (ff (2 * n) b H)) = 2 * Λ := by
      rw [sum_subset hsub fun H hH hn' => by rw [hout H hH hn', zero_mul], hΛ, mul_sum]
      exact sum_congr rfl fun H _ => by ring
    have e2 : ∑ H ∈ S, wm G g b H * Real.log (wm G g b H * (factors G b).card) = Dv G g b := by
      rw [sum_subset hsub fun H hH hn' => by rw [hout H hH hn', zero_mul]]
      rfl
    rw [e1, e2] at h1
    have h2 : ∑ H ∈ S, ((factors G b).card : ℝ)⁻¹ * Real.exp (2 * Real.log (ff (2 * n) b H)) ≤ E2 := by
      rw [hE2]
      unfold Enu
      rw [← mul_sum, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hFb.le
      refine le_trans (le_of_eq (sum_congr rfl fun H hH => ?_))
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
      rw [hS, mem_filter] at hH
      have h3 := (hColff H hH.2).1
      rw [two_mul, Real.exp_add, Real.exp_log h3, sq]
    have h3 : 0 < ∑ H ∈ S, ((factors G b).card : ℝ)⁻¹ * Real.exp (2 * Real.log (ff (2 * n) b H)) := by
      refine sum_pos (fun _ _ => mul_pos (inv_pos.2 hFb) (Real.exp_pos _)) ?_
      refine nonempty_iff_ne_empty.2 fun h => ?_
      have h4 := sum_wm (l := b) hGr hbg hC
      rw [← sum_subset hsub hout, h, sum_empty] at h4
      exact zero_ne_one h4
    have h4 := Real.log_le_log h3 h2
    have h5 := (le_abs_self _).trans hlE2
    have h6 := hDle b le_rfl (by omega)
    linarith only [h1, h4, h5, h6, hs0]
  -- the first two blocks
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = (tuples G (b + b) : ℝ) := ⟨_, rfl⟩
  have hGself : G ∈ factors G (g - 0) := mem_factors.2 ⟨isRegular_iff.1 hGr, le_rfl⟩
  obtain ⟨hC2pos, hlC2⟩ := htup 0 (b + b) (by omega) G hGself
  have hC2r : 0 < C2 := by rw [hC2]; exact_mod_cast hC2pos
  rw [← hC2, Nat.sub_zero] at hlC2
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ K ∈ factors G (b + b), wm G g (b + b) K *
      Real.log (wm G g (b + b) K * C2 / Col (b + b) K) := ⟨_, rfl⟩
  have h2b : b + b ≤ g := by omega
  have hdelta : Real.log (Col g G) = Real.log C2 - T + av G g (g - (b + b)) := by
    have h1 : av G g (g - (b + b)) = ∑ K ∈ factors G (b + b),
        wm G g (b + b) K * Real.log (Col (g - (b + b)) (G \ K)) :=
      (wm_compl hGr h2b fun K => Real.log (Col (g - (b + b)) K)).symm
    have key : ∀ K ∈ factors G (b + b), wm G g (b + b) K * Real.log (wm G g (b + b) K * C2 / Col (b + b) K) =
        wm G g (b + b) K * Real.log (Col (g - (b + b)) (G \ K)) +
          wm G g (b + b) K * (Real.log C2 - Real.log (Col g G)) := by
      intro K _
      rcases (wm_nonneg (G := G) (g := g) (l := b + b) K).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      obtain ⟨p1, p2⟩ := wm_pos h0
      have p1r : (0 : ℝ) < Col (b + b) K := by exact_mod_cast p1
      have p2r : (0 : ℝ) < Col (g - (b + b)) (G \ K) := by exact_mod_cast p2
      have e1 : wm G g (b + b) K * C2 / Col (b + b) K = Col (g - (b + b)) (G \ K) * C2 / Col g G := by
        unfold wm
        field_simp
      rw [e1, Real.log_div (mul_pos p2r hC2r).ne' hCr.ne', Real.log_mul p2r.ne' hC2r.ne']
      ring
    rw [hT, sum_congr rfl key, sum_add_distrib, ← sum_mul, sum_wm hGr h2b hC, ← h1]
    ring
  have hpairs : 2 * Λ ≤ T + 33 * s := by
    obtain ⟨P, hPdef⟩ : ∃ P : Finset (Σ _ : SimpleGraph (Fin (2 * n)), SimpleGraph (Fin (2 * n))),
        P = (factors G b).sigma fun A => factors (G \ A) b := ⟨_, rfl⟩
    have hsig : ∀ f : SimpleGraph (Fin (2 * n)) → SimpleGraph (Fin (2 * n)) → ℝ,
        ∑ x ∈ P, f x.1 x.2 = ∑ A ∈ factors G b, ∑ B ∈ factors (G \ A) b, f A B := by
      intro f
      rw [hPdef, sum_sigma]
    obtain ⟨μp, hμp⟩ : ∃ μp : SimpleGraph (Fin (2 * n)) → SimpleGraph (Fin (2 * n)) → ℝ,
        μp = fun A B => (Col b A : ℝ) * Col b B * Col (g - (b + b)) ((G \ A) \ B) / Col g G := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : SimpleGraph (Fin (2 * n)) → SimpleGraph (Fin (2 * n)) → ℝ,
        q = fun A B => (Col b A : ℝ) * Col b B / C2 := ⟨_, rfl⟩
    have hmarg : ∀ A ∈ factors G b, ∑ B ∈ factors (G \ A) b, μp A B = wm G g b A := by
      intro A hA
      have hA' := regular_compl hGr hbg hA
      have h1 := Col_split (j := b) (isRegular_iff.2 (mem_factors.1 hA').1) (show b ≤ g - b by omega)
      unfold wm
      rw [h1, mul_sum, sum_div, hμp]
      refine sum_congr rfl fun B _ => ?_
      dsimp only
      rw [Nat.sub_add_eq]
      ring
    have hμ1 : ∑ x ∈ P, μp x.1 x.2 = 1 := by
      rw [hsig, sum_congr rfl hmarg, sum_wm hGr hbg hC]
    have h1 := dv P (fun x => μp x.1 x.2) (fun x => q x.1 x.2)
      (fun x => Real.log (ff (2 * n) b x.1) + Real.log (ff (2 * n) b x.2))
      (fun x _ => by rw [hμp]; positivity) hμ1 (fun x _ => by rw [hq]; dsimp only; positivity)
      fun x _ h => by
        rw [hμp] at h
        rw [hq]
        dsimp only at h ⊢
        have h2 := (div_pos_iff_of_pos_right hCr).1 h
        refine div_pos (lt_of_le_of_ne (by positivity) fun h0 => ?_) hC2r
        rw [← h0, zero_mul] at h2
        exact lt_irrefl _ h2
    have e1 : ∑ x ∈ P, μp x.1 x.2 * (Real.log (ff (2 * n) b x.1) + Real.log (ff (2 * n) b x.2)) = 2 * Λ := by
      have a1 : ∑ A ∈ factors G b, ∑ B ∈ factors (G \ A) b, μp A B * Real.log (ff (2 * n) b A) = Λ := by
        rw [hΛ]
        refine sum_congr rfl fun A hA => ?_
        rw [← sum_mul, hmarg A hA]
      have a2 : ∑ A ∈ factors G b, ∑ B ∈ factors (G \ A) b, μp A B * Real.log (ff (2 * n) b B) = Λ := by
        rw [sum_pairs_swap fun A B => μp A B * Real.log (ff (2 * n) b B), ← a1]
        refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
        have e2 : μp B A = μp A B := by
          rw [hμp]
          dsimp only
          have e3 : (G \ B) \ A = (G \ A) \ B := sdiff_sdiff_comm
          rw [e3]
          ring
        rw [e2]
      rw [hsig fun A B => μp A B * (Real.log (ff (2 * n) b A) + Real.log (ff (2 * n) b B))]
      simp only [mul_add, sum_add_distrib]
      rw [a1, a2]
      ring
    have e2 : ∑ x ∈ P, μp x.1 x.2 * Real.log (μp x.1 x.2 / q x.1 x.2) = T := by
      rw [hsig fun A B => μp A B * Real.log (μp A B / q A B),
        sum_pairs_union hGr fun A B => μp A B * Real.log (μp A B / q A B), hT]
      refine sum_congr rfl fun K hK => ?_
      have hK' := mem_factors.1 hK
      have hKr : IsRegular K (b + b) := isRegular_iff.2 hK'.1
      have hsplit := Col_split (j := b) hKr (Nat.le_add_right b b)
      rw [Nat.add_sub_cancel] at hsplit
      have key : ∀ A ∈ factors K b, μp A (K \ A) * Real.log (μp A (K \ A) / q A (K \ A)) =
          (Col b A : ℝ) * Col b (K \ A) * (Col (g - (b + b)) (G \ K) / Col g G *
            Real.log (wm G g (b + b) K * C2 / Col (b + b) K)) := by
        intro A hA
        have e3 : (G \ A) \ (K \ A) = G \ K := by
          rw [sdiff_sdiff_left, sup_sdiff_cancel_right (mem_factors.1 hA).2]
        have e4 : μp A (K \ A) = (Col b A : ℝ) * Col b (K \ A) * (Col (g - (b + b)) (G \ K) / Col g G) := by
          rw [hμp]; dsimp only; rw [e3]; ring
        rcases eq_or_ne ((Col b A : ℝ) * Col b (K \ A)) 0 with h0 | h0
        · rw [e4, h0]; simp
        rcases eq_or_ne (Col (g - (b + b)) (G \ K) : ℝ) 0 with h9' | h9'
        · rw [e4, h9']; simp
        have hcK : (Col (b + b) K : ℝ) ≠ 0 := by
          have h2 : (0 : ℝ) < (Col b A : ℝ) * Col b (K \ A) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
          have h3 : (Col b A : ℝ) * Col b (K \ A) ≤ Col (b + b) K := by
            rw [hsplit]
            exact single_le_sum (f := fun A => (Col b A : ℝ) * Col b (K \ A)) (fun _ _ => by positivity) hA
          exact (lt_of_lt_of_le h2 h3).ne'
        have e5 : μp A (K \ A) / q A (K \ A) = wm G g (b + b) K * C2 / Col (b + b) K := by
          rw [e4, hq]
          dsimp only
          unfold wm
          have p1 := (mul_ne_zero_iff.1 h0)
          have p2 := hC2r.ne'
          have p3 := hCr.ne'
          have p4 := p1.1
          have p5 := p1.2
          field_simp
        rw [e5, e4]
        ring
      rw [sum_congr rfl key, ← sum_mul, ← hsplit]
      unfold wm
      ring
    rw [e1, e2] at h1
    have hW : ∑ x ∈ P, q x.1 x.2 * Real.exp (Real.log (ff (2 * n) b x.1) + Real.log (ff (2 * n) b x.2)) =
        (∑ A ∈ factors G b, (Col b A : ℝ) ^ 2 * ∑ B ∈ factors (G \ A) b, (Col b B : ℝ) ^ 2) /
          (Pz (2 * n) b ^ 2 * C2) := by
      rw [hsig fun A B => q A B * Real.exp (Real.log (ff (2 * n) b A) + Real.log (ff (2 * n) b B)), sum_div]
      refine sum_congr rfl fun A _ => ?_
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun B _ => ?_
      rw [hq]
      dsimp only
      rcases Nat.eq_zero_or_pos (Col b A) with h0 | h0
      · simp [h0]
      rcases Nat.eq_zero_or_pos (Col b B) with h9' | h9'
      · simp [h9']
      rw [Real.exp_add, Real.exp_log (hColff A h0).1, Real.exp_log (hColff B h9').1]
      unfold ff
      have p1 := hPb.ne'
      have p2 := hC2r.ne'
      field_simp
    rw [hW] at h1
    obtain ⟨lκ, hlκ⟩ : ∃ lκ : ℝ,
        lκ = Real.log (Ik (2 * n) b) - b * Real.log (matchings (2 * n)).card - b / 4 := ⟨_, rfl⟩
    obtain ⟨R1, hR1⟩ : ∃ R1 : ℝ, R1 = ∑ l ∈ Ioc (g - b) g, lr l := ⟨_, rfl⟩
    obtain ⟨R2, hR2⟩ : ∃ R2 : ℝ, R2 = ∑ l ∈ Ioc (g - b - b) (g - b), lr l := ⟨_, rfl⟩
    have hR12 : ∑ l ∈ Ioc (g - (b + b)) g, lr l = R2 + R1 := by
      rw [hR1, hR2, Nat.sub_add_eq,
        sum_Ioc_consecutive lr (show g - b - b ≤ g - b by omega) (Nat.sub_le _ _)]
    have hCbG := htup 0 b (by omega) G hGself
    rw [Nat.sub_zero, ← hR1] at hCbG
    have hSG := hS5 G (mem_insert_self _ _) g hhostG hCbG.1
    rw [← hlκ] at hSG
    have hlκP : lκ ≤ Real.log (Pz (2 * n) b) + 8 * s := by
      have a1 := (abs_le.1 hSG).1
      have a2 := (abs_le.1 hlE1).1
      have a3 := (abs_le.1 hlE2).2
      linarith only [a1, a2, a3, hlSb, hlCb]
    have hSGpos : 0 < ∑ F ∈ factors G b, (Col b F : ℝ) ^ 2 := by
      rw [hSb]; exact mul_pos (mul_pos hFb (pow_pos hPb _)) hE2p
    have hSF : ∀ A ∈ factors G b, ∑ B ∈ factors (G \ A) b, (Col b B : ℝ) ^ 2 ≤ Real.exp (lκ + R2 + 7 * s) := by
      intro A hA
      obtain ⟨hh, hm⟩ := hhostF A hA
      have hC' := htup b b (by omega) _ hm
      rw [← hR2] at hC'
      have hS' := hS5 _ (mem_insert_of_mem hm) _ hh hC'.1
      rw [← hlκ] at hS'
      have h2 : 0 < ∑ B ∈ factors (G \ A) b, (Col b B : ℝ) ^ 2 := by
        have h3 : 0 < ∑ F ∈ factors (G \ A) b, Col b F := tuples_eq_sum_Col (G \ A) b ▸ hC'.1
        obtain ⟨F, hF, h0⟩ := (sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).1 h3
        exact sum_pos' (fun _ _ => sq_nonneg _) ⟨F, hF, pow_pos (by exact_mod_cast h0) 2⟩
      rw [← Real.log_le_iff_le_exp h2]
      have a1 := (abs_le.1 hS').2
      have a2 := (abs_le.1 hC'.2).2
      linarith only [a1, a2]
    have hWle : ∑ A ∈ factors G b, (Col b A : ℝ) ^ 2 * ∑ B ∈ factors (G \ A) b, (Col b B : ℝ) ^ 2 ≤
        Real.exp (2 * lκ + R1 + R2 + 14 * s) := by
      have h2 : ∑ F ∈ factors G b, (Col b F : ℝ) ^ 2 ≤ Real.exp (lκ + R1 + 7 * s) := by
        rw [← Real.log_le_iff_le_exp hSGpos]
        have a1 := (abs_le.1 hSG).2
        have a2 := (abs_le.1 hCbG.2).2
        linarith only [a1, a2]
      have h3 : ∑ A ∈ factors G b, (Col b A : ℝ) ^ 2 * ∑ B ∈ factors (G \ A) b, (Col b B : ℝ) ^ 2 ≤
          (∑ F ∈ factors G b, (Col b F : ℝ) ^ 2) * Real.exp (lκ + R2 + 7 * s) := by
        rw [sum_mul]
        exact sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hSF A hA) (sq_nonneg _)
      refine (h3.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)).trans_eq ?_
      rw [← Real.exp_add]
      congr 1; ring
    have hWpos : 0 < (∑ A ∈ factors G b, (Col b A : ℝ) ^ 2 * ∑ B ∈ factors (G \ A) b, (Col b B : ℝ) ^ 2) /
        (Pz (2 * n) b ^ 2 * C2) := by
      rw [← hW]
      refine sum_pos' (fun x _ => mul_nonneg (by rw [hq]; dsimp only; positivity) (Real.exp_pos _).le) ?_
      have : ∃ x ∈ P, 0 < μp x.1 x.2 := by
        by_contra hcon
        push Not at hcon
        have h2 : ∑ x ∈ P, μp x.1 x.2 ≤ 0 := sum_nonpos hcon
        linarith only [h2, hμ1]
      obtain ⟨x, hx, h0⟩ := this
      refine ⟨x, hx, mul_pos ?_ (Real.exp_pos _)⟩
      rw [hμp] at h0
      rw [hq]
      dsimp only at h0 ⊢
      have h2 := (div_pos_iff_of_pos_right hCr).1 h0
      refine div_pos (lt_of_le_of_ne (by positivity) fun h9' => ?_) hC2r
      rw [← h9', zero_mul] at h2
      exact lt_irrefl _ h2
    have hPC : 0 < Pz (2 * n) b ^ 2 * C2 := mul_pos (pow_pos hPb _) hC2r
    have hlW : Real.log ((∑ A ∈ factors G b, (Col b A : ℝ) ^ 2 * ∑ B ∈ factors (G \ A) b, (Col b B : ℝ) ^ 2) /
        (Pz (2 * n) b ^ 2 * C2)) ≤ 33 * s := by
      have hnum := (div_pos_iff_of_pos_right hPC).1 hWpos
      have h2 := Real.log_le_log hnum hWle
      rw [Real.log_exp] at h2
      rw [Real.log_div hnum.ne' hPC.ne', Real.log_mul (pow_pos hPb _).ne' hC2r.ne', Real.log_pow, Nat.cast_ofNat]
      have a1 := (abs_le.1 hlC2).1
      rw [hR12] at a1
      linarith only [h2, a1, hlκP]
    linarith only [h1, hlW]
  -- the two readings
  obtain ⟨lR, hlR⟩ : ∃ lR : ℝ, lR = Real.log (Pz (2 * n) b) + ∑ l ∈ Ioc b g, lr l := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.log (Col g G) - lR := ⟨_, rfl⟩
  have hsecond : v + T ≤ Λ + 6 * s + s * Dm := by
    have h1 := av_chain hGr (b := b) (g - (b + b)) (by omega) (Nat.sub_le _ _)
    have h2 := hzsum (g - (b + b)) (by omega)
    have h3 := (abs_le.1 hlC2).2
    have h4 : ∑ l ∈ Ioc (g - (b + b)) g, lr l + ∑ l ∈ Ioc b (g - (b + b)), lr l = ∑ l ∈ Ioc b g, lr l := by
      rw [add_comm]
      exact sum_Ioc_consecutive lr (by omega) (Nat.sub_le _ _)
    linarith only [h1, h2, h3, h4, hdelta, hav, hv, hlR]
  have hfirst : v + Dm ≤ 2 * Λ + 15 * s + 2 * (s * Dm) := by
    have hjg : jm ≤ g := by omega
    have hex := log_Col_exact hGr hjg hC (hne jm hjg)
    have h1 := av_chain hGr (b := b) jm hjm'.1 hjg
    have h2 := av_chain hGr (b := b) (g - jm) (by omega) (Nat.sub_le _ _)
    have h3 := hzsum jm hjm'.2
    have h4 := hzsum (g - jm) (by omega)
    -- the number of factors
    have hzs : ∀ l, b ≤ l → l ≤ g → 0 < zs G l ∧ |Real.log (zs G l) - lr l| ≤ 2 * aa l := by
      intro l p1 p2
      have q1 : er G l < 1 := lt_of_le_of_lt ((single_le_sum (f := fun j => er G j) (fun _ _ => er_nonneg)
        (mem_Icc.2 ⟨p1, p2⟩)).trans herS) (by linarith only [hs1])
      have q2 := zs_pos (hne l p2) q1
      have q3 : aa l ≤ 1 / 2 := by
        have := (single_le_sum (f := aa) (fun j _ => haa0 j) (mem_Icc.2 ⟨p1, p2⟩)).trans haaS
        linarith only [this, hs1]
      refine ⟨q2, ?_⟩
      rw [hlr]
      exact (log_near (s := aa l) q2 q3 (by rw [haa])).2
    have hcount : ∀ j, b ≤ j → j ≤ g - b → |Real.log (factors G j).card - Real.log (factors G b).card -
        (∑ l ∈ Ioc b j, Real.log (zs G (g + 1 - l)) - ∑ l ∈ Ioc b j, Real.log (zs G l))| ≤ 0 := by
      intro j p1
      induction j, p1 using Nat.le_induction with
      | base => intro _; simp
      | succ j p1 ih =>
        intro p2
        have q1 := ih (by omega)
        have q2 : (factors G j).card * zs G (g - j) = (factors G (j + 1)).card * zs G (j + 1) := by
          rw [← sum_Z_compl, sum_compl hGr (show j ≤ g by omega) fun H => (Z H : ℝ),
            card_compl hGr (show j ≤ g by omega)]
          unfold zs Enu
          rw [mul_div_cancel₀]
          have := hne (g - j) (Nat.sub_le _ _)
          positivity
        have m1 : (0 : ℝ) < (factors G j).card := by exact_mod_cast hne j (by omega)
        have m2 : (0 : ℝ) < (factors G (j + 1)).card := by exact_mod_cast hne (j + 1) (by omega)
        have z1 := (hzs (g - j) (by omega) (Nat.sub_le _ _)).1
        have z2 := (hzs (j + 1) (by omega) (by omega)).1
        have q3 := congrArg Real.log q2
        rw [Real.log_mul m1.ne' z1.ne', Real.log_mul m2.ne' z2.ne'] at q3
        rw [sum_Ioc_succ_top p1, sum_Ioc_succ_top p1, show g + 1 - (j + 1) = g - j by omega]
        refine le_trans (le_of_eq ?_) q1
        congr 1
        linarith only [q3]
    have h5 := hcount jm hjm'.1 hjm'.2
    rw [abs_nonpos_iff] at h5
    have hsub1 : ∀ f : ℕ → ℕ, Set.InjOn f (Ioc b jm) → (∀ l ∈ Ioc b jm, f l ∈ Icc b g) →
        ∑ l ∈ Ioc b jm, aa (f l) ≤ s := by
      intro f p1 p2
      rw [← sum_image (f := aa) p1]
      exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 p2) fun _ _ _ => haa0 _).trans haaS
    have a1 := hsub1 (fun l => g + 1 - l)
      (fun x hx y hy h => by
        simp only [coe_Ioc, Set.mem_Ioc] at hx hy h
        omega)
      (fun l hl => by rw [mem_Ioc] at hl; rw [mem_Icc]; omega)
    have a2 := hsub1 id (Set.injOn_id _) (fun l hl => by rw [mem_Ioc] at hl; rw [mem_Icc]; simp only [id]; omega)
    simp only [id] at a2
    have h6 : ∑ l ∈ Ioc b jm, Real.log (zs G (g + 1 - l)) - ∑ l ∈ Ioc b jm, Real.log (zs G l) ≤
        ∑ l ∈ Ioc b jm, lr (g + 1 - l) - ∑ l ∈ Ioc b jm, lr l + 4 * s := by
      have p1 : ∑ l ∈ Ioc b jm, Real.log (zs G (g + 1 - l)) ≤
          ∑ l ∈ Ioc b jm, (lr (g + 1 - l) + 2 * aa (g + 1 - l)) := by
        refine sum_le_sum fun l hl => ?_
        rw [mem_Ioc] at hl
        have := (abs_le.1 (hzs (g + 1 - l) (by omega) (by omega)).2).2
        linarith only [this]
      have p2 : ∑ l ∈ Ioc b jm, (lr l - 2 * aa l) ≤ ∑ l ∈ Ioc b jm, Real.log (zs G l) := by
        refine sum_le_sum fun l hl => ?_
        rw [mem_Ioc] at hl
        have := (abs_le.1 (hzs l (by omega) (by omega)).2).1
        linarith only [this]
      rw [sum_add_distrib, ← mul_sum] at p1
      rw [sum_sub_distrib, ← mul_sum] at p2
      linarith only [p1, p2, a1, a2]
    have h7 : ∑ l ∈ Ioc b jm, lr (g + 1 - l) = ∑ l ∈ Ioc (g - jm) (g - b), lr l := by
      refine sum_bij' (fun l _ => g + 1 - l) (fun l _ => g + 1 - l) (fun l hl => ?_) (fun l hl => ?_)
        (fun l hl => ?_) (fun l hl => ?_) fun _ _ => rfl
      all_goals rw [mem_Ioc] at hl
      · rw [mem_Ioc]; omega
      · rw [mem_Ioc]; omega
      · omega
      · omega
    have h8' : ∑ l ∈ Ioc b (g - jm), lr l + ∑ l ∈ Ioc (g - jm) (g - b), lr l = ∑ l ∈ Ioc b (g - b), lr l :=
      sum_Ioc_consecutive lr (by omega) (by omega)
    have h9' : ∑ l ∈ Ioc b (g - b), lr l + ∑ l ∈ Ioc (g - b) g, lr l = ∑ l ∈ Ioc b g, lr l :=
      sum_Ioc_consecutive lr (by omega) (Nat.sub_le _ _)
    have hCbG := htup 0 b (by omega) G hGself
    rw [Nat.sub_zero] at hCbG
    have c1 := (abs_le.1 hCbG.2).2
    have c2 := (abs_le.1 hlE1).1
    linarith only [hex, h1, h2, h3, h4, h5, h6, h7, h8', h9', c1, c2, hlCb, hav, hv, hlR, hDm, hs0]
  -- conclusion
  have hRstar : Real.log (Rstar n g G) = Real.log (Pz (2 * n) g) + ((g - 1 : ℕ) : ℝ) * gam n g G := by
    unfold Rstar
    rw [Real.log_mul (hP g le_rfl).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlRe : lR = Real.log (Pz (2 * n) g) + ((g - b : ℕ) : ℝ) * gam n g G := by
    have e1 : Pz (2 * n) g = Pz (2 * n) b * ∏ l ∈ Ioc b g, zbar (2 * n) l := by
      unfold Pz
      have h1 : Icc 1 g = Icc 1 b ∪ Ioc b g := by
        ext x; simp only [mem_union, mem_Icc, mem_Ioc]; omega
      rw [h1, prod_union]
      rw [disjoint_left]
      intro x h2 h3
      rw [mem_Icc] at h2
      rw [mem_Ioc] at h3
      omega
    have hz : ∀ l ∈ Ioc b g, 0 < zbar (2 * n) l := fun l hl => by
      rw [mem_Ioc] at hl
      exact zbar_pos hnpos (by omega) (show l ≤ 2 * n - 1 by omega)
    have e2 : ∑ l ∈ Ioc b g, lr l = Real.log (∏ l ∈ Ioc b g, zbar (2 * n) l) + ((g - b : ℕ) : ℝ) * gam n g G := by
      rw [Real.log_prod fun l hl => (hz l hl).ne', ← Nat.card_Ioc, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun l hl => ?_
      rw [hlr]
      dsimp only
      unfold rref
      rw [Real.log_mul (hz l hl).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hlR, e2, e1, Real.log_mul hPb.ne' (prod_pos hz).ne']
    ring
  have hdiff : |lR - Real.log (Rstar n g G)| ≤ s := by
    have e1 : lR - Real.log (Rstar n g G) = -(((b - 1 : ℕ) : ℝ) * gam n g G) := by
      rw [hlRe, hRstar]
      have h : g - 1 = g - b + (b - 1) := by omega
      rw [h, Nat.cast_add]
      ring
    rw [e1, abs_neg, abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (abs_nonneg _)).trans hγ
  have hv0 : -(3 * s) ≤ v := by
    have h1 : (0 : ℝ) < 1 - s := by linarith only [hs1]
    have h2 := Real.log_le_log h1 hLow
    rw [Real.log_div hCr.ne' hRs0.ne'] at h2
    have h3 := (log_near (x := 1 - s) (y := 1) (s := s) h1 (by linarith only [hs1])
      (by rw [div_one, show 1 - s - 1 = -s by ring, abs_neg, abs_of_pos hs0])).2
    rw [Real.log_one, sub_zero] at h3
    have h4 := (abs_le.1 h3).1
    have h5 := (abs_le.1 hdiff).2
    linarith only [h2, h4, h5, hv]
  have hsD : s * Dm ≤ Dm / 10000 := by
    have := mul_le_mul_of_nonneg_right hs1 hDm0
    linarith only [this]
  have hDsmall : Dm ≤ 1 := by linarith only [hfirst, hsecond, hpairs, hbeta, hv0, hsD, hs1, hs0]
  refine ⟨?_, fun l h1 h2 => ?_⟩
  swap
  · have h3 : s * Dm ≤ s := mul_le_of_le_one_right hs0.le hDsmall
    have h4 : Dm ≤ 130 * s := by linarith only [hfirst, hsecond, hpairs, hbeta, hv0, h3, hs0]
    rw [← hbdef] at h1 h2
    exact (hDle l h1 h2).trans (by linarith only [h4, hsε, hs0])
  have hsD' : s * Dm ≤ s := mul_le_of_le_one_right hs0.le hDsmall
  have hvle : v ≤ 40 * s := by linarith only [hfirst, hsecond, hpairs, hbeta, hsD', hs0, hDm0]
  have hfin : Real.log ((Col g G : ℝ) / Rstar n g G) ≤ 41 * s := by
    rw [Real.log_div hCr.ne' hRs0.ne']
    have h5 := (abs_le.1 hdiff).2
    linarith only [hvle, h5, hv]
  have hpos : 0 < (Col g G : ℝ) / Rstar n g G := div_pos hCr hRs0
  rw [Real.log_le_iff_le_exp hpos] at hfin
  refine hfin.trans ?_
  have h41 : |41 * s| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    linarith only [hs1]
  have h1 := (le_abs_self _).trans (abs_exp_sub_one_le_two h41)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 41 * s)] at h1
  linarith only [h1, hsε, hs0]

/-- **The upper bound of Section 11.** -/
theorem upperHost (h4b : Section4b) (h5 : Section5) : UpperHost := by
  intro ε hε c₀ hc δ hδ hδ'
  obtain ⟨n₀, h⟩ := upperHost_entropy h4b h5 ε hε c₀ hc δ hδ hδ'
  exact ⟨n₀, fun n hn g G hG => (h n hn g G hG).1⟩

end

end DenseHost
