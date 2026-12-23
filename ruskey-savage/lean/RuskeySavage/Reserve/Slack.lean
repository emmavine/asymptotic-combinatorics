module

public import RuskeySavage.Reserve.DeficitAndConcentration
public import RuskeySavage.Reserve.Cap

@[expose] public section

/-!
# The slack over the reduced vertices
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Reserve

open Finset SimpleGraph RuskeySavage Combined.Ranks

noncomputable section

open Classical

variable {n : ℕ} (X : Cut n) (p : Fin n → Sym2 (V n) → ℝ)

/-- `l = D⁻¹ ∑ p^i`. -/
def lw (e : Sym2 (V n)) : ℝ := (∑ i, p i e) / Dn n

/-- The reference weight `x = G(0) + l`. -/
def xw (M : Finset (Sym2 (V n))) (e : Sym2 (V n)) : ℝ := G0 M e + lw p e

variable {p} (hp : Scaled X.M p)

include hp in
lemma lw_nonneg (e : Sym2 (V n)) : 0 ≤ lw p e :=
  div_nonneg (sum_nonneg fun i _ => (hp.weight i).nonneg e) (Dn_pos X.hn).le

include hp in
lemma lw_off {e : Sym2 (V n)} (he : e ∉ freeE X.M) : lw p e = 0 := by
  unfold lw
  rw [sum_eq_zero fun i _ => (hp.weight i).off e fun h => he (mem_Adm.1 h).1, zero_div]

lemma wdeg_lw (v : V n) : wdeg (lw p) v = (∑ i, wdeg (p i) v) / Dn n := by
  unfold wdeg lw
  rw [← sum_div, sum_comm]

include hp in
lemma wdeg_xw (v : V n) : wdeg (xw p X.M) v = bdem X.M v := by
  have h1 : wdeg (lw p) v = wdeg (F X.M 0) v := by
    rw [wdeg_lw, wdeg_F0 X.hM]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [hp.deg i v]
    unfold FU
    by_cases h : SS X.M i v
    · rw [chi_pos h, if_pos (show ∃ e, (e, i) ∈ T X.M ∧ fl i v ∈ e from h)]
    · rw [chi_neg h, if_neg (show ¬ ∃ e, (e, i) ∈ T X.M ∧ fl i v ∈ e from h)]
  have h2 : wdeg (xw p X.M) v = wdeg (G0 X.M) v + wdeg (lw p) v := wdeg_add _ _ _
  rw [h2, h1, add_comm]
  exact wdeg_base X.hM X.hn v

include hp in
lemma xw_weight : IsWeight (freeE X.M) (xw p X.M) :=
  ⟨fun e => add_nonneg (G0_nonneg X.hn e) (lw_nonneg X hp e), fun e he => by
    unfold xw
    rw [lw_off X hp he, G0, if_neg he, add_zero]⟩

include hp in
lemma wdeg_lw_le_one (v : V n) : wdeg (lw p) v ≤ 1 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast X.hn
  rw [wdeg_lw, div_le_one (Dn_pos X.hn)]
  refine le_trans ?_ (Dn_ge X.hn)
  have : ∑ i, wdeg (p i) v ≤ ∑ _i : Fin n, (1 : ℝ) :=
    sum_le_sum fun i _ => by rw [hp.deg]; exact chi_le_one _
  simpa using this

lemma G0_le {e : Sym2 (V n)} : G0 X.M e ≤ 4 / n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast X.hn
  have hD := Dn_pos X.hn
  have h4 : (4 : ℝ) / Dn n ≤ 4 / n :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (Dn_ge X.hn)
  refine le_trans ?_ h4
  unfold G0
  split_ifs with hf hs
  all_goals try exact div_nonneg (by norm_num) hD.le
  all_goals
    refine div_le_div_of_nonneg_right ?_ hD.le
    have hnh : nh X.M e ≤ 1 := by
      obtain ⟨hadj, _⟩ := mem_freeE.1 hf
      clear hf
      induction e using Sym2.ind with
      | h x y =>
        obtain ⟨j, hj⟩ := adj_dir hadj
        change y = fl j x at hj
        subst y
        rw [nh_dir]
        split_ifs with a b
        · exact absurd b (nbr_covered X.hM a j)
        all_goals norm_num
    have : 2 / ((n : ℝ) - 2) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith

include hp in
lemma not_SS_par {i : Fin n} {v : V n} (h : X.par i v) : ¬ SS X.M i v := by
  rintro ⟨e, he, hm⟩
  have ht := mem_T.1 he
  have h1 : s(v, fl i v) ∈ X.M := h.2 ▸ X.pt_mem h.1
  have h2 : e = s(v, fl i v) := edge_unique X.hM ht.1 h1 hm (Sym2.mem_mk_right _ _)
  exact ht.2.1 (by
    change IsDir i e
    rw [h2]; exact ⟨v, rfl⟩)

lemma Ap_SS_Rc {i : Fin n} {w : V n} (hA : X.Ap w) (hS : SS X.M i w) : X.Rc i w := by
  have np : ¬ X.par i w := by
    intro c
    obtain ⟨e, he, hm⟩ := hS
    have hT := mem_T.1 he
    have h1 : s(w, fl i w) ∈ X.M := c.2 ▸ X.pt_mem c.1
    have h2 : e = s(w, fl i w) := edge_unique X.hM hT.1 h1 hm (Sym2.mem_mk_right _ _)
    exact hT.2.1 (by
      change IsDir i e
      rw [h2]; exact ⟨w, rfl⟩)
  obtain ⟨e, he, hm⟩ := hS
  have hT := mem_T.1 he
  refine ⟨hA, np, fun c => ?_⟩
  have h2 : e = s(fl i w, fl i (X.pt w)) :=
    edge_unique X.hM hT.1 c.1 hm (Sym2.mem_mk_left _ _)
  apply hT.2.2
  change tr i e ∈ X.M
  rw [h2]
  have : tr i s(fl i w, fl i (X.pt w)) = s(w, X.pt w) := by
    change s(fl i (fl i w), fl i (fl i (X.pt w))) = _
    rw [fl_fl, fl_fl]
  rw [this]
  exact X.pt_mem hA.2.1

/-- The free neighbours of `v` in `I`. -/
def nbI (v : V n) : Finset (V n) := X.I.filter fun w => s(v, w) ∈ freeE X.M

include hp in
/-- **The slack proposition**. -/
theorem margin {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1 / 2) (K : ℕ) (B : Finset (V n))
    (hBout : ∀ v ∈ B, X.out v) (hBU : ∀ v ∈ B, sq_ (lw p) ρ K v < 1)
    (hBn : ∀ v ∈ B, ((nbI X v).card : ℝ) ≤ n / 32) :
    1 / 10 ^ 4 * ρ ^ 2 * B.card ≤ X.lam := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast X.hn
  have hD := Dn_pos X.hn
  have hnD := Dn_ge X.hn
  have lam0 := X.lam_nonneg
  have sumD := X.sum_Dd
  have p0 : ∀ i e, 0 ≤ p i e := fun i e => (hp.weight i).nonneg e
  have l0 := lw_nonneg X hp
  have nD : (n : ℝ) / Dn n ≤ 1 := (div_le_one hD).2 hnD
  have Blam : ∀ c : ℝ, 0 ≤ c → c * n * X.lam / Dn n ≤ c * X.lam := by
    intro c c0
    rw [div_le_iff₀ hD]
    have := mul_le_mul_of_nonneg_left hnD (mul_nonneg c0 lam0)
    linear_combination this
  -- the weight `x` from `B` to `I`
  set x := xw p X.M with hx
  have xW := xw_weight X hp
  have xdeg := wdeg_xw X hp
  have xI : ∀ v w, v ∈ X.I → w ∈ X.I → x s(v, w) = 0 := fun v w hv hw =>
    xW.off _ fun h => X.indep v w h hv hw
  have split : ∀ f : V n → ℝ, ∑ w, f w = (∑ w ∈ X.I, f w) + ∑ w ∈ univ \ X.I, f w := by
    intro f
    rw [add_comm, sum_sdiff (subset_univ _)]
  have outout : ∑ v ∈ univ \ X.I, ∑ w ∈ univ \ X.I, x s(v, w) = 2 * X.lam := by
    have e1 : ∑ v ∈ univ \ X.I, ∑ w ∈ univ \ X.I, x s(v, w)
        = (∑ v ∈ univ \ X.I, (bdem X.M v : ℝ)) - ∑ v ∈ univ \ X.I, ∑ w ∈ X.I, x s(v, w) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← xdeg v]
      unfold wdeg
      rw [split]; ring
    have e2 : ∑ v ∈ univ \ X.I, ∑ w ∈ X.I, x s(v, w) = ∑ v ∈ X.I, (bdem X.M v : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun w hw => ?_
      rw [← xdeg w]
      unfold wdeg
      rw [split (fun u => x s(w, u)), sum_eq_zero fun v hv => xI w v hw hv, zero_add]
      exact sum_congr rfl fun v _ => by rw [Sym2.eq_swap]
    rw [e1, e2]
    unfold Cut.lam
    have := split (fun v => (bdem X.M v : ℝ))
    linarith
  have S1 : (B.card : ℝ) - 2 * X.lam ≤ ∑ v ∈ B, ∑ w ∈ X.I, x s(v, w) := by
    have h1 : ∀ v ∈ B, 1 - ∑ w ∈ univ \ X.I, x s(v, w) ≤ ∑ w ∈ X.I, x s(v, w) := by
      intro v _
      have h2 := xdeg v
      unfold wdeg at h2
      rw [split, ← hx] at h2
      have h3 : (1 : ℝ) ≤ bdem X.M v := by
        have : 1 ≤ bdem X.M v := by
          have := X.hM.1.2 v
          unfold bdem; omega
        exact_mod_cast this
      linarith
    have h2 : ∑ v ∈ B, ∑ w ∈ univ \ X.I, x s(v, w) ≤ 2 * X.lam := by
      rw [← outout]
      refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ =>
        sum_nonneg fun _ _ => xW.nonneg _
      exact mem_sdiff.2 ⟨mem_univ _, hBout v hv⟩
    have := sum_le_sum h1
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  have S2 : ∑ v ∈ B, ∑ w ∈ X.I, G0 X.M s(v, w) ≤ B.card / 8 := by
    have h1 : ∀ v ∈ B, ∑ w ∈ X.I, G0 X.M s(v, w) ≤ 1 / 8 := by
      intro v hv
      have e : ∑ w ∈ X.I, G0 X.M s(v, w) = ∑ w ∈ nbI X v, G0 X.M s(v, w) := by
        refine (sum_filter_of_ne fun w _ h => ?_).symm
        by_contra c
        exact h (by rw [G0, if_neg c])
      rw [e]
      refine (sum_le_sum fun w _ => G0_le X).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hBn v hv) (div_nonneg (by norm_num)
        (Nat.cast_nonneg _))).trans (le_of_eq ?_)
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]; ring
  have SA : ∑ v ∈ B, ∑ w ∈ X.I.filter (fun w => X.Ap w), lw p s(v, w) ≤ 4 * X.lam := by
    have h1 : ∑ v ∈ B, ∑ w ∈ X.I.filter (fun w => X.Ap w), lw p s(v, w)
        ≤ ∑ w ∈ X.I.filter (fun w => X.Ap w), wdeg (lw p) w := by
      rw [sum_comm]
      refine sum_le_sum fun w _ => ?_
      refine le_trans (le_of_eq (sum_congr rfl fun v _ => by rw [Sym2.eq_swap]))
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => l0 _)
    have h2 : ∑ w ∈ X.I.filter (fun w => X.Ap w), wdeg (lw p) w ≤ (∑ i, cnt (X.Rc i)) / Dn n := by
      rw [sum_congr rfl fun w _ => wdeg_lw (p := p) w, ← sum_div]
      refine div_le_div_of_nonneg_right ?_ hD.le
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      unfold cnt
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (subset_univ (X.I.filter fun w => X.Ap w)) fun _ _ _ => chi_nonneg _)
      refine sum_le_sum fun w hw => ?_
      rw [hp.deg i w]
      by_cases h : SS X.M i w
      · rw [chi_pos h, chi_pos (Ap_SS_Rc X (mem_filter.1 hw).2 h)]
      · rw [chi_neg h]; exact chi_nonneg _
    have h4 : ∑ i, cnt (X.Rc i) ≤ 2 * ∑ i, X.Dd i := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have a := cnt_nonneg (X.Qc i)
      have b := cnt_nonneg (X.lc i)
      unfold Cut.Dd; linarith
    refine (h1.trans h2).trans (le_trans (div_le_div_of_nonneg_right
      (show ∑ i, cnt (X.Rc i) ≤ 4 * n * X.lam by linarith) hD.le) (Blam 4 (by norm_num)))
  have SL : (B.card : ℝ) - 2 * X.lam - B.card / 8 - 4 * X.lam
      ≤ ∑ v ∈ B, ∑ w ∈ X.L, lw p s(v, w) := by
    have h1 : ∀ v ∈ B, ∑ w ∈ X.I, x s(v, w) = (∑ w ∈ X.I, G0 X.M s(v, w))
        + (∑ w ∈ X.L, lw p s(v, w)) + ∑ w ∈ X.I.filter (fun w => X.Ap w), lw p s(v, w) := by
      intro v _
      have : ∑ w ∈ X.I, x s(v, w) = (∑ w ∈ X.I, G0 X.M s(v, w)) + ∑ w ∈ X.I, lw p s(v, w) := by
        rw [← sum_add_distrib]; rfl
      rw [this, ← sum_filter_add_sum_filter_not X.I (fun w => X.Ap w) (fun w => lw p s(v, w))]
      have e : X.I.filter (fun w => ¬ X.Ap w) = X.L := by
        ext w; rw [mem_filter, X.mem_L]
      rw [e]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib] at S1
    linarith
  -- restriction to the columns
  set mi : Fin n → V n → V n → ℝ := fun i v w => chi (X.ZT i v) * p i s(v, w) with hmi
  set m : V n → V n → ℝ := fun v w => (∑ i, mi i v w) / Dn n with hm
  have mi0 : ∀ i v w, 0 ≤ mi i v w := fun i v w => mul_nonneg (chi_nonneg _) (p0 _ _)
  have m0 : ∀ v w, 0 ≤ m v w := fun v w => div_nonneg (sum_nonneg fun i _ => mi0 i v w) hD.le
  have ml : ∀ v w, m v w ≤ lw p s(v, w) := fun v w =>
    div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      mul_le_of_le_one_left (p0 _ _) (chi_le_one _)) hD.le
  have loss : ∀ v ∈ B, ∀ i, ∑ w ∈ X.L, p i s(v, w)
      ≤ (∑ w ∈ X.L, mi i v w) + (chi (fl i v ∈ nbI X v) + chi (X.lc i v)) := by
    intro v hv i
    have h1 : ∑ w ∈ X.L, p i s(v, w) ≤ 1 := X.sum_p_le hp i v _
    have n1 := chi_nonneg (fl i v ∈ nbI X v)
    have n2 := chi_nonneg (X.lc i v)
    have n3 : 0 ≤ ∑ w ∈ X.L, mi i v w := sum_nonneg fun w _ => mi0 i v w
    by_cases hz : X.ZT i v
    · have : ∑ w ∈ X.L, mi i v w = ∑ w ∈ X.L, p i s(v, w) :=
        sum_congr rfl fun w _ => by simp only [hmi, chi_pos hz, one_mul]
      linarith
    by_cases hpar : X.par i v
    · have : ∑ w ∈ X.L, p i s(v, w) = 0 := sum_eq_zero fun w _ => by
        by_contra c
        exact not_SS_par X hp hpar (X.p_adm hp c).2.2.1
      linarith
    by_cases ho : X.out (fl i v)
    · have : X.lc i v := ⟨hBout v hv, ho, fun c => hz ⟨c, ho, hpar⟩⟩
      rw [chi_pos this] at n2 ⊢; linarith
    · have : fl i v ∈ nbI X v := by
        refine mem_filter.2 ⟨not_not.1 ho, mem_freeE_dir.2 fun c => ?_⟩
        exact hpar ⟨⟨_, c⟩, X.pt_eq c⟩
      rw [chi_pos this]; linarith
  have Sm : (B.card : ℝ) - B.card / 8 - B.card / 32 - 8 * X.lam
      ≤ ∑ v ∈ B, ∑ w ∈ X.L, m v w := by
    have h1 : ∀ v ∈ B, ∑ w ∈ X.L, lw p s(v, w) ≤ (∑ w ∈ X.L, m v w)
        + ((n : ℝ) / 32) / Dn n + (∑ i, chi (X.lc i v)) / Dn n := by
      intro v hv
      have e1 : ∑ w ∈ X.L, lw p s(v, w) = (∑ i, ∑ w ∈ X.L, p i s(v, w)) / Dn n := by
        unfold lw
        rw [← sum_div, sum_comm]
      have e2 : ∑ w ∈ X.L, m v w = (∑ i, ∑ w ∈ X.L, mi i v w) / Dn n := by
        simp only [hm]
        rw [← sum_div, sum_comm]
      have e3 : ∑ i, chi (fl i v ∈ nbI X v) ≤ (n : ℝ) / 32 := by
        refine le_trans ?_ (hBn v hv)
        have e : ∑ i, chi (fl i v ∈ nbI X v)
            = ((univ.filter fun i => fl i v ∈ nbI X v).card : ℝ) := by
          rw [card_filter]
          push_cast
          exact sum_congr rfl fun i _ => by
            by_cases h : fl i v ∈ nbI X v <;> simp [chi_pos, chi_neg, h]
        rw [e]
        exact_mod_cast card_le_card_of_injOn (fun i => fl i v)
          (fun i hi => (mem_filter.1 hi).2) (fun a _ b _ h => fl_dir_inj h)
      rw [e1, e2, ← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hD.le
      refine (sum_le_sum fun i _ => loss v hv i).trans ?_
      rw [sum_add_distrib, sum_add_distrib]
      linarith
    have h2 := sum_le_sum h1
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h2
    have h3 : (B.card : ℝ) * ((n : ℝ) / 32 / Dn n) ≤ B.card / 32 := by
      have : (n : ℝ) / 32 / Dn n ≤ 1 / 32 := by
        rw [div_le_iff₀ hD]; linarith
      exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
    have h4 : ∑ v ∈ B, (∑ i, chi (X.lc i v)) / Dn n ≤ 2 * X.lam := by
      rw [← sum_div]
      refine le_trans (div_le_div_of_nonneg_right
        (show ∑ v ∈ B, ∑ i, chi (X.lc i v) ≤ 2 * n * X.lam from ?_) hD.le) (Blam 2 (by norm_num))
      rw [sum_comm]
      refine le_trans (sum_le_sum fun i _ => ?_) sumD
      have a := cnt_nonneg (X.Qc i)
      have b := cnt_nonneg (X.Rc i)
      have : ∑ v ∈ B, chi (X.lc i v) ≤ cnt (X.lc i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => chi_nonneg _
      unfold Cut.Dd; linarith
    linarith
  -- the trace controls `P_w / A_w`
  have PA : ∑ w ∈ X.L, (∑ v, m v w ^ 2) / (∑ v, m v w) ≤ 20 * X.lam := by
    have one : ∀ w ∈ X.L, (∑ v, m v w ^ 2) / (∑ v, m v w)
        ≤ (∑ i, ((∑ v, chi (X.ZT i v) * p i s(v, w) ^ 2)
            + X.cc p i w * (1 - X.cc p i w))) / Dn n := by
      intro w _
      set c : Fin n → ℝ := fun i => ∑ v, mi i v w with hc
      set q : Fin n → ℝ := fun i => ∑ v, mi i v w ^ 2 with hq
      have c0 : ∀ i, 0 ≤ c i := fun i => sum_nonneg fun v _ => mi0 i v w
      have c1 : ∀ i, c i ≤ 1 := fun i => by
        refine (sum_le_sum fun v _ => mul_le_of_le_one_left (p0 i _) (chi_le_one _)).trans ?_
        rw [sum_congr rfl fun v _ => by rw [Sym2.eq_swap]]
        exact X.sum_p_le hp i w univ
      have mic : ∀ i v, mi i v w ≤ c i := fun i v =>
        single_le_sum (f := fun v => mi i v w) (fun v _ => mi0 i v w) (mem_univ v)
      have qq : ∀ i, q i = ∑ v, chi (X.ZT i v) * p i s(v, w) ^ 2 := fun i => by
        refine sum_congr rfl fun v _ => ?_
        simp only [hmi]
        by_cases h : X.ZT i v
        · rw [chi_pos h]; ring
        · rw [chi_neg h]; ring
      have cc : ∀ i, X.cc p i w = c i := fun i => rfl
      have key : ∀ i, q i / c i ≤ q i + c i * (1 - c i) := by
        intro i
        have q0 : 0 ≤ q i := sum_nonneg fun _ _ => sq_nonneg _
        rcases (c0 i).lt_or_eq with h | h
        swap
        · rw [← h]; simp [q0]
        have qc : q i ≤ c i ^ 2 := by
          rw [sq]
          change ∑ v, mi i v w ^ 2 ≤ (∑ v, mi i v w) * c i
          rw [sum_mul]
          refine sum_le_sum fun v _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left (mic i v) (mi0 i v w)
        rw [div_le_iff₀ h]
        nlinarith [mul_le_mul_of_nonneg_right qc (show 0 ≤ 1 - c i by linarith [c1 i])]
      have CS : ∀ v, (∑ i, mi i v w) ^ 2 ≤ (∑ i, c i) * ∑ i, mi i v w ^ 2 / c i := by
        intro v
        refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => c0 i)
          (fun i _ => div_nonneg (sq_nonneg _) (c0 i)) fun i _ => le_of_eq ?_
        rcases (c0 i).lt_or_eq with h | h
        · field_simp
        · have : mi i v w = 0 := le_antisymm (h ▸ mic i v) (mi0 i v w)
          rw [this]; simp
      have Av : ∑ v, m v w = (∑ i, c i) / Dn n := by
        simp only [hm, hc]
        rw [← sum_div, sum_comm]
      have Pv : ∑ v, m v w ^ 2 ≤ (∑ i, c i) * (∑ i, q i / c i) / Dn n ^ 2 := by
        have e : ∀ v, m v w ^ 2 = (∑ i, mi i v w) ^ 2 / Dn n ^ 2 := fun v => by
          simp only [hm]; rw [div_pow]
        rw [sum_congr rfl fun v _ => e v, ← sum_div]
        refine div_le_div_of_nonneg_right ((sum_le_sum fun v _ => CS v).trans (le_of_eq ?_))
          (sq_nonneg _)
        rw [← mul_sum]
        refine congrArg _ ?_
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        change _ = (∑ v, mi i v w ^ 2) / c i
        rw [sum_div]
      have S0 : 0 ≤ ∑ i, q i / c i :=
        sum_nonneg fun i _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (c0 i)
      have le1 : (∑ v, m v w ^ 2) / (∑ v, m v w) ≤ (∑ i, q i / c i) / Dn n := by
        rcases (sum_nonneg fun i (_ : i ∈ univ) => c0 i).lt_or_eq with h | h
        swap
        · rw [Av, ← h, zero_div, div_zero]; exact div_nonneg S0 hD.le
        rw [Av, div_le_iff₀ (div_pos h hD)]
        refine Pv.trans (le_of_eq ?_)
        field_simp
      refine le1.trans (div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hD.le)
      rw [← qq, cc]
      exact key i
    refine (sum_le_sum one).trans ?_
    rw [← sum_div]
    refine le_trans (div_le_div_of_nonneg_right (show _ ≤ 20 * n * X.lam from ?_) hD.le)
      (Blam 20 (by norm_num))
    rw [sum_comm]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (X.concentration hp)
    rw [sum_add_distrib]
    rfl
  -- the first halvings
  have ex : ∀ v, ∃ t : ℕ, v ∈ B →
      sq_ (lw p) ρ t v = 1 ∧ wdeg (lp (lw p) ρ (sq_ (lw p) ρ t)) v < 1 / 2 := by
    intro v
    by_cases hv : v ∈ B
    · obtain ⟨t, ht⟩ := first (l := lw p) ρ1 (hBU v hv)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose t ht using ex
  set big : V n → V n → Prop := fun v w => ρ * sq_ (lw p) ρ (t v) w < m v w with hbig
  have Ssmall : ∑ v ∈ B, ∑ w ∈ X.L.filter (fun w => ¬ big v w), m v w ≤ B.card / 2 := by
    have h1 : ∀ v ∈ B, ∑ w ∈ X.L.filter (fun w => ¬ big v w), m v w ≤ 1 / 2 := by
      intro v hv
      refine le_trans (sum_le_sum fun w hw => ?_) (le_trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ (X.L.filter fun w => ¬ big v w))
          fun w _ _ => (?_ : 0 ≤ lp (lw p) ρ (sq_ (lw p) ρ (t v)) s(v, w))) (ht v hv).2.le)
      · refine le_min (ml v w) ?_
        have := not_lt.1 (mem_filter.1 hw).2
        change m v w ≤ ρ * (sq_ (lw p) ρ (t v) v * sq_ (lw p) ρ (t v) w)
        rw [(ht v hv).1, one_mul]
        exact this
      · have g := good (l := lw p) (wdeg_lw_le_one X hp) ρ0 ρ1 (t v)
        refine le_min (l0 _) (mul_nonneg ρ0.le (mul_nonneg ?_ ?_))
        exacts [(sq_nonneg ρ).trans (g.low v), (sq_nonneg ρ).trans (g.low w)]
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]; ring
  have Sbig : ∑ v ∈ B, ∑ w ∈ X.L.filter (fun w => big v w), m v w ≤ 60 * X.lam / ρ ^ 2 := by
    have swap : ∑ v ∈ B, ∑ w ∈ X.L.filter (fun w => big v w), m v w
        = ∑ w ∈ X.L, ∑ v ∈ B.filter (fun v => big v w), m v w := by
      simp only [sum_filter]
      exact sum_comm
    have one : ∀ w ∈ X.L, ∑ v ∈ B.filter (fun v => big v w), m v w
        ≤ 3 / ρ ^ 2 * ((∑ v, m v w ^ 2) / (∑ v, m v w)) := by
      intro w _
      have h := lem_plaf (l := lw p) l0 (wdeg_lw_le_one X hp) ρ0 ρ1 w (fun v => m v w)
        (fun v => m0 v w) (fun v => (ml v w).trans_eq (by rw [Sym2.eq_swap]))
        (B.filter fun v => big v w) t (fun v hv => (ht v (mem_filter.1 hv).1).1)
        (fun v hv => (mem_filter.1 hv).2)
      refine h.trans (le_of_eq ?_)
      rw [div_mul_div_comm]
    rw [swap]
    refine (sum_le_sum one).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left PA (div_nonneg (by norm_num) (sq_nonneg _))).trans
      (le_of_eq ?_)
    ring
  have total : ∑ v ∈ B, ∑ w ∈ X.L, m v w ≤ B.card / 2 + 60 * X.lam / ρ ^ 2 := by
    have : ∀ v ∈ B, ∑ w ∈ X.L, m v w = (∑ w ∈ X.L.filter (fun w => ¬ big v w), m v w)
        + ∑ w ∈ X.L.filter (fun w => big v w), m v w := fun v _ => by
      rw [add_comm, sum_filter_add_sum_filter_not]
    rw [sum_congr rfl this, sum_add_distrib]
    linarith
  have ρ2 : (0 : ℝ) < ρ ^ 2 := pow_pos ρ0 2
  have ρq : ρ ^ 2 ≤ 1 / 4 := by nlinarith
  have fin : (11 / 32) * (B.card : ℝ) ≤ 8 * X.lam + 60 * X.lam / ρ ^ 2 := by linarith
  have h1 := mul_le_mul_of_nonneg_left fin ρ2.le
  have h2 : ρ ^ 2 * (60 * X.lam / ρ ^ 2) = 60 * X.lam := by field_simp
  rw [mul_add, h2] at h1
  have h3 := mul_le_mul_of_nonneg_right ρq (show 0 ≤ 8 * X.lam by linarith)
  have h4 : 0 ≤ ρ ^ 2 * (B.card : ℝ) := mul_nonneg ρ2.le (Nat.cast_nonneg _)
  nlinarith

end

end Combined.Reserve
