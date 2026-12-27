module

public import HamBip.Conc.Dense
public import HamBip.Cycles
public import HamBip.Glue
public import LatinSeq.MeanUpper.Main
public import LatinSeq.Inclusion.Expansion

/-!
# Removing and putting back a Hamiltonian pair

The sparse degrees `j` are compared with the dense degree `n + 2 - j`.
-/

@[expose] public section

namespace HamBip.Conc

open Finset Filter Equiv LatinSeq.Moments LatinSeq.MeanUpper
open LatinSeq (Bip regs Emu bsize Pat inj comps pdens Ymat NormBound IsCopy)
open scoped Classical Topology

noncomputable section

variable {n j : ℕ}

/-- The graph of a pair. -/
def Pg (q : Pr n) : Bip n := edg q

theorem row_two (n2 : 2 ≤ n) {q : Pr n} (hq : q ∈ hp n) (c : Fin n) :
    (univ.filter fun s => edg q c s).card = 2 := by
  have ap := (mem_filter.1 hq).2.apart n2 c
  have e : (univ.filter fun s => edg q c s) = {q.1 c, q.2 c} := by
    ext s
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_right (mem_univ _)]
    unfold edg
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  rw [e, card_pair ap]

theorem col_two (n2 : 2 ≤ n) {q : Pr n} (hq : q ∈ hp n) (s : Fin n) :
    (univ.filter fun c => edg q c s).card = 2 := by
  have ap := (mem_filter.1 hq).2.apart n2
  have e : (univ.filter fun c => edg q c s) = {q.1.symm s, q.2.symm s} := by
    ext c
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_right (mem_univ _)]
    unfold edg
    exact or_congr q.1.eq_symm_apply.symm q.2.eq_symm_apply.symm
  rw [e, card_pair]
  intro h
  refine ap (q.1.symm s) ?_
  rw [q.1.apply_symm_apply, h, q.2.apply_symm_apply]

/-- The complement of `G` with the pair put back. -/
def fl (G : Bip n) (q : Pr n) : Bip n := Gᶜ ⊔ Pg q

theorem fl_mem (n2 : 2 ≤ n) (hj : 2 ≤ j) (hjn : j ≤ n) {G : Bip n} (hG : G ∈ regs n j) {q : Pr n} (hq : q ∈ hpIn G) :
    fl G q ∈ regs n (n + 2 - j) ∧ q ∈ hpIn (fl G q) ∧ fl (fl G q) q = G := by
  obtain ⟨hq, sub⟩ := mem_filter.1 hq
  have adj : ∀ c s, fl G q c s ↔ ¬G c s ∨ edg q c s := fun c s => Iff.rfl
  obtain ⟨-, r, cl⟩ := mem_filter.1 hG
  have count : ∀ (A B : Fin n → Prop), (∀ x, B x → A x) → (univ.filter A).card = j → (univ.filter B).card = 2 →
      (univ.filter fun x => ¬A x ∨ B x).card = n + 2 - j := by
    intro A B h a b
    have c := card_filter_add_card_filter_not (s := univ) A
    rw [card_univ, Fintype.card_fin, a] at c
    rw [filter_or, card_union_of_disjoint, b]
    · omega
    · refine disjoint_left.2 fun x h1 h2 => ?_
      exact (mem_filter.1 h1).2 (h x (mem_filter.1 h2).2)
  refine ⟨mem_filter.2 ⟨mem_univ _, fun c => ?_, fun s => ?_⟩, mem_filter.2 ⟨hq, fun c s h => (adj c s).2 (.inr h)⟩, ?_⟩
  · have := count (fun s => G c s) (fun s => edg q c s) (fun s h => sub c s h) (by convert r c) (row_two n2 hq c)
    convert this using 2
    ext s
    simp only [mem_filter, mem_univ, true_and, adj]
  · have := count (fun c => G c s) (fun c => edg q c s) (fun c h => sub c s h) (by convert cl s) (col_two n2 hq s)
    convert this using 2
    ext c
    simp only [mem_filter, mem_univ, true_and, adj]
  · funext c s
    have h := sub c s
    refine propext ?_
    change ¬fl G q c s ∨ edg q c s ↔ G c s
    rw [adj]
    constructor
    · rintro (x | x)
      · by_contra g
        exact x (.inl g)
      · exact h x
    · intro g
      by_cases e : edg q c s
      · exact .inr e
      · exact .inl fun x => x.elim (fun y => y g) e

theorem sum_transfer (n2 : 2 ≤ n) (hj : 2 ≤ j) (hjn : j ≤ n) (f : Bip n → ℝ) :
    ∑ G ∈ regs n j, (HP G : ℝ) * f G = ∑ K ∈ regs n (n + 2 - j), ∑ q ∈ hpIn K, f (fl K q) := by
  have hD : 2 ≤ n + 2 - j := by omega
  have hDn : n + 2 - j ≤ n := by omega
  have back : n + 2 - (n + 2 - j) = j := by omega
  have e1 : ∑ G ∈ regs n j, (HP G : ℝ) * f G = ∑ p ∈ (regs n j).sigma fun G => hpIn G, f p.1 := by
    rw [sum_sigma]
    exact sum_congr rfl fun G _ => by dsimp only; rw [sum_const, nsmul_eq_mul]; rfl
  rw [e1, sum_sigma' (regs n (n + 2 - j)) fun K => hpIn K]
  refine sum_bij' (fun p _ => ⟨fl p.1 p.2, p.2⟩) (fun p _ => ⟨fl p.1 p.2, p.2⟩) (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_
  all_goals obtain ⟨a, b⟩ := mem_sigma.1 hp
  · obtain ⟨x, y, -⟩ := fl_mem n2 hj hjn a b
    exact mem_sigma.2 ⟨x, y⟩
  · obtain ⟨x, y, -⟩ := fl_mem n2 hD hDn a b
    rw [back] at x
    exact mem_sigma.2 ⟨x, y⟩
  · have z := (fl_mem n2 hj hjn a b).2.2
    change (⟨fl (fl p.1 p.2) p.2, p.2⟩ : Σ _ : Bip n, Pr n) = p
    rw [z]
  · have z := (fl_mem n2 hD hDn a b).2.2
    change (⟨fl (fl p.1 p.2) p.2, p.2⟩ : Σ _ : Bip n, Pr n) = p
    rw [z]
  · have z := (fl_mem n2 hj hjn a b).2.2
    exact congrArg f z.symm

/-- The complement of a uniform regular graph. -/
theorem EL_compl2 (hj : 2 ≤ j) (hjn : j ≤ n) (f : Bip n → ℝ) :
    EL n (n + 2 - j) (fun K => f Kᶜ) = EL n (j - 2) f := by
  have h := EL_compl' (n := n) (j := j - 1) (by omega) (by omega) f
  rw [show n + 1 - (j - 1) = n + 2 - j by omega, show j - 1 - 1 = j - 2 by omega] at h
  exact h

/-! ## The norm -/

theorem norm_transfer2 (n2 : 2 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n) {G : Bip n} {q : Pr n} (hq : q ∈ hp n)
    (dis : ∀ c s, edg q c s → ¬G c s) (h : NormBound (1 / 2) n (j - 2) G) : NormBound 2 n j (G ⊔ Pg q) := by
  rw [normBound_iff (by omega) (by omega), scale_eq (by omega)] at h
  rw [normBound_iff (by omega) hjn, scale_eq (by omega)]
  intro x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj3r : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hi : ((j - 2 : ℕ) : ℝ) = j - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have ap := (mem_filter.1 hq).2.apart n2
  set S := ∑ u, x u ^ 2 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  set μ := (∑ u, x u) / n with hμ
  have ent : ∀ u s, cen j (G ⊔ Pg q) (u, s) = cen (j - 2) G (u, s) +
      (((if q.1 u = s then 1 else 0) - 1 / n) + ((if q.2 u = s then 1 else 0) - 1 / n)) := by
    intro u s
    have pd : pdens n j = pdens n (j - 2) + 1 / n + 1 / n := by rw [pdens, pdens, hi]; ring
    unfold cen
    rw [pd]
    have o : (G ⊔ Pg q) u s ↔ G u s ∨ edg q u s := Iff.rfl
    simp only [o]
    have one : q.1 u = s → q.2 u ≠ s := fun a b => ap u (a.trans b.symm)
    by_cases h1 : q.1 u = s
    · have g : ¬G u s := dis u s (.inl h1)
      rw [if_pos (show G u s ∨ edg q u s from Or.inr (Or.inl h1)), if_neg g, if_pos h1, if_neg (one h1)]; ring
    by_cases h2 : q.2 u = s
    · have g : ¬G u s := dis u s (.inr h2)
      rw [if_pos (show G u s ∨ edg q u s from Or.inr (Or.inr h2)), if_neg g, if_neg h1, if_pos h2]; ring
    have ne : ¬edg q u s := fun e => e.elim h1 h2
    simp only [ne, or_false, if_neg h1, if_neg h2]
    ring
  have row : ∀ u, ∑ s, cen j (G ⊔ Pg q) (u, s) * x s =
      (∑ s, cen (j - 2) G (u, s) * x s) + ((x (q.1 u) - μ) + (x (q.2 u) - μ)) := by
    intro u
    simp only [ent, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, sum_ite_eq, if_pos (mem_univ _), if_pos (mem_univ _), ← mul_sum, hμ]
    ring
  have b : ∀ σ : Perm (Fin n), ∑ u, (x (σ u) - μ) ^ 2 ≤ S := by
    intro σ
    rw [Equiv.sum_comp σ fun u => (x u - μ) ^ 2]
    have e : ∑ u, (x u - μ) ^ 2 = S - n * μ ^ 2 := by
      have e1 : ∑ u, x u = n * μ := by rw [hμ]; field_simp
      have e2 : ∀ u, (x u - μ) ^ 2 = x u ^ 2 - 2 * μ * x u + μ ^ 2 := fun u => by ring
      simp only [e2]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hS]
      ring
    rw [e]
    have : 0 ≤ (n : ℝ) * μ ^ 2 := by positivity
    linarith
  set J := (j : ℝ) ^ (2 / 3 : ℝ) with hJ
  have J2 : 2 ≤ J := by
    have h1 : (3 : ℝ) ^ (2 / 3 : ℝ) ≤ J := Real.rpow_le_rpow (by norm_num) hj3r (by norm_num)
    have h2 : (2 : ℝ) ≤ (3 : ℝ) ^ (2 / 3 : ℝ) := by
      have c : (2 : ℝ) ^ (3 : ℕ) ≤ ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (2 / 3 : ℝ)), ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _) c
    linarith
  have IJ : ((j - 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ J :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le _ _) (by norm_num)
  have I0 : 0 ≤ ((j - 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have a := (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left IJ (by norm_num : (0 : ℝ) ≤ 1 / 2)) 2) S0)
  rw [sum_congr rfl fun u _ => by rw [row u]]
  have three : ∀ α β γ : ℝ, (α + (β + γ)) ^ 2 ≤ 2 * α ^ 2 + 4 * β ^ 2 + 4 * γ ^ 2 := fun α β γ => by
    nlinarith [sq_nonneg (α - β - γ), sq_nonneg (β - γ)]
  refine (sum_le_sum fun u _ => three _ _ _).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have b1 := b q.1
  have b2 := b q.2
  have J4 : 4 ≤ J ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right J4 S0
  nlinarith

/-! ## The exceptional part of the mean -/

/-- The average over the Hamiltonian pairs of `K`. -/
def PH (K : Bip n) (f : Pr n → ℝ) : ℝ := (∑ q ∈ hpIn K, f q) / HP K

theorem PH_mono {K : Bip n} {f g : Pr n → ℝ} (h : ∀ q ∈ hpIn K, f q ≤ g q) : PH K f ≤ PH K g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem PH_add (K : Bip n) (f g : Pr n → ℝ) : PH K (fun q => f q + g q) = PH K f + PH K g := by
  unfold PH; rw [sum_add_distrib, add_div]

theorem PH_mul (K : Bip n) (c : ℝ) (f : Pr n → ℝ) : PH K (fun q => c * f q) = c * PH K f := by
  unfold PH; rw [← mul_sum, mul_div_assoc]

theorem PH_sum {ι : Type*} (K : Bip n) (s : Finset ι) (f : ι → Pr n → ℝ) :
    PH K (fun q => ∑ i ∈ s, f i q) = ∑ i ∈ s, PH K (f i) := by
  unfold PH; rw [sum_comm, sum_div]

theorem PH_const (K : Bip n) {c : ℝ} (hc : 0 ≤ c) : PH K (fun _ => c) ≤ c := by
  unfold PH
  rw [sum_const, nsmul_eq_mul]
  change (HP K : ℝ) * c / HP K ≤ c
  rcases Nat.eq_zero_or_pos (HP K) with h | h
  · rw [h]; simpa using hc
  · rw [mul_div_cancel_left₀ _ (by exact_mod_cast h.ne')]

theorem PH_nonneg {K : Bip n} {f : Pr n → ℝ} (h : ∀ q, 0 ≤ f q) : 0 ≤ PH K f :=
  div_nonneg (sum_nonneg fun q _ => h q) (Nat.cast_nonneg _)

theorem PH_le_one {K : Bip n} {f : Pr n → ℝ} (h : ∀ q, f q ≤ 1) : PH K f ≤ 1 :=
  (PH_mono fun q _ => h q).trans (PH_const K zero_le_one)

/-- The part of `E HP` carried by the graphs satisfying `Q`. -/
theorem nu_bound (n2 : 2 ≤ n) (hj : 2 ≤ j) (hjn : j ≤ n) (Q : Bip n → Prop) :
    (EL n j (fun G => (HP G : ℝ) * if Q G then 1 else 0) / hbar n j) ^ 2 ≤
      (1 + Emu n (n + 2 - j) (fun G => ((HP G : ℝ) / hbar n (n + 2 - j) - 1) ^ 2)) *
        EL n (n + 2 - j) fun K => PH K fun q => if Q (fl K q) then 1 else 0 := by
  set D := n + 2 - j with hD
  have hD1 : 2 ≤ D := by omega
  have hDn : D ≤ n := by omega
  have cj := LatinSeq.Counting.regs_card_pos (n := n) hjn
  have cD := LatinSeq.Counting.regs_card_pos (n := n) hDn
  have zD : 0 < hbar n D := hbar_pos hD1 hDn
  have zj : 0 < hbar n j := hbar_pos hj hjn
  set r : Bip n → ℝ := fun K => PH K fun q => if Q (fl K q) then 1 else 0 with hr
  have r0 : ∀ K, 0 ≤ r K := fun K => PH_nonneg fun σ => by split_ifs <;> norm_num
  have r1 : ∀ K, r K ≤ 1 := fun K => PH_le_one fun σ => by split_ifs <;> norm_num
  have flip : ∀ f : Bip n → ℝ, ∑ G ∈ regs n j, (HP G : ℝ) * f G = ∑ K ∈ regs n D, (HP K : ℝ) * PH K fun q => f (fl K q) := by
    intro f
    rw [sum_transfer n2 hj hjn]
    refine sum_congr rfl fun K _ => ?_
    unfold PH
    rcases Nat.eq_zero_or_pos (HP K) with h | h
    · have : hpIn K = ∅ := card_eq_zero.1 h
      rw [this, h]; simp
    · rw [mul_div_cancel₀ _ (by exact_mod_cast h.ne')]
  have ratio : EL n j (fun G => (HP G : ℝ) * if Q G then 1 else 0) / hbar n j =
      EL n D fun K => (HP K : ℝ) / hbar n D * r K := by
    have a1 : EL n j (fun G => (HP G : ℝ) * if Q G then 1 else 0) * (regs n j).card =
        ∑ K ∈ regs n D, (HP K : ℝ) * r K := by
      rw [EL_apply, Emu, div_mul_cancel₀ _ cj.ne', flip fun G => if Q G then (1 : ℝ) else 0]
    have a2 : hbar n j * (regs n j).card = hbar n D * (regs n D).card := by
      unfold hbar Emu
      rw [div_mul_cancel₀ _ cj.ne', div_mul_cancel₀ _ cD.ne']
      have h := flip fun _ => 1
      simp only [mul_one] at h
      rw [h]
      have h2 : ∀ K ∈ regs n D, (HP K : ℝ) * PH K (fun _ => (1 : ℝ)) = HP K := by
        intro K _
        unfold PH
        rw [sum_const, nsmul_eq_mul, mul_one]
        change (HP K : ℝ) * ((HP K : ℝ) / HP K) = HP K
        rcases Nat.eq_zero_or_pos (HP K) with z | z
        · rw [z]; simp
        · rw [div_self (by exact_mod_cast z.ne'), mul_one]
      exact sum_congr rfl h2
    have a3 : EL n D (fun K => (HP K : ℝ) / hbar n D * r K) * (hbar n D * (regs n D).card) =
        ∑ K ∈ regs n D, (HP K : ℝ) * r K := by
      rw [EL_apply, Emu, sum_congr rfl fun K _ => div_mul_eq_mul_div _ _ _, ← sum_div]
      field_simp
    rw [div_eq_iff zj.ne']
    refine mul_right_cancel₀ cj.ne' ?_
    rw [a1, mul_assoc, a2, a3]
  rw [ratio]
  have cs : (EL n D fun K => (HP K : ℝ) / hbar n D * r K) ^ 2 ≤
      EL n D (fun K => ((HP K : ℝ) / hbar n D) ^ 2) * EL n D fun K => r K ^ 2 := by
    simp only [EL_apply, Emu]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
  refine cs.trans (mul_le_mul (le_of_eq ?_) (EL_mono fun K _ => ?_) ?_ ?_)
  · have one : EL n D (fun K => (HP K : ℝ) / hbar n D) = 1 := by
      have : (fun K : Bip n => (HP K : ℝ) / hbar n D) = fun K => (hbar n D)⁻¹ * (HP K : ℝ) := by
        ext K; rw [div_eq_inv_mul]
      rw [this, P_mul]
      exact inv_mul_cancel₀ zD.ne'
    have e : (fun K : Bip n => ((HP K : ℝ) / hbar n D) ^ 2) = fun K =>
        ((HP K : ℝ) / hbar n D - 1) ^ 2 + (2 * ((HP K : ℝ) / hbar n D) + -1) := by ext K; ring
    rw [e, P_add _ (fun K => ((HP K : ℝ) / hbar n D - 1) ^ 2), P_add _ (fun K => 2 * ((HP K : ℝ) / hbar n D)),
      P_mul _ _ fun K => (HP K : ℝ) / hbar n D, one, EL_const hDn]
    rw [EL_apply]; ring
  · rw [sq]; exact mul_le_of_le_one_left (r0 K) (r1 K)
  · have := EL_mono (n := n) (j := D) (f := fun _ => 0) (g := fun K => r K ^ 2) fun K _ => sq_nonneg _
    rwa [P_zero] at this
  · have := EL_mono (n := n) (j := D) (f := fun _ => 0) (g := fun K => ((HP K : ℝ) / hbar n D - 1) ^ 2)
      fun K _ => sq_nonneg _
    rw [P_zero, EL_apply] at this
    linarith

end

end HamBip.Conc
