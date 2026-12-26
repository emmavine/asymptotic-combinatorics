module

public import DiscrepancyKN.Main
public import Spectre.Row.Main

/-!
# Bernstein's inequality for a function along a perfect matching of a host graph on `N` vertices

The partners of the vertices of a class `Y` (at most `N / 8` vertices) are revealed one at a time.
-/

@[expose] public section


namespace SpectreKN

open Finset Equiv DiscrepancyKN
open Discrepancy (exp_step cnt)
open Spectre (along)
open Spectre.Row (nF tot)

variable {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G] {A Y : Finset (Fin N)} {d : ℕ}
variable (F : Fin N → Fin N → ℝ)

def zF (A Y : Finset (Fin N)) (σ : Perm (Fin N)) : ℝ := ∑ c ∈ A ∩ Y, F c (σ c)

noncomputable def gF (G : Fin N → Fin N → Prop) [DecidableRel G] (A Y : Finset (Fin N)) : ℝ :=
  av G A (zF F A Y)

theorem zF_congr {σ τ : Perm (Fin N)} (h : ∀ c ∈ A, σ c = τ c) : zF F A Y σ = zF F A Y τ :=
  sum_congr rfl fun c hc => by rw [h c (mem_inter.1 hc).1]

theorem zF_split {c : Fin N} (hc : c ∈ A) (σ : Perm (Fin N)) :
    zF F A Y σ = (if c ∈ Y then F c (σ c) else 0) + zF F (A.erase c) Y σ := by
  unfold zF
  rw [erase_inter]
  by_cases q : c ∈ Y
  · rw [if_pos q, add_sum_erase _ (fun x => F x (σ x)) (mem_inter.2 ⟨hc, q⟩)]
  · rw [if_neg q, zero_add, erase_eq_of_notMem (fun h => q (mem_inter.1 h).2)]

/-- Both directions at a vertex. -/
noncomputable def rho2 (u : Fin N) : ℝ := Spectre.Row.rho F u + Spectre.Row.rho (fun a b => F b a) u

theorem rho2_nonneg (u : Fin N) : 0 ≤ rho2 F u := add_nonneg (Spectre.Row.rho_nonneg _ _) (Spectre.Row.rho_nonneg _ _)

theorem nF_nonneg : 0 ≤ nF F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem tot_nonneg : 0 ≤ tot F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem nF_flip : nF (fun a b => F b a) = nF F := by unfold nF; rw [sum_comm]

theorem sum_rho2 : ∑ u, rho2 F u = 2 * tot F := by
  unfold rho2
  rw [sum_add_distrib, Spectre.Row.sum_rho, Spectre.Row.sum_rho]
  have : tot (fun a b => F b a) = tot F := by unfold tot; rw [sum_comm]
  rw [this]; ring

theorem sum_rho2_sq : ∑ u, rho2 F u ^ 2 ≤ 4 * N * nF F := by
  have a := Spectre.Row.sum_rho_sq F
  have b := Spectre.Row.sum_rho_sq (fun a b => F b a)
  rw [nF_flip] at b
  have c : ∑ u, rho2 F u ^ 2 ≤ ∑ u, (2 * Spectre.Row.rho F u ^ 2 + 2 * Spectre.Row.rho (fun a b => F b a) u ^ 2) :=
    sum_le_sum fun u _ => by
      unfold rho2
      nlinarith [sq_nonneg (Spectre.Row.rho F u - Spectre.Row.rho (fun a b => F b a) u)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at c
  linarith

theorem rho2_le (h1 : ∀ c s, |F c s| ≤ 1) (u : Fin N) : rho2 F u ≤ 2 * N := by
  have a := Spectre.Row.rho_le F h1 u
  have b := Spectre.Row.rho_le (fun a b => F b a) (fun c s => h1 s c) u
  unfold rho2; linarith

/-- The conditional means after removing one more vertex are close. -/
theorem h_diff (D : Graph G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) (hY : Y.card ≤ N) (odd : Odd A.card)
    (size : N + 4 * Nat.clog 2 (N ^ 3) ≤ 2 * A.card) {b b' : Fin N} (hb : b ∈ A) (hb' : b' ∈ A) :
    |gF F G (A.erase b) Y - gF F G (A.erase b') Y| ≤
      4 / N * (rho2 F b + rho2 F b') + 34 * tot F / (N : ℝ) ^ 2 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have lin : ∀ B : Finset (Fin N), gF F G B Y = ∑ c, ∑ s, (if c ∈ Y then F c s else 0) * gv G B {c} {s} := by
    intro B
    have point : ∀ σ : Perm (Fin N), zF F B Y σ = ∑ c, ∑ s, (if c ∈ Y then F c s else 0) * (cnt B {c} {s} σ : ℝ) := by
      intro σ
      have cell : ∀ c s : Fin N, (cnt B {c} {s} σ : ℝ) = if c ∈ B ∧ σ c = s then 1 else 0 := by
        intro c s
        unfold cnt
        by_cases q : c ∈ B ∧ σ c = s
        · have e : (B ∩ {c}).filter (fun x => σ x ∈ ({s} : Finset (Fin N))) = {c} := by
            rw [inter_singleton_of_mem q.1, filter_singleton, if_pos (by rw [mem_singleton]; exact q.2)]
          rw [e, if_pos q]; simp
        · have e : (B ∩ {c}).filter (fun x => σ x ∈ ({s} : Finset (Fin N))) = ∅ := by
            refine filter_eq_empty_iff.2 fun x hx m => q ?_
            obtain ⟨xA, xc⟩ := mem_inter.1 hx
            rw [mem_singleton] at xc m
            subst xc
            exact ⟨xA, m⟩
          rw [e, if_neg q]; simp
      have inner : ∀ c : Fin N, ∑ s, (if c ∈ Y then F c s else 0) * (cnt B {c} {s} σ : ℝ) =
          if c ∈ B ∩ Y then F c (σ c) else 0 := by
        intro c
        simp only [cell, mem_inter, ite_and, mul_ite, mul_one, mul_zero]
        by_cases q : c ∈ B
        · simp only [if_pos q]
          rw [sum_ite_eq univ (σ c), if_pos (mem_univ _)]
        · simp only [if_neg q, sum_const_zero]
      rw [sum_congr rfl fun c _ => inner c, sum_ite_mem, univ_inter]
      rfl
    unfold gF gv av
    rw [sum_congr rfl fun σ _ => point σ, sum_comm, sum_div]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum, mul_div_assoc]
  have each : ∀ c ∈ Y, ∀ s : Fin N, |gv G (A.erase b) {c} {s} - gv G (A.erase b') {c} {s}| ≤
      4 / N * (((if b = s then 1 else 0) + (if b' = s then 1 else 0)) +
        ((if b = c then 1 else 0) + (if b' = c then 1 else 0))) + 34 / (N : ℝ) ^ 2 := by
    intro c _ s
    have r := remove D hN hd (singleton_nonempty c) (singleton_nonempty s)
      (by rw [card_singleton]; omega) (by rw [card_singleton]; omega) odd size hb hb'
    simp only [mem_singleton, card_singleton, Nat.cast_one, mul_one] at r
    refine r.trans (le_of_eq (by ring))
  rw [lin, lin, ← sum_sub_distrib]
  set w : Fin N → Fin N → ℝ := fun c s => 4 / N * (((if b = s then 1 else 0) + (if b' = s then 1 else 0)) +
      ((if b = c then 1 else 0) + (if b' = c then 1 else 0))) + 34 / (N : ℝ) ^ 2 with hw
  have le : ∀ c : Fin N, |(∑ s, (if c ∈ Y then F c s else 0) * gv G (A.erase b) {c} {s}) -
      ∑ s, (if c ∈ Y then F c s else 0) * gv G (A.erase b') {c} {s}| ≤ ∑ s, |F c s| * w c s := by
    intro c
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    rw [← mul_sub, abs_mul]
    by_cases q : c ∈ Y
    · rw [if_pos q]; exact mul_le_mul_of_nonneg_left (each c q s) (abs_nonneg _)
    · rw [if_neg q, abs_zero, zero_mul]
      refine mul_nonneg (abs_nonneg _) ?_
      simp only [hw]; positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => le c).trans (le_of_eq ?_))
  have row : ∀ c : Fin N, ∑ s, |F c s| * w c s =
      4 / N * (|F c b| + |F c b'|) + 4 / N * (((if b = c then 1 else 0) + (if b' = c then 1 else 0)) * ∑ s, |F c s|) +
        34 / (N : ℝ) ^ 2 * ∑ s, |F c s| := by
    intro c
    have e : ∀ s, |F c s| * w c s =
        4 / N * ((if b = s then |F c s| else 0) + (if b' = s then |F c s| else 0)) +
        4 / N * (((if b = c then 1 else 0) + (if b' = c then 1 else 0)) * |F c s|) +
        34 / (N : ℝ) ^ 2 * |F c s| := by
      intro s
      simp only [hw]
      split_ifs <;> ring
    rw [sum_congr rfl fun s _ => e s, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos (mem_univ _), if_pos (mem_univ _), ← mul_sum]
  rw [sum_congr rfl fun c _ => row c, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_add_distrib]
  have pick : ∑ c, ((if b = c then (1 : ℝ) else 0) + (if b' = c then 1 else 0)) * ∑ s, |F c s| =
      (∑ s, |F b s|) + ∑ s, |F b' s| := by
    simp only [add_mul, ite_mul, one_mul, zero_mul]
    rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos (mem_univ _), if_pos (mem_univ _)]
  rw [pick]
  unfold rho2 Spectre.Row.rho tot
  ring

/-- The constant of one step. -/
noncomputable def K3 : ℝ := Real.exp (2 * 60)

/-- The variance spent at the vertex `c`. -/
noncomputable def Vc (c : Fin N) : ℝ := 16 / N * (∑ s, (F c s ^ 2 + F s c ^ 2)) + 41024 * nF F / (N : ℝ) ^ 2

theorem Vc_nonneg (c : Fin N) : 0 ≤ Vc F c := by
  have := nF_nonneg F
  have : 0 ≤ ∑ s, (F c s ^ 2 + F s c ^ 2) := sum_nonneg fun _ _ => by positivity
  unfold Vc; positivity

theorem mgf_av (D : Graph G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) (hlog : 16 * Nat.clog 2 (N ^ 3) ≤ N)
    (hY : 8 * Y.card ≤ N) (h1 : ∀ c s, |F c s| ≤ 1) {lam : ℝ} (hl : |lam| ≤ 1) :
    ∀ (k : ℕ) (A : Finset (Fin N)), (A ∩ Y).card = k → Even A.card → N + 2 * k ≤ A.card + 2 * Y.card →
      av G A (fun σ => Real.exp (lam * (zF F A Y σ - gF F G A Y))) ≤
        Real.exp (K3 * lam ^ 2 * ∑ c ∈ A ∩ Y, Vc F c) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A hk even size
    have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rcases Nat.eq_zero_or_pos k with k0 | kpos
    · have e := card_eq_zero.1 (hk.trans k0)
      have z : ∀ σ : Perm (Fin N), zF F A Y σ = 0 := by
        intro σ; unfold zF; rw [e, sum_empty]
      have g : gF F G A Y = 0 := by
        unfold gF av
        simp [z]
      rw [e, sum_empty, mul_zero, Real.exp_zero]
      unfold av
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_le_sum fun σ _ => ?_
      simp [z, g]
    obtain ⟨c, hc⟩ := card_pos.1 (show 0 < (A ∩ Y).card by omega)
    obtain ⟨cA, cY⟩ := mem_inter.1 hc
    have s3 : N ≤ 3 * A.card := by omega
    have T0 : (0 : ℝ) < (pms G A).card := pms_pos D even hN hd s3
    set T : ℝ := ((pms G A).card : ℝ) with hT
    set M := A.filter (G c) with hM
    set wt : Fin N → ℝ := fun b => (fib G A c b).card / T with hwt
    set h : Fin N → ℝ := fun b => gF F G ((A.erase c).erase b) Y with hh
    set f : Fin N → ℝ := fun b => F c b + (if b ∈ Y then F b c else 0) + h b with hf
    have cpos : 0 < A.card := card_pos.2 ⟨c, cA⟩
    have mem : ∀ b ∈ M, b ∈ A ∧ G c b ∧ c ≠ b := by
      intro b hb
      obtain ⟨bA, g⟩ := mem_filter.1 hb
      exact ⟨bA, g, fun e => D.loop c (e ▸ g)⟩
    have cardE : ∀ b ∈ M, ((A.erase c).erase b).card + 2 = A.card := fun b hb =>
      card_two cA (mem b hb).1 (mem b hb).2.2
    have evenE : ∀ b ∈ M, Even ((A.erase c).erase b).card := by
      intro b hb
      have e := cardE b hb
      obtain ⟨p, hp⟩ := even
      exact ⟨p - 1, by omega⟩
    have cond : ∀ b ∈ M, ∀ F' : Perm (Fin N) → ℝ,
        (∀ σ τ : Perm (Fin N), (∀ x ∈ (A.erase c).erase b, σ x = τ x) → F' σ = F' τ) →
        ∑ σ ∈ fib G A c b, F' σ = (fib G A c b).card * av G ((A.erase c).erase b) F' := by
      intro b hb F' hF
      obtain ⟨bA, g, -⟩ := mem b hb
      have r := sum_remove cA bA g D F' hF
      have e := card_remove cA bA g D
      have e1 := cardE b hb
      have W0 : (0 : ℝ) < (pms G ((A.erase c).erase b)).card :=
        pms_pos D (evenE b hb) hN hd (by omega)
      unfold av
      rw [r, e]
      field_simp
    have split : ∀ (F' : Perm (Fin N) → ℝ) (H : Fin N → Perm (Fin N) → ℝ) (α : Fin N → ℝ),
        (∀ b, ∀ σ τ : Perm (Fin N), (∀ x ∈ (A.erase c).erase b, σ x = τ x) → H b σ = H b τ) →
        (∀ b ∈ M, ∀ σ ∈ fib G A c b, F' σ = α b * H b σ) →
        av G A F' = ∑ b ∈ M, wt b * (α b * av G ((A.erase c).erase b) (H b)) := by
      intro F' H α hH hF
      unfold av
      rw [sum_partner cA F', sum_div]
      refine sum_congr rfl fun b hb => ?_
      rw [sum_congr rfl (hF b hb), ← mul_sum, cond b hb (H b) (hH b)]
      simp only [hwt, hT, av]
      ring
    have wt0 : ∀ b ∈ M, 0 ≤ wt b := fun b _ => div_nonneg (Nat.cast_nonneg _) T0.le
    have wt1 : ∑ b ∈ M, wt b = 1 := by
      have s := sum_partner (G := G) cA (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at s
      simp only [hwt]
      rw [← sum_div, ← s, div_self T0.ne']
    have step_z : ∀ b ∈ M, ∀ σ ∈ fib G A c b,
        zF F A Y σ = F c b + (if b ∈ Y then F b c else 0) + zF F ((A.erase c).erase b) Y σ := by
      intro b hb σ hσ
      obtain ⟨bA, g, cb⟩ := mem b hb
      obtain ⟨hp, e⟩ := mem_filter.1 hσ
      have eb : σ b = c := by rw [← e, invol hp]
      rw [zF_split F cA, zF_split F (mem_erase.2 ⟨cb.symm, bA⟩), if_pos cY, e, eb, add_assoc]
    have mean : gF F G A Y = ∑ b ∈ M, wt b * f b := by
      unfold gF av
      rw [sum_partner cA, sum_div]
      refine sum_congr rfl fun b hb => ?_
      rw [sum_congr rfl (step_z b hb), sum_add_distrib,
        cond b hb (fun σ => zF F ((A.erase c).erase b) Y σ) (fun σ τ q => zF_congr F q), sum_const, nsmul_eq_mul]
      simp only [hwt, hf, hh, hT, gF]
      ring
    have main := split (fun σ => Real.exp (lam * (zF F A Y σ - gF F G A Y)))
      (fun b σ => Real.exp (lam * (zF F ((A.erase c).erase b) Y σ - h b)))
      (fun b => Real.exp (lam * (f b - gF F G A Y)))
      (fun b σ τ q => by simp only [zF_congr F q])
      (fun b hb σ hσ => by
        rw [← Real.exp_add, step_z b hb σ hσ]
        congr 1
        simp only [hf]; ring)
    set R := ∑ x ∈ (A ∩ Y).erase c, Vc F x with hR
    have IH : ∀ b ∈ M, av G ((A.erase c).erase b) (fun σ => Real.exp (lam *
        (zF F ((A.erase c).erase b) Y σ - h b))) ≤ Real.exp (K3 * lam ^ 2 * R) := by
      intro b hb
      set A' := (A.erase c).erase b with hA'
      have inter_eq : A' ∩ Y = ((A ∩ Y).erase c).erase b := by
        rw [hA', erase_inter, erase_inter]
      have lo : ((A ∩ Y).erase c).card - 1 ≤ (A' ∩ Y).card := by rw [inter_eq]; exact pred_card_le_card_erase
      have hi : (A' ∩ Y).card ≤ ((A ∩ Y).erase c).card := by rw [inter_eq]; exact card_erase_le
      rw [card_erase_of_mem hc, hk] at lo hi
      have e1 := cardE b hb
      rw [← hA'] at e1
      refine (ih (A' ∩ Y).card (by omega) A' rfl (evenE b hb) (by omega)).trans (Real.exp_le_exp.2 ?_)
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      rw [hR, inter_eq]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun x _ _ => Vc_nonneg F x
    -- the increment
    set B := A.erase c with hB
    have Bc : B.card + 1 = A.card := by rw [hB, card_erase_of_mem cA]; omega
    have Bodd : Odd B.card := by
      obtain ⟨p, hp⟩ := even
      exact ⟨p - 1, by omega⟩
    have Bcard : (N : ℝ) ≤ 2 * B.card := by
      have : N ≤ 2 * B.card := by omega
      exact_mod_cast this
    have B0 : (0 : ℝ) < B.card := by linarith
    have MB : ∀ b ∈ M, b ∈ B := fun b hb => by
      rw [hB]; exact mem_erase.2 ⟨(mem b hb).2.2.symm, (mem b hb).1⟩
    set x : ℝ := (∑ b ∈ B, h b) / B.card with hx
    set S := tot F with hS
    have S0 : 0 ≤ S := tot_nonneg F
    have dev : ∀ b ∈ B, |h b - x| ≤ 4 / N * rho2 F b + 50 * S / (N : ℝ) ^ 2 := by
      intro b bB
      have each : ∀ b' ∈ B, |h b - h b'| ≤ (4 / N * rho2 F b + 34 * S / (N : ℝ) ^ 2) + 4 / N * rho2 F b' := by
        intro b' bB'
        have r := h_diff F D hN hd (Y := Y) (by omega) Bodd (show N + 4 * Nat.clog 2 (N ^ 3) ≤ 2 * B.card by omega)
          bB bB'
        refine r.trans (le_of_eq ?_)
        rw [← hS]; ring
      have e : h b - x = (∑ b' ∈ B, (h b - h b')) / B.card := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hx]
        have := B0.ne'
        field_simp
      rw [e, abs_div, abs_of_pos B0, div_le_iff₀ B0]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      have sr : ∑ b' ∈ B, rho2 F b' ≤ 2 * S := by
        rw [hS, ← sum_rho2]
        exact sum_le_univ_sum_of_nonneg fun s => rho2_nonneg F s
      have two : 4 / (N : ℝ) * (2 * S) ≤ 16 * S / (N : ℝ) ^ 2 * B.card := by
        have e1 : 4 / (N : ℝ) * (2 * S) = 8 * S / (N : ℝ) ^ 2 * N := by
          have := n0.ne'
          field_simp
          ring
        have e2 : 16 * S / (N : ℝ) ^ 2 * B.card = 8 * S / (N : ℝ) ^ 2 * (2 * B.card) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left Bcard (by positivity)
      have a := mul_le_mul_of_nonneg_left sr (show (0 : ℝ) ≤ 4 / N by positivity)
      have e3 : (4 / (N : ℝ) * rho2 F b + 50 * S / (N : ℝ) ^ 2) * B.card =
          (B.card : ℝ) * (4 / N * rho2 F b + 34 * S / (N : ℝ) ^ 2) + 16 * S / (N : ℝ) ^ 2 * B.card := by ring
      rw [e3]
      linarith
    have diff : ∀ b ∈ M, |f b - x| ≤ |F c b| + |F b c| + 4 / N * rho2 F b + 50 * S / (N : ℝ) ^ 2 := by
      intro b hb
      have e : f b - x = F c b + (if b ∈ Y then F b c else 0) + (h b - x) := by simp only [hf]; ring
      have q : |if b ∈ Y then F b c else 0| ≤ |F b c| := by
        split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
      rw [e]
      have t := abs_add_le (F c b + if b ∈ Y then F b c else 0) (h b - x)
      have t' := abs_add_le (F c b) (if b ∈ Y then F b c else 0)
      have := dev b (MB b hb)
      linarith
    have bd : ∀ b ∈ M, |f b - x| ≤ 60 := by
      intro b hb
      refine (diff b hb).trans ?_
      have a1 : 4 / (N : ℝ) * rho2 F b ≤ 8 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ n0]
        linarith [rho2_le F h1 b]
      have a2 : 50 * S / (N : ℝ) ^ 2 ≤ 50 := by
        rw [div_le_iff₀ (pow_pos n0 2)]
        linarith [Spectre.Row.tot_le F h1]
      linarith [h1 c b, h1 b c]
    have nF0 := nF_nonneg F
    have var : ∑ b ∈ M, wt b * (f b - x) ^ 2 ≤ Vc F c := by
      have point : ∀ b ∈ M, wt b * (f b - x) ^ 2 ≤ 4 / N * (4 * (F c b ^ 2 + F b c ^ 2) +
          64 / (N : ℝ) ^ 2 * rho2 F b ^ 2 + 10000 * S ^ 2 / (N : ℝ) ^ 4) := by
        intro b hb
        obtain ⟨bA, g, -⟩ := mem b hb
        have w4 : wt b ≤ 4 / N := by
          simp only [hwt]
          rw [div_le_iff₀ T0, hT]
          exact card_fib_le D cA bA g hN hd s3
        have sq4 : (f b - x) ^ 2 ≤ 4 * (F c b ^ 2 + F b c ^ 2) + 64 / (N : ℝ) ^ 2 * rho2 F b ^ 2 +
            10000 * S ^ 2 / (N : ℝ) ^ 4 := by
          have q : (f b - x) ^ 2 ≤ (|F c b| + |F b c| + 4 / N * rho2 F b + 50 * S / (N : ℝ) ^ 2) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (diff b hb) 2
          have four : ∀ u v w z : ℝ, (u + v + w + z) ^ 2 ≤ 4 * (u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2) := by
            intro u v w z
            nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w), sq_nonneg (u - z),
              sq_nonneg (v - z), sq_nonneg (w - z)]
          refine q.trans ((four _ _ _ _).trans (le_of_eq ?_))
          rw [sq_abs, sq_abs]; ring
        exact mul_le_mul w4 sq4 (sq_nonneg _) (by positivity)
      refine (sum_le_sum point).trans ?_
      have ext : ∑ b ∈ M, 4 / (N : ℝ) * (4 * (F c b ^ 2 + F b c ^ 2) + 64 / (N : ℝ) ^ 2 * rho2 F b ^ 2 +
            10000 * S ^ 2 / (N : ℝ) ^ 4) ≤
          ∑ b : Fin N, 4 / (N : ℝ) * (4 * (F c b ^ 2 + F b c ^ 2) + 64 / (N : ℝ) ^ 2 * rho2 F b ^ 2 +
            10000 * S ^ 2 / (N : ℝ) ^ 4) :=
        sum_le_univ_sum_of_nonneg fun b => by positivity
      refine ext.trans ?_
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have r2 := mul_le_mul_of_nonneg_left (sum_rho2_sq F) (show (0 : ℝ) ≤ 64 / (N : ℝ) ^ 2 by positivity)
      have s2 : (N : ℝ) * (10000 * S ^ 2 / (N : ℝ) ^ 4) ≤ 10000 * nF F / N := by
        have e : (N : ℝ) * (10000 * S ^ 2 / (N : ℝ) ^ 4) = S ^ 2 * (10000 / (N : ℝ) ^ 3) := by
          have := n0.ne'
          field_simp
        have e' : 10000 * nF F / N = (N : ℝ) ^ 2 * nF F * (10000 / (N : ℝ) ^ 3) := by
          have := n0.ne'
          field_simp
        rw [e, e']
        exact mul_le_mul_of_nonneg_right (Spectre.Row.tot_sq F) (by positivity)
      have e64 : 64 / (N : ℝ) ^ 2 * (4 * N * nF F) = 256 * nF F / N := by
        have := n0.ne'
        field_simp
        ring
      rw [e64] at r2
      have eV : Vc F c = 4 / N * (4 * (∑ s, (F c s ^ 2 + F s c ^ 2)) + 256 * nF F / N + 10000 * nF F / N) := by
        unfold Vc
        have := n0.ne'
        field_simp
        ring
      rw [eV]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl r2) s2) (by positivity)
    have step := exp_step M wt f x lam (gF F G A Y) 60 (Vc F c) wt0 wt1 mean bd hl var
    change _ ≤ Real.exp (K3 * lam ^ 2 * Vc F c) at step
    rw [main]
    have e : K3 * lam ^ 2 * ∑ x ∈ A ∩ Y, Vc F x = K3 * lam ^ 2 * Vc F c + K3 * lam ^ 2 * R := by
      rw [← add_sum_erase (A ∩ Y) _ hc, ← hR]; ring
    rw [e, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right step (Real.exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun b hb => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (IH b hb) (Real.exp_pos _).le) (wt0 b hb)

/-- The vertices of one of nine classes. -/
def part (N p : ℕ) : Finset (Fin N) := univ.filter fun c => c.val % 9 = p

theorem card_part (p : ℕ) : (part N p).card ≤ N / 9 + 1 := by
  have sub : (part N p).image Fin.val ⊆ (range (N / 9 + 1)).image fun k => p + 9 * k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have r := (mem_filter.1 hi).2
    refine mem_image.2 ⟨i.val / 9, mem_range.2 ?_, by rw [← r]; exact Nat.mod_add_div _ _⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  have := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ Fin.val_injective, card_range] at this

theorem sum_parts (g : Fin N → ℝ) : ∑ c, g c = ∑ p : Fin 9, ∑ c ∈ part N p, g c := by
  rw [← sum_fiberwise_of_maps_to (g := fun c : Fin N => (⟨c.val % 9, Nat.mod_lt _ (by norm_num)⟩ : Fin 9))
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun p _ => sum_congr ?_ fun _ _ => rfl
  unfold part
  exact filter_congr fun c _ => Fin.ext_iff

theorem sum_Vc (hN : 0 < N) : ∑ c, Vc F c = 32 * nF F / N + 41024 * nF F / N := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have s : ∑ c, ∑ s, (F c s ^ 2 + F s c ^ 2) = 2 * nF F := by
    simp only [sum_add_distrib]
    have a : ∑ c, ∑ s, F s c ^ 2 = nF F := nF_flip F
    rw [a]; unfold nF; ring
  unfold Vc
  rw [sum_add_distrib, ← mul_sum, s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := n0.ne'
  field_simp
  ring

/-- The mean of a function along a perfect matching of `G`. -/
noncomputable def mu (G : Fin N → Fin N → Prop) [DecidableRel G] (F : Fin N → Fin N → ℝ) : ℝ :=
  av G univ (along F)

noncomputable def C1 : ℝ := K3 * (81 * 41056)

theorem C1_nonneg : 0 ≤ C1 := mul_nonneg (Real.exp_pos _).le (by norm_num)

theorem bernstein (D : Graph G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) (hlog : 16 * Nat.clog 2 (N ^ 3) ≤ N)
    (even : Even N) (h1 : ∀ c s, |F c s| ≤ 1) {lam : ℝ} (hl : |lam| ≤ 1 / 9) :
    av G univ (fun σ => Real.exp (lam * (along F σ - mu G F))) ≤ Real.exp (C1 * lam ^ 2 * nF F / N) := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have cu : (univ : Finset (Fin N)).card = N := by rw [card_univ, Fintype.card_fin]
  have nF0 := nF_nonneg F
  have P0 : (0 : ℝ) < (pms G univ).card := pms_pos D (cu.symm ▸ even) hN hd (by omega)
  set X : Fin 9 → Perm (Fin N) → ℝ := fun p σ => zF F univ (part N p) σ with hX
  set V := C1 * lam ^ 2 * nF F / N with hV
  have av_mono : ∀ f g : Perm (Fin N) → ℝ, (∀ σ, f σ ≤ g σ) → av G univ f ≤ av G univ g := fun f g h =>
    div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) (Nat.cast_nonneg _)
  have av_sum : ∀ f : Fin 9 → Perm (Fin N) → ℝ, av G univ (fun σ => ∑ p, f p σ) = ∑ p, av G univ (f p) := by
    intro f; unfold av; rw [sum_comm, sum_div]
  have av_mul : ∀ (a : ℝ) (f : Perm (Fin N) → ℝ), av G univ (fun σ => a * f σ) = a * av G univ f := by
    intro a f; unfold av; rw [← mul_sum, mul_div_assoc]
  have each : ∀ p : Fin 9, av G univ (fun σ => Real.exp (9 * lam * (X p σ - av G univ (X p)))) ≤ Real.exp V := by
    intro p
    have h9 : |9 * lam| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
    have cp := card_part (N := N) p
    have h := mgf_av (Y := part N p) F D hN hd hlog (by omega) h1 h9 (part N p).card univ (by rw [univ_inter])
      (cu.symm ▸ even) (by rw [cu])
    have g : gF F G univ (part N p) = av G univ (X p) := rfl
    rw [g] at h
    refine h.trans (Real.exp_le_exp.2 ?_)
    rw [univ_inter]
    have le : ∑ c ∈ part N p, Vc F c ≤ 41056 * nF F / N := by
      refine (sum_le_univ_sum_of_nonneg fun c => Vc_nonneg F c).trans (le_of_eq ?_)
      rw [sum_Vc F (by omega)]; ring
    have K0 : 0 ≤ K3 * (9 * lam) ^ 2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left le K0).trans (le_of_eq ?_)
    rw [hV]; unfold C1; ring
  have total : ∀ σ : Perm (Fin N), along F σ = ∑ p : Fin 9, X p σ := by
    intro σ
    unfold along
    rw [sum_parts]
    simp only [hX, zF, univ_inter]
  have mean : mu G F = ∑ p : Fin 9, av G univ (X p) := by
    unfold mu
    rw [← av_sum]
    exact congrArg _ (funext total)
  have point : ∀ σ : Perm (Fin N), Real.exp (lam * (along F σ - mu G F)) ≤
      (9 : ℝ)⁻¹ * ∑ p : Fin 9, Real.exp (9 * lam * (X p σ - av G univ (X p))) := by
    intro σ
    have h := convexOn_exp.map_sum_le (t := (univ : Finset (Fin 9))) (w := fun _ => (9 : ℝ)⁻¹)
      (p := fun p => 9 * lam * (X p σ - av G univ (X p))) (fun _ _ => by norm_num)
      (by rw [sum_const, card_univ, Fintype.card_fin]; norm_num) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    rw [mul_sum]
    refine le_trans (le_of_eq ?_) h
    rw [mean, total σ, ← sum_sub_distrib, mul_sum]
    exact congrArg _ (sum_congr rfl fun p _ => by ring)
  refine (av_mono _ _ point).trans ?_
  rw [av_mul, av_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => each p) (by norm_num)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    show (9 : ℝ)⁻¹ * ((9 : ℕ) : ℝ) = 1 by norm_num, one_mul]

end SpectreKN
