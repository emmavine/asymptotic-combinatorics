module

public import Spectre.Steps
public import Discrepancy.Main

/-!
# Bernstein's inequality for a function along a uniform perfect matching (`Bernstein`)

The columns of a set `Y` are revealed one at a time; the change of the conditional mean is controlled by the removal
lemma of `Discrepancy/Remove.lean`, applied to single cells and summed with the weights `F`.
-/

@[expose] public section


namespace Spectre.Row

open Finset Equiv Discrepancy Intercalates

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] {A B Y : Finset (Fin n)} {d : ℕ}
variable (F : Fin n → Fin n → ℝ)

def zF (A Y : Finset (Fin n)) (σ : Perm (Fin n)) : ℝ := ∑ c ∈ A ∩ Y, F c (σ c)

noncomputable def gF (G : Fin n → Fin n → Prop) [DecidableRel G] (A B Y : Finset (Fin n)) : ℝ :=
  av G A B (zF F A Y)

theorem zF_congr {σ τ : Perm (Fin n)} (h : ∀ c ∈ A, σ c = τ c) : zF F A Y σ = zF F A Y τ :=
  sum_congr rfl fun c hc => by rw [h c (mem_inter.1 hc).1]

theorem zF_insert {c : Fin n} (hc : c ∈ A) (hY : c ∈ Y) (σ : Perm (Fin n)) :
    zF F A Y σ = F c (σ c) + zF F (A.erase c) Y σ := by
  unfold zF
  rw [erase_inter, add_sum_erase _ (fun x => F x (σ x)) (mem_inter.2 ⟨hc, hY⟩)]

/-- The norm, and the two sums used by the removal lemma. -/
noncomputable def nF : ℝ := ∑ c, ∑ s, F c s ^ 2

noncomputable def rho (s : Fin n) : ℝ := ∑ c, |F c s|

noncomputable def tot : ℝ := ∑ c, ∑ s, |F c s|

theorem sum_rho : ∑ s, rho F s = tot F := by unfold rho tot; rw [sum_comm]

theorem rho_le (h1 : ∀ c s, |F c s| ≤ 1) (s : Fin n) : rho F s ≤ n := by
  unfold rho
  refine (sum_le_sum fun c _ => h1 c s).trans (le_of_eq ?_)
  simp

theorem rho_nonneg (s : Fin n) : 0 ≤ rho F s := sum_nonneg fun _ _ => abs_nonneg _

theorem tot_le (h1 : ∀ c s, |F c s| ≤ 1) : tot F ≤ (n : ℝ) ^ 2 := by
  unfold tot
  refine (sum_le_sum fun c _ => sum_le_sum fun s _ => h1 c s).trans (le_of_eq ?_)
  simp [sq]

theorem sum_rho_sq : ∑ s, rho F s ^ 2 ≤ n * nF F := by
  unfold nF
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun c => |F c s|)
  simp only [sq_abs, card_univ, Fintype.card_fin] at h
  exact h

theorem tot_sq : tot F ^ 2 ≤ (n : ℝ) ^ 2 * nF F := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := rho F)
  rw [sum_rho, card_univ, Fintype.card_fin] at h
  have := mul_le_mul_of_nonneg_left (sum_rho_sq F) (show (0 : ℝ) ≤ n from Nat.cast_nonneg _)
  refine h.trans (this.trans (le_of_eq (by ring)))

/-- The conditional means after removing two different symbols are close. -/
theorem h_diff (D : Deg G d) (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) (card : A.card + 1 = B.card)
    (size : n + 3 * Nat.clog 2 (n ^ 3) ≤ 3 * A.card) {b b' : Fin n} (hb : b ∈ B) (hb' : b' ∈ B) :
    |gF F G A (B.erase b) Y - gF F G A (B.erase b') Y| ≤
      4 / n * (rho F b + rho F b') + 34 * tot F / (n : ℝ) ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lin : ∀ B' : Finset (Fin n), gF F G A B' Y = ∑ c, ∑ s, (if c ∈ Y then F c s else 0) * gv G A B' {c} {s} := by
    intro B'
    have point : ∀ σ : Perm (Fin n), zF F A Y σ = ∑ c, ∑ s, (if c ∈ Y then F c s else 0) * (cnt A {c} {s} σ : ℝ) := by
      intro σ
      have cell : ∀ c s : Fin n, (cnt A {c} {s} σ : ℝ) = if c ∈ A ∧ σ c = s then 1 else 0 := by
        intro c s
        unfold cnt
        by_cases q : c ∈ A ∧ σ c = s
        · have e : (A ∩ {c}).filter (fun x => σ x ∈ ({s} : Finset (Fin n))) = {c} := by
            rw [inter_singleton_of_mem q.1, filter_singleton, if_pos (by rw [mem_singleton]; exact q.2)]
          rw [e, if_pos q]; simp
        · have e : (A ∩ {c}).filter (fun x => σ x ∈ ({s} : Finset (Fin n))) = ∅ := by
            refine filter_eq_empty_iff.2 fun x hx m => q ?_
            obtain ⟨xA, xc⟩ := mem_inter.1 hx
            rw [mem_singleton] at xc m
            subst xc
            exact ⟨xA, m⟩
          rw [e, if_neg q]; simp
      have inner : ∀ c : Fin n, ∑ s, (if c ∈ Y then F c s else 0) * (cnt A {c} {s} σ : ℝ) =
          if c ∈ A ∩ Y then F c (σ c) else 0 := by
        intro c
        simp only [cell, mem_inter, ite_and, mul_ite, mul_one, mul_zero]
        by_cases q : c ∈ A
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
  have each : ∀ c s : Fin n, |gv G A (B.erase b) {c} {s} - gv G A (B.erase b') {c} {s}| ≤
      4 / n * ((if b = s then 1 else 0) + (if b' = s then 1 else 0)) + 34 / (n : ℝ) ^ 2 := by
    intro c s
    have r := remove D hn hd (singleton_nonempty c) (singleton_nonempty s) card size hb hb'
    simp only [mem_singleton, card_singleton, Nat.cast_one, mul_one] at r
    refine r.trans (le_of_eq (by ring))
  rw [lin, lin, ← sum_sub_distrib]
  have le : ∀ c : Fin n, |(∑ s, (if c ∈ Y then F c s else 0) * gv G A (B.erase b) {c} {s}) -
      ∑ s, (if c ∈ Y then F c s else 0) * gv G A (B.erase b') {c} {s}| ≤
      ∑ s, |F c s| * (4 / n * ((if b = s then 1 else 0) + (if b' = s then 1 else 0)) + 34 / (n : ℝ) ^ 2) := by
    intro c
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    rw [← mul_sub, abs_mul]
    refine mul_le_mul ?_ (each c s) (abs_nonneg _) (abs_nonneg _)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => le c).trans (le_of_eq ?_))
  have row : ∀ c : Fin n, ∑ s, |F c s| * (4 / n * ((if b = s then 1 else 0) + (if b' = s then 1 else 0)) +
      34 / (n : ℝ) ^ 2) = 4 / n * (|F c b| + |F c b'|) + 34 / (n : ℝ) ^ 2 * ∑ s, |F c s| := by
    intro c
    have e : ∀ s, |F c s| * (4 / n * ((if b = s then (1 : ℝ) else 0) + (if b' = s then 1 else 0)) + 34 / (n : ℝ) ^ 2) =
        4 / n * ((if b = s then |F c s| else 0) + (if b' = s then |F c s| else 0)) + 34 / (n : ℝ) ^ 2 * |F c s| := by
      intro s
      split_ifs <;> ring
    rw [sum_congr rfl fun s _ => e s, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_ite_eq,
      sum_ite_eq, if_pos (mem_univ _), if_pos (mem_univ _)]
  rw [sum_congr rfl fun c _ => row c, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  unfold rho tot
  ring

/-- The constant of one step. -/
noncomputable def K3 : ℝ := Real.exp (2 * 47)

theorem mgf_av (D : Deg G d) (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) (hlog : 12 * Nat.clog 2 (n ^ 3) ≤ n)
    (h1 : ∀ c s, |F c s| ≤ 1) {lam : ℝ} (hl : |lam| ≤ 1) : ∀ (k : ℕ) (A B : Finset (Fin n)), (A ∩ Y).card = k →
      A.card = B.card → n + 2 * k ≤ 2 * A.card →
      av G A B (fun σ => Real.exp (lam * (zF F A Y σ - gF F G A B Y))) ≤
        Real.exp (K3 * lam ^ 2 * ∑ c ∈ A ∩ Y, (12 / n * ∑ s, F c s ^ 2 + 21360 * nF F / (n : ℝ) ^ 2)) := by
  intro k
  induction k with
  | zero =>
    intro A B hk card size
    have e := card_eq_zero.1 hk
    have z : ∀ σ : Perm (Fin n), zF F A Y σ = 0 := by
      intro σ; unfold zF; rw [e, sum_empty]
    have g : gF F G A B Y = 0 := by
      unfold gF av
      simp [z]
    rw [e, sum_empty, mul_zero, Real.exp_zero]
    unfold av
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun σ _ => ?_
    simp [z, g]
  | succ k ih =>
    intro A B hk card size
    have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨c, hc⟩ := card_pos.1 (show 0 < (A ∩ Y).card by omega)
    obtain ⟨cA, cY⟩ := mem_inter.1 hc
    have T0 : (0 : ℝ) < (pms G A B).card := by
      exact_mod_cast card_pos.2 (nonempty_pms D card (by omega))
    set T : ℝ := ((pms G A B).card : ℝ) with hT
    set N := B.filter (G c) with hN
    set wt : Fin n → ℝ := fun b => (fib G A B c b).card / T with hwt
    set h : Fin n → ℝ := fun b => gF F G (A.erase c) (B.erase b) Y with hh
    set f : Fin n → ℝ := fun b => F c b + h b with hf
    have cardE : ∀ b ∈ B, (A.erase c).card = (B.erase b).card := fun b hb => by
      rw [card_erase_of_mem cA, card_erase_of_mem hb, card]
    have cpos : 0 < A.card := card_pos.2 ⟨c, cA⟩
    have cond : ∀ b ∈ N, ∀ F' : Perm (Fin n) → ℝ, (∀ σ τ : Perm (Fin n), (∀ x ∈ A.erase c, σ x = τ x) → F' σ = F' τ) →
        ∑ σ ∈ fib G A B c b, F' σ = (fib G A B c b).card * av G (A.erase c) (B.erase b) F' := by
      intro b hb F' hF
      obtain ⟨bB, g⟩ := mem_filter.1 hb
      have r := sum_erase cA bB card g F' hF
      have e := card_erase_pms (G := G) cA bB card g
      have W0 : (0 : ℝ) < (pms G (A.erase c) (B.erase b)).card := by
        have s : 2 * d < (A.erase c).card := by rw [card_erase_of_mem cA]; omega
        exact_mod_cast card_pos.2 (nonempty_pms D (cardE b bB) s)
      have F0 := factor_pos (B := B) (b := b) bB
      have fb : ((fib G A B c b).card : ℝ) ≠ 0 := by
        intro q; rw [e, q, mul_zero] at W0; exact lt_irrefl _ W0
      unfold av
      rw [r, e]
      field_simp
    have split : ∀ (F' : Perm (Fin n) → ℝ) (H : Fin n → Perm (Fin n) → ℝ) (α : Fin n → ℝ),
        (∀ b, ∀ σ τ : Perm (Fin n), (∀ x ∈ A.erase c, σ x = τ x) → H b σ = H b τ) →
        (∀ b ∈ N, ∀ σ ∈ fib G A B c b, F' σ = α b * H b σ) →
        av G A B F' = ∑ b ∈ N, wt b * (α b * av G (A.erase c) (B.erase b) (H b)) := by
      intro F' H α hH hF
      unfold av
      rw [sum_col cA F', sum_div]
      refine sum_congr rfl fun b hb => ?_
      rw [sum_congr rfl (hF b hb), ← mul_sum, cond b hb (H b) (hH b)]
      simp only [hwt, hT, av]
      ring
    have wt0 : ∀ b ∈ N, 0 ≤ wt b := fun b _ => div_nonneg (Nat.cast_nonneg _) T0.le
    have wt1 : ∑ b ∈ N, wt b = 1 := by
      have s := sum_col (G := G) (B := B) cA (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at s
      simp only [hwt]
      rw [← sum_div, ← s, div_self T0.ne']
    have step_z : ∀ b ∈ N, ∀ σ ∈ fib G A B c b, zF F A Y σ = F c b + zF F (A.erase c) Y σ := by
      intro b _ σ hσ
      rw [zF_insert F cA cY, (mem_filter.1 hσ).2]
    have mean : gF F G A B Y = ∑ b ∈ N, wt b * f b := by
      unfold gF av
      rw [sum_col cA, sum_div]
      refine sum_congr rfl fun b hb => ?_
      rw [sum_congr rfl (step_z b hb), sum_add_distrib,
        cond b hb (fun σ => zF F (A.erase c) Y σ) (fun σ τ q => zF_congr F q), sum_const, nsmul_eq_mul]
      simp only [hwt, hf, hh, hT, gF]
      ring
    have main := split (fun σ => Real.exp (lam * (zF F A Y σ - gF F G A B Y)))
      (fun b σ => Real.exp (lam * (zF F (A.erase c) Y σ - h b)))
      (fun b => Real.exp (lam * (f b - gF F G A B Y)))
      (fun b σ τ q => by simp only [zF_congr F q])
      (fun b hb σ hσ => by
        rw [← Real.exp_add, step_z b hb σ hσ]
        congr 1
        simp only [hf]; ring)
    have inter_eq : A.erase c ∩ Y = (A ∩ Y).erase c := erase_inter _ _ _
    have card_k : (A.erase c ∩ Y).card = k := by
      rw [inter_eq, card_erase_of_mem hc, hk]; rfl
    set M := K3 * lam ^ 2 * ∑ x ∈ A.erase c ∩ Y, (12 / n * ∑ s, F x s ^ 2 + 21360 * nF F / (n : ℝ) ^ 2) with hM
    have IH : ∀ b ∈ N, av G (A.erase c) (B.erase b) (fun σ => Real.exp (lam * (zF F (A.erase c) Y σ - h b))) ≤
        Real.exp M := fun b hb =>
      ih (A.erase c) (B.erase b) card_k (cardE b (mem_filter.1 hb).1) (by rw [card_erase_of_mem cA]; omega)
    -- the increment
    have Bcard : (n : ℝ) ≤ 2 * B.card := by
      have : n ≤ 2 * B.card := by omega
      exact_mod_cast this
    have B0 : (0 : ℝ) < B.card := by linarith
    have Bn : (B.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ B).trans (Fintype.card_fin n).le
    set x : ℝ := (∑ b ∈ B, h b) / B.card with hx
    set S := tot F with hS
    have S0 : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have dev : ∀ b ∈ B, |h b - x| ≤ 4 / n * rho F b + 42 * S / (n : ℝ) ^ 2 := by
      intro b bB
      have each : ∀ b' ∈ B, |h b - h b'| ≤ (4 / n * rho F b + 34 * S / (n : ℝ) ^ 2) + 4 / n * rho F b' := by
        intro b' bB'
        have c1 : (A.erase c).card + 1 = B.card := by rw [card_erase_of_mem cA]; omega
        have s1 : n + 3 * Nat.clog 2 (n ^ 3) ≤ 3 * (A.erase c).card := by rw [card_erase_of_mem cA]; omega
        have r := h_diff F D hn hd (Y := Y) c1 s1 bB bB'
        refine r.trans (le_of_eq ?_)
        rw [← hS]; ring
      have e : h b - x = (∑ b' ∈ B, (h b - h b')) / B.card := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hx]
        have := B0.ne'
        field_simp
      rw [e, abs_div, abs_of_pos B0, div_le_iff₀ B0]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      have sr : ∑ b' ∈ B, rho F b' ≤ S := by
        rw [hS, ← sum_rho]
        exact sum_le_univ_sum_of_nonneg fun s => rho_nonneg F s
      have two : 4 / (n : ℝ) * S ≤ 8 * S / (n : ℝ) ^ 2 * B.card := by
        have e1 : 4 / (n : ℝ) * S = 4 * S / (n : ℝ) ^ 2 * n := by
          have := n0.ne'
          field_simp
        have e2 : 8 * S / (n : ℝ) ^ 2 * B.card = 4 * S / (n : ℝ) ^ 2 * (2 * B.card) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left Bcard (by positivity)
      have a := mul_le_mul_of_nonneg_left sr (show (0 : ℝ) ≤ 4 / n by positivity)
      have e3 : (4 / (n : ℝ) * rho F b + 42 * S / (n : ℝ) ^ 2) * B.card =
          (B.card : ℝ) * (4 / n * rho F b + 34 * S / (n : ℝ) ^ 2) + 8 * S / (n : ℝ) ^ 2 * B.card := by ring
      rw [e3]
      linarith
    have NB : ∀ b ∈ N, b ∈ B := fun b hb => (mem_filter.1 hb).1
    have diff : ∀ b ∈ N, |f b - x| ≤ |F c b| + (4 / n * rho F b + 42 * S / (n : ℝ) ^ 2) := by
      intro b hb
      have e : f b - x = F c b + (h b - x) := by simp only [hf]; ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (dev b (NB b hb)))
    have bd : ∀ b ∈ N, |f b - x| ≤ 47 := by
      intro b hb
      refine (diff b hb).trans ?_
      have a1 : 4 / (n : ℝ) * rho F b ≤ 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ n0]
        linarith [rho_le F h1 b]
      have a2 : 42 * S / (n : ℝ) ^ 2 ≤ 42 := by
        rw [div_le_iff₀ (pow_pos n0 2)]
        linarith [tot_le F h1]
      linarith [h1 c b]
    set V : ℝ := 12 / n * ∑ s, F c s ^ 2 + 21360 * nF F / (n : ℝ) ^ 2 with hV
    have nF0 : 0 ≤ nF F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have var : ∑ b ∈ N, wt b * (f b - x) ^ 2 ≤ V := by
      have point : ∀ b ∈ N, wt b * (f b - x) ^ 2 ≤
          4 / n * (3 * F c b ^ 2 + 48 / (n : ℝ) ^ 2 * rho F b ^ 2 + 5292 * S ^ 2 / (n : ℝ) ^ 4) := by
        intro b hb
        obtain ⟨bB, g⟩ := mem_filter.1 hb
        have w4 : wt b ≤ 4 / n := by
          simp only [hwt]
          rw [div_le_iff₀ T0, hT]
          exact card_fib_le D cA bB g (by omega) hd (by omega)
        have sq3 : (f b - x) ^ 2 ≤ 3 * F c b ^ 2 + 48 / (n : ℝ) ^ 2 * rho F b ^ 2 + 5292 * S ^ 2 / (n : ℝ) ^ 4 := by
          have q : (f b - x) ^ 2 ≤ (|F c b| + 4 / n * rho F b + 42 * S / (n : ℝ) ^ 2) ^ 2 := by
            rw [← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            rw [add_assoc]; exact diff b hb
          have three : ∀ u v w : ℝ, (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
            intro u v w
            nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w)]
          refine q.trans ((three _ _ _).trans (le_of_eq ?_))
          rw [sq_abs]; ring
        exact mul_le_mul w4 sq3 (sq_nonneg _) (by positivity)
      refine (sum_le_sum point).trans ?_
      have ext : ∑ b ∈ N, 4 / (n : ℝ) * (3 * F c b ^ 2 + 48 / (n : ℝ) ^ 2 * rho F b ^ 2 + 5292 * S ^ 2 / (n : ℝ) ^ 4) ≤
          ∑ b : Fin n, 4 / (n : ℝ) * (3 * F c b ^ 2 + 48 / (n : ℝ) ^ 2 * rho F b ^ 2 + 5292 * S ^ 2 / (n : ℝ) ^ 4) :=
        sum_le_univ_sum_of_nonneg fun b => by positivity
      refine ext.trans ?_
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have r2 := mul_le_mul_of_nonneg_left (sum_rho_sq F) (show (0 : ℝ) ≤ 48 / (n : ℝ) ^ 2 by positivity)
      have s2 : (n : ℝ) * (5292 * S ^ 2 / (n : ℝ) ^ 4) ≤ 5292 * nF F / n := by
        have e : (n : ℝ) * (5292 * S ^ 2 / (n : ℝ) ^ 4) = S ^ 2 * (5292 / (n : ℝ) ^ 3) := by
          have := n0.ne'
          field_simp
        have e' : 5292 * nF F / n = (n : ℝ) ^ 2 * nF F * (5292 / (n : ℝ) ^ 3) := by
          have := n0.ne'
          field_simp
        rw [e, e']
        exact mul_le_mul_of_nonneg_right (tot_sq F) (by positivity)
      have e48 : 48 / (n : ℝ) ^ 2 * (n * nF F) = 48 * nF F / n := by
        have := n0.ne'
        field_simp
      rw [e48] at r2
      have eV : V = 4 / n * (3 * (∑ s, F c s ^ 2) + 48 * nF F / n + 5292 * nF F / n) := by
        rw [hV]
        have := n0.ne'
        field_simp
        ring
      rw [eV]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl r2) s2) (by positivity)
    have step := exp_step N wt f x lam (gF F G A B Y) 47 V wt0 wt1 mean bd hl var
    change _ ≤ Real.exp (K3 * lam ^ 2 * V) at step
    rw [main]
    have e : K3 * lam ^ 2 * ∑ x ∈ A ∩ Y, (12 / n * ∑ s, F x s ^ 2 + 21360 * nF F / (n : ℝ) ^ 2) =
        K3 * lam ^ 2 * V + M := by
      rw [← add_sum_erase (A ∩ Y) _ hc, hM, inter_eq, hV]; ring
    rw [e, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right step (Real.exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun b hb => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (IH b hb) (Real.exp_pos _).le) (wt0 b hb)

/-- The columns of one of three classes. -/
def part (n p : ℕ) : Finset (Fin n) := univ.filter fun c => c.val % 3 = p

theorem card_part (p : ℕ) : (part n p).card ≤ n / 3 + 1 := by
  have sub : (part n p).image Fin.val ⊆ (range (n / 3 + 1)).image fun k => p + 3 * k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have r := (mem_filter.1 hi).2
    refine mem_image.2 ⟨i.val / 3, mem_range.2 ?_, by rw [← r]; exact Nat.mod_add_div _ _⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  have := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ Fin.val_injective, card_range] at this

theorem sum_parts (g : Fin n → ℝ) : ∑ c, g c = ∑ p : Fin 3, ∑ c ∈ part n p, g c := by
  rw [← sum_fiberwise_of_maps_to (g := fun c : Fin n => (⟨c.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3))
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun p _ => sum_congr ?_ fun _ _ => rfl
  unfold part
  exact filter_congr fun c _ => Fin.ext_iff

theorem bernstein : Bernstein := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 Discrepancy.eventually_log
  refine ⟨1 / 3, by norm_num, 3 * (K3 * (9 * (12 + 21360))), by unfold K3; positivity, max n₀ 1000,
    fun n hn G _ t host ht F h1 lam hl => ?_⟩
  have n1 : 1000 ≤ n := le_trans (le_max_right _ _) hn
  have hlog := hn₀ n (le_trans (le_max_left _ _) hn)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have D : Deg G t := ⟨fun c => le_of_eq (host.col c), fun s => le_of_eq (host.sym s)⟩
  have e : ∀ F' : Perm (Fin n) → ℝ, Intercalates.ex G F' = av G univ univ F' := by
    intro F'
    have p : pms G univ univ = Intercalates.matchings G := by
      ext σ; simp [mem_pms, Intercalates.matchings]
    unfold av Intercalates.ex
    rw [p]
  have nF0 : 0 ≤ nF F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  set X : Fin 3 → Perm (Fin n) → ℝ := fun p σ => zF F univ (part n p) σ with hX
  set V := K3 * (9 * (12 + 21360)) * lam ^ 2 * nF F / n with hV
  have each : ∀ p : Fin 3, ex G (fun σ => Real.exp (3 * lam * (X p σ - ex G (X p)))) ≤ Real.exp V := by
    intro p
    have h3 : |3 * lam| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have cp := card_part (n := n) p
    have h := mgf_av (Y := part n p) F D n1 ht hlog h1 h3 (part n p).card univ univ (by rw [univ_inter]) rfl
      (by rw [card_univ, Fintype.card_fin]; omega)
    have g : gF F G univ univ (part n p) = ex G (X p) := by rw [e]; rfl
    rw [g] at h
    rw [e]
    refine h.trans (Real.exp_le_exp.2 ?_)
    rw [univ_inter]
    have le : ∑ c ∈ part n p, (12 / n * ∑ s, F c s ^ 2 + 21360 * nF F / (n : ℝ) ^ 2) ≤ (12 + 21360) * nF F / n := by
      refine (sum_le_univ_sum_of_nonneg fun c => ?_).trans (le_of_eq ?_)
      · have : 0 ≤ ∑ s, F c s ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        positivity
      · rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold nF
        have := n0.ne'
        field_simp
    have K0 : 0 ≤ K3 * (3 * lam) ^ 2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left le K0).trans (le_of_eq ?_)
    rw [hV]; ring
  have total : ∀ σ : Perm (Fin n), along F σ = ∑ p : Fin 3, X p σ := by
    intro σ
    unfold along
    rw [sum_parts]
    simp only [hX, zF, univ_inter]
  have mean : ex G (along F) = ∑ p : Fin 3, ex G (X p) := by
    rw [← ex_sum]; exact ex_congr fun σ _ => total σ
  have point : ∀ σ : Perm (Fin n), Real.exp (lam * (along F σ - ex G (along F))) ≤
      (3 : ℝ)⁻¹ * ∑ p : Fin 3, Real.exp (3 * lam * (X p σ - ex G (X p))) := by
    intro σ
    have h := convexOn_exp.map_sum_le (t := (univ : Finset (Fin 3))) (w := fun _ => (3 : ℝ)⁻¹)
      (p := fun p => 3 * lam * (X p σ - ex G (X p))) (fun _ _ => by norm_num)
      (by rw [sum_const, card_univ, Fintype.card_fin]; norm_num) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    rw [mul_sum]
    refine le_trans (le_of_eq ?_) h
    rw [mean, total σ, ← sum_sub_distrib, mul_sum]
    exact congrArg _ (sum_congr rfl fun p _ => by ring)
  refine (ex_mono fun σ _ => point σ).trans ?_
  rw [ex_const_mul, ex_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => each p) (by norm_num)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    show (3 : ℝ)⁻¹ * ((3 : ℕ) : ℝ) = 1 by norm_num, one_mul]
  refine Real.exp_le_exp.2 ?_
  change V ≤ 3 * (K3 * (9 * (12 + 21360))) * lam ^ 2 * nF F / n
  rw [hV]
  have p : 0 ≤ K3 * (9 * (12 + 21360)) * lam ^ 2 * nF F / n :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by norm_num)) (sq_nonneg _)) nF0) n0.le
  have e3 : 3 * (K3 * (9 * (12 + 21360))) * lam ^ 2 * nF F / n =
      3 * (K3 * (9 * (12 + 21360)) * lam ^ 2 * nF F / n) := by ring
  rw [e3]
  linarith

end Spectre.Row
