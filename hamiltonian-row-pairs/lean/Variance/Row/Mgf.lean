module

public import Variance.Row.Remove

@[expose] public section

/-!
# Lemma 3: a Lipschitz function of at most `n / 2` columns of a random matching is subgaussian
-/

namespace Variance.Row

open Finset Equiv Discrepancy

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] {d : ℕ}

theorem exp_le_add_exp_sq (t : ℝ) : Real.exp t ≤ t + Real.exp (t ^ 2) := by
  have h2 := Real.add_one_le_exp (t ^ 2)
  rcases le_or_gt |t| 1 with h | h
  · have := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
    linarith
  rcases lt_abs.1 h with p | p
  · have : Real.exp t ≤ Real.exp (t ^ 2) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  · have a : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith

/-- Hoeffding's lemma for a finite law, with a poor constant. -/
theorem hoeffding {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (lam μ M : ℝ) (w0 : ∀ i ∈ s, 0 ≤ w i)
    (w1 : ∑ i ∈ s, w i = 1) (hμ : μ = ∑ i ∈ s, w i * f i) (bd : ∀ i ∈ s, ∀ j ∈ s, |f i - f j| ≤ M) :
    ∑ i ∈ s, w i * Real.exp (lam * (f i - μ)) ≤ Real.exp (lam ^ 2 * M ^ 2) := by
  have mean : ∑ i ∈ s, w i * (lam * (f i - μ)) = 0 := by
    have e : ∀ i ∈ s, w i * (lam * (f i - μ)) = lam * (w i * f i) - lam * μ * w i := fun i _ => by ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum, w1, ← hμ]; ring
  have near : ∀ i ∈ s, |f i - μ| ≤ M := by
    intro i hi
    have e : f i - μ = ∑ j ∈ s, w j * (f i - f j) := by
      simp only [mul_sub]
      rw [sum_sub_distrib, ← hμ, ← sum_mul, w1, one_mul]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ s, |w j * (f i - f j)| ≤ ∑ j ∈ s, w j * M := sum_le_sum fun j hj => by
          rw [abs_mul, abs_of_nonneg (w0 j hj)]
          exact mul_le_mul_of_nonneg_left (bd i hi j hj) (w0 j hj)
      _ = M := by rw [← sum_mul, w1, one_mul]
  have point : ∀ i ∈ s, w i * Real.exp (lam * (f i - μ)) ≤
      w i * (lam * (f i - μ)) + w i * Real.exp (lam ^ 2 * M ^ 2) := by
    intro i hi
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((exp_le_add_exp_sq _).trans ?_) (w0 i hi)
    have : (lam * (f i - μ)) ^ 2 ≤ lam ^ 2 * M ^ 2 := by
      rw [mul_pow, ← sq_abs (f i - μ)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (near i hi) 2) (sq_nonneg _)
    have := Real.exp_le_exp.2 this
    linarith
  refine (sum_le_sum point).trans (le_of_eq ?_)
  rw [sum_add_distrib, mean, ← sum_mul, w1, zero_add, one_mul]

theorem mgf_av (D : Deg G d) (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) {L : ℝ} (L0 : 0 ≤ L) (lam : ℝ) :
    ∀ (k : ℕ) (E A B : Finset (Fin n)) (φ : Perm (Fin n) → ℝ), E.card = k → E ⊆ A → A.card = B.card →
      n + 2 * k ≤ 2 * A.card → Lip E L φ →
      av G A B (fun σ => Real.exp (lam * (φ σ - av G A B φ))) ≤ Real.exp (k * (lam ^ 2 * (10 * L) ^ 2)) := by
  intro k
  induction k with
  | zero =>
    intro E A B φ hk _ card size h
    have T0 : (0 : ℝ) < (pms G A B).card := by
      exact_mod_cast card_pos.2 (nonempty_pms D card (by omega))
    have z : ∀ σ : Perm (Fin n), φ σ = φ 1 := fun σ =>
      h.congr fun c hc => by rw [card_eq_zero.1 hk] at hc; exact absurd hc (notMem_empty c)
    have cst : ∀ x : ℝ, av G A B (fun _ => x) = x := fun x => by
      unfold av; rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ T0.ne']
    have m : av G A B φ = φ 1 := by rw [show φ = fun _ => φ 1 from funext z]; exact cst _
    rw [m]
    simp only [z, sub_self, mul_zero, Real.exp_zero, Nat.cast_zero, zero_mul]
    exact (cst 1).le
  | succ k ih =>
    intro E A B φ hk EA card size h
    obtain ⟨c, hc⟩ := card_pos.1 (show 0 < E.card by omega)
    have cA := EA hc
    have T0 : (0 : ℝ) < (pms G A B).card := by
      exact_mod_cast card_pos.2 (nonempty_pms D card (by omega))
    set T : ℝ := ((pms G A B).card : ℝ) with hT
    set N := B.filter (G c) with hN
    have cardE : ∀ b ∈ B, (A.erase c).card = (B.erase b).card := fun b hb => by
      rw [card_erase_of_mem cA, card_erase_of_mem hb, card]
    have cAe : (A.erase c).card + 1 = A.card := by
      rw [card_erase_of_mem cA]; have := card_pos.2 ⟨c, cA⟩; omega
    have fne : ∀ b ∈ N, (fib G A B c b).Nonempty := by
      intro b hb
      obtain ⟨bB, g⟩ := mem_filter.1 hb
      have e := card_erase_pms (G := G) cA bB card g
      have W0 : (0 : ℝ) < (pms G (A.erase c) (B.erase b)).card := by
        exact_mod_cast card_pos.2 (nonempty_pms D (cardE b bB) (by omega))
      rw [← card_pos]
      by_contra q
      rw [show (fib G A B c b).card = 0 by omega, Nat.cast_zero, mul_zero] at e
      exact absurd e W0.ne'
    -- the restriction of `φ` to the matchings which contain `cb`, extended
    set ψ : Fin n → Perm (Fin n) → ℝ := fun b =>
      if q : (fib G A B c b).Nonempty then infc (fib G A B c b) q (E.erase c) L φ else 0 with hψ
    have ψL : ∀ b, Lip (E.erase c) L (ψ b) := by
      intro b
      simp only [hψ]
      split_ifs with q
      · exact infc_lip _ q _ L0 _
      · intro σ τ
        rw [Pi.zero_apply, Pi.zero_apply, sub_self, abs_zero]; positivity
    have ψe : ∀ b, ∀ σ ∈ fib G A B c b, ψ b σ = φ σ := by
      intro b σ hσ
      simp only [hψ]
      rw [dif_pos ⟨σ, hσ⟩]
      refine infc_eq _ (fun σ hσ τ hτ => ?_) hσ
      have e : dE (E.erase c) σ τ = dE E σ τ := by
        unfold dE
        congr 1
        ext x
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨_, a⟩, b⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩
          exact ⟨⟨fun e => b (by rw [e, (mem_filter.1 hσ).2, (mem_filter.1 hτ).2]), a⟩, b⟩
      have := (abs_le.1 (h σ τ)).2
      rw [e]; linarith
    set wt : Fin n → ℝ := fun b => (fib G A B c b).card / T with hwt
    set f : Fin n → ℝ := fun b => av G (A.erase c) (B.erase b) (ψ b) with hf
    -- the conditional mean over the matchings containing `cb`
    have cond : ∀ b ∈ N, ∀ F : Perm (Fin n) → ℝ, (∀ σ τ : Perm (Fin n), (∀ x ∈ A.erase c, σ x = τ x) → F σ = F τ) →
        ∑ σ ∈ fib G A B c b, F σ = (fib G A B c b).card * av G (A.erase c) (B.erase b) F := by
      intro b hb F hF
      obtain ⟨bB, g⟩ := mem_filter.1 hb
      have r := sum_erase cA bB card g F hF
      have e := card_erase_pms (G := G) cA bB card g
      have F0 := factor_pos (B := B) (b := b) bB
      have m := card_mul_av (G := G) (A := A.erase c) (B := B.erase b) F
      rw [r, e, mul_assoc] at m
      exact (mul_left_cancel₀ F0.ne' m).symm
    have dep : ∀ b, ∀ σ τ : Perm (Fin n), (∀ x ∈ A.erase c, σ x = τ x) → ψ b σ = ψ b τ := fun b σ τ q =>
      (ψL b).congr fun x hx => q x (erase_subset_erase c EA hx)
    have fib_mean : ∀ b ∈ N, ∑ σ ∈ fib G A B c b, φ σ = (fib G A B c b).card * f b := fun b hb => by
      rw [← cond b hb (ψ b) (dep b)]
      exact sum_congr rfl fun σ hσ => (ψe b σ hσ).symm
    have wt0 : ∀ b ∈ N, 0 ≤ wt b := fun b _ => div_nonneg (Nat.cast_nonneg _) T0.le
    have wt1 : ∑ b ∈ N, wt b = 1 := by
      have s := sum_col (G := G) (B := B) cA (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at s
      simp only [hwt]
      rw [← sum_div, ← s, div_self T0.ne']
    set μ := av G A B φ with hμ
    have mean : μ = ∑ b ∈ N, wt b * f b := by
      rw [hμ]
      unfold av
      rw [sum_col cA, sum_div]
      refine sum_congr rfl fun b hb => ?_
      rw [fib_mean b hb]
      simp only [hwt, hT]
      ring
    have main : av G A B (fun σ => Real.exp (lam * (φ σ - μ))) = ∑ b ∈ N, wt b * (Real.exp (lam * (f b - μ)) *
        av G (A.erase c) (B.erase b) (fun σ => Real.exp (lam * (ψ b σ - f b)))) := by
      unfold av
      rw [sum_col cA, sum_div]
      refine sum_congr rfl fun b hb => ?_
      have r := cond b hb (fun σ => Real.exp (lam * (ψ b σ - f b))) (fun σ τ q => by simp only [dep b σ τ q])
      have s : ∑ σ ∈ fib G A B c b, Real.exp (lam * (φ σ - μ)) =
          Real.exp (lam * (f b - μ)) * ∑ σ ∈ fib G A B c b, Real.exp (lam * (ψ b σ - f b)) := by
        rw [mul_sum]
        refine sum_congr rfl fun σ hσ => ?_
        rw [← Real.exp_add, ψe b σ hσ]
        congr 1; ring
      rw [s, r]
      simp only [hwt, hT, av]
      ring
    have IH : ∀ b ∈ N, av G (A.erase c) (B.erase b) (fun σ => Real.exp (lam * (ψ b σ - f b))) ≤
        Real.exp (k * (lam ^ 2 * (10 * L) ^ 2)) := fun b hb =>
      ih (E.erase c) (A.erase c) (B.erase b) (ψ b) (by rw [card_erase_of_mem hc, hk]; rfl) (erase_subset_erase c EA)
        (cardE b (mem_filter.1 hb).1) (by omega) (ψL b)
    -- the increment
    have hu := h.mono L0 (subset_univ E)
    have near : ∀ b ∈ N, |f b - av G (A.erase c) (B.erase b) φ| ≤ 2 * L := by
      intro b hb
      obtain ⟨bB, g⟩ := mem_filter.1 hb
      have f0 : (0 : ℝ) < (fib G A B c b).card := by exact_mod_cast card_pos.2 (fne b hb)
      have r := fib_near (G := G) hu L0 cA bB card g
      rw [fib_mean b hb, ← mul_sub, abs_mul, abs_of_pos f0, mul_comm] at r
      exact le_of_mul_le_mul_right r f0
    have bd : ∀ b ∈ N, ∀ b' ∈ N, |f b - f b'| ≤ 10 * L := by
      intro b hb b' hb'
      have r := abs_le.1 (remove_lip D hn hd hu L0 (A := A.erase c) (B := B) (by omega) (by omega)
        (mem_filter.1 hb).1 (mem_filter.1 hb').1)
      have a1 := abs_le.1 (near b hb)
      have a2 := abs_le.1 (near b' hb')
      rw [abs_le]
      constructor <;> linarith [r.1, r.2, a1.1, a1.2, a2.1, a2.2]
    have step := hoeffding N wt f lam μ (10 * L) wt0 wt1 mean bd
    rw [main]
    have e : ((k + 1 : ℕ) : ℝ) * (lam ^ 2 * (10 * L) ^ 2) =
        lam ^ 2 * (10 * L) ^ 2 + k * (lam ^ 2 * (10 * L) ^ 2) := by push_cast; ring
    rw [e, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right step (Real.exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun b hb => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (IH b hb) (Real.exp_pos _).le) (wt0 b hb)

theorem ex_eq_av (F : Perm (Fin n) → ℝ) : Intercalates.ex G F = av G univ univ F := by
  have p : pms G univ univ = Intercalates.matchings G := by
    ext σ; simp [mem_pms, Intercalates.matchings]
  unfold av Intercalates.ex
  rw [p]

/-- **Lemma 3.** -/
theorem rowMgf : RowMgf := by
  refine ⟨100, 1000, fun n hn G _ t host ht D hD φ L L0 h lam => ?_⟩
  have dg : Deg G t := ⟨fun c => le_of_eq (host.col c), fun s => le_of_eq (host.sym s)⟩
  rw [ex_eq_av, ex_eq_av]
  refine (mgf_av dg hn ht L0 lam D.card D univ univ φ rfl (subset_univ D) rfl
    (by rw [card_univ, Fintype.card_fin]; omega) h).trans (Real.exp_le_exp.2 ?_)
  have c : (D.card : ℝ) ≤ n := by exact_mod_cast (show D.card ≤ n by omega)
  have : (D.card : ℝ) * (lam ^ 2 * (10 * L) ^ 2) ≤ n * (lam ^ 2 * (10 * L) ^ 2) :=
    mul_le_mul_of_nonneg_right c (by positivity)
  refine this.trans (le_of_eq ?_)
  ring

end Variance.Row
