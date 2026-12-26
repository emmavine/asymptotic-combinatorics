module

public import Variance.Row.Dist

@[expose] public section

/-!
# Lemma 2 in dual form: removing a vertex, for Lipschitz functions

`|A| + 1 = |B|` and `w, w'` two symbols of `B`: the mean of a Lipschitz function of the matching between `A` and
`B - w` hardly depends on `w`. The distance on all the columns is invariant under `σ ↦ σ⁻¹`, so that one statement is
enough for the two sides.
-/

namespace Variance.Row

open Finset Equiv Discrepancy

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] {A B : Finset (Fin n)} {a b : Fin n} {d : ℕ}
  {φ : Perm (Fin n) → ℝ} {L : ℝ}

/-- `Discrepancy.sum_erase` for a function which may depend on all the columns. -/
theorem sum_fib (ha : a ∈ A) (hb : b ∈ B) (card : A.card = B.card) (g : G a b) (f : Perm (Fin n) → ℝ) :
    ∑ σ ∈ pms G (A.erase a) (B.erase b), f (swap (σ a) b * σ) =
      ((univ \ B.erase b).card : ℝ) * ∑ σ ∈ fib G A B a b, f σ := by
  have cardE : (A.erase a).card = (B.erase b).card := by
    rw [card_erase_of_mem ha, card_erase_of_mem hb, card]
  have out : ∀ σ ∈ pms G (A.erase a) (B.erase b), σ a ∉ B.erase b := by
    intro σ hσ h
    have := symm_mem hσ h
    rw [symm_apply_apply] at this
    exact (mem_erase.1 this).1 rfl
  have bn : b ∉ B.erase b := fun h => (mem_erase.1 h).1 rfl
  have fwd : ∀ σ ∈ pms G (A.erase a) (B.erase b), ∀ c ∈ A.erase a, (swap (σ a) b * σ) c = σ c := by
    intro σ hσ c hc
    have m := apply_mem hσ hc
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => out σ hσ (by rw [e] at m; exact m))
      (fun e => bn (by rw [e] at m; exact m))]
  have bwd : ∀ σ ∈ fib G A B a b, ∀ s ∉ B.erase b, ∀ c ∈ A.erase a, (swap s b * σ) c = σ c := by
    intro σ hσ s hs c hc
    obtain ⟨hσ, hab⟩ := mem_filter.1 hσ
    have m : σ c ∈ B.erase b := mem_erase.2 ⟨fun e => (mem_erase.1 hc).1 (σ.injective (e.trans hab.symm)),
      apply_mem hσ (mem_erase.1 hc).2⟩
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => hs (by rw [e] at m; exact m))
      (fun e => bn (by rw [e] at m; exact m))]
  have key : ∑ σ ∈ pms G (A.erase a) (B.erase b), f (swap (σ a) b * σ) =
      ∑ p ∈ (univ \ B.erase b) ×ˢ fib G A B a b, f p.2 := by
    refine sum_bij' (fun σ _ => (σ a, swap (σ a) b * σ)) (fun p _ => swap p.1 b * p.2) (fun σ hσ => ?_)
      (fun p hp => ?_) (fun σ _ => ?_) (fun p hp => ?_) (fun σ hσ => rfl)
    · refine mem_product.2 ⟨mem_sdiff.2 ⟨mem_univ _, out σ hσ⟩, mem_filter.2 ⟨?_, ?_⟩⟩
      · refine pms_of (fun c hc => ?_) card (fun c hc => ?_)
        · by_cases ca : c = a
          · rw [ca, Perm.mul_apply, swap_apply_left]; exact hb
          · have m := mem_erase.2 ⟨ca, hc⟩
            rw [fwd σ hσ c m]; exact (mem_erase.1 (apply_mem hσ m)).2
        · by_cases ca : c = a
          · rw [ca, Perm.mul_apply, swap_apply_left]; exact g
          · have m := mem_erase.2 ⟨ca, hc⟩
            rw [fwd σ hσ c m]; exact (mem_pms.1 hσ).2 c m
      · rw [Perm.mul_apply, swap_apply_left]
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      have hs := (mem_sdiff.1 h1).2
      obtain ⟨h3, hab⟩ := mem_filter.1 h2
      refine pms_of (fun c hc => ?_) cardE (fun c hc => ?_)
      · rw [bwd p.2 h2 p.1 hs c hc]
        exact mem_erase.2 ⟨fun e => (mem_erase.1 hc).1 (p.2.injective (e.trans hab.symm)),
          apply_mem h3 (mem_erase.1 hc).2⟩
      · rw [bwd p.2 h2 p.1 hs c hc]; exact (mem_pms.1 h3).2 c (mem_erase.1 hc).2
    · ext c; simp
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      have hab := (mem_filter.1 h2).2
      have e : (swap p.1 b * p.2) a = p.1 := by rw [Perm.mul_apply, hab, swap_apply_right]
      refine Prod.ext e ?_
      change swap ((swap p.1 b * p.2) a) b * (swap p.1 b * p.2) = p.2
      rw [e, swap_mul_self_mul]
  rw [key, sum_product]
  dsimp only
  rw [sum_const, nsmul_eq_mul]

theorem card_mul_av (f : Perm (Fin n) → ℝ) : ((pms G A B).card : ℝ) * av G A B f = ∑ σ ∈ pms G A B, f σ := by
  unfold av
  rcases Nat.eq_zero_or_pos (pms G A B).card with z | z
  · rw [card_eq_zero.1 z]; simp
  · rw [mul_div_cancel₀ _ (by exact_mod_cast z.ne')]

/-- The mean over the matchings containing `ab` is the mean over the graph without `a, b`, up to `2 L`. -/
theorem fib_near (h : Lip univ L φ) (L0 : 0 ≤ L) (ha : a ∈ A) (hb : b ∈ B) (card : A.card = B.card) (g : G a b) :
    |∑ σ ∈ fib G A B a b, φ σ - (fib G A B a b).card * av G (A.erase a) (B.erase b) φ| ≤
      2 * L * (fib G A B a b).card := by
  have F0 := factor_pos (B := B) (b := b) hb
  set F : ℝ := ((univ \ B.erase b).card : ℝ) with hF
  have s := sum_fib ha hb card g φ
  have c := card_erase_pms (G := G) ha hb card g
  have m := card_mul_av (G := G) (A := A.erase a) (B := B.erase b) φ
  rw [← hF] at s c
  have e : F * (∑ σ ∈ fib G A B a b, φ σ - (fib G A B a b).card * av G (A.erase a) (B.erase b) φ) =
      ∑ σ ∈ pms G (A.erase a) (B.erase b), (φ (swap (σ a) b * σ) - φ σ) := by
    rw [sum_sub_distrib, s, ← m, c]; ring
  have le : |∑ σ ∈ pms G (A.erase a) (B.erase b), (φ (swap (σ a) b * σ) - φ σ)| ≤
      F * (2 * L * (fib G A B a b).card) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => 2 * L) fun σ _ => ?_).trans (le_of_eq ?_)
    · refine (h _ _).trans ?_
      have : (dE univ (swap (σ a) b * σ) σ : ℝ) ≤ 2 := by exact_mod_cast dE_swap _ _ _
      have := mul_le_mul_of_nonneg_left this L0
      linarith
    · rw [sum_const, nsmul_eq_mul, c]; ring
  rw [← e, abs_mul, abs_of_pos F0] at le
  exact le_of_mul_le_mul_left le F0

/-- One step: the partner of the symbol `b`. -/
theorem av_near (h : Lip univ L φ) (L0 : 0 ≤ L) (hb : b ∈ B) (card : A.card = B.card) (ne : (pms G A B).Nonempty) :
    |av G A B φ - ∑ u ∈ A, (if G u b then ((fib G A B u b).card : ℝ) / (pms G A B).card else 0) *
      av G (A.erase u) (B.erase b) φ| ≤ 2 * L := by
  have T0 : (0 : ℝ) < (pms G A B).card := by exact_mod_cast card_pos.2 ne
  set T : ℝ := ((pms G A B).card : ℝ) with hT
  have one : ∑ u ∈ A.filter (fun u => G u b), ((fib G A B u b).card : ℝ) = T := by
    have := sum_sym (G := G) (A := A) hb (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    exact this.symm
  have e : T * (av G A B φ - ∑ u ∈ A, (if G u b then ((fib G A B u b).card : ℝ) / T else 0) *
      av G (A.erase u) (B.erase b) φ) = ∑ u ∈ A.filter (fun u => G u b),
        (∑ σ ∈ fib G A B u b, φ σ - (fib G A B u b).card * av G (A.erase u) (B.erase b) φ) := by
    rw [mul_sub, hT, card_mul_av, ← hT, sum_sym hb, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    split_ifs
    · field_simp
    · simp
  have le : |∑ u ∈ A.filter (fun u => G u b),
      (∑ σ ∈ fib G A B u b, φ σ - (fib G A B u b).card * av G (A.erase u) (B.erase b) φ)| ≤ T * (2 * L) := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun u => 2 * L * ((fib G A B u b).card : ℝ)) fun u hu => ?_).trans (le_of_eq ?_))
    · obtain ⟨uA, g⟩ := mem_filter.1 hu
      exact fib_near h L0 uA hb card g
    · rw [← mul_sum, one]; ring
  rw [← e, abs_mul, abs_of_pos T0] at le
  exact le_of_mul_le_mul_left le T0

theorem av_sub_le (h : Lip univ L φ) (L0 : 0 ≤ L) (ne : (pms G A B).Nonempty) : |av G A B φ - φ 1| ≤ L * n := by
  have T0 : (0 : ℝ) < (pms G A B).card := by exact_mod_cast card_pos.2 ne
  have e : ((pms G A B).card : ℝ) * (av G A B φ - φ 1) = ∑ σ ∈ pms G A B, (φ σ - φ 1) := by
    rw [mul_sub, card_mul_av, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have le : |∑ σ ∈ pms G A B, (φ σ - φ 1)| ≤ (pms G A B).card * (L * n) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ _ => (h σ 1).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast dE_le _ _ _) L0)
  rw [← e, abs_mul, abs_of_pos T0] at le
  exact le_of_mul_le_mul_left le T0

/-- The bound, at depth `k`, for one graph. -/
def Bound (G : Fin n → Fin n → Prop) [DecidableRel G] (k : ℕ) : Prop :=
  ∀ A B : Finset (Fin n), A.card + 1 = B.card → n + 3 * k ≤ 3 * A.card → ∀ w ∈ B, ∀ w' ∈ B,
    ∀ (φ : Perm (Fin n) → ℝ) (L : ℝ), 0 ≤ L → Lip univ L φ →
      |av G A (B.erase w) φ - av G A (B.erase w') φ| ≤ L * (5 + 2 * n * (1 / 2) ^ k)

theorem bound_succ (D : Deg G d) (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) {k : ℕ}
    (ih : Bound (fun s c => G c s) k) : Bound G (k + 1) := by
  intro A B card size w hw w' hw' φ L L0 h
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases ww : w = w'
  · subst ww
    rw [sub_self, abs_zero]
    positivity
  have m1 : w' ∈ B.erase w := mem_erase.2 ⟨Ne.symm ww, hw'⟩
  have m2 : w ∈ B.erase w' := mem_erase.2 ⟨ww, hw⟩
  have c1 : A.card = (B.erase w).card := by rw [card_erase_of_mem hw]; omega
  have c2 : A.card = (B.erase w').card := by rw [card_erase_of_mem hw']; omega
  have big : 2 * d + 1 < A.card := by omega
  have s3 : n ≤ 3 * A.card := by omega
  have ne1 : (pms G A (B.erase w)).Nonempty := nonempty_pms D c1 (by omega)
  have ne2 : (pms G A (B.erase w')).Nonempty := nonempty_pms D c2 (by omega)
  obtain ⟨S, S0, hS, hp, -⟩ := decomp (Y := ∅) (Z := ∅) D c1 m1 big
  obtain ⟨T, T0, hT, hq, -⟩ := decomp (Y := ∅) (Z := ∅) D c2 m2 big
  have g1 := av_near (G := G) h L0 m1 c1 ne1
  have g2 := av_near (G := G) h L0 m2 c2 ne2
  have comm : (B.erase w').erase w = (B.erase w).erase w' := erase_right_comm
  rw [comm] at hT hq g2
  rw [sum_congr rfl fun u hu => by rw [← hp u hu]] at g1
  rw [sum_congr rfl fun u hu => by rw [← hq u hu]] at g2
  have cB' : ((B.erase w).erase w').card + 1 = A.card := by
    rw [card_erase_of_mem m1, card_erase_of_mem hw]; omega
  have pb : ∀ u ∈ A,
      (if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / S ≤ 4 / n := by
    intro u hu
    rw [hp u hu]; exact weight_le D hn hd c1 s3 hu m1
  have qb : ∀ u ∈ A,
      (if G u w then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / T ≤ 4 / n := by
    intro u hu
    rw [hq u hu]; exact weight_le D hn hd c2 s3 hu m2
  have sumS : ∑ u ∈ A, (if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / S = 1 := by
    rw [← sum_div, ← hS, div_self S0.ne']
  have sumT : ∑ u ∈ A, (if G u w then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / T = 1 := by
    rw [← sum_div, ← hT, div_self T0.ne']
  have D12 : ∑ u ∈ A, |(if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / S -
      (if G u w then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / T| ≤ 12 / 1000 := by
    have r := sum_abs_sub_le A (fun u => ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ))
      (fun u => G u w') (fun u => G u w) (fun _ _ => Nat.cast_nonneg _) hS hT S0 T0 (c := 4 / n) (d := d)
      (by positivity) pb qb
      ((card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩).trans (D.sym w'))
      ((card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩).trans (D.sym w))
    refine r.trans ?_
    have h1 : (1000 : ℝ) * d ≤ n := by exact_mod_cast hd
    rw [show 3 * (4 / (n : ℝ) * d) = 12 * d / n by ring, div_le_div_iff₀ n0 (by norm_num)]
    linarith
  obtain ⟨u0, u0A⟩ := card_pos.1 (show 0 < A.card by omega)
  set X : ℝ := L * (5 + 2 * n * (1 / 2) ^ k) with hX
  have left : ∀ u ∈ A, |av G (A.erase u) ((B.erase w).erase w') φ - av G (A.erase u0) ((B.erase w).erase w') φ| ≤
      X := by
    intro u hu
    rw [av_swap (A := A.erase u), av_swap (A := A.erase u0)]
    exact ih ((B.erase w).erase w') A cB' (by omega) u hu u0 u0A _ L L0 (h.symm L0)
  set p : Fin n → ℝ := fun u =>
    (if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / S with hpd
  set q : Fin n → ℝ := fun u =>
    (if G u w then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / T with hqd
  set g : Fin n → ℝ := fun u => av G (A.erase u) ((B.erase w).erase w') φ with hg
  have X0 : 0 ≤ X := by positivity
  have mid : |∑ u ∈ A, p u * g u - ∑ u ∈ A, q u * g u| ≤ 12 / 1000 * X := by
    have e : ∑ u ∈ A, p u * g u - ∑ u ∈ A, q u * g u = ∑ u ∈ A, (p u - q u) * (g u - g u0) := by
      simp only [mul_sub, sub_mul]
      rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, sumS, sumT]
      ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun u => |p u - q u| * X) fun u hu => ?_).trans ?_
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (left u hu) (abs_nonneg _)
    · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right D12 X0
  have hf : L * (5 + 2 * n * (1 / 2) ^ (k + 1)) = 5 * L + (X - 5 * L) / 2 := by rw [hX, pow_succ]; ring
  have X5 : 5 * L ≤ X := by
    have : 0 ≤ L * (2 * n * (1 / 2) ^ k) := by positivity
    rw [hX]; linarith
  rw [hf]
  have a1 := abs_le.1 g1
  have a2 := abs_le.1 g2
  have a3 := abs_le.1 mid
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- **Lemma 2**, at every depth. -/
theorem bound_all (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) (k : ℕ) : ∀ (G : Fin n → Fin n → Prop) [DecidableRel G],
    Deg G d → Bound G k := by
  induction k with
  | zero =>
    intro G _ D A B card size w hw w' hw' φ L L0 h
    have c1 : A.card = (B.erase w).card := by rw [card_erase_of_mem hw]; omega
    have c2 : A.card = (B.erase w').card := by rw [card_erase_of_mem hw']; omega
    have a1 := abs_le.1 (av_sub_le h L0 (nonempty_pms (G := G) D c1 (by omega)))
    have a2 := abs_le.1 (av_sub_le h L0 (nonempty_pms (G := G) D c2 (by omega)))
    have e : L * (5 + 2 * n * (1 / 2) ^ 0) = 5 * L + L * n + L * n := by ring
    rw [e, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  | succ k ih =>
    intro G _ D
    exact bound_succ D hn hd (ih (fun s c => G c s) D.swap)

theorem two_mul_le_two_pow (hn : 1000 ≤ n) : 2 * n ≤ 2 ^ (n / 6) := by
  have h : ∀ m ≥ 100, 12 * m + 10 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have := h (n / 6) (by omega)
  omega

/-- **Lemma 2.** -/
theorem remove_lip (D : Deg G d) (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) (h : Lip univ L φ) (L0 : 0 ≤ L)
    (card : A.card + 1 = B.card) (size : n ≤ 2 * A.card) {w w' : Fin n} (hw : w ∈ B) (hw' : w' ∈ B) :
    |av G A (B.erase w) φ - av G A (B.erase w') φ| ≤ 6 * L := by
  refine (bound_all hn hd (n / 6) G D A B card (by omega) w hw w' hw' φ L L0 h).trans ?_
  have p : (2 : ℝ) * n ≤ 2 ^ (n / 6) := by exact_mod_cast two_mul_le_two_pow hn
  have : (2 : ℝ) * n * (1 / 2) ^ (n / 6) ≤ 1 := by
    rw [div_pow, one_pow, mul_one_div]
    exact div_le_one_of_le₀ p (by positivity)
  have := mul_le_mul_of_nonneg_left this L0
  linarith

end Variance.Row
