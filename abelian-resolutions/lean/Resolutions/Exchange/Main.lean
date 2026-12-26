module

public import Resolutions.Exchange.Events

/-!
# `Exchanges` (section 8.2 of the article)
-/

@[expose] public section

namespace Resolutions.Exch

open Finset
open Groups.PathsProof (Cyc Om cyc_all)
open scoped Classical

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
variable {K : ℕ} {V : Finset W} {E : Finset (Finset W)}

/-- The other two points of a block. -/
theorem split_block (S : ZeroSumSystem K V E) {t : Finset W} (ht : t ∈ E) {p : W} (hp : p ∈ t) :
    ∃ q : W × W, t = {p, q.1, q.2} ∧ p ≠ q.1 ∧ p ≠ q.2 ∧ q.1 ≠ q.2 ∧ p + q.1 + q.2 = 0 := by
  obtain ⟨-, h3, h0⟩ := S.triple t ht
  have c : (t.erase p).card = 2 := by rw [card_erase_of_mem hp, h3]
  obtain ⟨a, b, ab, e⟩ := card_eq_two.1 c
  have ha : a ∈ t.erase p := by rw [e]; simp
  have hb : b ∈ t.erase p := by rw [e]; simp
  refine ⟨(a, b), ?_, (mem_erase.1 ha).1.symm, (mem_erase.1 hb).1.symm, ab, ?_⟩
  · show t = {p, a, b}
    rw [← e, insert_erase hp]
  · show p + a + b = 0
    rw [← h0, ← add_sum_erase t _ hp, e, sum_pair (f := fun x : W => x) ab, add_assoc]

/-- The six given points of each pair. -/
theorem exists_given (S : ZeroSumSystem K V E) (big : K < Fintype.card W) {k : ℕ} {x y : Fin k → W} {e f : Fin k → Finset W}
    (I : Initial x y e f E) : ∃ g : Fin k × Fin 6 → W, Hyps K V E g ∧ (∀ l, x l = g (l, 0)) ∧ (∀ l, y l = g (l, 3)) ∧
      (∀ l, e l = {g (l, 0), g (l, 1), g (l, 2)}) ∧ ∀ l, f l = {g (l, 3), g (l, 4), g (l, 5)} := by
  choose p p1 p2 p3 p4 p5 using fun l => split_block S (I.block l).1 (I.mem l).1
  choose q q1 q2 q3 q4 q5 using fun l => split_block S (I.block l).2 (I.mem l).2
  let g : Fin k × Fin 6 → W := fun r => ![x r.1, (p r.1).1, (p r.1).2, y r.1, (q r.1).1, (q r.1).2] r.2
  have me : ∀ l, ∀ i : Fin 6, i < 3 → g (l, i) ∈ e l := by
    intro l i hi
    rw [p1 l]
    fin_cases i <;> first | exact absurd hi (by decide) | simp [g]
  have mf : ∀ l, ∀ i : Fin 6, ¬i < 3 → g (l, i) ∈ f l := by
    intro l i hi
    rw [q1 l]
    fin_cases i <;> first | exact absurd (by decide) hi | simp [g]
  have same : ∀ l, Function.Injective fun i => g (l, i) := by
    intro l i i' h
    by_cases h1 : i < 3 <;> by_cases h2 : i' < 3
    · fin_cases i <;> fin_cases i' <;> first
        | rfl
        | exact absurd h1 (by decide)
        | exact absurd h2 (by decide)
        | exact absurd h (p2 l)
        | exact absurd h (p3 l)
        | exact absurd h (p4 l)
        | exact absurd h (p2 l).symm
        | exact absurd h (p3 l).symm
        | exact absurd h (p4 l).symm
    · exact absurd (show g (l, i) = g (l, i') from h) (disjoint_iff_ne.1 (I.ef l l) _ (me l i h1) _ (mf l i' h2))
    · exact absurd (show g (l, i) = g (l, i') from h).symm (disjoint_iff_ne.1 (I.ef l l) _ (me l i' h2) _ (mf l i h1))
    · fin_cases i <;> fin_cases i' <;> first
        | rfl
        | exact absurd (by decide) h1
        | exact absurd (by decide) h2
        | exact absurd h (q2 l)
        | exact absurd h (q3 l)
        | exact absurd h (q4 l)
        | exact absurd h (q2 l).symm
        | exact absurd h (q3 l).symm
        | exact absurd h (q4 l).symm
  refine ⟨g, ⟨S, ?_, ?_, p5, q5, I.label, big⟩, fun _ => rfl, fun _ => rfl, p1, q1⟩
  · rintro ⟨l, i⟩ ⟨l', i'⟩ h
    by_cases ll : l = l'
    · subst ll
      rw [same l h]
    · exfalso
      by_cases h1 : i < 3 <;> by_cases h2 : i' < 3
      · exact disjoint_iff_ne.1 (I.ee l l' ll) _ (me l i h1) _ (me l' i' h2) h
      · exact disjoint_iff_ne.1 (I.ef l l') _ (me l i h1) _ (mf l' i' h2) h
      · exact disjoint_iff_ne.1 (I.ef l' l) _ (me l' i' h2) _ (mf l i h1) h.symm
      · exact disjoint_iff_ne.1 (I.ff l l' ll) _ (mf l i h1) _ (mf l' i' h2) h
  · rintro ⟨l, i⟩
    by_cases h1 : i < 3
    · exact (S.triple _ (I.block l).1).1 (me l i h1)
    · exact (S.triple _ (I.block l).2).1 (mf l i h1)

theorem exchanges : Exchanges := by
  intro Ck K
  have t : Filter.Tendsto (fun n : ℕ => Real.log n ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
    have a := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, one_mul, add_zero] using a
  have small := t.eventually_lt_const (show (0 : ℝ) < 1 / (376 * (K + 1) * Ck ^ 2 + 1) by positivity)
  obtain ⟨n1, h1⟩ := Filter.eventually_atTop.1 (small.and (Filter.eventually_ge_atTop (K + 3)))
  refine ⟨36 * |Ck|, n1, fun W _ _ _ V E hG S k x y e f hk ini => ?_⟩
  obtain ⟨sm, n3⟩ := h1 _ hG
  obtain ⟨g, H, hx, hy, he, hf⟩ := exists_given S (by omega) ini
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card W := ⟨_, rfl⟩
  have imp : ∀ v, ¬Imposed e f v → ∀ q, v ≠ g q := by
    rintro v hv ⟨l, i⟩ rfl
    apply hv
    refine ⟨l, ?_⟩
    rw [he, hf]
    fin_cases i <;> simp
  rw [← hn] at sm n3 hk ⊢
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have L1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le n0]
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact this.trans (by exact_mod_cast (show 3 ≤ n by omega))
  have kC : (k : ℝ) ≤ |Ck| * Real.log n := hk.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have K1 : (0 : ℝ) < K + 1 := by positivity
  have k2 : 376 * ((K : ℝ) + 1) * (k : ℝ) ^ 2 ≤ n := by
    have a : (k : ℝ) ^ 2 ≤ (|Ck| * Real.log n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) kC 2
    rw [mul_pow, sq_abs] at a
    rw [div_lt_div_iff₀ n0 (by positivity), one_mul] at sm
    have q : 0 ≤ Real.log n ^ 2 := sq_nonneg _
    have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 376 * ((K : ℝ) + 1) by positivity)
    have c : Real.log n ^ 2 * (376 * (K + 1) * Ck ^ 2 + 1) = 376 * ((K : ℝ) + 1) * (Ck ^ 2 * Real.log n ^ 2) + Real.log n ^ 2 := by ring
    rw [c] at sm
    linarith
  obtain ⟨Z⟩ := cyc_all (ze g) univ H.sum
  set GS := univ.filter (fun ω : Om W k => Good Z V E ω) with hGS
  set out : Om W k → Finset (Finset W) × Finset (Finset W) := fun ω => (OO g Z ω, II g Z ω) with hout
  set N := Fintype.card (Om W k) with hN
  have N0 : (0 : ℝ) < N := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Om W k))
  have half : (N : ℝ) ≤ 2 * GS.card := by
    have b := bad_le Z H
    rw [← hn] at b
    have b' : ((univ.filter fun ω : Om W k => ¬Good Z V E ω).card : ℝ) * n ≤ 188 * (k : ℝ) ^ 2 * (K + 1) * N := by exact_mod_cast b
    have c := card_filter_add_card_filter_not (s := (univ : Finset (Om W k))) (fun ω => Good Z V E ω)
    rw [card_univ, ← hGS, ← hN] at c
    have c' : (GS.card : ℝ) + (univ.filter fun ω : Om W k => ¬Good Z V E ω).card = N := by exact_mod_cast c
    have d : ((univ.filter fun ω : Om W k => ¬Good Z V E ω).card : ℝ) * n ≤ (N : ℝ) / 2 * n := by
      refine b'.trans ?_
      have := mul_le_mul_of_nonneg_right k2 N0.le
      linarith
    have := le_of_mul_le_mul_right d n0
    linarith
  have GS0 : (0 : ℝ) < GS.card := by linarith
  set μ : Finset (Finset W) × Finset (Finset W) → ℝ := fun o => ((GS.filter fun ω => out ω = o).card : ℝ) / GS.card with hμ
  have prob : ∀ (P : Finset (Finset W) × Finset (Finset W) → Prop) [DecidablePred P] (m B : ℕ),
      (univ.filter fun ω => P (out ω)).card * n ^ m ≤ B * N → ∑ o ∈ univ.filter P, μ o ≤ 2 * (B : ℝ) / (n : ℝ) ^ m := by
    intro P _ m B h
    have s : ∑ o ∈ univ.filter P, μ o = ((GS.filter fun ω => out ω ∈ univ.filter P).card : ℝ) / GS.card := by
      simp only [hμ]
      rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    have le : (GS.filter fun ω => out ω ∈ univ.filter P).card ≤ (univ.filter fun ω => P (out ω)).card :=
      card_le_card fun ω hω => mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hω).2).2⟩
    have h' : ((univ.filter fun ω => P (out ω)).card : ℝ) * (n : ℝ) ^ m ≤ B * N := by exact_mod_cast h
    rw [s, div_le_div_iff₀ GS0 (by positivity)]
    have a := mul_le_mul_of_nonneg_right (show ((GS.filter fun ω => out ω ∈ univ.filter P).card : ℝ) ≤
      (univ.filter fun ω => P (out ω)).card by exact_mod_cast le) (show (0 : ℝ) ≤ (n : ℝ) ^ m by positivity)
    have b := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) B)
    linarith
  have Ck0 := abs_nonneg Ck
  have big : ∀ c : ℝ, c ≤ 36 → c * k ≤ 36 * |Ck| * Real.log n ^ 2 := by
    intro c hc
    have a : (k : ℝ) ≤ |Ck| * Real.log n ^ 2 := kC.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ L1 two_ne_zero) Ck0)
    have := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k)
    have e : 36 * |Ck| * Real.log n ^ 2 = 36 * (|Ck| * Real.log n ^ 2) := by ring
    rw [e]; linarith
  refine ⟨μ, fun o => by positivity, ?_, fun o ho => ?_, fun v hv => ?_, fun c => ?_, fun c free => ?_⟩
  · simp only [hμ]
    rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    have : GS.filter (fun ω => out ω ∈ univ) = GS := filter_true_of_mem fun _ _ => mem_univ _
    rw [this, div_self GS0.ne']
  · have ne : (GS.filter fun ω => out ω = o).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro q
      apply ho
      simp only [hμ, q, card_empty, Nat.cast_zero, zero_div]
    obtain ⟨ω, hω⟩ := ne
    obtain ⟨gd, q⟩ := mem_filter.1 hω
    have good := (mem_filter.1 gd).2
    subst q
    refine ⟨realises Z good.inj good.inE hx hy he hf, ?_⟩
    have a : (OO g Z ω).card ≤ 3 * k :=
      card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])
    have b : (II g Z ω).card ≤ 3 * k :=
      card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])
    have c : ((out ω).1 ∪ (out ω).2).card ≤ 6 * k := (card_union_le _ _).trans (by simp only [hout]; omega)
    refine le_trans ?_ (big 6 (by norm_num))
    exact_mod_cast c
  · have h := point_le Z v (imp v hv)
    rw [← hn] at h
    have := prob (fun o => deg (o.1 ∪ o.2) v ≠ 0) 1 (7 * k * 1) (by rw [pow_one]; exact h)
    rw [pow_one] at this
    refine this.trans (div_le_div_of_nonneg_right ?_ n0.le)
    push_cast
    have := big 14 (by norm_num)
    linarith
  · have h := block_le (g := g) Z c
    rw [← hn] at h
    have := prob (fun o => c ∈ o.1 ∪ o.2) 1 (6 * k * 3) (by rw [pow_one]; exact h)
    rw [pow_one] at this
    refine this.trans (div_le_div_of_nonneg_right ?_ n0.le)
    push_cast
    have := big 36 le_rfl
    linarith
  · have h := block_two Z c fun v hv => imp v (free v hv)
    rw [← hn] at h
    have := prob (fun o => c ∈ o.1 ∪ o.2) 2 (2 * k * 9) h
    refine this.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    push_cast
    have := big 36 le_rfl
    linarith

end Resolutions.Exch
