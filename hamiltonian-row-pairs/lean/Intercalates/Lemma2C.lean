module

public import Intercalates.Lemma2A
public import Intercalates.Lemma2B

@[expose] public section

/-!
# Lemma 2: the probability of at most eight disjoint edges
-/

namespace Intercalates

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} [DecidableRel G]
  {n t : ℕ} {S : Finset (V × V)} {e : V × V}

/-! ## The number of transverse edges in `F` -/

theorem eF_insert (he : e ∉ S) :
    eF G (insert e S) = eF G S + (S.filter fun f => ¬G e.1 f.2).card + (S.filter fun f => ¬G f.1 e.2).card := by
  have sum : ∀ T : Finset (V × V), eF G T = ∑ a ∈ T, ∑ b ∈ T, if a ≠ b ∧ ¬G a.1 b.2 then 1 else 0 := by
    intro T
    unfold eF
    rw [card_filter, sum_product]
  rw [sum, sum, sum_insert he, sum_insert he, if_neg (fun q => q.1 rfl), zero_add, card_filter, card_filter]
  have a : ∀ b ∈ S, (if e ≠ b ∧ ¬G e.1 b.2 then 1 else 0) = if ¬G e.1 b.2 then 1 else 0 := fun b hb =>
    if_congr (and_iff_right fun q => he (q ▸ hb)) rfl rfl
  have b : ∀ a ∈ S, (∑ b ∈ insert e S, if a ≠ b ∧ ¬G a.1 b.2 then 1 else 0) =
      (if ¬G a.1 e.2 then 1 else 0) + ∑ b ∈ S, if a ≠ b ∧ ¬G a.1 b.2 then 1 else 0 := fun a ha => by
    rw [sum_insert he]
    congr 1
    exact if_congr (and_iff_right fun q => he (q ▸ ha)) rfl rfl
  rw [sum_congr rfl a, sum_congr rfl b, sum_add_distrib]
  ring

theorem fdC_free {ρ : Perm V} (hs : syms (freeC S) ρ = freeS S) (h : Matched S) (c : V) :
    fdC G (freeC S) ρ c = (S.filter fun f => ¬G c f.2).card := by
  unfold fdC
  rw [hs, show (freeS S)ᶜ = S.image Prod.snd by unfold freeS; rw [← compl_eq_univ_sdiff, compl_compl], filter_image]
  refine card_image_of_injOn fun a ha b hb q => ?_
  by_contra ne
  exact (h a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 ne).2 q

theorem fdS_free (h : Matched S) (s : V) : fdS G (freeC S) s = (S.filter fun f => ¬G f.1 s).card := by
  unfold fdS
  rw [show (freeC S)ᶜ = S.image Prod.fst by unfold freeC; rw [← compl_eq_univ_sdiff, compl_compl], filter_image]
  refine card_image_of_injOn fun a ha b hb q => ?_
  by_contra ne
  exact (h a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 ne).1 q

theorem coef_insert {ρ : Perm V} (hs : syms (freeC S) ρ = freeS S) (h : Matched S) (he : e ∉ S) (q : ℝ) :
    coef G q (insert e S) = (S.card * (1 + q) - fdC G (freeC S) ρ e.1 - fdS G (freeC S) e.2) + coef G q S := by
  unfold coef
  rw [eF_insert he, card_insert_of_notMem he, fdC_free hs h, fdS_free h]
  push_cast
  ring

/-! ## The product of the edge probabilities -/

private theorem combine {j x1 x2 y1 y2 D Z k N : ℝ} (hN : 10000000000 ≤ N) (hj : 99 / 100 * N ≤ j)
    (hk : 0 ≤ k) (hk8 : k ≤ 8) (h1 : |x1 - 1 - y1 / j| ≤ D) (h2 : |x2 - 1 - y2 / j| ≤ k * Z)
    (b1 : |y1| ≤ 40) (b2 : |y2| ≤ 320) (hD : D * N ≤ 1000000) (hZ : Z = 2 * D + 30000 / N ^ 2) :
    |x1 * x2 - 1 - (y1 + y2) / j| ≤ (k + 1) * Z := by
  have hN0 : 0 < N := by linarith
  have hj0 : 0 < j := by linarith
  have D0 : 0 ≤ D := (abs_nonneg _).trans h1
  have w0 : (0 : ℝ) ≤ 30000 / N ^ 2 := by positivity
  have Z0 : 0 ≤ Z := by rw [hZ]; linarith
  set e1 := x1 - 1 - y1 / j with he1
  set e2 := x2 - 1 - y2 / j with he2
  have key : x1 * x2 - 1 - (y1 + y2) / j =
      e1 + e2 + y1 * y2 / j ^ 2 + (y1 / j * e2 + y2 / j * e1) + e1 * e2 := by
    have a : x1 = 1 + y1 / j + e1 := by rw [he1]; ring
    have b : x2 = 1 + y2 / j + e2 := by rw [he2]; ring
    rw [a, b]; ring
  have iN : 1 / j ≤ 2 / N := by
    rw [div_le_div_iff₀ hj0 hN0]; linarith
  have q1 : |y1 / j| ≤ 80 / N := by
    rw [abs_div, abs_of_pos hj0, div_le_div_iff₀ hj0 hN0]
    have := mul_le_mul_of_nonneg_right b1 hN0.le
    linarith
  have q2 : |y2 / j| ≤ 640 / N := by
    rw [abs_div, abs_of_pos hj0, div_le_div_iff₀ hj0 hN0]
    have := mul_le_mul_of_nonneg_right b2 hN0.le
    linarith
  have c0 : |y1 * y2 / j ^ 2| ≤ 14000 / N ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos hj0 2), abs_mul, div_le_div_iff₀ (pow_pos hj0 2) (pow_pos hN0 2)]
    have a : |y1| * |y2| ≤ 12800 := by
      have := mul_le_mul b1 b2 (abs_nonneg _) (by norm_num)
      linarith
    have b : 98 / 100 * N ^ 2 ≤ j ^ 2 := by
      have h := mul_le_mul hj hj (by positivity) hj0.le
      have e3 : 99 / 100 * N * (99 / 100 * N) = 9801 / 10000 * N ^ 2 := by ring
      have e4 : j * j = j ^ 2 := by ring
      rw [e3, e4] at h
      linarith [sq_nonneg N]
    have := mul_le_mul_of_nonneg_right a (sq_nonneg N)
    linarith [sq_nonneg N]
  have kZ : k * Z ≤ 8 * Z := mul_le_mul_of_nonneg_right hk8 Z0
  have E1 : |e1| ≤ D := h1
  have E2 : |e2| ≤ k * Z := h2
  have c1 : |y1 / j * e2| ≤ 80 / N * (8 * Z) := by
    rw [abs_mul]; exact mul_le_mul q1 (E2.trans kZ) (abs_nonneg _) (by positivity)
  have c2 : |y2 / j * e1| ≤ 640 / N * D := by
    rw [abs_mul]; exact mul_le_mul q2 E1 (abs_nonneg _) (by positivity)
  have c3 : |e1 * e2| ≤ D * (8 * Z) := by
    rw [abs_mul]; exact mul_le_mul E1 (E2.trans kZ) (abs_nonneg _) D0
  have r1 : 80 / N * (8 * Z) ≤ Z / 1000 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hN0 (by norm_num)]
    have := mul_le_mul_of_nonneg_left hN Z0
    linarith
  have r2 : 640 / N * D ≤ D / 1000 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hN0 (by norm_num)]
    have := mul_le_mul_of_nonneg_left hN D0
    linarith
  have r3 : D * (8 * Z) ≤ Z / 1000 := by
    have : D ≤ 1 / 8000 := by
      have := mul_le_mul_of_nonneg_left hN D0
      linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 8 * Z by positivity)
    linarith
  rw [key]
  have tri : |e1 + e2 + y1 * y2 / j ^ 2 + (y1 / j * e2 + y2 / j * e1) + e1 * e2| ≤
      |e1| + |e2| + |y1 * y2 / j ^ 2| + (|y1 / j * e2| + |y2 / j * e1|) + |e1 * e2| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) (abs_add_le _ _))) le_rfl)
  have e14 : (14000 : ℝ) / N ^ 2 = 14000 / 30000 * (30000 / N ^ 2) := by ring
  rw [e14] at c0
  linarith

private theorem abs_pow_PrS_le (h : IsHost G n t) (hn : 10000000000 ≤ n) (ht : 1000 * t ≤ n) {q D : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1 / 1000) (hD : D * n ≤ 1000000)
    (H : ∀ (m : ℕ) (A : Finset V) (ρ : Perm V), m ≤ 8 → Sub G n t m A ρ → ∀ u ∈ A, ∀ v ∈ nC G A ρ u,
      |dev G n t m q A ρ u v| ≤ D) :
    ∀ S : Finset (V × V), S ⊆ edges G → Matched S → S.card ≤ 8 →
      |((n : ℝ) - t) ^ S.card * PrS G S - 1 - coef G q S / ((n : ℝ) - t)| ≤
          S.card * (2 * D + 30000 / (n : ℝ) ^ 2) ∧ |coef G q S| ≤ 40 * S.card := by
  classical
  have hN : (10000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have htN : 1000 * (t : ℝ) ≤ n := by exact_mod_cast ht
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _
    have ne : (matchings G).Nonempty := matchings_nonempty h (by omega)
    have p : PrS G (∅ : Finset (V × V)) = 1 := by
      unfold PrS
      simpa using ex_const ne 1
    simp [p, coef, eF]
  | insert e S he ih =>
    intro sub mat c8
    obtain ⟨m, hc, hs⟩ := (matched_insert_iff he).1 mat
    have sub' : S ⊆ edges G := fun a ha => sub (mem_insert_of_mem ha)
    rw [card_insert_of_notMem he] at c8 ⊢
    obtain ⟨e2, b2⟩ := ih sub' m (by omega)
    obtain ⟨ρ, h1, h2⟩ := exists_host sub' m
    have K : Sub G n t S.card (freeC S) ρ := ⟨h, hn, ht, by rw [card_freeC m, h.card]⟩
    have ne : (cont G S).Nonempty := by rw [h1]; exact K.nonempty (by omega)
    have hv : e.2 ∈ nC G (freeC S) ρ e.1 :=
      mem_nC.2 ⟨by rw [h2]; exact hs, mem_edges.1 (sub (mem_insert_self _ _))⟩
    have e1 := H S.card _ ρ (by omega) K e.1 hc e.2 hv
    have m8 : (S.card : ℝ) ≤ 8 := by exact_mod_cast (show S.card ≤ 8 by omega)
    have m0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have b1 : |(S.card : ℝ) * (1 + q) - fdC G (freeC S) ρ e.1 - fdS G (freeC S) e.2| ≤ 40 := by
      have f1 : (fdC G (freeC S) ρ e.1 : ℝ) ≤ S.card := by exact_mod_cast K.fdC_le e.1
      have f2 : (fdS G (freeC S) e.2 : ℝ) ≤ S.card := by exact_mod_cast K.fdS_le e.2
      have f10 : (0 : ℝ) ≤ fdC G (freeC S) ρ e.1 := Nat.cast_nonneg _
      have f20 : (0 : ℝ) ≤ fdS G (freeC S) e.2 := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hq1 m0
      have := mul_nonneg m0 hq0
      rw [abs_le]; constructor <;> nlinarith
    unfold dev at e1
    set j := (n : ℝ) - t with hj
    have hjN : 99 / 100 * (n : ℝ) ≤ j := by rw [hj]; linarith
    rw [coef_insert h2 m he q]
    constructor
    · rw [PrS_insert h1 ne, show j ^ (S.card + 1) * (PrS G S * prE G (freeC S) ρ e.1 e.2) =
          (j * prE G (freeC S) ρ e.1 e.2) * (j ^ S.card * PrS G S) by ring]
      have := combine (k := (S.card : ℝ)) (Z := 2 * D + 30000 / (n : ℝ) ^ 2) hN hjN (Nat.cast_nonneg _) m8 e1 e2
        b1 (b2.trans (by linarith)) hD rfl
      push_cast
      exact this
    · refine (abs_add_le _ _).trans ?_
      push_cast
      linarith

/-- **Lemma 2.** -/
theorem expansion : Expansion := by
  refine ⟨6000000, 10000000000, fun n hn G _ t h ht S sub mat c8 => ?_⟩
  have hN : (10000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have htN : 1000 * (t : ℝ) ≤ n := by exact_mod_cast ht
  have hN0 : (0 : ℝ) < n := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have l8 : (S.card : ℝ) ≤ 8 := by exact_mod_cast c8
  -- from the bound on one edge to the statement
  have finish : ∀ (q x : ℝ), 0 ≤ q → q ≤ 1 / 1000 → 1 ≤ x → x ≤ n + 1 →
      (∀ (m : ℕ) (A : Finset (Fin n)) (ρ : Perm (Fin n)), m ≤ 8 → Sub G n t m A ρ → ∀ u ∈ A, ∀ v ∈ nC G A ρ u,
        |dev G n t m q A ρ u v| ≤ 1600 * (((m : ℝ) + 1) ^ 2 * x / (n : ℝ) ^ 2)) →
      |((n : ℝ) - t) ^ S.card * PrS G S - 1 - coef G q S / ((n : ℝ) - t)| ≤ 3000000 * (x / (n : ℝ) ^ 2) := by
    intro q x hq0 hq1 x1 xn H
    set D := 130000 * (x / (n : ℝ) ^ 2) with hD
    have z : (0 : ℝ) ≤ x / (n : ℝ) ^ 2 := by positivity
    have DN : D * n ≤ 1000000 := by
      have e : D * n = 130000 * x / n := by rw [hD]; field_simp
      rw [e, div_le_iff₀ hN0]; linarith
    refine (abs_pow_PrS_le h hn ht hq0 hq1 DN (fun m A ρ m8 K u hu v hv => (H m A ρ m8 K u hu v hv).trans ?_)
      S sub mat c8).1.trans ?_
    · have m9 : ((m : ℝ) + 1) ^ 2 ≤ 81 := by
        have : (m : ℝ) ≤ 8 := by exact_mod_cast m8
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      rw [hD, mul_div_assoc]
      have := mul_le_mul_of_nonneg_right m9 z
      linarith
    · have w : (30000 : ℝ) / (n : ℝ) ^ 2 ≤ 30000 * (x / (n : ℝ) ^ 2) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_right l8 (by positivity)).trans ?_
      rw [hD]; linarith
  constructor
  · refine (finish 0 (t + 1) le_rfl (by norm_num) (by linarith) (by linarith) fun m A ρ m8 K u hu v hv =>
      abs_dev_zero_le K (by omega) hu hv).trans ?_
    have z : (0 : ℝ) ≤ ((t : ℝ) + 1) / (n : ℝ) ^ 2 := by positivity
    linarith
  · intro R R1 RN hR
    refine (finish ((t : ℝ) / n) (R + 1) (by positivity) (by rw [div_le_iff₀ hN0]; linarith) (by linarith)
      (by linarith) fun m A ρ m8 K u hu v hv => (abs_dev_le K hR (by linarith) (by omega) hu hv).trans ?_).trans ?_
    · have z : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 * (R + 1) / (n : ℝ) ^ 2 := by positivity
      linarith
    · have : (R + 1) / (n : ℝ) ^ 2 ≤ 2 * (R / (n : ℝ) ^ 2) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith

end Intercalates
