module

public import Schedules.Lemma2A
public import Schedules.Lemma2B

/-!
# Lemma 2 for a set of at most 8 edges

`prS G A l` is the probability that a uniform perfect matching of the host on `A` contains all the edges of the list
`l`. In the complement of a `t`-regular graph, with `j = N - 1 - t` and `k = |l| ≤ 8`,
`j^k Pr = 1 + (k (k-1) (1+q) - e_F(l)) / j + error`, with `q = 0` (no hypothesis) or `q = t / N` (under regularity).
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {N t m : ℕ} {A : Finset V}

/-- Matchings containing all the edges of `l`. -/
def pmS (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (l : List (V × V)) : Finset (Perm V) :=
  (pm G A).filter fun σ => ∀ e ∈ l, σ e.1 = e.2

noncomputable def prS (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (l : List (V × V)) : ℝ :=
  (pmS G A l).card / (pm G A).card

/-- `l` is a matching of the host on `A`. -/
def IsMatchingList (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → List (V × V) → Prop
  | _, [] => True
  | A, (u, v) :: l => u ∈ A ∧ v ∈ nbr G A u ∧ IsMatchingList G (A \ {u, v}) l

/-- Number of `F`-edges between two different edges of `l`. -/
def eF (G : SimpleGraph V) [DecidableRel G.Adj] : List (V × V) → ℕ
  | [] => 0
  | (u, v) :: l => (l.map fun e => (if G.Adj e.1 u then 0 else 1) + (if G.Adj e.1 v then 0 else 1) +
      (if G.Adj e.2 u then 0 else 1) + (if G.Adj e.2 v then 0 else 1)).sum + eF G l

theorem ends_mem {A : Finset V} {l : List (V × V)} (h : IsMatchingList G A l) : ∀ e ∈ l, e.1 ∈ A ∧ e.2 ∈ A := by
  induction l generalizing A with
  | nil => simp
  | cons p l ih =>
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv, hl⟩ := h
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hu, (mem_filter.1 hv).1⟩
    · have := ih hl e he
      exact ⟨(mem_sdiff.1 this.1).1, (mem_sdiff.1 this.2).1⟩

theorem prS_nil (h : (pm G A).Nonempty) : prS G A [] = 1 := by
  unfold prS pmS
  rw [filter_true_of_mem (fun _ _ => by simp), div_self (by exact_mod_cast (card_pos.2 h).ne')]

theorem prS_cons {u v : V} {l : List (V × V)} (hu : u ∈ A) (hv : v ∈ nbr G A u)
    (hl : IsMatchingList G (A \ {u, v}) l) (hne : (pm G (A \ {u, v})).Nonempty) :
    prS G A ((u, v) :: l) = prE G A u v * prS G (A \ {u, v}) l := by
  obtain ⟨hvA, auv⟩ := mem_filter.1 hv
  have ends := ends_mem hl
  have fixed : ∀ (σ : Perm V), σ u = v → σ v = u → ∀ e ∈ l, (swap u v * σ) e.1 = σ e.1 := by
    intro σ h1 h2 e he
    have m1 := (mem_sdiff.1 (ends e he).1).2
    rw [mem_insert, mem_singleton, not_or] at m1
    have a : σ e.1 ≠ u := fun q => m1.2 (σ.injective (q.trans h2.symm))
    have b : σ e.1 ≠ v := fun q => m1.1 (σ.injective (q.trans h1.symm))
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne a b]
  have count : (pmS G A ((u, v) :: l)).card = (pmS G (A \ {u, v}) l).card := by
    have e0 : pmS G A ((u, v) :: l) = (pmE G A u v).filter fun σ => ∀ e ∈ l, σ e.1 = e.2 := by
      unfold pmS pmE
      rw [filter_filter]
      exact filter_congr fun σ _ => by simp [List.forall_mem_cons]
    have img : (pmE G A u v).image (fun σ => swap u v * σ) = pm G (A \ {u, v}) := by
      refine eq_of_subset_of_card_le (fun τ hτ => ?_) ?_
      · obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hτ
        obtain ⟨hp, hs⟩ := mem_filter.1 hσ
        obtain ⟨h1, h2, h3⟩ := mem_pm.1 hp
        have hsv : σ v = u := by rw [← hs, h1]
        have fu : (swap u v * σ) u = u := by rw [Perm.mul_apply, hs, swap_apply_right]
        have fv : (swap u v * σ) v = v := by rw [Perm.mul_apply, hsv, swap_apply_left]
        have fo : ∀ z, z ≠ u → z ≠ v → (swap u v * σ) z = σ z ∧ σ z ≠ u ∧ σ z ≠ v := by
          intro z zu zv
          have a : σ z ≠ u := fun e => zv (by rw [← h1 z, e, hs])
          have b : σ z ≠ v := fun e => zu (by rw [← h1 z, e, hsv])
          exact ⟨by rw [Perm.mul_apply, swap_apply_of_ne_of_ne a b], a, b⟩
        refine mem_pm.2 ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
        · by_cases zu : z = u
          · rw [zu, fu, fu]
          by_cases zv : z = v
          · rw [zv, fv, fv]
          obtain ⟨e, a, b⟩ := fo z zu zv
          rw [e, (fo _ a b).1, h1]
        · by_cases zu : z = u
          · rw [zu, fu]
          by_cases zv : z = v
          · rw [zv, fv]
          rw [(fo z zu zv).1]
          exact h2 z fun hzA => hz (mem_sdiff.2 ⟨hzA, by simp [zu, zv]⟩)
        · obtain ⟨hzA, hz2⟩ := mem_sdiff.1 hz
          rw [mem_insert, mem_singleton, not_or] at hz2
          rw [(fo z hz2.1 hz2.2).1]
          exact h3 z hzA
      · rw [card_image_of_injective _ (mul_right_injective _), card_pmE hu hvA auv]
    have e1 : pmS G (A \ {u, v}) l =
        ((pmE G A u v).filter fun σ => ∀ e ∈ l, σ e.1 = e.2).image (fun σ => swap u v * σ) := by
      unfold pmS
      rw [← img, filter_image]
      congr 1
      refine filter_congr fun σ hσ => ?_
      obtain ⟨hp, hs⟩ := mem_filter.1 hσ
      have h2 : σ v = u := by rw [← hs, (mem_pm.1 hp).1]
      exact forall₂_congr fun e he => by rw [fixed σ hs h2 e he]
    rw [e0, e1, card_image_of_injective _ (mul_right_injective _)]
  have z : ((pm G (A \ {u, v})).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hne).ne'
  unfold prS prE
  rw [count, card_pmE hu hvA auv, div_mul_div_cancel₀' z]

/-- `Σ_i (2 m_i (1+q) - f(u_i) - f(v_i))` along the successive removals. -/
noncomputable def cS (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) : Finset V → ℕ → List (V × V) → ℝ
  | _, _, [] => 0
  | A, m, (u, v) :: l => (2 * m * (1 + q) - fdeg G A u - fdeg G A v) + cS G q (A \ {u, v}) (m + 1) l

theorem cS_eq (q : ℝ) {A : Finset V} {l : List (V × V)} (h : IsMatchingList G A l) (m : ℕ) :
    cS G q A m l = (2 * m * l.length + l.length * ((l.length : ℝ) - 1)) * (1 + q) -
      (l.map fun e => (fdeg G A e.1 : ℝ) + fdeg G A e.2).sum - eF G l := by
  induction l generalizing A m with
  | nil => simp [cS, eF]
  | cons p l ih =>
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv, hl⟩ := h
    obtain ⟨hvA, auv⟩ := mem_filter.1 hv
    have upd : (l.map fun e => (fdeg G (A \ {u, v}) e.1 : ℝ) + fdeg G (A \ {u, v}) e.2).sum =
        (l.map fun e => (fdeg G A e.1 : ℝ) + fdeg G A e.2).sum +
          ((l.map fun e => (if G.Adj e.1 u then 0 else 1) + (if G.Adj e.1 v then 0 else 1) +
            (if G.Adj e.2 u then 0 else 1) + (if G.Adj e.2 v then 0 else 1)).sum : ℕ) := by
      rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      rw [fdeg_sdiff_pair hu hvA auv.ne, fdeg_sdiff_pair hu hvA auv.ne]
      simp only [Function.comp]
      push_cast
      ring
    simp only [cS, eF, ih hl, upd, List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    ring

/-! ## The product -/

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

/-- The product formula, from one-edge estimates with error at most `D`. -/
private theorem abs_pow_prS_le (h : IsHost G N t) (s : Sizes N t) (hev : Even N) {q D : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1 / 1000) (D0 : 0 ≤ D) (hD : D * N ≤ 1000000)
    (H : ∀ (m : ℕ) (A : Finset V), m ≤ 8 → A.card + 2 * m = N → ∀ u ∈ A, ∀ v ∈ nbr G A u,
      |dev G N t m q A u v| ≤ D) :
    ∀ (l : List (V × V)) (m : ℕ) (A : Finset V), m + l.length ≤ 8 → A.card + 2 * m = N → IsMatchingList G A l →
      |((N : ℝ) - 1 - t) ^ l.length * prS G A l - 1 - cS G q A m l / ((N : ℝ) - 1 - t)| ≤
          l.length * (2 * D + 30000 / (N : ℝ) ^ 2) ∧
        |cS G q A m l| ≤ 40 * l.length := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  intro l
  induction l with
  | nil =>
    intro m A hm hA _
    have hm' : 5000 * m ≤ N := by have := s.large; simp at hm; omega
    simp [cS, prS_nil (host_nonempty h s hev hA hm')]
  | cons p l ih =>
    intro m A hm hA hl
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv, hl'⟩ := hl
    obtain ⟨hvA, auv⟩ := mem_filter.1 hv
    rw [List.length_cons] at hm ⊢
    have card' : (A \ {u, v}).card + 2 * (m + 1) = N := by
      have := card_sdiff_pair hu hvA auv.ne
      omega
    have hm' : 5000 * (m + 1) ≤ N := by have := s.large; omega
    have ne := host_nonempty h s hev card' hm'
    obtain ⟨e2, b2⟩ := ih (m + 1) _ (by omega) card' hl'
    have m8 : (m : ℝ) ≤ 8 := by exact_mod_cast (show m ≤ 8 by omega)
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have b1 : |2 * (m : ℝ) * (1 + q) - fdeg G A u - fdeg G A v| ≤ 40 := by
      have f1 : (fdeg G A u : ℝ) ≤ 2 * m := by exact_mod_cast fdeg_le h hA u
      have f2 : (fdeg G A v : ℝ) ≤ 2 * m := by exact_mod_cast fdeg_le h hA v
      have f10 : (0 : ℝ) ≤ fdeg G A u := Nat.cast_nonneg _
      have f20 : (0 : ℝ) ≤ fdeg G A v := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hq1 m0
      have := mul_nonneg m0 hq0
      rw [abs_le]; constructor <;> nlinarith
    have l8 : (l.length : ℝ) ≤ 8 := by exact_mod_cast (show l.length ≤ 8 by omega)
    have e1 := H m A (by omega) hA u hu v hv
    unfold dev at e1
    set j := (N : ℝ) - 1 - t with hj
    have hjN : 99 / 100 * (N : ℝ) ≤ j := by rw [hj]; linarith
    constructor
    · rw [prS_cons hu hv hl' ne, show j ^ (l.length + 1) * (prE G A u v * prS G (A \ {u, v}) l) =
          (j * prE G A u v) * (j ^ l.length * prS G (A \ {u, v}) l) by ring]
      have := combine (k := (l.length : ℝ)) (Z := 2 * D + 30000 / (N : ℝ) ^ 2) hN hjN (Nat.cast_nonneg _) l8 e1 e2
        b1 (b2.trans (by linarith)) hD rfl
      push_cast
      simp only [cS]
      exact this
    · simp only [cS]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith

/-- **Lemma 2(a).** -/
theorem lemma2a (h : IsHost G N t) (s : Sizes N t) (hev : Even N) {l : List (V × V)} (hl : l.length ≤ 8)
    (hm : IsMatchingList G univ l) :
    |((N : ℝ) - 1 - t) ^ l.length * prS G univ l - 1 -
        ((l.length : ℝ) * (l.length - 1) - eF G l) / ((N : ℝ) - 1 - t)| ≤
      3000000 * (((t : ℝ) + 1) / (N : ℝ) ^ 2) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  set D := 130000 * (((t : ℝ) + 1) / (N : ℝ) ^ 2) with hD
  have H : ∀ (m : ℕ) (A : Finset V), m ≤ 8 → A.card + 2 * m = N → ∀ u ∈ A, ∀ v ∈ nbr G A u,
      |dev G N t m 0 A u v| ≤ D := by
    intro m A m8 hA u hu v hv
    refine (abs_dev_zero_le h s hev hA (by have := s.large; omega) hu hv).trans ?_
    have m9 : ((m : ℝ) + 1) ^ 2 ≤ 81 := by
      have : (m : ℝ) ≤ 8 := by exact_mod_cast m8
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hD, mul_div_assoc]
    have z : (0 : ℝ) ≤ ((t : ℝ) + 1) / (N : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right m9 z
    linarith
  have DN : D * N ≤ 1000000 := by
    have e : D * N = 130000 * ((t : ℝ) + 1) / N := by rw [hD]; field_simp
    rw [e, div_le_iff₀ hN0]; linarith
  have main := (abs_pow_prS_le h s hev (q := 0) le_rfl (by norm_num) (by rw [hD]; positivity) DN H l 0 univ
    (by omega) (by rw [card_univ, h.card]; omega) hm).1
  have z : (l.map fun e => (fdeg G univ e.1 : ℝ) + fdeg G univ e.2).sum = 0 := by
    have : ∀ x : V, fdeg G univ x = 0 := fun x => by simp [fdeg]
    simp [this]
  rw [cS_eq 0 hm 0, z] at main
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, add_zero, mul_one, sub_zero] at main
  refine main.trans ?_
  have l8 : (l.length : ℝ) ≤ 8 := by exact_mod_cast hl
  have w : (30000 : ℝ) / (N : ℝ) ^ 2 ≤ 30000 * (((t : ℝ) + 1) / (N : ℝ) ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right l8 (by rw [hD]; positivity)).trans ?_
  have z' : (0 : ℝ) ≤ ((t : ℝ) + 1) / (N : ℝ) ^ 2 := by positivity
  rw [hD]; linarith

/-- **Lemma 2(b).** -/
theorem lemma2b (h : IsHost G N t) (s : Sizes N t) (hev : Even N) {R : ℝ} (hR : Reg G N t R) (hR0 : 0 ≤ R)
    (hRN : R ≤ N) {l : List (V × V)} (hl : l.length ≤ 8) (hm : IsMatchingList G univ l) :
    |((N : ℝ) - 1 - t) ^ l.length * prS G univ l - 1 -
        ((l.length : ℝ) * (l.length - 1) * (1 + (t : ℝ) / N) - eF G l) / ((N : ℝ) - 1 - t)| ≤
      3000000 * ((R + 1) / (N : ℝ) ^ 2) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  set D := 130000 * ((R + 1) / (N : ℝ) ^ 2) with hD
  have H : ∀ (m : ℕ) (A : Finset V), m ≤ 8 → A.card + 2 * m = N → ∀ u ∈ A, ∀ v ∈ nbr G A u,
      |dev G N t m ((t : ℝ) / N) A u v| ≤ D := by
    intro m A m8 hA u hu v hv
    refine (abs_dev_le h s hev hR hR0 hA (by have := s.large; omega) hu hv).trans ?_
    have m9 : ((m : ℝ) + 1) ^ 2 ≤ 81 := by
      have : (m : ℝ) ≤ 8 := by exact_mod_cast m8
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hD, mul_div_assoc]
    have z : (0 : ℝ) ≤ (R + 1) / (N : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right m9 z
    linarith
  have DN : D * N ≤ 1000000 := by
    have e : D * N = 130000 * (R + 1) / N := by rw [hD]; field_simp
    rw [e, div_le_iff₀ hN0]; linarith
  have hq1 : (t : ℝ) / N ≤ 1 / 1000 := by rw [div_le_iff₀ hN0]; linarith
  have main := (abs_pow_prS_le h s hev (q := (t : ℝ) / N) (by positivity) hq1 (by rw [hD]; positivity) DN H l 0 univ
    (by omega) (by rw [card_univ, h.card]; omega) hm).1
  have z : (l.map fun e => (fdeg G univ e.1 : ℝ) + fdeg G univ e.2).sum = 0 := by
    have : ∀ x : V, fdeg G univ x = 0 := fun x => by simp [fdeg]
    simp [this]
  rw [cS_eq _ hm 0, z] at main
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, sub_zero] at main
  refine main.trans ?_
  have l8 : (l.length : ℝ) ≤ 8 := by exact_mod_cast hl
  have w : (30000 : ℝ) / (N : ℝ) ^ 2 ≤ 30000 * ((R + 1) / (N : ℝ) ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right l8 (by rw [hD]; positivity)).trans ?_
  have z' : (0 : ℝ) ≤ (R + 1) / (N : ℝ) ^ 2 := by positivity
  rw [hD]; linarith

end Schedules
