module

public import Intercalates.Process

@[expose] public section

/-!
# The configurations of `V*` (`coll`): identity (4) and the conditional mean

`cc G`: the pairs of columns `c < d` and the pairs of symbols `(s, s')` with `cs, ds'` in `G` and `cs', ds` in `F`.
* `coll_eq`: for a new row `σ`, `coll G σ` counts the configurations with `σ c = s`, `σ d = s'`;
* `two_card_cc`: `2 |cc| = n²t² - 2nt³ + 2nt² - nt + 4 K`, with `K = squares G` (identity (4) of the paper, `W = 2 |cc|`);
* `abs_ex_coll_sub`: `E V* = |cc| (1 - 1/n) / j² + O(R)` under `Reg` (both transverse edges are in `F`: `e_F = 2`).
-/

namespace Intercalates

open Finset Equiv

variable {n t : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G]

/-- The configurations of `V*`: columns `x.1 = (c, d)`, `c < d`, symbols `x.2 = (s, s')`. -/
def cc : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  univ.filter fun x => x.1.1 < x.1.2 ∧ (G x.1.1 x.2.1 ∧ ¬G x.1.2 x.2.1) ∧ (G x.1.2 x.2.2 ∧ ¬G x.1.1 x.2.2)

/-- Its two edges in `G`. -/
def ce1 (x : (Fin n × Fin n) × (Fin n × Fin n)) : Fin n × Fin n := (x.1.1, x.2.1)

def ce2 (x : (Fin n × Fin n) × (Fin n × Fin n)) : Fin n × Fin n := (x.1.2, x.2.2)

variable {G}

theorem mem_cc {x : (Fin n × Fin n) × (Fin n × Fin n)} : x ∈ cc G ↔
    x.1.1 < x.1.2 ∧ (G x.1.1 x.2.1 ∧ ¬G x.1.2 x.2.1) ∧ (G x.1.2 x.2.2 ∧ ¬G x.1.1 x.2.2) := by simp [cc]

theorem cc_apart {x : (Fin n × Fin n) × (Fin n × Fin n)} (h : x ∈ cc G) : Apart (ce1 x) (ce2 x) := by
  obtain ⟨h1, h2, h3⟩ := mem_cc.1 h
  exact ⟨h1.ne, fun q => h3.2 (q ▸ h2.1)⟩

theorem ce1_mem {x : (Fin n × Fin n) × (Fin n × Fin n)} (h : x ∈ cc G) : ce1 x ∈ edges G :=
  mem_edges.2 (mem_cc.1 h).2.1.1

theorem ce2_mem {x : (Fin n × Fin n) × (Fin n × Fin n)} (h : x ∈ cc G) : ce2 x ∈ edges G :=
  mem_edges.2 (mem_cc.1 h).2.2.1

theorem cc_matched {x : (Fin n × Fin n) × (Fin n × Fin n)} (h : x ∈ cc G) : Matched ({ce1 x, ce2 x} : Finset _) := by
  have ap := cc_apart h
  intro e he f hf ne
  rw [mem_insert, mem_singleton] at he hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  exacts [absurd rfl ne, ap, ⟨ap.1.symm, ap.2.symm⟩, absurd rfl ne]

/-- `V*` for a new row. -/
theorem coll_eq {σ : Perm (Fin n)} (hσ : σ ∈ matchings G) :
    (coll G σ : ℝ) = ∑ x ∈ cc G, if σ (ce1 x).1 = (ce1 x).2 ∧ σ (ce2 x).1 = (ce2 x).2 then (1 : ℝ) else 0 := by
  have m := mem_matchings.1 hσ
  unfold coll cc
  rw [sum_filter, ← sum_boole]
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (σ p.1, σ p.2)]
  · have a := m p.1
    have b := m p.2
    by_cases q1 : p.1 < p.2 <;> by_cases q2 : G p.1 (σ p.2) <;> by_cases q3 : G p.2 (σ p.1) <;>
      simp [ce1, ce2, a, b, q1, q2, q3]
  · intro s _ ne
    have : ¬(σ (ce1 (p, s)).1 = (ce1 (p, s)).2 ∧ σ (ce2 (p, s)).1 = (ce2 (p, s)).2) := fun q =>
      ne (Prod.ext q.1.symm q.2.symm)
    rw [if_neg this, ite_self]
  · exact fun q => absurd (mem_univ _) q

theorem ex_coll : ex G (fun σ => (coll G σ : ℝ)) = ∑ x ∈ cc G, PrS G {ce1 x, ce2 x} := by
  have e : ex G (fun σ => (coll G σ : ℝ)) = ex G fun σ => ∑ x ∈ cc G,
      if σ (ce1 x).1 = (ce1 x).2 ∧ σ (ce2 x).1 = (ce2 x).2 then (1 : ℝ) else 0 := ex_congr fun σ hσ => coll_eq hσ
  rw [e, ex_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold PrS
  exact ex_congr fun σ _ => if_congr (by simp) rfl rfl

/-! ## Counting -/

/-- Ordered pairs `c < d` in a set. -/
theorem card_lt (S : Finset (Fin n)) :
    ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S).card : ℝ) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 := by
  have e : ∀ p : Fin n × Fin n → Prop, ∀ [DecidablePred p], ((univ.filter p).card : ℝ) =
      ∑ c : Fin n, ∑ d : Fin n, if p (c, d) then (1 : ℝ) else 0 := by
    intro p _
    rw [← sum_boole, Fintype.sum_prod_type]
  have swap : ∑ c : Fin n, ∑ d : Fin n, (if c < d ∧ c ∈ S ∧ d ∈ S then (1 : ℝ) else 0) =
      ∑ c : Fin n, ∑ d : Fin n, if d < c ∧ d ∈ S ∧ c ∈ S then (1 : ℝ) else 0 := sum_comm
  have all : ∑ c : Fin n, ∑ d : Fin n, (if c ∈ S ∧ d ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) * S.card := by
    have : ∀ c d : Fin n, (if c ∈ S ∧ d ∈ S then (1 : ℝ) else 0) =
        (if c ∈ S then 1 else 0) * (if d ∈ S then 1 else 0) := fun c d => by split_ifs <;> simp_all
    simp only [this, ← mul_sum, ← sum_mul]
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  have diag : ∑ c : Fin n, ∑ d : Fin n, (if c = d ∧ c ∈ S then (1 : ℝ) else 0) = S.card := by
    have : ∀ c d : Fin n, (if c = d ∧ c ∈ S then (1 : ℝ) else 0) = if c = d then (if c ∈ S then 1 else 0) else 0 :=
      fun c d => by split_ifs <;> simp_all
    simp only [this, sum_ite_eq, mem_univ, if_true]
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  have split : ∀ c d : Fin n, (if c ∈ S ∧ d ∈ S then (1 : ℝ) else 0) =
      (if c < d ∧ c ∈ S ∧ d ∈ S then 1 else 0) + (if d < c ∧ d ∈ S ∧ c ∈ S then 1 else 0) +
        if c = d ∧ c ∈ S then 1 else 0 := by
    intro c d
    rcases lt_trichotomy c d with q | q | q
    · by_cases a : c ∈ S <;> by_cases b : d ∈ S <;> simp [q, q.ne, not_lt.2 q.le, a, b]
    · subst q; by_cases a : c ∈ S <;> simp [a]
    · by_cases a : c ∈ S <;> by_cases b : d ∈ S <;> simp [q, q.ne', not_lt.2 q.le, a, b]
  simp only [split, sum_add_distrib] at all
  rw [diag, ← swap] at all
  rw [e]
  linarith

/-- The codegree of two columns. -/
def cd (G : Fin n → Fin n → Prop) [DecidableRel G] (c d : Fin n) : ℕ := (fC G c ∩ fC G d).card

theorem card_diff (h : IsHost G n t) (c d : Fin n) :
    ((univ.filter fun s => G c s ∧ ¬G d s).card : ℝ) = t - cd G c d := by
  have e : (univ.filter fun s => G c s ∧ ¬G d s) = fC G d \ fC G c := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_fC, not_not]; exact and_comm
  have k := card_sdiff_add_card_inter (fC G d) (fC G c)
  rw [h.col, inter_comm] at k
  rw [e]
  have : ((fC G d \ fC G c).card : ℝ) + cd G c d = t := by exact_mod_cast k
  linarith

/-- Sum over the pairs of columns `c < d`. -/
theorem card_cc (h : IsHost G n t) :
    ((cc G).card : ℝ) = ∑ p : Fin n × Fin n, if p.1 < p.2 then ((t : ℝ) - cd G p.1 p.2) ^ 2 else 0 := by
  unfold cc
  rw [← sum_boole, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with q
  · have e : ∀ s : Fin n × Fin n, (if p.1 < p.2 ∧ (G p.1 s.1 ∧ ¬G p.2 s.1) ∧ (G p.2 s.2 ∧ ¬G p.1 s.2) then (1 : ℝ) else 0) =
        (if G p.1 s.1 ∧ ¬G p.2 s.1 then 1 else 0) * (if G p.2 s.2 ∧ ¬G p.1 s.2 then 1 else 0) := by
      intro s
      by_cases a : G p.1 s.1 ∧ ¬G p.2 s.1 <;> by_cases b : G p.2 s.2 ∧ ¬G p.1 s.2 <;> simp [q, a, b]
    rw [sum_congr rfl fun s _ => e s, Fintype.sum_prod_type]
    refine (sum_mul_sum univ univ (fun s => if G p.1 s ∧ ¬G p.2 s then (1 : ℝ) else 0)
      (fun s => if G p.2 s ∧ ¬G p.1 s then (1 : ℝ) else 0)).symm.trans ?_
    rw [sum_boole, sum_boole, card_diff h, card_diff h, show cd G p.2 p.1 = cd G p.1 p.2 by
      unfold cd; rw [inter_comm]]
    ring
  · exact sum_eq_zero fun s _ => if_neg fun k => q k.1

theorem squares_eq : (squares G : ℝ) =
    ∑ p : Fin n × Fin n, if p.1 < p.2 then (cd G p.1 p.2 : ℝ) * ((cd G p.1 p.2 : ℝ) - 1) / 2 else 0 := by
  unfold squares
  rw [← sum_boole, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with q
  · unfold cd
    rw [← card_lt, ← sum_boole]
    refine sum_congr rfl fun s _ => if_congr ?_ rfl rfl
    simp only [mem_inter, mem_fC]
    tauto
  · exact sum_eq_zero fun s _ => if_neg fun k => q k.1

theorem sum_cd (h : IsHost G n t) :
    ∑ p : Fin n × Fin n, (if p.1 < p.2 then (cd G p.1 p.2 : ℝ) else 0) = n * ((t : ℝ) * ((t : ℝ) - 1) / 2) := by
  have e : ∀ p : Fin n × Fin n, (if p.1 < p.2 then (cd G p.1 p.2 : ℝ) else 0) =
      ∑ s : Fin n, if p.1 < p.2 ∧ p.1 ∈ fS G s ∧ p.2 ∈ fS G s then (1 : ℝ) else 0 := by
    intro p
    split_ifs with q
    · unfold cd
      rw [sum_boole]
      congr 2
      ext s; simp [mem_fC, mem_fS, q]
    · exact (sum_eq_zero fun s _ => if_neg fun k => q k.1).symm
  rw [sum_congr rfl fun p _ => e p, sum_comm]
  have each : ∀ s : Fin n, ∑ p : Fin n × Fin n, (if p.1 < p.2 ∧ p.1 ∈ fS G s ∧ p.2 ∈ fS G s then (1 : ℝ) else 0) =
      (t : ℝ) * ((t : ℝ) - 1) / 2 := fun s => by rw [sum_boole, card_lt, h.sym]
  rw [sum_congr rfl fun s _ => each s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Identity (4)**, with `W = 2 |cc|`. -/
theorem two_card_cc (h : IsHost G n t) : 2 * ((cc G).card : ℝ) =
    (n : ℝ) ^ 2 * (t : ℝ) ^ 2 - 2 * n * (t : ℝ) ^ 3 + 2 * n * (t : ℝ) ^ 2 - n * t + 4 * squares G := by
  have pairs : ∑ p : Fin n × Fin n, (if p.1 < p.2 then (1 : ℝ) else 0) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have := card_lt (univ : Finset (Fin n))
    simpa using this
  have e : ∀ p : Fin n × Fin n, 2 * (if p.1 < p.2 then ((t : ℝ) - cd G p.1 p.2) ^ 2 else 0) =
      2 * (t : ℝ) ^ 2 * (if p.1 < p.2 then 1 else 0) - (4 * t - 2) * (if p.1 < p.2 then (cd G p.1 p.2 : ℝ) else 0) +
        4 * (if p.1 < p.2 then (cd G p.1 p.2 : ℝ) * ((cd G p.1 p.2 : ℝ) - 1) / 2 else 0) := by
    intro p; split_ifs <;> ring
  rw [card_cc h, mul_sum, sum_congr rfl fun p _ => e p, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, pairs, sum_cd h, ← squares_eq]
  ring

theorem card_cc_le (G : Fin n → Fin n → Prop) [DecidableRel G] : ((cc G).card : ℝ) ≤ (n : ℝ) ^ 4 := by
  have : (cc G).card ≤ n * n * (n * n) := (card_le_univ _).trans (by simp)
  have e : (n : ℝ) ^ 4 = n * n * (n * n) := by ring
  rw [e]; exact_mod_cast this

theorem squares_le (G : Fin n → Fin n → Prop) [DecidableRel G] : (squares G : ℝ) ≤ (n : ℝ) ^ 4 := by
  have : squares G ≤ n * n * (n * n) := (card_le_univ _).trans (by simp)
  have e : (n : ℝ) ^ 4 = n * n * (n * n) := by ring
  rw [e]; exact_mod_cast this

/-! ## The conditional mean -/

theorem coef_cc (q : ℝ) {x : (Fin n × Fin n) × (Fin n × Fin n)} (hx : x ∈ cc G) :
    coef G q {ce1 x, ce2 x} = q - 1 := by
  have ap := cc_apart hx
  have ne : ce1 x ≠ ce2 x := fun k => ap.1 (by rw [k])
  obtain ⟨-, h2, h3⟩ := mem_cc.1 hx
  have u12 : ¬G (ce1 x).1 (ce2 x).2 := h3.2
  have u21 : ¬G (ce2 x).1 (ce1 x).2 := h2.2
  have eF2 : eF G {ce1 x, ce2 x} = 2 := by
    unfold eF
    have s : (({ce1 x, ce2 x} : Finset _) ×ˢ ({ce1 x, ce2 x} : Finset _)).filter
        (fun p => p.1 ≠ p.2 ∧ ¬G p.1.1 p.2.2) = {(ce1 x, ce2 x), (ce2 x, ce1 x)} := by
      ext p
      obtain ⟨a, b⟩ := p
      simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hne, -⟩
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hne
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact absurd (ha.trans hb.symm) hne
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb]
        · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, ne, u12⟩
        · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, ne.symm, u21⟩
    rw [s, card_pair fun k => ne (congrArg Prod.fst k)]
  unfold coef
  rw [eF2, card_pair ne]
  push_cast; ring

/-- `E V*` under `Reg`. The hypothesis `exp` is the second part of `Expansion` for this host. -/
theorem abs_ex_coll_sub {C R : ℝ} (hn : 1000 ≤ n) (ht : 1000 * t ≤ n) (C0 : 0 ≤ C) (R0 : 0 ≤ R)
    (exp : ∀ S ⊆ edges G, Matched S → S.card ≤ 8 →
      |((n : ℝ) - t) ^ S.card * PrS G S - 1 - coef G ((t : ℝ) / n) S / ((n : ℝ) - t)| ≤ C * (R / (n : ℝ) ^ 2)) :
    |ex G (fun σ => (coll G σ : ℝ)) - (cc G).card * (1 - 1 / n) / ((n : ℝ) - t) ^ 2| ≤ 4 * C * R := by
  have n1 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have tn : 1000 * (t : ℝ) ≤ n := by exact_mod_cast ht
  have n0 : (0 : ℝ) < n := by linarith
  set j := (n : ℝ) - t with hj
  have j1 : (n : ℝ) / 2 ≤ j := by rw [hj]; linarith
  have j0 : 0 < j := by linarith
  have inv : 1 / j ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos j0 2) (pow_pos n0 2)]
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n / 2) j1 2
    nlinarith only [this]
  have each : ∀ x ∈ cc G, |PrS G {ce1 x, ce2 x} - 1 / j ^ 2 * (1 - 1 / n)| ≤
      4 / (n : ℝ) ^ 2 * (C * (R / (n : ℝ) ^ 2)) := by
    intro x hx
    have ap := cc_apart hx
    have ne : ce1 x ≠ ce2 x := fun k => ap.1 (by rw [k])
    have r := exp {ce1 x, ce2 x} (insert_subset (ce1_mem hx) (singleton_subset_iff.2 (ce2_mem hx))) (cc_matched hx)
      (by rw [card_pair ne]; norm_num)
    rw [card_pair ne, coef_cc _ hx] at r
    have q : ((t : ℝ) / n - 1) / j = -(1 / n) := by
      have := j0.ne'
      field_simp
      rw [hj]; ring
    rw [q] at r
    have key : PrS G {ce1 x, ce2 x} - 1 / j ^ 2 * (1 - 1 / n) =
        1 / j ^ 2 * (j ^ 2 * PrS G {ce1 x, ce2 x} - 1 - -(1 / n)) := by
      have := j0.ne'
      field_simp
      ring
    rw [key, abs_mul, abs_of_nonneg (show 0 ≤ 1 / j ^ 2 by positivity)]
    exact mul_le_mul inv r (abs_nonneg _) (by positivity)
  have sum : ex G (fun σ => (coll G σ : ℝ)) - (cc G).card * (1 - 1 / n) / j ^ 2 =
      ∑ x ∈ cc G, (PrS G {ce1 x, ce2 x} - 1 / j ^ 2 * (1 - 1 / n)) := by
    rw [ex_coll, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_cc_le G) (by positivity)).trans (le_of_eq ?_)
  field_simp

end Intercalates
