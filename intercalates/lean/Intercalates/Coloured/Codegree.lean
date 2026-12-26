module

public import Intercalates.Coloured.Motifs

@[expose] public section

/-!
# The estimate (5) on `c_A` (`StepCodegree`)

For an unused cell `e = (c, s)`, `c_A(e)` counts the pairs `(i, l)` of rows and `(d, u)` with `M_i(c) = u`, `M_i(d) = s`,
`M_l(d) = u`: motifs with three coloured edges. Two different present motifs share no coloured edge.
-/

namespace Intercalates.Coloured

open Finset Equiv
open Schedules (Kern)

variable {n t : ℕ}

/-- The motifs counted by `c_A(c, s)`: `((i, l), (d, u))`. -/
def Ic (n t : ℕ) (A : Finset ℕ) (e : Fin n × Fin n) : Finset ((ℕ × ℕ) × (Fin n × Fin n)) :=
  ((At A t ×ˢ range t).filter fun p => p.2 ≠ p.1) ×ˢ (univ.erase e.1 ×ˢ univ.erase e.2)

def Hc (e : Fin n × Fin n) (p : (ℕ × ℕ) × (Fin n × Fin n)) : Finset (Cons n) :=
  {(p.1.1, (e.1, p.2.2)), (p.1.1, (p.2.1, e.2)), (p.1.2, (p.2.1, p.2.2))}

theorem mem_Ic {A : Finset ℕ} {e : Fin n × Fin n} {p : (ℕ × ℕ) × (Fin n × Fin n)} :
    p ∈ Ic n t A e ↔ ((p.1.1 < t ∧ p.1.1 ∈ A) ∧ p.1.2 < t ∧ p.1.2 ≠ p.1.1) ∧ p.2.1 ≠ e.1 ∧ p.2.2 ≠ e.2 := by
  simp only [Ic, mem_product, mem_filter, mem_At, mem_range, mem_erase, mem_univ, and_true]
  tauto

theorem motif_c (A : Finset ℕ) (e : Fin n × Fin n) :
    ∀ p ∈ Ic n t A e, Compat (Hc e p) ∧ (Hc e p).card = 3 ∧ (∀ k, ((Hc e p).filter fun c => c.1 = k).card ≤ 2) ∧
      ∀ c ∈ Hc e p, c.1 < t := by
  intro p hp
  obtain ⟨⟨⟨it, -⟩, lt, li⟩, dc, us⟩ := mem_Ic.1 hp
  refine ⟨fun a ha b hb ne => ?_, ?_, fun k => ?_, fun c hc => ?_⟩
  · simp only [Hc, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl ne
    · exact ⟨fun _ => ⟨dc.symm, us⟩, fun q => absurd rfl q⟩
    · exact ⟨fun q => absurd q.symm li, fun _ q => dc (congrArg Prod.fst q).symm⟩
    · exact ⟨fun _ => ⟨dc, us.symm⟩, fun q => absurd rfl q⟩
    · exact absurd rfl ne
    · exact ⟨fun q => absurd q.symm li, fun _ q => us (congrArg Prod.snd q).symm⟩
    · exact ⟨fun q => absurd q li, fun _ q => dc (Prod.ext_iff.1 q).1⟩
    · exact ⟨fun q => absurd q li, fun _ q => us (Prod.ext_iff.1 q).2⟩
    · exact absurd rfl ne
  · unfold Hc
    rw [card_insert_of_notMem, card_pair]
    · exact fun q => li (congrArg Prod.fst q).symm
    · simp only [mem_insert, mem_singleton, not_or, Prod.mk.injEq, not_and]
      exact ⟨fun _ q => absurd q dc.symm, fun q => absurd q.symm li⟩
  · by_cases q : k = p.1.1
    · refine le_trans (card_le_card (t := {(p.1.1, (e.1, p.2.2)), (p.1.1, (p.2.1, e.2))}) fun c hc => ?_) card_le_two
      obtain ⟨hc, cr⟩ := mem_filter.1 hc
      simp only [Hc, mem_insert, mem_singleton] at hc ⊢
      rcases hc with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, absurd (cr.trans q) li]
    · refine le_trans (card_le_card (t := {(p.1.2, (p.2.1, p.2.2))}) fun c hc => ?_) (by simp)
      obtain ⟨hc, cr⟩ := mem_filter.1 hc
      simp only [Hc, mem_insert, mem_singleton] at hc ⊢
      rcases hc with rfl | rfl | rfl
      exacts [absurd cr.symm q, absurd cr.symm q, rfl]
  · simp only [Hc, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    exacts [it, it, lt]

theorem sat_c {e : Fin n × Fin n} {h : List (Perm (Fin n))} {p : (ℕ × ℕ) × (Fin n × Fin n)}
    (sat : ∀ c ∈ Hc e p, Holds c h) : row h p.1.1 e.1 = p.2.2 ∧ row h p.1.1 p.2.1 = e.2 ∧ row h p.1.2 p.2.1 = p.2.2 := by
  refine ⟨sat (p.1.1, (e.1, p.2.2)) ?_, sat (p.1.1, (p.2.1, e.2)) ?_, sat (p.1.2, (p.2.1, p.2.2)) ?_⟩ <;> simp [Hc]

/-- A present motif is determined by its first row. -/
theorem det_c {A : Finset ℕ} {e : Fin n × Fin n} {h : List (Perm (Fin n))} (hh : Rect h) (hl : h.length = t)
    {p q : (ℕ × ℕ) × (Fin n × Fin n)} (hp : p ∈ Ic n t A e) (hq : q ∈ Ic n t A e) (sp : ∀ c ∈ Hc e p, Holds c h)
    (sq : ∀ c ∈ Hc e q, Holds c h) (i : p.1.1 = q.1.1) : p = q := by
  obtain ⟨a1, a2, a3⟩ := sat_c sp
  obtain ⟨b1, b2, b3⟩ := sat_c sq
  have u : p.2.2 = q.2.2 := by rw [← a1, ← b1, i]
  have d : p.2.1 = q.2.1 := (row h p.1.1).injective (by rw [a2, i, b2])
  have l : p.1.2 = q.1.2 := by
    by_contra ne
    exact row_ne hh (hl ▸ (mem_Ic.1 hp).1.2.1) (hl ▸ (mem_Ic.1 hq).1.2.1) ne p.2.1 (by rw [a3, d, b3, u])
  exact Prod.ext (Prod.ext i l) (Prod.ext d u)

/-- On an unused cell, `c_A` is a number of motifs. -/
theorem cA_eq_motif {A : Finset ℕ} {e : Fin n × Fin n} {h : List (Perm (Fin n))} (hh : Rect h) (hl : h.length = t)
    (g : hostG h e.1 e.2) : cA A h e = motif (Ic n t A e) (Hc e) h := by
  symm
  unfold motif cA
  refine card_bij (fun p _ => p.1.1) (fun p hp => ?_) (fun p hp q hq i => ?_) (fun i hi => ?_)
  · obtain ⟨m, sat⟩ := mem_filter.1 hp
    obtain ⟨⟨⟨it, iA⟩, lt, -⟩, -⟩ := mem_Ic.1 m
    obtain ⟨s1, s2, s3⟩ := sat_c sat
    refine mem_filter.2 ⟨mem_At.2 ⟨hl ▸ it, iA⟩, ?_⟩
    have d : (row h p.1.1).symm e.2 = p.2.1 := by rw [symm_apply_eq, s2]
    rw [d, s1, ← s3]
    exact row_used (hl ▸ lt) _
  · obtain ⟨mp, sp⟩ := mem_filter.1 hp
    obtain ⟨mq, sq⟩ := mem_filter.1 hq
    exact det_c hh hl mp mq sp sq i
  · obtain ⟨hi, f⟩ := mem_filter.1 hi
    obtain ⟨il, iA⟩ := mem_At.1 hi
    obtain ⟨l, ll, el⟩ := exists_row f
    set d := (row h i).symm e.2 with hd
    have di : row h i d = e.2 := by rw [hd, apply_symm_apply]
    have us : row h i e.1 ≠ e.2 := fun q => row_used il e.1 (q ▸ g)
    have dc : d ≠ e.1 := fun q => us (by rw [← q, di])
    have li : l ≠ i := by
      rintro rfl
      exact us (by rw [← el, di])
    refine ⟨((i, l), (d, row h i e.1)), mem_filter.2 ⟨mem_Ic.2 ⟨⟨⟨hl ▸ il, iA⟩, hl ▸ ll, li⟩, dc, us⟩, fun c hc => ?_⟩,
      rfl⟩
    simp only [Hc, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    exacts [rfl, di, el]

/-- Two different present motifs share no coloured edge. -/
theorem share_c {A : Finset ℕ} {e : Fin n × Fin n} {h : List (Perm (Fin n))} (hl : h.length = t) (hh : Rect h)
    (p : (ℕ × ℕ) × (Fin n × Fin n)) (hp : p ∈ Ic n t A e) (sat : ∀ c ∈ Hc e p, Holds c h) :
    (((Ic n t A e).filter fun p' => (∀ c ∈ Hc e p', Holds c h) ∧ ¬Disjoint (Hc e p) (Hc e p')).card : ℝ) ≤ 1 := by
  have : ((Ic n t A e).filter fun p' => (∀ c ∈ Hc e p', Holds c h) ∧ ¬Disjoint (Hc e p) (Hc e p')) ⊆ {p} := by
    intro q hq
    obtain ⟨mq, sq, nd⟩ := mem_filter.1 hq
    obtain ⟨⟨⟨it, -⟩, -⟩, dc, us⟩ := mem_Ic.1 hp
    obtain ⟨⟨⟨it', -⟩, -⟩, dc', us'⟩ := mem_Ic.1 mq
    rw [mem_singleton]
    refine (det_c hh hl hp mq sat sq ?_).symm
    obtain ⟨a1, -, -⟩ := sat_c sat
    obtain ⟨b1, -, -⟩ := sat_c sq
    obtain ⟨c, c1, c2⟩ := not_disjoint_iff.1 nd
    simp only [Hc, mem_insert, mem_singleton] at c1 c2
    rcases c1 with rfl | rfl | rfl <;> rcases c2 with r | r | r <;> simp only [Prod.mk.injEq] at r
    · exact r.1
    · exact absurd r.2.1.symm dc'
    · exact absurd r.2.1.symm dc'
    · exact absurd r.2.1 dc
    · exact r.1
    · exact absurd r.2.2.symm us'
    · exact absurd r.2.1 dc
    · exact absurd r.2.2 us
    · by_contra ne
      exact row_ne hh (hl ▸ it) (hl ▸ it') ne e.1 (by rw [a1, b1, r.2.2])
  exact_mod_cast (card_le_card this).trans (card_singleton p).le

theorem card_Ic (A : Finset ℕ) (e : Fin n × Fin n) :
    ((Ic n t A e).card : ℝ) = aA A t * ((t : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 := by
  have n1 : 1 ≤ n := by have := e.1.isLt; omega
  have c1 : (((At A t ×ˢ range t).filter fun p => p.2 ≠ p.1).card : ℝ) = aA A t * ((t : ℝ) - 1) := by
    have e1 : ((At A t ×ˢ range t).filter fun p => p.2 ≠ p.1).card = ∑ i ∈ At A t, ((range t).erase i).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [← card_filter, filter_ne']
    have e2 : ∀ i ∈ At A t, (((range t).erase i).card : ℝ) = (t : ℝ) - 1 := fun i hi => by
      have it := (mem_At.1 hi).1
      rw [card_erase_of_mem (mem_range.2 it), card_range, Nat.cast_sub (by omega), Nat.cast_one]
    rw [e1, Nat.cast_sum, sum_congr rfl e2, sum_const, nsmul_eq_mul]
    rfl
  have c2 : ∀ x : Fin n, (((univ : Finset (Fin n)).erase x).card : ℝ) = (n : ℝ) - 1 := fun x => by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub n1, Nat.cast_one]
  unfold Ic
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul, c1, c2, c2]; ring

/-- Proof of `StepCodegree`. -/
theorem stepCodegree : StepCodegree := by
  rintro ⟨C, n₀, hC⟩
  set K := max C 0 with hK
  have K0 : 0 ≤ K := le_max_right _ _
  refine ⟨2 * K + 6, max n₀ 1000, fun n hn A t ht => ?_⟩
  have large : 1000 ≤ n := (le_max_right _ _).trans hn
  have small : 1000 * t ≤ n := by omega
  have hN : (1000 : ℝ) ≤ n := by exact_mod_cast large
  have htN : 1000 * (t : ℝ) ≤ n := by exact_mod_cast small
  have n0 : (0 : ℝ) < n := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have a0 := aA_nonneg A t
  have at' := aA_le A t
  set a := aA A t with ha
  set m : Fin n × Fin n → List (Perm (Fin n)) → ℝ := fun e h => (motif (Ic n t A e) (Hc e) h : ℝ) with hm
  -- one cell
  have one : ∀ e : Fin n × Fin n, (qKern n).E t (fun h => (m e h - a * ((t : ℝ) / n)) ^ 2) [] ≤ (2 * K + 6) * n := by
    intro e
    have v := (hC n ((le_max_left _ _).trans hn) t small _ (Ic n t A e) (Hc e) 3 (by norm_num) (motif_c A e) 1
      zero_le_one fun h hl hh p hp sat => share_c hl hh p hp sat).2
    set μ := ((Ic n t A e).card : ℝ) / (n : ℝ) ^ 3 with hμ
    have μ0 : 0 ≤ μ := by positivity
    have Icard : ((Ic n t A e).card : ℝ) = a * ((t : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 := card_Ic A e
    have aN : a / n ≤ 1 := by rw [div_le_one n0]; linarith
    have aN0 : 0 ≤ a / n := by positivity
    have close : |μ - a * ((t : ℝ) / n)| ≤ 1 := by
      have e1 : μ - a * ((t : ℝ) / n) = -(a / n) * (1 + ((t : ℝ) - 1) * (2 * n - 1) / (n : ℝ) ^ 2) := by
        rw [hμ, Icard]; field_simp; ring
      have aN' : a / n ≤ 1 / 1000 := by rw [div_le_div_iff₀ n0 (by norm_num)]; linarith
      have inner : |1 + ((t : ℝ) - 1) * (2 * n - 1) / (n : ℝ) ^ 2| ≤ 2 := by
        have q : |((t : ℝ) - 1) * (2 * n - 1) / (n : ℝ) ^ 2| ≤ 1 := by
          rw [abs_div, abs_of_pos (pow_pos n0 2), div_le_one (pow_pos n0 2), abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ 2 * n - 1 by linarith)]
          have b : |(t : ℝ) - 1| ≤ n / 2 := by rw [abs_le]; constructor <;> linarith
          refine (mul_le_mul b (show 2 * (n : ℝ) - 1 ≤ 2 * n by linarith) (by linarith) (by positivity)).trans
            (le_of_eq (by ring))
        have := abs_add_le (1 : ℝ) (((t : ℝ) - 1) * (2 * n - 1) / (n : ℝ) ^ 2)
        rw [abs_one] at this
        linarith
      rw [e1, abs_mul, abs_neg, abs_of_nonneg aN0]
      exact (mul_le_mul aN' inner (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have μle : μ ≤ n := by
      have h1 := (abs_le.1 close).2
      have h2 : a * ((t : ℝ) / n) ≤ t := by
        have : a * ((t : ℝ) / n) = a / n * t := by ring
        rw [this]; exact mul_le_of_le_one_left t0 aN
      linarith
    have var : (qKern n).E t (fun h => (m e h - μ) ^ 2) [] ≤ K * n + 2 * n := by
      refine v.trans ?_
      have b1 : C / (n : ℝ) * μ ^ 2 ≤ K / n * (n : ℝ) ^ 2 := mul_le_mul
        (div_le_div_of_nonneg_right (le_max_left _ _) n0.le) (pow_le_pow_left₀ μ0 μle 2) (sq_nonneg _) (by positivity)
      have b2 : K / (n : ℝ) * (n : ℝ) ^ 2 = K * n := by field_simp
      rw [b2] at b1
      linarith
    have split : ∀ h : List (Perm (Fin n)), (m e h - a * ((t : ℝ) / n)) ^ 2 ≤ 2 * (m e h - μ) ^ 2 + 2 := by
      intro h
      have s2 : (μ - a * ((t : ℝ) / n)) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) close 2
        rwa [sq_abs, one_pow] at this
      nlinarith [sq_nonneg ((m e h - μ) - (μ - a * ((t : ℝ) / n)))]
    refine ((qKern n).E_mono fun h _ => split h).trans ?_
    rw [(qKern n).E_add, (qKern n).E_mul, (qKern n).E_const]
    linarith
  -- all cells
  have le : (qKern n).E t (fun h => ∑ e ∈ edges (hostG h), ((cA A h e : ℝ) - a * ((t : ℝ) / n)) ^ 2) [] ≤
      (qKern n).E t (fun h => ∑ e : Fin n × Fin n, (m e h - a * ((t : ℝ) / n)) ^ 2) [] := by
    refine E_mono_rect (by omega) fun h hl hh => ?_
    refine le_trans (le_of_eq (sum_congr rfl fun e he => ?_))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => sq_nonneg _)
    simp only [hm]
    rw [cA_eq_motif hh hl (mem_edges.1 he)]
  refine le.trans ?_
  rw [(qKern n).E_sum]
  refine (sum_le_card_nsmul _ _ _ fun e _ => one e).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end Intercalates.Coloured
