module

public import Intercalates.Opposite.Conc

@[expose] public section

/-!
# Lemma 9, second part: the mean of `V^A`; `StepOpposite`

A pair `{c, d}` of columns counted by `V^i` gives the rows `k, l` with `M_k c = M_i d`, `M_l d = M_i c`: a motif with the
four coloured edges `(i, c s'), (i, d s), (k, c s), (l, d s')`, `k, l ≠ i`, `k = l` allowed.
-/

namespace Intercalates.Opposite

open Finset Equiv
open Intercalates Intercalates.Cov

variable {n t : ℕ} {A : Finset ℕ} {h : List (Perm (Fin n))}

/-- Rows `(i, (k, l))`. -/
def rowsV (A : Finset ℕ) (t : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  (At A t ×ˢ (range t ×ˢ range t)).filter fun q => q.2.1 ≠ q.1 ∧ q.2.2 ≠ q.1

/-- Columns `(c, d)`, `c < d`, and symbols `(s, s')`, `s ≠ s'`. -/
def cellsV (n : ℕ) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (univ.filter fun p => p.1 < p.2) ×ˢ (univ.filter fun s => s.1 ≠ s.2)

abbrev IV (n t : ℕ) (A : Finset ℕ) : Finset ((ℕ × (ℕ × ℕ)) × ((Fin n × Fin n) × (Fin n × Fin n))) :=
  rowsV A t ×ˢ cellsV n

def HV (p : (ℕ × (ℕ × ℕ)) × ((Fin n × Fin n) × (Fin n × Fin n))) : Finset (Cons n) :=
  {(p.1.1, (p.2.1.1, p.2.2.2)), (p.1.1, (p.2.1.2, p.2.2.1)), (p.1.2.1, (p.2.1.1, p.2.2.1)),
    (p.1.2.2, (p.2.1.2, p.2.2.2))}

theorem mem_IV {p : (ℕ × (ℕ × ℕ)) × ((Fin n × Fin n) × (Fin n × Fin n))} : p ∈ IV n t A ↔
    ((p.1.1 < t ∧ p.1.1 ∈ A) ∧ (p.1.2.1 < t ∧ p.1.2.2 < t) ∧ p.1.2.1 ≠ p.1.1 ∧ p.1.2.2 ≠ p.1.1) ∧
      p.2.1.1 < p.2.1.2 ∧ p.2.2.1 ≠ p.2.2.2 := by
  simp only [IV, rowsV, cellsV, mem_product, mem_filter, mem_At, mem_range, mem_univ, true_and]
  tauto

theorem mem_HV {p : (ℕ × (ℕ × ℕ)) × ((Fin n × Fin n) × (Fin n × Fin n))} {c : Cons n} : c ∈ HV p ↔
    c = (p.1.1, (p.2.1.1, p.2.2.2)) ∨ c = (p.1.1, (p.2.1.2, p.2.2.1)) ∨ c = (p.1.2.1, (p.2.1.1, p.2.2.1)) ∨
      c = (p.1.2.2, (p.2.1.2, p.2.2.2)) := by simp [HV]

theorem motif_V {p : (ℕ × (ℕ × ℕ)) × ((Fin n × Fin n) × (Fin n × Fin n))} (hp : p ∈ IV n t A) :
    Compat (HV p) ∧ (HV p).card = 4 ∧ (∀ k, ((HV p).filter fun c => c.1 = k).card ≤ 2) ∧ ∀ c ∈ HV p, c.1 < t := by
  obtain ⟨⟨⟨i1, -⟩, ⟨k1, l1⟩, ki, li⟩, cd, ss⟩ := mem_IV.1 hp
  obtain ⟨⟨i, k, l⟩, ⟨c, d⟩, s, s'⟩ := p
  simp only at i1 k1 l1 ki li cd ss
  have cd' := cd.ne
  refine ⟨?_, ?_, fun m => ?_, fun x hx => ?_⟩
  · intro x hx y hy ne
    rcases mem_HV.1 hx with rfl | rfl | rfl | rfl <;> rcases mem_HV.1 hy with rfl | rfl | rfl | rfl <;>
      simp_all [Apart, Ne.symm, eq_comm]
  · unfold HV
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [cd']
    · simp [ki.symm, li.symm]
    · simp [cd', ki.symm, li.symm]
  · by_cases q : m = i
    · refine le_trans (card_le_card (t := {(i, (c, s')), (i, (d, s))}) fun x hx => ?_) card_le_two
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      rcases mem_HV.1 h1 with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd (h2.trans q) ki
      · exact absurd (h2.trans q) li
    · refine le_trans (card_le_card (t := {(k, (c, s)), (l, (d, s'))}) fun x hx => ?_) card_le_two
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      rcases mem_HV.1 h1 with rfl | rfl | rfl | rfl
      · exact absurd h2.symm q
      · exact absurd h2.symm q
      · simp
      · simp
  · rcases mem_HV.1 hx with rfl | rfl | rfl | rfl
    exacts [i1, i1, k1, l1]

theorem holds_HV {p : (ℕ × (ℕ × ℕ)) × ((Fin n × Fin n) × (Fin n × Fin n))} : (∀ c ∈ HV p, Holds c h) ↔
    row h p.1.1 p.2.1.1 = p.2.2.2 ∧ row h p.1.1 p.2.1.2 = p.2.2.1 ∧ row h p.1.2.1 p.2.1.1 = p.2.2.1 ∧
      row h p.1.2.2 p.2.1.2 = p.2.2.2 := by
  simp only [HV, forall_mem_insert, mem_singleton, forall_eq, Holds]

/-- `V^A` is the number of motifs. -/
theorem VA_eq_motif (hh : Rect h) (hl : h.length = t) : VA A h = (motif (IV n t A) HV h : ℝ) := by
  classical
  set T := (At A t ×ˢ (univ : Finset (Fin n × Fin n))).filter fun q => q.2.1 < q.2.2 ∧
    ¬hostG h q.2.1 (row h q.1 q.2.2) ∧ ¬hostG h q.2.2 (row h q.1 q.2.1) with hT
  have cT : (T.card : ℝ) = VA A h := by
    rw [hT, card_filter, sum_product]
    unfold VA coll
    rw [hl]
    push_cast
    exact sum_congr rfl fun i _ => by rw [← sum_boole]
  rw [← cT]
  unfold motif
  norm_cast
  symm
  refine card_bij (fun p _ => (p.1.1, p.2.1)) (fun p hp => ?_) (fun p hp q hq e => ?_) (fun x hx => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨⟨i1, ⟨k1, l1⟩, -, -⟩, cd, -⟩ := mem_IV.1 h1
    obtain ⟨e1, e2, e3, e4⟩ := holds_HV.1 h2
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_At.2 i1, mem_univ _⟩, cd, ?_, ?_⟩
    · exact not_hostG.2 ⟨row h p.1.2.1, row_mem (by rw [hl]; exact k1), by
        show row h p.1.2.1 p.2.1.1 = row h p.1.1 p.2.1.2; rw [e3, e2]⟩
    · exact not_hostG.2 ⟨row h p.1.2.2, row_mem (by rw [hl]; exact l1), by
        show row h p.1.2.2 p.2.1.2 = row h p.1.1 p.2.1.1; rw [e4, e1]⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_filter.1 hq
    obtain ⟨⟨-, ⟨k1, l1⟩, -, -⟩, -⟩ := mem_IV.1 h1
    obtain ⟨⟨-, ⟨k2, l2⟩, -, -⟩, -⟩ := mem_IV.1 h3
    obtain ⟨a1, a2, a3, a4⟩ := holds_HV.1 h2
    obtain ⟨b1, b2, b3, b4⟩ := holds_HV.1 h4
    obtain ⟨⟨i, k, l⟩, ⟨c, d⟩, s, s'⟩ := p
    obtain ⟨⟨i', k', l'⟩, ⟨c', d'⟩, r, r'⟩ := q
    simp only [Prod.mk.injEq] at e a1 a2 a3 a4 b1 b2 b3 b4 k1 l1 k2 l2
    obtain ⟨rfl, rfl, rfl⟩ := e
    have es' : s' = r' := a1.symm.trans b1
    have es : s = r := a2.symm.trans b2
    have ek : k = k' := by
      by_contra ne
      exact row_ne hh (by rw [hl]; exact k1) (by rw [hl]; exact k2) ne c (a3.trans (es.trans b3.symm))
    have el : l = l' := by
      by_contra ne
      exact row_ne hh (by rw [hl]; exact l1) (by rw [hl]; exact l2) ne d (a4.trans (es'.trans b4.symm))
    rw [es, es', ek, el]
  · obtain ⟨h1, cd, u1, u2⟩ := mem_filter.1 hx
    obtain ⟨i, c, d⟩ := x
    have hi := mem_At.1 (mem_product.1 h1).1
    simp only at hi cd u1 u2
    obtain ⟨k, k1, ek⟩ := exists_row u1
    obtain ⟨l, l1, el⟩ := exists_row u2
    rw [hl] at k1 l1
    have ki : k ≠ i := fun q => cd.ne ((row h i).injective (q ▸ ek))
    have li : l ≠ i := fun q => cd.ne' ((row h i).injective (q ▸ el))
    have ss : row h i d ≠ row h i c := fun q => cd.ne' ((row h i).injective q)
    exact ⟨((i, (k, l)), ((c, d), (row h i d, row h i c))), mem_filter.2 ⟨mem_IV.2 ⟨⟨hi, ⟨k1, l1⟩, ki, li⟩, cd, ss⟩,
      holds_HV.2 ⟨rfl, rfl, ek, el⟩⟩, rfl⟩

theorem card_IV (n t : ℕ) (A : Finset ℕ) : ((IV n t A).card : ℝ) =
    aA A t * ((t : ℝ) - 1) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2 * ((n : ℝ) * ((n : ℝ) - 1))) := by
  have rows : ((rowsV A t).card : ℝ) = aA A t * ((t : ℝ) - 1) ^ 2 := by
    have each : ∀ i ∈ At A t, (∑ q ∈ range t ×ˢ range t, if q.1 ≠ i ∧ q.2 ≠ i then (1 : ℝ) else 0) =
        ((t : ℝ) - 1) ^ 2 := by
      intro i hi
      have it := (mem_At.1 hi).1
      have e : (range t ×ˢ range t).filter (fun q => q.1 ≠ i ∧ q.2 ≠ i) = (range t).erase i ×ˢ (range t).erase i := by
        ext q; simp only [mem_filter, mem_product, mem_erase]; tauto
      rw [sum_boole, e, card_product, card_erase_of_mem (mem_range.2 it), card_range, Nat.cast_mul,
        Nat.cast_sub (by omega), Nat.cast_one, sq]
    unfold rowsV
    rw [← sum_boole, sum_product, sum_congr rfl each, sum_const, nsmul_eq_mul]
    rfl
  have c1 : ((univ.filter fun p : Fin n × Fin n => p.1 < p.2).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have := card_lt (univ : Finset (Fin n))
    simpa using this
  have c2 : ((univ.filter fun s : Fin n × Fin n => s.1 ≠ s.2).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have e : (univ.filter fun s : Fin n × Fin n => s.1 ≠ s.2) = (univ : Finset (Fin n)).offDiag := by
      ext s; simp
    rw [e, offDiag_card, card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]
    ring
  unfold IV cellsV
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul, rows, c1, c2]

/-- **Lemma 9**, second part. -/
theorem mean_V (hM : MotifMoment) : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A : Finset ℕ, ∀ t ≤ n / 1000,
    |(qKern n).E t (VA A) [] - aA A t * (t : ℝ) ^ 2 / 2| ≤ C * (aA A t * ((t : ℝ) + 1)) := by
  obtain ⟨C₀, n₀, mot⟩ := hM
  set C := max C₀ 0 with hC
  have C0 : 0 ≤ C := le_max_right _ _
  refine ⟨C + 2, max n₀ 1000, fun n hn A t ht => ?_⟩
  have n1000 : 1000 ≤ n := le_trans (le_max_right _ _) hn
  have tn : 1000 * t ≤ n := by omega
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have n0 : (0 : ℝ) < n := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have t1 : (t : ℝ) + 1 ≤ n := by exact_mod_cast (show t + 1 ≤ n by omega)
  have a0 := aA_nonneg A t
  have r := (mot n (le_trans (le_max_left _ _) hn) t tn _ (IV n t A) HV 4 (by norm_num) (fun p hp => motif_V hp)
    (IV n t A).card (Nat.cast_nonneg _) (fun h _ _ i _ _ => by exact_mod_cast card_filter_le _ _)).1
  have e : (qKern n).E t (VA A) [] = (qKern n).E t (fun h => (motif (IV n t A) HV h : ℝ)) [] :=
    E_congr_rect (T := t) (by omega) t [] rect_nil (by simp) fun l hl rl => VA_eq_motif rl (by simpa using hl)
  rw [← e] at r
  set a := aA A t with ha
  set I := ((IV n t A).card : ℝ) / (n : ℝ) ^ 4 with hI
  set u := 1 - 1 / (n : ℝ) with hu
  have Ie : I = a * ((t : ℝ) - 1) ^ 2 * u ^ 2 / 2 := by
    rw [hI, card_IV, hu, ← ha]; field_simp
  have in0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have in1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one n0]; exact n1
  have u0 : 0 ≤ u ^ 2 := sq_nonneg _
  have u1 : u ^ 2 ≤ 1 := pow_le_one₀ (by rw [hu]; linarith) (by rw [hu]; linarith)
  have u2 : 1 - 2 / (n : ℝ) ≤ u ^ 2 := by
    have : u ^ 2 = 1 - 2 / (n : ℝ) + (1 / (n : ℝ)) ^ 2 := by rw [hu]; ring
    rw [this]; linarith [sq_nonneg (1 / (n : ℝ))]
  have I0 : 0 ≤ I := by rw [Ie]; positivity
  have b1 : C₀ / n * I ≤ C * (a * ((t : ℝ) + 1)) := by
    have h1 : C₀ / n * I ≤ C / n * I :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) n0.le) I0
    have h2 : I ≤ a * ((t : ℝ) + 1) ^ 2 := by
      have h3 : ((t : ℝ) - 1) ^ 2 * u ^ 2 ≤ ((t : ℝ) + 1) ^ 2 * 1 :=
        mul_le_mul (by nlinarith) u1 u0 (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 a0
      have h5 : 0 ≤ a * ((t : ℝ) + 1) ^ 2 := by positivity
      rw [Ie]; linarith
    have h3 : a * ((t : ℝ) + 1) ^ 2 ≤ a * ((t : ℝ) + 1) * n := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left t1 (by positivity)
    refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)).trans (le_of_eq ?_))
    field_simp
  have b2 : |I - a * (t : ℝ) ^ 2 / 2| ≤ 2 * (a * ((t : ℝ) + 1)) := by
    have up : ((t : ℝ) - 1) ^ 2 * u ^ 2 ≤ (t : ℝ) ^ 2 + 1 := by
      have : ((t : ℝ) - 1) ^ 2 * u ^ 2 ≤ ((t : ℝ) - 1) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) u1
      nlinarith
    have lo : (t : ℝ) ^ 2 - 4 * (t + 1) ≤ ((t : ℝ) - 1) ^ 2 * u ^ 2 := by
      have h1 : ((t : ℝ) - 1) ^ 2 * (1 - 2 / n) ≤ ((t : ℝ) - 1) ^ 2 * u ^ 2 :=
        mul_le_mul_of_nonneg_left u2 (sq_nonneg _)
      have h2 : ((t : ℝ) - 1) ^ 2 * (2 / n) ≤ 2 * (t + 1) := by
        have h3 : ((t : ℝ) - 1) ^ 2 ≤ (t + 1) * n := by nlinarith
        refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
        field_simp
      nlinarith
    have e2 : I - a * (t : ℝ) ^ 2 / 2 = a * ((((t : ℝ) - 1) ^ 2 * u ^ 2 - (t : ℝ) ^ 2) / 2) := by rw [Ie]; ring
    rw [e2, abs_mul, abs_of_nonneg a0, show 2 * (a * ((t : ℝ) + 1)) = a * (2 * (t + 1)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ a0
    rw [abs_le]; constructor <;> linarith
  have e3 : (qKern n).E t (VA A) [] - a * (t : ℝ) ^ 2 / 2 = ((qKern n).E t (VA A) [] - I) + (I - a * (t : ℝ) ^ 2 / 2) := by
    ring
  rw [e3]
  refine (abs_add_le _ _).trans ((add_le_add (r.trans b1) b2).trans (le_of_eq (by ring)))

theorem stepOpposite : StepOpposite := by
  intro hExp hVar hReg hMot hCod hCol hSq hAny
  obtain ⟨C₁, n₁, h1⟩ := conc hExp hVar hReg hCod hCol hSq hAny
  obtain ⟨C₂, n₂, h2⟩ := mean_V hMot
  refine ⟨max C₁ C₂, max n₁ n₂, fun n hn A => ⟨?_, fun t ht => ?_⟩⟩
  · obtain ⟨v, hv⟩ := h1 n (le_trans (le_max_left _ _) hn) A
    exact ⟨v, fun t ht => (hv t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  · exact (h2 n (le_trans (le_max_right _ _) hn) A t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (aA_nonneg _ _) (by positivity)))

end Intercalates.Opposite
