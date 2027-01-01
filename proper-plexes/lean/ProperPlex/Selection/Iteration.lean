module

public import ProperPlex.Selection.Stage

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ}

namespace Stage

variable {s : Stage V E r}

theorem Valid.extend (h : s.Valid C n q A Γ)
    (ht : triples A) (hl : LinearTriples A) (hr : 48 ≤ r)
    {i : Fin r} (hi : i ∉ s.S) {φ : V → ℝ}
    (hφ : restrictedEnergy A (active A s.X) φ ≤ (r : ℝ)^4)
    (hg : ¬Generated C n A Γ s.θ s.S φ) :
    ∃ t : Stage V E r, t.Valid C n q A Γ ∧ s.idx A q < t.idx A q := by
  let Y := newlyReserved A (active A s.X) φ r
  let t : Stage V E r := ⟨insert i s.S, Function.update s.θ i φ,s.X ∪ Y,s.B⟩
  have hx : s.X ⊆ t.X := subset_union_left
  have hidx : s.idx A q < t.idx A q := by
    have hc : t.S.card = s.S.card+1 := card_insert_of_notMem hi
    have he := s.idx_dim A q
    unfold idx
    rw [hc, Nat.succ_mul]
    omega
  refine ⟨t, ⟨h.apart.extend hi hg, ?_, ?_, ?_, ?_, h.included.trans hx⟩, hidx⟩
  · intro j hj
    change energy A (Function.update s.θ i φ j) ≤ _
    rcases mem_insert.mp hj with hji | hj'
    · subst j
      rw [Function.update_self]
      exact full_energy ht hl hr (h.letter_bound hr) hφ
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact h.bounded j hj'
  · intro j hj e he
    change |residual A (Function.update s.θ i φ j) e| ≤ _
    rcases mem_insert.mp hj with hji | hj'
    · subst j
      rw [Function.update_self]
      exact small_on_new r he
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact h.small j hj' e (active_anti hx he)
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add h.letter (few_new ht hr hφ)).trans
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hidx
  · exact h.cell.trans (Nat.mul_le_mul_right _ hidx.le)

theorem Valid.refine_cells (h : s.Valid C n q A Γ)
    (ht : triples A) (hr : 48 ≤ r) (hn : 0 < n)
    (hreg : regular A ρ) (hw : WeightLaw A q w) (hq : q ≤ n) (hρ : ρ ≤ n)
    {U : ℝ} (hb : ¬Stable A q (active A s.X) (retained A s.X s.B) (s.rows A)
      (r^10 : ℝ) U) :
    ∃ t : Stage V E r, t.Valid C n q A Γ ∧ s.idx A q < t.idx A q := by
  obtain ⟨B',_,hB',hrank⟩ := find_exceptions ht hreg hw hq hρ (s.lifts A) hb
  let Y := crowded A n r B'
  let t : Stage V E r := ⟨s.S,s.θ,s.X ∪ Y,B'⟩
  have hx : s.X ⊆ t.X := subset_union_left
  have hidx : s.idx A q < t.idx A q :=
    Nat.add_lt_add_left (hrank t.X hx) _
  have hb' : B'.card ≤ t.idx A q * (16 * n * r^10) := by
    apply hB'.trans
    apply (Nat.add_le_add_right h.cell _).trans
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hidx
  have hy : Y.card ≤ r^21 := crowded_small ht B' hn hr
    (hb'.trans (Nat.mul_le_mul_right _ (t.idx_bound A q hr).le))
  refine ⟨t,⟨h.apart,h.bounded,?_,?_,hb',subset_union_right⟩,hidx⟩
  · exact fun i hi e he => h.small i hi e (active_anti hx he)
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add h.letter hy).trans
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hidx

structure Final (C : ℝ) (n q : ℕ) (A : E → Finset V) (Γ : Gauges A ok)
    (U : ℝ) (s : Stage V E r) : Prop extends Valid C n q A Γ s where
  generated : ∀ φ : V → ℝ, restrictedEnergy A (active A s.X) φ ≤ (r : ℝ)^4 →
    Generated C n A Γ s.θ s.S φ
  stable : Stable A q (active A s.X) (retained A s.X s.B) (s.rows A) (r^10 : ℝ) U

theorem select (ht : triples A) (hl : LinearTriples A) (hr : 48 ≤ r) (hn : 0 < n)
    (hreg : regular A ρ) (hw : WeightLaw A q w) (hq : q ≤ n) (hρ : ρ ≤ n)
    (hp : SmallPacking C c n A Γ) (hs : 2 * n < 2 ^ r) (he : (r : ℝ)^55 ≤ c*n)
    (U : ℝ) : ∃ t : Stage V E r, t.Final C n q A Γ U := by
  obtain ⟨t,ht',hmax⟩ := maximal C n q A Γ hr
  refine ⟨t,ht',?_,?_⟩
  · intro φ hφ
    by_contra hg
    obtain ⟨i,hi⟩ := ht'.free hp hs he
    obtain ⟨s,h,hlt⟩ := ht'.extend ht hl hr hi hφ hg
    exact hlt.not_ge (hmax _ h)
  · by_contra hh
    obtain ⟨s,h,hlt⟩ := ht'.refine_cells ht hr hn hreg hw hq hρ hh
    exact hlt.not_ge (hmax _ h)

end Stage

end

end ProperPlex.Selection
