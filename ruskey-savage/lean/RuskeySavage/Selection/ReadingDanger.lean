module

public import RuskeySavage.Selection.ForestReading

@[expose] public section

/-!
# The early announcements of one vertex along a word (point (iii) of the reading proposition in positions)

`danger`: along every word of positive mass, the probabilities, knowing the strict past, of the letters that
announce a given vertex `z` in an early position add up to at most `m Δ 3 qb`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SForest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex announced by a letter. -/
def annOf : Letter V → Option V
  | some (Sum.inl o) => o.2
  | _ => none

/-- A trial-by-trial sequence of states is a history. -/
lemma hist_of_seq (G : SForest V) (f : State V → Trial V → ℝ) : ∀ (l : List (Trial V)) (σ : ℕ → State V),
    (∀ i (h : i < l.length), ∃ r ∈ G.run (σ i) l[i], r.2.st = σ (i + 1)) →
    ∃ hl, G.Hist (σ 0) hl (σ l.length) ∧
      SForest.total f hl = ∑ i ∈ range l.length, (l[i]?.elim 0 fun e => f (σ i) e) := by
  intro l
  induction l with
  | nil => intro σ _; exact ⟨[], Hist.nil _, by simp [SForest.total]⟩
  | cons e l ih =>
    intro σ h
    obtain ⟨r, hr, e1⟩ := h 0 (by simp)
    obtain ⟨hl, H, t⟩ := ih (fun i => σ (i + 1)) fun i hi => h (i + 1) (by simpa using hi)
    refine ⟨(e, σ 0) :: hl, Hist.cons r hr (e1 ▸ H), ?_⟩
    rw [List.length_cons, sum_range_succ']
    simp only [SForest.total, List.map_cons, List.sum_cons, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.elim_some] at t ⊢
    rw [t, add_comm]

lemma sum_range_blocks (f : ℕ → ℝ) (b : ℕ) : ∀ K : ℕ,
    ∑ t ∈ range (K * b), f t = ∑ i ∈ range K, ∑ s ∈ range b, f (i * b + s) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

variable {F : SForest V} {qb : ℝ} (K : CertFam F qb) (es : List (Trial V)) (m : ℕ) (Δ : ℝ)

/-- The early probability, at position `t`, of the letters announcing `z`. -/
noncomputable def early (z : V) (t : ℕ) (σ : RS V) : ℝ :=
  if t ≠ 0 ∧ (t - 1) % (m + 1) < m then ∑ a, (if annOf a = some z then rk K es m Δ t σ a else 0) else 0

theorem danger (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (qb0 : 0 ≤ qb) (z : V) {w : Fin (rlen es m) → Letter V}
    (hw : 0 < rp K es m Δ w) :
    ∑ t : Fin (rlen es m), early K es m Δ z t (cst (ru m) RS.init w t) ≤ m * Δ * (3 * qb) := by
  set st : ℕ → RS V := fun t => cst (ru m) RS.init w t with hst
  have step : ∀ t (h : t < rlen es m), st (t + 1) = ru m t (st t) (w ⟨t, h⟩) := fun t h =>
    cst_succ (ru m) RS.init w ⟨t, h⟩
  have pos : ∀ t (h : t < rlen es m), 0 < rk K es m Δ t (st t) (w ⟨t, h⟩) := by
    intro t h
    refine lt_of_le_of_ne (rk_nonneg K es m Δ h0 h1 _ _ _) fun c => hw.ne' ?_
    exact prod_eq_zero (mem_univ (⟨t, h⟩ : Fin (rlen es m))) c.symm
  set c0 := (st 1).c with hc0
  have cconst : ∀ t, 1 ≤ t → t ≤ rlen es m → (st t).c = c0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; rfl
    | succ t ht ih =>
      intro le
      rw [step t (by omega), ← ih (by omega)]
      unfold ru
      rw [if_neg (by omega)]
      dsimp only
      split_ifs <;> split <;> rfl
  set σ : ℕ → State V := fun i => (st (1 + i * (m + 1))).s with hσ
  have inside : ∀ i (hi : i < es.length), (st (1 + i * (m + 1))).rev = false →
      (∀ s, s ≤ m → ((st (1 + i * (m + 1) + s)).rev = false ∧ (st (1 + i * (m + 1) + s)).s = σ i) ∨
        ((st (1 + i * (m + 1) + s)).rev = true ∧
          ∃ r ∈ (K.G c0).run (σ i) es[i], r.2.st = (st (1 + i * (m + 1) + s)).s)) ∧
      (st (1 + (i + 1) * (m + 1))).rev = false ∧
      ∃ r ∈ (K.G c0).run (σ i) es[i], r.2.st = σ (i + 1) := by
    intro i hi r0
    have he : es[i]? = some es[i] := List.getElem?_eq_getElem hi
    have lt : ∀ s, s ≤ m → 1 + i * (m + 1) + s < rlen es m := by
      intro s hs
      have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      unfold rlen; omega
    have outc : ∀ s (hs : s ≤ m), (st (1 + i * (m + 1) + s)).rev = false →
        (st (1 + i * (m + 1) + s)).s = σ i → ∀ o, w ⟨_, lt s hs⟩ = some (Sum.inl o) →
        ∃ r ∈ (K.G c0).run (σ i) es[i], r.2.st = o.1 := by
      intro s hs rv sv o ho
      obtain ⟨d, md⟩ := pos_divmod (m := m) (i := i) (s := s) hs
      have p := pos _ (lt s hs)
      rw [ho] at p
      have cc : (st (1 + i * (m + 1) + s)).c = c0 := cconst _ (by omega) (lt s hs).le
      unfold rk at p
      rw [if_neg (by omega), d, md, he] at p
      simp only [rv, Bool.false_eq_true, if_false, sv, cc] at p
      refine (K.G c0).exists_of_pE ?_
      split_ifs at p
      · exact pos_of_mul_pos_right p h0
      · exact p
    have inv : ∀ s, s ≤ m → ((st (1 + i * (m + 1) + s)).rev = false ∧ (st (1 + i * (m + 1) + s)).s = σ i) ∨
        ((st (1 + i * (m + 1) + s)).rev = true ∧
          ∃ r ∈ (K.G c0).run (σ i) es[i], r.2.st = (st (1 + i * (m + 1) + s)).s) := by
      intro s
      induction s with
      | zero => intro _; exact Or.inl ⟨r0, rfl⟩
      | succ s ih =>
        intro hs
        have md := (pos_divmod (m := m) (i := i) (s := s) (by omega)).2
        have e : st (1 + i * (m + 1) + (s + 1)) =
            ru m (1 + i * (m + 1) + s) (st (1 + i * (m + 1) + s)) (w ⟨_, lt s (by omega)⟩) :=
          step _ (lt s (by omega))
        have ne : s ≠ m := by omega
        have t0 : 1 + i * (m + 1) + s ≠ 0 := by omega
        rw [e]
        unfold ru
        rw [if_neg t0]
        simp only [md, if_neg ne]
        have prev := ih (by omega)
        cases hwv : w ⟨_, lt s (by omega)⟩ with
        | none => exact prev
        | some x =>
          rcases x with o | c
          swap
          · exact prev
          rcases prev with ⟨rv, sv⟩ | ⟨rv, -⟩
          · exact Or.inr ⟨rfl, outc s (by omega) rv sv o hwv⟩
          · have p := pos _ (lt s (by omega))
            obtain ⟨d, -⟩ := pos_divmod (m := m) (i := i) (s := s) (by omega)
            unfold rk at p
            rw [if_neg t0, d, he] at p
            simp [rv, hwv] at p
    refine ⟨inv, ?_⟩
    obtain ⟨d, md⟩ := pos_divmod (m := m) (i := i) (s := m) le_rfl
    have t0 : 1 + i * (m + 1) + m ≠ 0 := by omega
    have e : st (1 + (i + 1) * (m + 1)) =
        ru m (1 + i * (m + 1) + m) (st (1 + i * (m + 1) + m)) (w ⟨_, lt m le_rfl⟩) := by
      rw [← step]
      congr 1
      ring
    have fin : (st (1 + (i + 1) * (m + 1))).rev = false := by
      rw [e]
      unfold ru
      rw [if_neg t0]
      simp only [md, if_true]
      rfl
    refine ⟨fin, ?_⟩
    change ∃ r ∈ (K.G c0).run (σ i) es[i], r.2.st = (st (1 + (i + 1) * (m + 1))).s
    rw [e]
    unfold ru
    rw [if_neg t0]
    simp only [md, if_true]
    have p := pos _ (lt m le_rfl)
    rcases inv m le_rfl with ⟨rv, sv⟩ | ⟨rv, ex⟩
    · unfold rk at p
      rw [if_neg t0, d, md, he] at p
      simp only [rv, Bool.false_eq_true, if_false, lt_irrefl] at p
      cases hwv : w ⟨_, lt m le_rfl⟩ with
      | none => rw [hwv] at p; exact absurd p (lt_irrefl 0)
      | some x =>
        rcases x with o | c
        swap
        · rw [hwv] at p; exact absurd p (lt_irrefl 0)
        exact outc m le_rfl rv sv o hwv
    · unfold rk at p
      rw [if_neg t0, d, he] at p
      simp only [rv, if_true] at p
      split_ifs at p with hn
      · rw [hn]; exact ex
      · exact absurd p (lt_irrefl 0)
  have starts : ∀ i, i ≤ es.length → (st (1 + i * (m + 1))).rev = false := by
    intro i
    induction i with
    | zero =>
      intro _
      have e : st (1 + 0 * (m + 1)) = ru m 0 RS.init (w ⟨0, by unfold rlen; omega⟩) := by
        rw [zero_mul, add_zero]
        exact step 0 (by unfold rlen; omega)
      rw [e]
      unfold ru
      rw [if_pos rfl]
      split <;> rfl
    | succ i ih =>
      intro hi
      exact (inside i (by omega) (ih (by omega))).2.1
  have σ0 : σ 0 = SForest.init := by
    have e : st (1 + 0 * (m + 1)) = ru m 0 RS.init (w ⟨0, by unfold rlen; omega⟩) := by
      rw [zero_mul, add_zero]
      exact step 0 (by unfold rlen; omega)
    change (st (1 + 0 * (m + 1))).s = _
    rw [e]
    unfold ru
    rw [if_pos rfl]
    split <;> rfl
  obtain ⟨hl, H, tot⟩ := hist_of_seq (K.G c0) (fun s e => (K.G c0).pAnn s e z) es σ fun i hi =>
    (inside i hi (starts i hi.le)).2.2
  rw [σ0] at H
  have bound : SForest.total (fun s e => (K.G c0).pAnn s e z) hl ≤ 3 * qb := by
    by_cases q : 0 < (K.G c0).q z ∧ (K.G c0).isP z = true
    · exact ((K.G c0).announce_total_le q.1 q.2 H).trans (by linarith [K.q_le c0 z q.2])
    · have zero : ∀ s e, (K.G c0).pAnn s e z = 0 := by
        intro s e
        unfold pAnn
        refine (Dist.ex_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans (by simp [Dist.ex])
        rw [if_neg fun c => q ((K.G c0).ann_run z s e r hr c)]
      have : SForest.total (fun s e => (K.G c0).pAnn s e z) hl = 0 := by
        unfold SForest.total
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        exact zero _ _
      rw [this]; linarith
  -- position by position
  have each : ∀ i, i < es.length → ∀ s, s < m + 1 →
      early K es m Δ z (1 + i * (m + 1) + s) (st (1 + i * (m + 1) + s)) ≤
        if s < m then Δ * (es[i]?.elim 0 fun e => (K.G c0).pAnn (σ i) e z) else 0 := by
    intro i hi s hs
    have he : es[i]? = some es[i] := List.getElem?_eq_getElem hi
    obtain ⟨d, md⟩ := pos_divmod (m := m) (i := i) (s := s) (by omega)
    have t0 : 1 + i * (m + 1) + s ≠ 0 := by omega
    unfold early
    rw [md]
    by_cases sm : s < m
    swap
    · rw [if_neg fun c => sm c.2, if_neg sm]
    rw [if_pos ⟨t0, sm⟩, if_pos sm, he, Option.elim_some]
    have nn : 0 ≤ Δ * (K.G c0).pAnn (σ i) es[i] z := mul_nonneg h0
      (Dist.ex_nonneg ((K.G c0).nn_run _ _) fun _ _ => by split_ifs <;> norm_num)
    have lt : 1 + i * (m + 1) + s < rlen es m := by
      have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      unfold rlen; omega
    have cc : (st (1 + i * (m + 1) + s)).c = c0 := cconst _ (by omega) lt.le
    rcases (inside i hi (starts i hi.le)).1 s (by omega) with ⟨rv, sv⟩ | ⟨rv, -⟩
    swap
    · refine le_of_eq_of_le (sum_eq_zero fun a _ => ?_) nn
      split_ifs with h
      swap
      · rfl
      unfold rk
      rw [if_neg t0, d, he]
      simp only [rv, if_true]
      rw [if_neg]
      intro c
      rw [c] at h
      exact absurd h (by simp [annOf])
    refine le_of_eq ?_
    have rkv : ∀ a, rk K es m Δ (1 + i * (m + 1) + s) (st (1 + i * (m + 1) + s)) a = (match a with
        | none => 1 - Δ
        | some (Sum.inl o) => Δ * (K.G c0).pE (σ i) es[i] o
        | some (Sum.inr _) => 0) := by
      intro a
      unfold rk
      rw [if_neg t0, d, md, he]
      simp only [rv, Bool.false_eq_true, if_false, if_pos sm, sv, cc]
      rcases a with _ | (o | c) <;> rfl
    simp only [rkv]
    rw [sum_letter]
    have a1 : ¬ annOf (V := V) none = some z := by simp [annOf]
    have a2 : ∀ c : Finset V, ¬ annOf (some (Sum.inr c)) = some z := fun c => by simp [annOf]
    have a3 : ∀ o : State V × Option V, annOf (some (Sum.inl o)) = o.2 := fun _ => rfl
    simp only [if_neg a1, if_neg (a2 _), a3, sum_const_zero, add_zero, zero_add]
    have : ∀ o : State V × Option V, (if o.2 = some z then Δ * (K.G c0).pE (σ i) es[i] o else 0) =
        Δ * ((K.G c0).pE (σ i) es[i] o * (if o.2 = some z then 1 else 0)) := by
      intro o
      split_ifs <;> ring
    simp only [this]
    rw [← mul_sum, (K.G c0).sum_pE_mul (σ i) es[i] fun o => if o.2 = some z then 1 else 0]
    rfl
  -- sum over the positions
  rw [Fin.sum_univ_eq_sum_range (fun t => early K es m Δ z t (st t))]
  unfold rlen
  rw [sum_range_succ']
  have z0 : early K es m Δ z 0 (st 0) = 0 := by unfold early; rw [if_neg fun c => c.1 rfl]
  rw [z0, add_zero, sum_range_blocks (fun t => early K es m Δ z (t + 1) (st (t + 1)))]
  refine (sum_le_sum (g := fun i => (m : ℝ) * Δ * (es[i]?.elim 0 fun e => (K.G c0).pAnn (σ i) e z))
    fun i hi => ?_).trans ?_
  · have hi' := mem_range.1 hi
    have e : ∀ s, i * (m + 1) + s + 1 = 1 + i * (m + 1) + s := fun s => by ring
    simp only [e]
    refine (sum_le_sum fun s hs => each i hi' s (mem_range.1 hs)).trans (le_of_eq ?_)
    rw [sum_range_succ, if_neg (lt_irrefl m), add_zero,
      sum_congr rfl fun s hs => if_pos (mem_range.1 hs), sum_const, card_range, nsmul_eq_mul, mul_assoc]
  · rw [← mul_sum, ← tot]
    exact mul_le_mul_of_nonneg_left bound (mul_nonneg (Nat.cast_nonneg _) h0)

end Combined.Draw
