module

public import RuskeySavage.Levels.TestFamily

@[expose] public section

/-!
# What the tests give

When no test fails, every sector has the rows needed for its spectral gap (`rows_of_good`), and there is a square of
links at every place, with any prescribed roles of the three other places (`square_of_good`, the levels theorem (iii)).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ} {k : ℕ}

/-- Parity of a neighbour. -/
lemma evd (i : Fin n) (x : V n) : decide (IsEvenV (fl i x)) = !decide (IsEvenV x) := by
  have h : IsEvenV (fl i x) ↔ ¬ IsEvenV x := CubeParity.even_flip i x
  rw [decide_eq_decide.2 h, decide_not]

section

variable {ι : Type} [Fintype ι] {a B C t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool}
  {A : V n → Finset (V n)} {pa pb : ι → Place n} {R : RoleSys ι (Bool × Bool) k} {N₁ : ℕ} {c : ℝ}
  {pc : Place n → ι} {sn : Place n → Bool} {ω : R.Pr.Outcome}
  (hQ : Prep a B C t₁ t₄ k M o P W Prot priv A pa pb R N₁ c) (hc0 : 0 < c) (ht₁ : 0 < t₁)
  (hω : ∀ t, ¬ badT M o W Prot priv A R c pc sn t ω)
include hQ hc0 ht₁ hω

omit hc0 hω in
lemma nonempty_of_large {S : Finset (Fin n)} (h : S = ∅ ∨ t₁ ≤ S.card) (hne : S ≠ ∅) : S.Nonempty :=
  nonempty_iff_ne_empty.2 hne

/-- A neighbour of `x` in `A x` with a prescribed role. -/
lemma good₁ (i₀ : Fin n) (x : V n) (ρ : Bool × ZMod k) : ∃ s, fl s x ∈ A x ∧ PlRole R pc sn ω (pv priv (fl s x)) ρ := by
  have h1 : ¬ Fail R c priv pc sn (rowL M o W Prot priv A (x, (i₀, i₀, (fun _ => ρ), 0))) ω :=
    hω (Sum.inl (x, (i₀, i₀, (fun _ => ρ), 0)))
  have h2 : rowL M o W Prot priv A (x, (i₀, i₀, (fun _ => ρ), 0)) = row₁ A x ρ := if_pos rfl
  rw [h2] at h1
  have h3 : (row₁ (k := k) A x ρ).S.Nonempty := by
    obtain ⟨y, hy⟩ : (A x).Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < (A x).card := lt_of_lt_of_le ht₁ (hQ.wire.A_card x)
      exact_mod_cast this
    obtain ⟨-, i, rfl, -⟩ := hQ.wire.A_sub x y hy
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hy⟩⟩
  obtain ⟨s, hs, h4⟩ := row_ok hc0 h1 h3
  exact ⟨s, (mem_filter.1 hs).2, h4 0⟩

/-- A row of the list 2 of a good pair with prescribed roles. -/
lemma good₂ {x : V n} {i : Fin n} (hg : GoodPair M o i x) (ρ ρ' : Bool × ZMod k) : ∃ s, s ≠ i ∧ fl s x ∈ A x ∧
    fl i (fl s x) ∈ A (fl i x) ∧ W s(pv priv (fl s x), pv priv (fl i (fl s x))) ≠ 0 ∧
      PlRole R pc sn ω (pv priv (fl s x)) ρ ∧ PlRole R pc sn ω (pv priv (fl i (fl s x))) ρ' := by
  have h1 : ¬ Fail R c priv pc sn (rowL M o W Prot priv A (x, (i, i, ![ρ, ρ', ρ], 1))) ω :=
    hω (Sum.inl (x, (i, i, ![ρ, ρ', ρ], 1)))
  have h2 : rowL M o W Prot priv A (x, (i, i, ![ρ, ρ', ρ], 1)) = row₂ M o W priv A x i ρ ρ' :=
    (if_neg (by simp)).trans (if_pos rfl)
  rw [h2] at h1
  have h3 : (row₂ M o W priv A x i ρ ρ').S = (list2 M o i x).filter fun j =>
      fl j x ∈ A x ∧ fl i (fl j x) ∈ A (fl i x) ∧
        W s((fl j x, priv (fl j x)), (fl i (fl j x), priv (fl i (fl j x)))) ≠ 0 := if_pos hg
  have h4 : (row₂ M o W priv A x i ρ ρ').S.Nonempty := by
    rw [h3, ← card_pos]
    have : (0 : ℝ) < _ := lt_of_lt_of_le ht₁ (hQ.wire.list2 i x hg)
    exact_mod_cast this
  obtain ⟨s, hs, h5⟩ := row_ok hc0 h1 h4
  rw [h3] at hs
  obtain ⟨h6, h7, h8, h9⟩ := mem_filter.1 hs
  exact ⟨s, (mem_list2.1 h6).1, h7, h8, h9, h5 0, h5 1⟩

/-- A row of a list 3 with prescribed roles. -/
lemma good₃ {x : V n} {i i' : Fin n} (hii : i ≠ i') (hi : fl i x ∈ A x) (hi' : fl i' x ∈ A x)
    (ρ : Fin 3 → Bool × ZMod k) : ∃ s ∈ hdirs o, (W s(pv priv (fl i x), pv priv (fl s (fl i x))) ≠ 0 ∧
      W s(pv priv (fl s (fl i x)), pv priv (fl s x)) ≠ 0 ∧ W s(pv priv (fl s x), pv priv (fl s (fl i' x))) ≠ 0 ∧
      W s(pv priv (fl s (fl i' x)), pv priv (fl i' x)) ≠ 0) ∧ PlRole R pc sn ω (pv priv (fl s (fl i x))) (ρ 0) ∧
        PlRole R pc sn ω (pv priv (fl s x)) (ρ 1) ∧ PlRole R pc sn ω (pv priv (fl s (fl i' x))) (ρ 2) := by
  have h1 : ¬ Fail R c priv pc sn (rowL M o W Prot priv A (x, (i, i', ρ, 2))) ω :=
    hω (Sum.inl (x, (i, i', ρ, 2)))
  have h2 : rowL M o W Prot priv A (x, (i, i', ρ, 2)) = row₃ M o W Prot priv A x i i' ρ :=
    (if_neg (by simp)).trans (if_neg (by simp))
  rw [h2] at h1
  have h3 := hQ.wire.list3 x i i' hii hi hi'
  have h4 : (row₃ M o W Prot priv A x i i' ρ).S = (list3 M o i i' x).filter fun j =>
      (fl j (fl i x) ∈ Prot ∧ fl j x ∈ Prot ∧ fl j (fl i' x) ∈ Prot) ∧
      W s((fl i x, priv (fl i x)), (fl j (fl i x), priv (fl j (fl i x)))) ≠ 0 ∧
      W s((fl j (fl i x), priv (fl j (fl i x))), (fl j x, priv (fl j x))) ≠ 0 ∧
      W s((fl j x, priv (fl j x)), (fl j (fl i' x), priv (fl j (fl i' x)))) ≠ 0 ∧
      W s((fl j (fl i' x), priv (fl j (fl i' x))), (fl i' x, priv (fl i' x))) ≠ 0 := if_pos ⟨hii, hi, hi'⟩
  have h5 : (row₃ M o W Prot priv A x i i' ρ).S.Nonempty := by
    rw [h4, ← card_pos]
    have : (0 : ℝ) < _ := lt_of_lt_of_le ht₁ h3
    exact_mod_cast this
  obtain ⟨s, hs, h6⟩ := row_ok hc0 h1 h5
  rw [h4] at hs
  obtain ⟨h7, -, h8⟩ := mem_filter.1 hs
  exact ⟨s, (mem_list3.1 h7).1, h8, h6 0, h6 1, h6 2⟩

/-- **The rows of a sector.** -/
theorem rows_of_good (i₀ : Fin n) (γ : Sct k) (hγ : o = none → γ.2.1 = false) {Cr : ℝ}
    (hCr : (n : ℝ) ^ (-Cr) * regSize o ≤ c / 2 * t₄) {Q' : Sym2 (Place n) → ℝ}
    (hQ' : ∀ p q, SecAct o P R pc sn ω γ p → SecAct o P R pc sn ω γ q → W s(p, q) ≠ 0 → Q' s(p, q) ≠ 0) :
    RowsOK Cr M o γ.2.1 Q' (SecAct o P R pc sn ω γ) priv A := by
  have hW := hQ.wire
  have hreg : ∀ x, x ∈ region o γ.2.1 ↔ regBit o x = γ.2.1 := fun x => (regBit_eq_iff hγ x).symm
  -- active places of the sector
  have hsec : ∀ y, Active P (pv priv y) → regBit o y = γ.2.1 →
      PlRole R pc sn ω (pv priv y) (secρ γ (decide (IsEvenV y))) → SecAct o P R pc sn ω γ (pv priv y) :=
    fun y h1 h2 h3 => ⟨h1, h2, h3⟩
  have hfl : ∀ x, regBit o x = γ.2.1 → ∀ i ∈ hdirs o, regBit o (fl i x) = γ.2.1 := fun x hx i hi => by
    rw [regBit_fl hi]; exact hx
  refine ⟨fun x y hy => (hW.A_sub x y hy).2, fun p hp y hy hya => hQ' _ _ hp hya (hW.A_link p hp.1 y hy),
    fun x hx => ?_, fun x hx i hg => ?_, fun x hx i i' hii hi hi' ha ha' => ?_, fun i hi => ?_⟩
  · obtain ⟨s, h1, h2⟩ := good₁ hQ hc0 ht₁ hω i₀ x (secρ γ (!decide (IsEvenV x)))
    obtain ⟨h3, i, h4, h5⟩ := hW.A_sub x _ h1
    refine ⟨fl s x, h1, hsec _ (hW.prot_active _ h3) ?_ (by rw [evd]; exact h2)⟩
    rw [h4]; exact hfl x ((hreg x).1 hx) i h5.1
  · obtain ⟨s, -, h1, h2, h3, h4, h5⟩ := good₂ hQ hc0 ht₁ hω hg (secρ γ (!decide (IsEvenV x)))
      (secρ γ (decide (IsEvenV x)))
    obtain ⟨h6, i₁, h7, h8⟩ := hW.A_sub x _ h1
    have r1 : regBit o (fl s x) = γ.2.1 := by rw [h7]; exact hfl x ((hreg x).1 hx) i₁ h8.1
    have a1 := hsec _ (hW.link _ _ h3).1 r1 (by rw [evd]; exact h4)
    have a2 := hsec _ (hW.link _ _ h3).2.1 (hfl _ r1 i hg.1) (by rw [evd, evd, Bool.not_not]; exact h5)
    exact ⟨s, h1, h2, a1, a2, hQ' _ _ a1 a2 h3⟩
  · obtain ⟨s, hs, ⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := good₃ hQ hc0 ht₁ hω hii hi hi'
      ![secρ γ (decide (IsEvenV x)), secρ γ (!decide (IsEvenV x)), secρ γ (decide (IsEvenV x))]
    have r1 : regBit o (fl i x) = γ.2.1 := ha.2.1
    have r2 : regBit o (fl i' x) = γ.2.1 := ha'.2.1
    have a1 := hsec _ (hW.link _ _ h1).2.1 (hfl _ r1 s hs) (by rw [evd, evd, Bool.not_not]; exact h5)
    have a2 := hsec _ (hW.link _ _ h2).2.1 (hfl _ ((hreg x).1 hx) s hs) (by rw [evd]; exact h6)
    have a3 := hsec _ (hW.link _ _ h3).2.1 (hfl _ r2 s hs) (by rw [evd, evd, Bool.not_not]; exact h7)
    exact ⟨s, hs, a1, a2, a3, hQ' _ _ ha a1 h1, hQ' _ _ a1 a2 h2, hQ' _ _ a2 a3 h3, hQ' _ _ a3 ha' h4⟩
  · have h1 : ¬ Fail R c priv pc sn (rowG M o W Prot priv (γ, i)) ω := hω (Sum.inr (γ, i))
    have h2 := row_count h1
    have h3 : (rowG M o W Prot priv (γ, i)).S = (list4 M o γ.2.1 i).filter fun x =>
        x ∈ Prot ∧ fl i x ∈ Prot ∧ W s((x, priv x), (fl i x, priv (fl i x))) ≠ 0 := if_pos ⟨hi, hγ⟩
    have h4 : t₄ ≤ (rowG M o W Prot priv (γ, i)).S.card := by rw [h3]; exact hW.list4 γ.2.1 i hi
    refine hCr.trans ((mul_le_mul_of_nonneg_left h4 (by linarith)).trans (h2.trans ?_))
    refine (Nat.cast_le (α := ℝ)).2 (card_le_card fun x hx => ?_)
    obtain ⟨h5, h6⟩ := mem_filter.1 hx
    rw [h3] at h5
    obtain ⟨h7, -, -, h8⟩ := mem_filter.1 h5
    have r1 := (hreg x).1 (mem_list4.1 h7).1
    have a1 := hsec _ (hW.link _ _ h8).1 r1 (h6 0)
    have a2 := hsec _ (hW.link _ _ h8).2.1 (hfl _ r1 i hi) (h6 1)
    exact mem_filter.2 ⟨h7, a1, a2, hQ' _ _ a1 a2 h8⟩

/-- **Squares**, the levels theorem (iii). -/
theorem square_of_good (hn : 2 ≤ n) (hMQ : ∀ e ∈ M, e ∈ (Q n).edgeSet) (i₀ : Fin n) {p : Place n}
    (hp : Active P p) (ρ₁ ρ₂ ρ₃ : Bool × ZMod k) : ∃ q₁ q₂ q₃ : Place n,
      IsSquare P (univ.filter fun e => W e ≠ 0) p q₁ q₂ q₃ ∧ (Active P q₁ ∧ PlRole R pc sn ω q₁ ρ₁) ∧
        (Active P q₂ ∧ PlRole R pc sn ω q₂ ρ₂) ∧ Active P q₃ ∧ PlRole R pc sn ω q₃ ρ₃ := by
  have hW := hQ.wire
  set x := p.1 with hx
  obtain ⟨i, h1, h2⟩ := good₁ hQ hc0 ht₁ hω i₀ x ρ₁
  obtain ⟨p1, i', h3, h4⟩ := hW.A_sub x _ h1
  obtain rfl : i = i' := fl_inj_left x h3
  obtain ⟨s, hsi, h5, h6, h7, h8, h9⟩ := good₂ hQ hc0 ht₁ hω (h4.goodPair hn) ρ₂ ρ₃
  obtain ⟨p2, i₂, h10, h11⟩ := hW.A_sub x _ h5
  obtain ⟨p3, -⟩ := hW.A_sub _ _ h6
  have a1 : Active P (pv priv (fl i x)) := hW.prot_active _ p1
  have hmem : ∀ q q' : Place n, W s(q, q') ≠ 0 → s(q, q') ∈ univ.filter fun e => W e ≠ 0 := fun q q' h =>
    mem_filter.2 ⟨mem_univ _, h⟩
  -- two protected positions of the same parity are not in the same piece
  have hpar : ∀ y ∈ Prot, ∀ y' ∈ Prot, y ≠ y' → regBit o y = regBit o y' → sgn y = sgn y' → ¬ Reach P y y' := by
    intro y hy y' hy' hne hr hs h
    have h12 := sgn_adj (show (Q n).Adj y y' from hMQ _ (hW.prot_pair y hy y' hy' hne hr h))
    rw [hs] at h12
    have h13 : sgn y' = 0 := by linarith
    unfold sgn at h13
    split_ifs at h13 <;> norm_num at h13
  have n1 : x ≠ fl i (fl s x) := fun h => hsi (fl_inj_left x (fl_injective i (by
    show fl i (fl s x) = fl i (fl i x)
    rw [fl_fl]; exact h.symm)))
  have n2 : fl i x ≠ fl s x := fun h => hsi (fl_inj_left x h).symm
  have r1 : regBit o (fl i x) = regBit o x := regBit_fl h4.1 x
  have r2 : regBit o (fl s x) = regBit o x := by
    rw [h10]; exact regBit_fl h11.1 x
  refine ⟨pv priv (fl i x), pv priv (fl s x), pv priv (fl i (fl s x)),
    ⟨hmem _ _ (hW.A_link p hp _ h1), hmem _ _ (hW.A_link p hp _ h5), hmem _ _ (hW.A_link (pv priv (fl i x)) a1 _ h6),
      hmem _ _ h7, n1, n2, fun h => ?_, fun h => ?_⟩, ⟨a1, h2⟩, ⟨(hW.link _ _ h7).1, h8⟩, (hW.link _ _ h7).2.1, h9⟩
  · have p0 : x ∈ Prot := hW.prot_piece _ _ h.symm p3
    refine hpar x p0 _ p3 n1 ?_ ?_ h.2.2.2
    · rw [regBit_fl h4.1, r2]
    · rw [sgn_fl, sgn_fl, neg_neg]
  · exact hpar _ p1 _ p2 n2 (r1.trans r2.symm) (by rw [sgn_fl, sgn_fl]) h.2.2.2

end

end Combined.Lev
