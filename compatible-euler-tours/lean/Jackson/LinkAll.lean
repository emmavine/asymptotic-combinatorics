module

public import Jackson.Link

/-! # Linking all blocks with a ring -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Many edges are available, whatever set of `q` points is excluded. -/
def Robust (Z : SimpleGraph V) (q : ℕ) (E : V → V → Prop) : Prop :=
  ∀ (S : Finset V) (f : V → V), S.card ≤ q → Involutive f → ∃ x x', E x x' ∧ x ∉ S ∧ x' ∉ S ∧ ¬ Z.Adj x x' ∧ f x ≠ x'

/-- Covered points of block `j`. -/
def cov (β : V → ℕ) (f : V → V) (j : ℕ) : Finset V := univ.filter fun z => f z = z ∧ β z = j

/-- The blocks `B` and `C` are in the same component. -/
def Same (β : V → ℕ) (f : V → V) (B C : ℕ) : Prop := ∀ X : Set ℕ, Closed β f X → (B ∈ X ↔ C ∈ X)

/-- The edges added to `J₀`: at most two for each interface. -/
def Track (E1 E2 : ℕ → V → V → Prop) (Z : SimpleGraph V) (m : ℕ) (J₀ J : V → V) : Prop :=
  (∀ z, J₀ z ≠ z → J z = J₀ z) ∧ ∃ Q : ℕ → Finset (V × V),
    (∀ i, (Q i).card ≤ 2 ∧ (m ≤ i → Q i = ∅) ∧ ∀ e ∈ Q i, (E1 i e.1 e.2 ∨ E2 i e.1 e.2) ∧ ¬ Z.Adj e.1 e.2) ∧
    ∀ z, J z ≠ z → J₀ z = J z ∨ ∃ i, (z, J z) ∈ Q i ∨ (J z, z) ∈ Q i

theorem linkAll {K : SimpleGraph V} (hK : IsBoard K) (β : V → ℕ) (k : ℕ) (E1 E2 : ℕ → V → V → Prop) (Z : SimpleGraph V)
    {q c₀ : ℕ} (hq : 2 * c₀ + 12 ≤ q)
    (h1 : ∀ i x x', E1 i x x' → K.Adj x x' ∧ β x = i ∧ β x' = i + 1)
    (h2 : ∀ i x x', E2 i x x' → K.Adj x x' ∧ β x = i ∧ β x' = i + 1)
    (hX : ∀ i x x' y y', E1 i x x' → E2 i y y' → (x ≠ y → K.Adj x y) ∧ (x' ≠ y' → K.Adj x' y'))
    (r1 : ∀ i, i + 1 < k → Robust Z q (E1 i)) (r2 : ∀ i, i + 1 < k → Robust Z q (E2 i))
    {F f₀ J₀ T₀ : V → V} (hP : Part K F f₀ J₀) (hT : Bal β K f₀ T₀) (hc : ∀ j, (cov β f₀ j).card ≤ c₀) (m : ℕ) (hm : m + 1 ≤ k) :
    ∃ f J T, Part K F f J ∧ Bal β K f T ∧ (∀ j, (cov β f j).card ≤ c₀ + (if j < m then 4 else if j = m then 2 else 0)) ∧
      (∀ i < m, Same β f i (i + 1)) ∧ Track E1 E2 Z m J₀ J := by
  induction m with
  | zero =>
    exact ⟨f₀, J₀, T₀, hP, hT, fun j => (hc j).trans (Nat.le_add_right _ _), fun i hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ => rfl, fun _ => ∅, fun i => ⟨by simp, fun _ => rfl, by simp⟩, fun z _ => Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨f, J, T, pf, bf, cf, sf, tj, Q, q1, q2⟩ := ih (by omega)
    have mono : ∀ j, c₀ + (if j < m then 4 else if j = m then 2 else 0) ≤ c₀ + (if j < m + 1 then 4 else if j = m + 1 then 2 else 0) := fun j => by
      split_ifs <;> omega
    by_cases hs : Same β f m (m + 1)
    · refine ⟨f, J, T, pf, bf, fun j => (cf j).trans (mono j), fun i hi => ?_, tj, Q, fun i => ⟨(q1 i).1, fun h => (q1 i).2.1 (by omega), (q1 i).2.2⟩, q2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact sf i h
      · exact hs
    have hf := pf.finv
    obtain ⟨A, hA, mA, mA'⟩ : ∃ A : Set ℕ, Closed β f A ∧ m ∈ A ∧ m + 1 ∉ A := by
      simp only [Same, not_forall] at hs
      obtain ⟨A, hA, h⟩ := hs
      by_cases a : m ∈ A
      · exact ⟨A, hA, a, fun h' => h ⟨fun _ => h', fun _ => a⟩⟩
      · exact ⟨Aᶜ, hA.compl hf, a, fun h' => h ⟨fun x => absurd x a, fun x => absurd x h'⟩⟩
    have cm := cf m
    have cm' := cf (m + 1)
    simp only [lt_irrefl, if_false, if_true] at cm
    rw [if_neg (by omega), if_neg (by omega)] at cm'
    let S := cov β f m ∪ cov β f (m + 1)
    have hS : S.card ≤ 2 * c₀ + 2 := (card_union_le _ _).trans (by omega)
    have free : ∀ z, z ∉ S → (β z = m ∨ β z = m + 1) → f z ≠ z := fun z hz h e => hz (by
      rcases h with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, e, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, e, h⟩))
    obtain ⟨x, x', ex, nx, nx', zx, fxx'⟩ := r1 m (by omega) S f (by omega) hf
    obtain ⟨kx, bx, bx'⟩ := h1 m x x' ex
    have hx := free x nx (Or.inl bx)
    have hx' := free x' nx' (Or.inr bx')
    obtain ⟨S1, s1, s2, s3, s4⟩ := exists_excl hf bf hx
    obtain ⟨S2, t1, t2, t3, t4⟩ := exists_excl hf bf hx'
    obtain ⟨y, y', ey, ny, ny', zy, -⟩ := r2 m (by omega) (S ∪ (S1 ∪ S2)) f
      ((card_union_le _ _).trans (by have := card_union_le S1 S2; omega)) hf
    simp only [mem_union, not_or] at ny ny'
    obtain ⟨ky, by1, by1'⟩ := h2 m y y' ey
    have hy := free y ny.1 (Or.inl by1)
    have hy' := free y' ny'.1 (Or.inr by1')
    have n1 : y ≠ x := fun e => ny.2.1 (e ▸ s2)
    have n2 : y ≠ f x := fun e => ny.2.1 (e ▸ s3)
    have n1' : y' ≠ x' := fun e => ny'.2.2 (e ▸ t2)
    have n2' : y' ≠ f x' := fun e => ny'.2.2 (e ▸ t3)
    have g1 := s4 y hy (by1.trans bx.symm) ny.2.1
    have g2 := t4 y' hy' (by1'.trans bx'.symm) ny'.2.2
    have xA : β x ∈ A := by rw [bx]; exact mA
    have xA' : β x' ∉ A := by rw [bx']; exact mA'
    have yx' : y ≠ x' := fun e => by have := by1; rw [e, bx'] at this; omega
    have y'x : y' ≠ x := fun e => by have := by1'; rw [e, bx] at this; omega
    have yfx' : y ≠ f x' := fun e => xA' (by rw [← hA.iff hf, ← e, by1]; exact mA)
    have y'fx : y' ≠ f x := fun e => by
      have : β (f x) ∈ A := (hA.iff hf x).2 xA
      rw [← e, by1'] at this; exact mA' this
    have p1 := pf.add hK hx hx' kx fxx'
    have ry : red f x x' y = f y := by simp [red, n1, n2, yx', yfx']
    have ry' : red f x x' y' = f y' := by simp [red, n1', n2', y'x, y'fx]
    have fyy' : f y ≠ y' := fun e => by
      have : β (f y) ∈ A := (hA.iff hf y).2 (by rw [by1]; exact mA)
      rw [e, by1'] at this; exact mA' this
    have p2 := p1.add hK (by rw [ry]; exact hy) (by rw [ry']; exact hy') ky (by rw [ry]; exact fyy')
    set f1 := red f x x' with hf1
    set f2 := red f1 y y' with hf2
    have supp2 : ∀ z, f2 z ≠ z ↔ f z ≠ z ∧ z ≠ x ∧ z ≠ x' ∧ z ≠ y ∧ z ≠ y' := fun z => by
      rw [hf2, red_supp p1.finv (by rw [ry]; exact hy) (by rw [ry']; exact hy') ky.ne (by rw [ry]; exact fyy'),
        hf1, red_supp hf hx hx' kx.ne fxx']
      constructor
      · rintro ⟨⟨a, b, c⟩, d, e⟩; exact ⟨a, b, c, d, e⟩
      · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨a, b, c⟩, d, e⟩
    -- the balance witness
    let g : V → V := fun z => if z = x ∨ z = y then z else f z
    have gs : ∀ z, g z ≠ z ↔ f z ≠ z ∧ z ≠ x ∧ z ≠ y := fun z => by
      by_cases a : z = x ∨ z = y
      · simp only [g, a, if_true]
        refine iff_of_false (fun h => h rfl) (fun h => ?_)
        rcases a with a | a
        · exact h.2.1 a
        · exact h.2.2 a
      · simp only [g, a, if_false]; push Not at a
        exact ⟨fun h => ⟨h, a.1, a.2⟩, fun h => h.1⟩
    obtain ⟨T1, b1⟩ := bf.drop hK hx hy ((hX m x x' y y' ex ey).1 n1.symm) (bx.trans by1.symm) gs
    obtain ⟨T2, b2⟩ := b1.drop hK (g := f2) (x := x') (y := y') ((gs x').2 ⟨hx', kx.ne', yx'.symm⟩) ((gs y').2 ⟨hy', y'x, ky.ne'⟩)
      ((hX m x x' y y' ex ey).2 n1'.symm) (bx'.trans by1'.symm) (fun z => by
        rw [supp2, gs]
        constructor
        · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨a, b, d⟩, c, e⟩
        · rintro ⟨⟨a, b, d⟩, c, e⟩; exact ⟨a, b, c, d, e⟩)
    have jc : ∀ X, Closed β f2 X → Closed β f X ∧ (m ∈ X ↔ m + 1 ∈ X) := fun X h => by
      have := join_closed hf bf hx hx' hy hy' hA xA xA' (by1.trans bx.symm) (by1'.trans bx'.symm) n1 n2 n1' n2' g1 g2 h
      rwa [bx, bx'] at this
    refine ⟨f2, _, T2, p2, b2, fun j => ?_, fun i hi X h => ?_, fun z hz => ?_, fun i => if i = m then {(x, x'), (y, y')} else Q i, fun i => ?_, fun z hz => ?_⟩
    · -- covered points
      have cs : cov β f2 j ⊆ cov β f j ∪ (if j = m then {x, y} else if j = m + 1 then {x', y'} else ∅) := fun z hz => by
        obtain ⟨-, e1, e2⟩ := mem_filter.1 hz
        by_cases hfz : f z = z
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hfz, e2⟩)
        refine mem_union_right _ ?_
        have := (supp2 z).not.1 (by rw [not_not]; exact e1)
        have hor : z = x ∨ z = x' ∨ z = y ∨ z = y' := by
          by_contra h; push Not at h; exact this ⟨hfz, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
        rcases hor with rfl | rfl | rfl | rfl
        · rw [if_pos (e2.symm.trans bx)]; simp
        · rw [if_neg (by omega), if_pos (e2.symm.trans bx')]; simp
        · rw [if_pos (e2.symm.trans by1)]; simp
        · rw [if_neg (by omega), if_pos (e2.symm.trans by1')]; simp
      have c1 := (card_le_card cs).trans (card_union_le _ _)
      have c2 := cf j
      by_cases a : j = m
      · rw [if_pos a] at c1
        have : ({x, y} : Finset V).card ≤ 2 := card_le_two
        rw [if_pos (by omega)]
        rw [if_neg (by omega), if_pos a] at c2; omega
      by_cases a' : j = m + 1
      · rw [if_neg a, if_pos a'] at c1
        have : ({x', y'} : Finset V).card ≤ 2 := card_le_two
        rw [if_neg (by omega), if_pos a']
        rw [if_neg (by omega), if_neg a] at c2; omega
      · rw [if_neg a, if_neg a', card_empty] at c1
        exact (c1.trans (by omega)).trans (mono j)
    · obtain ⟨c1, c2⟩ := jc X h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact sf i h' X c1
      · exact c2
    · -- old edges stay
      have h3 := tj z hz
      have jz : J z ≠ z := by rw [h3]; exact hz
      have fz : f z = z := by by_contra h; exact jz (pf.disj z h)
      have a1 : z ≠ x := fun e => hx (e ▸ fz)
      have a2 : z ≠ x' := fun e => hx' (e ▸ fz)
      have a3 : z ≠ y := fun e => hy (e ▸ fz)
      have a4 : z ≠ y' := fun e => hy' (e ▸ fz)
      simp [Jackson.add, a1, a2, a3, a4, h3]
    · by_cases a : i = m
      · subst a
        simp only [if_true]
        refine ⟨card_le_two, fun h => by omega, fun e he => ?_⟩
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact ⟨Or.inl ex, zx⟩
        · exact ⟨Or.inr ey, zy⟩
      · simp only [a, if_false]
        exact ⟨(q1 i).1, fun h => (q1 i).2.1 (by omega), (q1 i).2.2⟩
    · by_cases a3 : z = y
      · right; refine ⟨m, Or.inl ?_⟩; simp [Jackson.add, a3]
      by_cases a4 : z = y'
      · right; refine ⟨m, Or.inr ?_⟩; simp [Jackson.add, a4, ky.ne']
      by_cases a1 : z = x
      · right; refine ⟨m, Or.inl ?_⟩; simp [Jackson.add, a1, n1.symm, y'x.symm]
      by_cases a2 : z = x'
      · right; refine ⟨m, Or.inr ?_⟩; simp [Jackson.add, a2, yx'.symm, n1'.symm, kx.ne']
      have e : Jackson.add (Jackson.add J x x') y y' z = J z := by simp [Jackson.add, a1, a2, a3, a4]
      rw [e] at hz ⊢
      rcases q2 z hz with h | ⟨i, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨i, ?_⟩
        have : i ≠ m := fun e => by rw [e, (q1 m).2.1 le_rfl] at h; simp at h
        simp only [this, if_false]; exact h

end Jackson
