module

public import Jackson.Stage

/-! # The reserves of one level: a ring and repair bundles -/

@[expose] public section

namespace Jackson
open Function Finset

variable {N : ℕ}

/-- Reserved edges at level `j`. -/
structure ResData (K : SimpleGraph (Pt N)) (j c rs cF : ℕ) (Res' : SimpleGraph (Pt N)) {ρ : Type} (src dst : ρ → ℕ) (sd : ρ → Bool)
    (ring : ℕ → Bool → Finset (Pt N × Pt N)) (rep : ρ → Finset (Pt N × Pt N)) (Fm : SimpleGraph (Pt N)) : Prop where
  isRing : Ring K (bl j) (2 ^ j) c ring
  ringc : ∀ i s, i + 1 < 2 ^ j → rs ≤ (ring i s).card
  isRep : ∀ l, Bundle K (bl j) c (src l) (dst l) (rep l)
  repc : ∀ l, rs ≤ (rep l).card
  side : ∀ l, ∀ e ∈ rep l, e.1.2 = sd l ∧ e.2.2 = !sd l
  f1 : ∀ x y, Fm.Adj x y → K.Adj x y ∧ bl j x ≠ bl j y
  f2 : ∀ x, dg Fm x ≤ cF
  f3 : ∀ i s, ∀ e ∈ ring i s, Fm.Adj e.1 e.2
  f4 : ∀ l, ∀ e ∈ rep l, Fm.Adj e.1 e.2
  f5 : ∀ x y, Fm.Adj x y → ¬ Res'.Adj x y
  d1 : ∀ l i s x y, (x, y) ∈ rep l → (x, y) ∉ ring i s ∧ (y, x) ∉ ring i s
  d2 : ∀ l l' x y, l ≠ l' → (x, y) ∈ rep l → (x, y) ∉ rep l' ∧ (y, x) ∉ rep l'

theorem reserves {K : SimpleGraph (Pt N)} {σ : ℕ} (hK : KK K σ) (j : ℕ) (hN : 0 < N / 2 ^ j) (Res' : SimpleGraph (Pt N)) {δ c κ : ℕ}
    (hR : ∀ x, dg Res' x ≤ δ) (hc : 2 * c ≤ N / 2 ^ j) {ρ : Type} [Fintype ρ] (src dst : ρ → ℕ) (sd : ρ → Bool)
    (h1 : ∀ l, src l < 2 ^ j) (h2 : ∀ l, dst l < 2 ^ j) (h3 : ∀ l, src l ≠ dst l)
    (hκ : ∀ B, ∑ l, ((if src l = B then 1 else 0) + (if dst l = B then 1 else 0)) ≤ κ) :
    ∃ ring rep Fm, ResData K j c (c * (N / 2 ^ j - 2 * (δ + (2 + κ) * c))) ((2 + κ) * c) Res' src dst sd ring rep Fm := by
  classical
  haveI : NeZero (N / 2 ^ j) := ⟨hN.ne'⟩
  let I := {i : Fin (2 ^ j) // i.val + 1 < 2 ^ j}
  let φ : (I × Bool) ⊕ ρ → ZMod (N / 2 ^ j) → Pt N := Sum.elim (fun p => pt j hN p.1.1 p.1.1.2 p.2) (fun l => pt j hN (src l) (h1 l) (sd l))
  let ψ : (I × Bool) ⊕ ρ → ZMod (N / 2 ^ j) → Pt N := Sum.elim (fun p => pt j hN (p.1.1 + 1) p.1.2 (!p.2)) (fun l => pt j hN (dst l) (h2 l) (!sd l))
  have φi : ∀ l, Injective (φ l) := by
    rintro (p | l)
    · exact pt_inj j hN p.1.1 p.1.1.2 p.2
    · exact pt_inj j hN (src l) (h1 l) (sd l)
  have ψi : ∀ l, Injective (ψ l) := by
    rintro (p | l)
    · exact pt_inj j hN (p.1.1 + 1) p.1.2 (!p.2)
    · exact pt_inj j hN (dst l) (h2 l) (!sd l)
  obtain ⟨E, e1, e2, e3, e4, e5, e6⟩ := family_exists φ ψ φi ψi Res' (κ := 2 + κ) hR hc (fun x => by
    rw [Fintype.sum_sum_type]
    refine add_le_add ?_ ((sum_le_sum fun l _ => add_le_add ?_ ?_).trans (hκ (bl j x)))
    · rw [sum_add_distrib]
      have a1 : ∑ p : I × Bool, (if ∃ a, φ (Sum.inl p) a = x then 1 else 0) ≤ 1 := by
        rw [← card_filter]
        refine card_le_one.2 fun p hp q hq => ?_
        obtain ⟨a, ha⟩ := (mem_filter.1 hp).2
        obtain ⟨b, hb⟩ := (mem_filter.1 hq).2
        have e1 : p.1.1.val = q.1.1.val := by
          rw [← pt_bl j hN p.1.1 p.1.1.2 p.2 a, ← pt_bl j hN q.1.1 q.1.1.2 q.2 b]; exact congrArg (bl j) (ha.trans hb.symm)
        have e2 : p.2 = q.2 := show (φ (Sum.inl p) a).2 = (φ (Sum.inl q) b).2 from congrArg Prod.snd (ha.trans hb.symm)
        exact Prod.ext (Subtype.ext (Fin.ext e1)) e2
      have a2 : ∑ p : I × Bool, (if ∃ a, ψ (Sum.inl p) a = x then 1 else 0) ≤ 1 := by
        rw [← card_filter]
        refine card_le_one.2 fun p hp q hq => ?_
        obtain ⟨a, ha⟩ := (mem_filter.1 hp).2
        obtain ⟨b, hb⟩ := (mem_filter.1 hq).2
        have e1 : p.1.1.val + 1 = q.1.1.val + 1 := by
          rw [← pt_bl j hN (p.1.1 + 1) p.1.2 (!p.2) a, ← pt_bl j hN (q.1.1 + 1) q.1.2 (!q.2) b]; exact congrArg (bl j) (ha.trans hb.symm)
        have e2 : (!p.2) = !q.2 := show (ψ (Sum.inl p) a).2 = (ψ (Sum.inl q) b).2 from congrArg Prod.snd (ha.trans hb.symm)
        exact Prod.ext (Subtype.ext (Fin.ext (by omega))) (by simpa using e2)
      omega
    · by_cases h : ∃ a, φ (Sum.inr l) a = x
      · obtain ⟨a, ha⟩ := h
        have : src l = bl j x := by rw [← ha]; exact (pt_bl j hN (src l) (h1 l) (sd l) a).symm
        rw [if_pos this]; split_ifs <;> omega
      · rw [if_neg h]; exact Nat.zero_le _
    · by_cases h : ∃ a, ψ (Sum.inr l) a = x
      · obtain ⟨a, ha⟩ := h
        have : dst l = bl j x := by rw [← ha]; exact (pt_bl j hN (dst l) (h2 l) (!sd l) a).symm
        rw [if_pos this]; split_ifs <;> omega
      · rw [if_neg h]; exact Nat.zero_le _)
  let ring : ℕ → Bool → Finset (Pt N × Pt N) := fun i s => if h : i + 1 < 2 ^ j then E (Sum.inl (⟨⟨i, by omega⟩, h⟩, s)) else ∅
  have rg : ∀ i s, ∀ e ∈ ring i s, ∃ h : i + 1 < 2 ^ j, e ∈ E (Sum.inl (⟨⟨i, by omega⟩, h⟩, s)) := fun i s e he => by
    simp only [ring] at he
    split_ifs at he with h
    · exact ⟨h, he⟩
    · simp at he
  -- description of all edges
  have bd : ∀ l, ∀ e ∈ E l, K.Adj e.1 e.2 ∧ bl j e.1 ≠ bl j e.2 := by
    rintro (p | l) e he
    · obtain ⟨⟨a, a', rfl⟩, -⟩ := e1 _ e he
      refine ⟨hK.opp (by change p.2 ≠ !p.2; simp), ?_⟩
      change bl j (pt j hN p.1.1 p.1.1.2 p.2 a) ≠ bl j (pt j hN (p.1.1 + 1) p.1.2 (!p.2) a')
      rw [pt_bl, pt_bl]; omega
    · obtain ⟨⟨a, a', rfl⟩, -⟩ := e1 _ e he
      refine ⟨hK.opp (by change sd l ≠ !sd l; simp), ?_⟩
      change bl j (pt j hN (src l) (h1 l) (sd l) a) ≠ bl j (pt j hN (dst l) (h2 l) (!sd l) a')
      rw [pt_bl, pt_bl]; exact h3 l
  have rs : ∀ i s, ∀ e ∈ ring i s, bl j e.1 = i ∧ bl j e.2 = i + 1 ∧ e.1.2 = s ∧ e.2.2 = !s := fun i s e he => by
    obtain ⟨h, he⟩ := rg i s e he
    obtain ⟨⟨a, a', rfl⟩, -⟩ := e1 _ e he
    exact ⟨pt_bl j hN i (by omega) s a, pt_bl j hN (i + 1) h (!s) a', rfl, rfl⟩
  have inF : ∀ l, ∀ e ∈ E l, (fam E Set.univ).Adj e.1 e.2 := fun l e he => ⟨(bd l e he).1.ne, l, trivial, Or.inl he⟩
  refine ⟨ring, fun l => E (Sum.inr l), fam E Set.univ, ⟨fun i s => ⟨fun e he => ?_, fun e he => (rs i s e he).1, fun e he => (rs i s e he).2.1, fun x => ?_, fun x => ?_⟩,
    fun i e he e' he' => ⟨fun _ => hK.opp ?_, fun _ => hK.opp ?_⟩⟩, fun i s h => ?_, fun l => ⟨fun e he => (bd _ e he).1, fun e he => ?_, fun e he => ?_, e2 _, e3 _⟩, fun l => e4 _,
    fun l e he => ?_, fun x y h => ?_, e5, fun i s e he => ?_, fun l e he => inF _ e he, fun x y h => ?_, fun l i s x y h => ?_, fun l l' x y hne h => ?_⟩
  · obtain ⟨h, he⟩ := rg i s e he; exact (bd _ e he).1
  · simp only [ring]; split_ifs
    · exact e2 _ x
    · simp
  · simp only [ring]; split_ifs
    · exact e3 _ x
    · simp
  · rw [(rs i true e he).2.2.1, (rs i false e' he').2.2.1]; simp
  · rw [(rs i true e he).2.2.2, (rs i false e' he').2.2.2]; simp
  · simp only [ring, dif_pos h]; exact e4 _
  · obtain ⟨⟨a, a', rfl⟩, -⟩ := e1 _ e he; exact pt_bl j hN (src l) (h1 l) (sd l) a
  · obtain ⟨⟨a, a', rfl⟩, -⟩ := e1 _ e he; exact pt_bl j hN (dst l) (h2 l) (!sd l) a'
  · obtain ⟨⟨a, a', rfl⟩, -⟩ := e1 _ e he; exact ⟨rfl, rfl⟩
  · obtain ⟨-, l, -, h | h⟩ := h
    · exact bd l _ h
    · exact ⟨(bd l _ h).1.symm, (bd l _ h).2.symm⟩
  · obtain ⟨h, he⟩ := rg i s e he; exact inF _ e he
  · obtain ⟨-, l, -, h | h⟩ := h
    · exact (e1 l _ h).2
    · exact fun h' => (e1 l _ h).2 h'.symm
  · have hxy := (bd _ _ h).1.ne
    constructor
    · intro h'; obtain ⟨hh, h'⟩ := rg i s _ h'
      exact (e6 _ _ (by simp) x y h hxy).1 h'
    · intro h'; obtain ⟨hh, h'⟩ := rg i s _ h'
      exact (e6 _ _ (by simp) x y h hxy).2 h'
  · exact e6 _ _ (by simpa using hne) x y h (bd _ _ h).1.ne

end Jackson
