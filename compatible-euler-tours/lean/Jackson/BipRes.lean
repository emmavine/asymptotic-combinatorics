module

public import Jackson.Stage
public import Jackson.PhaseBip

/-! # Reserves in the bipartite setting, invariant under the exchange of the two sides -/

@[expose] public section

namespace Jackson
open Function Finset

variable {N : ℕ}

/-- A graph on `Fin N`, seen as a bipartite graph between two copies. -/
def liftG (G : SimpleGraph (Fin N)) : SimpleGraph (Pt N) where
  Adj x y := x.2 ≠ y.2 ∧ G.Adj x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma dg_lift (G : SimpleGraph (Fin N)) (x : Pt N) : dg (liftG G) x = dg G x.1 := by
  classical
  unfold dg
  refine card_bij (fun y _ => y.1) (fun y hy => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2.2⟩) (fun y hy z hz h => ?_) (fun y hy => ⟨(y, !x.2), ?_, rfl⟩)
  · have h1 : x.2 ≠ y.2 := (mem_filter.1 hy).2.1
    have h2 : x.2 ≠ z.2 := (mem_filter.1 hz).2.1
    refine Prod.ext h ?_
    revert h1 h2; cases x.2 <;> cases y.2 <;> cases z.2 <;> simp
  · exact mem_filter.2 ⟨mem_univ _, by change x.2 ≠ !x.2; simp, (mem_filter.1 hy).2⟩

/-- Points of a block in `Fin N`. -/
def pf (j : ℕ) (hN : 0 < N / 2 ^ j) (i : ℕ) (hi : i < 2 ^ j) (a : ZMod (N / 2 ^ j)) : Fin N := (pt j hN i hi true a).1

lemma pf_inj (j : ℕ) (hN : 0 < N / 2 ^ j) (i : ℕ) (hi : i < 2 ^ j) : Injective (pf j hN i hi) := fun a b h => pt_inj j hN i hi true (Prod.ext h rfl)

lemma pf_bl (j : ℕ) (hN : 0 < N / 2 ^ j) (i : ℕ) (hi : i < 2 ^ j) (s : Bool) (a : ZMod (N / 2 ^ j)) : bl j (pf j hN i hi a, s) = i := pt_bl j hN i hi true a

/-- Pairs of `Fin N` seen as edges from side `s` to the other side. -/
def up (E : Finset (Fin N × Fin N)) (s : Bool) : Finset (Pt N × Pt N) := E.image fun e => ((e.1, s), (e.2, !s))

lemma mem_up {E : Finset (Fin N × Fin N)} {s : Bool} {x y : Pt N} : (x, y) ∈ up E s ↔ (x.1, y.1) ∈ E ∧ x.2 = s ∧ y.2 = !s := by
  unfold up; rw [mem_image]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only at h1 h2; subst h1; subst h2; exact ⟨he, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨_, h1, by rw [← h2] at h3 ⊢; rw [← h3]⟩

lemma up_card (E : Finset (Fin N × Fin N)) (s : Bool) : (up E s).card = E.card :=
  card_image_of_injective _ fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (Prod.ext_iff.1 h1).1 (Prod.ext_iff.1 h2).1

lemma up_deg1 {E : Finset (Fin N × Fin N)} {c : ℕ} (h : ∀ x, (E.filter fun e => e.1 = x).card ≤ c) (s : Bool) (x : Pt N) :
    ((up E s).filter fun e => e.1 = x).card ≤ c := by
  refine le_trans (card_le_card_of_injOn (fun e => (e.1.1, e.2.1)) (fun e he => ?_) fun a ha b hb hab => ?_) (h x.1)
  · obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨(mem_up.1 h1).1, congrArg Prod.fst h2⟩
  · have h1 := mem_up.1 (mem_filter.1 ha).1; have h2 := mem_up.1 (mem_filter.1 hb).1
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hab
    exact Prod.ext (Prod.ext e1 (h1.2.1.trans h2.2.1.symm)) (Prod.ext e2 (h1.2.2.trans h2.2.2.symm))

lemma up_deg2 {E : Finset (Fin N × Fin N)} {c : ℕ} (h : ∀ x, (E.filter fun e => e.2 = x).card ≤ c) (s : Bool) (x : Pt N) :
    ((up E s).filter fun e => e.2 = x).card ≤ c := by
  refine le_trans (card_le_card_of_injOn (fun e => (e.1.1, e.2.1)) (fun e he => ?_) fun a ha b hb hab => ?_) (h x.1)
  · obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨(mem_up.1 h1).1, congrArg Prod.fst h2⟩
  · have h1 := mem_up.1 (mem_filter.1 ha).1; have h2 := mem_up.1 (mem_filter.1 hb).1
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hab
    exact Prod.ext (Prod.ext e1 (h1.2.1.trans h2.2.1.symm)) (Prod.ext e2 (h1.2.2.trans h2.2.2.symm))

/-- The reversed pairs. -/
def rev (E : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) := E.image Prod.swap

lemma mem_rev {E : Finset (Fin N × Fin N)} {x y : Fin N} : (x, y) ∈ rev E ↔ (y, x) ∈ E := by
  unfold rev; rw [mem_image]
  exact ⟨by rintro ⟨e, he, h⟩; have e' : e = (y, x) := Prod.swap_injective h; rw [← e']; exact he, fun h => ⟨_, h, rfl⟩⟩

lemma rev_card (E : Finset (Fin N × Fin N)) : (rev E).card = E.card := card_image_of_injective _ Prod.swap_injective

lemma rev_deg1 {E : Finset (Fin N × Fin N)} {c : ℕ} (h : ∀ x, (E.filter fun e => e.2 = x).card ≤ c) (x : Fin N) : ((rev E).filter fun e => e.1 = x).card ≤ c := by
  refine le_trans (card_le_card_of_injOn Prod.swap (fun e he => ?_) Prod.swap_injective.injOn) (h x)
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  exact mem_filter.2 ⟨mem_rev.1 (show (e.1, e.2) ∈ rev E from h1), h2⟩

lemma rev_deg2 {E : Finset (Fin N × Fin N)} {c : ℕ} (h : ∀ x, (E.filter fun e => e.1 = x).card ≤ c) (x : Fin N) : ((rev E).filter fun e => e.2 = x).card ≤ c := by
  refine le_trans (card_le_card_of_injOn Prod.swap (fun e he => ?_) Prod.swap_injective.injOn) (h x)
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  exact mem_filter.2 ⟨mem_rev.1 (show (e.1, e.2) ∈ rev E from h1), h2⟩

/-- Reserves for the bipartite game. -/
theorem reservesBip (j : ℕ) (hN : 0 < N / 2 ^ j) (G' : SimpleGraph (Fin N)) {δ c : ℕ} (hG : ∀ x, dg G' x ≤ δ) (hc : 2 * c ≤ N / 2 ^ j) :
    ∃ (ρ : Type) (_ : Fintype ρ) (_ : DecidableEq ρ) (s₀ d₀ : ρ → Fin (2 ^ j)) (ring : ℕ → Bool → Finset (Pt N × Pt N))
      (rep : ρ × Bool → Finset (Pt N × Pt N)) (G : SimpleGraph (Fin N)),
      Ring (bip Prod.snd) (bl j) (2 ^ j) c ring ∧ Rep Prod.snd (bl j) (2 ^ j) c 24 s₀ d₀ ring rep (liftG G) ∧
      (∀ i s, i + 1 < 2 ^ j → c * (N / 2 ^ j - 2 * (δ + 26 * c)) ≤ (ring i s).card) ∧ (∀ l, c * (N / 2 ^ j - 2 * (δ + 26 * c)) ≤ (rep l).card) ∧
      (∀ x, dg G x ≤ 26 * c) ∧ (∀ x y, G.Adj x y → ¬ G'.Adj x y) ∧ ∀ x y, G.Adj x y → x.val % 2 ^ j ≠ y.val % 2 ^ j := by
  classical
  haveI : NeZero (N / 2 ^ j) := ⟨hN.ne'⟩
  set k := 2 ^ j with hk
  have k0 : 0 < k := by positivity
  obtain ⟨σ, hσ⟩ := expander k k0
  let ρ := {p : Fin 12 × Fin k // σ p.1 p.2 ≠ p.2}
  let I := {i : Fin k // i.val + 1 < k}
  let s₀ : ρ → Fin k := fun r => r.1.2
  let d₀ : ρ → Fin k := fun r => σ r.1.1 r.1.2
  let φ : I ⊕ ρ → ZMod (N / 2 ^ j) → Fin N := Sum.elim (fun p => pf j hN p.1 p.1.2) (fun r => pf j hN (s₀ r) (s₀ r).2)
  let ψ : I ⊕ ρ → ZMod (N / 2 ^ j) → Fin N := Sum.elim (fun p => pf j hN (p.1 + 1) p.2) (fun r => pf j hN (d₀ r) (d₀ r).2)
  have φi : ∀ l, Injective (φ l) := by
    rintro (p | r)
    · exact pf_inj j hN p.1 p.1.2
    · exact pf_inj j hN (s₀ r) (s₀ r).2
  have ψi : ∀ l, Injective (ψ l) := by
    rintro (p | r)
    · exact pf_inj j hN (p.1 + 1) p.2
    · exact pf_inj j hN (d₀ r) (d₀ r).2
  have bφi : ∀ (p : I) a s, bl j (φ (Sum.inl p) a, s) = p.1 := fun p a s => pf_bl j hN p.1 p.1.2 s a
  have bψi : ∀ (p : I) a s, bl j (ψ (Sum.inl p) a, s) = p.1 + 1 := fun p a s => pf_bl j hN (p.1 + 1) p.2 s a
  have bφr : ∀ (r : ρ) a s, bl j (φ (Sum.inr r) a, s) = s₀ r := fun r a s => pf_bl j hN (s₀ r) (s₀ r).2 s a
  have bψr : ∀ (r : ρ) a s, bl j (ψ (Sum.inr r) a, s) = d₀ r := fun r a s => pf_bl j hN (d₀ r) (d₀ r).2 s a
  have t1 : ∀ B : ℕ, ∑ r : ρ, (if (s₀ r : ℕ) = B then 1 else 0) ≤ 12 := fun B => by
    rw [← card_filter]
    refine (card_le_card_of_injOn (t := (univ : Finset (Fin 12))) (fun r => r.1.1) (fun _ _ => mem_univ _) fun r hr r' hr' h => ?_).trans (by simp)
    exact Subtype.ext (Prod.ext h (Fin.ext ((mem_filter.1 hr).2.trans (mem_filter.1 hr').2.symm)))
  have t2 : ∀ B : ℕ, ∑ r : ρ, (if (d₀ r : ℕ) = B then 1 else 0) ≤ 12 := fun B => by
    rw [← card_filter]
    refine (card_le_card_of_injOn (t := (univ : Finset (Fin 12))) (fun r => r.1.1) (fun _ _ => mem_univ _) fun r hr r' hr' h => ?_).trans (by simp)
    have h1 : σ r.1.1 r.1.2 = σ r'.1.1 r'.1.2 := Fin.ext ((mem_filter.1 hr).2.trans (mem_filter.1 hr').2.symm)
    have h' : r.1.1 = r'.1.1 := h
    rw [h'] at h1
    exact Subtype.ext (Prod.ext h ((σ _).injective h1))
  have touch : ∀ B : ℕ, ∑ r : ρ, ((if (s₀ r : ℕ) = B then 1 else 0) + (if (d₀ r : ℕ) = B then 1 else 0)) ≤ 24 := fun B => by
    rw [sum_add_distrib]; have := t1 B; have := t2 B; omega
  obtain ⟨E, e1, e2, e3, e4, e5, e6⟩ := family_exists φ ψ φi ψi G' (κ := 26) hG hc (fun x => by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ p : I, ((if ∃ a, φ (Sum.inl p) a = x then 1 else 0) + (if ∃ a, ψ (Sum.inl p) a = x then 1 else 0)) ≤ 2 := by
      rw [sum_add_distrib]
      have a1 : ∑ p : I, (if ∃ a, φ (Sum.inl p) a = x then 1 else 0) ≤ 1 := by
        rw [← card_filter]
        refine card_le_one.2 fun p hp q hq => ?_
        obtain ⟨a, ha⟩ := (mem_filter.1 hp).2
        obtain ⟨b, hb⟩ := (mem_filter.1 hq).2
        refine Subtype.ext (Fin.ext ?_)
        rw [← bφi p a true, ← bφi q b true, ha, hb]
      have a2 : ∑ p : I, (if ∃ a, ψ (Sum.inl p) a = x then 1 else 0) ≤ 1 := by
        rw [← card_filter]
        refine card_le_one.2 fun p hp q hq => ?_
        obtain ⟨a, ha⟩ := (mem_filter.1 hp).2
        obtain ⟨b, hb⟩ := (mem_filter.1 hq).2
        have : (p.1 : ℕ) + 1 = q.1 + 1 := by rw [← bψi p a true, ← bψi q b true, ha, hb]
        exact Subtype.ext (Fin.ext (by omega))
      omega
    have h2 : ∑ r : ρ, ((if ∃ a, φ (Sum.inr r) a = x then 1 else 0) + (if ∃ a, ψ (Sum.inr r) a = x then 1 else 0)) ≤ 24 := by
      refine (sum_le_sum fun r _ => add_le_add ?_ ?_).trans (touch (bl j (x, true)))
      · by_cases h : ∃ a, φ (Sum.inr r) a = x
        · obtain ⟨a, ha⟩ := h
          rw [if_pos (show (s₀ r : ℕ) = bl j (x, true) by rw [← ha, bφr])]; split_ifs <;> omega
        · rw [if_neg h]; exact Nat.zero_le _
      · by_cases h : ∃ a, ψ (Sum.inr r) a = x
        · obtain ⟨a, ha⟩ := h
          rw [if_pos (show (d₀ r : ℕ) = bl j (x, true) by rw [← ha, bψr])]; split_ifs <;> omega
        · rw [if_neg h]; exact Nat.zero_le _
    omega)
  -- blocks of the ends of the pairs
  have bI : ∀ (p : I), ∀ e ∈ E (Sum.inl p), ∀ s, bl j (e.1, s) = p.1 ∧ bl j (e.2, s) = p.1 + 1 := fun p e he s => by
    obtain ⟨⟨a, a', rfl⟩, -⟩ := e1 _ e he; exact ⟨bφi p a s, bψi p a' s⟩
  have bR : ∀ (r : ρ), ∀ e ∈ E (Sum.inr r), ∀ s, bl j (e.1, s) = s₀ r ∧ bl j (e.2, s) = d₀ r := fun r e he s => by
    obtain ⟨⟨a, a', rfl⟩, -⟩ := e1 _ e he; exact ⟨bφr r a s, bψr r a' s⟩
  have lo : ∀ r : ρ, s₀ r ≠ d₀ r := fun r h => r.2 h.symm
  have ne : ∀ l, ∀ e ∈ E l, bl j (e.1, true) ≠ bl j (e.2, true) := by
    rintro (p | r) e he
    · obtain ⟨h1, h2⟩ := bI p e he true; rw [h1, h2]; omega
    · obtain ⟨h1, h2⟩ := bR r e he true; rw [h1, h2]; exact fun h => lo r (Fin.ext h)
  have ne' : ∀ l, ∀ e ∈ E l, e.1 ≠ e.2 := fun l e he h => ne l e he (by rw [h])
  let G : SimpleGraph (Fin N) := fam E Set.univ
  have inG : ∀ l, ∀ e ∈ E l, G.Adj e.1 e.2 := fun l e he => ⟨ne' l e he, l, trivial, Or.inl he⟩
  let ring : ℕ → Bool → Finset (Pt N × Pt N) := fun i s => if h : i + 1 < k then up (E (Sum.inl ⟨⟨i, by omega⟩, h⟩)) s else ∅
  let rep : ρ × Bool → Finset (Pt N × Pt N) := fun l => up (if l.2 = true then E (Sum.inr l.1) else rev (E (Sum.inr l.1))) true
  have rg : ∀ i s x y, (x, y) ∈ ring i s → ∃ h : i + 1 < k, (x.1, y.1) ∈ E (Sum.inl ⟨⟨i, by omega⟩, h⟩) ∧ x.2 = s ∧ y.2 = !s := fun i s x y he => by
    simp only [ring] at he
    split_ifs at he with h
    · exact ⟨h, mem_up.1 he⟩
    · simp at he
  have rp : ∀ (r : ρ) s x y, (x, y) ∈ rep (r, s) → ((s = true ∧ (x.1, y.1) ∈ E (Sum.inr r)) ∨ (s = false ∧ (y.1, x.1) ∈ E (Sum.inr r))) ∧ x.2 = true ∧ y.2 = false :=
    fun r s x y he => by
      obtain ⟨h1, h2, h3⟩ := mem_up.1 he
      refine ⟨?_, h2, h3⟩
      cases s
      · right; simp only [Bool.false_eq_true, if_false] at h1; exact ⟨rfl, mem_rev.1 h1⟩
      · left; simp only [if_true] at h1; exact ⟨rfl, h1⟩
  have rpG : ∀ l x y, (x, y) ∈ rep l → G.Adj x.1 y.1 ∧ x.2 = true ∧ y.2 = false := fun ⟨r, s⟩ x y he => by
    obtain ⟨h1 | h1, h2, h3⟩ := rp r s x y he
    · exact ⟨inG _ _ h1.2, h2, h3⟩
    · exact ⟨(inG _ _ h1.2).symm, h2, h3⟩
  have hring : Ring (bip Prod.snd) (bl j) k c ring := by
    refine ⟨fun i s => ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun x => ?_, fun x => ?_⟩, fun i e he e' he' => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · obtain ⟨h, h1, h2, h3⟩ := rg i s e.1 e.2 he
      change e.1.2 ≠ e.2.2; rw [h2, h3]; simp
    · obtain ⟨h, h1, h2, h3⟩ := rg i s e.1 e.2 he; exact (bI _ _ h1 e.1.2).1
    · obtain ⟨h, h1, h2, h3⟩ := rg i s e.1 e.2 he; exact (bI _ _ h1 e.2.2).2
    · simp only [ring]; split_ifs
      · exact up_deg1 (e2 _) s x
      · simp
    · simp only [ring]; split_ifs
      · exact up_deg2 (e3 _) s x
      · simp
    · obtain ⟨-, -, h2, -⟩ := rg i true e.1 e.2 he; obtain ⟨-, -, h2', -⟩ := rg i false e'.1 e'.2 he'
      change e.1.2 ≠ e'.1.2; rw [h2, h2']; simp
    · obtain ⟨-, -, -, h2⟩ := rg i true e.1 e.2 he; obtain ⟨-, -, -, h2'⟩ := rg i false e'.1 e'.2 he'
      change e.2.2 ≠ e'.2.2; rw [h2, h2']; simp
  refine ⟨ρ, inferInstance, inferInstance, s₀, d₀, ring, rep, G, hring, ⟨fun r => ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun x => ?_, fun x => ?_⟩,
    fun r => ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun x => ?_, fun x => ?_⟩, fun l e he => (rpG l e.1 e.2 he).2, fun l e he => ?_, fun i s e he => ?_, lo, touch,
    fun l i s x y h => ?_, fun l l' x y hne h => ?_, fun W hW => ?_, fun W hW => ?_⟩, fun i s h => ?_, fun l => ?_, e5, fun x y h => ?_, fun x y h => ?_⟩
  · obtain ⟨-, h2, h3⟩ := rpG _ e.1 e.2 he; change e.1.2 ≠ e.2.2; rw [h2, h3]; simp
  · obtain ⟨h1 | h1, -, -⟩ := rp r true e.1 e.2 he
    · exact (bR r _ h1.2 e.1.2).1
    · exact absurd h1.1 (by simp)
  · obtain ⟨h1 | h1, -, -⟩ := rp r true e.1 e.2 he
    · exact (bR r _ h1.2 e.2.2).2
    · exact absurd h1.1 (by simp)
  · exact up_deg1 (by simp only [if_true]; exact e2 _) true x
  · exact up_deg2 (by simp only [if_true]; exact e3 _) true x
  · obtain ⟨-, h2, h3⟩ := rpG _ e.1 e.2 he; change e.1.2 ≠ e.2.2; rw [h2, h3]; simp
  · obtain ⟨h1 | h1, -, -⟩ := rp r false e.1 e.2 he
    · exact absurd h1.1 (by simp)
    · exact (bR r _ h1.2 e.1.2).2
  · obtain ⟨h1 | h1, -, -⟩ := rp r false e.1 e.2 he
    · exact absurd h1.1 (by simp)
    · exact (bR r _ h1.2 e.2.2).1
  · exact up_deg1 (by simp only [Bool.false_eq_true, if_false]; exact rev_deg1 (e3 _)) true x
  · exact up_deg2 (by simp only [Bool.false_eq_true, if_false]; exact rev_deg2 (e2 _)) true x
  · obtain ⟨h1, h2, h3⟩ := rpG l e.1 e.2 he
    exact ⟨by rw [h2, h3]; simp, h1⟩
  · obtain ⟨h, h1, h2, h3⟩ := rg i s e.1 e.2 he
    exact ⟨by rw [h2, h3]; simp, inG _ _ h1⟩
  · -- repair and ring are disjoint
    obtain ⟨r, s'⟩ := l
    obtain ⟨h1, -, -⟩ := rp r s' x y h
    have key : ∀ (p : I), (x.1, y.1) ∉ E (Sum.inl p) ∧ (y.1, x.1) ∉ E (Sum.inl p) := fun p => by
      rcases h1 with h1 | h1
      · exact e6 _ (Sum.inl p) (by simp) x.1 y.1 h1.2 (ne' _ _ h1.2)
      · exact (e6 _ (Sum.inl p) (by simp) y.1 x.1 h1.2 (ne' _ _ h1.2)).symm
    constructor
    · intro h'; obtain ⟨hh, h3, -⟩ := rg i s x y h'; exact (key _).1 h3
    · intro h'; obtain ⟨hh, h3, -⟩ := rg i s y x h'; exact (key _).2 h3
  · -- different repair bundles are disjoint
    obtain ⟨r, s⟩ := l
    obtain ⟨r', s'⟩ := l'
    obtain ⟨h1, hx, hy⟩ := rp r s x y h
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · obtain ⟨h1', -, -⟩ := rp r' s' x y h'
      by_cases hr : r = r'
      · subst hr
        have hss : s ≠ s' := fun e => hne (by rw [e])
        rcases h1 with h1 | h1 <;> rcases h1' with h2 | h2
        · exact hss (h1.1.trans h2.1.symm)
        · have a1 := (bR r _ h1.2 true).1; have a2 := (bR r _ h2.2 true).2
          exact lo r (Fin.ext (a1.symm.trans a2))
        · have a1 := (bR r _ h1.2 true).2; have a2 := (bR r _ h2.2 true).1
          exact lo r (Fin.ext (a2.symm.trans a1))
        · exact hss (h1.1.trans h2.1.symm)
      · have hne2 : (Sum.inr r : I ⊕ ρ) ≠ Sum.inr r' := fun e => hr (Sum.inr.inj e)
        rcases h1 with h1 | h1 <;> rcases h1' with h2 | h2
        · exact (e6 _ _ hne2 _ _ h1.2 (ne' _ _ h1.2)).1 h2.2
        · exact (e6 _ _ hne2 _ _ h1.2 (ne' _ _ h1.2)).2 h2.2
        · exact (e6 _ _ hne2 _ _ h1.2 (ne' _ _ h1.2)).2 h2.2
        · exact (e6 _ _ hne2 _ _ h1.2 (ne' _ _ h1.2)).1 h2.2
    · obtain ⟨-, hy', -⟩ := rp r' s' y x h'
      rw [hy] at hy'; exact absurd hy' (by simp)
  · refine (hσ W hW).trans ?_
    refine le_of_eq (card_bij (fun p hp => (⟨p, fun e => (mem_filter.1 hp).2.2 (by rw [e]; exact (mem_filter.1 hp).2.1)⟩ : ρ)) (fun p hp => ?_)
      (fun a _ b _ h => congrArg Subtype.val h) (fun r hr => ⟨r.1, ?_, rfl⟩))
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hr).2⟩
  · -- arrows into `W`: as many as out of `W`, for every permutation
    have key : ((univ : Finset (Fin 12 × Fin k)).filter fun p => p.2 ∈ W ∧ σ p.1 p.2 ∉ W).card = ((univ : Finset (Fin 12 × Fin k)).filter fun p => p.2 ∉ W ∧ σ p.1 p.2 ∈ W).card := by
      rw [card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      rw [← card_filter, ← card_filter]
      have h1 : ((univ : Finset (Fin k)).filter fun a => σ l a ∈ W).card = W.card :=
        card_bij (fun c _ => σ l c) (fun c hc => (mem_filter.1 hc).2) (fun _ _ _ _ h => (σ l).injective h) (fun w hw => ⟨(σ l).symm w, by simpa using hw, by simp⟩)
      have h2 := card_filter_add_card_filter_not (s := W) (fun a => σ l a ∈ W)
      have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)).filter fun a => σ l a ∈ W) (fun a => a ∈ W)
      rw [filter_filter, filter_filter] at h3
      have h4 : ((univ : Finset (Fin k)).filter fun a => σ l a ∈ W ∧ a ∈ W) = W.filter fun a => σ l a ∈ W := by ext a; simp [and_comm]
      have h5 : ((univ : Finset (Fin k)).filter fun a => a ∈ W ∧ σ l a ∉ W) = W.filter fun a => σ l a ∉ W := by ext a; simp
      have h6 : ((univ : Finset (Fin k)).filter fun a => a ∉ W ∧ σ l a ∈ W) = (univ : Finset (Fin k)).filter fun a => σ l a ∈ W ∧ a ∉ W := by ext a; simp [and_comm]
      rw [h5, h6]; rw [h4] at h3; omega
    refine (hσ W hW).trans (key.le.trans ?_)
    refine le_of_eq (card_bij (fun p hp => (⟨p, fun e => (mem_filter.1 hp).2.1 (by rw [← e]; exact (mem_filter.1 hp).2.2)⟩ : ρ)) (fun p hp => ?_)
      (fun a _ b _ h => congrArg Subtype.val h) (fun r hr => ⟨r.1, ?_, rfl⟩))
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hr).2⟩
  · simp only [ring, dif_pos h]; rw [up_card]; exact e4 _
  · simp only [rep]; rw [up_card]; split_ifs
    · exact e4 _
    · rw [rev_card]; exact e4 _
  · obtain ⟨-, l, -, h | h⟩ := h
    · exact (e1 l _ h).2
    · exact fun h' => (e1 l _ h).2 h'.symm
  · obtain ⟨-, l, -, h | h⟩ := h
    · exact ne l _ h
    · exact (ne l _ h).symm

end Jackson
