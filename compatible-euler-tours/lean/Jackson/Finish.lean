module

public import Jackson.Round

/-! # One complete round, from a balanced partial reply -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `E` is a set of edges of degree at most `c` from block `i` to block `i'`. -/
structure Bundle (K : SimpleGraph V) (β : V → ℕ) (c : ℕ) (i i' : ℕ) (E : Finset (V × V)) : Prop where
  adj : ∀ e ∈ E, K.Adj e.1 e.2
  src : ∀ e ∈ E, β e.1 = i
  dst : ∀ e ∈ E, β e.2 = i'
  deg1 : ∀ x, (E.filter fun e => e.1 = x).card ≤ c
  deg2 : ∀ x, (E.filter fun e => e.2 = x).card ≤ c

open Classical in
/-- Edges of `E` that are no longer available. -/
noncomputable def spent (A : SimpleGraph V) (E : Finset (V × V)) : ℕ := (E.filter fun e => ¬ A.Adj e.1 e.2).card

/-- A large bundle remains usable. -/
theorem Bundle.robust {K : SimpleGraph V} {β : V → ℕ} {c i i' : ℕ} {E : Finset (V × V)} (h : Bundle K β c i i' E) {A Z : SimpleGraph V}
    {b q sB : ℕ} (hZ : DegLE b Z) (hB : (univ.filter fun z => β z = i).card ≤ sB)
    (hE : spent A E + 2 * (c * q) + (b + 1) * sB < E.card) : Robust Z q fun x x' => (x, x') ∈ E ∧ A.Adj x x' := by
  classical
  intro S f hS hf
  let B1 := E.filter fun e => ¬ A.Adj e.1 e.2
  let B2 := S.biUnion fun x => E.filter fun e => e.1 = x
  let B3 := S.biUnion fun x => E.filter fun e => e.2 = x
  let B4 := (univ.filter fun z => β z = i).biUnion fun x => ((univ.filter fun y => Z.Adj x y) ∪ {f x}).image fun y => (x, y)
  have c2 : B2.card ≤ c * q := (card_biUnion_le_card_mul _ _ c fun x _ => h.deg1 x).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hS)
  have c3 : B3.card ≤ c * q := (card_biUnion_le_card_mul _ _ c fun x _ => h.deg2 x).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hS)
  have c4 : B4.card ≤ (b + 1) * sB := by
    refine (card_biUnion_le_card_mul _ _ (b + 1) fun x _ => card_image_le.trans ((card_union_le _ _).trans ?_)).trans
      (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hB)
    rw [card_singleton]
    have := hZ x
    have e1 : Z.neighborSet x = ((univ.filter fun y => Z.Adj x y : Finset V) : Set V) := by ext; simp
    rw [e1, Set.encard_coe_eq_coe_finsetCard] at this
    have : (univ.filter fun y => Z.Adj x y).card ≤ b := by exact_mod_cast this
    omega
  have hex : ∃ e ∈ E, e ∉ B1 ∪ (B2 ∪ (B3 ∪ B4)) := by
    by_contra hc
    push Not at hc
    have h1 := card_le_card (show E ⊆ B1 ∪ (B2 ∪ (B3 ∪ B4)) from hc)
    have h2 := card_union_le B1 (B2 ∪ (B3 ∪ B4))
    have h3 := card_union_le B2 (B3 ∪ B4)
    have h4 := card_union_le B3 B4
    have h5 : B1.card = spent A E := by unfold spent; congr
    omega
  obtain ⟨⟨x, y⟩, he, hn⟩ := hex
  simp only [mem_union, not_or] at hn
  obtain ⟨n1, n2, n3, n4⟩ := hn
  refine ⟨x, y, ⟨he, ?_⟩, fun hx => n2 ?_, fun hy => n3 ?_, fun hz => n4 ?_, fun hfx => n4 ?_⟩
  · by_contra h'; exact n1 (mem_filter.2 ⟨he, h'⟩)
  · exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨he, rfl⟩⟩
  · exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨he, rfl⟩⟩
  · exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, h.src _ he⟩, mem_image.2 ⟨y, by simp [hz], rfl⟩⟩
  · exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, h.src _ he⟩, mem_image.2 ⟨y, by simp [hfx], rfl⟩⟩

/-- The ring: two bundles for every pair of consecutive blocks. -/
structure Ring (K : SimpleGraph V) (β : V → ℕ) (k c : ℕ) (ring : ℕ → Bool → Finset (V × V)) : Prop where
  bundle : ∀ i s, Bundle K β c i (i + 1) (ring i s)
  cross : ∀ i, ∀ e ∈ ring i true, ∀ e' ∈ ring i false, (e.1 ≠ e'.1 → K.Adj e.1 e'.1) ∧ (e.2 ≠ e'.2 → K.Adj e.2 e'.2)

open Classical in
/-- From a balanced partial reply `J` to a reply `P`. -/
theorem finish {K : SimpleGraph V} (hK : IsBoard K) (β : V → ℕ) (k : ℕ) (hk : 1 ≤ k) (hβ : ∀ x, β x < k) {c : ℕ} {ring : ℕ → Bool → Finset (V × V)}
    (hr : Ring K β k c ring) (A Z : SimpleGraph V) (hA : ∀ x y, A.Adj x y → K.Adj x y) {b : ℕ} (hZ : DegLE b Z)
    {F f J T₀ : V → V} (hP : Part K F f J) (hT : Bal β K f T₀)
    (hJ : ∀ z, J z ≠ z → A.Adj z (J z) ∧ ¬ Z.Adj z (J z) ∧ β (J z) ≠ β z) (hF : ∀ x, F x ≠ x)
    {c₀ q l : ℕ} (hc : ∀ j, (cov β f j).card ≤ c₀) (hq : 2 * c₀ + 12 ≤ q) (hl : c₀ + 4 ≤ l)
    (rob : ∀ i s, i + 1 < k → Robust Z q fun x x' => (x, x') ∈ ring i s ∧ A.Adj x x')
    (G G' : ∀ B, SimpleGraph (Pts β B) → Prop) (hG : ∀ B, G B (inside β B A))
    (hstep : ∀ B (F' : Pts β B → Pts β B) (Z' : SimpleGraph (Pts β B)), Involutive F' →
      (∀ x, F' x ≠ x → (inside β B K).Adj x (F' x)) → (univ.filter fun x => F' x = x).card ≤ l → DegLE b Z' → G B (inside β B A) →
      ∃ P, Solves F' P ∧ (∀ x, P x ≠ x → (inside β B A).Adj x (P x) ∧ ¬ Z'.Adj x (P x)) ∧ G' B (remove (inside β B A) P)) :
    ∃ P, Solves F P ∧ (∀ x, A.Adj x (P x) ∧ ¬ Z.Adj x (P x)) ∧ (∀ B, G' B (inside β B (remove A P))) ∧ (∀ x, J x ≠ x → P x = J x) ∧
      (∀ x, β (P x) ≠ β x → J x = P x ∨ ∃ i s, (x, P x) ∈ ring i s ∨ (P x, x) ∈ ring i s) ∧
      ∀ i s, ((ring i s).filter fun e => P e.1 = e.2 ∧ J e.1 ≠ e.2).card ≤ 2 := by
  obtain ⟨f', J', T', pf, bf, cf, sf, tj, Q, q1, q2⟩ := linkAll hK β k (fun i x x' => (x, x') ∈ ring i true ∧ A.Adj x x')
    (fun i x x' => (x, x') ∈ ring i false ∧ A.Adj x x') Z hq
    (fun i x x' h => ⟨(hr.bundle i true).adj _ h.1, (hr.bundle i true).src _ h.1, (hr.bundle i true).dst _ h.1⟩)
    (fun i x x' h => ⟨(hr.bundle i false).adj _ h.1, (hr.bundle i false).src _ h.1, (hr.bundle i false).dst _ h.1⟩)
    (fun i x x' y y' h h' => hr.cross i _ h.1 _ h'.1) (fun i hi => rob i true hi) (fun i hi => rob i false hi) hP hT hc (k - 1)
    (by omega)
  have qe : ∀ i, ∀ e ∈ Q i, (∃ s, e ∈ ring i s) ∧ A.Adj e.1 e.2 ∧ ¬ Z.Adj e.1 e.2 ∧ β e.1 = i ∧ β e.2 = i + 1 := fun i e he => by
    obtain ⟨h, hz⟩ := (q1 i).2.2 e he
    rcases h with h | h
    · exact ⟨⟨true, h.1⟩, h.2, hz, (hr.bundle i true).src _ h.1, (hr.bundle i true).dst _ h.1⟩
    · exact ⟨⟨false, h.1⟩, h.2, hz, (hr.bundle i false).src _ h.1, (hr.bundle i false).dst _ h.1⟩
  have hJ' : ∀ z, J' z ≠ z → A.Adj z (J' z) ∧ ¬ Z.Adj z (J' z) ∧ β (J' z) ≠ β z := fun z hz => by
    rcases q2 z hz with h | ⟨i, h | h⟩
    · rw [← h] at hz ⊢; exact hJ z hz
    · obtain ⟨-, a, b, c, d⟩ := qe i _ h
      exact ⟨a, b, by simp only at c d; omega⟩
    · obtain ⟨-, a, b, c, d⟩ := qe i _ h
      exact ⟨a.symm, fun h => b h.symm, by simp only at c d; omega⟩
  have hconn : ∀ X : Set ℕ, Closed β f' X → ∀ x y, β x ∈ X → β y ∈ X := fun X hX x y hx => by
    have key : ∀ m, m < k → (m ∈ X ↔ 0 ∈ X) := fun m => by
      induction m with
      | zero => exact fun _ => Iff.rfl
      | succ m ih => exact fun hm => (sf m (by omega) X hX).symm.trans (ih (by omega))
    exact (key _ (hβ y)).2 ((key _ (hβ x)).1 hx)
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := complete hK β A Z hA hZ pf bf hJ' hconn hF (l := l)
    (fun j => (cf j).trans (by split_ifs <;> omega)) G G' hG hstep
  refine ⟨P, p1, p2, p5, fun x hx => ?_, fun x hx => ?_, fun i s => ?_⟩
  · have h := tj x hx
    rw [← h]; exact p4 x (by rw [h]; exact hx)
  · have h := p3 x hx
    have hz : J' x ≠ x := fun e => hx (by rw [← h, e])
    rcases q2 x hz with h' | ⟨i, h' | h'⟩
    · exact Or.inl (h'.trans h)
    · obtain ⟨⟨s, hs⟩, -⟩ := qe i _ h'
      rw [h] at hs; exact Or.inr ⟨i, s, Or.inl hs⟩
    · obtain ⟨⟨s, hs⟩, -⟩ := qe i _ h'
      rw [h] at hs; exact Or.inr ⟨i, s, Or.inr hs⟩
  · refine (card_le_card (t := Q i) fun e he => ?_).trans (q1 i).1
    obtain ⟨he, h1, h2⟩ := mem_filter.1 he
    have b1 := (hr.bundle i s).src e he
    have b2 := (hr.bundle i s).dst e he
    have hx : β (P e.1) ≠ β e.1 := by rw [h1, b1, b2]; omega
    have h := p3 _ hx
    have hz : J' e.1 ≠ e.1 := fun e' => hx (by rw [← h, e'])
    rcases q2 _ hz with h' | ⟨i', h' | h'⟩
    · exact absurd (h'.trans (h.trans h1)) h2
    · rw [h, h1] at h'
      obtain ⟨-, -, -, c1, -⟩ := qe i' _ h'
      have : i' = i := by simp only at c1; omega
      rw [← this]; exact h'
    · rw [h, h1] at h'
      obtain ⟨-, -, -, c1, c2⟩ := qe i' _ h'
      exfalso; simp only at c1 c2; omega

end Jackson
