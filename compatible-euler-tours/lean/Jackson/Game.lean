module

public import Jackson.Splice

/-! # The game at a vertex, and one tour from one round -/

@[expose] public section

namespace Jackson
open Function

variable {V U : Type*}

/-- The graph `H` without the edges of the reply `P`. -/
def remove (H : SimpleGraph V) (P : V → V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ P x ≠ y ∧ P y ≠ x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩

/-- A graph of maximum degree at most `b`. -/
def DegLE (b : ℕ) (Z : SimpleGraph V) : Prop := ∀ x, (Z.neighborSet x).encard ≤ b

/-- `k` more rounds can be won on the board `K` if `H` is the graph of unspent edges. -/
def Win (K : SimpleGraph V) (b : ℕ) : ℕ → SimpleGraph V → Prop
  | 0, _ => True
  | k + 1, H => ∀ (F : V → V) (Z : SimpleGraph V), Involutive F → (∀ x, K.Adj x (F x)) → DegLE b Z →
      ∃ P, Solves F P ∧ (∀ x, H.Adj x (P x) ∧ ¬ Z.Adj x (P x)) ∧ Win K b k (remove H P)

lemma Win.mono {K : SimpleGraph V} {b k k' : ℕ} (h : k' ≤ k) {H : SimpleGraph V} (w : Win K b k H) : Win K b k' H := by
  induction k generalizing k' H with
  | zero => rw [Nat.le_zero.1 h]; trivial
  | succ k ih =>
    cases k' with
    | zero => trivial
    | succ k' =>
      intro F Z h1 h2 h3
      obtain ⟨P, a, c, d⟩ := w F Z h1 h2 h3
      exact ⟨P, a, c, ih (Nat.le_of_succ_le_succ h) d⟩

/-- Only the isomorphism type of the board matters. -/
lemma Win.transfer {V' : Type*} (e : V ≃ V') {K : SimpleGraph V} {K' : SimpleGraph V'}
    (hK : ∀ x y, K.Adj x y ↔ K'.Adj (e x) (e y)) {b k : ℕ} {H : SimpleGraph V} {H' : SimpleGraph V'}
    (hH : ∀ x y, H.Adj x y ↔ H'.Adj (e x) (e y)) (w : Win K b k H) : Win K' b k H' := by
  induction k generalizing H H' with
  | zero => trivial
  | succ k ih =>
    intro F Z h1 h2 h3
    obtain ⟨P, ⟨a1, a2, a3⟩, c, d⟩ := w (fun x => e.symm (F (e x))) (Z.comap e) (fun x => by simp [h1 (e x)])
      (fun x => by rw [hK]; simpa using h2 (e x)) (fun x => by
        have : (Z.comap e).neighborSet x = e.symm '' (Z.neighborSet (e x)) := by
          ext y; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
          exact ⟨fun h => ⟨e y, h, by simp⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
        rw [this, e.symm.injective.encard_image]; exact h3 _)
    refine ⟨fun y => e (P (e.symm y)), ⟨fun y => by simp [a1 (e.symm y)], fun y => ?_, fun x y hx hy S c1 c2 hxS => ?_⟩,
      fun y => ?_, ih (fun x y => ?_) d⟩
    · have := a2 (e.symm y)
      rw [← e.symm.injective.eq_iff, e.symm_apply_apply, this, Equiv.apply_symm_apply, e.symm.injective.eq_iff]
    · have := a3 (e.symm x) (e.symm y) (by simpa using hx) (by simpa using hy) (e ⁻¹' S)
        (fun z hz => by simpa using c1 _ hz) (fun z hz => by simpa using c2 _ hz) (by simpa using hxS)
      simpa using this
    · have := c (e.symm y)
      rw [hH, SimpleGraph.comap_adj] at this
      simpa using this
    · simp [remove, hH]

section Round
variable [Fintype V] [DecidableEq V] [DecidableEq U]

/-- The points at a vertex. -/
abbrev Pts (v : V → U) (u : U) := {x : V // v x = u}

/-- One round of the game at every vertex gives a transition system that forms a single closed walk with `F`. -/
theorem round {K : SimpleGraph V} (hK : IsBoard K) (v : V → U) (F T₀ : V → V)
    (hF : Involutive F) (bF : ∀ z, K.Adj z (F z)) (hT₀ : Involutive T₀) (bT₀ : ∀ z, K.Adj z (T₀ z))
    (vT₀ : ∀ z, v (T₀ z) = v z)
    (hconn : ∀ W : Set U, (∀ z, v z ∈ W → v (F z) ∈ W) → ∀ x y, v x ∈ W → v y ∈ W)
    {b k : ℕ} (H : ∀ u, SimpleGraph (Pts v u)) (hH : ∀ u x y, (H u).Adj x y → K.Adj x y) (w : ∀ u, Win (K.comap Subtype.val) b (k + 1) (H u))
    (Z : ∀ u, SimpleGraph (Pts v u)) (hZ : ∀ u, DegLE b (Z u)) :
    ∃ (T : V → V) (hv : ∀ z, v (T z) = v z), Solves F T ∧
      (∀ z, (H (v z)).Adj ⟨z, rfl⟩ ⟨T z, hv z⟩ ∧ ¬ (Z (v z)).Adj ⟨z, rfl⟩ ⟨T z, hv z⟩) ∧
      ∀ u, ∃ P : Pts v u → Pts v u, (∀ x, (P x : V) = T x) ∧ Win (K.comap Subtype.val) b k (remove (H u) P) := by
  let R : U → (V → V) → Prop := fun u P => ∃ Q : Pts v u → Pts v u, (∀ x, (Q x : V) = P x) ∧
    (∀ x, (H u).Adj x (Q x) ∧ ¬ (Z u).Adj x (Q x)) ∧ Win (K.comap Subtype.val) b k (remove (H u) Q)
  obtain ⟨T, sT, vT, h⟩ := splice hK v F T₀ hF (fun z _ => bF z) hT₀ (fun z _ => bT₀ z)
    (fun z => iff_of_false (bT₀ z).ne' (bF z).ne') vT₀ R (fun u f f1 f2 f3 => by
      have f3' : ∀ z, f z ≠ z ↔ v z = u := fun z => (f3 z).trans (and_iff_right (bF z).ne')
      have hv : ∀ x : Pts v u, v (f x) = u := fun x => by
        rw [← f3', f1 x]; exact ((f3' x).2 x.2).symm
      obtain ⟨Q, q1, q2, q3⟩ := w u (fun x => ⟨f x, hv x⟩) (Z u) (fun x => Subtype.ext (f1 x))
        (fun x => f2 x ((f3' x).2 x.2)) (hZ u)
      let P : V → V := fun z => if h : v z = u then Q ⟨z, h⟩ else z
      have p1 : ∀ x : Pts v u, P x = Q x := fun x => by simp [P, x.2]
      have p2 : ∀ z, v z ≠ u → P z = z := fun z h => by simp [P, h]
      have p3 : ∀ z, P z ≠ z ↔ v z = u := fun z => by
        by_cases h : v z = u
        · refine iff_of_true (fun e => ?_) h
          have e1 : Q ⟨z, h⟩ = ⟨z, h⟩ := Subtype.ext ((p1 ⟨z, h⟩).symm.trans e)
          exact ((f3' z).2 h) (congrArg Subtype.val ((q1.supp ⟨z, h⟩).1 e1))
        · exact iff_of_false (by simp [p2 z h]) h
      refine ⟨P, ⟨fun z => ?_, fun z => ?_, fun x y hx hy S c1 c2 hxS => ?_⟩, ⟨Q, fun x => (p1 x).symm, q2, q3⟩,
        fun z hz => ?_⟩
      · by_cases h : v z = u
        · have := p1 ⟨z, h⟩
          simp only at this
          rw [this, p1, q1.inv]
        · rw [p2 z h, p2 z h]
      · rw [← not_iff_not]; exact (p3 z).trans (f3' z).symm
      · have hxu := (f3' x).1 hx
        have hyu := (f3' y).1 hy
        exact q1.conn ⟨x, hxu⟩ ⟨y, hyu⟩ (fun e => hx (congrArg Subtype.val e)) (fun e => hy (congrArg Subtype.val e))
          {x | (x : V) ∈ S} (fun z hz => c1 _ hz) (fun z hz => by
            have := c2 _ hz; rw [p1] at this; exact this) hxS
      · have h := (p3 z).1 hz
        have hs := q1.supp ⟨z, h⟩
        have e := p1 ⟨z, h⟩
        simp only at e
        rw [e]
        exact hH u _ _ (q2 ⟨z, h⟩).1)
    (fun W hW x y _ _ => hconn W (fun z => hW z (bF z).ne') x y)
  have loc : ∀ u, ∃ Q : Pts v u → Pts v u, (∀ x, (Q x : V) = T x) ∧
      (∀ x, (H u).Adj x (Q x) ∧ ¬ (Z u).Adj x (Q x)) ∧ Win (K.comap Subtype.val) b k (remove (H u) Q) := fun u => by
    obtain ⟨P, ⟨Q, q1, q2, q3⟩, hP⟩ := h u
    exact ⟨Q, fun x => by rw [q1, hP x (bF x).ne' x.2], q2, q3⟩
  refine ⟨T, vT, sT, fun z => ?_, fun u => ?_⟩
  · obtain ⟨Q, q1, q2, -⟩ := loc (v z)
    have := q2 ⟨z, rfl⟩
    have e : Q ⟨z, rfl⟩ = ⟨T z, vT z⟩ := Subtype.ext (q1 _)
    rwa [e] at this
  · obtain ⟨Q, q1, -, q3⟩ := loc u
    exact ⟨Q, q1, q3⟩

end Round
end Jackson
