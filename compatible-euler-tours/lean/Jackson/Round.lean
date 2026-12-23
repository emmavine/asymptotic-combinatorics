module

public import Jackson.AddMany
public import Jackson.Game
public import Jackson.OneStep

/-! # Clearing the edges between the blocks, and completing a reply inside the blocks -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

section MaxJ

lemma cov_red {K : SimpleGraph V} {f : V → V} (hf : Involutive f) {β : V → ℕ} {x y : V} (hx : f x ≠ x) (hy : f y ≠ y)
    (hxy : K.Adj x y) (hb : β x ≠ β y) (h : f x ≠ y) (j : ℕ) :
    (cov β (red f x y) j).card ≤ (cov β f j).card + if j = β x ∨ j = β y then 1 else 0 := by
  classical
  have h1 := cov_add_frees β f j
  have h2 := cov_add_frees β (red f x y) j
  have h3 := frees_red hf hx hy hxy.ne h fun z => β z = j
  by_cases a : β x = j
  · by_cases b : β y = j
    · exact absurd (a.trans b.symm) hb
    · rw [if_pos (Or.inl a.symm)]; simp only [a, b, if_true, if_false] at h3; omega
  · by_cases b : β y = j
    · rw [if_pos (Or.inr b.symm)]; simp only [a, b, if_true, if_false] at h3; omega
    · simp only [a, b, if_false] at h3; omega

/-- A maximal admissible matching of edges of `U`. -/
theorem maxJ {K : SimpleGraph V} (hK : IsBoard K) (β : V → ℕ) (U Z : SimpleGraph V) (hU : ∀ x y, U.Adj x y → K.Adj x y ∧ β x ≠ β y)
    (q : ℕ) {F : V → V} (hF : Involutive F) (bF : ∀ x, K.Adj x (F x)) :
    ∃ f J, Part K F f J ∧ (∀ z, J z ≠ z → U.Adj z (J z) ∧ ¬ Z.Adj z (J z)) ∧ (∀ j, (cov β f j).card ≤ q) ∧
      ∀ x y, U.Adj x y → ¬ Z.Adj x y → f x ≠ x → f y ≠ y → f x ≠ y → q ≤ (cov β f (β x)).card ∨ q ≤ (cov β f (β y)).card := by
  classical
  let G : Finset ((V → V) × (V → V)) := univ.filter fun p => Part K F p.1 p.2 ∧
    (∀ z, p.2 z ≠ z → U.Adj z (p.2 z) ∧ ¬ Z.Adj z (p.2 z)) ∧ ∀ j, (cov β p.1 j).card ≤ q
  have ne : G.Nonempty := ⟨(F, id), mem_filter.2 ⟨mem_univ _, Part.refl hF fun x _ => bF x, by simp, fun j => by
    have : cov β F j = ∅ := filter_eq_empty_iff.2 fun z _ h => (bF z).ne h.1.symm
    rw [this]; simp⟩⟩
  obtain ⟨⟨f, J⟩, hG, hmax⟩ := exists_max_image G (fun p => (univ.filter fun z => p.2 z ≠ z).card) ne
  obtain ⟨h1, h2, h3⟩ : Part K F f J ∧ (∀ z, J z ≠ z → U.Adj z (J z) ∧ ¬ Z.Adj z (J z)) ∧ ∀ j, (cov β f j).card ≤ q := (mem_filter.1 hG).2
  refine ⟨f, J, h1, h2, h3, fun x y hxy hz hx hy hne => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨kxy, bxy⟩ := hU x y hxy
  have jx := h1.disj x hx
  have jy := h1.disj y hy
  have := hmax (red f x y, add J x y) (mem_filter.2 ⟨mem_univ _, h1.add hK hx hy kxy hne, fun z hz' => ?_, fun j => ?_⟩)
  · refine absurd this (not_le.2 (card_lt_card (ssubset_iff_of_subset (fun z hz' => ?_) |>.2 ⟨x, ?_, ?_⟩)))
    · simp only [mem_filter, mem_univ, true_and] at hz' ⊢
      have a1 : z ≠ x := fun e => hz' (e ▸ jx)
      have a2 : z ≠ y := fun e => hz' (e ▸ jy)
      simpa [add, a1, a2] using hz'
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      change add J x y x ≠ x; simp [add, kxy.ne']
    · exact fun h => (mem_filter.1 h).2 jx
  · by_cases a1 : z = x
    · subst a1; simp only [add, if_true]; exact ⟨hxy, hz⟩
    by_cases a2 : z = y
    · subst a2; simp only [add, a1, if_true, if_false]; exact ⟨hxy.symm, fun h => hz h.symm⟩
    simp only [add, a1, a2, if_false] at hz' ⊢; exact h2 z hz'
  · refine (cov_red h1.finv hx hy kxy bxy hne j).trans ?_
    by_cases a : j = β x ∨ j = β y
    · rw [if_pos a]; rcases a with rfl | rfl <;> omega
    · rw [if_neg a]; exact h3 j

open Classical in
/-- Edge-ends of `U` in block `j`. -/
noncomputable def ends (β : V → ℕ) (U : SimpleGraph V) (j : ℕ) : ℕ := ∑ z ∈ univ.filter (fun z => β z = j), dg U z

/-- The potential of a set of points in the clearing phase. -/
noncomputable def pen (β : V → ℕ) (U : SimpleGraph V) (q : ℕ) (S : Finset V) : ℕ := ∑ p ∈ S, (q * dg U p + ends β U (β p))

open Classical in
lemma dg_mono {U U' : SimpleGraph V} (h : ∀ x y, U'.Adj x y → U.Adj x y) (x : V) : dg U' x ≤ dg U x :=
  card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact h x y hy

open Classical in
lemma dg_lt {U U' : SimpleGraph V} (h : ∀ x y, U'.Adj x y → U.Adj x y) {x y : V} (h1 : U.Adj x y) (h2 : ¬ U'.Adj x y) : dg U' x + 1 ≤ dg U x :=
  card_lt_card (ssubset_iff_of_subset (fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact h x y hy) |>.2
    ⟨y, by simpa using h1, by simpa using h2⟩)

open Classical in
/-- One round of clearing: every star that survives has lost potential. -/
theorem clear_step {β : V → ℕ} {U U' Z : SimpleGraph V} {b q : ℕ} (hZ : DegLE b Z) {f J : V → V} (hf : Involutive f)
    (hfull : ∀ z, f z = z → J z ≠ z) (hJ : ∀ z, J z ≠ z → U.Adj z (J z)) (hU : ∀ x y, U'.Adj x y → U.Adj x y ∧ J x ≠ y)
    (hmax : ∀ x y, U.Adj x y → ¬ Z.Adj x y → f x ≠ x → f y ≠ y → f x ≠ y → q ≤ (cov β f (β x)).card ∨ q ≤ (cov β f (β y)).card)
    {x : V} {N : Finset V} (hN : ∀ y ∈ N, U'.Adj x y) (hNc : b + 2 ≤ N.card) :
    pen β U' q (insert x N) + q ≤ pen β U q (insert x N) := by
  have mono : ∀ x y, U'.Adj x y → U.Adj x y := fun x y h => (hU x y h).1
  have lose : ∀ z, f z = z → dg U' z + 1 ≤ dg U z := fun z hz =>
    dg_lt mono (hJ z (hfull z hz)) fun h => (hU _ _ h).2 rfl
  have em : ∀ j, ends β U' j + (cov β f j).card ≤ ends β U j := fun j => by
    have e : (cov β f j).card = ∑ z ∈ univ.filter (fun z => β z = j), if f z = z then 1 else 0 := by
      rw [← card_filter, cov, filter_filter]; congr 1; ext z; simp [and_comm]
    rw [e, ends, ends, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    split_ifs with h
    · exact lose z h
    · exact dg_mono mono z
  have tm : ∀ p, q * dg U' p + ends β U' (β p) ≤ q * dg U p + ends β U (β p) := fun p =>
    add_le_add (Nat.mul_le_mul_left _ (dg_mono mono p)) (by have := em (β p); omega)
  -- some point of the star loses `q`
  obtain ⟨p, hp, hlt⟩ : ∃ p ∈ insert x N, q * dg U' p + ends β U' (β p) + q ≤ q * dg U p + ends β U (β p) := by
    by_contra hc
    push Not at hc
    have fr : ∀ p ∈ insert x N, f p ≠ p := fun p hp e => by
      have h1 := hc p hp
      have h2 := lose p e
      have h3 := em (β p)
      have h4 := Nat.mul_le_mul_left q h2
      rw [mul_add, mul_one] at h4; omega
    have cv : ∀ p ∈ insert x N, (cov β f (β p)).card < q := fun p hp => by
      have h1 := hc p hp
      have h3 := em (β p)
      have h4 := Nat.mul_le_mul_left q (dg_mono mono p)
      omega
    have h1 : (N.filter fun y => Z.Adj x y).card ≤ b := by
      have h2 := hZ x
      have h3 : (((N.filter fun y => Z.Adj x y) : Finset V) : Set V).encard ≤ b :=
        (Set.encard_le_encard fun y hy => (mem_filter.1 hy).2).trans h2
      rw [Set.encard_coe_eq_coe_finsetCard] at h3
      exact_mod_cast h3
    have h2 : (N \ ((N.filter fun y => Z.Adj x y) ∪ {f x})).Nonempty := by
      rw [← card_pos]
      have h3 := le_card_sdiff ((N.filter fun y => Z.Adj x y) ∪ {f x}) N
      have h4 := card_union_le (N.filter fun y => Z.Adj x y) {f x}
      rw [card_singleton] at h4; omega
    obtain ⟨y, hy⟩ := h2
    simp only [mem_sdiff, mem_union, mem_filter, mem_singleton, not_or, not_and] at hy
    obtain ⟨yN, h3, h4⟩ := hy
    have hx' := mem_insert_self x N
    have hy' : y ∈ insert x N := mem_insert_of_mem yN
    rcases hmax x y (mono _ _ (hN y yN)) (h3 yN) (fr x hx') (fr y hy') (fun e => h4 e.symm) with h | h
    · exact absurd (cv x hx') (not_lt.2 h)
    · exact absurd (cv y hy') (not_lt.2 h)
  rw [pen, pen, ← add_sum_erase _ _ hp, ← add_sum_erase (insert x N) (fun p => q * dg U p + ends β U (β p)) hp]
  have := sum_le_sum (s := (insert x N).erase p) fun r _ => tm r
  omega

end MaxJ

section Complete

/-- The part of `H` inside block `B`. -/
abbrev inside (β : V → ℕ) (B : ℕ) (H : SimpleGraph V) : SimpleGraph (Pts β B) := H.comap Subtype.val

/-- Completion of a linked partial reply inside the blocks. `A` is the graph of edges that may be used. -/
theorem complete {K : SimpleGraph V} (hK : IsBoard K) (β : V → ℕ) (A Z : SimpleGraph V) (hA : ∀ x y, A.Adj x y → K.Adj x y)
    {b : ℕ} (hZ : DegLE b Z) {F f J T₀ : V → V} (hP : Part K F f J) (hT : Bal β K f T₀)
    (hJ : ∀ z, J z ≠ z → A.Adj z (J z) ∧ ¬ Z.Adj z (J z) ∧ β (J z) ≠ β z)
    (hconn : ∀ X : Set ℕ, Closed β f X → ∀ x y, β x ∈ X → β y ∈ X) (hF : ∀ x, F x ≠ x) {l : ℕ} (hl : ∀ j, (cov β f j).card ≤ l)
    (G G' : ∀ B, SimpleGraph (Pts β B) → Prop) (hG : ∀ B, G B (inside β B A))
    (hstep : ∀ B (F' : Pts β B → Pts β B) (Z' : SimpleGraph (Pts β B)), Involutive F' →
      (∀ x, F' x ≠ x → (inside β B K).Adj x (F' x)) → (univ.filter fun x => F' x = x).card ≤ l → DegLE b Z' → G B (inside β B A) →
      ∃ P, Solves F' P ∧ (∀ x, P x ≠ x → (inside β B A).Adj x (P x) ∧ ¬ Z'.Adj x (P x)) ∧ G' B (remove (inside β B A) P)) :
    ∃ P, Solves F P ∧ (∀ x, A.Adj x (P x) ∧ ¬ Z.Adj x (P x)) ∧ (∀ x, β (P x) ≠ β x → J x = P x) ∧ (∀ x, J x ≠ x → P x = J x) ∧
      ∀ B, G' B (inside β B (remove A P)) := by
  classical
  let R : ℕ → (V → V) → Prop := fun u P => ∃ Q : Pts β u → Pts β u, (∀ x, (Q x : V) = P x) ∧
    (∀ x, Q x ≠ x → (inside β u A).Adj x (Q x) ∧ ¬ (inside β u Z).Adj x (Q x)) ∧ (∀ x, Q x = x ↔ f x = x) ∧ G' u (remove (inside β u A) Q)
  obtain ⟨T, sT, vT, h⟩ := splice hK β f T₀ hP.finv hP.fK hT.inv hT.adj
    (fun z => not_iff_not.1 (hT.supp z)) hT.blk R (fun u g g1 g2 g3 => by
      have hv : ∀ x : Pts β u, β (g x) = u := fun x => by
        by_cases e : g x = x
        · rw [e]; exact x.2
        · have := (g3 (g x)).1 (by rw [g1 x]; exact Ne.symm e); exact this.2
      have hgf : ∀ x : Pts β u, g x = x ↔ f x = x := fun x => by
        have := g3 x; constructor
        · intro e; by_contra h'; exact this.2 ⟨h', x.2⟩ e
        · intro e; by_contra h'; exact (this.1 h').1 e
      obtain ⟨Q, q1, q2, q3⟩ := hstep u (fun x => ⟨g x, hv x⟩) (inside β u Z) (fun x => Subtype.ext (g1 x))
        (fun x hx => g2 x fun e => hx (Subtype.ext e)) (by
          refine le_trans (card_le_card_of_injOn (fun x => (x : V)) (fun x hx => ?_) (fun a _ b _ h => Subtype.ext h)) (hl u)
          have h1 := congrArg Subtype.val (mem_filter.1 hx).2
          exact mem_filter.2 ⟨mem_univ _, (hgf x).1 h1, x.2⟩)
        (fun x => by
          refine le_trans ?_ (hZ x)
          refine Set.encard_le_encard_of_injOn (f := Subtype.val) (fun y hy => hy) (fun a _ b _ h => Subtype.ext h)) (hG u)
      let P : V → V := fun z => if h : β z = u then Q ⟨z, h⟩ else z
      have p1 : ∀ x : Pts β u, P x = Q x := fun x => by simp [P, x.2]
      have p1' : ∀ z (h : β z = u), P z = Q ⟨z, h⟩ := fun z h => p1 ⟨z, h⟩
      have p2 : ∀ z, β z ≠ u → P z = z := fun z h => by simp [P, h]
      have Qs : ∀ x, Q x = x ↔ g x = x := fun x => (q1.supp x).trans ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
      refine ⟨P, ⟨fun z => ?_, fun z => ?_, fun x y hx hy S c1 c2 hxS => ?_⟩, ⟨Q, fun x => (p1 x).symm, q2, fun x => (Qs x).trans (hgf x), q3⟩,
        fun z hz => ?_⟩
      · by_cases h : β z = u
        · rw [p1' z h, p1, q1.inv]
        · rw [p2 z h, p2 z h]
      · by_cases h : β z = u
        · rw [p1' z h]; exact ⟨fun e => (Qs ⟨z, h⟩).1 (Subtype.ext e), fun e => congrArg Subtype.val ((Qs ⟨z, h⟩).2 e)⟩
        · rw [p2 z h]; refine iff_of_true rfl ?_
          by_contra e; exact h ((g3 z).1 e).2
      · have hxu := ((g3 x).1 hx).2
        have hyu := ((g3 y).1 hy).2
        exact q1.conn ⟨x, hxu⟩ ⟨y, hyu⟩ (fun e => hx (congrArg Subtype.val e)) (fun e => hy (congrArg Subtype.val e))
          {x | (x : V) ∈ S} (fun z hz => c1 _ hz) (fun z hz => by
            have := c2 _ hz; rw [p1] at this; exact this) hxS
      · by_cases h : β z = u
        · rw [p1' z h] at hz ⊢
          exact hA _ _ (q2 ⟨z, h⟩ fun e => hz (congrArg Subtype.val e)).1
        · exact absurd (p2 z h) hz)
    (fun W hW x y _ _ hx => hconn W hW x y hx)
  have sol := hP.lift T sT
  have jf : ∀ x, J x ≠ x → f x = x := fun x hx => by by_contra h'; exact hx (hP.disj x h')
  have full : ∀ x, J x = x → f x ≠ x := fun x hx => ((hP.supp x).1 (hF x)).resolve_right (not_not.2 hx)
  set P : V → V := fun x => if J x = x then T x else J x with hPd
  have P1 : ∀ x, J x = x → P x = T x := fun x hx => by simp [P, hx]
  have P2 : ∀ x, J x ≠ x → P x = J x := fun x hx => by simp [P, hx]
  refine ⟨P, sol, fun x => ?_, fun x hx => ?_, P2, fun B => ?_⟩
  · by_cases hx : J x = x
    · obtain ⟨P', ⟨Q, r1, r2, r3, -⟩, hP'⟩ := h (β x)
      have e : (Q ⟨x, rfl⟩ : V) = T x := by rw [r1, hP' x (full x hx) rfl]
      have := r2 ⟨x, rfl⟩ fun e' => full x hx ((r3 ⟨x, rfl⟩).1 e')
      rw [P1 x hx, ← e]; exact this
    · rw [P2 x hx]; exact ⟨(hJ x hx).1, (hJ x hx).2.1⟩
  · by_cases h' : J x = x
    · rw [P1 x h', vT] at hx; exact absurd rfl hx
    · exact (P2 x h').symm
  · obtain ⟨P', ⟨Q, r1, -, r3, r4⟩, hP'⟩ := h B
    convert r4 using 1
    ext x y
    have key : ∀ x y : Pts β B, x ≠ y → (P x = y ↔ Q x = y) := fun x y hxy => by
      by_cases hx : J x = x
      · rw [P1 x hx, hP' x (full x hx) x.2, ← r1, Subtype.ext_iff]
      · refine iff_of_false (fun e => ?_) (fun e => ?_)
        · rw [P2 x hx] at e
          exact (hJ x hx).2.2 (by rw [e, x.2, y.2])
        · exact hxy (((r3 x).2 (jf x hx)).symm.trans e)
    simp only [remove, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨a, b1, b2⟩
      have hxy : x ≠ y := fun e => a.ne (congrArg Subtype.val e)
      exact ⟨a, fun e => b1 ((key x y hxy).2 e), fun e => b2 ((key y x hxy.symm).2 e)⟩
    · rintro ⟨a, b1, b2⟩
      have hxy : x ≠ y := fun e => a.ne (congrArg Subtype.val e)
      exact ⟨a, fun e => b1 ((key x y hxy).1 e), fun e => b2 ((key y x hxy.symm).1 e)⟩

end Complete
end Jackson
