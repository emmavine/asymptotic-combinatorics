module

public import Jackson.PhaseOrd
public import Jackson.NearBal
public import Jackson.Flow

/-! # One round of clearing in the bipartite setting, with repair of the balance -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Edges between blocks that are not reserved. -/
def crossF (β : V → ℕ) (Fm A : SimpleGraph V) : SimpleGraph V where
  Adj x y := A.Adj x y ∧ β y ≠ β x ∧ ¬ Fm.Adj x y
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, fun h => h3 h.symm⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

/-- Covered points on one side of a block. -/
def side (β : V → ℕ) (sd : V → Bool) (J : V → V) (B : ℕ) (s : Bool) : ℕ := (univ.filter fun x => (β x = B ∧ sd x = s) ∧ J x ≠ x).card

/-- The data of the repair bundles: the arrows of a multigraph, in both directions. -/
structure Rep (sd : V → Bool) (β : V → ℕ) (k c κ : ℕ) {ρ : Type} [Fintype ρ] (s₀ d₀ : ρ → Fin k) (ring : ℕ → Bool → Finset (V × V))
    (rep : ρ × Bool → Finset (V × V)) (Fm : SimpleGraph V) : Prop where
  bundle : ∀ r, Bundle (bip sd) β c (s₀ r) (d₀ r) (rep (r, true))
  bundle' : ∀ r, Bundle (bip sd) β c (d₀ r) (s₀ r) (rep (r, false))
  sides : ∀ l, ∀ e ∈ rep l, sd e.1 = true ∧ sd e.2 = false
  inF : ∀ l, ∀ e ∈ rep l, Fm.Adj e.1 e.2
  ringF : ∀ i s, ∀ e ∈ ring i s, Fm.Adj e.1 e.2
  loop : ∀ r, s₀ r ≠ d₀ r
  touch : ∀ B : ℕ, ∑ r, ((if (s₀ r : ℕ) = B then 1 else 0) + (if (d₀ r : ℕ) = B then 1 else 0)) ≤ κ
  d1 : ∀ l i s x y, (x, y) ∈ rep l → (x, y) ∉ ring i s ∧ (y, x) ∉ ring i s
  d2 : ∀ l l' x y, l ≠ l' → (x, y) ∈ rep l → (x, y) ∉ rep l' ∧ (y, x) ∉ rep l'
  exp : ∀ W : Finset (Fin k), 2 * W.card ≤ k → W.card ≤ (univ.filter fun r => s₀ r ∈ W ∧ d₀ r ∉ W).card
  exp' : ∀ W : Finset (Fin k), 2 * W.card ≤ k → W.card ≤ (univ.filter fun r => s₀ r ∉ W ∧ d₀ r ∈ W).card

open Classical in
lemma side_frees (β : V → ℕ) (sd : V → Bool) {K : SimpleGraph V} {F f J : V → V} (hF : ∀ x, F x ≠ x) (h : Part K F f J) (B : ℕ) (s : Bool) :
    side β sd J B s + frees f (fun x => β x = B ∧ sd x = s) = (univ.filter fun x => β x = B ∧ sd x = s).card := by
  rw [side, frees, ← card_filter_add_card_filter_not (s := univ.filter fun x => β x = B ∧ sd x = s) (fun x => J x ≠ x), filter_filter, filter_filter]
  congr 2
  ext x; simp only [mem_filter, mem_univ, true_and, not_not]
  constructor
  · rintro ⟨a, b⟩; exact ⟨b, h.disj x a⟩
  · rintro ⟨a, b⟩; exact ⟨((h.supp x).1 (hF x)).resolve_right (not_not.2 b), a⟩

open Classical in
lemma cov_sides (β : V → ℕ) (sd : V → Bool) {K : SimpleGraph V} {F f J : V → V} (hF : ∀ x, F x ≠ x) (h : Part K F f J) (B : ℕ) :
    (cov β f B).card = side β sd J B true + side β sd J B false := by
  rw [side, side, ← card_union_of_disjoint]
  · congr 1; ext x
    simp only [cov, mem_filter, mem_univ, true_and, mem_union]
    have e : f x = x ↔ J x ≠ x := ⟨fun e => ((h.supp x).1 (hF x)).resolve_left (not_not.2 e), fun e => by by_contra h'; exact e (h.disj x h')⟩
    rw [e]; cases sd x <;> simp [and_comm]
  · rw [disjoint_left]; intro x h1 h2
    have := (mem_filter.1 h1).2.1.2.symm.trans (mem_filter.1 h2).2.1.2
    exact absurd this (by simp)

section
variable {sd : V → Bool} {β : V → ℕ} {k c κ : ℕ} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {s₀ d₀ : ρ → Fin k} {ring : ℕ → Bool → Finset (V × V)}
  {rep : ρ × Bool → Finset (V × V)} {Fm : SimpleGraph V} {dP : V → ℕ} {p₀ : ℕ} {Pot : ∀ B, ℕ → SimpleGraph (Pts β B) → Prop}

open Classical in
/-- One round: a matching `J` in the leftover graph whose imbalance in every block is at most `z` is completed to a reply. -/
theorem bipRound (v : V) (hk : 1 ≤ k) (hβ : ∀ x, β x < k) (hr : Ring (bip sd) β k c ring) (hR : Rep sd β k c κ s₀ d₀ ring rep Fm)
    (heq : ∀ B, (univ.filter fun x => β x = B ∧ sd x = true).card = (univ.filter fun x => β x = B ∧ sd x = false).card)
    {A : SimpleGraph V} {d σ S z c₁ b sB rs u w l : ℕ} (h : St (bip sd) β k ring dP p₀ Pot A d σ) (hS : ∀ l, spent A (rep l) ≤ S) (hd : 1 ≤ d)
    (hsB : ∀ j, (univ.filter fun z => β z = j).card ≤ sB) (hrs : ∀ i s, i + 1 < k → rs ≤ (ring i s).card) (hrs' : ∀ l, rs ≤ (rep l).card)
    (hroom : σ + 2 * (c * (2 * (c₁ + κ * z) + 12)) + (b + 1) * sB < rs) (hroom' : S + 2 * (c * (2 * (c₁ + κ * z) + 12)) + (b + 1) * sB < rs)
    (hu : ∀ x, cdg β A x ≤ u) (hw : ∀ x, dP x ≤ p₀ + w ∧ p₀ ≤ dP x + w) (hl : u + w ≤ l) (hl' : c₁ + κ * z + 4 ≤ l)
    (hps : ∀ B, PotStep (inside β B (bip sd)) b (Pot B) d l) {F f J : V → V} {Z : SimpleGraph V} (hZ : DegLE b Z)
    (bF : ∀ x, (bip sd).Adj x (F x)) (hP : Part (bip sd) F f J) (hJ : ∀ x, J x ≠ x → (crossF β Fm A).Adj x (J x) ∧ ¬ Z.Adj x (J x))
    (hz : ∀ B < k, side β sd J B true ≤ side β sd J B false + z ∧ side β sd J B false ≤ side β sd J B true + z) (hc : ∀ B, (cov β f B).card ≤ c₁) :
    ∃ P, Solves F P ∧ (∀ x, A.Adj x (P x) ∧ ¬ Z.Adj x (P x)) ∧ St (bip sd) β k ring dP p₀ Pot (remove A P) (d - 1) (σ + 2) ∧
      (∀ l, spent (remove A P) (rep l) ≤ S + z) ∧ (∀ x, J x ≠ x → P x = J x) ∧ (∀ x, (crossF β Fm A).Adj x (P x) → J x = P x) := by
  have hFx : ∀ x, F x ≠ x := fun x => (bF x).ne'
  -- the demand of every block
  let dem : Fin k → ℤ := fun B => (frees f fun x => β x = B ∧ sd x = true) - (frees f fun x => β x = B ∧ sd x = false)
  have sf := side_frees β sd hFx hP
  have dem1 : ∀ B, |dem B| ≤ z := fun B => by
    have h1 := sf B true; have h2 := sf B false; have h3 := heq B; have h4 := hz B B.2
    simp only [dem]; rw [abs_le]; constructor <;> omega
  have tot : ∀ s, ∑ B : Fin k, frees f (fun x => β x = B ∧ sd x = s) = (univ.filter fun x => f x ≠ x ∧ sd x = s).card := fun s => by
    rw [Fin.sum_univ_eq_sum_range (fun B => frees f fun x => β x = B ∧ sd x = s) k, card_eq_sum_card_fiberwise (f := β) (t := range k) fun x _ => mem_coe.2 (mem_range.2 (hβ x))]
    refine sum_congr rfl fun B _ => ?_
    rw [frees, filter_filter]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; tauto
  have dem0 : ∑ B, dem B = 0 := by
    simp only [dem, sum_sub_distrib]
    rw [← Nat.cast_sum, ← Nat.cast_sum, tot, tot, sub_eq_zero, Nat.cast_inj]
    refine card_bij (fun x _ => f x) (fun x hx => ?_) (fun a _ b _ h => hP.finv.injective h) (fun y hy => ⟨f y, ?_, hP.finv y⟩)
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      have h3 : sd x ≠ sd (f x) := hP.fK x h1
      refine mem_filter.2 ⟨mem_univ _, by rw [hP.finv]; exact h1.symm, ?_⟩
      rw [h2] at h3; simpa using h3.symm
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
      have h3 : sd y ≠ sd (f y) := hP.fK y h1
      refine mem_filter.2 ⟨mem_univ _, by rw [hP.finv]; exact h1.symm, ?_⟩
      rw [h2] at h3; simpa using h3.symm
  obtain ⟨φ, φ1, φ2⟩ := integral_flow s₀ d₀ hR.exp hR.exp' dem z dem1 dem0
  -- the demands
  let cnt : ρ × Bool → ℕ := fun l => if l.2 = true then (φ l.1).toNat else (-φ l.1).toNat
  have cz : ∀ l, cnt l ≤ z := fun l => by
    have := abs_le.1 (φ1 l.1); simp only [cnt]; split_ifs <;> omega
  let sr : ρ × Bool → ℕ := fun l => if l.2 = true then s₀ l.1 else d₀ l.1
  let ds : ρ × Bool → ℕ := fun l => if l.2 = true then d₀ l.1 else s₀ l.1
  have bun : ∀ l, Bundle (bip sd) β c (sr l) (ds l) (rep l) := by rintro ⟨r, s⟩; cases s; exacts [hR.bundle' r, hR.bundle r]
  let τ := Σ l : ρ × Bool, Fin (cnt l)
  have sumτ : ∀ g : ρ × Bool → ℕ, ∑ t : τ, g t.1 = ∑ l, cnt l * g l := fun g => by
    rw [Fintype.sum_sigma]; exact sum_congr rfl fun l _ => by simp
  have touch : ∀ j, ∑ t : τ, ((if sr t.1 = j then 1 else 0) + (if ds t.1 = j then 1 else 0)) ≤ κ * z := fun j => by
    rw [sumτ fun l => (if sr l = j then 1 else 0) + (if ds l = j then 1 else 0), Fintype.sum_prod_type]
    refine le_trans (sum_le_sum fun r _ => ?_) ((sum_mul _ _ _).symm.le.trans (Nat.mul_le_mul_right z (hR.touch j)))
    rw [Fintype.sum_bool]
    have hz' : cnt (r, true) + cnt (r, false) ≤ z := by have := abs_le.1 (φ1 r); simp only [cnt]; simp; omega
    simp only [sr, ds, if_true, Bool.false_eq_true, if_false]
    set a := (if (s₀ r : ℕ) = j then 1 else 0)
    set e := (if (d₀ r : ℕ) = j then 1 else 0)
    calc cnt (r, true) * (a + e) + cnt (r, false) * (e + a) = (a + e) * (cnt (r, true) + cnt (r, false)) := by ring
      _ ≤ (a + e) * z := Nat.mul_le_mul_left _ hz'
  obtain ⟨f', J', a, a', p1, p2, p3, p4, p5⟩ := addFin v (τ := τ) (isBoard_bip sd) β (fun t x x' => (x, x') ∈ rep t.1 ∧ A.Adj x x') (fun t => sr t.1) (fun t => ds t.1) Z
    (q := 2 * (c₁ + κ * z) + 12) (c₁ := c₁ + κ * z) (by omega) hP
    (fun t x x' h => ⟨(bun t.1).adj _ h.1, (bun t.1).src _ h.1, (bun t.1).dst _ h.1⟩)
    (fun t => (bun t.1).robust hZ (hsB _) (lt_of_le_of_lt (by have := hS t.1; omega) (lt_of_lt_of_le hroom' (hrs' t.1))))
    (fun j => add_le_add (hc j) (touch j))
  have aβ : ∀ t, β (a t) = sr t.1 ∧ β (a' t) = ds t.1 ∧ sd (a t) = true ∧ sd (a' t) = false := fun t =>
    ⟨(bun t.1).src _ (p2 t).1.1, (bun t.1).dst _ (p2 t).1.1, (hR.sides _ _ (p2 t).1.1).1, (hR.sides _ _ (p2 t).1.1).2⟩
  have bal : ∀ j, frees f' (fun x => β x = j ∧ sd x = true) = frees f' fun x => β x = j ∧ sd x = false := fun j => by
    by_cases hj : j < k
    swap
    · rw [frees_zero f' (p := fun x => β x = j ∧ sd x = true) fun x hx => hj (hx.1 ▸ hβ x),
        frees_zero f' (p := fun x => β x = j ∧ sd x = false) fun x hx => hj (hx.1 ▸ hβ x)]
    have h1 := p3 fun x => β x = j ∧ sd x = true
    have h2 := p3 fun x => β x = j ∧ sd x = false
    have e1 : ∑ t : τ, ((if β (a t) = j ∧ sd (a t) = true then 1 else 0) + (if β (a' t) = j ∧ sd (a' t) = true then 1 else 0)) =
        ∑ l, cnt l * (if sr l = j then 1 else 0) := by
      rw [← sumτ]; exact sum_congr rfl fun t _ => by obtain ⟨x1, x2, x3, x4⟩ := aβ t; simp [x1, x3, x4]
    have e2 : ∑ t : τ, ((if β (a t) = j ∧ sd (a t) = false then 1 else 0) + (if β (a' t) = j ∧ sd (a' t) = false then 1 else 0)) =
        ∑ l, cnt l * (if ds l = j then 1 else 0) := by
      rw [← sumτ]; exact sum_congr rfl fun t _ => by obtain ⟨x1, x2, x3, x4⟩ := aβ t; simp [x2, x3, x4]
    have h1 := h1.trans (congrArg (frees f' (fun x => β x = j ∧ sd x = true) + ·) (Eq.trans (sum_congr rfl fun _ _ => by congr) e1))
    have h2 := h2.trans (congrArg (frees f' (fun x => β x = j ∧ sd x = false) + ·) (Eq.trans (sum_congr rfl fun _ _ => by congr) e2))
    have fl := φ2 ⟨j, hj⟩
    have e3 : ((∑ l, cnt l * (if sr l = j then 1 else 0) : ℕ) : ℤ) - (∑ l, cnt l * (if ds l = j then 1 else 0) : ℕ) = net s₀ d₀ φ ⟨j, hj⟩ := by
      push_cast
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_sub_distrib, net]
      refine sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_bool, Fintype.sum_bool]
      have q1 : ((s₀ r : ℕ) = j) = (s₀ r = ⟨j, hj⟩) := propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have q2 : ((d₀ r : ℕ) = j) = (d₀ r = ⟨j, hj⟩) := propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have q3 : ((cnt (r, true) : ℕ) : ℤ) - (cnt (r, false) : ℕ) = φ r := by simp only [cnt]; simp
      simp only [sr, ds, if_true, Bool.false_eq_true, if_false, q1, q2]
      rw [← q3]
      split_ifs <;> ring
    simp only [dem] at fl
    omega
  obtain ⟨T₀, hT⟩ := bal_bip β sd f' bal
  have c0 : ∀ j, (cov β f' j).card ≤ c₁ + κ * z := fun j => by
    have h1 := cov_add_frees β f' j
    have h2 := cov_add_frees β f j
    have h3 := p3 fun x => β x = j
    have h4 := hc j
    have e1 : ∑ t : τ, ((if β (a t) = j then 1 else 0) + (if β (a' t) = j then 1 else 0)) = ∑ t : τ, ((if sr t.1 = j then 1 else 0) + (if ds t.1 = j then 1 else 0)) :=
      sum_congr rfl fun t _ => by rw [(aβ t).1, (aβ t).2.1]
    have h5 := touch j
    rw [← e1] at h5
    have h6 := h3.le.trans (Nat.add_le_add_left (by convert h5) _)
    omega
  have hJ' : ∀ x, J' x ≠ x → A.Adj x (J' x) ∧ ¬ Z.Adj x (J' x) ∧ β (J' x) ≠ β x := fun x hx => by
    have cr : ∀ t : τ, sr t.1 ≠ ds t.1 := fun t e => by
      have := hR.loop t.1.1
      simp only [sr, ds] at e
      split_ifs at e
      · exact this (Fin.ext e)
      · exact this (Fin.ext e.symm)
    rcases p5 x hx with h' | ⟨t, ⟨rfl, r4⟩ | ⟨rfl, r4⟩⟩
    · rw [← h'] at hx ⊢; exact ⟨(hJ x hx).1.1, (hJ x hx).2, (hJ x hx).1.2.1⟩
    · rw [r4, (aβ t).1, (aβ t).2.1]; exact ⟨(p2 t).1.2, (p2 t).2, (cr t).symm⟩
    · rw [r4, (aβ t).1, (aβ t).2.1]; exact ⟨(p2 t).1.2.symm, fun h => (p2 t).2 h.symm, cr t⟩
  obtain ⟨P, g1, g2, g3, g4, g5⟩ := h.round (isBoard_bip sd) hk hβ hr hd hsB hrs hroom hu hw hl hl' hps hZ bF p1 hT hJ' c0
  have JF : ∀ x, J x ≠ x → ¬ Fm.Adj x (J x) := fun x hx => (hJ x hx).1.2.2
  refine ⟨P, g1, g2, g5 (σ + 2) (fun i s hi => ?_), fun l => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have : ((ring i s).filter fun e => J' e.1 = e.2) = ∅ := filter_eq_empty_iff.2 fun e he h' => by
      have hne : J' e.1 ≠ e.1 := by rw [h']; exact ((hr.bundle i s).adj e he).ne'
      rcases p5 _ hne with h1 | ⟨t, ⟨r1, r4⟩ | ⟨r1, r4⟩⟩
      · rw [← h1] at h' hne
        have := JF _ hne; rw [h'] at this; exact this (hR.ringF i s e he)
      · have : e = (a t, a' t) := Prod.ext r1 (h'.symm.trans r4)
        exact (hR.d1 _ i s _ _ (p2 t).1.1).1 (this ▸ he)
      · have : e = (a' t, a t) := Prod.ext r1 (h'.symm.trans r4)
        exact (hR.d1 _ i s _ _ (p2 t).1.1).2 (this ▸ he)
    rw [this, card_empty, add_zero]
  · refine (spent_remove A g1.inv _).trans (add_le_add (hS l) ?_)
    have key : ∀ e ∈ (rep l).filter fun e => P e.1 = e.2, ∃ i : Fin (cnt l), e = (a ⟨l, i⟩, a' ⟨l, i⟩) := fun e he => by
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      have hbe : β (P e.1) ≠ β e.1 := by
        rw [h2, (bun l).src e h1, (bun l).dst e h1]
        have := hR.loop l.1
        simp only [sr, ds]; split_ifs
        · exact fun e => this (Fin.ext e.symm)
        · exact fun e => this (Fin.ext e)
      rcases g4 _ hbe with h3 | ⟨i, s, h3 | h3⟩
      · have hne : J' e.1 ≠ e.1 := by rw [h3]; exact fun e' => hbe (by rw [e'])
        rcases p5 _ hne with h4 | ⟨t, ⟨r1, r4⟩ | ⟨r1, r4⟩⟩
        · rw [← h4] at hne h3
          have := JF _ hne; rw [h3, h2] at this; exact absurd (hR.inF l e h1) this
        · have e1 : e = (a t, a' t) := Prod.ext r1 (h2.symm.trans (h3.symm.trans r4))
          have e2 : t.1 = l := by by_contra hne'; exact (hR.d2 _ _ _ _ hne' (p2 t).1.1).1 (e1 ▸ h1)
          obtain ⟨l', i⟩ := t
          simp only at e2; subst e2; exact ⟨i, e1⟩
        · have s1 := (hR.sides l e h1).1
          rw [r1, (aβ t).2.2.2] at s1; exact absurd s1 (by simp)
      · rw [h2] at h3; exact absurd h3 (hR.d1 l i s _ _ h1).1
      · rw [h2] at h3; exact absurd h3 (hR.d1 l i s _ _ h1).2
    refine le_trans ?_ (cz l)
    have hsub : ((rep l).filter fun e => P e.1 = e.2) ⊆ (univ : Finset (Fin (cnt l))).image fun i => (a ⟨l, i⟩, a' ⟨l, i⟩) := fun e he => by
      obtain ⟨i, hi⟩ := key e he; exact mem_image.2 ⟨i, mem_univ _, hi.symm⟩
    refine (card_le_card hsub).trans (card_image_le.trans (by simp))
  · rw [g3 x (by rw [p4 x hx]; exact hx), p4 x hx]
  · have hbe : β (P x) ≠ β x := hx.2.1
    rcases g4 x hbe with h3 | ⟨i, s, h3 | h3⟩
    · have hne : J' x ≠ x := by rw [h3]; exact fun e' => hbe (by rw [e'])
      rcases p5 _ hne with h4 | ⟨t, ⟨r1, r4⟩ | ⟨r1, r4⟩⟩
      · rw [h4, h3]
      · refine absurd (hR.inF _ _ (p2 t).1.1) ?_
        rw [← r1, ← r4, h3]; exact hx.2.2
      · refine absurd (hR.inF _ _ (p2 t).1.1).symm ?_
        change ¬ Fm.Adj (a' t) (a t)
        rw [← r1, ← r4, h3]; exact hx.2.2
    · exact absurd (hR.ringF i s _ h3) hx.2.2
    · exact absurd (hR.ringF i s _ h3).symm hx.2.2

end
end Jackson
