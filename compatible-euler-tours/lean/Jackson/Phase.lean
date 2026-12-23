module

public import Jackson.State
public import Jackson.Tours

/-! # Phases of a stage -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- `addMany` for demands indexed by a finite type. -/
theorem addFin (v : V) {τ : Type} [Fintype τ] {K : SimpleGraph V} (hK : IsBoard K) (β : V → ℕ) (E : τ → V → V → Prop) (src dst : τ → ℕ)
    (Z : SimpleGraph V) {q c₁ : ℕ} (hq : 2 * c₁ ≤ q) {F f₀ J₀ : V → V} (hP : Part K F f₀ J₀)
    (hE : ∀ l, ∀ x x', E l x x' → K.Adj x x' ∧ β x = src l ∧ β x' = dst l) (rob : ∀ l, Robust Z q (E l))
    (hc : ∀ j, (cov β f₀ j).card + ∑ l, ((if src l = j then 1 else 0) + (if dst l = j then 1 else 0)) ≤ c₁) :
    ∃ (f J : V → V) (a a' : τ → V), Part K F f J ∧ (∀ l, E l (a l) (a' l) ∧ ¬ Z.Adj (a l) (a' l)) ∧
      (∀ p : V → Prop, frees f₀ p = frees f p + ∑ l, ((if p (a l) then 1 else 0) + (if p (a' l) then 1 else 0))) ∧
      (∀ z, J₀ z ≠ z → J z = J₀ z) ∧
      ∀ z, J z ≠ z → J₀ z = J z ∨ ∃ l, (z = a l ∧ J z = a' l) ∨ (z = a' l ∧ J z = a l) := by
  let e := Fintype.equivFin τ
  set n := Fintype.card τ with hn
  have key : ∀ g : τ → ℕ, ∑ l ∈ range n, (if h : l < n then g (e.symm ⟨l, h⟩) else 0) = ∑ t, g t := fun g => by
    rw [← Fin.sum_univ_eq_sum_range (fun l => if h : l < n then g (e.symm ⟨l, h⟩) else 0) n, ← e.symm.sum_comp g]
    exact sum_congr rfl fun i _ => by simp
  obtain ⟨f, J, a, a', p1, p2, p3, p4, p5⟩ := addMany v hK β (fun l => if h : l < n then E (e.symm ⟨l, h⟩) else fun _ _ => False)
    (fun l => if h : l < n then src (e.symm ⟨l, h⟩) else 0) (fun l => if h : l < n then dst (e.symm ⟨l, h⟩) else 0) Z hq hP n
    (fun l hl x x' h => by simp only [hl, dif_pos] at h ⊢; exact hE _ x x' h) (fun l hl => by simp only [hl, dif_pos]; exact rob _)
    (fun j => by
      refine le_trans (le_of_eq ?_) (hc j)
      rw [← key]; congr 1
      exact sum_congr rfl fun l hl => by simp [mem_range.1 hl])
  refine ⟨f, J, fun t => a (e t), fun t => a' (e t), p1, fun t => ?_, fun p => ?_, p4, fun z hz => ?_⟩
  · have := p2 (e t) (e t).2
    simpa using this
  · rw [p3 p, ← key]; congr 1
    exact sum_congr rfl fun l hl => by simp [mem_range.1 hl]
  · rcases p5 z hz with h | ⟨l, hl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e.symm ⟨l, hl⟩, by simpa using h⟩

/-- Balance from matchings in every block. -/
lemma bal_exists {K : SimpleGraph V} (β : V → ℕ) (f : V → V)
    (h : ∀ j, ∃ t : {z : V // β z = j ∧ f z ≠ z} → {z : V // β z = j ∧ f z ≠ z}, Involutive t ∧ ∀ x : {z : V // β z = j ∧ f z ≠ z}, K.Adj x (t x)) :
    ∃ T, Bal β K f T := by
  obtain ⟨T, t1, t2, t3⟩ := fiber_inv (fun z => (β z, decide (f z = z))) (fun x y => (f x = x → y = x) ∧ (f x ≠ x → K.Adj x y)) (by
    rintro ⟨j, s⟩
    cases s
    · obtain ⟨t, h1, h2⟩ := h j
      let m : Pts (fun z => (β z, decide (f z = z))) (j, false) ≃ {z : V // β z = j ∧ f z ≠ z} :=
        Equiv.subtypeEquivRight fun z => by simp [Prod.ext_iff]
      refine ⟨fun x => m.symm (t (m x)), fun x => by simp [h1 (m x)], fun x => ⟨fun e => absurd e (m x).2.2, fun _ => h2 (m x)⟩⟩
    · exact ⟨id, fun _ => rfl, fun x => ⟨fun _ => rfl, fun e => absurd (by simpa using congrArg Prod.snd x.2) e⟩⟩)
  refine ⟨T, t1, fun x => ?_, fun x hx => (t3 x).2 fun e => hx ((t3 x).1 e), fun x => (Prod.ext_iff.1 (t2 x)).1⟩
  exact ⟨fun hx e => hx ((t3 x).1 e), fun hx => ((t3 x).2 hx).ne'⟩

lemma bal_ord (β : V → ℕ) (f : V → V) (h : ∀ j, Even (frees f fun z => β z = j)) : ∃ T, Bal β (⊤ : SimpleGraph V) f T := by
  classical
  refine bal_exists β f fun j => ?_
  obtain ⟨t, h1, h2⟩ := pairing {z : V // β z = j ∧ f z ≠ z} (by
    have := h j; rw [frees] at this
    rw [Fintype.card_subtype]; convert this using 3; exact and_comm)
  exact ⟨t, h1, fun x e => h2 x (Subtype.ext e.symm)⟩

lemma bal_bip (β : V → ℕ) (s : V → Bool) (f : V → V)
    (h : ∀ j, frees f (fun z => β z = j ∧ s z = true) = frees f fun z => β z = j ∧ s z = false) : ∃ T, Bal β (bip s) f T := by
  classical
  refine bal_exists β f fun j => ?_
  have cc : ∀ b, (univ.filter fun x : {z : V // β z = j ∧ f z ≠ z} => s x = b).card = frees f fun z => β z = j ∧ s z = b := fun b => by
    rw [frees]
    refine card_bij (fun x _ => (x : V)) (fun x hx => ?_) (fun a _ b _ h => Subtype.ext h) (fun z hz => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨x.2.2, x.2.1, hx⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact ⟨⟨z, hz.2.1, hz.1⟩, hz.2.2, rfl⟩
  obtain ⟨t, h1, h2⟩ := pairing_bip {z : V // β z = j ∧ f z ≠ z} (fun x => s x) (by rw [cc, cc, h j])
  exact ⟨t, h1, h2⟩

omit [Fintype V] in
lemma remove_sup {A Pr : SimpleGraph V} {P : V → V} (hP : Involutive P) (h : ∀ x, A.Adj x (P x)) (hd : ∀ x y, A.Adj x y → ¬ Pr.Adj x y) :
    remove (A ⊔ Pr) P = remove A P ⊔ Pr := by
  ext x y
  simp only [remove, SimpleGraph.sup_adj]
  constructor
  · rintro ⟨a | a, b, c⟩
    · exact Or.inl ⟨a, b, c⟩
    · exact Or.inr a
  · rintro (⟨a, b, c⟩ | a)
    · exact ⟨Or.inl a, b, c⟩
    · exact ⟨Or.inr a, fun e => hd x y (e ▸ h x) a, fun e => hd y x (e ▸ h y) a.symm⟩

open Classical in
lemma cdg_mono {β : V → ℕ} {A A' : SimpleGraph V} (h : ∀ x y, A'.Adj x y → A.Adj x y) (x : V) : cdg β A' x ≤ cdg β A x :=
  card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact ⟨h _ _ hy.1, hy.2⟩

section PhaseB
variable {K : SimpleGraph V} {β : V → ℕ} {k c : ℕ} {ring : ℕ → Bool → Finset (V × V)} {dP : V → ℕ} {p₀ : ℕ}
  {Pot : ∀ B, ℕ → SimpleGraph (Pts β B) → Prop}

/-- The games inside the blocks. -/
theorem phaseB (hK : IsBoard K) (hk : 1 ≤ k) (hβ : ∀ x, β x < k) (hr : Ring K β k c ring) {Pr : SimpleGraph V} {d σ n m b sB rs u w l : ℕ}
    (hsB : ∀ j, (univ.filter fun z => β z = j).card ≤ sB) (hrs : ∀ i s, i + 1 < k → rs ≤ (ring i s).card)
    (hroom : σ + 2 * n + 2 * (c * 12) + (b + 1) * sB < rs) (hw : ∀ x, dP x ≤ p₀ + w ∧ p₀ ≤ dP x + w) (hl : u + w ≤ l) (hl' : 4 ≤ l)
    (hn : n ≤ d) (hps : ∀ i < n, ∀ B, PotStep (inside β B K) b (Pot B) (d - i) l) {T₀ : V → V} (iT : Involutive T₀) (kT : ∀ x, K.Adj x (T₀ x))
    (bT : ∀ x, β (T₀ x) = β x)
    (last : ∀ A, (∀ x y, A.Adj x y → ¬ Pr.Adj x y) → St K β k ring dP p₀ Pot A (d - n) (σ + 2 * n) → Win K b m (A ⊔ Pr))
    {A : SimpleGraph V} (hA : ∀ x y, A.Adj x y → ¬ Pr.Adj x y) (h : St K β k ring dP p₀ Pot A d σ) (hu : ∀ x, cdg β A x ≤ u) :
    Win K b (n + m) (A ⊔ Pr) := by
  refine win_iter (fun i H => ∃ A, H = A ⊔ Pr ∧ (∀ x y, A.Adj x y → ¬ Pr.Adj x y) ∧ St K β k ring dP p₀ Pot A (d - i) (σ + 2 * i) ∧
    ∀ x, cdg β A x ≤ u) n m ?_ ?_ _ ⟨A, rfl, hA, h, hu⟩
  · rintro i hi H ⟨A, rfl, hA, h, hu⟩ F Z iF bF hZ
    obtain ⟨P, p1, p2, -, -, p5⟩ := h.round hK hk hβ hr (by omega) hsB hrs (c₀ := 0) (by omega) hu hw hl hl' (hps i hi) hZ bF
      (Part.refl iF fun x _ => bF x) (T₀ := T₀) ⟨iT, fun x => iff_of_true (kT x).ne' (bF x).ne', fun x _ => kT x, bT⟩
      (fun z hz => absurd rfl hz) (fun j => by
        have : cov β F j = ∅ := filter_eq_empty_iff.2 fun z _ h => (bF z).ne h.1.symm
        rw [this]; simp)
    refine ⟨P, p1, fun x => ⟨Or.inl (p2 x).1, (p2 x).2⟩, remove A P, remove_sup p1.inv (fun x => (p2 x).1) hA, fun x y h => hA x y h.1, ?_,
      fun x => (cdg_mono (fun x y (h : (remove A P).Adj x y) => h.1) x).trans (hu x)⟩
    have := p5 (σ + 2 * (i + 1)) (fun j s hj => by
      have : ((ring j s).filter fun e => id e.1 = e.2) = ∅ := filter_eq_empty_iff.2 fun e he h => ((hr.bundle j s).adj e he).ne h
      rw [this, card_empty]; omega)
    rwa [show d - (i + 1) = d - i - 1 by omega]
  · rintro H ⟨A, rfl, hA, h, -⟩; exact last A hA h

end PhaseB
end Jackson
