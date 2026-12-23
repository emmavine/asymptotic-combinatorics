module

public import Jackson.Phase

/-! # Clearing in the ordinary setting -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

lemma frees_zero (f : V → V) {p : V → Prop} (h : ∀ z, ¬ p z) : frees f p = 0 := by simp [frees, h]

/-- The edges between blocks that do not belong to the ring. -/
def crossU (β : V → ℕ) (ring : ℕ → Bool → Finset (V × V)) (A : SimpleGraph V) : SimpleGraph V where
  Adj x y := A.Adj x y ∧ β y ≠ β x ∧ ¬ ∃ i s, (x, y) ∈ ring i s ∨ (y, x) ∈ ring i s
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, fun ⟨i, s, h⟩ => h3 ⟨i, s, h.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

open Classical in
lemma cdg_le {K : SimpleGraph V} {β : V → ℕ} {k c : ℕ} {ring : ℕ → Bool → Finset (V × V)} (hr : Ring K β k c ring) (A : SimpleGraph V) (x : V) :
    cdg β A x ≤ dg (crossU β ring A) x + 4 * c := by
  let R1 : Bool → Finset V := fun s => ((ring (β x) s).filter fun e => e.1 = x).image Prod.snd
  let R2 : Bool → Finset V := fun s => ((ring (β x - 1) s).filter fun e => e.2 = x).image Prod.fst
  have c1 : ∀ s, (R1 s).card ≤ c := fun s => card_image_le.trans ((hr.bundle _ s).deg1 x)
  have c2 : ∀ s, (R2 s).card ≤ c := fun s => card_image_le.trans ((hr.bundle _ s).deg2 x)
  have h : (univ.filter fun y => A.Adj x y ∧ β y ≠ β x) ⊆ (univ.filter fun y => (crossU β ring A).Adj x y) ∪
      ((R1 true ∪ R1 false) ∪ (R2 true ∪ R2 false)) := fun y hy => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
    by_cases h3 : ∃ i s, (x, y) ∈ ring i s ∨ (y, x) ∈ ring i s
    · refine mem_union_right _ ?_
      obtain ⟨i, s, h | h⟩ := h3
      · have hi : β x = i := (hr.bundle i s).src _ h
        have : y ∈ R1 s := mem_image.2 ⟨(x, y), mem_filter.2 ⟨by rw [hi]; exact h, rfl⟩, rfl⟩
        cases s
        · exact mem_union_left _ (mem_union_right _ this)
        · exact mem_union_left _ (mem_union_left _ this)
      · have hi : β x = i + 1 := (hr.bundle i s).dst _ h
        have : y ∈ R2 s := mem_image.2 ⟨(y, x), mem_filter.2 ⟨by rw [hi]; exact h, rfl⟩, rfl⟩
        cases s
        · exact mem_union_right _ (mem_union_right _ this)
        · exact mem_union_right _ (mem_union_left _ this)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)
  have h1 := (card_le_card h).trans (card_union_le _ _)
  have h2 := card_union_le (R1 true ∪ R1 false) (R2 true ∪ R2 false)
  have h3 := card_union_le (R1 true) (R1 false)
  have h4 := card_union_le (R2 true) (R2 false)
  have := c1 true; have := c1 false; have := c2 true; have := c2 false
  unfold cdg dg
  omega

open Classical in
lemma crossU_le {β : V → ℕ} {ring : ℕ → Bool → Finset (V × V)} (A : SimpleGraph V) (x : V) : dg (crossU β ring A) x ≤ cdg β A x :=
  card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact ⟨hy.1, hy.2.1⟩

/-- Stars have lost potential after `i` rounds. -/
def Cleared (β : V → ℕ) (U : SimpleGraph V) (b q Λ i : ℕ) : Prop :=
  ∀ (x : V) (N : Finset V), (∀ y ∈ N, U.Adj x y) → N.card = b + 2 → pen β U q (insert x N) + q * i ≤ Λ

lemma cleared_zero {β : V → ℕ} {U : SimpleGraph V} {b q sB D₁ : ℕ} (hsB : ∀ j, (univ.filter fun z => β z = j).card ≤ sB)
    (hU : ∀ x, dg U x ≤ D₁) : Cleared β U b q ((b + 3) * (q * D₁ + sB * D₁)) 0 := fun x N _ hN => by
  rw [mul_zero, add_zero, pen]
  refine (sum_le_card_nsmul _ _ (q * D₁ + sB * D₁) fun p _ => add_le_add (Nat.mul_le_mul_left _ (hU p)) ?_).trans ?_
  · refine (sum_le_card_nsmul _ _ D₁ fun z _ => hU z).trans ?_
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hsB _)
  · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (by omega))

open Classical in
lemma cleared_end {β : V → ℕ} {U : SimpleGraph V} {b q Λ i : ℕ} (h : Cleared β U b q Λ i) (hi : Λ < q * i) (x : V) : dg U x ≤ b + 1 := by
  by_contra hc
  obtain ⟨N, h1, h2⟩ := exists_subset_card_eq (show b + 2 ≤ (univ.filter fun y => U.Adj x y).card by unfold dg at hc; omega)
  have := h x N (fun y hy => (mem_filter.1 (h1 hy)).2) h2
  omega

open Classical in
/-- Repair of the parity with edges of the ring. -/
lemma parity (v : V) {β : V → ℕ} {k c : ℕ} {ring : ℕ → Bool → Finset (V × V)} (hβ : ∀ x, β x < k) (hr : Ring (⊤ : SimpleGraph V) β k c ring)
    {A Z : SimpleGraph V} {q : ℕ} {F f J : V → V} (hP : Part ⊤ F f J) (hc : ∀ j, (cov β f j).card ≤ q)
    (rob : ∀ i, i + 1 < k → Robust Z (2 * (q + 2) + 12) fun x x' => (x, x') ∈ ring i true ∧ A.Adj x x') :
    ∃ f' J' T, Part ⊤ F f' J' ∧ Bal β ⊤ f' T ∧ (∀ j, (cov β f' j).card ≤ q + 2) ∧ (∀ z, J z ≠ z → J' z = J z) ∧
      ∃ a a' : ℕ → V, (∀ i, i + 1 < k → True) ∧ ∀ z, J' z ≠ z → J z = J' z ∨
        ∃ i, (a i, a' i) ∈ ring i true ∧ A.Adj (a i) (a' i) ∧ ¬ Z.Adj (a i) (a' i) ∧ ((z = a i ∧ J' z = a' i) ∨ (z = a' i ∧ J' z = a i)) := by
  let fr : ℕ → ℕ := fun j => frees f fun z => β z = j
  let cum : ℕ → ℕ := fun j => ∑ i ∈ range (j + 1), fr i
  let S := (range k).filter fun i => i + 1 < k ∧ cum i % 2 = 1
  let mark : ℕ → ℕ := fun j => if j + 1 < k ∧ cum j % 2 = 1 then 1 else 0
  have s1 : ∀ j, ∑ i : S, (if (i : ℕ) = j then 1 else 0) = mark j := fun j => by
    rw [sum_coe_sort S fun i => if i = j then 1 else 0, sum_ite_eq']
    simp only [mark, S, mem_filter, mem_range]
    congr 1; exact propext ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have s2 : ∀ j, ∑ i : S, (if (i : ℕ) + 1 = j then 1 else 0) = if j = 0 then 0 else mark (j - 1) := fun j => by
    cases j with
    | zero => simp
    | succ j => simp only [Nat.add_right_cancel_iff, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]; exact s1 j
  have m1 : ∀ j, mark j ≤ 1 := fun j => by simp only [mark]; split_ifs <;> omega
  obtain ⟨f', J', a, a', p1, p2, p3, p4, p5⟩ := addFin v (τ := S) isBoard_top β (fun i x x' => (x, x') ∈ ring i true ∧ A.Adj x x')
    (fun i => i) (fun i => (i : ℕ) + 1) Z (c₁ := q + 2) (show 2 * (q + 2) ≤ 2 * (q + 2) + 12 by omega) hP
    (fun i x x' h => ⟨(hr.bundle i true).adj _ h.1, (hr.bundle i true).src _ h.1, (hr.bundle i true).dst _ h.1⟩)
    (fun i => rob i (mem_filter.1 i.2).2.1) (fun j => by
      rw [sum_add_distrib, s1, s2]
      have := hc j; have := m1 j; have := m1 (j - 1)
      split_ifs <;> omega)
  have bal : ∀ j, fr j = (frees f' fun z => β z = j) + (mark j + if j = 0 then 0 else mark (j - 1)) := fun j => by
    have := p3 fun z => β z = j
    simp only [fr]; rw [this, ← s1, ← s2, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have h1 : β (a i) = i := (hr.bundle i true).src _ (p2 i).1.1
    have h2 : β (a' i) = i + 1 := (hr.bundle i true).dst _ (p2 i).1.1
    simp only [h1, h2]
  have total : Even (cum (k - 1)) := by
    have e : cum (k - 1) = (univ.filter fun z => f z ≠ z).card := by
      have hk : 1 ≤ k := by have := hβ v; omega
      simp only [cum, fr, frees]
      rw [Nat.sub_add_cancel hk, card_eq_sum_card_fiberwise (f := β) (t := range k) fun z _ => mem_coe.2 (mem_range.2 (hβ z))]
      exact sum_congr rfl fun i _ => by rw [filter_filter]
    rw [e]
    exact even_of_inv f hP.finv (fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz ⊢; rw [hP.finv]; exact hz.symm) (fun z hz => (mem_filter.1 hz).2)
  have ev : ∀ j, Even (frees f' fun z => β z = j) := fun j => by
    by_cases hj : j < k
    · have hm : ∀ i, i < k → mark i % 2 = cum i % 2 := fun i hi => by
        simp only [mark]
        by_cases h : i + 1 < k
        · by_cases h' : cum i % 2 = 1
          · rw [if_pos ⟨h, h'⟩, h']
          · rw [if_neg fun x => h' x.2]; omega
        · rw [if_neg fun x => h x.1]
          have : i = k - 1 := by omega
          rw [this]; exact (Nat.even_iff.1 total).symm
      have b := bal j
      rw [Nat.even_iff]
      cases j with
      | zero =>
        have c0 : cum 0 = fr 0 := by simp [cum]
        have := hm 0 hj
        simp only [if_true] at b; omega
      | succ j =>
        have c0 : cum (j + 1) = cum j + fr (j + 1) := by simp only [cum]; rw [sum_range_succ]
        have h1 := hm _ hj
        have h2 := hm j (by omega)
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at b; omega
    · have : (frees f' fun z => β z = j) = 0 := by
        exact frees_zero f' fun z h => hj (h ▸ hβ z)
      rw [this]; exact Even.zero
  obtain ⟨T, hT⟩ := bal_ord β f' ev
  let ext : (S → V) → ℕ → V := fun g i => if h : i ∈ S then g ⟨i, h⟩ else v
  have e1 : ∀ g (i : S), ext g i = g i := fun g i => by simp [ext, i.2]
  refine ⟨f', J', T, p1, hT, fun j => ?_, p4, ext a, ext a', fun _ _ => trivial, fun z hz => ?_⟩
  · have h1 := cov_add_frees β f' j
    have h2 := cov_add_frees β f j
    have h3 := bal j
    simp only [fr] at h3
    have := hc j; have := m1 j; have := m1 (j - 1)
    split_ifs at h3 <;> omega
  · rcases p5 z hz with h | ⟨i, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨i, ?_⟩
      rw [e1, e1]; exact ⟨(p2 i).1.1, (p2 i).1.2, (p2 i).2, h⟩

open Classical in
/-- The clearing phase, ordinary setting. -/
theorem phaseOrd (v : V) {β : V → ℕ} {k c : ℕ} {ring : ℕ → Bool → Finset (V × V)} {dP : V → ℕ} {p₀ : ℕ}
    {Pot : ∀ B, ℕ → SimpleGraph (Pts β B) → Prop} (hk : 1 ≤ k) (hβ : ∀ x, β x < k) (hr : Ring (⊤ : SimpleGraph V) β k c ring)
    {Pr : SimpleGraph V} {d σ T m b sB rs D₁ w l q : ℕ}
    (hsB : ∀ j, (univ.filter fun z => β z = j).card ≤ sB) (hrs : ∀ i s, i + 1 < k → rs ≤ (ring i s).card)
    (hroom : σ + 3 * T + 2 * (c * (2 * (q + 2) + 12)) + (b + 1) * sB < rs) (hw : ∀ x, dP x ≤ p₀ + w ∧ p₀ ≤ dP x + w)
    (hl : D₁ + w ≤ l) (hl' : q + 6 ≤ l) (hn : T ≤ d) (hT : (b + 3) * (q * D₁ + sB * D₁) < q * T)
    (hps : ∀ i < T, ∀ B, PotStep (inside β B ⊤) b (Pot B) (d - i) l)
    (last : ∀ A, (∀ x y, A.Adj x y → ¬ Pr.Adj x y) → St ⊤ β k ring dP p₀ Pot A (d - T) (σ + 3 * T) → (∀ x, cdg β A x ≤ b + 1 + 4 * c) →
      Win ⊤ b m (A ⊔ Pr))
    {A : SimpleGraph V} (hA : ∀ x y, A.Adj x y → ¬ Pr.Adj x y) (h : St ⊤ β k ring dP p₀ Pot A d σ) (hu : ∀ x, cdg β A x ≤ D₁) :
    Win ⊤ b (T + m) (A ⊔ Pr) := by
  set Λ := (b + 3) * (q * D₁ + sB * D₁) with hΛ
  refine win_iter (fun i H => ∃ A, H = A ⊔ Pr ∧ (∀ x y, A.Adj x y → ¬ Pr.Adj x y) ∧ St ⊤ β k ring dP p₀ Pot A (d - i) (σ + 3 * i) ∧
    (∀ x, cdg β A x ≤ D₁) ∧ Cleared β (crossU β ring A) b q Λ i) T m ?_ ?_ _
    ⟨A, rfl, hA, h, hu, cleared_zero hsB fun x => (crossU_le A x).trans (hu x)⟩
  · rintro i hi H ⟨A, rfl, hA, h, hu, hcl⟩ F Z iF bF hZ
    obtain ⟨f, J, j1, j2, j3, j4⟩ := maxJ isBoard_top β (crossU β ring A) Z (fun x y h => ⟨h.1.ne, h.2.1.symm⟩) q iF bF
    obtain ⟨f', J', T₀, a1, a2, a3, a4, a, a', -, a5⟩ := parity v (A := A) (Z := Z) hβ hr j1 j3 (fun i' hi' => (hr.bundle i' true).robust hZ (hsB i')
      (lt_of_le_of_lt (by have := h.sp i' true hi'; omega) (lt_of_lt_of_le hroom (hrs i' true hi'))))
    have hJ' : ∀ z, J' z ≠ z → A.Adj z (J' z) ∧ ¬ Z.Adj z (J' z) ∧ β (J' z) ≠ β z := fun z hz => by
      rcases a5 z hz with h | ⟨i', r1, r2, r3, ⟨rfl, r4⟩ | ⟨rfl, r4⟩⟩
      · rw [← h] at hz ⊢; exact ⟨(j2 z hz).1.1, (j2 z hz).2, (j2 z hz).1.2.1⟩
      · have b1 : β (a i') = i' := (hr.bundle i' true).src _ r1
        have b2 : β (a' i') = i' + 1 := (hr.bundle i' true).dst _ r1
        rw [r4]; exact ⟨r2, r3, by omega⟩
      · have b1 : β (a i') = i' := (hr.bundle i' true).src _ r1
        have b2 : β (a' i') = i' + 1 := (hr.bundle i' true).dst _ r1
        rw [r4]; exact ⟨r2.symm, fun h => r3 h.symm, by omega⟩
    obtain ⟨P, p1, p2, p3, -, p5⟩ := h.round isBoard_top hk hβ hr (by omega) hsB hrs (c₀ := q + 2) (by omega) hu hw hl (by omega) (hps i hi) hZ bF
      a1 a2 hJ' a3
    have sub : ∀ x y, (remove A P).Adj x y → A.Adj x y := fun x y h => h.1
    refine ⟨P, p1, fun x => ⟨Or.inl (p2 x).1, (p2 x).2⟩, remove A P, remove_sup p1.inv (fun x => (p2 x).1) hA, fun x y h => hA x y h.1, ?_,
      fun x => (cdg_mono sub x).trans (hu x), fun x N hN hNc => ?_⟩
    · have := p5 (σ + 3 * (i + 1)) (fun j s hj => by
        have : ((ring j s).filter fun e => J' e.1 = e.2).card ≤ 1 := by
          refine card_le_one.2 fun e he e' he' => ?_
          have key : ∀ e ∈ (ring j s).filter fun e => J' e.1 = e.2, e = (a j, a' j) := fun e he => by
            obtain ⟨h1, h2⟩ := mem_filter.1 he
            have b1 := (hr.bundle j s).src e h1
            have b2 := (hr.bundle j s).dst e h1
            have hz : J' e.1 ≠ e.1 := fun e' => by rw [← h2, e'] at b2; omega
            rcases a5 _ hz with h | ⟨i', r1, -, -, ⟨r5, r4⟩ | ⟨r5, r4⟩⟩
            · have hz' : J e.1 ≠ e.1 := by rw [h]; exact hz
              have := (j2 _ hz').1.2.2
              rw [h, h2] at this; exact absurd ⟨j, s, Or.inl h1⟩ this
            · have b3 : β (a i') = i' := (hr.bundle i' true).src _ r1
              rw [← r5, b1] at b3; subst b3
              exact Prod.ext r5 (h2.symm.trans r4)
            · have b3 : β (a i') = i' := (hr.bundle i' true).src _ r1
              have b4 : β (a' i') = i' + 1 := (hr.bundle i' true).dst _ r1
              rw [← r5, b1] at b4; rw [← r4, h2, b2] at b3; omega
          rw [key e he, key e' he']
        omega)
      rwa [show d - (i + 1) = d - i - 1 by omega]
    · have hU' : ∀ x y, (crossU β ring (remove A P)).Adj x y → (crossU β ring A).Adj x y ∧ J x ≠ y := fun x y hxy => by
        refine ⟨⟨hxy.1.1, hxy.2⟩, fun e => ?_⟩
        have hz : J x ≠ x := fun e' => hxy.2.1 (by rw [← e, e'])
        exact hxy.1.2.1 (by rw [p3 x (by rw [a4 x hz]; exact hz), a4 x hz, e])
      have c1 := clear_step (q := q) hZ j1.finv (fun z hz => ((j1.supp z).1 (bF z).ne').resolve_left (not_not.2 hz)) (fun z hz => (j2 z hz).1)
        hU' j4 hN hNc.ge
      have c2 := hcl x N (fun y hy => (hU' x y (hN y hy)).1) hNc
      rw [mul_add, mul_one]; omega
  · rintro H ⟨A, rfl, hA, h, -, hcl⟩
    refine last A hA h fun x => (cdg_le hr A x).trans ?_
    have := cleared_end hcl hT x
    omega

end Jackson
