module

public import Jackson.BipRes
public import Jackson.BipNum
public import Jackson.OrdMain

/-! # The bipartite game is won up to a constant number of rounds -/

@[expose] public section

namespace Jackson
open Function Finset

variable {N : ℕ}

/-- The other point of the pair. -/
def fl (x : Pt N) : Pt N := (x.1, !x.2)

lemma fl_fl (x : Pt N) : fl (fl x) = x := by simp [fl]
lemma fl_inj : Injective (fl : Pt N → Pt N) := fun x y h => by rw [← fl_fl x, h, fl_fl]
lemma fl_ne {x y : Pt N} : (fl x).2 ≠ (fl y).2 ↔ x.2 ≠ y.2 := by simp only [fl]; cases x.2 <;> cases y.2 <;> simp

lemma dg_fl {W : SimpleGraph (Pt N)} (h : ∀ x y, W.Adj x y → W.Adj (fl x) (fl y)) (x : Pt N) : dg W (fl x) = dg W x := by
  classical
  unfold dg
  refine card_bij (fun y _ => fl y) (fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩) (fun _ _ _ _ h => fl_inj h) (fun y hy => ⟨fl y, mem_filter.2 ⟨mem_univ _, h _ _ (mem_filter.1 hy).2⟩, fl_fl y⟩)
  have := h _ _ (mem_filter.1 hy).2; rwa [fl_fl] at this

lemma liftG_fl (G : SimpleGraph (Fin N)) (x y : Pt N) (h : (liftG G).Adj x y) : (liftG G).Adj (fl x) (fl y) := ⟨fl_ne.2 h.1, h.2⟩

lemma sideV (j B : ℕ) (s : Bool) : (univ.filter fun z : Pt N => bl j z = B ∧ z.2 = s).card = cnt N j B := by
  rw [← side_card j B s]
  symm
  refine card_bij (fun z _ => (z : Pt N)) (fun z hz => mem_filter.2 ⟨mem_univ _, z.2, (mem_filter.1 hz).2⟩) (fun a _ b _ h => Subtype.ext h) (fun z hz => ?_)
  obtain ⟨-, a, b⟩ := mem_filter.1 hz
  exact ⟨⟨z, a⟩, mem_filter.2 ⟨mem_univ _, b⟩, rfl⟩

/-- Reserves at level `j`, given by a graph on `Fin N`. -/
def GoodB (N b C j : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin N), (∀ x, dg G x ≤ gg (N / 2 ^ j)) ∧ WinRes (bip Prod.snd) 1 b C j (liftG G)

/-- At the beginning of a stage, the leftover graph has the same degree at the two points of a pair. -/
lemma balanced_start {j j' : ℕ} (hj : j ≤ j') {G G' : SimpleGraph (Fin N)} (g1 : ∀ x y, G.Adj x y → ¬ G'.Adj x y)
    (g2 : ∀ x y, G.Adj x y → x.val % 2 ^ j ≠ y.val % 2 ^ j) {H A : SimpleGraph (Pt N)} {Γ : ℕ}
    (hH : ∀ x y, H.Adj x y → (bip Prod.snd).Adj x y) (hreg : ∀ x, dg H x = Γ) (hc : ∀ x y, (clq (bip Prod.snd) j).Adj x y → H.Adj x y)
    (hr : ∀ x y, (liftG G ⊔ liftG G').Adj x y → H.Adj x y)
    (hA : ∀ x y, A.Adj x y ↔ H.Adj x y ∧ ¬ ((clq (bip Prod.snd) j').Adj x y ∨ (liftG G').Adj x y)) (x : Pt N) :
    dg (crossF (bl j) (liftG G) A) (fl x) = dg (crossF (bl j) (liftG G) A) x := by
  let Gc : SimpleGraph (Fin N) :=
    { Adj := fun x y => G'.Adj x y ∧ x.val % 2 ^ j ≠ y.val % 2 ^ j
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  have d3 : ∀ y, dg (liftG G ⊔ liftG Gc) y = dg (liftG G) y + dg (liftG Gc) y := dg_disj (fun _ _ => Iff.rfl) (fun x y h h' => g1 _ _ h.2 h'.2.1)
  have d2 : ∀ y, dg (crossF (bl j) (liftG G) A ⊔ (liftG G ⊔ liftG Gc)) y = dg (crossF (bl j) (liftG G) A) y + dg (liftG G ⊔ liftG Gc) y :=
    dg_disj (fun _ _ => Iff.rfl) (fun x y h h' => h'.elim (fun h' => h.2.2 h') fun h' => ((hA x y).1 h.1).2 (Or.inr ⟨h'.1, h'.2.1⟩))
  have d1 : ∀ y, dg H y = dg (clq (bip Prod.snd) j) y + dg (crossF (bl j) (liftG G) A ⊔ (liftG G ⊔ liftG Gc)) y := by
    refine dg_disj (fun x y => ⟨fun h => ?_, ?_⟩) (fun x y h h' => ?_)
    · by_cases hb : bl j x = bl j y
      · exact Or.inl ⟨hH x y h, hb⟩
      right
      by_cases h1 : (liftG G).Adj x y
      · exact Or.inr (Or.inl h1)
      by_cases h2 : (liftG G').Adj x y
      · exact Or.inr (Or.inr ⟨h2.1, h2.2, hb⟩)
      · exact Or.inl ⟨(hA x y).2 ⟨h, fun h' => h'.elim (fun h' => hb (bl_of_le hj h'.2)) h2⟩, fun e => hb e.symm, h1⟩
    · rintro (h | h | h | h)
      · exact hc x y h
      · exact ((hA x y).1 h.1).1
      · exact hr x y (Or.inl h)
      · exact hr x y (Or.inr ⟨h.1, h.2.1⟩)
    · rcases h' with h' | h' | h'
      · exact h'.2.1 h.2.symm
      · exact g2 _ _ h'.2 h.2
      · exact h'.2.2 h.2
  have c1 := dg_fl (W := clq (bip Prod.snd) j) (fun x y h => ⟨fl_ne.2 h.1, h.2⟩) x
  have c2 := dg_fl (liftG_fl G) x
  have c3 := dg_fl (liftG_fl Gc) x
  have e1 := d1 x; have e2 := d1 (fl x)
  rw [hreg, d2, d3] at e1 e2
  omega

lemma bip_step (b : ℕ) : ∃ S : ℕ, 4 ≤ S ∧ ∀ C N j : ℕ, S ≤ N / 2 ^ j → GoodB N b C (j + hh (N / 2 ^ j)) → GoodB N b C j := by
  classical
  obtain ⟨S1, h1⟩ := pot_blocks b
  obtain ⟨X, hX⟩ := exp_dom
  obtain ⟨S2, h2⟩ := scale_exists (max X ((1000000 * (b + 10 : ℝ) ^ 2) ^ 2))
  refine ⟨max 4 (max S1 S2), le_max_left _ _, fun C N j hS hgood => ?_⟩
  obtain ⟨-, hS1, hS2⟩ : 4 ≤ _ ∧ _ ∧ _ := by simpa only [max_le_iff] using hS
  obtain ⟨x, hx1, x4, hx⟩ := h2 _ hS2
  obtain ⟨D, T₁, T₂, q, z, cc, l, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ :=
    bip_numbers b hx ((le_max_right _ _).trans hx1) (hX x ((le_max_left _ _).trans hx1))
  have hK : KK (bip Prod.snd : SimpleGraph (Pt N)) 1 := Or.inr ⟨rfl, rfl⟩
  obtain ⟨G', s2, s3⟩ := hgood
  rw [nxt_level] at s2
  have hN : 0 < N := by
    by_contra h; have : N = 0 := by omega
    rw [this] at a2; simp at a2
  obtain ⟨ρ, _, _, s₀, d₀, ring, rep, G, r1, r2, r3, r4, r5, r6, r7⟩ := reservesBip j a2 G' s2 a3
  have sup : liftG (G ⊔ G') = liftG G ⊔ liftG G' := by
    ext x y
    exact ⟨fun h => h.2.elim (fun h' => Or.inl ⟨h.1, h'⟩) fun h' => Or.inr ⟨h.1, h'⟩, fun h => h.elim (fun h => ⟨h.1, Or.inl h.2⟩) fun h => ⟨h.1, Or.inr h.2⟩⟩
  have core := stage_core hK x4 hx (h1 N j _ 1 x hK hS1 x4 hx) r1 r3 (Fm := liftG G) (fun x y h => ⟨h.1, r7 _ _ h.2⟩) (cF := 26 * lam (N / 2 ^ j))
    (fun x => by rw [dg_lift]; exact r5 _) r2.ringF (Res := liftG G') (fun x y h => h.1) (fun x => by rw [dg_lift]; exact s2 _) (fun x y h h' => r6 _ _ h.2 h'.2) s3
    (fun A => ∀ x, dg (crossF (bl j) (liftG G) A) (fl x) = dg (crossF (bl j) (liftG G) A) x)
    (fun H A Γ i1 i2 i3 i4 i5 => balanced_start (Nat.le_add_right _ _) r6 r7 i1 i2 i3 i4 i5)
    (T := T₁ + T₂) (σT := 2 * (T₁ + T₂)) (l := l) (u' := b + 1 + 26 * lam (N / 2 ^ j)) ?_ a13 a14 a15 a16 a17 a18 a19 a20
  · refine ⟨G ⊔ G', fun x => ?_, by rw [sup]; exact core.2.2⟩
    have := core.2.1 (x, true)
    rwa [← sup, dg_lift] at this
  intro Pr dP p₀ d m Pot hw hT hps last A hA hst hu hXA hFA
  refine phaseBip (sd := Prod.snd) (β := bl j) (⟨0, hN⟩, true) Nat.one_le_two_pow (bl_lt j) r1 r2 (fun B => by rw [sideV, sideV]) (D := D) (q := q) (z := z) (cc := cc) (l := l)
    (n₁ := N / 2 ^ j + 1) (I := 2 * ((b + 2) * (N / 2 ^ j + 1))) (block_card j) (fun B s => by rw [sideV]; exact cnt_le j B) (Nat.succ_pos _) a1
    (fun x => by rw [dg_lift]; exact r5 _) r3 r4 a4 hw a5 a6 hT hps le_rfl a7 a8 a9 a10 a11 a12 last hA hst (by rw [a0]; exact hu) (fun l => ?_) (fun B _ => ?_)
  · refine le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun e he h => h (hFA _ _ (r2.inF l e he))))
  · have : mu (bl j) Prod.snd (crossF (bl j) (liftG G) A) B true = mu (bl j) Prod.snd (crossF (bl j) (liftG G) A) B false := by
      unfold mu
      refine sum_bij (fun x _ => fl x) (fun x hx => ?_) (fun _ _ _ _ h => fl_inj h) (fun x hx => ⟨fl x, ?_, fl_fl x⟩) (fun x _ => (hXA x).symm)
      · obtain ⟨-, i1, i2⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_univ _, i1, by simp [fl, i2]⟩
      · obtain ⟨-, i1, i2⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_univ _, i1, by simp [fl, i2]⟩
    rw [this]; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem goodB_all {b : ℕ} (S : ℕ) (hS4 : 4 ≤ S)
    (step : ∀ N j : ℕ, S ≤ N / 2 ^ j → GoodB N b (1 * (S + 1) + Dd S) (j + hh (N / 2 ^ j)) → GoodB N b (1 * (S + 1) + Dd S) j) (N : ℕ) :
    ∀ t j : ℕ, N / 2 ^ j = t → GoodB N b (1 * (S + 1) + Dd S) j := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro j hj
  by_cases h : S ≤ t
  · refine step N j (by rw [hj]; exact h) (ih _ ?_ _ rfl)
    rw [nxt_level, hj]
    have hl : 2 ≤ Nat.log 2 t := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; omega)
    exact Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by unfold hh; omega))
  · refine ⟨⊥, fun x => by simp [dg], fun H Γ _ _ hΓ _ _ => ?_⟩
    have h1 : Dd t ≤ Dd S := Nat.ceil_le_ceil (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (not_le.1 h).le) (by norm_num))
    rw [hj] at hΓ
    rw [Nat.sub_eq_zero_of_le (by omega)]; trivial

/-- **The bipartite game**: `N - C` rounds can be won on the complete bipartite graph with sides of size `N`. -/
theorem bipartiteGame : BipartiteGame := fun b => by
  classical
  obtain ⟨S, hS4, hS⟩ := bip_step b
  refine ⟨1 * (S + 1) + Dd S, fun V _ s N h1 h2 => ?_⟩
  obtain ⟨G, -, h⟩ := goodB_all S hS4 (fun N j => hS _ N j) N _ 0 rfl
  have c1 : Fintype.card {x // s x = true} = N := by rw [Fintype.card_subtype]; exact h1
  have c2 : Fintype.card {x // s x = false} = N := by rw [Fintype.card_subtype]; exact h2
  let e1 : Fin N ≃ {x // s x = true} := (Fintype.equivFinOfCardEq c1).symm
  let e2 : Fin N ≃ {x // s x = false} := (Fintype.equivFinOfCardEq c2).symm
  let f : Pt N → V := fun p => if p.2 = true then (e1 p.1 : V) else e2 p.1
  have fs : ∀ p, s (f p) = p.2 := fun p => by
    simp only [f]; split_ifs with h
    · rw [(e1 p.1).2, h]
    · rw [(e2 p.1).2]; simpa using h
  have fb : Bijective f := by
    constructor
    · intro p p' h
      have h3 : p.2 = p'.2 := by rw [← fs p, h, fs p']
      refine Prod.ext ?_ h3
      simp only [f] at h
      rw [h3] at h
      split_ifs at h
      · exact e1.injective (Subtype.ext h)
      · exact e2.injective (Subtype.ext h)
    · intro x
      by_cases hx : s x = true
      · exact ⟨(e1.symm ⟨x, hx⟩, true), by simp [f]⟩
      · exact ⟨(e2.symm ⟨x, by simpa using hx⟩, false), by simp [f]⟩
  have h' := h (bip Prod.snd) N (fun x y h => h) (fun x => by
    have := card_bij (s := univ.filter fun y : Pt N => (bip Prod.snd).Adj x y) (t := (univ : Finset (Fin N))) (fun y _ => y.1) (fun _ _ => mem_univ _)
      (fun y hy z hz h => Prod.ext h (by
        have i1 : x.2 ≠ y.2 := (mem_filter.1 hy).2
        have i2 : x.2 ≠ z.2 := (mem_filter.1 hz).2
        revert i1 i2; cases x.2 <;> cases y.2 <;> cases z.2 <;> simp)) (fun y _ => ⟨(y, !x.2), mem_filter.2 ⟨mem_univ _, by change x.2 ≠ !x.2; simp⟩, rfl⟩)
    rw [card_univ, Fintype.card_fin] at this
    refine Eq.trans ?_ this; unfold dg; congr) (by simp only [pow_zero, Nat.div_one]; omega) (fun x y h => h.1) (fun x y h => h.1)
  have ha : ∀ x y, (bip Prod.snd : SimpleGraph (Pt N)).Adj x y ↔ (bip s).Adj (f x) (f y) := fun x y => by
    change x.2 ≠ y.2 ↔ s (f x) ≠ s (f y); rw [fs, fs]
  exact h'.transfer (Equiv.ofBijective f fb) ha ha

end Jackson
