module

public import Jackson.Blocks

/-! # One stage, from the clearing phase to the next scale -/

@[expose] public section

namespace Jackson
open Function Finset

variable {N : ℕ}

/-- With the reserves `Res` at level `j`, the game is won up to `C` rounds. -/
def WinRes (K : SimpleGraph (Pt N)) (σ b C j : ℕ) (Res : SimpleGraph (Pt N)) : Prop :=
  ∀ (H : SimpleGraph (Pt N)) (Γ : ℕ), (∀ x y, H.Adj x y → K.Adj x y) → (∀ x, dg H x = Γ) → Γ ≤ σ * (N / 2 ^ j + 1) + Dd (N / 2 ^ j) →
    (∀ x y, (clq K j).Adj x y → H.Adj x y) → (∀ x y, Res.Adj x y → H.Adj x y) → Win K b (Γ - C) H

/-- There are reserves at level `j` with which the game is won up to `C` rounds. -/
def GoodRes (K : SimpleGraph (Pt N)) (σ b C j : ℕ) : Prop :=
  ∃ Res : SimpleGraph (Pt N), (∀ x y, Res.Adj x y → K.Adj x y) ∧ (∀ x, dg Res x ≤ gg (N / 2 ^ j)) ∧ WinRes K σ b C j Res

lemma nxt_level (j : ℕ) : N / 2 ^ (j + hh (N / 2 ^ j)) = nxt (N / 2 ^ j) := by
  unfold nxt; rw [Nat.div_div_eq_div_mul, pow_add]

lemma dg_disj {W : Type} [Fintype W] {A B C : SimpleGraph W} (h : ∀ x y, C.Adj x y ↔ A.Adj x y ∨ B.Adj x y)
    (hd : ∀ x y, A.Adj x y → ¬ B.Adj x y) (x : W) : dg C x = dg A x + dg B x := by
  classical
  unfold dg
  rw [← card_union_of_disjoint]
  · congr 1; ext y; rw [mem_union, mem_filter, mem_filter, mem_filter, h]; tauto
  · rw [disjoint_left]; intro y h1 h2; exact hd _ _ (mem_filter.1 h1).2 (mem_filter.1 h2).2

/-- What a clearing phase achieves: after `T` rounds the degree between the blocks is at most `u'`. -/
def Clears (X : SimpleGraph (Pt N) → Prop) (K : SimpleGraph (Pt N)) (b j c : ℕ) (ring : ℕ → Bool → Finset (Pt N × Pt N)) (Fm : SimpleGraph (Pt N))
    (T σT l w D₁ u' : ℕ) : Prop :=
  ∀ (Pr : SimpleGraph (Pt N)) (dP : Pt N → ℕ) (p₀ d m : ℕ) (Pot : ∀ B, ℕ → SimpleGraph (Pts (bl j : Pt N → ℕ) B) → Prop),
    (∀ x, dP x ≤ p₀ + w ∧ p₀ ≤ dP x + w) → T ≤ d → (∀ i < T, ∀ B, PotStep (inside (bl j) B K) b (Pot B) (d - i) l) →
    (∀ A, (∀ x y, A.Adj x y → ¬ Pr.Adj x y) → St K (bl j) (2 ^ j) ring dP p₀ Pot A (d - T) σT → (∀ x, cdg (bl j) A x ≤ u') → Win K b m (A ⊔ Pr)) →
    ∀ A, (∀ x y, A.Adj x y → ¬ Pr.Adj x y) → St K (bl j) (2 ^ j) ring dP p₀ Pot A d 0 → (∀ x, cdg (bl j) A x ≤ D₁) →
      X A → (∀ x y, Fm.Adj x y → A.Adj x y) → Win K b (T + m) (A ⊔ Pr)

theorem stage_core {K : SimpleGraph (Pt N)} {σ : ℕ} (hK : KK K σ) {b j C c rs cF T σT l u' : ℕ} {x : ℝ} (hx4 : 4 ≤ x) (hx : Scale (N / 2 ^ j) x)
    (pots : ∀ B, ∃ Pot : ℕ → SimpleGraph (Pts (bl j : Pt N → ℕ) B) → Prop,
      (∀ (H : SimpleGraph (Pts (bl j : Pt N → ℕ) B)) (d : ℕ), (∀ y z, H.Adj y z → (inside (bl j) B K).Adj y z) → d ≤ σ * (N / 2 ^ j) →
        (σ * (((N / 2 ^ j : ℕ) : ℝ) + 1) : ℝ) ≤ d + x ^ 198 →
        (∀ y, ((by classical exact (univ.filter fun z => (inside (bl j) B K).Adj y z ∧ ¬ H.Adj y z).card : ℕ) : ℝ) ≤ x ^ 198) → Pot d H) ∧
      ∀ d l : ℕ, d ≤ σ * (N / 2 ^ j) → 2 * x ^ 2 ≤ d → l * (2 * x) ≤ d → PotStep (inside (bl j) B K) b Pot d l)
    {ring : ℕ → Bool → Finset (Pt N × Pt N)} (hr : Ring K (bl j) (2 ^ j) c ring) (hrs : ∀ i s, i + 1 < 2 ^ j → rs ≤ (ring i s).card)
    {Fm : SimpleGraph (Pt N)} (f1 : ∀ x y, Fm.Adj x y → K.Adj x y ∧ bl j x ≠ bl j y) (f2 : ∀ x, dg Fm x ≤ cF)
    (f3 : ∀ i s, ∀ e ∈ ring i s, Fm.Adj e.1 e.2)
    {Res : SimpleGraph (Pt N)} (s1 : ∀ x y, Res.Adj x y → K.Adj x y) (s2 : ∀ x, dg Res x ≤ gg (nxt (N / 2 ^ j)))
    (s3 : ∀ x y, Fm.Adj x y → ¬ Res.Adj x y) (s4 : WinRes K σ b C (j + hh (N / 2 ^ j)) Res) (X : SimpleGraph (Pt N) → Prop)
    (hX : ∀ (H A : SimpleGraph (Pt N)) (Γ : ℕ), (∀ x y, H.Adj x y → K.Adj x y) → (∀ x, dg H x = Γ) → (∀ x y, (clq K j).Adj x y → H.Adj x y) →
      (∀ x y, (Fm ⊔ Res).Adj x y → H.Adj x y) → (∀ x y, A.Adj x y ↔ H.Adj x y ∧ ¬ ((clq K (j + hh (N / 2 ^ j))).Adj x y ∨ Res.Adj x y)) → X A)
    (phase : Clears X K b j c ring Fm T σT l (gg (nxt (N / 2 ^ j)) + 3) (Dd (N / 2 ^ j) + 3) u')
    (g0 : cF + gg (nxt (N / 2 ^ j)) ≤ gg (N / 2 ^ j))
    (n1 : T + σ * nxt (N / 2 ^ j) + Dd (nxt (N / 2 ^ j)) + 1 ≤ σ * (N / 2 ^ j))
    (n1' : Dd (N / 2 ^ j) + σ ≤ σ * nxt (N / 2 ^ j))
    (n2 : σT + 2 * (σ * (N / 2 ^ j + 1) + Dd (N / 2 ^ j)) + 2 * (c * 12) + (b + 1) * (2 * (N / 2 ^ j + 1)) < rs)
    (n3 : ((u' + gg (nxt (N / 2 ^ j)) + 7 : ℕ) : ℝ) * (2 * x) ≤ Dd (nxt (N / 2 ^ j))) (n3' : 2 * x ^ 2 ≤ Dd (nxt (N / 2 ^ j)))
    (n4 : (l : ℝ) * (2 * x) + 2 * x ^ 2 + T + σ * nxt (N / 2 ^ j) + 1 ≤ σ * ((N / 2 ^ j : ℕ) : ℝ))
    (n5 : (σ : ℝ) * (nxt (N / 2 ^ j) + 1) + gg (nxt (N / 2 ^ j)) + 1 + σ ≤ x ^ 198) :
    (∀ x y, (Fm ⊔ Res).Adj x y → K.Adj x y) ∧ (∀ x, dg (Fm ⊔ Res) x ≤ gg (N / 2 ^ j)) ∧ WinRes K σ b C j (Fm ⊔ Res) := by
  classical
  unfold WinRes at s4
  rw [nxt_level] at s4
  choose Pot pi ps using pots
  generalize hwx : x ^ 198 = wx at n5 pi
  set t := N / 2 ^ j with ht
  set j' := j + hh t with hj'
  set t' := nxt t with ht'
  have lev : N / 2 ^ j' = t' := nxt_level j
  refine ⟨fun y z h => h.elim (fun h => (f1 y z h).1) (s1 y z), fun y => (dg_le_add (fun y z h => h) y).trans ((add_le_add (f2 y) (s2 y)).trans g0), ?_⟩
  intro H Γ hHK hreg hΓ hclq hres
  change Γ ≤ σ * (t + 1) + Dd t at hΓ
  obtain ⟨Pr, hPr⟩ : ∃ Pr : SimpleGraph (Pt N), ∀ y z, Pr.Adj y z ↔ (clq K j').Adj y z ∨ Res.Adj y z := ⟨clq K j' ⊔ Res, fun _ _ => Iff.rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : SimpleGraph (Pt N), ∀ y z, A.Adj y z ↔ H.Adj y z ∧ ¬ Pr.Adj y z :=
    ⟨{ Adj := fun y z => H.Adj y z ∧ ¬ Pr.Adj y z
       symm := ⟨fun y z h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
       loopless := ⟨fun y h => h.1.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have c' : ∀ y z, (clq K j').Adj y z → (clq K j).Adj y z := fun y z h => ⟨h.1, bl_of_le (Nat.le_add_right _ _) h.2⟩
  have PrH : ∀ y z, Pr.Adj y z → H.Adj y z := fun y z h => ((hPr y z).1 h).elim (fun h => hclq y z (c' y z h)) (fun h => hres y z (Or.inr h))
  have hA : ∀ y z, A.Adj y z → ¬ Pr.Adj y z := fun y z h => ((hAd y z).1 h).2
  have hAH : ∀ y z, A.Adj y z → H.Adj y z := fun y z h => ((hAd y z).1 h).1
  have HA : H = A ⊔ Pr := by
    ext y z; constructor
    · intro h; by_cases h' : Pr.Adj y z
      · exact Or.inr h'
      · exact Or.inl ((hAd y z).2 ⟨h, h'⟩)
    · rintro (h | h); exacts [hAH y z h, PrH y z h]
  have dsum : ∀ y, Γ = dg A y + dg Pr y := fun y => by
    rw [← hreg y]; exact dg_disj (fun y z => by rw [HA]; rfl) hA y
  have dPr : ∀ y, dg Pr y ≤ σ * (t' + 1) + gg t' ∧ σ * t' ≤ dg Pr y + 1 := fun y => by
    have h1 := clq_deg hK j' y
    rw [lev] at h1
    have h2 := dg_le_add (A := clq K j') (B := Res) (C := Pr) (fun y z h => (hPr y z).1 h) y
    have h3 := dg_mono (U := Pr) (U' := clq K j') (fun y z h => (hPr y z).2 (Or.inl h)) y
    have h4 := s2 y
    constructor <;> omega
  obtain ⟨σ1, σ2⟩ := hK.sig
  have dH : ∀ y, dg (clq K j) y ≤ Γ := fun y => by rw [← hreg y]; exact dg_mono hclq y
  -- if there is no point, there is nothing to prove
  rcases isEmpty_or_nonempty (Pt N) with hem | ⟨⟨o⟩⟩
  · have : N / 2 ^ j = 0 := by
      have : N = 0 := by
        by_contra h; exact hem.false (⟨0, Nat.pos_of_ne_zero h⟩, true)
      rw [this]; simp
    exfalso; rw [ht, this] at n1; omega
  have Γ1 : σ * t ≤ Γ + 1 := (clq_deg hK j o).1.trans (by have := dH o; omega)
  have es : σ * (t' + 1) = σ * t' + σ := by ring
  have es2 : σ * (t + 1) = σ * t + σ := by ring
  obtain ⟨d, hd⟩ : ∃ d, d = Γ - σ * t' := ⟨_, rfl⟩
  have dΓ : d + σ * t' = Γ := by omega
  have hst : St K (bl j) (2 ^ j) ring (dg Pr) (σ * t') Pot A d 0 := by
    refine ⟨fun y z h => hHK y z (hAH y z h), fun y => by rw [dΓ, ← dsum y], fun B => pi B _ d (fun y z h => hHK _ _ (hAH _ _ h)) (by omega) ?_ fun y => ?_, fun i s _ => ?_⟩
    · have h1 : (σ:ℝ) * t ≤ d + σ * t' + 1 := by exact_mod_cast (show σ * t ≤ d + σ * t' + 1 by omega)
      have h2 : (0:ℝ) ≤ gg t' := Nat.cast_nonneg _
      have h3 : (σ:ℝ) * (t + 1) = σ * t + σ := by ring
      have h4 : (σ:ℝ) * (t' + 1) = σ * t' + σ := by ring
      have h5 : (0:ℝ) ≤ σ := Nat.cast_nonneg _
      linarith
    · have h1 : ((univ.filter fun z => (inside (bl j) B K).Adj y z ∧ ¬ (inside (bl j) B A).Adj y z).card) ≤ dg Pr y := by
        refine card_le_card_of_injOn (fun z => (z : Pt N)) (fun z hz => ?_) fun a _ b _ h => Subtype.ext h
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
        by_contra h3
        exact h2 ((hAd _ _).2 ⟨hclq _ _ ⟨h1, y.2.trans z.2.symm⟩, h3⟩)
      have h2 := h1.trans (dPr y).1
      have h3 : (((univ.filter fun z => (inside (bl j) B K).Adj y z ∧ ¬ (inside (bl j) B A).Adj y z).card : ℕ) : ℝ) ≤ σ * (t' + 1) + gg t' := by exact_mod_cast h2
      refine le_trans (le_trans (le_of_eq ?_) h3) ?_
      · congr
      · have : (0:ℝ) ≤ σ := Nat.cast_nonneg _
        linarith
    · refine le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun e he h => h ?_))
      have h1 := f3 i s e he
      refine (hAd _ _).2 ⟨hres _ _ (Or.inl h1), fun h0 => ?_⟩
      rcases (hPr _ _).1 h0 with h' | h'
      · exact (f1 _ _ h1).2 (c' _ _ h').2
      · exact s3 _ _ h1 h'
  have cd : ∀ y, cdg (bl j) A y ≤ Dd t + 3 := fun y => by
    have h1 : cdg (bl j) A y + dg (clq K j) y ≤ dg H y := by
      unfold cdg dg
      rw [← card_union_of_disjoint]
      · refine card_le_card fun z hz => ?_
        rcases mem_union.1 hz with h | h
        · exact mem_filter.2 ⟨mem_univ _, hAH _ _ (mem_filter.1 h).2.1⟩
        · exact mem_filter.2 ⟨mem_univ _, hclq _ _ (mem_filter.1 h).2⟩
      · rw [disjoint_left]; intro z h1 h2; exact (mem_filter.1 h1).2.2 (mem_filter.1 h2).2.2.symm
    rw [hreg] at h1
    have h2 := (clq_deg hK j y).1
    rw [← ht] at h2
    omega
  obtain ⟨n, hn⟩ : ∃ n, n = d - T - Dd t' := ⟨_, rfl⟩
  have e1 : T + (n + (σ * t' + Dd t' - C)) ≥ Γ - C := by omega
  refine Win.mono e1 ?_
  rw [HA]
  have tr : (T:ℝ) + σ * t' + 1 ≤ σ * t := by
    have : (T:ℝ) + σ * t' + Dd t' + 1 ≤ σ * t := by exact_mod_cast n1
    have h0 : (0:ℝ) ≤ Dd t' := Nat.cast_nonneg _
    linarith
  have dlow : (σ:ℝ) * t ≤ d + σ * t' + 1 := by exact_mod_cast (show σ * t ≤ d + σ * t' + 1 by omega)
  refine phase Pr (dg Pr) (σ * t') d _ Pot (fun y => by have := dPr y; omega) (by omega) (fun i hi B => ps B _ _ (by omega) ?_ ?_) ?_ A hA hst cd
    (hX H A Γ hHK hreg hclq hres fun y z => by rw [hAd, hPr]) (fun y z h => (hAd _ _).2 ⟨hres _ _ (Or.inl h), fun h0 => ?_⟩)
  · have h1 : (d:ℝ) ≤ ((d - i : ℕ) : ℝ) + T := by exact_mod_cast (show d ≤ d - i + T by omega)
    have h2 : (0:ℝ) ≤ l * (2 * x) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  · have h1 : (d:ℝ) ≤ ((d - i : ℕ) : ℝ) + T := by exact_mod_cast (show d ≤ d - i + T by omega)
    have h2 : (0:ℝ) ≤ 2 * x ^ 2 := by positivity
    linarith
  · intro A' hA' hst' hu'
    refine phaseB hK.board Nat.one_le_two_pow (bl_lt j) hr (block_card j) hrs (σ := σT) (n := n) (w := gg t' + 3) (l := u' + gg t' + 7) (u := u')
      (show σT + 2 * n + 2 * (c * 12) + (b + 1) * (2 * (t + 1)) < rs by
        have : n ≤ σ * (t + 1) + Dd t := by omega
        omega) (fun y => by have := dPr y; omega) (by omega) (by omega) (by omega) (fun i hi B => ps B _ _ (by omega) ?_ ?_)
      (T₀ := fun z => (z.1, !z.2)) (fun z => by simp) (fun z => hK.flip z) (fun z => rfl) ?_ hA' hst' hu'
    · have h1 : (Dd t' : ℝ) ≤ ((d - T - i : ℕ) : ℝ) := by exact_mod_cast (show Dd t' ≤ d - T - i by omega)
      linarith
    · have h1 : (Dd t' : ℝ) ≤ ((d - T - i : ℕ) : ℝ) := by exact_mod_cast (show Dd t' ≤ d - T - i by omega)
      linarith
    · intro A'' hA'' hst''
      refine s4 (A'' ⊔ Pr) (σ * t' + Dd t') (fun y z h => h.elim (hst''.le y z) fun h => hHK _ _ (PrH _ _ h)) (fun y => ?_) (by omega)
        (fun y z h => Or.inr ((hPr y z).2 (Or.inl h))) (fun y z h => Or.inr ((hPr y z).2 (Or.inr h)))
      have h1 := hst''.reg y
      rw [dg_disj (A := A'') (B := Pr) (fun y z => Iff.rfl) hA'' y, h1]; omega
  · rcases (hPr _ _).1 h0 with h' | h'
    · exact (f1 _ _ h).2 (c' _ _ h').2
    · exact s3 _ _ h h'

end Jackson
