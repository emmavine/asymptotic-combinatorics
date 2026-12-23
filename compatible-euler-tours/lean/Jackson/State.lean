module

public import Jackson.Finish

/-! # The state of the game during a stage -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One round for the potential of one block, at nominal degree `d` and with error `l`. -/
def PotStep {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) (b : ℕ) (Pot : ℕ → SimpleGraph W → Prop) (d l : ℕ) : Prop :=
  ∀ (H : SimpleGraph W) (F : W → W) (Z : SimpleGraph W), (∀ x y, H.Adj x y → K.Adj x y) → Pot d H →
    (∀ x, dg H x ≤ d + l ∧ d ≤ dg H x + l) → Involutive F → (∀ x, F x ≠ x → K.Adj x (F x)) →
    (univ.filter fun x => F x = x).card ≤ l → DegLE b Z →
    ∃ P, Solves F P ∧ (∀ x, P x ≠ x → H.Adj x (P x) ∧ ¬ Z.Adj x (P x)) ∧ Pot (d - 1) (remove H P)

open Classical in
/-- Degree to other blocks. -/
noncomputable def cdg (β : V → ℕ) (A : SimpleGraph V) (x : V) : ℕ := (univ.filter fun y => A.Adj x y ∧ β y ≠ β x).card

open Classical in
lemma dg_split (β : V → ℕ) (A : SimpleGraph V) (B : ℕ) (x : Pts β B) : dg A x = dg (inside β B A) x + cdg β A x := by
  rw [dg, ← card_filter_add_card_filter_not (s := univ.filter fun y => A.Adj x y) (fun y => β y = β x), filter_filter, filter_filter, cdg, dg]
  congr 1
  symm
  refine card_bij (fun y _ => (y : V)) (fun y hy => ?_) (fun a _ b _ h => Subtype.ext h) (fun y hy => ?_)
  · simp only [mem_filter, mem_univ, true_and, SimpleGraph.comap_adj] at hy ⊢
    exact ⟨hy, y.2.trans x.2.symm⟩
  · simp only [mem_filter, mem_univ, true_and, SimpleGraph.comap_adj] at hy ⊢
    exact ⟨⟨y, hy.2.trans x.2⟩, hy.1, rfl⟩

open Classical in
/-- Every point loses exactly one edge. -/
lemma dg_remove {A : SimpleGraph V} {P : V → V} (hP : Involutive P) (h : ∀ x, A.Adj x (P x)) (x : V) : dg (remove A P) x + 1 = dg A x := by
  have e : (univ.filter fun y => (remove A P).Adj x y) = (univ.filter fun y => A.Adj x y).erase (P x) := by
    ext y; rw [mem_filter, mem_erase, mem_filter]
    exact ⟨fun ⟨u, a, b, _⟩ => ⟨fun e => b e.symm, u, a⟩, fun ⟨a, u, b⟩ => ⟨u, b, fun e => a e.symm, fun e => a (by rw [← e, hP])⟩⟩
  rw [dg, dg, e]
  exact card_erase_add_one (by simpa using h x)

/-- The state: `A` is the graph of edges that may be used, `d` the nominal degree inside the blocks, `σ` bounds the number
of spent edges in every bundle of the ring. The degree of `A` at `x` is `d + p₀ - dP x`. -/
structure St (K : SimpleGraph V) (β : V → ℕ) (k : ℕ) (ring : ℕ → Bool → Finset (V × V)) (dP : V → ℕ) (p₀ : ℕ)
    (Pot : ∀ B, ℕ → SimpleGraph (Pts β B) → Prop) (A : SimpleGraph V) (d σ : ℕ) : Prop where
  le : ∀ x y, A.Adj x y → K.Adj x y
  reg : ∀ x, dg A x + dP x = d + p₀
  pot : ∀ B, Pot B d (inside β B A)
  sp : ∀ i s, i + 1 < k → spent A (ring i s) ≤ σ

section
variable {K : SimpleGraph V} {β : V → ℕ} {k c : ℕ} {ring : ℕ → Bool → Finset (V × V)} {dP : V → ℕ} {p₀ : ℕ}
  {Pot : ∀ B, ℕ → SimpleGraph (Pts β B) → Prop} {A : SimpleGraph V} {d σ : ℕ}

open Classical in
lemma spent_remove (A : SimpleGraph V) {P : V → V} (hP : Involutive P) (E : Finset (V × V)) :
    spent (remove A P) E ≤ spent A E + (E.filter fun e => P e.1 = e.2).card := by
  refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  rw [mem_union, mem_filter, mem_filter]
  by_cases h : P e.1 = e.2
  · exact Or.inr ⟨h1, h⟩
  · exact Or.inl ⟨h1, fun h' => h2 ⟨h', h, fun e' => h (by rw [← e', hP])⟩⟩

open Classical in
/-- One round of a stage. -/
theorem St.round (hK : IsBoard K) (hk : 1 ≤ k) (hβ : ∀ x, β x < k) (hr : Ring K β k c ring) (h : St K β k ring dP p₀ Pot A d σ)
    (hd : 1 ≤ d) {b sB rs u w l c₀ : ℕ} (hsB : ∀ j, (univ.filter fun z => β z = j).card ≤ sB)
    (hrs : ∀ i s, i + 1 < k → rs ≤ (ring i s).card) (hroom : σ + 2 * (c * (2 * c₀ + 12)) + (b + 1) * sB < rs)
    (hu : ∀ x, cdg β A x ≤ u) (hw : ∀ x, dP x ≤ p₀ + w ∧ p₀ ≤ dP x + w) (hl : u + w ≤ l) (hl' : c₀ + 4 ≤ l)
    (hps : ∀ B, PotStep (inside β B K) b (Pot B) d l) {F f J T₀ : V → V} {Z : SimpleGraph V} (hZ : DegLE b Z)
    (bF : ∀ x, K.Adj x (F x)) (hP : Part K F f J) (hT : Bal β K f T₀)
    (hJ : ∀ z, J z ≠ z → A.Adj z (J z) ∧ ¬ Z.Adj z (J z) ∧ β (J z) ≠ β z) (hc : ∀ j, (cov β f j).card ≤ c₀) :
    ∃ P, Solves F P ∧ (∀ x, A.Adj x (P x) ∧ ¬ Z.Adj x (P x)) ∧ (∀ x, J x ≠ x → P x = J x) ∧
      (∀ x, β (P x) ≠ β x → J x = P x ∨ ∃ i s, (x, P x) ∈ ring i s ∨ (P x, x) ∈ ring i s) ∧
      ∀ σ', (∀ i s, i + 1 < k → σ + 2 + ((ring i s).filter fun e => J e.1 = e.2).card ≤ σ') →
        St K β k ring dP p₀ Pot (remove A P) (d - 1) σ' := by
  obtain ⟨P, p1, p2, p3, p4, p5, p6⟩ := finish hK β k hk hβ hr A Z h.le hZ hP hT hJ (fun x => (bF x).ne') hc le_rfl hl'
    (fun i s hi => (hr.bundle i s).robust hZ (hsB i) (lt_of_le_of_lt (by have := h.sp i s hi; omega) (lt_of_lt_of_le hroom (hrs i s hi))))
    (fun B => Pot B d) (fun B => Pot B (d - 1)) h.pot (fun B F' Z' h1 h2 h3 h4 h5 =>
      hps B _ F' Z' (fun x y => h.le _ _) h5 (fun x => by
        have a1 := dg_split β A B x
        have a2 := hu x
        have a3 := hw x
        have a4 := h.reg x
        constructor <;> omega) h1 h2 h3 h4)
  refine ⟨P, p1, p2, p4, p5, fun σ' hσ => ⟨fun x y hxy => h.le x y hxy.1, fun x => ?_, p3, fun i s hi => ?_⟩⟩
  · have a1 := dg_remove p1.inv (fun x => (p2 x).1) x
    have a2 := h.reg x
    omega
  · refine (spent_remove A p1.inv _).trans (le_trans ?_ (hσ i s hi))
    have a1 := h.sp i s hi
    have a2 := p6 i s
    have a3 : ((ring i s).filter fun e => P e.1 = e.2).card ≤ ((ring i s).filter fun e => P e.1 = e.2 ∧ J e.1 ≠ e.2).card +
        ((ring i s).filter fun e => J e.1 = e.2).card := by
      refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      rw [mem_union, mem_filter, mem_filter]
      by_cases h' : J e.1 = e.2
      · exact Or.inr ⟨h1, h'⟩
      · exact Or.inl ⟨h1, h2, h'⟩
    omega

end

/-- Playing with an invariant. -/
theorem win_iter {K : SimpleGraph V} {b : ℕ} (I : ℕ → SimpleGraph V → Prop) (n m : ℕ)
    (step : ∀ i < n, ∀ H, I i H → ∀ (F : V → V) (Z : SimpleGraph V), Involutive F → (∀ x, K.Adj x (F x)) → DegLE b Z →
      ∃ P, Solves F P ∧ (∀ x, H.Adj x (P x) ∧ ¬ Z.Adj x (P x)) ∧ I (i + 1) (remove H P))
    (last : ∀ H, I n H → Win K b m H) (H : SimpleGraph V) (h0 : I 0 H) : Win K b (n + m) H := by
  have key : ∀ j ≤ n, ∀ H, I (n - j) H → Win K b (j + m) H := by
    intro j
    induction j with
    | zero => intro _ H h; rw [Nat.zero_add]; exact last H h
    | succ j ih =>
      intro hj H h
      rw [Nat.succ_add]
      intro F Z h1 h2 h3
      obtain ⟨P, a, c, d⟩ := step _ (by omega) H h F Z h1 h2 h3
      exact ⟨P, a, c, ih (by omega) _ (by rwa [show n - (j + 1) + 1 = n - j by omega] at d)⟩
  exact key n le_rfl H (by simpa using h0)

end Jackson
