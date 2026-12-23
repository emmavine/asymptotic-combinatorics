module

public import RuskeySavage.Levels.AfterContraction
public import RuskeySavage.Paths.Marks.Main

@[expose] public section

/-!
# Two regions: dispersed couples of prescribed verticals

`exists_spaced`: greedy choice of elements without conflict. `CoupleData`: what the marking proposition and
the crossing proposition give for the couples of `K`. Every position of a couple has degree one in `P`, and its piece is
its vertical (`CoupleData.reach`). `CoupleData.exists_far`: many couples at mutual distance larger than `R`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Ty

open Finset SimpleGraph RuskeySavage Combined.Lev

variable {n : ℕ}

open Classical in
/-- **Greedy choice.** Every element is in conflict with at most `D` elements, itself included. -/
lemma exists_spaced {β : Type*} (K : Finset β) (conf : β → β → Prop) (hrefl : ∀ κ, conf κ κ)
    (hsymm : ∀ κ κ', conf κ κ' → conf κ' κ) {D : ℕ} (hD : 0 < D)
    (h : ∀ κ ∈ K, ∀ T ⊆ K, (∀ κ' ∈ T, conf κ κ') → T.card ≤ D) (m : ℕ) (hm : m * D ≤ K.card) :
    ∃ S ⊆ K, S.card = m ∧ ∀ κ ∈ S, ∀ κ' ∈ S, κ ≠ κ' → ¬ conf κ κ' := by
  induction m with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ m ih =>
    obtain ⟨S, hSK, hSc, hS⟩ := ih (le_trans (Nat.mul_le_mul_right D (Nat.le_succ m)) hm)
    have h1 : (S.biUnion fun κ => K.filter fun κ' => conf κ κ').card ≤ m * D := by
      rw [← hSc]; exact card_biUnion_le_card_mul _ _ _ fun κ hκ =>
        h κ (hSK hκ) _ (filter_subset _ _) fun κ' hκ' => (mem_filter.1 hκ').2
    have h2 : (S.biUnion fun κ => K.filter fun κ' => conf κ κ').card < K.card := by
      rw [Nat.succ_mul] at hm; omega
    obtain ⟨κ, hκ, hκS⟩ := exists_mem_notMem_of_card_lt_card h2
    have h3 : ∀ κ' ∈ S, ¬ conf κ' κ := fun κ' hκ' hc =>
      hκS (mem_biUnion.2 ⟨κ', hκ', mem_filter.2 ⟨hκ, hc⟩⟩)
    have h4 : κ ∉ S := fun hc => h3 κ hc (hrefl κ)
    refine ⟨insert κ S, insert_subset hκ hSK, by rw [card_insert_of_notMem h4, hSc], ?_⟩
    intro x hx y hy hxy
    rcases mem_insert.1 hx with hx' | hx' <;> rcases mem_insert.1 hy with hy' | hy'
    · exact absurd (hx'.trans hy'.symm) hxy
    · rw [hx']; exact fun hc => h3 y hy' (hsymm _ _ hc)
    · rw [hy']; exact h3 x hx'
    · exact hS x hx' y hy' hxy

/-- Data on the couples: a part of `Marks`, `Wiring` and `CouplesReady`. -/
structure CoupleData (s : Fin n) (K : Finset (V n × Fin n)) (P : Finset (Sym2 (V n)))
    (W : Sym2 (Place n) → ℝ) : Prop where
  dir : ∀ κ ∈ K, κ.2 ≠ s ∧ κ.1 s = false
  disj : ∀ κ ∈ K, ∀ κ' ∈ K, κ ≠ κ' → Disjoint (couplePos s κ) (couplePos s κ')
  deg : ∀ κ ∈ K, ∀ x ∈ couplePos s κ, RuskeySavage.deg P x = 1
  vert : ∀ κ ∈ K, ∀ x ∈ couplePos s κ, s(x, fl s x) ∈ P
  low : ∀ κ ∈ K, W s((κ.1, false), (fl κ.2 κ.1, false)) ≠ 0
  high : ∀ κ ∈ K, W s((fl s κ.1, false), (fl s (fl κ.2 κ.1), false)) ≠ 0

lemma mem_couplePos {s : Fin n} {κ : V n × Fin n} {x : V n} : x ∈ couplePos s κ ↔
    x = κ.1 ∨ x = fl s κ.1 ∨ x = fl κ.2 κ.1 ∨ x = fl s (fl κ.2 κ.1) := by
  simp only [couplePos, mem_insert, mem_singleton]

lemma fl_mem_couplePos {s : Fin n} {κ : V n × Fin n} {x : V n} (hx : x ∈ couplePos s κ) :
    fl s x ∈ couplePos s κ := by
  rw [mem_couplePos] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (Proofs.fl_fl _ _)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl (Proofs.fl_fl _ _)))

/-- The couples of the crossing proposition satisfy `CoupleData`. -/
theorem coupleData {a B t₁ t₄ c : ℝ} {M : Finset (Sym2 (V n))} {s : Fin n} {U : Finset (V n)}
    {K : Finset (V n × Fin n)} {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)}
    {priv : V n → Bool} {A : V n → Finset (V n)} (hMk : Marks c M (some s) U K)
    (hW : Wiring a B t₁ t₄ M (some s) P W Prot priv A) (hR : CouplesReady s K W Prot priv) :
    CoupleData s K P W := by
  have hv : ∀ κ ∈ K, ∀ x ∈ couplePos s κ, s(x, fl s x) ∈ P := fun κ hκ x hx => by
    obtain ⟨-, -, -, h1, h2⟩ := hMk.two_couple s rfl κ hκ
    refine hW.sub ?_
    rw [mem_couplePos] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1
    · rw [Proofs.fl_fl, Sym2.eq_swap]; exact h1
    · exact h2
    · rw [Proofs.fl_fl, Sym2.eq_swap]; exact h2
  have hd : ∀ κ ∈ K, ∀ x ∈ couplePos s κ, deg P x = 1 := fun κ hκ x hx => by
    have h1 := (hW.prot_active x ((hR κ hκ).1 hx)).deg_le_one
    have h2 : 0 < deg P x := deg_pos_iff.2 ⟨_, hv κ hκ x hx, Sym2.mem_mk_left _ _⟩
    simp only at h1; omega
  have hp : ∀ κ ∈ K, ∀ x ∈ couplePos s κ, priv x = false := fun κ hκ x hx => by
    have h1 := hW.prot_active x ((hR κ hκ).1 hx)
    have h2 := hd κ hκ x hx
    cases h3 : priv x
    · rfl
    · rw [h3] at h1; simp [Active, h2] at h1
  refine ⟨fun κ hκ => ?_, hMk.two_disjoint s rfl, hd, hv, fun κ hκ => ?_, fun κ hκ => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hMk.two_couple s rfl κ hκ; exact ⟨h1, h2⟩
  · have h1 := (hR κ hκ).2.1
    rwa [hp κ hκ _ (mem_couplePos.2 (Or.inl rfl)),
      hp κ hκ _ (mem_couplePos.2 (Or.inr (Or.inr (Or.inl rfl))))] at h1
  · have h1 := (hR κ hκ).2.2
    rwa [hp κ hκ _ (mem_couplePos.2 (Or.inr (Or.inl rfl))),
      hp κ hκ _ (mem_couplePos.2 (Or.inr (Or.inr (Or.inr rfl))))] at h1

section Facts

variable {s : Fin n} {K : Finset (V n × Fin n)} {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ}
  (h : CoupleData s K P W)

include h

lemma CoupleData.active {κ : V n × Fin n} (hκ : κ ∈ K) {x : V n} (hx : x ∈ couplePos s κ) :
    Active P (x, false) := by
  have := h.deg κ hκ x hx
  simp [Active, this]

/-- The piece of a position of a couple is its vertical. -/
lemma CoupleData.reach {κ : V n × Fin n} (hκ : κ ∈ K) {x y : V n} (hx : x ∈ couplePos s κ)
    (hr : Reach P x y) : y = x ∨ y = fl s x := by
  have key : ∀ z ∈ couplePos s κ, ∀ w, s(z, w) ∈ P → w = fl s z := fun z hz w hw => by
    have h1 := card_le_one.1 (h.deg κ hκ z hz).le _ (mem_filter.2 ⟨hw, Sym2.mem_mk_left _ _⟩) _
      (mem_filter.2 ⟨h.vert κ hκ z hz, Sym2.mem_mk_left _ _⟩)
    exact Sym2.congr_right.1 h1
  refine Components.reach_closed (fun z => z = x ∨ z = fl s x) ?_ hr (Or.inl rfl)
  rintro z w (rfl | rfl) hzw
  · exact Or.inr (key z hx w hzw)
  · left; rw [key _ (fl_mem_couplePos hx) w hzw, Proofs.fl_fl]

/-- Pieces of positions of distinct couples are distinct. -/
lemma CoupleData.not_reach {κ κ' : V n × Fin n} (hκ : κ ∈ K) (hκ' : κ' ∈ K) (hne : κ ≠ κ') {x y : V n}
    (hx : x ∈ couplePos s κ) (hy : y ∈ couplePos s κ') : ¬ Reach P x y := fun hr => by
  have h1 : y ∈ couplePos s κ := by
    rcases h.reach hκ hx hr with rfl | rfl
    · exact hx
    · exact fl_mem_couplePos hx
  exact Finset.disjoint_left.1 (h.disj κ hκ κ' hκ' hne) h1 hy

/-- The two verticals of a couple are distinct pieces. -/
lemma CoupleData.not_reach_row {κ : V n × Fin n} (hκ : κ ∈ K) {x : V n} (hx : x ∈ couplePos s κ) :
    ¬ Reach P x (fl κ.2 x) := fun hr => by
  rcases h.reach hκ hx hr with h1 | h1
  · exact RuskeySavage.flip_ne κ.2 x h1
  · exact (h.dir κ hκ).1 (flip_inj_left h1)

/-- **Many couples at mutual distance larger than `R`.** -/
theorem CoupleData.exists_far (R m : ℕ) (hm : m * (4 * (n + 1) ^ R) ≤ K.card) :
    ∃ S ⊆ K, S.card = m ∧ ∀ κ ∈ S, ∀ κ' ∈ S, κ ≠ κ' → ∀ x ∈ couplePos s κ, ∀ y ∈ couplePos s κ',
      R < hammingDist x y := by
  classical
  obtain ⟨S, h1, h2, h3⟩ := exists_spaced K
    (fun κ κ' => ∃ x ∈ couplePos s κ, ∃ y ∈ couplePos s κ', hammingDist x y ≤ R)
    (fun κ => ⟨κ.1, mem_couplePos.2 (Or.inl rfl), κ.1, mem_couplePos.2 (Or.inl rfl), by simp⟩)
    (fun κ κ' ⟨x, hx, y, hy, hd⟩ => ⟨y, hy, x, hx, by rwa [hammingDist_comm]⟩)
    (D := 4 * (n + 1) ^ R) (by positivity) (fun κ hκ T hTK hT => by
      -- a couple in conflict has a position in one of four balls
      have hex : ∀ κ' ∈ T, ∃ y ∈ (couplePos s κ).biUnion (fun x => ball x R), y ∈ couplePos s κ' :=
          fun κ' hκ' => by
        obtain ⟨x, hx, y, hy, hd⟩ := hT κ' hκ'
        exact ⟨y, mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, hd⟩⟩, hy⟩
      choose! f hf1 hf2 using hex
      refine (card_le_card_of_injOn f (fun κ' hκ' => hf1 κ' (mem_coe.1 hκ')) fun κ' hκ' κ'' hκ'' he => ?_).trans ?_
      · rw [mem_coe] at hκ' hκ''
        by_contra hne
        exact Finset.disjoint_left.1 (h.disj κ' (hTK hκ') κ'' (hTK hκ'') hne)
          (hf2 κ' hκ') (he ▸ hf2 κ'' hκ'')
      · refine (card_biUnion_le_card_mul _ _ _ fun x _ => RuskeySavage.card_ball_le x R).trans ?_
        exact Nat.mul_le_mul_right _ card_le_four) m hm
  refine ⟨S, h1, h2, fun κ hκ κ' hκ' hne x hx y hy => ?_⟩
  by_contra hcon
  exact h3 κ hκ κ' hκ' hne ⟨x, hx, y, hy, not_lt.1 hcon⟩

end Facts

end Combined.Proofs.Ty
