module

public import Duplex.Initial.Ordinary
public import Duplex.Exchange.Main
public import Duplex.Initial.Keys

@[expose] public section

/-!
# The allowed letters, and the passage to the exchange of cells

The allowed letters are principal, not marked, and of small charge. Few letters are not allowed, hence almost all centres are ordinary.
`initial_of_fill` gives the required form of the result for one centre.
-/

namespace Duplex.Initial
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Output K hL E η Q J h F₀ I} {b : Signature.Basis O.layers.last}

open Classical in
/-- The allowed letters. -/
def allowed (O : Output K hL E η Q J h F₀ I) (c : Letter n → ℝ) : Finset (Letter n) :=
  {w | w ∈ K.act ∧ w ∉ O.sel.marks ∧ c w ≤ n ^ᵣ (-0.46)}

theorem mem_allowed {c : Letter n → ℝ} {w : Letter n} :
    w ∈ allowed O c ↔ w ∈ K.act ∧ w ∉ O.sel.marks ∧ c w ≤ n ^ᵣ (-0.46) := by
  classical
  simp [allowed]

theorem X_last : O.sel.X 0 ⊆ O.last.X := by
  rw [← O.X_eq]
  exact Exchange.Selection.X_sub (Nat.zero_le _)

theorem X_marks : O.sel.X 0 ⊆ O.sel.marks := (Exchange.Selection.X_sub (Nat.zero_le _)).trans Exchange.Selection.Xs_sub

theorem allowed_live {c : Letter n → ℝ} {w : Letter n} (hw : w ∈ allowed O c) : w ∈ live K O.last := by
  obtain ⟨h1, h2, -⟩ := mem_allowed.mp hw
  exact mem_sdiff.mpr ⟨h1, fun h3 => h2 (Exchange.Selection.Xs_sub (by rw [O.X_eq]; exact h3))⟩

theorem top_le (H : Setting K E η Q J h) : (E.top : ℝ) + 1000 ≤ Q := by
  have h1 := H.const₄
  have h2 : (0 : ℝ) ≤ E.cuts := Nat.cast_nonneg _
  linarith

open Classical in
/-- The marks and the letters of large charge. -/
def marked (O : Output K hL E η Q J h F₀ I) (c : Letter n → ℝ) : Finset (Letter n) :=
  {w | w ∈ O.sel.marks ∨ n ^ᵣ (-0.46) < c w}

theorem not_marked {c : Letter n → ℝ} {w : Letter n} (h1 : w ∈ K.act) (h2 : w ∉ marked O c) : w ∈ allowed O c := by
  simp only [marked, mem_filter, mem_univ, true_and, not_or, not_lt] at h2
  exact mem_allowed.mpr ⟨h1, h2.1, h2.2⟩

theorem card_marked (H : Setting K E η Q J h) (g : Exchange.Grid O.sel b.G) : (#(marked O g.c) : ℝ) ≤ n ^ᵣ 0.51 := by
  classical
  have hη := H.margin
  have hl := H.large
  have h1 : marked O g.c ⊆ O.sel.marks ∪ univ.filter fun w => n ^ᵣ (-0.46) ≤ g.c w := fun w hw => by
    rcases (mem_filter.mp hw).2 with h1 | h1
    · exact mem_union_left _ h1
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h1.le⟩)
  have h2 : (#(marked O g.c) : ℝ) ≤ #O.sel.marks + #(univ.filter fun w => n ^ᵣ (-0.46) ≤ g.c w) := by
    exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
  have h3 := O.sel.card_marks hl hη (top_le H)
  have h4 := card_large_le g.c_nonneg (hl.pos (-0.46)) g.c_sum
  have h5 := hl.le_div (c := 0.47) (le_refl (n ^ᵣ (2 * E.u))) (le_refl (n ^ᵣ (-0.46))) (by expo E)
  have h6 := hl.le_add (c := 0.51) h3 (h4.trans h5) (by expo E) (by expo E)
  refine h2.trans (le_trans (le_of_eq ?_) h6)
  congr 2

/-- **Few letters are not allowed.** -/
theorem card_not_allowed (H : Setting K E η Q J h) (g : Exchange.Grid O.sel b.G) :
    (#(allowed O g.c)ᶜ : ℝ) ≤ n ^ᵣ (1 - 10 ^ 4 * E.Δ) := by
  have hη := H.margin
  have h1 : (allowed O g.c)ᶜ ⊆ K.actᶜ ∪ marked O g.c := fun w hw => by
    by_contra hc
    simp only [mem_union, mem_compl, not_or, not_not] at hc
    exact mem_compl.mp hw (not_marked hc.1 hc.2)
  have h2 : (#(allowed O g.c)ᶜ : ℝ) ≤ #K.actᶜ + #(marked O g.c) := by exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
  exact h2.trans (H.large.le_add H.valid.small (card_marked H g) (by expo E) (by expo E))

/-- The cells with a role. -/
abbrev roles (O : Output K hL E η Q J h F₀ I) (W : Finset (Letter n)) : Roles (Exchange.ofLatin hL) :=
  Roles.of (Exchange.ofLatin hL) (O.sel.X 0) W

open Classical in
/-- **Few centres are not ordinary.** -/
theorem few_not_ordinary (H : Setting K E η Q J h) {W : Finset (Letter n)} (hW : (#Wᶜ : ℝ) ≤ n ^ᵣ (1 - 9000 * E.Δ)) :
    (#{f | ¬ (roles O W).Ordinary f} : ℝ) ≤ n ^ᵣ (2 - 2 * E.u) := by
  have hη := H.margin
  have hl := H.large
  have hn := hl.n_pos.le
  have hk := O.sel.card_X₀
  have h0 : (0 : ℝ) ≤ #(O.sel.X 0) := Nat.cast_nonneg _
  have h1 : (#{f | ¬ (roles O W).Ordinary f} : ℝ) ≤ #(O.sel.X 0) * n + 3 * (#(O.sel.X 0) * (#Wᶜ + #(O.sel.X 0)) * n) +
      27 * (#(O.sel.X 0) * #(O.sel.X 0) * n) := by
    convert Roles.card_not_ordinary (Exchange.ofLatin hL) (O.sel.X 0) W
  have h2 : (#(O.sel.X 0) : ℝ) * n ≤ n ^ᵣ 1.1 := hl.le_mul hk hl.self.le hn (by expo E)
  have h3 := hl.le_add (c := 1 - 8000 * E.Δ) hW hk (by expo E) (by expo E)
  have h4 := hl.le_mul (c := 1 - 7000 * E.Δ) hk h3 (by positivity) (by expo E)
  have h5 := hl.le_mul (c := 2 - 7000 * E.Δ) h4 hl.self.le hn (by linarith)
  have h6 := hl.le_const_mul (C := 3) (c := 2 - 6000 * E.Δ) (by linarith [H.Q_large]) h5 (by positivity) (by expo E)
  have h7 := hl.le_mul (c := 1.2) (hl.le_mul (c := 0.1) hk hk h0 (by expo E)) hl.self.le hn (by norm_num)
  have h8 := hl.le_const_mul (C := 27) (c := 1.3) (by linarith [H.Q_large]) h7 (by positivity) (by expo E)
  have h9 := hl.le_add (c := 2 - 5000 * E.Δ) (hl.le_add (c := 2 - 5500 * E.Δ) h2 h6 (by expo E) (by expo E)) h8 (by expo E) (by expo E)
  exact h1.trans (h9.trans (hl.mono (by expo E)))

/-! ## One centre -/

theorem filter_le_one {α : Type*} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} (h : ∀ a ∈ s, p a → ∀ a' ∈ s, p a' → a = a') :
    #(@Finset.filter _ p inst s) ≤ 1 :=
  card_le_one.mpr fun a ha a' ha' => h a (mem_filter.mp ha).1 (mem_filter.mp ha).2 a' (mem_filter.mp ha').1 (mem_filter.mp ha').2

theorem init_eq (g : Exchange.Grid O.sel b.G) (W : Finset (Letter n)) (f : Cell n) (kept : Finset (Cell n)) :
    (g.request f kept).init = (roles O W).tokens f := by
  ext e
  simp only [Exchange.Grid.request, Roles.tokens, mem_filter, mem_univ, true_and]
  refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun he => h.2 ?_, h.1⟩, h.2⟩⟩
  exact (O.sel.off 0 (Nat.zero_le _) e he).2

theorem not_dom {e : Cell n} (h : ∃ v ∈ O.sel.X 0, v ∈ latin L e) : e ∉ O.sel.dom O.sel.m := fun he => by
  obtain ⟨v, h1, h2⟩ := h
  exact disjoint_left.mp (O.sel.off 0 (Nat.zero_le _) e he).2 h2 h1

/-- What one must find for one centre: here `T` is the set of its tokens. -/
structure Filled (O : Output K hL E η Q J h F₀ I) (b : Signature.Basis O.layers.last) (G : Finset (Letter n)) (T kept : Finset (Cell n))
    (W : Finset (Letter n)) (r : ℝ) (P : Finset (Cell n)) : Prop where
  kept_sub : kept ⊆ P
  off : ∀ e ∈ P, e ∉ O.sel.dom O.sel.m
  two : ∀ v ∈ O.sel.X 0, #{e ∈ P | v ∈ latin L e} = 2
  one : ∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → ∀ w ∈ latin L e, w ∈ latin L e' → w ∈ O.sel.X 0
  avoid : ∀ e ∈ P, ∀ w ∈ latin L e, w ∉ W
  letters : ∀ e ∈ P, ∀ w ∈ latin L e, w ∉ O.sel.X 0 → w ∈ G
  card : (#P : ℝ) ≤ n ^ᵣ (0.44 + 2 * E.Δ)
  fst : (sigs b P - sigs b T).1 = 0
  snd : ∀ j, ‖(sigs b P - sigs b T).2 j‖ ≤ r * b.t j

theorem initial_of_fill {g : Exchange.Grid O.sel b.G} (ha : g.a = b.sig)
    (hball : ∀ (r : ℝ) (y : b.G), y ∈ g.gauge.ball r ↔ y.1 = 0 ∧ ∀ j, ‖y.2 j‖ ≤ r * b.t j) {f : Cell n} {kept : Finset (Cell n)}
    {W₀ : Finset (Letter n)} (hk : kept ⊆ (roles O W₀).tokens f) (h3 : #kept ≤ 3)
    (hfill : ∀ W : Finset (Letter n), (#W : ℝ) ≤ n ^ᵣ 0.35 → (∀ w ∈ W, w ∉ O.sel.X 0) → (∀ e ∈ kept, ∀ w ∈ latin L e, w ∉ W) →
      ∃ P, Filled O b (allowed O g.c) ((roles O W₀).tokens f) kept W (n ^ᵣ (-1 - 2 * E.Δ)) P) :
    (g.request f kept).Initial g.site E n where
  kept_sub := by rw [init_eq g W₀]; exact hk
  kept_card := h3
  fill W hW hWX hkW := by
    obtain ⟨P, p⟩ := hfill W hW (fun w hw hw' => disjoint_left.mp hWX hw hw') fun e he w hw hw' => disjoint_left.mp (hkW e he) hw hw'
    refine ⟨P, p.kept_sub, disjoint_left.mpr fun e he => p.off e he, fun v hv => ?_, fun v hv => ?_, fun e he _ =>
      disjoint_left.mpr fun w hw hw' => p.avoid e he w hw hw', fun e he w hw hX => ?_, p.card, ?_⟩
    · rw [← p.two v hv, Patch.Site.deg]
      congr!
    · rw [Patch.Site.deg]
      refine filter_le_one fun e he hve e' he' hve' => ?_
      by_contra hne
      exact hv (p.one e he e' he' hne v hve hve')
    · exact (mem_allowed.mp (p.letters e he w hw hX)).2
    · have h1 (T : Finset (Cell n)) : ∑ e ∈ T, g.site.sig e = sigs b T := by
        rw [sigs]
        refine sum_congr rfl fun e _ => ?_
        rw [← ha]
        rfl
      rw [init_eq g W₀, h1, h1]
      exact (hball _ _).mpr ⟨p.fst, p.snd⟩

/-! ## The thresholds -/

/-- The number of cells which a class must have. -/
def few (n : ℕ) : ℕ := ⌊n ^ᵣ 0.40⌋₊

theorem few_le (H : Setting K E η Q J h) : ((few n + 1 : ℕ) : ℝ) ≤ n ^ᵣ (0.40 + η) := by
  have h1 := Nat.floor_le (H.large.pos 0.40).le
  have h2 := H.large.absorb (C := 2) (a := 0.40) (b := 0.40 + η) (by linarith [H.Q_large]) le_rfl
  have h3 := H.large.one_le_pow (a := 0.40) (by norm_num)
  push_cast
  unfold few
  linarith

/-- The list of forbidden letters is short enough. -/
theorem room_few (H : Setting K E η Q J h) (O : Output K hL E η Q J h F₀ I) {W : Finset (Letter n)} (hW : (#W : ℝ) ≤ n ^ᵣ 0.35) :
    #W + 6 * #(O.sel.X 0) + 6 ≤ few n := by
  have hη := H.margin
  have hl := H.large
  refine Nat.le_floor ?_
  push_cast
  have h1 := hl.le_const_mul (C := 6) (c := 0.3) (by linarith [H.Q_large]) O.sel.card_X₀ (Nat.cast_nonneg _) (by expo E)
  have h2 := hl.const_le (C := 6) (b := 0.3) (by linarith [H.Q_large]) (by expo E)
  exact hl.le_add (hl.le_add (c := 0.36) hW h1 (by expo E) (by expo E)) h2 (by expo E) (by expo E)

end

end Duplex.Initial
