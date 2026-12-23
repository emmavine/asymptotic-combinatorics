module

public import ArcMarginals.Common.LocalLemma
public import ArcMarginals.Common.Concentration
public import Jackson.AddMany
public import Jackson.Round

/-! # Nearly balanced matchings (bipartite setting), with the local lemma -/

@[expose] public section

namespace Jackson
open Function Finset ArcMarginals

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- A matching whose edges lie on different pairs of the request can be contracted. -/
lemma isoPart {K : SimpleGraph V} (hK : IsBoard K) {F : V → V} (hF : Involutive F) (bF : ∀ x, K.Adj x (F x)) (n : ℕ) :
    ∀ J : V → V, Involutive J → (∀ x, J x ≠ x → K.Adj x (J x)) → (∀ x, J x ≠ x → J (F x) = F x) → (univ.filter fun x => J x ≠ x).card = n →
      ∃ f, Part K F f J ∧ ∀ z, J z = z → J (F z) = F z → f z = F z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J iJ kJ sJ hn
  by_cases hex : ∃ x, J x ≠ x
  swap
  · push Not at hex
    have : J = id := funext hex
    subst this
    exact ⟨F, Part.refl hF fun x _ => bF x, fun _ _ _ => rfl⟩
  obtain ⟨x, hx⟩ := hex
  set y := J x with hy
  have hyx : J y = x := iJ x
  have hJy : J y ≠ y := by rw [hyx]; exact hx.symm
  let J1 : V → V := fun z => if z = x ∨ z = y then z else J z
  have t1 : ∀ z, z ≠ x → z ≠ y → J z ≠ x ∧ J z ≠ y := fun z a b =>
    ⟨fun e => b (by rw [← iJ z, e]), fun e => a (by rw [← iJ z, e, hyx])⟩
  have i1 : Involutive J1 := fun z => by
    by_cases a : z = x ∨ z = y
    · simp [J1, a]
    · have a' := a; push Not at a'
      have := t1 z a'.1 a'.2
      simp [J1, a, this.1, this.2, iJ z]
  have v1 : ∀ z, z ≠ x → z ≠ y → J1 z = J z := fun z a b => by simp [J1, a, b]
  have v2 : ∀ z, J z = z → J1 z = z := fun z h => by simp only [J1]; split_ifs; exacts [rfl, h]
  have s1 : ∀ z, J1 z ≠ z → z ≠ x ∧ z ≠ y ∧ J z ≠ z := fun z h => by
    have a : z ≠ x := fun e => h (by simp [J1, e])
    have b : z ≠ y := fun e => h (by simp [J1, e])
    exact ⟨a, b, by rwa [v1 z a b] at h⟩
  obtain ⟨f1, p1, p2⟩ := ih _ (by
      rw [← hn]
      refine card_lt_card (ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨x, by simpa using hx, by simp [J1]⟩)
      exact mem_filter.2 ⟨mem_univ _, (s1 z (mem_filter.1 hz).2).2.2⟩) J1 i1 (fun z hz => by
      obtain ⟨a, b, c⟩ := s1 z hz; rw [v1 z a b]; exact kJ z c) (fun z hz => v2 _ (sJ z (s1 z hz).2.2)) rfl
  have fx : f1 x = F x := p2 x (by simp [J1]) (v2 _ (sJ x hx))
  have fy : f1 y = F y := p2 y (by simp [J1]) (v2 _ (sJ y hJy))
  have hxy : x ≠ y := hx.symm
  have nxy : F x ≠ y := fun e => hJy (by rw [← e]; exact sJ x hx)
  have p := p1.add hK (x := x) (y := y) (by rw [fx]; exact (bF x).ne') (by rw [fy]; exact (bF y).ne') (kJ x hx) (by rw [fx]; exact nxy)
  have eJ : add J1 x y = J := by
    ext z
    by_cases a : z = x
    · subst a; simp [add, hy]
    by_cases b : z = y
    · subst b; simp [add, a, hyx]
    simp [add, a, b, J1]
  rw [eJ] at p
  refine ⟨_, p, fun z h1 h2 => ?_⟩
  have a1 : z ≠ x := fun e => hx ((congrArg J e).symm.trans (h1.trans e))
  have a2 : z ≠ y := fun e => hJy ((congrArg J e).symm.trans (h1.trans e))
  have a3 : z ≠ F x := fun e => by
    have : F z = x := by rw [e, hF]
    rw [this] at h2; exact hx h2
  have a4 : z ≠ F y := fun e => by
    have : F z = y := by rw [e, hF]
    rw [this] at h2; exact hJy h2
  simp only [red, a1, a2, fx, fy, a3, a4, or_self, if_false]
  exact p2 z (v2 z h1) (v2 _ h2)

/-- Independent uniform choices of a side and a label. -/
noncomputable def choices (V : Type) [Fintype V] [DecidableEq V] (D : ℕ) (hD : 0 < D) : FinProd where
  ι := V
  Ω := fun _ => Bool × Fin D
  p := fun _ _ => 1 / (2 * D)
  p_nonneg := fun _ _ => by positivity
  p_sum := fun _ => by
    have : (0:ℝ) < D := by exact_mod_cast hD
    simp; field_simp

lemma prob_one {D : ℕ} (hD : 0 < D) (i : V) (a : Bool × Fin D) : (choices V D hD).prob (fun ω => ω i = a) = 1 / (2 * D) := by
  refine Eq.trans (@FinProd.prob_eq_expect (choices V D hD) (fun ω : V → Bool × Fin D => ω i = a) (fun ω => instDecidableEqProd _ _)) ?_
  refine Eq.trans (ExpectTools.expect_coord (choices V D hD) i (fun b : Bool × Fin D => if b = a then (1:ℝ) else 0)) ?_
  change ∑ b : Bool × Fin D, 1 / (2 * (D:ℝ)) * (if b = a then (1:ℝ) else 0) = _
  simp

lemma prob_two {D : ℕ} (hD : 0 < D) {i i' : V} (hi : i ≠ i') (a b : Bool × Fin D) :
    (choices V D hD).prob (fun ω => ω i = a ∧ ω i' = b) = 1 / (2 * (D:ℝ)) ^ 2 := by
  have h1 : (choices V D hD).DependsOn (fun ω => ω i = a) (show Finset (choices V D hD).ι from ({i} : Finset V)) := fun ω η h =>
    congrArg (· = a) (h i (mem_coe.2 (mem_singleton_self i)))
  have h2 : (choices V D hD).DependsOn (fun ω => ω i' = b) (show Finset (choices V D hD).ι from ({i'} : Finset V)) := fun ω η h =>
    congrArg (· = b) (h i' (mem_coe.2 (mem_singleton_self i')))
  rw [FinProd.prob_independent _ h1 h2 (disjoint_singleton.2 hi), prob_one, prob_one, ← sq, one_div, one_div, inv_pow]

section Sel
variable (sd : V → Bool) (F : V → V) (U : SimpleGraph V) {D : ℕ} (lab : V → V → Fin D)

/-- Representative of a pair. -/
def cx (x : V) : V := if sd x = true then x else F x

/-- The edge `x y` is chosen by both pairs. -/
def Sel (ω : V → Bool × Fin D) (x y : V) : Prop := U.Adj x y ∧ ω (cx sd F x) = (sd x, lab x y) ∧ ω (cx sd F y) = (sd y, lab y x)

variable {sd F U lab}

omit [Fintype V] [DecidableEq V] in
lemma Sel.symm {ω : V → Bool × Fin D} {x y : V} (h : Sel sd F U lab ω x y) : Sel sd F U lab ω y x := ⟨h.1.symm, h.2.2, h.2.1⟩

omit [Fintype V] [DecidableEq V] in
lemma Sel.uniq (hl : ∀ x y y', U.Adj x y → U.Adj x y' → lab x y = lab x y' → y = y') {ω : V → Bool × Fin D} {x y y' : V}
    (h : Sel sd F U lab ω x y) (h' : Sel sd F U lab ω x y') : y = y' :=
  hl x y y' h.1 h'.1 (Prod.ext_iff.1 (h.2.1.symm.trans h'.2.1)).2

omit [Fintype V] [DecidableEq V] in
lemma cx_flip (hF : Involutive F) (hs : ∀ x, sd (F x) ≠ sd x) (x : V) : cx sd F (F x) = cx sd F x := by
  unfold cx
  have := hs x
  cases h : sd x <;> cases h' : sd (F x) <;> simp_all [hF x]

omit [Fintype V] [DecidableEq V] in
lemma cx_eq (hF : Involutive F) {x y : V} (h : cx sd F x = y) : x = y ∨ x = F y := by
  unfold cx at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr (by rw [← h, hF])

omit [Fintype V] [DecidableEq V] in
lemma cx_inj (hF : Involutive F) {x y : V} (h : cx sd F x = cx sd F y) : y = x ∨ y = F x := by
  unfold cx at h
  split_ifs at h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, hF])
  · exact Or.inr h.symm
  · exact Or.inl (hF.injective h).symm

open Classical in
/-- Selected points of `Q`. -/
noncomputable def cntS (sd : V → Bool) (F : V → V) (U : SimpleGraph V) (lab : V → V → Fin D) (Q : Finset V) (ω : V → Bool × Fin D) : ℕ :=
  (Q.filter fun x => ∃ y, Sel sd F U lab ω x y).card

open Classical in
lemma cntS_expect (hF : Involutive F) (hD : 0 < D) (hU : ∀ x y, U.Adj x y → y ≠ F x)
    (hl : ∀ x y y', U.Adj x y → U.Adj x y' → lab x y = lab x y' → y = y') (Q : Finset V) :
    (choices V D hD).expect (fun ω => (cntS sd F U lab Q ω : ℝ)) = (∑ x ∈ Q, dg U x : ℕ) / (2 * D) ^ 2 := by
  set P := choices V D hD
  have e1 : ∀ ω : V → Bool × Fin D, (cntS sd F U lab Q ω : ℝ) = ∑ x ∈ Q, ∑ y, if Sel sd F U lab ω x y then (1:ℝ) else 0 := fun ω => by
    rw [cntS, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : ∃ y, Sel sd F U lab ω x y
    · obtain ⟨y, hy⟩ := h
      rw [if_pos ⟨y, hy⟩, sum_eq_single y (fun y' _ hne => if_neg fun h' => hne (h'.uniq hl hy)) (by simp), if_pos hy]; simp
    · rw [if_neg h, sum_eq_zero fun y _ => if_neg fun h' => h ⟨y, h'⟩]; simp
  have e2 : ∀ x y, P.prob (fun ω => Sel sd F U lab ω x y) = if U.Adj x y then 1 / (2 * (D:ℝ)) ^ 2 else 0 := fun x y => by
    by_cases h : U.Adj x y
    swap
    · have : (fun ω : P.Outcome => Sel sd F U lab ω x y) = fun _ => False := funext fun ω => propext ⟨fun h' => h h'.1, False.elim⟩
      rw [if_neg h, this, P.prob_false]
    rw [if_pos h]
    have ne : cx sd F x ≠ cx sd F y := fun e => by
      rcases cx_inj hF e with h' | h'
      · exact h.ne h'.symm
      · exact hU x y h h'
    have : (fun ω : P.Outcome => Sel sd F U lab ω x y) = fun ω => ω (cx sd F x) = (sd x, lab x y) ∧ ω (cx sd F y) = (sd y, lab y x) :=
      funext fun ω => propext ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    rw [this]; exact prob_two hD ne _ _
  have e3 : P.expect (fun ω => (cntS sd F U lab Q ω : ℝ)) = ∑ x ∈ Q, ∑ y, P.prob (fun ω => Sel sd F U lab ω x y) := by
    unfold FinProd.expect
    have : ∀ ω : V → Bool × Fin D, P.weight ω * (cntS sd F U lab Q ω : ℝ) = ∑ x ∈ Q, ∑ y, if Sel sd F U lab ω x y then P.weight ω else 0 := fun ω => by
      rw [e1, mul_sum]; refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun y _ => by split_ifs <;> simp
    exact (sum_congr rfl fun ω _ => this ω).trans (sum_comm.trans (sum_congr rfl fun x _ => sum_comm.trans (sum_congr rfl fun y _ =>
      (@FinProd.prob_eq P (fun ω : V → Bool × Fin D => Sel sd F U lab ω x y) _).symm)))
  rw [e3, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [e2]
  rw [← sum_filter, sum_const, nsmul_eq_mul, dg, mul_one_div]

open Classical in
/-- Changing one choice changes the count by at most four. -/
lemma cntS_diff (hF : Involutive F) (hl : ∀ x y y', U.Adj x y → U.Adj x y' → lab x y = lab x y' → y = y') (Q : Finset V) (q : V) (ω η : V → Bool × Fin D)
    (h : ∀ i, i ≠ q → ω i = η i) : (cntS sd F U lab Q ω : ℝ) ≤ cntS sd F U lab Q η + 4 := by
  let pr : V → Finset V := fun y => univ.filter fun x => Sel sd F U lab ω y x
  have pc : ∀ y, (pr y).card ≤ 1 := fun y => card_le_one.2 fun a ha b hb => ((mem_filter.1 ha).2).uniq hl (mem_filter.1 hb).2
  have hs : (Q.filter fun x => ∃ y, Sel sd F U lab ω x y) ⊆ (Q.filter fun x => ∃ y, Sel sd F U lab η x y) ∪ ({q, F q} ∪ (pr q ∪ pr (F q))) := fun x hx => by
    obtain ⟨hxQ, y, hy⟩ := mem_filter.1 hx
    by_cases h1 : cx sd F x = q
    · refine mem_union_right _ (mem_union_left _ ?_)
      rcases cx_eq hF h1 with h | h <;> simp [h]
    by_cases h2 : cx sd F y = q
    · refine mem_union_right _ (mem_union_right _ ?_)
      rcases cx_eq hF h2 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h ▸ hy.symm⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h ▸ hy.symm⟩)
    exact mem_union_left _ (mem_filter.2 ⟨hxQ, y, hy.1, (h _ h1) ▸ hy.2.1, (h _ h2) ▸ hy.2.2⟩)
  have c1 := (card_le_card hs).trans (card_union_le _ _)
  have c2 := card_union_le {q, F q} (pr q ∪ pr (F q))
  have c3 := card_union_le (pr q) (pr (F q))
  have c4 : ({q, F q} : Finset V).card ≤ 2 := card_le_two
  have := pc q; have := pc (F q)
  have : cntS sd F U lab Q ω ≤ cntS sd F U lab Q η + 4 := by unfold cntS; omega
  exact_mod_cast this

open Classical in
/-- The choices on which the count depends. -/
noncomputable def deps (sd : V → Bool) (F : V → V) (U : SimpleGraph V) (Q : Finset V) : Finset V :=
  (Q ∪ Q.biUnion fun x => univ.filter fun y => U.Adj x y).image (cx sd F)

lemma deps_card (Q : Finset V) (hD : ∀ x, dg U x ≤ D) : (deps sd F U Q).card ≤ Q.card * (D + 1) := by
  classical
  refine card_image_le.trans ((card_union_le _ _).trans ?_)
  have := card_biUnion_le_card_mul Q (fun x => univ.filter fun y => U.Adj x y) D fun x _ => by
    refine le_trans (le_of_eq ?_) (hD x); unfold dg; congr
  have h2 : (Q.biUnion fun x => univ.filter fun y => U.Adj x y).card ≤ Q.card * D := by convert this
  rw [mul_add, mul_one]; omega

lemma cntS_dep (Q : Finset V) (ω η : V → Bool × Fin D) (h : ∀ i ∈ deps sd F U Q, ω i = η i) : cntS sd F U lab Q ω = cntS sd F U lab Q η := by
  classical
  unfold cntS; congr 1
  refine filter_congr fun x hx => exists_congr fun y => ?_
  by_cases hxy : U.Adj x y
  swap
  · exact ⟨fun h' => absurd h'.1 hxy, fun h' => absurd h'.1 hxy⟩
  have h1 := h (cx sd F x) (mem_image_of_mem _ (mem_union_left _ hx))
  have h2 := h (cx sd F y) (mem_image_of_mem _ (mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, hxy⟩⟩)))
  unfold Sel; rw [h1, h2]

/-- Concentration. -/
lemma cntS_tail (hF : Involutive F) (hD : 0 < D) (hl : ∀ x y y', U.Adj x y → U.Adj x y' → lab x y = lab x y' → y = y') (Q : Finset V)
    {m : ℝ} (hm : 0 < m) (hS : ((deps sd F U Q).card : ℝ) ≤ m) {τ : ℝ} (hτ : 0 ≤ τ) :
    (choices V D hD).prob (fun ω => τ ≤ |(cntS sd F U lab Q ω : ℝ) - (choices V D hD).expect fun ω => (cntS sd F U lab Q ω : ℝ)|) ≤
      2 * Real.exp (-(τ ^ 2 / (8 * m))) := by
  set P := choices V D hD
  set f : P.Outcome → ℝ := fun ω => (cntS sd F U lab Q ω : ℝ)
  have bd : P.BoundedDiff f (fun _ => 4) := fun i ω η h => by
    have h1 := cntS_diff (sd := sd) hF hl Q i ω η h
    have h2 := cntS_diff (sd := sd) hF hl Q i η ω fun j hj => (h j hj).symm
    rw [abs_le]; constructor <;> simp only [f] <;> linarith
  have dep : P.DependsOn f (show Finset P.ι from deps sd F U Q) := fun ω η h =>
    congrArg (fun n : ℕ => (n : ℝ)) (cntS_dep Q ω η fun i hi => h i hi)
  set r := τ / (4 * m) with hr
  have r0 : 0 ≤ r := by positivity
  have m1 := P.mgf_bound bd dep r
  have m2 := P.mgf_bound bd dep (-r)
  have tt := P.two_tails f τ r r0
  have ex : ∀ t : ℝ, t ^ 2 = r ^ 2 → Real.exp ((∑ _i ∈ deps sd F U Q, (4:ℝ) ^ 2) * t ^ 2 / 8) ≤ Real.exp (2 * m * r ^ 2) := fun t ht => by
    refine Real.exp_le_exp.2 ?_
    rw [sum_const, nsmul_eq_mul, ht]
    have := mul_le_mul_of_nonneg_right hS (sq_nonneg r)
    linarith
  have h1 : P.prob (fun ω => τ ≤ |f ω - P.expect f|) * Real.exp (r * τ) ≤ 2 * Real.exp (2 * m * r ^ 2) := by
    refine tt.trans ?_
    have a1 := m1.trans (ex r rfl)
    have a2 := m2.trans (ex (-r) (by ring))
    linarith
  rw [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_of_eq ?_)) (by norm_num))
  rw [hr]; field_simp; ring

end Sel

open Classical in
/-- **Nearly balanced matchings.** In every side of every block, a matching covers almost the expected number of points. -/
theorem nearBal {β : V → ℕ} {k : ℕ} (hβ : ∀ x, β x < k) {sd : V → Bool} {F : V → V} (hF : Involutive F) (bF : ∀ x, sd x ≠ sd (F x))
    {U Z : SimpleGraph V} (hU : ∀ x y, U.Adj x y → sd x ≠ sd y) {b D n₁ : ℕ} (hZ : DegLE b Z) (hD : 0 < D) (hUD : ∀ x, dg U x ≤ D)
    (hn : ∀ B s, (univ.filter fun x => β x = B ∧ sd x = s).card ≤ n₁) (hn0 : 0 < n₁) {τ : ℝ} (hτ : 0 < τ)
    (hnum : 2 * Real.exp (-(τ ^ 2 / (8 * (n₁ * (D + 1) : ℕ)))) ≤ 1 / ((n₁ * (D + 1) * (2 * (D + 1)) : ℕ) + 1 : ℝ) ^ 2) :
    ∃ f J, Part (bip sd) F f J ∧ (∀ z, J z ≠ z → U.Adj z (J z) ∧ ¬ Z.Adj z (J z)) ∧
      ∀ B < k, ∀ s, |(2 * D : ℝ) ^ 2 * (univ.filter fun x => (β x = B ∧ sd x = s) ∧ J x ≠ x).card -
        (∑ x ∈ univ.filter (fun x => β x = B ∧ sd x = s), dg U x : ℕ)| ≤ (2 * D : ℝ) ^ 2 * τ + (b + 1) * n₁ := by
  haveI : NeZero D := ⟨hD.ne'⟩
  -- remove the forbidden edges and the edges of the request
  obtain ⟨U', hUi⟩ : ∃ U' : SimpleGraph V, ∀ x y, U'.Adj x y ↔ U.Adj x y ∧ ¬ Z.Adj x y ∧ y ≠ F x :=
    ⟨{ Adj := fun x y => U.Adj x y ∧ ¬ Z.Adj x y ∧ y ≠ F x
       symm := ⟨fun x y h => ⟨h.1.symm, fun h' => h.2.1 h'.symm, fun e => h.2.2 (by rw [e, hF])⟩⟩
       loopless := ⟨fun x h => h.1.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have hU' : ∀ x y, U'.Adj x y → U.Adj x y := fun x y h => ((hUi x y).1 h).1
  have hUD' : ∀ x, dg U' x ≤ D := fun x => (dg_mono hU' x).trans (hUD x)
  have low : ∀ x, dg U x ≤ dg U' x + (b + 1) := fun x => by
    have hs : (univ.filter fun y => U.Adj x y) ⊆ (univ.filter fun y => U'.Adj x y) ∪ ((univ.filter fun y => Z.Adj x y) ∪ {F x}) := fun y hy => by
      have h := (mem_filter.1 hy).2
      by_cases h1 : Z.Adj x y
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩))
      by_cases h2 : y = F x
      · exact mem_union_right _ (mem_union_right _ (mem_singleton.2 h2))
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, (hUi x y).2 ⟨h, h1, h2⟩⟩)
    have h1 := (card_le_card hs).trans (card_union_le _ _)
    have h2 := card_union_le (univ.filter fun y => Z.Adj x y) {F x}
    rw [card_singleton] at h2
    have h3 := hZ x
    have e1 : Z.neighborSet x = ((univ.filter fun y => Z.Adj x y : Finset V) : Set V) := by ext; simp
    rw [e1, Set.encard_coe_eq_coe_finsetCard] at h3
    have h4 : (univ.filter fun y => Z.Adj x y).card ≤ b := by exact_mod_cast h3
    unfold dg; omega
  -- labels
  let nb : V → Finset V := fun x => univ.filter fun y => U'.Adj x y
  let lab : V → V → Fin D := fun x y => if h : y ∈ nb x then ⟨(nb x).equivFin ⟨y, h⟩, lt_of_lt_of_le (Fin.is_lt _) (hUD' x)⟩ else 0
  have hl : ∀ x y y', U'.Adj x y → U'.Adj x y' → lab x y = lab x y' → y = y' := fun x y y' h h' e => by
    have m1 : y ∈ nb x := mem_filter.2 ⟨mem_univ _, h⟩
    have m2 : y' ∈ nb x := mem_filter.2 ⟨mem_univ _, h'⟩
    simp only [lab, dif_pos m1, dif_pos m2, Fin.mk.injEq] at e
    have := (nb x).equivFin.injective (Fin.ext e)
    exact congrArg Subtype.val this
  have hs' : ∀ x, sd (F x) ≠ sd x := fun x => (bF x).symm
  set P := choices V D hD with hP
  let Q : Fin k × Bool → Finset V := fun e => univ.filter fun x => β x = e.1.val ∧ sd x = e.2
  let dep : Fin k × Bool → Finset P.ι := fun e => deps sd F U' (Q e)
  let bad : Fin k × Bool → P.Outcome → Prop := fun e ω =>
    τ ≤ |(cntS sd F U' lab (Q e) ω : ℝ) - P.expect fun ω => (cntS sd F U' lab (Q e) ω : ℝ)|
  have dc : ∀ e, (dep e).card ≤ n₁ * (D + 1) := fun e => (deps_card (Q e) hUD').trans (Nat.mul_le_mul_right _ (hn _ _))
  set M := n₁ * (D + 1) * (2 * (D + 1)) with hM
  -- the number of dependent events
  have nbr : ∀ e, (LocalLemma.neighbors P dep e).card ≤ M := fun e => by
    let evs : V → Finset (Fin k × Bool) := fun x => {(⟨β x, hβ x⟩, sd x)}
    let near : V → Finset (Fin k × Bool) := fun i => (evs i ∪ (nb i).biUnion evs) ∪ (evs (F i) ∪ (nb (F i)).biUnion evs)
    have c0 : ∀ i, (evs i ∪ (nb i).biUnion evs).card ≤ D + 1 := fun i => by
      refine (card_union_le _ _).trans ?_
      have h1 : (evs i).card = 1 := card_singleton _
      have h2 : ((nb i).biUnion evs).card ≤ (nb i).card * 1 := card_biUnion_le_card_mul _ _ _ fun x _ => (card_singleton _).le
      have h3 := hUD' i
      have h4 : (nb i).card ≤ D := h3
      omega
    have c1 : ∀ i, (near i).card ≤ 2 * (D + 1) := fun i => (card_union_le _ _).trans (by have := c0 i; have := c0 (F i); omega)
    have sub : LocalLemma.neighbors P dep e ⊆ (show Finset V from dep e).biUnion near := fun g hg => by
      have hnd := (mem_filter.1 hg).2.2
      obtain ⟨i, hi1, hi2⟩ := not_disjoint_iff.1 hnd
      refine mem_biUnion.2 ⟨i, hi1, ?_⟩
      obtain ⟨w, hw, hwi⟩ := mem_image.1 (show (i : V) ∈ (Q g ∪ (Q g).biUnion fun x => univ.filter fun y => U'.Adj x y).image (cx sd F) from hi2)
      have hev : ∀ x ∈ Q g, g ∈ evs x := fun x hx => by
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
        exact mem_singleton.2 (Prod.ext (Fin.ext h1.symm) h2.symm)
      have hw' : g ∈ evs w ∪ (nb w).biUnion evs := by
        rcases mem_union.1 hw with h | h
        · exact mem_union_left _ (hev w h)
        · obtain ⟨x, hx, hxw⟩ := mem_biUnion.1 h
          exact mem_union_right _ (mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, ((mem_filter.1 hxw).2).symm⟩, hev x hx⟩)
      rcases cx_eq hF hwi with h | h
      · rw [h] at hw'; exact mem_union_left _ hw'
      · rw [h] at hw'; exact mem_union_right _ hw'
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ fun i _ => c1 i).trans ?_)
    exact Nat.mul_le_mul_right _ (dc e)
  have M0 : (0:ℝ) < (M:ℝ) + 1 := by positivity
  set p₀ : ℝ := 1 / ((M:ℝ) + 1) with hp₀
  have p0 : 0 < p₀ := by positivity
  have M1 : 1 ≤ M := by rw [hM]; exact Nat.mul_pos (Nat.mul_pos hn0 (Nat.succ_pos _)) (by omega)
  have p1 : p₀ < 1 := by
    rw [hp₀, div_lt_one M0]; have : (1:ℝ) ≤ M := by exact_mod_cast M1
    linarith
  have ll := LocalLemma.asymmetric P bad dep (fun e ω η h => by
      have h' : cntS sd F U' lab (Q e) ω = cntS sd F U' lab (Q e) η := cntS_dep (Q e) ω η fun i hi => h i hi
      simp only [bad]; rw [h']) (fun _ => p₀) (fun _ => ⟨p0.le, p1⟩) (fun e => by
      have t := cntS_tail (sd := sd) hF hD hl (Q e) (m := ((n₁ * (D + 1) : ℕ) : ℝ)) (by exact_mod_cast Nat.mul_pos hn0 (Nat.succ_pos D))
        (by exact_mod_cast dc e) hτ.le
      refine (t.trans hnum).trans ?_
      rw [prod_const]
      have h1 : (1 - p₀) ^ M ≤ (1 - p₀) ^ (LocalLemma.neighbors P dep e).card := pow_le_pow_of_le_one (by linarith) (by linarith) (nbr e)
      have h2 := one_add_mul_le_pow (show (-2:ℝ) ≤ -p₀ by linarith) M
      have h3 : 1 + (M:ℝ) * -p₀ = p₀ := by rw [hp₀]; field_simp; ring
      rw [h3, ← sub_eq_add_neg] at h2
      have h4 : 1 / ((M:ℝ) + 1) ^ 2 = p₀ * p₀ := by rw [hp₀]; field_simp
      rw [h4]; exact mul_le_mul_of_nonneg_left (h2.trans h1) p0.le) univ
  have pos : 0 < P.prob (fun ω => ∀ e ∈ univ, ¬ bad e ω) := lt_of_lt_of_le (prod_pos fun _ _ => by linarith) ll
  obtain ⟨ω, hω⟩ : ∃ ω : V → Bool × Fin D, ∀ e, ¬ bad e ω := by
    by_contra hc
    push Not at hc
    have : (fun ω : P.Outcome => ∀ e ∈ univ, ¬ bad e ω) = fun _ => False := funext fun ω => propext
      ⟨fun h => by obtain ⟨e, he⟩ := hc ω; exact h e (mem_univ _) he, False.elim⟩
    rw [this, P.prob_false] at pos; exact lt_irrefl _ pos
  -- the matching
  let J : V → V := fun x => if h : ∃ y, Sel sd F U' lab ω x y then h.choose else x
  have J1 : ∀ x y, Sel sd F U' lab ω x y → J x = y := fun x y h => by
    have h' : ∃ y, Sel sd F U' lab ω x y := ⟨y, h⟩
    simp only [J, dif_pos h']; exact h'.choose_spec.uniq hl h
  have J2 : ∀ x, J x ≠ x → Sel sd F U' lab ω x (J x) := fun x h => by
    by_cases h' : ∃ y, Sel sd F U' lab ω x y
    · obtain ⟨y, hy⟩ := h'; rw [J1 x y hy]; exact hy
    · exact absurd (by simp only [J, dif_neg h']) h
  have J3 : ∀ x, (∃ y, Sel sd F U' lab ω x y) ↔ J x ≠ x := fun x =>
    ⟨fun ⟨y, hy⟩ => by rw [J1 x y hy]; exact hy.1.ne', fun h => ⟨_, J2 x h⟩⟩
  have iJ : Involutive J := fun x => by
    by_cases h : J x = x
    · rw [h, h]
    · exact J1 _ _ (J2 x h).symm
  obtain ⟨f, pf, -⟩ := isoPart (isBoard_bip sd) hF bF _ J iJ (fun x hx => hU _ _ (hU' _ _ (J2 x hx).1)) (fun x hx => by
    by_contra h
    have h1 := (J2 x hx).2.1
    have h2 := (J2 _ h).2.1
    rw [cx_flip hF hs', h1] at h2
    exact hs' x (Prod.ext_iff.1 h2).1.symm) rfl
  refine ⟨f, J, pf, fun z hz => ⟨hU' _ _ (J2 z hz).1, ((hUi _ _).1 (J2 z hz).1).2.1⟩, fun B hB s => ?_⟩
  have h1 := not_le.1 (hω (⟨B, hB⟩, s))
  rw [cntS_expect hF hD (fun x y h => ((hUi x y).1 h).2.2) hl] at h1
  set Q₀ := univ.filter fun x => β x = B ∧ sd x = s with hQ₀
  have e1 : cntS sd F U' lab (Q (⟨B, hB⟩, s)) ω = (univ.filter fun x => (β x = B ∧ sd x = s) ∧ J x ≠ x).card := by
    unfold cntS
    rw [filter_filter]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and, J3]
  rw [e1] at h1
  have h2 : (∑ x ∈ Q₀, dg U x : ℕ) ≤ (∑ x ∈ Q₀, dg U' x : ℕ) + (b + 1) * n₁ := by
    refine (sum_le_sum fun x _ => low x).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm Q₀.card]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hn B s)) _
  have h3 : (∑ x ∈ Q₀, dg U' x : ℕ) ≤ (∑ x ∈ Q₀, dg U x : ℕ) := sum_le_sum fun x _ => dg_mono hU' x
  have h2' : ((∑ x ∈ Q₀, dg U x : ℕ) : ℝ) ≤ (∑ x ∈ Q₀, dg U' x : ℕ) + (b + 1) * n₁ := by exact_mod_cast h2
  have h3' : ((∑ x ∈ Q₀, dg U' x : ℕ) : ℝ) ≤ (∑ x ∈ Q₀, dg U x : ℕ) := by exact_mod_cast h3
  have D2 : (0:ℝ) < (2 * D) ^ 2 := by
    have : (0:ℝ) < D := by exact_mod_cast hD
    positivity
  set n := (univ.filter fun x => (β x = B ∧ sd x = s) ∧ J x ≠ x).card
  change |(n:ℝ) - (∑ x ∈ Q₀, dg U' x : ℕ) / (2 * D) ^ 2| < τ at h1
  have h4 : |(2 * D : ℝ) ^ 2 * n - (∑ x ∈ Q₀, dg U' x : ℕ)| ≤ (2 * D) ^ 2 * τ := by
    have : (2 * D : ℝ) ^ 2 * n - (∑ x ∈ Q₀, dg U' x : ℕ) = (2 * D) ^ 2 * (n - (∑ x ∈ Q₀, dg U' x : ℕ) / (2 * D) ^ 2) := by field_simp
    rw [this, abs_mul, abs_of_pos D2]
    exact mul_le_mul_of_nonneg_left h1.le D2.le
  rw [abs_le] at h4 ⊢
  have b0 : (0:ℝ) ≤ (b + 1) * n₁ := by positivity
  constructor <;> linarith [h4.1, h4.2]

end Jackson
