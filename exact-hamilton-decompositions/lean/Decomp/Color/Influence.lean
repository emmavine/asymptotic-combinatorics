module

public import Decomp.Prob.Indicators
public import Decomp.Color.Failures

@[expose] public section

/-!
# Bounded influences of the proposals

`Good`: near the vertices of a set `S`, no colour is proposed more than `M` times at a vertex. Under this event
* the replacement of one variable changes at most `L₁` of the indicators of the vertices of `S` (`changed_le`);
* for each vertex of `S` the expected number of variables whose replacement changes its indicator is at most `L₂` (`flips_le`).
These are the hypotheses of the moment lemma, and `prob_bad` bounds the exceptional event.
-/

noncomputable section

namespace Decomp.Color

open Finset Function ArcMarginals Decomp.Prob

variable {V E κ Λ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ] {R : ℕ} {q : V × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1}

section Defs

variable (G : OGraph V E)

open Classical in
/-- The ends of the arcs at distance at most `R` from an arc that touches `S`. -/
def near (R : ℕ) (S : Finset V) : Finset V := {w | ∃ x ∈ S, ∃ f g, G.Inc f x ∧ Reach G.Adj R f g ∧ G.Inc g w}

open Classical in
/-- The proposals of the colour `d` at the vertex `w`. -/
def load (X : E × Fin R → κ) (w : V) (d : κ) : Finset (E × Fin R) := {i | G.Inc i.1 w ∧ X i = d}

/-- No colour is proposed more than `M` times at a vertex near `S`. -/
def Good (S : Finset V) (M : ℕ) (X : E × Fin R → κ) : Prop := ∀ w ∈ near G R S, ∀ d, #(load G X w d) ≤ M

/-- The proposals, with one more colour `b` for the arc `e`. -/
def pal1 (X : E × Fin R → κ) (e : E) (b : κ) (f : E) (d : κ) : Prop := (∃ j, X (f, j) = d) ∨ (f = e ∧ b = d)

/-- The proposals. -/
def pal0 (X : E × Fin R → κ) (f : E) (d : κ) : Prop := ∃ j, X (f, j) = d

end Defs

variable {G : OGraph V E} {a M : ℕ} {S : Finset V}

/-! ### The exceptional event -/

lemma prob_const (Q : Finset (E × Fin R)) (d : κ) :
    (space R E q q0 q1).prob (fun ω => ∀ i ∈ Q, props ω i = d) ≤ (Fintype.card κ : ℝ)⁻¹ ^ #Q := by
  induction Q using Finset.induction_on with
  | empty => simpa using prob_le_one (space R E q q0 q1) _
  | insert i Q hi ih =>
    rw [card_insert_of_notMem hi, pow_succ, mul_comm]
    refine (FinProd.prob_mono _ fun ω h => ⟨h i (mem_insert_self _ _), fun j hj => h j (mem_insert_of_mem hj)⟩).trans
      ((hit_props i (fun _ => d) (fun _ _ => rfl) (fun ω => ∀ j ∈ Q, props ω j = d) fun ω z => ?_).trans
        (mul_le_mul_of_nonneg_left ih (by positivity)))
    exact forall₂_congr fun j hj => by rw [props_update (by rintro rfl; exact hi hj)]

lemma card_near (hG : G.DegLE a) (S : Finset V) : #(near G R S) ≤ #S * (2 * a * ((4 * a + 1) ^ R * 2)) := by
  classical
  have h1 : near G R S ⊆ S.biUnion fun x => ({f | G.Inc f x} : Finset E).biUnion fun f =>
      ({g | Reach G.Adj R f g} : Finset E).biUnion fun g => {G.tail g, G.head g} := fun w hw => by
    obtain ⟨x, hx, f, g, h1, h2, h3⟩ := (mem_filter.mp hw).2
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨x, hx, f, h1, g, h2, h3.imp Eq.symm Eq.symm⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun x _ => ?_).trans_eq (smul_eq_mul _ _)))
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ ((4 * a + 1) ^ R * 2) fun f _ => ?_).trans ?_)
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun g _ => card_le_two).trans ?_)
    exact Nat.mul_le_mul_right _ (card_reach hG f R)
  · exact Nat.mul_le_mul_right _ (card_inc hG x)

/-- **The exceptional event.** -/
theorem prob_bad (hG : G.DegLE a) (S : Finset V) (M : ℕ) :
    (space R E q q0 q1).prob (fun ω => ¬ Good G S M (props ω)) ≤
      #(near G R S) * Fintype.card κ * (2 * a * R * (Fintype.card κ : ℝ)⁻¹) ^ (M + 1) := by
  classical
  have h1 : (space R E q q0 q1).prob (fun ω => ¬ Good G S M (props ω)) ≤ (space R E q q0 q1).prob
      (fun ω => ∃ z ∈ near G R S ×ˢ (univ : Finset κ),
        ∃ Q ∈ (({f | G.Inc f z.1} : Finset E) ×ˢ (univ : Finset (Fin R))).powersetCard (M + 1), ∀ i ∈ Q, props ω i = z.2) := by
    refine FinProd.prob_mono _ fun ω h => ?_
    unfold Good at h
    push Not at h
    obtain ⟨w, hw, d, h⟩ := h
    obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
    refine ⟨(w, d), by simp [hw], Q, mem_powersetCard.mpr ⟨fun i hi => ?_, hQc⟩, fun i hi => ?_⟩
    · have := (mem_filter.mp (hQ hi)).2.1; simpa using this
    · exact (mem_filter.mp (hQ hi)).2.2
  refine h1.trans ((ProbTools.prob_exists_le _ _ _).trans
    ((sum_le_card_nsmul _ _ ((2 * a * R * (Fintype.card κ : ℝ)⁻¹) ^ (M + 1)) fun z _ => ?_).trans_eq ?_))
  · refine (ProbTools.prob_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ ((Fintype.card κ : ℝ)⁻¹ ^ (M + 1)) fun Q hQ => ?_).trans ?_)
    · have h2 := prob_const (q0 := q0) (q1 := q1) Q z.2
      rwa [(mem_powersetCard.mp hQ).2] at h2
    · rw [nsmul_eq_mul, card_powersetCard, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h2 : #(({f | G.Inc f z.1} : Finset E) ×ˢ (univ : Finset (Fin R))) ≤ 2 * a * R := by
        rw [card_product, card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ (card_inc hG z.1)
      exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h2 _)
  · rw [nsmul_eq_mul, card_product, card_univ]; push_cast; ring

/-! ### Degrees in the conflict graph -/

/-- The bound for the degrees in the conflict graph. -/
def confDeg (R M : ℕ) : ℕ := 2 * ((R + 1) * (M + 1))

open Classical in
/-- The arcs in conflict with `e` whose ends are near `S`. -/
lemma card_conf {X : E × Fin R → κ} (h : Good G S M X) (e₀ : E) (b : κ) (e : E) :
    #{g | Conf G (pal1 X e₀ b) e g ∧ ∀ w, G.Inc g w → w ∈ near G R S} ≤ confDeg R M := by
  let Y : V → κ → Finset E := fun w d => if w ∈ near G R S then insert e₀ ((load G X w d).image Prod.fst) else ∅
  have hY (w : V) (d : κ) : #(Y w d) ≤ M + 1 := by
    simp only [Y]
    split_ifs with hw
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (h w hw d)))
    · simp
  have h1 : ({g | Conf G (pal1 X e₀ b) e g ∧ ∀ w, G.Inc g w → w ∈ near G R S} : Finset E) ⊆
      ({G.tail e, G.head e} : Finset V).biUnion fun w => (insert b (univ.image fun j => X (e, j))).biUnion fun d => Y w d := by
    intro g hg
    obtain ⟨⟨⟨_, w, hw1, hw2⟩, d, hd1, hd2⟩, hn⟩ := (mem_filter.mp hg).2
    simp only [mem_biUnion]
    refine ⟨w, by simpa using hw1.imp Eq.symm Eq.symm, d, ?_, ?_⟩
    · rcases hd1 with ⟨j, hj⟩ | ⟨_, hd⟩
      · exact mem_insert_of_mem (mem_image.mpr ⟨j, mem_univ _, hj⟩)
      · exact mem_insert.mpr (Or.inl hd.symm)
    · simp only [Y, if_pos (hn w hw2)]
      rcases hd2 with ⟨j, hj⟩ | ⟨hg, _⟩
      · exact mem_insert_of_mem (mem_image.mpr ⟨(g, j), mem_filter.mpr ⟨mem_univ _, hw2, hj⟩, rfl⟩)
      · exact mem_insert.mpr (Or.inl hg)
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ ((R + 1) * (M + 1)) fun w _ => ?_).trans ?_))
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (M + 1) fun d _ => hY w d).trans ?_)
    refine Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans_eq ?_)))
    rw [card_univ, Fintype.card_fin]
  · exact Nat.mul_le_mul_right _ card_le_two

lemma near_of_reach {W : E → κ → Prop} {j : ℕ} (hj : j ≤ R) {f g : E} {x : V} (hx : x ∈ S) (hf : G.Inc f x)
    (h : Reach (Conf G W) j f g) : ∀ w, G.Inc g w → w ∈ near G R S := fun w hw => by
  classical
  exact mem_filter.mpr ⟨mem_univ _, x, hx, f, g, hf, (h.imp fun _ _ h => h.1).mono hj, hw⟩

open Classical in
/-- The arcs at the vertices of `S` which are reached from `e`. -/
lemma card_touch {X : E × Fin R → κ} (h : Good G S M X) (e₀ : E) (b : κ) {j : ℕ} (hj : j ≤ R) (e : E) :
    #{f | Reach (Conf G (pal1 X e₀ b)) j e f ∧ ∃ x ∈ S, G.Inc f x} ≤ (1 + confDeg R M) ^ j := by
  induction j generalizing e with
  | zero =>
    refine card_le_one.mpr fun f hf g hg => ?_
    exact (Eq.symm (mem_filter.mp hf).2.1).trans (mem_filter.mp hg).2.1
  | succ j ih =>
    have h1 : ({f | Reach (Conf G (pal1 X e₀ b)) (j + 1) e f ∧ ∃ x ∈ S, G.Inc f x} : Finset E) ⊆
        insert e (({g | Conf G (pal1 X e₀ b) e g ∧ ∀ w, G.Inc g w → w ∈ near G R S} : Finset E).biUnion fun g =>
          ({f | Reach (Conf G (pal1 X e₀ b)) j g f ∧ ∃ x ∈ S, G.Inc f x} : Finset E)) := by
      intro f hf
      obtain ⟨hf, x, hx, hfx⟩ := (mem_filter.mp hf).2
      rcases hf.cases_head with rfl | ⟨g, hg, hr⟩
      · exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, hg, ?_⟩,
          mem_filter.mpr ⟨mem_univ _, hr, x, hx, hfx⟩⟩)
        exact near_of_reach (by omega) hx hfx (hr.symm Conf.symm)
    refine (card_le_card h1).trans ((card_insert_le _ _).trans ?_)
    have h2 := card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun g (_ : g ∈
      ({g | Conf G (pal1 X e₀ b) e g ∧ ∀ w, G.Inc g w → w ∈ near G R S} : Finset E)) => ih (by omega) g).trans
        (Nat.mul_le_mul_right _ (card_conf h e₀ b e)))
    have h3 : 1 ≤ (1 + confDeg R M) ^ j := Nat.one_le_pow _ _ (by omega)
    calc _ ≤ confDeg R M * (1 + confDeg R M) ^ j + (1 + confDeg R M) ^ j := Nat.add_le_add h2 h3
      _ = _ := by rw [pow_succ]; ring

/-! ### The change of one variable -/

/-- The replacement of a proposal of `e` by `b` changes the activity of `x` only along the conflict graph. -/
lemma active_change {φ : V → State → Λ → Prop} {x : V} {c : κ} {ω : (space R E q q0 q1).Outcome} {e : E} {i : Fin R} {b : κ}
    (h : ¬ (Active G c φ x ω ↔ Active G c φ x (update ω (.inl (e, i)) b))) :
    ∃ f, G.Inc f x ∧ pal1 (props ω) e b f c ∧ Reach (Conf G (pal1 (props ω) e b)) R e f := by
  have hne {f : E} (hf : f ≠ e) (j : Fin R) :
      props (update ω (.inl (e, i)) b : (space R E q q0 q1).Outcome) (f, j) = props ω (f, j) :=
    props_update (fun h => hf (congrArg Prod.fst h)) _
  refine state_reach (X' := props (update ω (.inl (e, i)) b : (space R E q q0 q1).Outcome)) (fun f j => Or.inl ⟨j, rfl⟩)
    (fun f j => ?_) (fun f hf j => (hne hf j).symm) fun hs => h ?_
  · by_cases hf : (f, j) = (e, i)
    · refine Or.inr ⟨congrArg Prod.fst hf, ?_⟩
      rw [hf]; exact (update_self (.inl (e, i)) (b : (space R E q q0 q1).Ω (.inl (e, i))) ω).symm
    · exact Or.inl ⟨j, (props_update hf _).symm⟩
  · unfold Active
    have h1 : label (update ω (.inl (e, i)) b : (space R E q q0 q1).Outcome) (x, c) = label ω (x, c) :=
      update_of_ne (by simp : (Sum.inr (x, c) : (E × Fin R) ⊕ (V × κ)) ≠ .inl (e, i)) _ _
    rw [hs, h1]

/-- The replacement of a label changes the activity of one vertex only. -/
lemma active_label {φ : V → State → Λ → Prop} {x : V} {c : κ} {ω : (space R E q q0 q1).Outcome} {l : V × κ} {b : Λ}
    (h : ¬ (Active G c φ x ω ↔ Active G c φ x (update ω (.inr l) b))) : l = (x, c) := by
  by_contra hl
  refine h ?_
  have h1 : props (update ω (.inr l) b : (space R E q q0 q1).Outcome) = props ω :=
    funext fun i => update_of_ne (by simp : (Sum.inl i : (E × Fin R) ⊕ (V × κ)) ≠ .inr l) _ _
  have h2 : label (update ω (.inr l) b : (space R E q q0 q1).Outcome) (x, c) = label ω (x, c) :=
    update_of_ne (fun h => hl (Sum.inr.inj h).symm : (Sum.inr (x, c) : (E × Fin R) ⊕ (V × κ)) ≠ .inr l) _ _
  unfold Active
  rw [h1, h2]

/-- The first bound: the number of indicators which change. -/
def bound₁ (R M : ℕ) : ℕ := 2 * (1 + confDeg R M) ^ R

open Classical in
/-- **Condition (i).** -/
theorem changed_le (c : κ) (φ : V → State → Λ → Prop) {ω : (space R E q q0 q1).Outcome} (h : Good G S M (props ω))
    (v : (space R E q q0 q1).ι) (b : (space R E q q0 q1).Ω v) :
    #{x ∈ S | ¬ (Active G c φ x ω ↔ Active G c φ x (update ω v b))} ≤ bound₁ R M := by
  have h3 : 1 ≤ (1 + confDeg R M) ^ R := Nat.one_le_pow _ _ (by omega)
  rcases v with ⟨e, i⟩ | l
  · have h1 : ({x ∈ S | ¬ (Active G c φ x ω ↔ Active G c φ x (update ω (.inl (e, i)) b))} : Finset V) ⊆
        ({f | Reach (Conf G (pal1 (props ω) e b)) R e f ∧ ∃ x ∈ S, G.Inc f x} : Finset E).biUnion fun f => {G.tail f, G.head f} := by
      intro x hx
      obtain ⟨hx, hc⟩ := mem_filter.mp hx
      obtain ⟨f, hf, _, hr⟩ := active_change hc
      exact mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hr, x, hx, hf⟩, by simpa using hf.imp Eq.symm Eq.symm⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun f _ => card_le_two).trans ?_))
    rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left 2 (card_touch h e b le_rfl e)
  · have h1 : ({x ∈ S | ¬ (Active G c φ x ω ↔ Active G c φ x (update ω (.inr l) b))} : Finset V) ⊆ {l.1} := by
      intro x hx
      have := active_label (mem_filter.mp hx).2
      rw [this]; exact mem_singleton_self _
    refine (card_le_card h1).trans ?_
    rw [card_singleton, bound₁]; omega

/-! ### The variables that influence one vertex -/

open Classical in
/-- The arcs which are reached from the arcs at `x` with the proposal `c`. -/
def source (G : OGraph V E) (X : E × Fin R → κ) (c : κ) (x : V) (j : ℕ) : Finset E :=
  {g | ∃ f, G.Inc f x ∧ pal0 X f c ∧ Reach (Conf G (pal0 X)) j f g}

lemma source_mono {X : E × Fin R → κ} {c : κ} {x : V} {i j : ℕ} (hij : i ≤ j) : source G X c x i ⊆ source G X c x j := by
  classical
  intro g hg
  obtain ⟨f, h1, h2, h3⟩ := (mem_filter.mp hg).2
  exact mem_filter.mpr ⟨mem_univ _, f, h1, h2, h3.mono hij⟩

lemma card_source {X : E × Fin R → κ} (h : Good G S M X) (c : κ) {x : V} (hx : x ∈ S) {j : ℕ} (hj : j ≤ R) :
    #(source G X c x j) ≤ M * (1 + confDeg R M) ^ j := by
  classical
  induction j with
  | zero =>
    rw [pow_zero, mul_one]
    by_cases hw : x ∈ near G R S
    · refine le_trans (card_le_card (t := (load G X x c).image Prod.fst) fun g hg => ?_) (card_image_le.trans (h x hw c))
      obtain ⟨f, h1, ⟨k, hk⟩, h3⟩ := (mem_filter.mp hg).2
      cases h3
      exact mem_image.mpr ⟨(g, k), mem_filter.mpr ⟨mem_univ _, h1, hk⟩, rfl⟩
    · have h1 : source G X c x 0 = ∅ := by
        refine eq_empty_of_forall_notMem fun g hg => hw ?_
        obtain ⟨f, h1, _, h3⟩ := (mem_filter.mp hg).2
        exact near_of_reach (W := pal0 X) (Nat.zero_le R) hx h1 (Reach.refl 0 f) x h1
      rw [h1, card_empty]; exact Nat.zero_le _
  | succ j ih =>
    have h1 : source G X c x (j + 1) ⊆ (source G X c x j).biUnion fun k =>
        insert k ({g | Conf G (pal1 X k (X (k, ⟨0, by omega⟩))) k g ∧ ∀ w, G.Inc g w → w ∈ near G R S} : Finset E) := by
      intro g hg
      obtain ⟨f, h1, h2, h3⟩ := (mem_filter.mp hg).2
      rcases h3 with h3 | ⟨k, h3, h4⟩
      · exact mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, f, h1, h2, h3⟩, mem_insert_self _ _⟩
      · refine mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, f, h1, h2, h3⟩, mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)⟩
        · exact ⟨h4.1, h4.2.imp fun d hd => ⟨Or.inl hd.1, Or.inl hd.2⟩⟩
        · exact near_of_reach hj hx h1 (h3.tail h4)
    refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (1 + confDeg R M) fun k _ => ?_).trans ?_))
    · refine (card_insert_le _ _).trans ?_
      have := card_conf h k (X (k, ⟨0, by omega⟩)) k
      omega
    · rw [smul_eq_mul, pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ (ih (by omega))

/-- If a new proposal `b` of an arc `e` outside of the source changes `x`, then `b = c` and `e` is at `x`, or `b` is a proposal of
an adjacent arc of the source. -/
lemma new_proposal {X : E × Fin R → κ} {c : κ} {x : V} {e f : E} {b : κ} (he : e ∉ source G X c x R) (hf : G.Inc f x)
    (hc : pal1 X e b f c) (hr : Reach (Conf G (pal1 X e b)) R e f) :
    (G.Inc e x ∧ b = c) ∨ ∃ h ∈ source G X c x R, G.Adj e h ∧ pal0 X h b := by
  classical
  by_contra hn
  push Not at hn
  have key : ∀ j ≤ R, ∀ g, Reach (Conf G (pal1 X e b)) j f g → g ∈ source G X c x j := by
    intro j
    induction j with
    | zero =>
      intro _ g hg
      cases hg
      rcases hc with hc | ⟨rfl, hc⟩
      · exact mem_filter.mpr ⟨mem_univ _, f, hf, hc, Reach.refl _ _⟩
      · exact absurd hc (hn.1 hf)
    | succ j ih =>
      intro hj g hg
      rcases hg with hg | ⟨k, hk, hkg⟩
      · exact source_mono (Nat.le_succ j) (ih (by omega) g hg)
      · have h1 := ih (by omega) k hk
        have h1' := source_mono (G := G) (X := X) (c := c) (x := x) (show j ≤ R by omega) h1
        obtain ⟨f', h2, h3, h4⟩ := (mem_filter.mp h1).2
        obtain ⟨hadj, d, hd1, hd2⟩ := hkg
        have hke : k ≠ e := by rintro rfl; exact he h1'
        have hd3 : pal0 X k d := hd1.resolve_right fun h => hke h.1
        rcases hd2 with hd2 | ⟨rfl, rfl⟩
        · exact mem_filter.mpr ⟨mem_univ _, f', h2, h3, h4.tail ⟨hadj, d, hd3, hd2⟩⟩
        · exact absurd hd3 (hn.2 k h1' hadj.symm)
  exact he (key R le_rfl e (hr.symm Conf.symm))

/-- The second bound: the expected number of variables that change one indicator. -/
def bound₂ (R M : ℕ) : ℕ := (R + 4 * R ^ 2) * (M * (1 + confDeg R M) ^ R) + 2 * R + 1

/-- **Condition (ii).** -/
theorem flips_le (hG : G.DegLE a) (hp : a ≤ Fintype.card κ) (c : κ) (φ : V → State → Λ → Prop) {ω : (space R E q q0 q1).Outcome}
    (h : Good G S M (props ω)) {x : V} (hx : x ∈ S) : flips (Active G c φ x) ω ≤ bound₂ R M := by
  classical
  have hp0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hap : (a : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hp0]; exact_mod_cast hp
  set u : ℝ := (Fintype.card κ : ℝ)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  set A := source G (props ω) c x R with hA
  have hcA : (#A : ℝ) ≤ M * (1 + confDeg R M) ^ R := by exact_mod_cast card_source h c hx le_rfl
  unfold flips
  change ∑ v : (E × Fin R) ⊕ (V × κ), _ ≤ _
  rw [Fintype.sum_sum_type]
  -- the labels
  have h2 : ∑ l : V × κ, ∑ b : (space R E q q0 q1).Ω (.inr l),
      (if ¬ (Active G c φ x ω ↔ Active G c φ x (update ω (.inr l) b)) then (space R E q q0 q1).p (.inr l) b else 0) ≤ 1 := by
    have h3 : ∀ l : V × κ, ∑ b : (space R E q q0 q1).Ω (.inr l),
        (if ¬ (Active G c φ x ω ↔ Active G c φ x (update ω (.inr l) b)) then (space R E q q0 q1).p (.inr l) b else 0) ≤
          if l = (x, c) then 1 else 0 := fun l => by
      split_ifs with hl
      · refine le_trans (sum_le_sum (g := fun b => (space R E q q0 q1).p (.inr l) b) fun b _ => ?_) ((space R E q q0 q1).p_sum (.inr l)).le
        split_ifs
        · exact (space R E q q0 q1).p_nonneg _ b
        · exact le_rfl
      · refine le_of_eq (sum_eq_zero fun b _ => if_neg (not_not.mpr ?_))
        by_contra h4; exact hl (active_label h4)
    refine (sum_le_sum fun l _ => h3 l).trans_eq ?_
    simp
  -- the proposals
  have h1 : ∑ v : E × Fin R, ∑ b : (space R E q q0 q1).Ω (.inl v),
      (if ¬ (Active G c φ x ω ↔ Active G c φ x (update ω (.inl v) b)) then (space R E q q0 q1).p (.inl v) b else 0) ≤
        ∑ v : E × Fin R, ((if v.1 ∈ A then 1 else 0) + (if G.Inc v.1 x then u else 0) +
          ∑ g ∈ A, if G.Adj v.1 g then R * u else 0) := by
    refine sum_le_sum fun v _ => ?_
    obtain ⟨e, i⟩ := v
    change ∑ b : κ, (if ¬ (Active G c φ x ω ↔ Active G c φ x (update ω (.inl (e, i)) b)) then u else 0) ≤ _
    by_cases he : e ∈ A
    · have h3 : ∑ b : κ, (if ¬ (Active G c φ x ω ↔ Active G c φ x (update ω (.inl (e, i)) b)) then u else 0) ≤ ∑ _b : κ, u :=
        sum_le_sum fun b _ => by split_ifs; exacts [hu0, le_rfl]
      have h4 : ∑ _b : κ, u = 1 := by rw [sum_const, card_univ, nsmul_eq_mul, hu, mul_inv_cancel₀ hp0.ne']
      rw [if_pos he, add_assoc]
      refine (h3.trans_eq h4).trans (le_add_of_nonneg_right (add_nonneg ?_ (sum_nonneg fun g _ => ?_)))
      · split_ifs <;> positivity
      · split_ifs <;> positivity
    · rw [if_neg he, zero_add]
      have h3 : ∀ b : κ, (if ¬ (Active G c φ x ω ↔ Active G c φ x (update ω (.inl (e, i)) b)) then u else 0) ≤
          (if G.Inc e x then (if b = c then u else 0) else 0) +
            ∑ g ∈ A, if G.Adj e g then (∑ j : Fin R, if props ω (g, j) = b then u else 0) else 0 := by
        intro b
        have hpos1 : 0 ≤ (if G.Inc e x then (if b = c then u else 0) else 0) := by split_ifs <;> positivity
        have hpos3 (g : E) : 0 ≤ ∑ j : Fin R, (if props ω (g, j) = b then u else 0) :=
          sum_nonneg fun j _ => by split_ifs <;> positivity
        have hpos2 : ∀ g ∈ A, 0 ≤ (if G.Adj e g then (∑ j : Fin R, if props ω (g, j) = b then u else 0) else 0) := fun g _ => by
          split_ifs; exacts [hpos3 g, le_rfl]
        by_cases hc : Active G c φ x ω ↔ Active G c φ x (update ω (.inl (e, i)) b)
        · rw [if_neg (not_not.mpr hc)]; exact add_nonneg hpos1 (sum_nonneg hpos2)
        · rw [if_pos hc]
          obtain ⟨f, hf, hfc, hr⟩ := active_change hc
          rcases new_proposal he hf hfc hr with ⟨h4, h5⟩ | ⟨g, hg, h4, j, h5⟩
          · rw [if_pos h4, if_pos h5]; exact le_add_of_nonneg_right (sum_nonneg hpos2)
          · refine le_add_of_nonneg_of_le hpos1 (le_trans ?_ (single_le_sum hpos2 hg))
            rw [if_pos h4]
            refine le_trans (le_of_eq (if_pos h5).symm)
              (single_le_sum (f := fun j : Fin R => if props ω (g, j) = b then u else 0) (fun j _ => ?_) (mem_univ j))
            split_ifs <;> positivity
      refine (sum_le_sum fun b _ => h3 b).trans ?_
      rw [sum_add_distrib, sum_comm]
      refine add_le_add ?_ (sum_le_sum fun g _ => ?_)
      · split_ifs
        · simp
        · simp
      · split_ifs
        · rw [sum_comm]; simp
        · simp
  refine (add_le_add h1 h2).trans ?_
  have e0 (g : E → ℝ) : ∑ v : E × Fin R, g v.1 = R * ∑ e, g e := by
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun e _ => by simp
  rw [e0 fun e => (if e ∈ A then 1 else 0) + (if G.Inc e x then u else 0) + ∑ g ∈ A, if G.Adj e g then R * u else 0,
    sum_add_distrib, sum_add_distrib]
  have e1 : ∑ e : E, (if e ∈ A then (1 : ℝ) else 0) = #A := by simp
  have e2 : ∑ e : E, (if G.Inc e x then u else 0) ≤ 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h3 : (#{e | G.Inc e x} : ℝ) ≤ 2 * a := by exact_mod_cast card_inc hG x
    calc _ ≤ 2 * a * u := mul_le_mul_of_nonneg_right h3 hu0
      _ = 2 * (a * u) := by ring
      _ ≤ 2 := by linarith
  have e3 : ∑ e : E, ∑ g ∈ A, (if G.Adj e g then (R : ℝ) * u else 0) ≤ 4 * R * #A := by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (4 * R : ℝ) fun g _ => ?_).trans_eq (by rw [nsmul_eq_mul]; ring)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h3 : (#{e | G.Adj e g} : ℝ) ≤ 4 * a := by exact_mod_cast card_adj hG g
    calc _ ≤ 4 * a * (R * u) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 4 * R * (a * u) := by ring
      _ ≤ 4 * R := mul_le_of_le_one_right (by positivity) hap
  rw [e1]
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h5 : (R : ℝ) * (#A + ∑ e : E, (if G.Inc e x then u else 0) + ∑ e : E, ∑ g ∈ A, (if G.Adj e g then (R : ℝ) * u else 0)) ≤
      R * (#A + 2 + 4 * R * #A) := mul_le_mul_of_nonneg_left (by linarith) hR
  have h6 : (R + 4 * R ^ 2 : ℝ) * #A ≤ (R + 4 * R ^ 2) * (M * (1 + confDeg R M) ^ R) := mul_le_mul_of_nonneg_left hcA (by positivity)
  unfold bound₂
  push_cast
  linarith

/-! ### Reading, and the deviation -/

open Classical in
/-- The variables that the activity of `x` depends on. -/
def reading (G : OGraph V E) (R : ℕ) (c : κ) (x : V) : Finset ((E × Fin R) ⊕ (V × κ)) :=
  insert (.inr (x, c)) ((({e | G.Inc e x} : Finset E).biUnion fun e => ({f | Reach G.Adj R e f} : Finset E) ×ˢ (univ : Finset (Fin R))).image .inl)

lemma active_reads (c : κ) (φ : V → State → Λ → Prop) (x : V) :
    (space R E q q0 q1).DependsOn (Active G c φ x) ↑(reading G R c x) := by
  classical
  intro ω η h
  have h1 : label ω (x, c) = label η (x, c) := h (.inr (x, c)) (mem_coe.mpr (mem_insert_self _ _))
  have h2 : ∀ e, G.Inc e x → colour G (props ω) e = colour G (props η) e := fun e he =>
    run_congr R e fun f hf j => h (.inl (f, j)) (mem_coe.mpr (mem_insert_of_mem (mem_image_of_mem _
      (mem_biUnion.mpr ⟨e, by simpa using he, by simpa using hf⟩))))
  have h3 : state G (colour G (props ω)) c x = state G (colour G (props η)) c x := by
    by_contra h3
    obtain ⟨f, hf, h4, _⟩ := state_change h3
    exact h4 (h2 f hf)
  unfold Active
  rw [h1, h3]

lemma card_reading (hG : G.DegLE a) (c : κ) (x : V) : #(reading G R c x) ≤ 2 * a * ((4 * a + 1) ^ R * R) + 1 := by
  classical
  refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ ((4 * a + 1) ^ R * R) fun e _ => ?_).trans (Nat.mul_le_mul_right _ (card_inc hG x))))))
  rw [card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (card_reach hG e R)

/-- **(L8)**, with explicit constants. -/
theorem deviation (hG : G.DegLE a) (hp : a ≤ Fintype.card κ) (c : κ) (φ : V → State → Λ → Prop) (S : Finset V) (w : V → ℝ) (M k : ℕ)
    {σ δ s : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hw : ∑ x ∈ S, w x ^ 2 ≤ σ) (hs : (2 * a * ((4 * a + 1) ^ R * R) + 1 : ℕ) ≤ s)
    (hbad : (space R E q q0 q1).prob (fun ω => ¬ Good G S M (props ω)) * max 1 (#S * s) ^ 2 ^ k ≤ 1) :
    (space R E q q0 q1).prob (fun ω => δ < |wsum S w (Active G c φ) ω - (space R E q q0 q1).expect (wsum S w (Active G c φ))|) ≤
      (8 * (2 ^ k) ^ 2 * (bound₁ R M * bound₂ R M * σ) / δ ^ 2) ^ 2 ^ k := by
  classical
  refine tail_of_moment _ hδ k (moment_indicators S w (Active G c φ) (fun ω => Good G S M (props ω)) k
    (fun ω h v b => ?_) (fun ω h x hx => flips_le hG hp c φ h hx) (fun ω x _ => (flips_le_card (active_reads c φ x) ω).trans ?_)
    ?_ ?_ (le_trans (Nat.cast_nonneg _) hs) hσ hw hbad)
  · exact_mod_cast changed_le c φ h v b
  · exact le_trans (by exact_mod_cast card_reading hG c x) hs
  · have h3 : 1 ≤ (1 + confDeg R M) ^ R := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ bound₁ R M := by unfold bound₁; omega
    exact_mod_cast this
  · have : 1 ≤ bound₂ R M := by unfold bound₂; omega
    exact_mod_cast this

end Decomp.Color
