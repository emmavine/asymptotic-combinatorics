module

public import Decomp.Prob.Space
public import Decomp.Color.Propagation
public import Decomp.Color.Statement

@[expose] public section

/-!
# Symmetry of the colours

The law of the colouring is invariant under the permutations of the colours. Hence all colours of an arc have the same probability;
the law of a state with its label follows, and a second colour is rarely present at the ends of an arc.
-/

noncomputable section

namespace Decomp.Color

open Finset Function ArcMarginals Decomp.Prob

variable {V E κ Λ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ] {R : ℕ} {q : V × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1}

/-- A permutation of the colours is applied to all proposals. -/
def recolour (σ : Equiv.Perm κ) (ω : (space R E q q0 q1).Outcome) : (space R E q q0 q1).Outcome
  | .inl i => σ (ω (.inl i))
  | .inr l => ω (.inr l)

/-- The inverse permutation of the outcomes. -/
def recolourEquiv (σ : Equiv.Perm κ) : (space R E q q0 q1).Outcome ≃ (space R E q q0 q1).Outcome where
  toFun := recolour σ
  invFun := recolour σ.symm
  left_inv ω := by
    funext i
    rcases i with i | l
    · exact σ.symm_apply_apply _
    · rfl
  right_inv ω := by
    funext i
    rcases i with i | l
    · exact σ.apply_symm_apply _
    · rfl

lemma prob_recolour (σ : Equiv.Perm κ) (A : (space R E q q0 q1).Outcome → Prop) :
    (space R E q q0 q1).prob (fun ω => A (recolour σ ω)) = (space R E q q0 q1).prob A := by
  classical
  rw [FinProd.prob_eq, FinProd.prob_eq]
  refine Eq.trans (sum_congr rfl fun ω _ => ?_)
    (Equiv.sum_comp (recolourEquiv σ) fun ω => if A ω then (space R E q q0 q1).weight ω else 0)
  have h : (space R E q q0 q1).weight (recolourEquiv σ ω) = (space R E q q0 q1).weight ω := by
    refine prod_congr rfl fun i _ => ?_
    rcases i with i | l <;> rfl
  rw [h]; rfl

lemma run_map (G : OGraph V E) (σ : Equiv.Perm κ) (X : E × Fin R → κ) (i : ℕ) (e : E) :
    run G (fun j => σ (X j)) i e = (run G X i e).map σ := by
  classical
  induction i generalizing e with
  | zero => rfl
  | succ i ih =>
    by_cases hi : i < R
    · rw [run_succ _ hi, run_succ _ hi]
      rcases hφ : run G X i e with _ | d
      · rw [step_none hφ, step_none (by rw [ih, hφ]; rfl)]
        have h : (∃ f, G.Adj e f ∧ (run G (fun j => σ (X j)) i f).getD (σ (X (f, ⟨i, hi⟩))) = σ (X (e, ⟨i, hi⟩))) ↔
            ∃ f, G.Adj e f ∧ (run G X i f).getD (X (f, ⟨i, hi⟩)) = X (e, ⟨i, hi⟩) := by
          refine exists_congr fun f => and_congr_right fun _ => ?_
          rw [ih f]
          rcases run G X i f with _ | d
          · exact σ.injective.eq_iff
          · exact σ.injective.eq_iff
        simp only [h]
        split_ifs <;> rfl
      · rw [step_some hφ, step_some (c := σ d) (by rw [ih, hφ]; rfl)]; rfl
    · rw [run_succ' _ hi, run_succ' _ hi]; exact ih e

lemma colour_recolour (G : OGraph V E) (σ : Equiv.Perm κ) (ω : (space R E q q0 q1).Outcome) (e : E) :
    colour G (props (recolour σ ω)) e = (colour G (props ω) e).map σ := run_map G σ (props ω) R e

lemma map_eq_some (σ : Equiv.Perm κ) (o : Option κ) (c : κ) : o.map σ = some c ↔ o = some (σ.symm c) := by
  rcases o with _ | d
  · simp
  · simp [Equiv.eq_symm_apply]

/-- The probability of a finite partition. -/
lemma sum_prob (P : FinProd) {α : Type*} (s : Finset α) (A : α → P.Outcome → Prop) (B : P.Outcome → Prop)
    (h : ∀ ω, ∀ x ∈ s, A x ω → B ω) (hB : ∀ ω, B ω → ∃ x ∈ s, A x ω) (h1 : ∀ ω, ∀ x ∈ s, ∀ y ∈ s, A x ω → A y ω → x = y) :
    ∑ x ∈ s, P.prob (A x) = P.prob B := by
  classical
  simp only [FinProd.prob_eq]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hω : B ω
  · obtain ⟨x, hx, hA⟩ := hB ω hω
    rw [if_pos hω, sum_eq_single_of_mem x hx fun y hy hyx => if_neg fun hA' => hyx (h1 ω y hy x hx hA' hA), if_pos hA]
  · rw [if_neg hω]
    exact sum_eq_zero fun x hx => if_neg fun hA => hω (h ω x hx hA)

variable (G : OGraph V E)

/-- **The probability of a colour.** -/
theorem prob_colour (e : E) (c : κ) : (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c) =
    (1 - (space R E q q0 q1).prob fun ω => colour G (props ω) e = none) / Fintype.card κ := by
  have h1 (d : κ) : (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some d) =
      (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c) := by
    rw [← prob_recolour (Equiv.swap c d)]
    refine prob_congr _ fun ω => ?_
    rw [colour_recolour, map_eq_some, Equiv.symm_swap, Equiv.swap_apply_right]
  have h2 := sum_prob (space R E q q0 q1) (univ : Finset (Option κ)) (fun o ω => colour G (props ω) e = o) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun ω _ => ⟨_, mem_univ _, rfl⟩) fun ω x _ y _ hx hy => hx.symm.trans hy
  have h3 : (space R E q q0 q1).prob (fun _ => True) = 1 := by
    classical
    rw [FinProd.prob_eq]; simpa using (space R E q q0 q1).sum_weight
  rw [Fintype.sum_option, h3, sum_congr rfl fun d _ => h1 d, sum_const, card_univ, nsmul_eq_mul] at h2
  have hp : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eq_div_iff hp]
  linarith

/-- **(L5)**, first form: a second colour at the ends of an arc. -/
theorem prob_second {a : ℕ} (hG : G.DegLE a) (e : E) {c c' : κ} (hc : c ≠ c') : ((Fintype.card κ : ℝ) - 1) *
    (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c ∧ ∃ f, G.Adj e f ∧ colour G (props ω) f = some c') ≤
      4 * a * (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c) := by
  classical
  have h1 : ∀ d ∈ univ.erase c, (space R E q q0 q1).prob
      (fun ω => colour G (props ω) e = some c ∧ ∃ f, G.Adj e f ∧ colour G (props ω) f = some d) =
        (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c ∧ ∃ f, G.Adj e f ∧ colour G (props ω) f = some c') := by
    intro d hd
    rw [← prob_recolour (Equiv.swap c' d)]
    refine prob_congr _ fun ω => ?_
    simp only [colour_recolour, map_eq_some, Equiv.symm_swap, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hc (ne_of_mem_erase hd).symm]
  have h2 : ∑ d ∈ univ.erase c, (space R E q q0 q1).prob
      (fun ω => colour G (props ω) e = some c ∧ ∃ f, G.Adj e f ∧ colour G (props ω) f = some d) ≤
        4 * a * (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c) := by
    simp only [FinProd.prob_eq]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    by_cases hω : colour G (props ω) e = some c
    · simp only [hω, true_and, if_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (FinProd.weight_nonneg _ _)
      have h3 : #{d ∈ univ.erase c | ∃ f, G.Adj e f ∧ colour G (props ω) f = some d} ≤ #{f | G.Adj f e} := by
        refine (card_le_card_of_injOn some (t := ({f | G.Adj f e} : Finset E).image (colour G (props ω))) (fun d hd => ?_)
          (Option.some_injective _).injOn).trans card_image_le
        obtain ⟨_, f, hf, h4⟩ := mem_filter.mp (mem_coe.mp hd)
        exact mem_coe.mpr (mem_image.mpr ⟨f, by simpa using hf.symm, h4⟩)
      exact_mod_cast h3.trans (card_adj hG e)
    · simp [hω]
  rw [sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ c), card_univ, nsmul_eq_mul] at h2
  rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h2

/-! ### The law of a state -/

variable {G}

lemma state_out {X : E × Fin R → κ} {c : κ} {x : V} : state G (colour G X) c x = .out ↔
    ∃ e ∈ ({e | G.tail e = x} : Finset E), colour G X e = some c := by
  classical
  unfold state
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with h1 h2 <;> simp [h1]

lemma state_inn {X : E × Fin R → κ} {c : κ} {x : V} : state G (colour G X) c x = .inn ↔
    ∃ e ∈ ({e | G.head e = x} : Finset E), colour G X e = some c := by
  classical
  unfold state
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with h1 h2
  · refine iff_of_false (by simp) ?_
    rintro ⟨f, hf, hfc⟩
    obtain ⟨e, he, hec⟩ := h1
    refine run_proper X R ⟨?_, x, Or.inl he, Or.inr hf⟩ hec hfc
    rintro rfl; exact G.ne e (he.trans hf.symm)
  · simp [h2]
  · simp [h2]

/-- Two arcs of the same colour have no common vertex. -/
lemma eq_of_colour {X : E × Fin R → κ} {c : κ} {x : V} {e f : E} (he : G.Inc e x) (hf : G.Inc f x) (h1 : colour G X e = some c)
    (h2 : colour G X f = some c) : e = f := by
  by_contra h
  exact run_proper X R ⟨h, x, he, hf⟩ h1 h2

lemma prob_out (c : κ) (x : V) : (space R E q q0 q1).prob (fun ω => state G (colour G (props ω)) c x = .out) =
    ∑ e with G.tail e = x, (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c) :=
  (sum_prob _ _ (fun e ω => colour G (props ω) e = some c) _ (fun ω e he h => state_out.mpr ⟨e, he, h⟩) (fun ω h => state_out.mp h)
    fun ω e he f hf h1 h2 => eq_of_colour (x := x) (Or.inl (by simpa using he)) (Or.inl (by simpa using hf)) h1 h2).symm

lemma prob_inn (c : κ) (x : V) : (space R E q q0 q1).prob (fun ω => state G (colour G (props ω)) c x = .inn) =
    ∑ e with G.head e = x, (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c) :=
  (sum_prob _ _ (fun e ω => colour G (props ω) e = some c) _ (fun ω e he h => state_inn.mpr ⟨e, he, h⟩) (fun ω h => state_inn.mp h)
    fun ω e he f hf h1 h2 => eq_of_colour (x := x) (Or.inr (by simpa using he)) (Or.inr (by simpa using hf)) h1 h2).symm

open Classical in
/-- The label is independent of the state. -/
lemma prob_state_label (c : κ) (φ : Λ → Prop) (x : V) (s : State) :
    (space R E q q0 q1).prob (fun ω => state G (colour G (props ω)) c x = s ∧ φ (label ω (x, c))) =
      (∑ b, if φ b then q (x, c) b else 0) * (space R E q q0 q1).prob (fun ω => state G (colour G (props ω)) c x = s) := by
  rw [FinProd.prob_eq_expect, FinProd.prob_eq_expect]
  have h := ExpectTools.expect_indep (space R E q q0 q1) (.inr (x, c)) (fun b : Λ => if φ b then 1 else 0)
    (fun ω => if state G (colour G (props ω)) c x = s then 1 else 0) fun ω b => by
      have h1 : props (update ω (.inr (x, c)) b) = props ω := by
        funext i; exact update_of_ne (by simp : (Sum.inl i : (E × Fin R) ⊕ (V × κ)) ≠ .inr (x, c)) _ _
      rw [h1]
  have h2 : ∑ b : Λ, (space R E q q0 q1).p (.inr (x, c)) b * (if φ b then 1 else 0) = ∑ b, if φ b then q (x, c) b else 0 :=
    sum_congr rfl fun b _ => by
      change q (x, c) b * _ = _
      split_ifs <;> simp
  refine Eq.trans (FinProd.expect_congr _ fun ω => ?_) (h.trans (congrArg (· * _) h2))
  change _ = (if φ (label ω (x, c)) then (1 : ℝ) else 0) * _
  by_cases h3 : state G (colour G (props ω)) c x = s <;> by_cases h4 : φ (label ω (x, c)) <;> simp [h3, h4]

/-- **(L4)**, with an explicit error. -/
theorem prob_active {a : ℕ} (hG : G.DegLE a) (hp : a ≤ Fintype.card κ) {δ : ℝ}
    (hδ : ∀ e, (space R E q q0 q1).prob (fun ω => colour G (props ω) e = none) ≤ δ) (hδ0 : 0 ≤ δ) (c : κ)
    (φ : V → State → Λ → Prop) (x : V) :
    |(space R E q q0 q1).prob (Active G c φ x) - nominal G q c φ x| ≤ 4 * δ := by
  classical
  have hp0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  set o : ℝ := #{e | G.tail e = x} / Fintype.card κ with ho
  set i : ℝ := #{e | G.head e = x} / Fintype.card κ with hi
  set Q : State → ℝ := fun s => ∑ b, if φ x s b then q (x, c) b else 0 with hQ
  have hQ0 (s : State) : 0 ≤ Q s := sum_nonneg fun b _ => by split_ifs; exacts [q0 _ b, le_rfl]
  have hQ1 (s : State) : Q s ≤ 1 := by
    rw [← q1 (x, c)]
    exact sum_le_sum fun b _ => by split_ifs; exacts [le_rfl, q0 _ b]
  -- the sum over the arcs at one vertex
  have harc (S : Finset E) (hS : #S ≤ a) :
      |∑ e ∈ S, (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c) - #S / Fintype.card κ| ≤ δ := by
    have h1 : ∑ e ∈ S, (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c) - #S / Fintype.card κ =
        -((∑ e ∈ S, (space R E q q0 q1).prob fun ω => colour G (props ω) e = none) / Fintype.card κ) := by
      rw [sum_congr rfl fun e _ => prob_colour G e c, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; ring
    have h2 : 0 ≤ ∑ e ∈ S, (space R E q q0 q1).prob fun ω => colour G (props ω) e = none :=
      sum_nonneg fun e _ => FinProd.prob_nonneg _ _
    rw [h1, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hp0]
    refine (sum_le_card_nsmul _ _ δ fun e _ => hδ e).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS.trans hp) hδ0
  set πo := (space R E q q0 q1).prob (fun ω => state G (colour G (props ω)) c x = .out) with hπo
  set πi := (space R E q q0 q1).prob (fun ω => state G (colour G (props ω)) c x = .inn) with hπi
  set πf := (space R E q q0 q1).prob (fun ω => state G (colour G (props ω)) c x = .free) with hπf
  have e1 : |πo - o| ≤ δ := by rw [hπo, prob_out]; exact harc _ (hG x).1
  have e2 : |πi - i| ≤ δ := by rw [hπi, prob_inn]; exact harc _ (hG x).2
  have hsum (f : State → ℝ) : ∑ s, f s = f .out + f .inn + f .free := by
    change ∑ s ∈ ({.out, .inn, .free} : Finset State), f s = _
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  have e3 : πo + πi + πf = 1 := by
    have h1 := sum_prob (space R E q q0 q1) (univ : Finset State) (fun s ω => state G (colour G (props ω)) c x = s) (fun _ => True)
      (fun _ _ _ _ => trivial) (fun ω _ => ⟨_, mem_univ _, rfl⟩) fun ω s _ t _ hs ht => hs.symm.trans ht
    have h3 : (space R E q q0 q1).prob (fun _ => True) = 1 := by
      rw [FinProd.prob_eq]; simpa using (space R E q q0 q1).sum_weight
    rw [h3, hsum] at h1; exact h1
  have e4 : (space R E q q0 q1).prob (Active G c φ x) = Q .out * πo + Q .inn * πi + Q .free * πf := by
    have h1 := sum_prob (space R E q q0 q1) (univ : Finset State)
      (fun s ω => state G (colour G (props ω)) c x = s ∧ φ x s (label ω (x, c))) (Active G c φ x)
      (fun ω s _ h => by unfold Active; rw [h.1]; exact h.2) (fun ω h => ⟨_, mem_univ _, rfl, h⟩)
      fun ω s _ t _ hs ht => hs.1.symm.trans ht.1
    rw [hsum] at h1
    rw [← h1]
    simp only [prob_state_label (q0 := q0) (q1 := q1) (R := R) (G := G) c, hQ, hπo, hπi, hπf]
  have e5 : nominal G q c φ x = o * Q .out + i * Q .inn + (1 - o - i) * Q .free := by
    unfold nominal; simp only [hQ, ho, hi]
  rw [e4, e5]
  have h1 : Q .out * πo + Q .inn * πi + Q .free * πf - (o * Q .out + i * Q .inn + (1 - o - i) * Q .free) =
      (πo - o) * (Q .out - Q .free) + (πi - i) * (Q .inn - Q .free) := by
    have : πf = 1 - πo - πi := by linarith
    rw [this]; ring
  have h2 (s : State) : |Q s - Q .free| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hQ0 s, hQ1 s, hQ0 .free, hQ1 .free]
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h3 := mul_le_mul e1 (h2 .out) (abs_nonneg _) hδ0
  have h4 := mul_le_mul e2 (h2 .inn) (abs_nonneg _) hδ0
  linarith

end Decomp.Color
