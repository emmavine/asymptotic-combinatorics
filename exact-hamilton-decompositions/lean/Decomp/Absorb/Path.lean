module

public import Decomp.Extract.Closing
public import Decomp.Finish.Return

@[expose] public section

/-!
# Closing the paths of one colour

The vertices are divided in two ways: `src x` says which matching (or forced arc) starts in `x`, `tgt y` which one ends in `y`. A rank
which increases along all arcs, except the closing ones, and is constant on the rows of each matching, shows that a path uses each
matching at most once. This is all that `Closing` needs.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Decomp.Sector Decomp.Extract

noncomputable section

/-- The part of a vertex: a matching `q`, the forced arcs, or the closing matching. -/
inductive Part (Q : Type) : Type
  | mat (q : Q)
  | forced
  | close
  deriving DecidableEq

section

variable {V Q : Type} (src tgt : V → Part Q)

abbrev Src (p : Part Q) : Type := {x // src x = p}
abbrev Tgt (p : Part Q) : Type := {y // tgt y = p}

variable {src tgt}

/-- The bijections between the parts. -/
def pieces (m : ∀ q, Src src (.mat q) ≃ Tgt tgt (.mat q)) (g : Src src .forced ≃ Tgt tgt .forced) (N : Src src .close ≃ Tgt tgt .close) :
    ∀ p, Src src p ≃ Tgt tgt p
  | .mat q => m q
  | .forced => g
  | .close => N

/-- The permutation of the vertices. -/
def glue (m : ∀ q, Src src (.mat q) ≃ Tgt tgt (.mat q)) (g : Src src .forced ≃ Tgt tgt .forced) (N : Src src .close ≃ Tgt tgt .close) :
    Equiv.Perm V :=
  (Equiv.sigmaFiberEquiv src).symm.trans ((Equiv.sigmaCongrRight (pieces m g N)).trans (Equiv.sigmaFiberEquiv tgt))

variable {m : ∀ q, Src src (.mat q) ≃ Tgt tgt (.mat q)} {g : Src src .forced ≃ Tgt tgt .forced} {N N' : Src src .close ≃ Tgt tgt .close}

lemma glue_apply {x : V} {p : Part Q} (h : src x = p) : glue m g N x = (pieces m g N p ⟨x, h⟩ : V) := by subst h; rfl

lemma glue_mat {x : V} {q : Q} (h : src x = .mat q) : glue m g N x = (m q ⟨x, h⟩ : V) := glue_apply h
lemma glue_forced {x : V} (h : src x = .forced) : glue m g N x = (g ⟨x, h⟩ : V) := glue_apply h
lemma glue_close {x : V} (h : src x = .close) : glue m g N x = (N ⟨x, h⟩ : V) := glue_apply h

lemma tgt_glue (x : V) : tgt (glue m g N x) = src x := by rw [glue_apply rfl]; exact (pieces m g N (src x) ⟨x, rfl⟩).2

lemma glue_congr {x : V} (h : src x ≠ .close) : glue m g N x = glue m g N' x := by
  rcases e : src x with q | _ | _
  · rw [glue_mat e, glue_mat e]
  · rw [glue_forced e, glue_forced e]
  · exact absurd e h

lemma glue_update [DecidableEq Q] {q : Q} (m' : Src src (.mat q) ≃ Tgt tgt (.mat q)) {x : V} (h : src x ≠ .mat q) :
    glue (update m q m') g N x = glue m g N x := by
  rcases e : src x with q' | _ | _
  · have : q' ≠ q := fun c => h (c ▸ e)
    rw [glue_mat e, glue_mat e, update_of_ne this]
  · rw [glue_forced e, glue_forced e]
  · rw [glue_close e, glue_close e]

/-- The ends of the paths. -/
def Ends (src : V → Part Q) : Set V := {x | src x = .close}

/-- The points which are not ends and do not start an arc of the matching `q`. -/
def Off (src : V → Part Q) (q : Q) : Set V := {x | src x ≠ .close ∧ src x ≠ .mat q}

lemma off_sub (q : Q) : Off src q ⊆ (Ends src)ᶜ := fun _ h => h.1

/-- The rank conditions. -/
structure Ranked (src tgt : V → Part Q) (g : Src src .forced ≃ Tgt tgt .forced) (rk : V → ℕ) : Prop where
  mat : ∀ q x y, src x = .mat q → tgt y = .mat q → rk x < rk y
  forced : ∀ x : Src src .forced, rk x < rk (g x)
  const : ∀ q x y, src x = .mat q → src y = .mat q → rk x = rk y

lemma Ranked.lt {rk : V → ℕ} (h : Ranked src tgt g rk) {x : V} (hx : src x ≠ .close) : rk x < rk (glue m g N x) := by
  rcases e : src x with q | _ | _
  · exact h.mat q _ _ e ((tgt_glue x).trans e)
  · rw [glue_forced e]; exact h.forced ⟨x, e⟩
  · exact absurd e hx

variable [Fintype V]

/-- Every path arrives at an end, by points of larger rank. -/
lemma Ranked.climb {rk : V → ℕ} (h : Ranked src tgt g rk) (x : V) :
    ∃ z, src z = .close ∧ Walk {v : V | src v ≠ .close ∧ rk x ≤ rk v} (glue m g N) x z := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ v, rk v ≤ M := ⟨univ.sup rk, fun v => le_sup (f := rk) (mem_univ v)⟩
  have key : ∀ (d : ℕ) (x : V), M - rk x = d → ∃ z, src z = .close ∧ Walk {v : V | src v ≠ .close ∧ rk x ≤ rk v} (glue m g N) x z := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x hx
      by_cases c : src x = .close
      · exact ⟨x, c, Walk.refl _⟩
      · have h1 := h.lt (m := m) (N := N) c
        have h2 := hM (glue m g N x)
        obtain ⟨z, hz, w⟩ := ih (M - rk (glue m g N x)) (by omega) _ rfl
        have sub : {v : V | src v ≠ .close ∧ rk (glue m g N x) ≤ rk v} ⊆ {v | src v ≠ .close ∧ rk x ≤ rk v} := fun v hv => ⟨hv.1, h1.le.trans hv.2⟩
        exact ⟨z, hz, (Walk.step (S := {v | src v ≠ .close ∧ rk x ≤ rk v}) ⟨c, le_rfl⟩).trans (w.mono sub)⟩
  exact key _ x rfl

lemma Ranked.visit {rk : V → ℕ} (h : Ranked src tgt g rk) (x : V) : ∃ e ∈ Ends src, (glue m g N).SameCycle x e := by
  obtain ⟨z, hz, w⟩ := h.climb (m := m) (N := N) x
  exact ⟨z, hz, w.sameCycle⟩

/-- After an arc of the matching `q`, the path arrives at an end without using `q` again. -/
lemma Ranked.after {rk : V → ℕ} (h : Ranked src tgt g rk) {q : Q} {u : V} (hu : src u = .mat q) :
    ∃ z, src z = .close ∧ Walk (Off src q) (glue m g N) (glue m g N u) z := by
  obtain ⟨z, hz, w⟩ := h.climb (m := m) (N := N) (glue m g N u)
  have h1 := h.lt (m := m) (N := N) (x := u) (by rw [hu]; simp)
  have sub : {v : V | src v ≠ .close ∧ rk (glue m g N u) ≤ rk v} ⊆ Off src q := fun v hv => ⟨hv.1, fun c => ?_⟩
  · exact ⟨z, hz, w.mono sub⟩
  have h2 := h.const q _ _ hu c
  have h3 := hv.2
  omega

/-- The first and the last vertex of a path, for the outcome `m`. -/
def pathMap (g : Src src .forced ≃ Tgt tgt .forced) (N₀ : Src src .close ≃ Tgt tgt .close) (m : ∀ q, Src src (.mat q) ≃ Tgt tgt (.mat q)) :
    Tgt tgt .close ≃ Src src .close := N₀.symm.trans (ret (glue m g N₀) (Ends src))

lemma pathMap_eq {N₀ : Src src .close ≃ Tgt tgt .close} {y : Tgt tgt .close} {z : Src src .close}
    (h : Walk (Ends src)ᶜ (glue m g N) (y : V) z) : pathMap g N₀ m y = z := by
  have h1 : Walk (Ends src)ᶜ (glue m g N₀) (y : V) z := h.congr fun a ha => glue_congr ha
  refine ret_eq (σ := glue m g N₀) (E := Ends src) (x := N₀.symm y) (y := z) ?_
  have : glue m g N₀ (N₀.symm y : Src src .close) = y := by rw [glue_close (N₀.symm y).2]; simp
  rw [this]; exact h1

lemma walk_pathMap (N₀ : Src src .close ≃ Tgt tgt .close) (y : Tgt tgt .close) :
    Walk (Ends src)ᶜ (glue m g N₀) (y : V) (pathMap g N₀ m y : V) := by
  have h := ret_walk (σ := glue m g N₀) (E := Ends src) (N₀.symm y)
  have : glue m g N₀ (N₀.symm y : Src src .close) = y := by rw [glue_close (N₀.symm y).2]; simp
  rw [this] at h; exact h

/-- If the closing matching joins the paths to one cycle, the permutation is a circuit. -/
lemma Ranked.circuit {rk : V → ℕ} (h : Ranked src tgt g rk) (N₀ : Src src .close ≃ Tgt tgt .close)
    (hc : Decomp.IsCircuit (N.trans (pathMap g N₀ m))) : Decomp.IsCircuit (glue m g N) := by
  refine isCircuit_of_ret (E := Ends src) ?_ fun v => h.visit v
  have : ret (glue m g N) (Ends src) = N.trans (pathMap g N₀ m) := by
    ext1 x
    refine ret_eq ?_
    rw [glue_close x.2]
    exact (walk_pathMap (m := m) (g := g) N₀ (N x)).congr fun a ha => glue_congr ha
  rw [this]; exact hc

/-- The path beginning at `y` passes exactly once through the matching `q`. -/
def Once (g : Src src .forced ≃ Tgt tgt .forced) (N₀ : Src src .close ≃ Tgt tgt .close) (q : Q) (m : ∀ q, Src src (.mat q) ≃ Tgt tgt (.mat q))
    (y : Tgt tgt .close) : Prop :=
  ∃ u z, src u = .mat q ∧ src z = .close ∧ Walk (Off src q) (glue m g N₀) (y : V) u ∧ Walk (Off src q) (glue m g N₀) (glue m g N₀ u) z

variable [DecidableEq Q] [DecidableEq V]

/-- For the paths which pass exactly once through `q`, the matching of `q` is a free matching. -/
lemma Ranked.oneFree {rk : V → ℕ} (h : Ranked src tgt g rk) (N₀ : Src src .close ≃ Tgt tgt .close) (q : Q)
    (Y : ∀ q, Src src (.mat q) → Tgt tgt (.mat q) → ℝ) : OneFree Y (pathMap g N₀) (Once g N₀ q) q := by
  intro m _
  set σ := glue m g N₀ with hσ
  have neO : V → Nonempty (Src src .close) := fun v => by
    obtain ⟨z, hz, -⟩ := h.climb (m := m) (N := N₀) v
    exact ⟨⟨z, hz⟩⟩
  have neS : V → Nonempty (Tgt tgt .close) := fun v => (neO v).map N₀
  let al : Tgt tgt (.mat q) → Src src .close := fun v =>
    haveI := neO v; Classical.epsilon fun z : Src src .close => Walk (Off src q) σ (v : V) z
  let be : Src src (.mat q) → Tgt tgt .close := fun u =>
    haveI := neS u; Classical.epsilon fun y : Tgt tgt .close => Walk (Off src q) σ (y : V) u
  have hal : ∀ v : Tgt tgt (.mat q), (∃ z : Src src .close, Walk (Off src q) σ (v : V) z) → Walk (Off src q) σ (v : V) (al v) := fun v hv => by
    have := neO v; exact Classical.epsilon_spec hv
  have hbe : ∀ u : Src src (.mat q), (∃ y : Tgt tgt .close, Walk (Off src q) σ (y : V) u) → Walk (Off src q) σ (be u : V) u := fun u hu => by
    have := neS u; exact Classical.epsilon_spec hu
  -- a column of the matching is not reached from outside the matching
  have stuck : ∀ v v' : Tgt tgt (.mat q), Walk (Off src q) σ (v : V) v' → v = v' := fun v v' w => by
    rcases Relation.ReflTransGen.cases_tail w with e | ⟨b, _, hb, e⟩
    · exact Subtype.ext e.symm
    · have h1 := tgt_glue (m := m) (g := g) (N := N₀) b
      rw [← hσ, e, v'.2] at h1
      exact absurd h1.symm hb.2
  have notO : ∀ z : Src src .close, (z : V) ∉ Off src q := fun z hz => hz.1 z.2
  have notR : ∀ u : Src src (.mat q), (u : V) ∉ Off src q := fun u hu => hu.2 u.2
  refine ⟨fun u v => (∃ y : Tgt tgt .close, Walk (Off src q) σ (y : V) u) ∧ ∃ z : Src src .close, Walk (Off src q) σ (v : V) z, al, be,
    fun u v u' v' a b e => ?_, fun u v u' v' a b e => ?_, fun m' _ y => ?_⟩
  · have h1 := hal v a.2
    have h2 := hal v' b.2
    rw [← e] at h2
    rcases h1.total_left h2 with w | w
    · exact stuck _ _ w
    · exact (stuck _ _ w).symm
  · have h1 := hbe u a.1
    have h2 := hbe u' b.1
    rw [← e] at h2
    exact Subtype.ext (h1.unique (notR u) h2 (notR u'))
  · rintro ⟨u, z, hu, hz, w1, w2⟩
    set σ' := glue (update m q m') g N₀ with hσ'
    have agree : ∀ a ∈ Off src q, σ' a = σ a := fun a ha => glue_update m' ha.2
    have w1' : Walk (Off src q) σ (y : V) u := w1.congr agree
    have e1 : σ' u = m' ⟨u, hu⟩ := by rw [hσ', glue_mat hu, update_self]
    have w2' : Walk (Off src q) σ (m' ⟨u, hu⟩ : V) z := by rw [← e1]; exact w2.congr agree
    have k1 := hbe ⟨u, hu⟩ ⟨y, w1'⟩
    have k2 := hal (m' ⟨u, hu⟩) ⟨⟨z, hz⟩, w2'⟩
    have e2 : (al (m' ⟨u, hu⟩) : V) = z := k2.unique (notO _) w2' (notO ⟨z, hz⟩)
    refine ⟨⟨u, hu⟩, ⟨⟨y, w1'⟩, ⟨z, hz⟩, w2'⟩, ?_, ?_⟩
    · refine (pathMap_eq (N := N₀) ?_).symm
      rw [e2]
      refine (w1.mono (off_sub q)).trans ((Walk.step (S := (Ends src)ᶜ) (x := u) ?_).trans (w2.mono (off_sub q)))
      change src u ≠ .close
      rw [hu]; simp
    · refine Subtype.ext ?_
      rcases k1.total_left w1' with w | w
      · rcases Relation.ReflTransGen.cases_tail w with e | ⟨b, _, hb, e⟩
        · exact e.symm
        · have h1 := tgt_glue (m := m) (g := g) (N := N₀) b
          rw [← hσ, e, y.2] at h1
          exact absurd h1.symm hb.1
      · rcases Relation.ReflTransGen.cases_tail w with e | ⟨b, _, hb, e⟩
        · exact e
        · have h1 := tgt_glue (m := m) (g := g) (N := N₀) b
          rw [← hσ, e, (be ⟨u, hu⟩).2] at h1
          exact absurd h1.symm hb.1

/-- Every path which could be closed passes exactly once through some matching. -/
lemma Ranked.cover {rk : V → ℕ} (h : Ranked src tgt g rk) (N₀ : Src src .close ≃ Tgt tgt .close) (Z : Src src .close → Tgt tgt .close → ℝ)
    (h1 : ∀ y, tgt y = .close → src y ≠ .close) (h2 : ∀ x, src (g x) ≠ .forced)
    (h3 : ∀ (y : Tgt tgt .close) (hy : src y = .forced) (hz : src (g ⟨y, hy⟩) = .close), Z ⟨g ⟨y, hy⟩, hz⟩ y = 0)
    (m : ∀ q, Src src (.mat q) ≃ Tgt tgt (.mat q)) (y : Tgt tgt .close) (hZ : Z (pathMap g N₀ m y) y ≠ 0) : ∃ q, Once g N₀ q m y := by
  rcases e : src y with q | _ | _
  · obtain ⟨z, hz, w⟩ := h.after (m := m) (N := N₀) e
    exact ⟨q, y, z, e, hz, Walk.refl _, w⟩
  · have e1 : glue m g N₀ y = g ⟨y, e⟩ := glue_forced e
    rcases e2 : src (g ⟨y, e⟩) with q | _ | _
    · obtain ⟨z, hz, w⟩ := h.after (m := m) (N := N₀) e2
      refine ⟨q, g ⟨y, e⟩, z, e2, hz, ?_, w⟩
      rw [← e1]; exact Walk.step ⟨by rw [e]; simp, by rw [e]; simp⟩
    · exact absurd e2 (h2 _)
    · refine absurd ?_ hZ
      have : pathMap g N₀ m y = ⟨g ⟨y, e⟩, e2⟩ := pathMap_eq (N := N₀) (by
        change Walk _ _ _ (g ⟨y, e⟩ : V)
        rw [← e1]; exact Walk.step (S := (Ends src)ᶜ) (show src y ≠ .close by rw [e]; simp))
      rw [this]; exact h3 y e e2
  · exact absurd e (h1 y y.2)

end

/-- **Closing the paths of one colour.** -/
theorem close_paths (a B D F c : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) (hc : 0 ≤ c) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V Q : Type) [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] (src tgt : V → Part Q) (g : Src src .forced ≃ Tgt tgt .forced)
      (rk : V → ℕ) (Y : ∀ q, Src src (.mat q) → Tgt tgt (.mat q) → ℝ) (Z : Src src .close → Tgt tgt .close → ℝ) (η : ℝ),
      Ranked src tgt g rk → (Fintype.card Q : ℝ) ≤ (n : ℝ) ^ c → (∀ q, IsSector a B D F nn n (Y q)) → IsSector a B D F nn n Z → 0 < η →
      (∀ q u v, Y q u v ≤ η) → (∀ x y, Z x y ≤ η) → 60 * Fintype.card Q * η ≤ 1 →
      (∀ y, tgt y = .close → src y ≠ .close) → (∀ x, src (g x) ≠ .forced) →
      (∀ (y : Tgt tgt .close) (hy : src y = .forced) (hz : src (g ⟨y, hy⟩) = .close), Z ⟨g ⟨y, hy⟩, hz⟩ y = 0) →
      ∃ (m : ∀ q, Src src (.mat q) ≃ Tgt tgt (.mat q)) (N : Src src .close ≃ Tgt tgt .close),
        (∀ q u, Y q u (m q u) ≠ 0) ∧ (∀ x, Z x (N x) ≠ 0) ∧ Decomp.IsCircuit (glue m g N) := by
  obtain ⟨C, -, h0⟩ := closing a B D F c ha hB hD hF hc
  obtain ⟨n₀, h1⟩ := h0 nn
  refine ⟨n₀, fun n hn V Q _ _ _ _ src tgt g rk Y Z η hr hQ hY hZ η0 hYη hZη hη k1 k2 k3 => ?_⟩
  have N₀ : Src src .close ≃ Tgt tgt .close := Fintype.equivOfCardEq hZ.card_eq.symm
  obtain ⟨m, N, m1, -, m2, m3, -⟩ := h1 n hn Q Q (fun q => Src src (.mat q)) (fun q => Tgt tgt (.mat q)) (Src src .close) (Tgt tgt .close) Y Z η
    (pathMap g N₀) (Once g N₀) id hQ hQ hY hZ η0 hYη hZη hη (fun m _ y hy => hr.cover N₀ Z k1 k2 k3 m y hy) fun q => hr.oneFree N₀ q Y
  exact ⟨m, N, m1, m2, hr.circuit N₀ m3⟩

end

end Decomp.Absorb
