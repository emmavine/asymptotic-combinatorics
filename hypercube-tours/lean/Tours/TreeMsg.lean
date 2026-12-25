module

public import Tours.Tree

/-!
# Messages on the tree: comparison with the graph, and their law
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Tours

lemma capOrd_congr' {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {L : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {S : Finset ι} {T : Finset κ} {f : ι → ℝ} {g : κ → ℝ}
    (h : ∀ x ≤ L, #{i ∈ S | f i < x} = #{i ∈ T | g i < x}) : capOrd L r S f = capOrd L r T g :=
  eq_of_forall_le_iff fun x => by
    rw [le_capOrd hr, le_capOrd hr]
    exact and_congr_right fun hx => by rw [h x hx]

lemma measurable_capOrd {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] {L : ℝ} {r : ℕ}
    (hr : 1 ≤ r) {S : Finset ι} {f : Ω → ι → ℝ} (hf : ∀ i, Measurable fun ω => f ω i) :
    Measurable fun ω => capOrd L r S (f ω) := by
  refine measurable_of_Ici fun x => ?_
  have h1 : Measurable fun ω => #{i ∈ S | f ω i < x} := by
    simp_rw [card_filter]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (measurableSet_lt (hf i) measurable_const) measurable_const
      measurable_const
  have h2 : (fun ω => capOrd L r S (f ω)) ⁻¹' Set.Ici x
      = {ω | x ≤ L} ∩ {ω | #{i ∈ S | f ω i < x} < r} := by
    ext ω; exact le_capOrd hr
  rw [h2]
  exact (MeasurableSet.const _).inter (measurableSet_lt h1 measurable_const)

variable {q R : ℕ}

/-- The `c`-th child of a node (the node itself at maximal depth). -/
def child (x : Node q R) (c : Fin q) : Node q R :=
  if h : x.2.1.length < R then (x.1, ⟨c :: x.2.1, by simpa using h⟩) else x

lemma child_val {x : Node q R} (h : x.2.1.length < R) (c : Fin q) :
    (child x c).1 = x.1 ∧ (child x c).2.1 = c :: x.2.1 := by
  unfold child; rw [dif_pos h]; exact ⟨rfl, rfl⟩

lemma isChild_child {x : Node q R} (h : x.2.1.length < R) (c : Fin q) : IsChild (child x c) x :=
  ⟨(child_val h c).1, c, (child_val h c).2⟩

lemma child_injective {x : Node q R} (h : x.2.1.length < R) :
    Function.Injective (child x) := by
  intro c c' hc
  have h1 := congrArg (fun y : Node q R => y.2.1) hc
  simp only [(child_val h _).2] at h1
  exact (List.cons.inj h1).1

/-- Messages on the tree. -/
noncomputable def tmsg (L : ℝ) (r : ℕ) (a : Node q R → ℝ) : ℕ → Bool → Node q R → ℝ
  | 0, b => fun _ => if b then L else -L
  | k + 1, b => fun x => capOrd L r univ fun c => a (child x c) - tmsg L r a k (!b) (child x c)

lemma tmsg_mem {L : ℝ} {r : ℕ} (hr : 1 ≤ r) (hL : 0 ≤ L) {a : Node q R → ℝ} (ha : ∀ x, 0 ≤ a x)
    (k : ℕ) (b : Bool) (x : Node q R) :
    -L ≤ tmsg L r a k b x ∧ tmsg L r a k b x ≤ L := by
  induction k generalizing b x with
  | zero => cases b <;> simp [tmsg] <;> linarith
  | succ k ih =>
    exact ⟨neg_le_capOrd hr hL fun c _ => by linarith [ha (child x c), (ih (!b) (child x c)).2],
      capOrd_le hr⟩

lemma tmsg_le {L : ℝ} {r : ℕ} (hr : 1 ≤ r) (a : Node q R → ℝ) (hL : 0 ≤ L)
    (k : ℕ) (b : Bool) (x : Node q R) : tmsg L r a k b x ≤ L := by
  cases k with
  | zero => cases b <;> simp [tmsg]; linarith
  | succ k => exact capOrd_le hr

/-! ## Comparison with the graph -/

section
variable {V : Type*} [Fintype V] [DecidableEq V] {E : SimpleGraph V} [DecidableRel E.Adj]
  {e : V × V} {d : ℕ} (hd : 0 < d) (hE : E.IsRegularOfDegree d) (he : E.Adj e.1 e.2)
  (hq : q = d - 1)

include hd hE he hq in
/-- Unless there is a collision, the messages at reached nodes are those of the graph. -/
lemma tmsg_eq_msg {L : ℝ} {r : ℕ} (hr : 1 ≤ r) (hL : 0 ≤ L) {w : Sym2 V → ℝ} {z : Node q R → ℝ}
    (hroot : IsOpenC (2 * L) (w s(e.1, e.2)))
    (hcoll : ¬ Coll E e (2 * L) (readT E e (2 * L) (w, z))) (k : ℕ) (b : Bool) (x : Node q R)
    (hk : x.2.1.length + k ≤ R) (hx : Reach (2 * L) (readT E e (2 * L) (w, z)) x) :
    tmsg L r (readT E e (2 * L) (w, z)) k b x = msg E L r w k b (cur E e x) (par E e x) := by
  set a := readT E e (2 * L) (w, z) with ha
  induction k generalizing b x with
  | zero => rfl
  | succ k ih =>
    have hxR : x.2.1.length < R := by omega
    refine capOrd_congr' hr fun t ht => ?_
    -- the children correspond to the other neighbours
    refine card_bij (fun c _ => cur E e (child x c)) (fun c hc => ?_) (fun c _ c' _ h => ?_)
      fun u hu => ?_
    · have hch := isChild_child hxR c
      refine mem_filter.2 ⟨cur_child hd hE he hq hch, ?_⟩
      have h1 := (mem_filter.1 hc).2
      have h2 := tmsg_le (q := q) (R := R) hr a hL k (!b) (child x c)
      have hopen : IsOpenC (2 * L) (a (child x c)) := by
        change a _ ≤ 2 * L; linarith
      have h3 : a (child x c) = w (fE E e (child x c)) := by
        rcases agree e hd hE he hq hroot hcoll hch hx with h | ⟨h, _⟩
        · exact h
        · exact absurd hopen h
      have h4 := ih (!b) (child x c) (by rw [(child_val hxR c).2, List.length_cons]; omega)
        ((reach_child hch).2 ⟨hx, hopen⟩)
      rw [h4, h3, par_child hch] at h1
      rw [Sym2.eq_swap]
      unfold fE at h1
      rwa [par_child hch] at h1
    · exact child_injective hxR
        (child_inj hd hE he hq (isChild_child hxR c) (isChild_child hxR c') h)
    · obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      obtain ⟨c, hc⟩ := chV_surj hd hE hq (walk_adj (e := e) hd hE he hq x.1 x.2.1) hu1
      have hch := isChild_child hxR c
      have hcu : cur E e (child x c) = u := by
        rw [← hc]; unfold cur; rw [(child_val hxR c).1, (child_val hxR c).2]; rfl
      refine ⟨c, mem_filter.2 ⟨mem_univ _, ?_⟩, hcu⟩
      have hW : ∀ v u : V, msg E L r w k (!b) v u ≤ L := by
        intro v u
        cases k with
        | zero => cases b <;> simp [msg]; linarith
        | succ k => exact capOrd_le hr
      have hopen : IsOpenC (2 * L) (w (fE E e (child x c))) := by
        change w _ ≤ 2 * L
        unfold fE
        rw [hcu, par_child hch, Sym2.eq_swap]
        linarith [hW u (cur E e x)]
      have h3 : a (child x c) = w (fE E e (child x c)) := by
        rcases agree e hd hE he hq hroot hcoll hch hx with h | ⟨_, h⟩
        · exact h
        · exact absurd hopen h
      have h4 := ih (!b) (child x c) (by rw [(child_val hxR c).2, List.length_cons]; omega)
        ((reach_child hch).2 ⟨hx, by rw [h3]; exact hopen⟩)
      rw [h4, h3, par_child hch, hcu]
      unfold fE
      rw [hcu, par_child hch, Sym2.eq_swap]
      exact hu2

end

/-! ## Independence of blocks -/

lemma indep_blocks {ι κ : Type*} [Fintype ι] {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {β : κ → Type*} [∀ c, MeasurableSpace (β c)] (S : κ → Finset ι)
    (hS : Pairwise fun c c' => Disjoint (S c) (S c')) (f : ∀ c, (ι → ℝ) → β c)
    (hf : ∀ c, Measurable (f c))
    (hdep : ∀ c (ω ω' : ι → ℝ), (∀ i ∈ S c, ω i = ω' i) → f c ω = f c ω') :
    iIndepFun f (Measure.pi fun _ : ι => ρ) := by
  classical
  have h0 : iIndepFun (fun (i : ι) (ω : ι → ℝ) => ω i) (Measure.pi fun _ : ι => ρ) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  -- extension by zero of a partial configuration
  set g : ∀ U : Finset ι, (U → ℝ) → ι → ℝ := fun U y i => if h : i ∈ U then y ⟨i, h⟩ else 0
  have hg : ∀ U, Measurable (g U) := fun U => measurable_pi_iff.2 fun i => by
    by_cases h : i ∈ U
    · simp only [g, h, dif_pos]; exact measurable_pi_apply _
    · simp only [g, h, dif_neg, not_false_iff]; exact measurable_const
  have hgr : ∀ (U : Finset ι) (ω : ι → ℝ), ∀ i ∈ U, g U (fun j : U => ω j) i = ω i :=
    fun U ω i hi => by simp [g, hi]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T B hB
  induction T using Finset.induction with
  | empty => simp
  | insert c T hc ih =>
    have hdis : Disjoint (S c) (T.biUnion S) := by
      rw [disjoint_biUnion_right]
      exact fun c' hc' => hS fun h => hc (h ▸ hc')
    have h1 := h0.indepFun_finset (S c) (T.biUnion S) hdis fun i => measurable_pi_apply i
    have h2 := (indepFun_iff_measure_inter_preimage_eq_mul.1 h1)
      {y | f c (g _ y) ∈ B c} {y | ∀ c' ∈ T, f c' (g _ y) ∈ B c'}
      (((hf c).comp (hg _)) (hB c (mem_insert_self _ _)))
      (by
        have : {y : (T.biUnion S) → ℝ | ∀ c' ∈ T, f c' (g _ y) ∈ B c'}
            = ⋂ c' ∈ T, (fun y => f c' (g _ y)) ⁻¹' B c' := by ext y; simp
        rw [this]
        exact Finset.measurableSet_biInter _ fun c' hc' =>
          ((hf c').comp (hg _)) (hB c' (mem_insert_of_mem hc')))
    have e1 : (fun (ω : ι → ℝ) (i : S c) => ω i) ⁻¹' {y | f c (g _ y) ∈ B c} = f c ⁻¹' B c := by
      ext ω
      change f c (g (S c) fun i : S c => ω i) ∈ B c ↔ f c ω ∈ B c
      rw [hdep c _ ω (hgr _ ω)]
    have e2 : (fun (ω : ι → ℝ) (i : (T.biUnion S : Finset ι)) => ω i) ⁻¹'
        {y | ∀ c' ∈ T, f c' (g _ y) ∈ B c'} = ⋂ c' ∈ T, f c' ⁻¹' B c' := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iInter]
      refine forall₂_congr fun c' hc' => ?_
      rw [hdep c' _ ω fun i hi => hgr _ ω i (mem_biUnion.2 ⟨c', hc', hi⟩)]
    rw [e1, e2] at h2
    rw [prod_insert hc, ← ih fun c' hc' => hB c' (mem_insert_of_mem hc'), ← h2]
    congr 1
    ext ω; simp

/-! ## The law of the messages -/

/-- One step of the recursion with `D` children. -/
noncomputable def lawStep (ρ : Measure ℝ) (D : ℕ) (L : ℝ) (r : ℕ) (μ : Measure ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin D => ρ.prod μ).map fun z => capOrd L r univ fun c => (z c).1 - (z c).2

/-- The law of the message of depth `k` in the `D`-ary tree. -/
noncomputable def tl (ρ : Measure ℝ) (D : ℕ) (L : ℝ) (r : ℕ) : ℕ → Bool → Measure ℝ
  | 0, b => Measure.dirac (if b then L else -L)
  | k + 1, b => lawStep ρ D L r (tl ρ D L r k (!b))

/-- The proper descendants of a node. -/
noncomputable def desc (x : Node q R) : Finset (Node q R) := by
  classical exact {y | y.1 = x.1 ∧ x.2.1 <:+ y.2.1 ∧ y ≠ x}

lemma mem_desc {x y : Node q R} : y ∈ desc x ↔ y.1 = x.1 ∧ x.2.1 <:+ y.2.1 ∧ y ≠ x := by
  classical
  unfold desc; rw [mem_filter]; exact and_iff_right (mem_univ _)

lemma child_mem_desc {x : Node q R} (h : x.2.1.length < R) (c : Fin q) : child x c ∈ desc x := by
  obtain ⟨h1, h2⟩ := child_val h c
  refine mem_desc.2 ⟨h1, by rw [h2]; exact List.suffix_cons _ _, fun hc => ?_⟩
  rw [hc] at h2
  exact absurd (congrArg List.length h2) (by simp)

lemma desc_child_subset {x : Node q R} (h : x.2.1.length < R) (c : Fin q) :
    desc (child x c) ⊆ desc x := by
  intro y hy
  obtain ⟨h1, h2⟩ := child_val h c
  obtain ⟨a, b, -⟩ := mem_desc.1 hy
  rw [h2] at b
  refine mem_desc.2 ⟨a.trans h1, (List.suffix_cons _ _).trans b, ?_⟩
  rintro rfl
  have := b.length_le
  simp at this

lemma desc_child_disjoint {x : Node q R} (h : x.2.1.length < R) {c c' : Fin q} (hc : c ≠ c') :
    Disjoint (insert (child x c) (desc (child x c))) (insert (child x c') (desc (child x c'))) := by
  have key : ∀ (c : Fin q) (y : Node q R), y ∈ insert (child x c) (desc (child x c)) →
      (c :: x.2.1) <:+ y.2.1 := by
    intro c y hy
    rcases mem_insert.1 hy with rfl | hy
    · rw [(child_val h c).2]
    · have := (mem_desc.1 hy).2.1
      rwa [(child_val h c).2] at this
  rw [disjoint_left]
  intro y hy hy'
  have h1 := List.suffix_of_suffix_length_le (key c y hy) (key c' y hy') (by simp)
  have h2 := h1.eq_of_length (by simp)
  exact hc (List.cons.inj h2).1

lemma measurable_tmsg {L : ℝ} {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (b : Bool) (x : Node q R) :
    Measurable fun a : Node q R → ℝ => tmsg L r a k b x := by
  induction k generalizing b x with
  | zero => exact measurable_const
  | succ k ih =>
    exact measurable_capOrd hr fun c => (measurable_pi_apply _).sub (ih _ _)

lemma tmsg_dep {L : ℝ} {r : ℕ} (k : ℕ) (b : Bool) (x : Node q R) (hk : x.2.1.length + k ≤ R)
    {a a' : Node q R → ℝ} (h : ∀ y ∈ desc x, a y = a' y) :
    tmsg L r a k b x = tmsg L r a' k b x := by
  induction k generalizing b x with
  | zero => rfl
  | succ k ih =>
    have hxR : x.2.1.length < R := by omega
    unfold tmsg
    congr 1
    funext c
    rw [h _ (child_mem_desc hxR c), ih (!b) (child x c)
      (by rw [(child_val hxR c).2, List.length_cons]; omega)
      fun y hy => h y (desc_child_subset hxR c hy)]

lemma measurable_step {D : ℕ} {L : ℝ} {r : ℕ} (hr : 1 ≤ r) :
    Measurable fun z : Fin D → ℝ × ℝ => capOrd L r univ fun c => (z c).1 - (z c).2 :=
  measurable_capOrd hr fun c => ((measurable_pi_apply c).fst).sub ((measurable_pi_apply c).snd)

lemma isProb_lawStep {ρ μ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {D : ℕ} {L : ℝ} {r : ℕ} (hr : 1 ≤ r) : IsProbabilityMeasure (lawStep ρ D L r μ) :=
  ⟨by unfold lawStep; rw [Measure.map_apply (measurable_step hr) MeasurableSet.univ]; simp⟩

lemma isProb_tl {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {D : ℕ} {L : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) (b : Bool) : IsProbabilityMeasure (tl ρ D L r k b) := by
  induction k generalizing b with
  | zero => unfold tl; infer_instance
  | succ k ih => have := ih (!b); exact isProb_lawStep hr

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

lemma map_eval (x : Node q R) : (treeLaw ρ q R).map (fun a => a x) = ρ :=
  (measurePreserving_eval (fun _ : Node q R => ρ) x).map_eq

/-- The law of a message on the tree. -/
theorem map_tmsg {L : ℝ} {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (b : Bool) (x : Node q R)
    (hk : x.2.1.length + k ≤ R) :
    (treeLaw ρ q R).map (fun a => tmsg L r a k b x) = tl ρ q L r k b := by
  classical
  induction k generalizing b x with
  | zero => simp only [tmsg, tl]; rw [Measure.map_const]; simp
  | succ k ih =>
    have hxR : x.2.1.length < R := by omega
    have hck : ∀ c, (child x c).2.1.length + k ≤ R := fun c => by
      rw [(child_val hxR c).2, List.length_cons]; omega
    have := isProb_tl (ρ := ρ) (D := q) (L := L) hr k (!b)
    -- the pairs (cost, message) of the children
    set f : Fin q → (Node q R → ℝ) → ℝ × ℝ :=
      fun c a => (a (child x c), tmsg L r a k (!b) (child x c)) with hf
    have hfm : ∀ c, Measurable (f c) := fun c =>
      (measurable_pi_apply _).prodMk (measurable_tmsg hr _ _ _)
    have hind : iIndepFun f (treeLaw ρ q R) := by
      refine indep_blocks (fun c => insert (child x c) (desc (child x c)))
        (fun c c' h => desc_child_disjoint hxR h) f hfm fun c ω ω' h => ?_
      refine Prod.ext (h _ (mem_insert_self _ _)) ?_
      exact tmsg_dep k _ _ (hck c) fun y hy => h y (mem_insert_of_mem hy)
    have hlaw : ∀ c, (treeLaw ρ q R).map (f c) = ρ.prod (tl ρ q L r k (!b)) := by
      intro c
      have hi : IndepFun (fun a : Node q R → ℝ => a (child x c))
          (fun a => tmsg L r a k (!b) (child x c)) (treeLaw ρ q R) := by
        have h := indep_blocks (ρ := ρ) (β := fun _ : Bool => ℝ)
          (fun b' => if b' then {child x c} else desc (child x c)) ?_
          (fun b' (a : Node q R → ℝ) => if b' then a (child x c)
            else tmsg L r a k (!b) (child x c)) ?_ ?_
        · exact h.indepFun (i := true) (j := false) (by simp)
        · have hd : Disjoint {child x c} (desc (child x c)) :=
            disjoint_singleton_left.2 fun h => (mem_desc.1 h).2.2 rfl
          intro b1 b2 h
          cases b1 <;> cases b2 <;> simp_all [disjoint_comm]
        · intro b'; cases b'
          · exact measurable_tmsg hr _ _ _
          · exact measurable_pi_apply _
        · intro b' ω ω' h; cases b'
          · exact tmsg_dep k _ _ (hck c) fun y hy => h y (by simpa using hy)
          · exact h _ (by simp)
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
        (measurable_tmsg hr _ _ _).aemeasurable).1 hi, map_eval, ih _ _ (hck c)]
    have hpi : (treeLaw ρ q R).map (fun a c => f c a)
        = Measure.pi fun _ : Fin q => ρ.prod (tl ρ q L r k (!b)) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun c => (hfm c).aemeasurable).1 hind]
      simp_rw [hlaw]
    change _ = lawStep ρ q L r _
    unfold lawStep
    rw [← hpi, Measure.map_map (measurable_step hr) (measurable_pi_iff.2 hfm)]
    rfl

/-- The cost of the root edge and the two messages at its ends are independent. -/
theorem map_root {L : ℝ} {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : k ≤ R) (b b' : Bool) :
    (treeLaw ρ q R).map (fun a => (a root0, tmsg L r a k b root0, tmsg L r a k b' root1))
      = ρ.prod ((tl ρ q L r k b).prod (tl ρ q L r k b')) := by
  classical
  have hr0 : root0 ∉ desc (root0 : Node q R) := fun h => (mem_desc.1 h).2.2 rfl
  have hr1 : root0 ∉ desc (root1 : Node q R) := fun h => by
    have := (mem_desc.1 h).1; simp [root0, root1] at this
  have h01 : Disjoint (desc (root0 : Node q R)) (desc root1) := by
    rw [disjoint_left]; intro y h h'
    have := (mem_desc.1 h).1.symm.trans (mem_desc.1 h').1
    simp [root0, root1] at this
  have hk0 : (root0 : Node q R).2.1.length + k ≤ R := by simpa [root0] using hk
  have hk1 : (root1 : Node q R).2.1.length + k ≤ R := by simpa [root1] using hk
  have := isProb_tl (ρ := ρ) (D := q) (L := L) hr k b
  have := isProb_tl (ρ := ρ) (D := q) (L := L) hr k b'
  set m0 : (Node q R → ℝ) → ℝ := fun a => tmsg L r a k b root0
  set m1 : (Node q R → ℝ) → ℝ := fun a => tmsg L r a k b' root1
  have hm0 : Measurable m0 := measurable_tmsg hr _ _ _
  have hm1 : Measurable m1 := measurable_tmsg hr _ _ _
  have i1 : IndepFun m0 m1 (treeLaw ρ q R) := by
    have h := indep_blocks (ρ := ρ) (β := fun _ : Bool => ℝ)
      (fun s => if s then desc (root0 : Node q R) else desc root1) ?_
      (fun s a => if s then m0 a else m1 a) ?_ ?_
    · exact h.indepFun (i := true) (j := false) (by simp)
    · intro b1 b2 h
      cases b1 <;> cases b2 <;> simp_all [disjoint_comm]
    · intro s; cases s; exacts [hm1, hm0]
    · intro s ω ω' h; cases s
      · exact tmsg_dep k _ _ hk1 fun y hy => h y (by simpa using hy)
      · exact tmsg_dep k _ _ hk0 fun y hy => h y (by simpa using hy)
  have i2 : IndepFun (fun a : Node q R → ℝ => a root0) (fun a => (m0 a, m1 a))
      (treeLaw ρ q R) := by
    have h := indep_blocks (ρ := ρ) (β := fun s : Bool => ℝ × ℝ)
      (fun s => if s then {(root0 : Node q R)} else desc (root0 : Node q R) ∪ desc root1) ?_
      (fun s a => if s then (a root0, 0) else (m0 a, m1 a)) ?_ ?_
    · have h2 := h.indepFun (i := true) (j := false) (by simp)
      exact h2.comp measurable_fst measurable_id
    · have hd : Disjoint {(root0 : Node q R)} (desc (root0 : Node q R) ∪ desc root1) := by
        rw [disjoint_singleton_left, mem_union, not_or]; exact ⟨hr0, hr1⟩
      intro b1 b2 h
      cases b1 <;> cases b2 <;> first | exact absurd rfl h | exact hd | exact hd.symm
    · intro s; cases s
      · exact hm0.prodMk hm1
      · exact (measurable_pi_apply _).prodMk measurable_const
    · intro s ω ω' h; cases s
      · refine Prod.ext ?_ ?_
        · exact tmsg_dep k _ _ hk0 fun y hy => h y (by simp [hy])
        · exact tmsg_dep k _ _ hk1 fun y hy => h y (by simp [hy])
      · exact Prod.ext (h _ (by simp)) rfl
  change (treeLaw ρ q R).map (fun a => (a root0, m0 a, m1 a)) = _
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
      (hm0.prodMk hm1).aemeasurable).1 i2, map_eval,
    (indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hm1.aemeasurable).1 i1,
    map_tmsg ρ hr k b _ hk0, map_tmsg ρ hr k b' _ hk1]

end Tours
