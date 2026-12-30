module

public import Decomp.Place.Defs
public import Decomp.Place.Tail
public import ArcMarginals.Realization.Families.Geometry

@[expose] public section

/-!
# The candidates: types and embeddings of the pattern

The system of candidates of a plan and of a law of copies, its loads, and the polynomial bound for the number of candidates at a vertex.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset ArcMarginals Realization Realization.Slicing Decomp.Sector Decomp.Mask

noncomputable section

variable {V σ B : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B]

/-- The embeddings of positive probability. -/
abbrev Emb (ν : (B → V) → ℝ) : Type := {φ : B → V // ν φ ≠ 0}

/-- The candidates. -/
abbrev Cnd (R : Plan σ B) (ν : (B → V) → ℝ) : Type := R.Ty × Emb ν

instance (ν : (B → V) → ℝ) : Fintype (Emb ν) := Fintype.ofFinite _

instance (ν : (B → V) → ℝ) : DecidableEq (Emb ν) := Classical.decEq _

lemma sum_emb (ν : (B → V) → ℝ) (f : (B → V) → ℝ) : ∑ φ : Emb ν, ν φ * f φ = ∑ φ, ν φ * f φ := by
  classical
  have h1 : ∑ φ : Emb ν, ν φ * f φ = ∑ φ ∈ univ.filter (fun φ => ν φ ≠ 0), ν φ * f φ :=
    (sum_subtype (univ.filter fun φ => ν φ ≠ 0) (fun φ => by simp) (fun φ => ν φ * f φ)).symm
  rw [h1, sum_filter]
  exact sum_congr rfl fun φ _ => by split_ifs with c; exacts [rfl, by rw [not_not.1 c, zero_mul]]

/-- A cell which is not the cell of a role. -/
def Plan.Free (R : Plan σ B) (c : R.Cell) : Prop := ∀ t p, R.role t p ≠ c

open Classical in
/-- The sum of the free quotas of a part. -/
def Plan.freeSum (R : Plan σ B) (s : σ) : ℝ := ∑ c, if R.Free c ∧ R.side c = s then (R.q c : ℝ) else 0

open Classical in
/-- **The system of the candidates.** -/
def sys [Nonempty B] (R : Plan σ B) (ν : (B → V) → ℝ) (pt : V → σ) : Sys V (Cnd R ν) R.Cell where
  verts e := univ.image e.2.1
  pi e := R.qT e.1 * ν e.2.1
  ol e v := R.role e.1 (Function.invFun e.2.1 v)
  fr v c := if R.Free c ∧ R.side c = pt v then R.q c / R.freeSum (pt v) else 0

section

variable {a β D F C₁ c₀ c₁ : ℝ} {nn : ℕ → ℕ} {n d M : ℕ} {G : SimpleGraph V} {pt : V → σ} {i₀ j₀ : σ} {I J : Finset V}
  {Arc : B → B → Prop} {sB : B → σ} {ν : (B → V) → ℝ} {R : Plan σ B}

lemma walk_nonneg (G : SimpleGraph V) (d : ℕ) (x y : V) : 0 ≤ walkMatrix G d x y := by unfold walkMatrix; split_ifs <;> positivity

lemma walk_symm (G : SimpleGraph V) (d : ℕ) (x y : V) : walkMatrix G d x y = walkMatrix G d y x := by
  by_cases h : G.Adj x y
  · simp [walkMatrix, h, h.symm]
  · have h' : ¬ G.Adj y x := fun c => h c.symm
    simp [walkMatrix, h, h']

lemma Frame.row (H : Frame a β D F nn n G d M pt i₀ j₀ I J) {x : V} (hx : x ∈ I) : ∑ y ∈ J, walkMatrix G d x y = 1 := by
  rw [← sum_coe_sort]; exact H.sector.bisto.row ⟨x, hx⟩

lemma Frame.col (H : Frame a β D F nn n G d M pt i₀ j₀ I J) {y : V} (hy : y ∈ J) : ∑ x ∈ I, walkMatrix G d x y = 1 := by
  rw [← sum_coe_sort]; exact H.sector.bisto.col ⟨y, hy⟩

lemma Frame.M0 (H : Frame a β D F nn n G d M pt i₀ j₀ I J) : (0 : ℝ) < M := by exact_mod_cast H.size_pos

lemma small_of_transport {W : V → V → ℝ} {I J : Finset V} {s : ℝ} {b : V → ℝ} (h : TransportRows W I J s b) (hW : ∀ x ∈ I, ∑ y ∈ J, W x y = 1)
    {x : V} (hx : x ∈ I) : |b x| ≤ s := by
  obtain ⟨Fl, h1, h2, -⟩ := h
  rw [← h2 x hx]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y hy => h1 x hx y hy).trans (le_of_eq ?_))
  rw [← mul_sum, hW x hx, mul_one]

lemma prob0 (H : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (Q : (B → V) → Prop) : 0 ≤ prob ν Q :=
  sum_nonneg fun φ _ => by split_ifs; exacts [H.nonneg φ, le_rfl]

/-- The image of a place is in the part of the place. -/
lemma prob_side (H : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) {p : B} {x : V} (h : pt x ≠ sB p) : prob ν (fun φ => φ p = x) = 0 := by
  classical
  refine sum_eq_zero fun φ _ => ?_
  split_ifs with c
  · by_contra e; exact h (c ▸ H.side φ e p)
  · rfl

/-- **The justification of (11.2)**: a given vertex is the image of a given place with probability at most `2 / M`. -/
lemma prob_image (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (hn : 1 ≤ n) (ha : 0 ≤ a) (p : B) (x : V) :
    prob ν (fun φ => φ p = x) ≤ 2 / M := by
  have M0 := H.M0
  have s1 : (n : ℝ) ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  by_cases h : pt x = sB p
  · have key : |(M : ℝ) * prob ν (fun φ => φ p = x) - 1| ≤ (n : ℝ) ^ (-a) := by
      rcases H.cover x with hx | hx
      · exact small_of_transport (L.rows p (h.symm.trans ((H.mem_I x).1 hx))) (fun x hx => H.row hx) hx
      · exact small_of_transport (L.cols p (h.symm.trans ((H.mem_J x).1 hx))) (fun x hx => H.col hx) hx
    rw [le_div_iff₀ M0, mul_comm]
    linarith [(abs_le.1 key).2]
  · rw [prob_side L h]; positivity

/-- The probability that the copy contains given values: sums over the places. -/
lemma sum_places [Nonempty B] {φ : B → V} (hφ : Function.Injective φ) (v : V) (K : B → ℝ) :
    (if v ∈ univ.image φ then K (Function.invFun φ v) else 0) = ∑ p, if φ p = v then K p else 0 := by
  split_ifs with c
  · obtain ⟨p, -, rfl⟩ := mem_image.1 c
    rw [Function.leftInverse_invFun hφ p, sum_eq_single p (fun q _ hq => if_neg fun e => hq (hφ e)) (by simp), if_pos rfl]
  · exact (sum_eq_zero fun p _ => if_neg fun e => c (mem_image.2 ⟨p, mem_univ _, e⟩)).symm

/-- **The sums over the candidates at a vertex.** -/
lemma sum_cand [Nonempty B] (H : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (v : V) (K : R.Ty → B → ℝ) :
    ∑ e ∈ (sys R ν pt).cand v, (sys R ν pt).pi e * K e.1 (Function.invFun e.2.1 v) = ∑ t, ∑ p, R.qT t * prob ν (fun φ => φ p = v) * K t p := by
  classical
  unfold Sys.cand
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  have e1 : ∀ φ : Emb ν, (if v ∈ (sys R ν pt).verts (t, φ) then (sys R ν pt).pi (t, φ) * K t (Function.invFun φ.1 v) else 0) =
      ν φ * ∑ p, if φ.1 p = v then R.qT t * K t p else 0 := by
    intro φ
    rw [← sum_places (H.injective φ.1 φ.2) v fun p => R.qT t * K t p]
    change (if v ∈ univ.image φ.1 then R.qT t * ν φ.1 * K t (Function.invFun φ.1 v) else 0) = _
    split_ifs <;> ring
  rw [sum_congr rfl fun φ _ => e1 φ, sum_emb ν fun φ => ∑ p, if φ p = v then R.qT t * K t p else 0]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  unfold prob
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun φ _ => by split_ifs <;> ring

lemma sum_cand_one [Nonempty B] (H : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (v : V) :
    ∑ e ∈ (sys R ν pt).cand v, (sys R ν pt).pi e = ∑ t, ∑ p, R.qT t * prob ν (fun φ => φ p = v) := by
  have := sum_cand (R := R) H v fun _ _ => 1
  simpa only [mul_one] using this

/-- The load of a vertex. -/
lemma load_le [Nonempty B] (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (hn : 1 ≤ n) (ha : 0 ≤ a) (v : V) : ∑ e ∈ (sys R ν pt).cand v, (sys R ν pt).pi e ≤ 2 * Fintype.card B * (n : ℝ) ^ (-c₀) := by
  have M0 := H.M0
  rw [sum_cand_one L]
  calc _ ≤ ∑ t, ∑ _p : B, (R.qT t : ℝ) * (2 / M) := sum_le_sum fun t _ => sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (prob_image H L hn ha p v) (Nat.cast_nonneg _)
    _ = Fintype.card B * (2 / M) * ∑ t, (R.qT t : ℝ) := by
        simp only [sum_const, card_univ, nsmul_eq_mul]; rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    _ ≤ Fintype.card B * (2 / M) * ((n : ℝ) ^ (-c₀) * M) := mul_le_mul_of_nonneg_left P.load (by positivity)
    _ = _ := by field_simp

/-- The load of a pair of vertices. -/
lemma pair_le [Nonempty B] (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (hn : 1 ≤ n) (ha : 0 ≤ a) {v w : V} (hvw : v ≠ w) :
    ∑ e ∈ univ.filter (fun e => v ∈ (sys R ν pt).verts e ∧ w ∈ (sys R ν pt).verts e), (sys R ν pt).pi e ≤
      2 * Fintype.card B ^ 2 * (n : ℝ) ^ (-c₀) * (n : ℝ) ^ (-a) := by
  classical
  have M0 := H.M0
  have s0 : 0 < (n : ℝ) ^ (-a) := rpow_pos hn _
  rw [sum_filter, Fintype.sum_prod_type]
  have one : ∀ t, ∑ φ : Emb ν, (if v ∈ (sys R ν pt).verts (t, φ) ∧ w ∈ (sys R ν pt).verts (t, φ) then (sys R ν pt).pi (t, φ) else 0) ≤
      R.qT t * (Fintype.card B ^ 2 * ((n : ℝ) ^ (-a) * (2 / M))) := by
    intro t
    have e1 : ∀ φ : Emb ν, (if v ∈ (sys R ν pt).verts (t, φ) ∧ w ∈ (sys R ν pt).verts (t, φ) then (sys R ν pt).pi (t, φ) else 0) ≤
        ν φ * ∑ p, ∑ q, if p ≠ q ∧ φ.1 p = v ∧ φ.1 q = w then (R.qT t : ℝ) else 0 := by
      intro φ
      have nn0 : ∀ p q, 0 ≤ if p ≠ q ∧ φ.1 p = v ∧ φ.1 q = w then (R.qT t : ℝ) else 0 := fun p q => by split_ifs <;> positivity
      split_ifs with c
      · obtain ⟨p, -, hp⟩ := mem_image.1 c.1
        obtain ⟨q, -, hq⟩ := mem_image.1 c.2
        have hpq : p ≠ q := fun e => hvw (by rw [← hp, ← hq, e])
        change (R.qT t : ℝ) * ν φ.1 ≤ _
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (L.nonneg _)
        refine le_trans (le_of_eq (if_pos ⟨hpq, hp, hq⟩).symm) ((single_le_sum (fun q _ => nn0 p q) (mem_univ q)).trans
          (single_le_sum (f := fun p => ∑ q, if p ≠ q ∧ φ.1 p = v ∧ φ.1 q = w then (R.qT t : ℝ) else 0) (fun p _ => sum_nonneg fun q _ => nn0 p q) (mem_univ p)))
      · exact mul_nonneg (L.nonneg _) (sum_nonneg fun p _ => sum_nonneg fun q _ => nn0 p q)
    refine (sum_le_sum fun φ _ => e1 φ).trans ?_
    rw [sum_emb ν fun φ => ∑ p, ∑ q, if p ≠ q ∧ φ p = v ∧ φ q = w then (R.qT t : ℝ) else 0]
    have e2 : ∑ φ, ν φ * ∑ p, ∑ q, (if p ≠ q ∧ φ p = v ∧ φ q = w then (R.qT t : ℝ) else 0) =
        ∑ p, ∑ q, if p ≠ q then R.qT t * prob ν (fun φ => φ p = v ∧ φ q = w) else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      by_cases c : p ≠ q
      · rw [if_pos c]; unfold prob; rw [mul_sum]
        exact sum_congr rfl fun φ _ => by by_cases c' : φ p = v ∧ φ q = w <;> simp [c, c', mul_comm]
      · simp [c]
    rw [e2]
    calc _ ≤ ∑ _p : B, ∑ _q : B, (R.qT t : ℝ) * ((n : ℝ) ^ (-a) * (2 / M)) := sum_le_sum fun p _ => sum_le_sum fun q _ => by
          split_ifs with c
          · exact mul_le_mul_of_nonneg_left ((L.partner p q c v w).trans (mul_le_mul_of_nonneg_left (prob_image H L hn ha p v) s0.le)) (Nat.cast_nonneg _)
          · positivity
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  refine (sum_le_sum fun t _ => one t).trans ?_
  rw [← sum_mul]
  calc _ ≤ ((n : ℝ) ^ (-c₀) * M) * (Fintype.card B ^ 2 * ((n : ℝ) ^ (-a) * (2 / M))) := mul_le_mul_of_nonneg_right P.load (by positivity)
    _ = _ := by field_simp

/-! ## The number of candidates at a vertex -/

lemma deg_card (H : Frame a β D F nn n G d M pt i₀ j₀ I J) [DecidableRel G.Adj] (x : V) : #(univ.filter fun y => G.Adj x y) ≤ d := by
  rw [← H.regular x, Set.ncard_eq_toFinset_card' (G.neighborSet x)]
  exact card_le_card fun y hy => by simpa using hy

/-- All vertices of a copy are near each other. -/
lemma copy_near (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) {φ : B → V} (hφ : ν φ ≠ 0) (p q : B) :
    Realization.Families.Near G (Fintype.card B) (φ p) (φ q) := by
  classical
  set P : SimpleGraph B := SimpleGraph.fromRel Arc with hP
  have reach : ∀ p q, P.Reachable p q := by
    intro p q
    induction L.connected p q with
    | rel x y h =>
      by_cases c : x = y
      · rw [c]
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨c, .inl h⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨w, hw⟩ := (reach p q).exists_isPath
  let f : P →g G := ⟨φ, fun {x y} h => by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
    exacts [L.edge φ hφ _ _ h, (L.edge φ hφ _ _ h).symm]⟩
  exact ⟨w.map f, by rw [SimpleGraph.Walk.length_map]; exact hw.length_lt.le⟩

/-- The bound for the number of candidates at a vertex. -/
def cdeg (b T d : ℕ) : ℕ := T * (b * ((d + 1) ^ b) ^ b)

lemma cand_card [Nonempty B] (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (v : V) :
    #((sys R ν pt).cand v) ≤ cdeg (Fintype.card B) (Fintype.card R.Ty) d := by
  classical
  set bl := Realization.Families.ball G (Fintype.card B) v with hbl
  have hb : #bl ≤ (d + 1) ^ Fintype.card B := Realization.Families.card_ball (fun x => deg_card H x) _ v
  have sub : ((sys R ν pt).cand v).image (fun e => (e.1, e.2.1)) ⊆ (univ : Finset R.Ty) ×ˢ (Fintype.piFinset fun _ : B => bl) := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := mem_image.1 hz
    obtain ⟨p, -, hp⟩ := mem_image.1 (Sys.mem_cand.1 he)
    refine mem_product.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun q => Realization.Families.mem_ball.2 ?_⟩
    have := copy_near L e.2.2 p q
    rwa [hp] at this
  have inj : Function.Injective fun e : Cnd R ν => (e.1, e.2.1) := fun e f h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Subtype.ext h2)
  rw [← card_image_of_injective _ inj]
  refine (card_le_card sub).trans ?_
  rw [card_product, Fintype.card_piFinset, prod_const, card_univ, card_univ]
  unfold cdeg
  refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hb _).trans ?_)
  exact Nat.le_mul_of_pos_left _ Fintype.card_pos

/-! ## The free cells -/

lemma sum_roles (P : R.Good c₀ c₁ n M sB) (f : R.Cell → ℝ) : ∑ c, f c = ∑ t, ∑ p, f (R.role t p) + ∑ c, (by classical exact if R.Free c then f c else 0) := by
  classical
  have e1 : ∑ t, ∑ p, f (R.role t p) = ∑ c ∈ univ.filter (fun c => ¬ R.Free c), f c := by
    rw [← Fintype.sum_prod_type']
    refine sum_bij (fun z _ => R.role z.1 z.2) (fun z _ => ?_) (fun z _ z' _ h => ?_) (fun c hc => ?_) fun _ _ => rfl
    · exact mem_filter.2 ⟨mem_univ _, fun h => h z.1 z.2 rfl⟩
    · obtain ⟨h1, h2⟩ := P.inj _ _ _ _ h; exact Prod.ext h1 h2
    · have := (mem_filter.1 hc).2
      unfold Plan.Free at this
      push Not at this
      obtain ⟨t, p, h⟩ := this
      exact ⟨(t, p), mem_univ _, h⟩
  rw [e1, ← sum_filter, add_comm]
  exact (sum_filter_add_sum_filter_not univ R.Free f).symm

/-- The quotas of a part: roles and free cells. -/
lemma total_split (P : R.Good c₀ c₁ n M sB) (s : σ) : (∑ t, ∑ p, if sB p = s then (R.qT t : ℝ) else 0) + R.freeSum s = M := by
  classical
  have h1 := sum_roles P fun c => if R.side c = s then (R.q c : ℝ) else 0
  simp only [P.quota, P.side_role] at h1
  have h2 : ∑ c, (if R.side c = s then (R.q c : ℝ) else 0) = M := by
    rw [← P.total s]; push_cast; rw [sum_filter]
  rw [h2] at h1
  rw [h1]
  congr 1
  unfold Plan.freeSum
  exact sum_congr rfl fun c _ => by by_cases x : R.Free c <;> by_cases y : R.side c = s <;> simp [x, y]

lemma roles_le (P : R.Good c₀ c₁ n M sB) (s : σ) : (∑ t, ∑ p, if sB p = s then (R.qT t : ℝ) else 0) ≤ Fintype.card B * ((n : ℝ) ^ (-c₀) * M) := by
  refine le_trans (sum_le_sum fun t _ => sum_le_sum (g := fun _ => (R.qT t : ℝ)) fun p _ => ?_) ?_
  · split_ifs; exacts [le_rfl, Nat.cast_nonneg _]
  · simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left P.load (Nat.cast_nonneg _)

lemma freeSum_pos (P : R.Good c₀ c₁ n M sB) (M0 : (0 : ℝ) < M) (hs : 2 * Fintype.card B * (n : ℝ) ^ (-c₀) ≤ 1) (s : σ) : (M : ℝ) / 2 ≤ R.freeSum s := by
  have h1 := total_split P s
  have h2 := roles_le P s
  have h3 : Fintype.card B * ((n : ℝ) ^ (-c₀) * M) ≤ 1 / 2 * M := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) M0.le
  linarith

/-- **The system of the candidates is good.** -/
theorem sys_good [Nonempty B] (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (hn : 1 ≤ n) (ha : 0 ≤ a) (h1 : 8 * Fintype.card B ^ 2 * (n : ℝ) ^ (-c₀) ≤ 1) (h2 : 4 * Fintype.card B ^ 2 * (n : ℝ) ^ (-a) ≤ 1) :
    (sys R ν pt).Good (Fintype.card B) (cdeg (Fintype.card B) (Fintype.card R.Ty) d) (2 * Fintype.card B * (n : ℝ) ^ (-c₀)) ((n : ℝ) ^ (-a)) := by
  classical
  have M0 := H.M0
  have b1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have p0 : 0 < (n : ℝ) ^ (-c₀) := rpow_pos hn _
  have p1 : 0 < (n : ℝ) ^ (-a) := rpow_pos hn _
  have hs : 2 * Fintype.card B * (n : ℝ) ^ (-c₀) ≤ 1 := by nlinarith
  refine ⟨fun e => mul_nonneg (Nat.cast_nonneg _) (L.nonneg _), fun v c => ?_, fun v => ?_, fun e => card_image_le, fun e => univ_nonempty.image _,
    fun v => cand_card H L v, fun v => load_le H L P hn ha v, fun v w hvw => (pair_le H L P hn ha hvw).trans ?_, by linarith, h2, p1.le⟩
  · change 0 ≤ if R.Free c ∧ R.side c = pt v then (R.q c : ℝ) / R.freeSum (pt v) else 0
    have := freeSum_pos P M0 hs (pt v)
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · exact le_rfl
  · change ∑ c, (if R.Free c ∧ R.side c = pt v then (R.q c : ℝ) / R.freeSum (pt v) else 0) = 1
    have := freeSum_pos P M0 hs (pt v)
    have e : ∀ c, (if R.Free c ∧ R.side c = pt v then (R.q c : ℝ) / R.freeSum (pt v) else 0) =
        (if R.Free c ∧ R.side c = pt v then (R.q c : ℝ) else 0) / R.freeSum (pt v) := fun c => by split_ifs <;> simp
    rw [sum_congr rfl fun c _ => e c, ← sum_div]
    exact div_self (by linarith : (0 : ℝ) < R.freeSum (pt v)).ne'
  · exact mul_le_of_le_one_left p1.le (by nlinarith)

end

end

end Decomp.Place
