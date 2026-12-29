module

public import Decomp.Place.Relabel
public import Decomp.Place.MaskData

@[expose] public section

/-!
# From the final outcome to an exact placement
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset Realization

noncomputable section

variable {V σ B : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B] [Nonempty B]
  {a β D F C₁ c₀ c₁ : ℝ} {nn : ℕ → ℕ} {n d M : ℕ} {G : SimpleGraph V} {pt : V → σ} {i₀ j₀ : σ} {I J : Finset V}
  {Arc : B → B → Prop} {sB : B → σ} {ν : (B → V) → ℝ} {R : Plan σ B}

open Classical in
/-- The labels given by a family of copies, and by `f` elsewhere. -/
def labOf (K : Finset (Cnd R ν)) (f : V → R.Cell) (v : V) : R.Cell :=
  if H : ∃ e ∈ K, v ∈ vts e then R.role H.choose.1 (Function.invFun H.choose.2.1 v) else f v

lemma labOf_not {K : Finset (Cnd R ν)} {f : V → R.Cell} {v : V} (H : ¬ ∃ e ∈ K, v ∈ vts e) : labOf K f v = f v := dif_neg H

lemma labOf_mem (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) {K : Finset (Cnd R ν)} (hK : Pack K) {f : V → R.Cell} {e : Cnd R ν} (he : e ∈ K) (p : B) :
    labOf K f (e.2.1 p) = R.role e.1 p := by
  have H : ∃ e' ∈ K, e.2.1 p ∈ vts e' := ⟨e, he, mem_image_of_mem _ (mem_univ p)⟩
  unfold labOf
  rw [dif_pos H, hK _ H.choose_spec.1 e he _ H.choose_spec.2 (mem_image_of_mem _ (mem_univ p)), Function.leftInverse_invFun (L.injective _ e.2.2) p]

/-- The labels of an outcome. -/
lemma lab_eq (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) {h : SG R ν pt a c₀ n d} (ω : ((sys R ν pt).space h).Outcome) :
    Pack (univ.filter fun e : Cnd R ν => Sys.Kept ω e) ∧ Sys.lab ω = labOf (univ.filter fun e : Cnd R ν => Sys.Kept ω e) (Sys.fl ω) := by
  have pk : Pack (univ.filter fun e : Cnd R ν => Sys.Kept ω e) := fun e he f hf v h1 h2 => (mem_filter.1 he).2.unique (mem_filter.1 hf).2 h1 h2
  refine ⟨pk, funext fun v => ?_⟩
  by_cases H : ∃ e, Sys.Kept ω e ∧ v ∈ (sys R ν pt).verts e
  · obtain ⟨e, he, hv⟩ := H
    rw [Sys.lab_kept he hv]
    obtain ⟨p, -, rfl⟩ := mem_image.1 hv
    rw [labOf_mem L pk (mem_filter.2 ⟨mem_univ _, he⟩)]
    change R.role e.1 (Function.invFun e.2.1 (e.2.1 p)) = _
    rw [Function.leftInverse_invFun (L.injective _ e.2.2) p]
  · rw [Sys.lab_free H, labOf_not fun ⟨e, he, hv⟩ => H ⟨e, (mem_filter.1 he).2, hv⟩]

lemma labOf_role (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB) {K : Finset (Cnd R ν)} (hK : Pack K) {f : V → R.Cell}
    (hf : ∀ v, R.Free (f v)) {v : V} {t : R.Ty} {p : B} : labOf K f v = R.role t p ↔ ∃ e ∈ K, e.1 = t ∧ e.2.1 p = v := by
  constructor
  · intro h
    by_cases H : ∃ e ∈ K, v ∈ vts e
    · obtain ⟨e, he, hv⟩ := H
      obtain ⟨p', -, rfl⟩ := mem_image.1 hv
      rw [labOf_mem L hK he] at h
      obtain ⟨h1, h2⟩ := P.inj _ _ _ _ h
      exact ⟨e, he, h1, by rw [h2]⟩
    · rw [labOf_not H] at h
      exact absurd h.symm (hf v t p)
  · rintro ⟨e, he, rfl, rfl⟩
    exact labOf_mem L hK he p

/-- The cells of the roles have as many vertices as there are copies. -/
lemma labOf_count (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB) {K : Finset (Cnd R ν)} (hK : Pack K) {f : V → R.Cell}
    (hf : ∀ v, R.Free (f v)) (t : R.Ty) (p : B) : #(univ.filter fun v => labOf K f v = R.role t p) = #(ofTy K t) := by
  have : (univ.filter fun v => labOf K f v = R.role t p) = (ofTy K t).image fun e => e.2.1 p := by
    ext v
    rw [mem_filter, labOf_role L P hK hf, mem_image]
    simp only [mem_univ, true_and, ofTy, mem_filter, and_assoc]
  rw [this]
  exact card_image_of_injOn fun e he e' he' h => hK e (mem_filter.1 he).1 e' (mem_filter.1 he').1 (e.2.1 p) (mem_image_of_mem _ (mem_univ p))
    (by have h : e.2.1 p = e'.2.1 p := h; rw [h]; exact mem_image_of_mem _ (mem_univ p))

lemma labOf_side (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB) {K : Finset (Cnd R ν)} (hK : Pack K) {f : V → R.Cell}
    (hf : ∀ v, R.side (f v) = pt v) (v : V) : R.side (labOf K f v) = pt v := by
  by_cases H : ∃ e ∈ K, v ∈ vts e
  · obtain ⟨e, he, hv⟩ := H
    obtain ⟨p, -, rfl⟩ := mem_image.1 hv
    rw [labOf_mem L hK he, P.side_role, L.side _ e.2.2]
  · rw [labOf_not H, hf]

/-- Outcomes of positive weight have admissible free labels. -/
lemma fl_legal {h : SG R ν pt a c₀ n d} (ω : ((sys R ν pt).space h).Outcome) (hω : ((sys R ν pt).space h).weight ω ≠ 0) (v : V) :
    R.Free (Sys.fl ω v) ∧ R.side (Sys.fl ω v) = pt v := by
  have h1 : ((sys R ν pt).space h).p (Sys.iV h v) (ω (Sys.iV h v)) ≠ 0 := (prod_ne_zero_iff.1 hω) _ (mem_univ _)
  by_contra c
  refine h1 ?_
  change (sys R ν pt).fr v (Sys.fl ω v) = 0
  simp only [sys]
  exact if_neg c

/-- An embedding avoids every set which is not too large. -/
lemma exists_avoid (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (hn : 1 ≤ n) (ha : 0 ≤ a) (Z : Finset V)
    (hZ : (2 * Fintype.card B * #Z : ℝ) < M) : ∃ φ, ν φ ≠ 0 ∧ Disjoint (univ.image φ) Z := by
  classical
  have M0 := H.M0
  by_contra c
  push Not at c
  have h1 : (1 : ℝ) ≤ ∑ p : B, ∑ z ∈ Z, prob ν (fun φ => φ p = z) := by
    have pe : ∀ p z, prob ν (fun φ => φ p = z) = ∑ φ, if φ p = z then ν φ else 0 := fun p z => by
      unfold prob; exact sum_congr rfl fun φ _ => by congr
    rw [← L.sum_one]
    simp only [pe]
    rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
    refine sum_le_sum fun φ _ => ?_
    have nn0 : ∀ p, ∀ z ∈ Z, 0 ≤ if φ p = z then ν φ else 0 := fun p z _ => by split_ifs; exacts [L.nonneg φ, le_rfl]
    by_cases hφ : ν φ = 0
    · rw [hφ]; exact sum_nonneg fun p _ => sum_nonneg fun z hz => by split_ifs <;> exact le_rfl
    · obtain ⟨v, hv, hz⟩ := not_disjoint_iff.1 (c φ hφ)
      obtain ⟨p, -, rfl⟩ := mem_image.1 hv
      refine le_trans ?_ (single_le_sum (f := fun p => ∑ z ∈ Z, if φ p = z then ν φ else 0) (fun p _ => sum_nonneg (nn0 p)) (mem_univ p))
      refine le_trans ?_ (single_le_sum (nn0 p) hz)
      rw [if_pos rfl]
  have h2 : ∑ p : B, ∑ z ∈ Z, prob ν (fun φ => φ p = z) ≤ Fintype.card B * (#Z * (2 / M)) := by
    refine (sum_le_sum fun p _ => (sum_le_sum fun z _ => prob_image H L hn ha p z)).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, nsmul_eq_mul]
  have h3 : Fintype.card B * (#Z * (2 / M)) = (2 * Fintype.card B * #Z : ℝ) / M := by ring
  rw [h3] at h2
  have h4 := h1.trans h2
  rw [le_div_iff₀ M0, one_mul] at h4
  linarith

/-- The system of changes: sets of vertices which are far from each other. -/
structure Changes (b : ℕ) (bl : V → Finset V) (ch : Finset (Finset V)) (cell cell' : V → R.Cell) : Prop where
  card : ∀ W ∈ ch, #W ≤ b
  far : ∀ W ∈ ch, ∀ W' ∈ ch, W ≠ W' → ∀ u ∈ W, ∀ v ∈ W', v ∉ bl u
  cover : ∀ v, cell v ≠ cell' v → ∃ W ∈ ch, v ∈ W

/-- **From the final outcome to an exact placement.** `Dv` bounds the deviations of the counts, `Λ` the size of the balls. -/
theorem retouch (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    {h : SG R ν pt a c₀ n d} (hn : 1 ≤ n) (ha : 0 ≤ a) (ω : ((sys R ν pt).space h).Outcome) (hω : ((sys R ν pt).space h).weight ω ≠ 0)
    (bl : V → Finset V) {Λ Dv : ℕ} (sym : ∀ u v, u ∈ bl v ↔ v ∈ bl u) (hΛ : ∀ v, #(bl v) ≤ Λ) (self : ∀ v, v ∈ bl v) (Λ0 : 1 ≤ Λ)
    (hT : ∀ t, #(univ.filter fun e : Cnd R ν => Sys.Kept ω e ∧ e.1 = t) ≤ R.qT t + Dv ∧ R.qT t ≤ #(univ.filter fun e : Cnd R ν => Sys.Kept ω e ∧ e.1 = t) + Dv)
    (hC : ∀ c, R.Free c → #(univ.filter fun v => Sys.lab ω v = c) ≤ R.q c + Dv)
    (big : ∀ c, 3 * Fintype.card R.Cell * (Fintype.card R.Ty + 1) * (Dv + 1) * Fintype.card B * Λ ≤ R.q c)
    (room : (2 * Fintype.card B * (Fintype.card R.Ty * Dv * (Fintype.card B * Λ) + (∑ t, R.qT t + Fintype.card R.Ty * Dv) * Fintype.card B : ℕ) : ℝ) < M) :
    ∃ (cell : V → R.Cell) (K' : Finset (Cnd R ν)) (ch : Finset (Finset V)), Placed R pt ν cell (fun t => (ofTy K' t).image fun e => e.2.1) ∧ Pack K' ∧
      Changes (Fintype.card B) bl ch cell (Sys.lab ω) ∧ ∀ e ∈ K', Sys.Kept ω e ∨ vts e ∈ ch := by
  classical
  set b := Fintype.card B with hb
  have b1 : 1 ≤ b := Fintype.card_pos
  set T := Fintype.card R.Ty with hTc
  set K : Finset (Cnd R ν) := univ.filter fun e => Sys.Kept ω e with hK
  obtain ⟨pk, lk⟩ := lab_eq L ω
  have ft : ∀ t, ofTy K t = univ.filter fun e : Cnd R ν => Sys.Kept ω e ∧ e.1 = t := fun t => by rw [hK]; unfold ofTy; rw [filter_filter]
  have legal := fl_legal ω hω
  have cellpos : ∀ c : R.Cell, 1 ≤ Fintype.card R.Cell := fun c => Fintype.card_pos_iff.2 ⟨c⟩
  -- the copies
  have Kc : #K ≤ ∑ t, R.qT t + T * Dv := by
    have : #K = ∑ t, #(ofTy K t) := card_eq_sum_card_fiberwise fun e _ => mem_univ e.1
    rw [this]
    calc _ ≤ ∑ t, (R.qT t + Dv) := sum_le_sum fun t _ => by rw [ft]; exact (hT t).1
      _ = _ := by rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
  obtain ⟨Rem, Add, r1, r2, r3, r4, r5, r6⟩ := retouch_copies bl (dev := T * Dv) sym hΛ self K pk
    (by
      calc _ ≤ ∑ _t : R.Ty, Dv := sum_le_sum fun t _ => by have := hT t; rw [← ft] at this; omega
        _ = _ := by rw [sum_const, card_univ, smul_eq_mul])
    (fun t => by
      obtain ⟨p⟩ := ‹Nonempty B›
      have h1 := big (R.role t p)
      rw [P.quota] at h1
      refine lt_of_lt_of_le ?_ h1
      have h2 := cellpos (R.role t p)
      calc T * Dv * (b * Λ) < 3 * 1 * (T + 1) * (Dv + 1) * b * Λ := by nlinarith [Nat.mul_pos b1 Λ0, Nat.zero_le (T * Dv), Nat.zero_le (T * Dv * (b * Λ)), Nat.zero_le (T * (b * Λ)), Nat.zero_le (Dv * (b * Λ))]
        _ ≤ _ := by gcongr)
    (fun Z hZ => exists_avoid H L hn ha Z (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hZ.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ Kc) _))) (by positivity)) room))
  set K' := (K \ Rem) ∪ Add with hK'
  set TA := occ (Rem ∪ Add) with hTA
  have TAc : #TA ≤ T * Dv * b := (occ_card _).trans (Nat.mul_le_mul_right _ r5)
  set lab₁ := labOf K' (Sys.fl ω) with hlab₁
  -- outside of the changed copies nothing changes
  have same : ∀ v ∉ TA, lab₁ v = Sys.lab ω v := by
    intro v hv
    have out : ∀ e ∈ Rem ∪ Add, v ∉ vts e := fun e he hv' => hv (mem_biUnion.2 ⟨e, he, hv'⟩)
    rw [lk]
    by_cases Q : ∃ e ∈ K, v ∈ vts e
    · obtain ⟨e, he, hv'⟩ := Q
      have he' : e ∈ K' := mem_union_left _ (mem_sdiff.2 ⟨he, fun c => out e (mem_union_left _ c) hv'⟩)
      obtain ⟨p, -, rfl⟩ := mem_image.1 hv'
      rw [labOf_mem L pk he, hlab₁, labOf_mem L r3 he']
    · rw [labOf_not Q]
      refine labOf_not fun ⟨e, he, hv'⟩ => ?_
      rcases mem_union.1 he with c | c
      · exact Q ⟨e, (mem_sdiff.1 c).1, hv'⟩
      · exact out e (mem_union_right _ c) hv'
  have cr : ∀ t p, #(univ.filter fun v => lab₁ v = R.role t p) = R.q (R.role t p) := fun t p => by
    rw [P.quota, ← r4 t]; exact labOf_count L P r3 (fun v => (legal v).1) t p
  -- the free cells
  have cf : ∀ c, #(univ.filter fun v => lab₁ v = c) - R.q c ≤ Dv + T * Dv * b := by
    intro c
    by_cases fc : R.Free c
    · have sub : (univ.filter fun v => lab₁ v = c) ⊆ (univ.filter fun v => Sys.lab ω v = c) ∪ TA := by
        intro v hv
        by_cases q : v ∈ TA
        · exact mem_union_right _ q
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by rw [← same v q]; exact (mem_filter.1 hv).2⟩)
      have h1 := (card_le_card sub).trans (card_union_le _ _)
      have h2 := hC c fc
      omega
    · unfold Plan.Free at fc
      push Not at fc
      obtain ⟨t, p, rfl⟩ := fc
      rw [cr]; omega
  obtain ⟨cell, Xs, x1, x2, x3, x4, x5, x6⟩ := relabel pt R.side R.q lab₁ (labOf_side L P r3 fun v => (legal v).2) (fun s => (H.part s).trans (P.total s).symm) bl sym hΛ self
    (TA.biUnion bl) (dev := Fintype.card R.Cell * (Dv + T * Dv * b))
    (by
      calc _ ≤ ∑ _c : R.Cell, (Dv + T * Dv * b) := sum_le_sum fun c _ => cf c
        _ = _ := by rw [sum_const, card_univ, smul_eq_mul])
    (fun c => by
      refine le_trans ?_ (big c)
      have h1 : #(TA.biUnion bl) ≤ T * Dv * b * Λ := (card_biUnion_le_card_mul _ _ _ fun v _ => hΛ v).trans (Nat.mul_le_mul_right _ TAc)
      have h2 := cellpos c
      set Cc := Fintype.card R.Cell
      calc Cc * (Dv + T * Dv * b) * Λ + #(TA.biUnion bl) ≤ Cc * (Dv + T * Dv * b) * Λ + Cc * (T * Dv * b * Λ) :=
            Nat.add_le_add_left (h1.trans (Nat.le_mul_of_pos_left _ h2)) _
        _ = Cc * ((Dv + T * Dv * b + T * Dv * b) * Λ) := by ring
        _ ≤ Cc * ((3 * (T + 1) * (Dv + 1) * b) * Λ) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
            nlinarith [Nat.zero_le (T * Dv * b), Nat.mul_le_mul_left Dv b1, Nat.zero_le (T * b), Nat.zero_le (Dv * b)]
        _ = _ := by ring)
  have notrole : ∀ v ∈ Xs, R.Free (lab₁ v) ∧ R.Free (cell v) := fun v hv => by
    obtain ⟨a1, a2⟩ := x5 v hv
    exact ⟨fun t p e => a1 (by rw [← e]; exact cr t p), fun t p e => a2 (by rw [← e]; exact cr t p)⟩
  have ccopy : ∀ e ∈ K', ∀ p, cell (e.2.1 p) = R.role e.1 p := by
    intro e he p
    have e1 : lab₁ (e.2.1 p) = R.role e.1 p := labOf_mem L r3 he p
    rw [x3 _ fun c => (notrole _ c).1 _ _ e1.symm, e1]
  refine ⟨cell, K', (Rem ∪ Add).image vts ∪ Xs.image fun v => {v}, ⟨x1, x2, fun t => ?_, fun t φ hφ => ?_, fun t φ hφ p => ?_, fun x t p hx => ?_, fun t t' φ hφ φ' hφ' p p' hp => ?_⟩, r3,
    ⟨fun W hW => ?_, fun W hW W' hW' hne u hu v hv => ?_, fun v hv => ?_⟩, fun e he => ?_⟩
  · rw [← r4 t]
    exact card_image_of_injOn fun e he e' he' q => Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm) (Subtype.ext q)
  · obtain ⟨e, -, rfl⟩ := mem_image.1 hφ; exact e.2.2
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hφ
    rw [ccopy e (mem_filter.1 he).1, (mem_filter.1 he).2]
  · have hX : x ∉ Xs := fun c => (notrole x c).2 t p hx.symm
    rw [x3 x hX] at hx
    obtain ⟨e, he, h1, h2⟩ := (labOf_role L P r3 fun v => (legal v).1).1 hx
    exact ⟨e.2.1, mem_image.2 ⟨e, mem_filter.2 ⟨he, h1⟩, rfl⟩, h2⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hφ
    obtain ⟨e', he', rfl⟩ := mem_image.1 hφ'
    have := r3 e (mem_filter.1 he).1 e' (mem_filter.1 he').1 _ (mem_image_of_mem _ (mem_univ p)) (by rw [hp]; exact mem_image_of_mem _ (mem_univ p'))
    exact ⟨by rw [← (mem_filter.1 he).2, ← (mem_filter.1 he').2, this], by rw [this]⟩
  · rcases mem_union.1 hW with q | q
    · obtain ⟨e, -, rfl⟩ := mem_image.1 q; exact card_image_le
    · obtain ⟨v, -, rfl⟩ := mem_image.1 q; rw [card_singleton]; exact b1
  · have cross : ∀ e ∈ Rem ∪ Add, ∀ x ∈ Xs, ∀ y ∈ vts e, x ∉ bl y := fun e he x hx y hy c =>
      disjoint_left.1 x4 hx (mem_biUnion.2 ⟨y, mem_biUnion.2 ⟨e, he, hy⟩, c⟩)
    rcases mem_union.1 hW with q | q <;> rcases mem_union.1 hW' with q' | q'
    · obtain ⟨e, he, rfl⟩ := mem_image.1 q
      obtain ⟨e', he', rfl⟩ := mem_image.1 q'
      exact r6 e he e' he' (fun c => hne (by rw [c])) u hu v hv
    · obtain ⟨e, he, rfl⟩ := mem_image.1 q
      obtain ⟨x, hx, rfl⟩ := mem_image.1 q'
      rw [mem_singleton] at hv; subst hv
      exact cross e he v hx u hu
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 q
      obtain ⟨e', he', rfl⟩ := mem_image.1 q'
      rw [mem_singleton] at hu; subst hu
      exact fun c => cross e' he' u hx v hv ((sym _ _).1 c)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 q
      obtain ⟨y, hy, rfl⟩ := mem_image.1 q'
      rw [mem_singleton] at hu hv; subst hu; subst hv
      exact x6 u hx v hy fun c => hne (by rw [c])
  · by_cases q : v ∈ Xs
    · exact ⟨{v}, mem_union_right _ (mem_image.2 ⟨v, q, rfl⟩), mem_singleton_self v⟩
    · by_cases q' : v ∈ TA
      · obtain ⟨e, he, hv'⟩ := mem_biUnion.1 q'
        exact ⟨vts e, mem_union_left _ (mem_image.2 ⟨e, he, rfl⟩), hv'⟩
      · exact absurd ((x3 v q).trans (same v q')) hv
  · rcases mem_union.1 he with q | q
    · exact .inl (mem_filter.1 (mem_sdiff.1 q).1).2
    · exact .inr (mem_union_left _ (mem_image.2 ⟨e, mem_union_right _ q, rfl⟩))

end

end Decomp.Place
