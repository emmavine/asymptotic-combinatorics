module

public import Decomp.Place.MaskData

@[expose] public section

/-!
# The energy of the edges of the copies
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset Matrix ArcMarginals Realization Decomp.Sector Decomp.Mask
open Realization.Slicing hiding ind

noncomputable section

variable {V σ B : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B] [Nonempty B]
  {a β D F C₁ c₀ c₁ A p₀ pₛ : ℝ} {nn : ℕ → ℕ} {n d M : ℕ} {G : SimpleGraph V} {pt : V → σ} {i₀ j₀ : σ} {I J : Finset V}
  {Arc : B → B → Prop} {sB : B → σ} {ν : (B → V) → ℝ} {R : Plan σ B}

/-- The value of a function on the row of a vertex, `0` if there is none. -/
def gr (g : I ⊕ J → ℝ) (v : V) : ℝ := if h : v ∈ I then g (.inl ⟨v, h⟩) else 0

/-- The value of a function on the column of a vertex, `0` if there is none. -/
def gc (g : I ⊕ J → ℝ) (v : V) : ℝ := if h : v ∈ J then g (.inr ⟨v, h⟩) else 0

/-- The linear form `g ↦ gr g v - gc g w`. -/
def lf (v w : V) (z : I ⊕ J) : ℝ := Sum.elim (fun x : I => if (x : V) = v then 1 else 0) (fun y : J => if (y : V) = w then -1 else 0) z

lemma lf_dot (v w : V) (g : I ⊕ J → ℝ) : lf v w ⬝ᵥ g = gr g v - gc g w := by
  unfold dotProduct lf gr gc
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, neg_mul]
  have h1 : ∑ x : I, (if (x : V) = v then g (.inl x) else 0) = if h : v ∈ I then g (.inl ⟨v, h⟩) else 0 := by
    split_ifs with h
    · rw [sum_eq_single (⟨v, h⟩ : I) (fun x _ hx => if_neg fun e => hx (Subtype.ext e)) (by simp), if_pos rfl]
    · exact sum_eq_zero fun x _ => by rw [if_neg]; rintro rfl; exact h x.2
  have h2 : ∑ y : J, (if (y : V) = w then -g (.inr y) else 0) = -if h : w ∈ J then g (.inr ⟨w, h⟩) else 0 := by
    split_ifs with h
    · rw [sum_eq_single (⟨w, h⟩ : J) (fun x _ hx => if_neg fun e => hx (Subtype.ext e)) (by simp), if_pos rfl]
    · rw [neg_zero]; exact sum_eq_zero fun x _ => by rw [if_neg]; rintro rfl; exact h x.2
  rw [h1, h2, sub_eq_add_neg]

/-- The energy of the edges of one copy, for the triples in `Q`. -/
def cen (Q : Finset (R.Ty × B × B)) (t : R.Ty) (φ : B → V) (g : I ⊕ J → ℝ) : ℝ :=
  ∑ z ∈ Q.filter (fun z => z.1 = t), (gr g (φ z.2.1) - gc g (φ z.2.2)) ^ 2

lemma cen_nonneg (Q : Finset (R.Ty × B × B)) (t : R.Ty) (φ : B → V) (g : I ⊕ J → ℝ) : 0 ≤ cen Q t φ g := sum_nonneg fun _ _ => sq_nonneg _

/-- The form of a candidate. -/
def cform (Q : Finset (R.Ty × B × B)) (t : R.Ty) (φ : B → V) (c : ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  ∑ z ∈ Q.filter (fun z => z.1 = t), c • vecMulVec (lf (φ z.2.1) (φ z.2.2)) (lf (φ z.2.1) (φ z.2.2))

lemma qf_cform (Q : Finset (R.Ty × B × B)) (t : R.Ty) (φ : B → V) (c : ℝ) (g : I ⊕ J → ℝ) : qf (cform Q t φ c) g = c * cen Q t φ g := by
  unfold cform cen qf
  rw [Matrix.sum_mulVec, dotProduct_sum, mul_sum]
  exact sum_congr rfl fun z _ => by rw [quad_smul_vec, lf_dot]

lemma cform_psd (Q : Finset (R.Ty × B × B)) (t : R.Ty) (φ : B → V) {c : ℝ} (hc : 0 ≤ c) : (cform (I := I) (J := J) Q t φ c).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun z _ => ?_
  have := posSemidef_vecMulVec_self_star (lf (φ z.2.1) (φ z.2.2) : I ⊕ J → ℝ)
  rw [star_trivial] at this
  exact this.smul hc

/-- The places of the vertices of a set. -/
def pls (I J : Finset V) (W : Finset V) : Finset (I ⊕ J) := univ.filter fun z => vx z ∈ W

lemma pls_card (W : Finset V) : #(pls I J W) ≤ 2 * #W := by
  have sub : pls I J W ⊆ W.biUnion fun v => univ.filter fun z => vx z = v := fun z hz =>
    mem_biUnion.2 ⟨vx z, (mem_filter.1 hz).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 2 fun v _ => vx_two univ v).trans (le_of_eq (Nat.mul_comm _ _)))

lemma gr_sq (g : I ⊕ J → ℝ) {W : Finset V} {v : V} (hv : v ∈ W) : gr g v ^ 2 ≤ ∑ z ∈ pls I J W, g z ^ 2 := by
  unfold gr
  split_ifs with h
  · exact single_le_sum (f := fun z => g z ^ 2) (fun _ _ => sq_nonneg _) (mem_filter.2 ⟨mem_univ (.inl ⟨v, h⟩ : I ⊕ J), hv⟩)
  · rw [zero_pow two_ne_zero]; exact sum_nonneg fun _ _ => sq_nonneg _

lemma gc_sq (g : I ⊕ J → ℝ) {W : Finset V} {v : V} (hv : v ∈ W) : gc g v ^ 2 ≤ ∑ z ∈ pls I J W, g z ^ 2 := by
  unfold gc
  split_ifs with h
  · exact single_le_sum (f := fun z => g z ^ 2) (fun _ _ => sq_nonneg _) (mem_filter.2 ⟨mem_univ (.inr ⟨v, h⟩ : I ⊕ J), hv⟩)
  · rw [zero_pow two_ne_zero]; exact sum_nonneg fun _ _ => sq_nonneg _

/-- The energy of one copy is bounded by the mass on its places. -/
lemma cen_le (Q : Finset (R.Ty × B × B)) (t : R.Ty) (φ : B → V) (g : I ⊕ J → ℝ) :
    cen Q t φ g ≤ 4 * Fintype.card B ^ 2 * ∑ z ∈ pls I J (univ.image φ), g z ^ 2 := by
  set S := ∑ z ∈ pls I J (univ.image φ), g z ^ 2 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have c1 : #(Q.filter fun z => z.1 = t) ≤ Fintype.card B ^ 2 := by
    refine (card_le_card_of_injOn (t := (univ : Finset (B × B))) (fun z => z.2) (fun _ _ => mem_univ _) fun z hz z' hz' e => ?_).trans
      (by rw [card_univ, Fintype.card_prod, sq])
    exact Prod.ext ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm) e
  unfold cen
  calc _ ≤ ∑ _z ∈ Q.filter (fun z => z.1 = t), 4 * S := sum_le_sum fun z _ => by
        have h1 := gr_sq g (mem_image_of_mem φ (mem_univ z.2.1))
        have h2 := gc_sq g (mem_image_of_mem φ (mem_univ z.2.2))
        nlinarith [sq_nonneg (gr g (φ z.2.1) + gc g (φ z.2.2))]
    _ = #(Q.filter fun z => z.1 = t) * (4 * S) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card B ^ 2 : ℕ) * (4 * S) := mul_le_mul_of_nonneg_right (by exact_mod_cast c1) (by positivity)
    _ = _ := by push_cast; ring

/-- **The forms of the candidates are local forms.** -/
theorem local_copies (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (P : R.Good c₀ c₁ n M sB) (N : Num (Fintype.card B) a F c₀ c₁ n) (hF : 0 ≤ F)
    (hc₁ : 0 ≤ c₁) (h : SG R ν pt a c₀ n d) (Q : Finset (R.Ty × B × B)) :
    LocalForms (readE (Fintype.card B) F c₁) n ((sys R ν pt).space h) (fun (e : Cnd R ν) ω => cform (I := I) (J := J) Q e.1 e.2.1 (Sys.kp ω e))
      (fun e => pls I J (univ.image e.2.1)) fun e => (insert e ((sys R ν pt).nb e)).image (Sys.iC h) := by
  classical
  have n1 : 1 ≤ n := by have := N.n4; omega
  have r4 : (4 : ℝ) ≤ n := by exact_mod_cast N.n4
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  obtain ⟨-, -, q3⟩ := poly_le H P N hF hc₁
  have cE := candE_nonneg (Fintype.card B) hF hc₁
  have hb : (Fintype.card B : ℝ) ≤ n := by exact_mod_cast N.bn
  have b1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have up : (1 + dg R d * Fintype.card B : ℝ) ≤ (n : ℝ) ^ readE (Fintype.card B) F c₁ := q3.trans (rpow_mono n1 (by unfold readE; linarith))
  have nbc : ∀ e : Cnd R ν, (#(insert e ((sys R ν pt).nb e)) : ℝ) ≤ (n : ℝ) ^ readE (Fintype.card B) F c₁ := fun e => by
    refine le_trans ?_ up
    have := (card_insert_le e ((sys R ν pt).nb e)).trans (Nat.add_le_add_right (h.nb_card e) 1)
    calc _ ≤ ((Fintype.card B * dg R d + 1 : ℕ) : ℝ) := Nat.cast_le.2 this
      _ = _ := by push_cast; ring
  have big : (n : ℝ) * n * n ≤ (n : ℝ) ^ readE (Fintype.card B) F c₁ := by
    have : (n : ℝ) * n * n = (n : ℝ) ^ (1 + 1 + 1 : ℝ) := by simp only [Real.rpow_add r0, Real.rpow_one]
    rw [this]; refine rpow_mono n1 ?_; unfold readE; linarith
  refine ⟨fun e ω => cform_psd _ _ _ (Sys.kp0 ω e), fun e ω η H' => ?_, ⟨fun e => ?_, fun i => ?_⟩, fun e ω g => ?_, fun e => ?_, fun z => ?_⟩
  · have : Sys.kp ω e = Sys.kp η e := Sys.kp_dep e ω η H'
    simp only [this]
  · exact (Nat.cast_le.2 card_image_le).trans (nbc e)
  · rcases Sys.var_cases i with ⟨f, rfl⟩ | ⟨v, rfl⟩
    · refine le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_)) (nbc f)
      obtain ⟨g, hg, hgf⟩ := mem_image.1 (mem_filter.1 he).2
      rw [Sys.iC_inj] at hgf; subst hgf
      rcases mem_insert.1 hg with rfl | hg
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (Sys.nb_comm.1 hg)
    · refine le_trans (le_of_eq ?_) (pp _).le
      rw [Nat.cast_eq_zero, card_eq_zero]
      refine filter_eq_empty_iff.2 fun e _ he => ?_
      obtain ⟨g, _, hgf⟩ := mem_image.1 he
      exact Sys.iC_ne_iV g v hgf
  · rw [qf_cform]
    have S0 : 0 ≤ ∑ z ∈ pls I J (univ.image e.2.1), g z ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have k1 : Sys.kp ω e ≤ 1 := by rcases Sys.kp01 ω e with c | c <;> rw [c]; norm_num
    refine (mul_le_of_le_one_left (cen_nonneg _ _ _ _) k1).trans ((cen_le _ _ _ _).trans (mul_le_mul_of_nonneg_right (le_trans ?_ big) S0))
    calc _ ≤ (n : ℝ) * n ^ 2 := by gcongr
      _ = _ := by ring
  · refine (Nat.cast_le.2 ((pls_card _).trans (Nat.mul_le_mul_left 2 card_image_le))).trans (le_trans ?_ big)
    rw [card_univ]; push_cast; nlinarith
  · have sub : (univ.filter fun e : Cnd R ν => z ∈ pls I J (univ.image e.2.1)) ⊆ (sys R ν pt).cand (vx z) := by
      intro e he
      have h1 : z ∈ pls I J (univ.image e.2.1) := (mem_filter.1 he).2
      have h2 : vx z ∈ univ.image e.2.1 := (mem_filter.1 h1).2
      exact Sys.mem_cand.2 h2
    refine le_trans (Nat.cast_le.2 ((card_le_card sub).trans (h.deg (vx z)))) (le_trans ?_ up)
    nlinarith [Nat.cast_nonneg (α := ℝ) (dg R d)]

/-- **The mean energy.** -/
theorem mean_energy (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (h : SG R ν pt a c₀ n d)
    {Q : Finset (R.Ty × B × B)} (hQ : ArcSet R Arc sB i₀ j₀ Q) (g : I ⊕ J → ℝ) :
    ∑ e : Cnd R ν, ((sys R ν pt).space h).expect (fun ω => qf (cform (I := I) (J := J) Q e.1 e.2.1 (Sys.kp ω e)) g) ≤
      C₁ * (∑ z ∈ Q, (R.qT z.1 : ℝ)) / M * En (blk G d I J) g := by
  classical
  have M0 := H.M0
  have e1 : ∀ e : Cnd R ν, ((sys R ν pt).space h).expect (fun ω => qf (cform (I := I) (J := J) Q e.1 e.2.1 (Sys.kp ω e)) g) = ν e.2.1 * (R.qT e.1 * cen Q e.1 e.2.1 g) := by
    intro e
    simp only [qf_cform]
    have : (fun ω : ((sys R ν pt).space h).Outcome => Sys.kp ω e * cen Q e.1 e.2.1 g) = fun ω => cen Q e.1 e.2.1 g * Sys.kp ω e := funext fun _ => mul_comm _ _
    rw [this, ExpectTools.expect_const_mul'', Sys.expect_kp h e]
    change cen Q e.1 e.2.1 g * (R.qT e.1 * ν e.2.1) = _
    ring
  rw [sum_congr rfl fun e _ => e1 e, Fintype.sum_prod_type]
  have e2 : ∀ t, ∑ φ : Emb ν, ν φ.1 * (R.qT t * cen Q t φ.1 g) = ∑ z ∈ Q.filter (fun z => z.1 = t), R.qT z.1 * ∑ φ, ν φ * (gr g (φ z.2.1) - gc g (φ z.2.2)) ^ 2 := by
    intro t
    rw [sum_emb ν fun φ => R.qT t * cen Q t φ g]
    unfold cen
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z hz => sum_congr rfl fun φ _ => by rw [(mem_filter.1 hz).2]; ring
  rw [sum_congr rfl fun t _ => e2 t]
  have e3 : ∑ t, ∑ z ∈ Q.filter (fun z => z.1 = t), R.qT z.1 * ∑ φ, ν φ * (gr g (φ z.2.1) - gc g (φ z.2.2)) ^ 2 =
      ∑ z ∈ Q, R.qT z.1 * ∑ φ, ν φ * (gr g (φ z.2.1) - gc g (φ z.2.2)) ^ 2 := sum_fiberwise _ _ _
  rw [e3]
  have one : ∀ z ∈ Q, ∑ φ, ν φ * (gr g (φ z.2.1) - gc g (φ z.2.2)) ^ 2 ≤ C₁ / M * En (blk G d I J) g := by
    intro z hz
    have a1 : ∀ φ, ν φ * (gr g (φ z.2.1) - gc g (φ z.2.2)) ^ 2 =
        ∑ x : I, ∑ y : J, (if φ z.2.1 = x ∧ φ z.2.2 = y then ν φ else 0) * (g (.inl x) - g (.inr y)) ^ 2 := by
      intro φ
      by_cases c : ν φ = 0
      · simp [c]
      have hx : φ z.2.1 ∈ I := (H.mem_I _).2 ((L.side φ c _).trans (hQ.row z hz))
      have hy : φ z.2.2 ∈ J := (H.mem_J _).2 ((L.side φ c _).trans (hQ.col z hz))
      rw [sum_eq_single (⟨_, hx⟩ : I) (fun x _ hx' => sum_eq_zero fun y _ => by rw [if_neg fun e => hx' (Subtype.ext e.1.symm), zero_mul]) (by simp),
        sum_eq_single (⟨_, hy⟩ : J) (fun y _ hy' => by rw [if_neg fun e => hy' (Subtype.ext e.2.symm), zero_mul]) (by simp), if_pos ⟨rfl, rfl⟩]
      unfold gr gc
      rw [dif_pos hx, dif_pos hy]
    rw [sum_congr rfl fun φ _ => a1 φ, sum_comm]
    unfold En
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← sum_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    suffices key : prob ν (fun φ => φ z.2.1 = x ∧ φ z.2.2 = y) ≤ C₁ / M * walkMatrix G d x y by
      refine le_trans (le_of_eq ?_) key
      unfold prob; congr!
    by_cases c : G.Adj x y
    · have w : walkMatrix G d x y = (d : ℝ)⁻¹ := by unfold walkMatrix; exact if_pos c
      have d0 : (0 : ℝ) < d := by exact_mod_cast H.deg_pos
      rw [w, show C₁ / M * (d : ℝ)⁻¹ = C₁ / (M * d) by field_simp]
      rcases hQ.arc z hz with h | h
      · exact L.arcs _ _ h x y
      · refine le_trans (le_of_eq ?_) (L.arcs _ _ h y x)
        exact congrArg (prob ν) (funext fun φ => propext and_comm)
    · have w : walkMatrix G d x y = 0 := by unfold walkMatrix; exact if_neg c
      rw [w, mul_zero]
      refine le_of_eq (sum_eq_zero fun φ _ => ?_)
      split_ifs with h
      · by_contra e
        refine c ?_
        rw [← h.1, ← h.2]
        rcases hQ.arc z hz with h | h
        exacts [L.edge φ e _ _ h, (L.edge φ e _ _ h).symm]
      · rfl
  refine (sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (one z hz) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  rw [← sum_mul]; ring

open Classical in
/-- The energy of the edges of a family of copies. -/
lemma En_copyEdges (copies : R.Ty → Finset (B → V)) (Q : Finset (R.Ty × B × B)) (hsub : ∀ t, ∀ φ ∈ copies t, ∀ z ∈ Q, z.1 = t → φ z.2.1 ∈ I ∧ φ z.2.2 ∈ J)
    (g : I ⊕ J → ℝ) : En (copyEdges I J copies Q) g ≤ ∑ t, ∑ φ ∈ copies t, cen Q t φ g := by
  have e1 : ∑ t, ∑ φ ∈ copies t, cen Q t φ g = ∑ z ∈ Q, ∑ φ ∈ copies z.1, (gr g (φ z.2.1) - gc g (φ z.2.2)) ^ 2 := by
    rw [← sum_fiberwise Q (fun z => z.1)]
    refine sum_congr rfl fun t _ => ?_
    unfold cen
    rw [sum_comm]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2]
  rw [e1]
  have a1 : ∀ z ∈ Q, ∀ φ ∈ copies z.1, (gr g (φ z.2.1) - gc g (φ z.2.2)) ^ 2 =
      ∑ x : I, ∑ y : J, (if φ z.2.1 = x ∧ φ z.2.2 = y then 1 else 0) * (g (.inl x) - g (.inr y)) ^ 2 := by
    intro z hz φ hφ
    obtain ⟨hx, hy⟩ := hsub _ φ hφ z hz rfl
    rw [sum_eq_single (⟨_, hx⟩ : I) (fun x _ hx' => sum_eq_zero fun y _ => by rw [if_neg fun e => hx' (Subtype.ext e.1.symm), zero_mul]) (by simp),
      sum_eq_single (⟨_, hy⟩ : J) (fun y _ hy' => by rw [if_neg fun e => hy' (Subtype.ext e.2.symm), zero_mul]) (by simp), if_pos ⟨rfl, rfl⟩, one_mul]
    unfold gr gc
    rw [dif_pos hx, dif_pos hy]
  rw [sum_congr rfl fun z hz => sum_congr rfl fun φ hφ => a1 z hz φ hφ]
  have e2 : ∑ z ∈ Q, ∑ φ ∈ copies z.1, ∑ x : I, ∑ y : J, (if φ z.2.1 = x ∧ φ z.2.2 = y then (1 : ℝ) else 0) * (g (.inl x) - g (.inr y)) ^ 2 =
      ∑ x : I, ∑ y : J, (∑ z ∈ Q, ∑ φ ∈ copies z.1, if φ z.2.1 = x ∧ φ z.2.2 = y then (1 : ℝ) else 0) * (g (.inl x) - g (.inr y)) ^ 2 := by
    simp only [sum_mul]
    rw [sum_congr rfl fun z _ => sum_comm, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl fun z _ => sum_comm, sum_comm]
  rw [e2]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have nn0 : ∀ z ∈ Q, 0 ≤ ∑ φ ∈ copies z.1, if φ z.2.1 = x ∧ φ z.2.2 = y then (1 : ℝ) else 0 := fun z _ => sum_nonneg fun φ _ => by split_ifs <;> norm_num
  unfold copyEdges
  split_ifs with c
  · obtain ⟨z, hz, φ, hφ, h⟩ := c
    refine le_trans ?_ (single_le_sum nn0 hz)
    exact (if_pos h).symm.le.trans (single_le_sum (f := fun φ : B → V => if φ z.2.1 = x ∧ φ z.2.2 = y then (1 : ℝ) else 0) (fun φ _ => by split_ifs <;> norm_num) hφ)
  · exact sum_nonneg nn0

end

end Decomp.Place
