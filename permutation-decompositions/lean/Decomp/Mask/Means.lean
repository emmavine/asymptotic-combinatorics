module

public import Decomp.Mask.Tests

@[expose] public section

/-!
# Slow functions: initial means, and the final outcome before any change

The two families of forms: `Y x y ξ_x ξ_y (g_x - g_y) ^ 2` for the entries, and `K_x(g) ^ 2` for the places.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Mask

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Witness Decomp.Sector
open Realization.Slicing hiding ind

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {P : FinProd}
  {act : P.Outcome → Finset (α ⊕ β)} {reads : α ⊕ β → Finset P.ι}

/-- The difference of two coordinates. -/
def dif (x y : α ⊕ β) : α ⊕ β → ℝ := Pi.single x 1 - Pi.single y 1

lemma dif_dot (x y : α ⊕ β) (g : α ⊕ β → ℝ) : dif x y ⬝ᵥ g = g x - g y := by
  unfold dif; rw [sub_dotProduct, single_one_dotProduct, single_one_dotProduct]

/-- The form of an entry. -/
def edgeForm (Y : α → β → ℝ) (S : Finset (α ⊕ β)) (e : α × β) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  cut Y S e.1 e.2 • vecMulVec (dif (.inl e.1) (.inr e.2)) (dif (.inl e.1) (.inr e.2))

/-- The form of a place. -/
def placeForm (Y : α → β → ℝ) (p : ℝ) (S : Finset (α ⊕ β)) (x : α ⊕ β) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  (1 : ℝ) • vecMulVec (∑ y, (placeWalk Y x y * (ind S y - p)) • dif x y) (∑ y, (placeWalk Y x y * (ind S y - p)) • dif x y)

lemma qf_edge (Y : α → β → ℝ) (S : Finset (α ⊕ β)) (e : α × β) (g : α ⊕ β → ℝ) :
    qf (edgeForm Y S e) g = cut Y S e.1 e.2 * (g (.inl e.1) - g (.inr e.2)) ^ 2 := by
  unfold qf edgeForm; rw [quad_smul_vec, dif_dot]

lemma qf_place (Y : α → β → ℝ) (p : ℝ) (S : Finset (α ⊕ β)) (x : α ⊕ β) (g : α ⊕ β → ℝ) :
    qf (placeForm Y p S x) g = Rf (placeWalk Y) (ind S) p g x ^ 2 := by
  unfold qf placeForm
  rw [quad_smul_vec, one_mul, sum_dotProduct]
  congr 1
  exact sum_congr rfl fun y _ => by rw [smul_dotProduct, dif_dot, smul_eq_mul]

lemma sum_qf_edge (Y : α → β → ℝ) (S : Finset (α ⊕ β)) (g : α ⊕ β → ℝ) : ∑ e, qf (edgeForm Y S e) g = En (cut Y S) g := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => qf_edge Y S (x, y) g

open Classical in
/-- The two ends of an entry of the support. -/
def edgeSet (Y : α → β → ℝ) (e : α × β) : Finset (α ⊕ β) := if Y e.1 e.2 ≠ 0 then {.inl e.1, .inr e.2} else ∅

/-- Forms which read the active places of small sets `T k` are local forms. -/
lemma localForms_of_places {E c : ℝ} {n : ℕ} (hn : 1 ≤ n) (hE : 0 ≤ E) (hd : ∀ x, P.DependsOn (fun ω => x ∈ act ω) ↑(reads x))
    (hr : PolyReads E n reads) {κ : Type} [Fintype κ] (X : κ → Finset (α ⊕ β) → Matrix (α ⊕ β) (α ⊕ β) ℝ) (T : κ → Finset (α ⊕ β))
    (h1 : ∀ k S, (X k S).PosSemidef) (h2 : ∀ k S S', (∀ y ∈ T k, ind S y = ind S' y) → X k S = X k S')
    (h3 : ∀ k S g, qf (X k S) g ≤ (n : ℝ) ^ c * ∑ x ∈ T k, g x ^ 2) (h4 : ∀ k, (#(T k) : ℝ) ≤ (n : ℝ) ^ c)
    (h5 : ∀ x, (#(univ.filter fun k => x ∈ T k) : ℝ) ≤ (n : ℝ) ^ c) :
    LocalForms (c + E) n P (fun k ω => X k (act ω)) T fun k => zone reads (T k) := by
  classical
  have up : (n : ℝ) ^ c ≤ (n : ℝ) ^ (c + E) := rpow_mono hn (by linarith)
  have pc := (rpow_pos hn c).le
  have pE := (rpow_pos hn E).le
  refine ⟨fun k ω => h1 k _, fun k ω ω' h => h2 k _ _ (ind_congr hd h), ⟨fun k => ?_, fun i => ?_⟩,
    fun k ω g => (h3 k _ g).trans (mul_le_mul_of_nonneg_right up (sum_nonneg fun _ _ => sq_nonneg _)), fun k => (h4 k).trans up,
    fun x => (h5 x).trans up⟩
  · calc (#(zone reads (T k)) : ℝ) ≤ ∑ y ∈ T k, (#(reads y) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ #(T k) * (n : ℝ) ^ E := (sum_le_sum fun y _ => hr.card y).trans (by rw [sum_const, nsmul_eq_mul])
      _ ≤ (n : ℝ) ^ c * (n : ℝ) ^ E := mul_le_mul_of_nonneg_right (h4 k) pE
      _ = _ := rpow_mul_rpow hn _ _
  · have sub : (univ.filter fun k => i ∈ zone reads (T k)) ⊆ (univ.filter fun y => i ∈ reads y).biUnion fun y => univ.filter fun k => y ∈ T k := by
      intro k hk
      obtain ⟨y, hy, hi⟩ := mem_biUnion.1 (mem_filter.1 hk).2
      exact mem_biUnion.2 ⟨y, mem_filter.2 ⟨mem_univ _, hi⟩, mem_filter.2 ⟨mem_univ _, hy⟩⟩
    calc (#(univ.filter fun k => i ∈ zone reads (T k)) : ℝ)
        ≤ ∑ y ∈ univ.filter (fun y => i ∈ reads y), (#(univ.filter fun k => y ∈ T k) : ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ ≤ #(univ.filter fun y => i ∈ reads y) * (n : ℝ) ^ c := (sum_le_sum fun y _ => h5 y).trans (by rw [sum_const, nsmul_eq_mul])
      _ ≤ (n : ℝ) ^ E * (n : ℝ) ^ c := mul_le_mul_of_nonneg_right (hr.deg i) pc
      _ = _ := by rw [rpow_mul_rpow hn]; congr 1; ring

section

variable {a B D F E : ℝ} {nn : ℕ → ℕ} {n : ℕ}

lemma ball_one_le (hY : IsSector a B D F nn n Y) (hn : 2 ≤ n) (hF : 0 ≤ F) (x : α ⊕ β) : (#(ball Y 1 x) : ℝ) ≤ (n : ℝ) ^ (F + 2) := by
  refine le_trans (by exact_mod_cast hY.ball_le (by omega) 1 x) ((degN_pow_le hF hn 1).trans (rpow_mono (by omega) ?_))
  push_cast; linarith

/-- The forms of the entries are local forms. -/
lemma local_edges (hY : IsSector a B D F nn n Y) (hn : 4 ≤ n) (hF : 0 ≤ F) (hE : 0 ≤ E) (hd : ∀ x, P.DependsOn (fun ω => x ∈ act ω) ↑(reads x))
    (hr : PolyReads E n reads) : LocalForms (F + 2 + E) n P (fun e ω => edgeForm Y (act ω) e) (edgeSet Y) fun e => zone reads (edgeSet Y e) := by
  classical
  have n1 : 1 ≤ n := by omega
  have r4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have big : (2 : ℝ) ≤ (n : ℝ) ^ (F + 2) := by
    have : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (F + 2) := rpow_mono n1 (by linarith)
    rw [Real.rpow_one] at this; linarith
  refine localForms_of_places n1 hE hd hr (fun e S => edgeForm Y S e) (edgeSet Y) (fun e S => ?_) (fun e S S' h => ?_) (fun e S g => ?_) (fun e => ?_) fun z => ?_
  · have := posSemidef_vecMulVec_self_star (dif (.inl e.1) (.inr e.2) : α ⊕ β → ℝ)
    rw [star_trivial] at this
    exact this.smul (cut_nonneg hY.bisto.nonneg _ _ _)
  · have : cut Y S e.1 e.2 = cut Y S' e.1 e.2 := by
      by_cases c : Y e.1 e.2 = 0
      · unfold cut; rw [c, ite_self, ite_self]
      · have h1 := h (.inl e.1) (by simp [edgeSet, c])
        have h2 := h (.inr e.2) (by simp [edgeSet, c])
        have c1 : (.inl e.1 : α ⊕ β) ∈ S ↔ (.inl e.1 : α ⊕ β) ∈ S' := by rw [← ind_one_iff, h1, ind_one_iff]
        have c2 : (.inr e.2 : α ⊕ β) ∈ S ↔ (.inr e.2 : α ⊕ β) ∈ S' := by rw [← ind_one_iff, h2, ind_one_iff]
        unfold cut
        exact if_congr (and_congr c1 c2) rfl rfl
    unfold edgeForm; rw [this]
  · rw [qf_edge]
    have Y1 : Y e.1 e.2 ≤ 1 := (single_le_sum (fun y _ => hY.bisto.nonneg e.1 y) (mem_univ e.2)).trans_eq (hY.bisto.row e.1)
    have cY := (cut_le hY.bisto.nonneg S e.1 e.2).trans Y1
    have c0 := cut_nonneg hY.bisto.nonneg S e.1 e.2
    by_cases c : Y e.1 e.2 = 0
    · have : cut Y S e.1 e.2 = 0 := by unfold cut; rw [c, ite_self]
      rw [this, zero_mul]
      exact mul_nonneg (rpow_pos n1 _).le (sum_nonneg fun _ _ => sq_nonneg _)
    · have s : ∑ x ∈ edgeSet Y e, g x ^ 2 = g (.inl e.1) ^ 2 + g (.inr e.2) ^ 2 := by
        unfold edgeSet; rw [if_pos c, sum_pair (by simp)]
      rw [s]
      have h1 : cut Y S e.1 e.2 * (g (.inl e.1) - g (.inr e.2)) ^ 2 ≤ 1 * (g (.inl e.1) - g (.inr e.2)) ^ 2 := mul_le_mul_of_nonneg_right cY (sq_nonneg _)
      have h2 : 2 * (g (.inl e.1) ^ 2 + g (.inr e.2) ^ 2) ≤ (n : ℝ) ^ (F + 2) * (g (.inl e.1) ^ 2 + g (.inr e.2) ^ 2) :=
        mul_le_mul_of_nonneg_right big (by positivity)
      nlinarith [sq_nonneg (g (.inl e.1) + g (.inr e.2))]
  · refine le_trans ?_ big
    have : #(edgeSet Y e) ≤ 2 := by unfold edgeSet; split_ifs; exacts [card_le_two, by simp]
    exact_mod_cast this
  · refine le_trans ?_ (ball_one_le hY (by omega) hF z)
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun e => if z = .inl e.1 then .inr e.2 else .inl e.1) (fun e he => ?_) fun e he e' he' h => ?_)
    · have hz := (mem_filter.1 he).2
      unfold edgeSet at hz
      split_ifs at hz with c
      · rcases mem_insert.1 hz with rfl | hz
        · simp only [if_true]; exact adj_mem_ball hY.bisto c
        · rw [mem_singleton] at hz; subst hz
          simp only [reduceCtorEq, if_false]; exact adj_mem_ball hY.bisto c
      · exact absurd hz (notMem_empty _)
    · have hz := (mem_filter.1 he).2
      have hz' := (mem_filter.1 he').2
      unfold edgeSet at hz hz'
      split_ifs at hz hz'
      · rcases z with x | y
        · have e1 : x = e.1 := by simpa using hz
          have e2 : x = e'.1 := by simpa using hz'
          simp only [e1.symm, e2.symm, if_true, Sum.inr.injEq] at h
          exact Prod.ext (e1.symm.trans e2) h
        · have e1 : y = e.2 := by simpa using hz
          have e2 : y = e'.2 := by simpa using hz'
          simp only [reduceCtorEq, if_false, Sum.inl.injEq] at h
          exact Prod.ext h (e1.symm.trans e2)
      all_goals simp_all

/-- `K_x(g) ^ 2` is at most the local energy. -/
lemma rf_sq_le (hY : Bistochastic₂ Y) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (α ⊕ β)) (g : α ⊕ β → ℝ) (x : α ⊕ β) :
    Rf (placeWalk Y) (ind S) p g x ^ 2 ≤ ∑ y, placeWalk Y x y * (g x - g y) ^ 2 := by
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (r := fun y => placeWalk Y x y * (ind S y - p) * (g x - g y))
    (f := fun y => placeWalk Y x y) (g := fun y => placeWalk Y x y * (ind S y - p) ^ 2 * (g x - g y) ^ 2)
    (fun y _ => pw_nonneg hY _ _) (fun y _ => mul_nonneg (mul_nonneg (pw_nonneg hY _ _) (sq_nonneg _)) (sq_nonneg _)) (fun y _ => by ring)
  rw [pw_sum hY, one_mul] at cs
  refine cs.trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pw_nonneg hY _ _) ?_) (sq_nonneg _))
  rcases ind01 S y with h | h <;> rw [h] <;> nlinarith

/-- The forms of the places are local forms. -/
lemma local_places (hY : IsSector a B D F nn n Y) (hn : 4 ≤ n) (hF : 0 ≤ F) (hE : 0 ≤ E) (hd : ∀ x, P.DependsOn (fun ω => x ∈ act ω) ↑(reads x))
    (hr : PolyReads E n reads) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    LocalForms (F + 2 + E) n P (fun x ω => placeForm Y p (act ω) x) (ball Y 1) fun x => zone reads (ball Y 1 x) := by
  classical
  have n1 : 1 ≤ n := by omega
  have r4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have big : (4 : ℝ) ≤ (n : ℝ) ^ (F + 2) := by
    have : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (F + 2) := rpow_mono n1 (by linarith)
    rw [Real.rpow_one] at this; linarith
  refine localForms_of_places n1 hE hd hr (fun x S => placeForm Y p S x) (ball Y 1) (fun x S => ?_) (fun x S S' h => ?_) (fun x S g => ?_)
    (fun x => ball_one_le hY (by omega) hF x) fun z => ?_
  · have := posSemidef_vecMulVec_self_star (∑ y, (placeWalk Y x y * (ind S y - p)) • dif x y : α ⊕ β → ℝ)
    rw [star_trivial] at this
    exact this.smul zero_le_one
  · have : ∑ y, (placeWalk Y x y * (ind S y - p)) • dif x y = ∑ y, (placeWalk Y x y * (ind S' y - p)) • dif x y := by
      refine sum_congr rfl fun y _ => ?_
      by_cases c : placeWalk Y x y = 0
      · rw [c, zero_mul, zero_mul]
      · rw [h y (adj_mem_ball hY.bisto c)]
    change placeForm Y p S x = placeForm Y p S' x
    unfold placeForm; rw [this]
  · rw [qf_place]
    refine (rf_sq_le hY.bisto hp hp1 S g x).trans ?_
    have h1 : ∑ y, placeWalk Y x y * (g x - g y) ^ 2 ≤ 2 * g x ^ 2 + 2 * ∑ y ∈ ball Y 1 x, g y ^ 2 := by
      have a1 : ∑ y, placeWalk Y x y * (g x - g y) ^ 2 ≤ ∑ y, (placeWalk Y x y * (2 * g x ^ 2) + 2 * (placeWalk Y x y * g y ^ 2)) :=
        sum_le_sum fun y _ => by nlinarith [mul_nonneg (pw_nonneg hY.bisto x y) (sq_nonneg (g x + g y))]
      refine a1.trans ?_
      rw [sum_add_distrib, ← sum_mul, pw_sum hY.bisto, one_mul, ← mul_sum]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      rw [← sum_subset (subset_univ (ball Y 1 x)) fun y _ hy => by
        rw [show placeWalk Y x y = 0 from Classical.byContradiction fun c => hy (adj_mem_ball hY.bisto c), zero_mul]]
      refine sum_le_sum fun y _ => mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [← pw_sum hY.bisto x]
      exact single_le_sum (fun v _ => pw_nonneg hY.bisto x v) (mem_univ y)
    have h2 : g x ^ 2 ≤ ∑ y ∈ ball Y 1 x, g y ^ 2 := single_le_sum (f := fun y => g y ^ 2) (fun _ _ => sq_nonneg _) (self_mem_ball hY.bisto 1 x)
    have h3 : 4 * ∑ y ∈ ball Y 1 x, g y ^ 2 ≤ (n : ℝ) ^ (F + 2) * ∑ y ∈ ball Y 1 x, g y ^ 2 :=
      mul_le_mul_of_nonneg_right big (sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · have e : (univ.filter fun x => z ∈ ball Y 1 x) = ball Y 1 z := by
      ext x; rw [mem_filter, ball_symm]; simp
    rw [e]; exact ball_one_le hY (by omega) hF z

end

/-! ## Initial means -/

section

variable {a A E ρ₁ p : ℝ} {n : ℕ}

lemma abs_expect_le' (f : P.Outcome → ℝ) {c : ℝ} (h : ∀ ω, |f ω| ≤ c) : |P.expect f| ≤ c := by
  refine abs_le.2 ⟨?_, ?_⟩
  · exact (expect_const' P (-c)).symm.le.trans (expect_mono' P fun ω => (abs_le.1 (h ω)).1)
  · exact (expect_mono' P fun ω => (abs_le.1 (h ω)).2).trans (expect_const' P c).le

/-- The individual probabilities are close to the density. -/
lemma MaskData.single (H : MaskData a A E ρ₁ n Y P act reads p) (hY : Bistochastic₂ Y) (hn : 1 ≤ n) (hA : a ≤ A) (x : α ⊕ β) :
    |P.expect (fun ω => ind (act ω) x) - p| ≤ 2 * (n : ℝ) ^ (-a) := by
  obtain ⟨F₀, r₀, h1, h2, h3⟩ := H.mean
  have e : |P.expect (fun ω => ind (act ω) x) - p| = |dv F₀ x + r₀ x| := by rw [← h1, abs_mul, abs_sg, one_mul]
  have b1 := abs_dv_le (rpow_pos hn (-a)).le h2 (fun x => (hY.row x).le) (fun y => (hY.col y).le) x
  have b2 := (h3 x).trans (rpow_mono hn (neg_le_neg hA))
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The mean energy. -/
lemma MaskData.energy (H : MaskData a A E ρ₁ n Y P act reads p) (hY : Bistochastic₂ Y) (g : α ⊕ β → ℝ) :
    |∑ e, P.expect (fun ω => qf (edgeForm Y (act ω) e) g) - p ^ 2 * En Y g| ≤ (n : ℝ) ^ (-a / 2) * En Y g := by
  have e1 : ∀ e : α × β, P.expect (fun ω => qf (edgeForm Y (act ω) e) g)
      = Y e.1 e.2 * (g (.inl e.1) - g (.inr e.2)) ^ 2 * P.expect fun ω => ind (act ω) (.inl e.1) * ind (act ω) (.inr e.2) := by
    intro e
    rw [← expect_cmul]
    refine P.expect_congr fun ω => ?_
    rw [qf_edge]
    by_cases c1 : (.inl e.1 : α ⊕ β) ∈ act ω <;> by_cases c2 : (.inr e.2 : α ⊕ β) ∈ act ω <;> simp [cut, ind, c1, c2]
  have e2 : En Y g = ∑ e : α × β, Y e.1 e.2 * (g (.inl e.1) - g (.inr e.2)) ^ 2 :=
    (Fintype.sum_prod_type fun e : α × β => Y e.1 e.2 * (g (.inl e.1) - g (.inr e.2)) ^ 2).symm
  rw [sum_congr rfl fun e _ => e1 e, e2, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  have w0 : 0 ≤ Y e.1 e.2 * (g (.inl e.1) - g (.inr e.2)) ^ 2 := mul_nonneg (hY.nonneg _ _) (sq_nonneg _)
  rw [mul_comm (p ^ 2), ← mul_sub, abs_mul, abs_of_nonneg w0, mul_comm _ (Y e.1 e.2 * _)]
  by_cases c : Y e.1 e.2 = 0
  · rw [c]; simp
  · exact mul_le_mul_of_nonneg_left (H.pair _ _ (by simp) (Or.inl c)) w0

/-- The mean of the centred terms. -/
lemma MaskData.centred (H : MaskData a A E ρ₁ n Y P act reads p) (hY : Bistochastic₂ Y) (hn : 1 ≤ n) (ha : 0 ≤ a) (hA : a ≤ A) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hb : ∀ u v, placeWalk Y u v ≤ (n : ℝ) ^ (-a)) (g : α ⊕ β → ℝ) :
    ∑ x, P.expect (fun ω => qf (placeForm Y p (act ω) x) g) ≤ 12 * (n : ℝ) ^ (-a / 2) * En Y g := by
  have h12 : (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-a / 2) := rpow_mono hn (by linarith)
  have t0 := (rpow_pos hn (-a / 2)).le
  have one : ∀ x, P.expect (fun ω => qf (placeForm Y p (act ω) x) g) ≤ 6 * (n : ℝ) ^ (-a / 2) * ∑ y, placeWalk Y x y * (g x - g y) ^ 2 := by
    intro x
    set z : α ⊕ β → ℝ := fun y => placeWalk Y x y * (g x - g y) with hz
    have e : (fun ω => qf (placeForm Y p (act ω) x) g)
        = fun ω => ∑ y, ∑ y', z y * z y' * ((ind (act ω) y - p) * (ind (act ω) y' - p)) := by
      funext ω
      rw [qf_place]
      unfold Rf
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by simp only [hz]; ring
    have cross : ∀ y y', z y * z y' * P.expect (fun ω => (ind (act ω) y - p) * (ind (act ω) y' - p))
        ≤ 5 * (n : ℝ) ^ (-a / 2) * (|z y| * |z y'|) + if y = y' then (n : ℝ) ^ (-a / 2) * (placeWalk Y x y * (g x - g y) ^ 2) else 0 := by
      intro y y'
      have w := pw_nonneg hY x y
      by_cases c : y = y'
      · subst c
        rw [if_pos rfl]
        have b1 : |P.expect (fun ω => (ind (act ω) y - p) * (ind (act ω) y - p))| ≤ 1 := by
          refine abs_expect_le' _ fun ω => ?_
          rw [abs_of_nonneg (mul_self_nonneg _)]
          rcases ind01 (act ω) y with h | h <;> rw [h] <;> nlinarith
        have b2 : z y * z y ≤ (n : ℝ) ^ (-a / 2) * (placeWalk Y x y * (g x - g y) ^ 2) := by
          have : z y * z y = placeWalk Y x y * (placeWalk Y x y * (g x - g y) ^ 2) := by simp only [hz]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right ((hb x y).trans h12) (mul_nonneg w (sq_nonneg _))
        have b3 := mul_le_mul_of_nonneg_left (abs_le.1 b1).2 (mul_self_nonneg (z y))
        have b4 : 0 ≤ 5 * (n : ℝ) ^ (-a / 2) * (|z y| * |z y|) := by positivity
        linarith
      · rw [if_neg c, add_zero]
        by_cases c1 : placeWalk Y x y = 0
        · simp [hz, c1]
        by_cases c2 : placeWalk Y x y' = 0
        · simp [hz, c2]
        have h1 := H.pair y y' c (Or.inr ⟨x, c1, c2⟩)
        have h2 := H.single hY hn hA y
        have h3 := H.single hY hn hA y'
        have ex : P.expect (fun ω => (ind (act ω) y - p) * (ind (act ω) y' - p)) = (P.expect (fun ω => ind (act ω) y * ind (act ω) y') - p ^ 2)
            - p * (P.expect (fun ω => ind (act ω) y) - p) - p * (P.expect (fun ω => ind (act ω) y') - p) := by
          have : (fun ω => (ind (act ω) y - p) * (ind (act ω) y' - p)) = fun ω => (ind (act ω) y * ind (act ω) y' - (p * ind (act ω) y - p ^ 2)) - p * ind (act ω) y' := by
            funext ω; ring
          rw [this, expect_sub', expect_sub', expect_sub', expect_cmul, expect_cmul, expect_const']; ring
        have pb : ∀ u : ℝ, |u| ≤ 2 * (n : ℝ) ^ (-a) → |p * u| ≤ 2 * (n : ℝ) ^ (-a / 2) := fun u hu => by
          rw [abs_mul, abs_of_nonneg hp]
          exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans (hu.trans (by linarith))
        have h4 : |P.expect (fun ω => (ind (act ω) y - p) * (ind (act ω) y' - p))| ≤ 5 * (n : ℝ) ^ (-a / 2) := by
          rw [ex]
          have a1 := abs_sub (P.expect (fun ω => ind (act ω) y * ind (act ω) y') - p ^ 2 - p * (P.expect (fun ω => ind (act ω) y) - p))
            (p * (P.expect (fun ω => ind (act ω) y') - p))
          have a2 := abs_sub (P.expect (fun ω => ind (act ω) y * ind (act ω) y') - p ^ 2) (p * (P.expect (fun ω => ind (act ω) y) - p))
          linarith [pb _ h2, pb _ h3]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have cs : (∑ y, |z y|) ^ 2 ≤ ∑ y, placeWalk Y x y * (g x - g y) ^ 2 := by
      have := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (r := fun y => |z y|) (f := fun y => placeWalk Y x y)
        (g := fun y => placeWalk Y x y * (g x - g y) ^ 2) (fun y _ => pw_nonneg hY _ _) (fun y _ => mul_nonneg (pw_nonneg hY _ _) (sq_nonneg _))
        (fun y _ => by rw [sq_abs]; simp only [hz]; ring)
      rwa [pw_sum hY, one_mul] at this
    rw [e, expect_sum]
    have e3 : ∀ y, P.expect (fun ω => ∑ y', z y * z y' * ((ind (act ω) y - p) * (ind (act ω) y' - p)))
        = ∑ y', z y * z y' * P.expect fun ω => (ind (act ω) y - p) * (ind (act ω) y' - p) := fun y => by
      rw [expect_sum]; exact sum_congr rfl fun y' _ => expect_cmul P _ _
    rw [sum_congr rfl fun y _ => e3 y]
    refine (sum_le_sum fun y _ => sum_le_sum fun y' _ => cross y y').trans ?_
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum]
    have e4 : ∑ y, |z y| * ∑ y', |z y'| = (∑ y, |z y|) ^ 2 := by rw [← sum_mul, sq]
    rw [e4]
    have := mul_le_mul_of_nonneg_left cs (show 0 ≤ 5 * (n : ℝ) ^ (-a / 2) by positivity)
    linarith
  refine (sum_le_sum fun x _ => one x).trans (le_of_eq ?_)
  rw [← mul_sum]
  have : ∑ x, ∑ y, placeWalk Y x y * (g x - g y) ^ 2 = 2 * En Y g := by rw [← Q1_eq_En, Q1_eq]; ring
  rw [this]; ring

end

/-! ## The final outcome, before the changes -/

/-- The estimates on the slow functions of `U_θ`. -/
def SlowGood (Y : α → β → ℝ) (p θ δ : ℝ) (S : Finset (α ⊕ β)) : Prop :=
  ∀ g ∈ slowSpace (placeWalk Y) θ, |En (cut Y S) g - p ^ 2 * En Y g| ≤ δ * En Y g ∧ ∑ x, Rf (placeWalk Y) (ind S) p g x ^ 2 ≤ δ * En Y g

/-- It suffices to consider centred functions. -/
lemma slow_of_centred (hY : Bistochastic₂ Y) {θ : ℝ} (hθ : θ ≤ 1) (Q : (α ⊕ β → ℝ) → Prop) (hQ : ∀ g m, Q (fun x => g x - m) → Q g)
    (h : ∀ g ∈ slowSpace (placeWalk Y) θ, ∑ x, g x = 0 → Q g) : ∀ g ∈ slowSpace (placeWalk Y) θ, Q g := by
  intro g hg
  obtain ⟨E⟩ := exists_basis Y
  set m := (∑ x, g x) / Fintype.card (α ⊕ β) with hm
  refine hQ g m (h _ (Submodule.sub_mem _ hg (E.const_mem hY hθ m)) ?_)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hm]
  rcases isEmpty_or_nonempty (α ⊕ β) with e | e
  · simp
  · have : (Fintype.card (α ⊕ β) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp; ring

/-- **Slow functions for the final outcome.** -/
theorem slowGood_final (a B D F A E ρ₁ e ρ L : ℝ) (ha : 0 < a) (ha1 : a ≤ 1 / 4) (hB : 0 ≤ B) (hD : 0 ≤ D) (hF : 0 ≤ F) (hA : a ≤ A) (hE : 0 ≤ E)
    (he : 0 ≤ e) (hρ : 0 < ρ) (hL : 0 ≤ L) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (Y : α → β → ℝ), IsSector a B D F nn n Y → ∀ p₀ pₛ : ℝ,
      (n : ℝ) ^ (-a / 1000) ≤ pₛ → pₛ ≤ p₀ → p₀ ≤ 1 → ∀ (P : FinProd) (act : P.Outcome → Finset (α ⊕ β)) (reads : α ⊕ β → Finset P.ι),
        MaskData a A E ρ₁ n Y P act reads p₀ → ∀ J, PolyLaw e ρ n P J →
          finalProb J (fun ω => ¬ SlowGood Y p₀ (pₛ / 4) (13 * (n : ℝ) ^ (-a / 2)) (act ω)) ≤ (n : ℝ) ^ (-L) := by
  obtain ⟨n₁, h₁⟩ := slow_forms a B D F (F + 2 + E) e ρ 1 (L + 1) ha hB hD hF (by linarith) he hρ zero_le_one (by linarith) nn
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 ((ev_pow 4 (show -a / 8 < -a / 1000 by linarith)).and (eventually_ge_atTop (max 4 (nn 0))))
  refine ⟨max n₁ n₂, fun n hn α β _ _ _ _ Y hY p₀ pₛ hs hsp hp1 P act reads H J hJ => ?_⟩
  obtain ⟨b1, b2⟩ := h₂ n ((le_max_right _ _).trans hn)
  have n4 : 4 ≤ n := (le_max_left _ _).trans b2
  have n1 : 1 ≤ n := by omega
  have r0 : (0 : ℝ) < n := by exact_mod_cast n1
  have ps0 : 0 < pₛ := (rpow_pos n1 _).trans_le hs
  have θ1 : (n : ℝ) ^ (-a / 8) ≤ pₛ / 4 := by linarith
  have θ2 : pₛ / 4 ≤ 1 := by linarith
  have p0 : 0 ≤ p₀ := by linarith
  have hb := fun u v => hY.pw_le n1 ((le_max_right _ _).trans b2) u v
  have f1 := h₁ n ((le_max_left _ _).trans hn) α β Y hY P J hJ (α × β) (fun e ω => edgeForm Y (act ω) e) (edgeSet Y) _ (local_edges hY n4 hF hE H.dep H.poly) _ θ1 θ2
  have f2 := h₁ n ((le_max_left _ _).trans hn) α β Y hY P J hJ (α ⊕ β) (fun x ω => placeForm Y p₀ (act ω) x) (ball Y 1) _
    (local_places hY n4 hF hE H.dep H.poly p0 hp1) _ θ1 θ2
  obtain ⟨s, G, _, _, _, _, R⟩ := hJ
  refine (finalProb_mono R.nonneg fun o _ h => ?_).trans ((finalProb_or R.nonneg _ _).trans ((add_le_add f1 f2).trans ?_))
  · by_contra c
    rw [not_or, not_not, not_not] at c
    obtain ⟨c1, c2⟩ := c
    refine h (slow_of_centred hY.bisto θ2 _ (fun g m hq => ?_) fun g hg g0 => ?_)
    · have e1 : ∀ x, Rf (placeWalk Y) (ind (act o.2.1)) p₀ (fun x => g x - m) x = Rf (placeWalk Y) (ind (act o.2.1)) p₀ g x := fun x => by
        unfold Rf; simp only [sub_sub_sub_cancel_right]
      simp only [En_shift, e1] at hq
      exact hq
    · have d1 := c1 g hg g0
      have d2 := c2 g hg g0
      rw [sum_qf_edge] at d1
      rw [sum_congr rfl fun x _ => qf_place Y p₀ (act o.2.1) x g] at d2
      have m1 := H.energy hY.bisto g
      have m2 := H.centred hY.bisto n1 ha.le hA p0 hp1 hb g
      have E0 := En_nonneg hY.bisto.nonneg g
      have s1 : (n : ℝ) ^ (-1 : ℝ) * En Y g ≤ (n : ℝ) ^ (-a / 2) * En Y g := mul_le_mul_of_nonneg_right (rpow_mono n1 (by linarith)) E0
      have s2 : 0 ≤ (n : ℝ) ^ (-a / 2) * En Y g := mul_nonneg (rpow_pos n1 _).le E0
      refine ⟨?_, ?_⟩
      · have := abs_sub_le (En (cut Y (act o.2.1)) g) (∑ e, P.expect fun ω => qf (edgeForm Y (act ω) e) g) (p₀ ^ 2 * En Y g)
        linarith
      · linarith [(abs_le.1 d2).2]
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have : (n : ℝ) ^ (-(L + 1)) * n = (n : ℝ) ^ (-L) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ), Real.rpow_one, ← Real.rpow_add_one r0.ne']
      congr 1; ring
    have := mul_le_mul_of_nonneg_left h2 (rpow_pos n1 (-(L + 1))).le
    linarith

end

end Decomp.Mask
