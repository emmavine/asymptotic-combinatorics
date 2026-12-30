module

public import Decomp.Place.Load

@[expose] public section

/-!
# The means of the labels: condition (M1)

The probability that a vertex gets a cell of `U` is the sum of the quotas divided by `M`, up to a defect which is carried by a flow.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask
open Realization.Slicing hiding ind

noncomputable section

variable {V σ B : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B] [Nonempty B]
  {a β D F C₁ c₀ c₁ : ℝ} {nn : ℕ → ℕ} {n d M : ℕ} {G : SimpleGraph V} {pt : V → σ} {i₀ j₀ : σ} {I J : Finset V}
  {Arc : B → B → Prop} {sB : B → σ} {ν : (B → V) → ℝ} {R : Plan σ B} {b Δ : ℕ} {δ ε : ℝ}

open Classical in
/-- The probability that a free label of the part `s` is in `U`. -/
def fshare (R : Plan σ B) (U : Finset R.Cell) (s : σ) : ℝ := (∑ c, if R.Free c ∧ R.side c = s ∧ c ∈ U then (R.q c : ℝ) else 0) / R.freeSum s

lemma fp_eq (U : Finset R.Cell) (v : V) : (sys R ν pt).fp U v = fshare R U (pt v) := by
  classical
  unfold Sys.fp fshare
  rw [sum_div]
  change ∑ c ∈ U, (if R.Free c ∧ R.side c = pt v then (R.q c : ℝ) / R.freeSum (pt v) else 0) = _
  rw [← sum_filter_mem_eq_sum U]
  refine sum_congr rfl fun c _ => ?_
  by_cases h1 : R.Free c <;> by_cases h2 : R.side c = pt v <;> by_cases h3 : c ∈ U <;> simp [h1, h2, h3]
where
  sum_filter_mem_eq_sum {f : R.Cell → ℝ} (U : Finset R.Cell) : ∑ c, (if c ∈ U then f c else 0) = ∑ c ∈ U, f c := by simp

/-- The coefficient of the defect of the place `p` for the type `t`. -/
def coef (R : Plan σ B) (sB : B → σ) (M : ℕ) (U : Finset R.Cell) (s : σ) (t : R.Ty) (p : B) : ℝ :=
  if sB p = s then R.qT t / M * ((if R.role t p ∈ U then 1 else 0) - fshare R U s) else 0

/-- **The mean of a mark.** -/
theorem mean_mark (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (h : (sys R ν pt).Good b Δ δ ε) (hs : ∀ s, 0 < R.freeSum s) (U : Finset R.Cell) (v : V) (hU : ∀ c ∈ U, R.side c = pt v) :
    ((sys R ν pt).space h).expect (Sys.mark U v) = (∑ c ∈ U, (R.q c : ℝ)) / M +
      ∑ t, ∑ p, coef R sB M U (pt v) t p * (M * prob ν (fun φ => φ p = v) - 1) := by
  classical
  have M0 := H.M0
  set l := fshare R U (pt v) with hl
  rw [Sys.expect_mark h, fp_eq, ← hl]
  have e1 := sum_cand (R := R) L v fun t p => (if R.role t p ∈ U then (1 : ℝ) else 0) - l
  have e2 : ∑ e ∈ (sys R ν pt).cand v, (sys R ν pt).pi e * (sys R ν pt).cf U v e = ∑ t, ∑ p, R.qT t * prob ν (fun φ => φ p = v) * ((if R.role t p ∈ U then 1 else 0) - l) := by
    rw [← e1]
    refine sum_congr rfl fun e _ => ?_
    unfold Sys.cf
    rw [fp_eq]; rfl
  rw [e2]
  -- the terms with and without the defect
  have e3 : ∀ t p, R.qT t * prob ν (fun φ => φ p = v) * ((if R.role t p ∈ U then (1 : ℝ) else 0) - l) =
      coef R sB M U (pt v) t p * (M * prob ν (fun φ => φ p = v) - 1) + coef R sB M U (pt v) t p := by
    intro t p
    unfold coef
    by_cases c : sB p = pt v
    · rw [if_pos c]; field_simp; ring
    · rw [if_neg c, prob_side L (fun e => c e.symm)]; ring
  simp only [e3, sum_add_distrib]
  have e4 : ∑ t, ∑ p, coef R sB M U (pt v) t p = (∑ t, ∑ p, if R.role t p ∈ U then (R.qT t : ℝ) else 0) / M -
      l * (∑ t, ∑ p, if sB p = pt v then (R.qT t : ℝ) else 0) / M := by
    simp only [sum_div, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun p _ => ?_
    unfold coef
    by_cases c : sB p = pt v
    · by_cases c' : R.role t p ∈ U <;> simp [c, c'] <;> ring
    · have c' : R.role t p ∉ U := fun c' => c (by rw [← P.side_role t p]; exact hU _ c')
      simp [c, c']
  have e5 := total_split P (pt v)
  have e6 := sum_roles P fun c => if c ∈ U then (R.q c : ℝ) else 0
  simp only [P.quota] at e6
  have e7 : l * R.freeSum (pt v) = ∑ c, if R.Free c then (if c ∈ U then (R.q c : ℝ) else 0) else 0 := by
    rw [hl]; unfold fshare
    rw [div_mul_cancel₀ _ (hs _).ne']
    refine sum_congr rfl fun c _ => ?_
    by_cases h1 : R.Free c <;> by_cases h3 : c ∈ U
    · simp [h1, h3, hU c h3]
    all_goals simp [h1, h3]
  have e8 : ∑ c, (if c ∈ U then (R.q c : ℝ) else 0) = ∑ c ∈ U, (R.q c : ℝ) := by simp
  rw [e8] at e6
  rw [e4, e6, ← e7]
  have : (M : ℝ) ≠ 0 := M0.ne'
  field_simp
  rw [← e5]; ring

/-- Linear combinations of transportable defects. -/
lemma transport_sum {W : V → V → ℝ} {I J : Finset V} {s s' : ℝ} (hW : ∀ x y, 0 ≤ W x y) (s0 : 0 ≤ s) {κ : Type} (T : Finset κ) (c : κ → ℝ) (f : κ → V → ℝ)
    (h : ∀ k ∈ T, c k ≠ 0 → TransportRows W I J s (f k)) (hc : (∑ k ∈ T, |c k|) * s ≤ s') : TransportRows W I J s' fun x => ∑ k ∈ T, c k * f k x := by
  classical
  have h' : ∀ k, ∃ Fl : V → V → ℝ, k ∈ T → c k ≠ 0 → (∀ x ∈ I, ∀ y ∈ J, |Fl x y| ≤ s * W x y) ∧ (∀ x ∈ I, ∑ y ∈ J, Fl x y = f k x) ∧ ∀ y ∈ J, ∑ x ∈ I, Fl x y = 0 := by
    intro k
    by_cases hk : k ∈ T ∧ c k ≠ 0
    · obtain ⟨Fl, hF⟩ := h k hk.1 hk.2; exact ⟨Fl, fun _ _ => hF⟩
    · exact ⟨fun _ _ => 0, fun a b => absurd ⟨a, b⟩ hk⟩
  choose Fl hF using h'
  refine ⟨fun x y => ∑ k ∈ T, c k * Fl k x y, fun x hx y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g := fun k => |c k| * (s * W x y)) fun k hk => ?_) ?_)
    · rw [abs_mul]
      by_cases ck : c k = 0
      · simp [ck]
      · exact mul_le_mul_of_nonneg_left ((hF k hk ck).1 x hx y hy) (abs_nonneg _)
    · rw [← sum_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (hW x y)
  · rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_sum]
    by_cases ck : c k = 0
    · simp [ck]
    · rw [(hF k hk ck).2.1 x hx]
  · rw [sum_comm]
    refine sum_eq_zero fun k hk => ?_
    rw [← mul_sum]
    by_cases ck : c k = 0
    · simp [ck]
    · rw [(hF k hk ck).2.2 y hy, mul_zero]

lemma fshare01 (hs : ∀ s, 0 < R.freeSum s) (U : Finset R.Cell) (s : σ) : 0 ≤ fshare R U s ∧ fshare R U s ≤ 1 := by
  classical
  unfold fshare
  refine ⟨div_nonneg (sum_nonneg fun c _ => by split_ifs <;> positivity) (hs s).le, (div_le_one (hs s)).2 ?_⟩
  unfold Plan.freeSum
  refine sum_le_sum fun c _ => ?_
  by_cases h1 : R.Free c <;> by_cases h2 : R.side c = s <;> by_cases h3 : c ∈ U <;> simp [h1, h2, h3]

/-- The sum of the coefficients is small. -/
lemma coef_sum (P : R.Good c₀ c₁ n M sB) (M0 : (0 : ℝ) < M) (hs : ∀ s, 0 < R.freeSum s) (U : Finset R.Cell) (s : σ) :
    ∑ z : R.Ty × B, |coef R sB M U s z.1 z.2| ≤ Fintype.card B * (n : ℝ) ^ (-c₀) := by
  rw [Fintype.sum_prod_type]
  obtain ⟨f0, f1⟩ := fshare01 hs U s
  calc _ ≤ ∑ t, ∑ p, (if sB p = s then (R.qT t : ℝ) else 0) / M := sum_le_sum fun t _ => sum_le_sum fun p _ => by
        unfold coef
        split_ifs with c c'
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ R.qT t / M)]
          exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ R.qT t / M)]
          exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)
        · simp
    _ = (∑ t, ∑ p, if sB p = s then (R.qT t : ℝ) else 0) / M := by simp only [sum_div]
    _ ≤ Fintype.card B * ((n : ℝ) ^ (-c₀) * M) / M := div_le_div_of_nonneg_right (roles_le P s) M0.le
    _ = _ := by field_simp

/-- The defect of the mean. -/
def dfct (M : ℕ) (R : Plan σ B) (sB : B → σ) (ν : (B → V) → ℝ) (U : Finset R.Cell) (s : σ) (v : V) : ℝ :=
  ∑ z : R.Ty × B, coef R sB M U s z.1 z.2 * (M * prob ν (fun φ => φ z.2 = v) - 1)

lemma coef_ne {U : Finset R.Cell} {s : σ} {t : R.Ty} {p : B} (h : coef R sB M U s t p ≠ 0) : sB p = s := by
  by_contra c; exact h (if_neg c)

/-- The defects on the rows and on the columns are carried by flows. -/
lemma dfct_transport (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (hn : 1 ≤ n) (hs : ∀ s, 0 < R.freeSum s) (h1 : 2 * Fintype.card B * (n : ℝ) ^ (-c₀) ≤ 1) (U : Finset R.Cell) :
    TransportRows (walkMatrix G d) I J ((n : ℝ) ^ (-a) / 2) (dfct M R sB ν U i₀) ∧
      TransportRows (fun y x => walkMatrix G d x y) J I ((n : ℝ) ^ (-a) / 2) (dfct M R sB ν U j₀) := by
  have s0 := (rpow_pos hn (-a)).le
  have key : ∀ s, (∑ z : R.Ty × B, |coef R sB M U s z.1 z.2|) * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-a) / 2 := fun s => by
    have := mul_le_mul_of_nonneg_right ((coef_sum P H.M0 hs U s).trans (by linarith : _ ≤ (1 / 2 : ℝ))) s0
    linarith
  exact ⟨transport_sum (walk_nonneg G d) s0 univ (fun z : R.Ty × B => coef R sB M U i₀ z.1 z.2) (fun z v => M * prob ν (fun φ => φ z.2 = v) - 1)
      (fun z _ hz => L.rows z.2 (coef_ne hz)) (key i₀),
    transport_sum (fun y x => walk_nonneg G d x y) s0 univ (fun z : R.Ty × B => coef R sB M U j₀ z.1 z.2) (fun z v => M * prob ν (fun φ => φ z.2 = v) - 1)
      (fun z _ hz => L.cols z.2 (coef_ne hz)) (key j₀)⟩

/-! ## The places of a restriction -/

/-- The vertex of a place. -/
def vx (z : I ⊕ J) : V := Sum.elim (fun x : I => (x : V)) (fun y : J => (y : V)) z

/-- The cells of a restriction for the side of a place. -/
def uz (U U' : Finset R.Cell) (z : I ⊕ J) : Finset R.Cell := Sum.elim (fun _ => U) (fun _ => U') z

lemma mem_active {C : Type} [DecidableEq C] {cell : V → C} {U U' : Finset C} {z : I ⊕ J} :
    z ∈ active I J cell U U' ↔ Sum.elim (fun x : I => cell x ∈ U) (fun y : J => cell y ∈ U') z := by simp [active]

lemma ind_active {h : (sys R ν pt).Good b Δ δ ε} (ω : ((sys R ν pt).space h).Outcome) (U U' : Finset R.Cell) (z : I ⊕ J) :
    ind (active I J (Sys.lab ω) U U') z = Sys.mark (uz U U' z) (vx z) ω := by
  unfold ind Sys.mark
  rcases z with x | y
  · exact if_congr mem_active rfl rfl
  · exact if_congr mem_active rfl rfl

variable {A p₀ pₛ : ℝ}

/-- **(M1).** -/
theorem mask_mean (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (h : (sys R ν pt).Good b Δ δ ε) (hn : 1 ≤ n) (hs : ∀ s, 0 < R.freeSum s) (h1 : 2 * Fintype.card B * (n : ℝ) ^ (-c₀) ≤ 1) {U U' : Finset R.Cell}
    (Dm : Demand R a A n M i₀ j₀ U U' p₀ pₛ) :
    ∃ (F₀ : I → J → ℝ) (r₀ : I ⊕ J → ℝ), (∀ z, sg z * (((sys R ν pt).space h).expect (fun ω => ind (active I J (Sys.lab ω) U U') z) - p₀) = dv F₀ z + r₀ z) ∧
      (∀ x y, |F₀ x y| ≤ (n : ℝ) ^ (-a) * blk G d I J x y) ∧ ∀ z, |r₀ z| ≤ (n : ℝ) ^ (-A) := by
  have M0 := H.M0
  set r₀ : I ⊕ J → ℝ := Sum.elim (fun _ => (∑ c ∈ U, (R.q c : ℝ)) / M - p₀) (fun _ => -((∑ c ∈ U', (R.q c : ℝ)) / M - p₀)) with hr
  have small : ∀ S : ℝ, |S - p₀ * M| ≤ (n : ℝ) ^ (-A) * M → |S / M - p₀| ≤ (n : ℝ) ^ (-A) := by
    intro S hS
    have : S / M - p₀ = (S - p₀ * M) / M := by field_simp
    rw [this, abs_div, abs_of_pos M0, div_le_iff₀ M0]; exact hS
  have ex : ∀ z : I ⊕ J, ((sys R ν pt).space h).expect (fun ω => ind (active I J (Sys.lab ω) U U') z) = ((sys R ν pt).space h).expect (Sys.mark (uz U U' z) (vx z)) :=
    fun z => FinProd.expect_congr _ fun ω => ind_active ω U U' z
  obtain ⟨F₀, f1, f2⟩ := mean_of_transport (dfct_transport H L P hn hs h1 U).1 (dfct_transport H L P hn hs h1 U').2
    (fun z => ((sys R ν pt).space h).expect (fun ω => ind (active I J (Sys.lab ω) U U') z) - p₀) r₀
    (fun x => by
      have px := (H.mem_I x).1 x.2
      rw [ex]
      have := mean_mark H L P h hs U x fun c hc => (Dm.rows c hc).trans px.symm
      rw [show uz U U' (.inl x : I ⊕ J) = U from rfl, show vx (.inl x : I ⊕ J) = (x : V) from rfl, this, px]
      unfold dfct
      rw [Fintype.sum_prod_type]; simp only [hr, Sum.elim_inl]; ring)
    (fun y => by
      have py := (H.mem_J y).1 y.2
      rw [ex]
      have := mean_mark H L P h hs U' y fun c hc => (Dm.cols c hc).trans py.symm
      rw [show uz U U' (.inr y : I ⊕ J) = U' from rfl, show vx (.inr y : I ⊕ J) = (y : V) from rfl, this, py]
      unfold dfct
      rw [Fintype.sum_prod_type]; simp only [hr, Sum.elim_inr]; ring)
  refine ⟨F₀, r₀, f1, f2, fun z => ?_⟩
  rcases z with x | y
  · exact small _ Dm.rsum
  · simp only [hr, Sum.elim_inr, abs_neg]; exact small _ Dm.csum

end

end Decomp.Place
