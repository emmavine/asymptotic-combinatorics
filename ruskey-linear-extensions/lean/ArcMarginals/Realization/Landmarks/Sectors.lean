module

public import ArcMarginals.Realization.Landmarks.Statement
public import ArcMarginals.Realization.Landmarks.Concentration
public import ArcMarginals.Realization.Landmarks.Norm
public import ArcMarginals.Toolbox.Landmarks.Build

@[expose] public section

/-!
# One sector per level, and the product law
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Landmarks

open Finset Toolbox Toolbox.Landmarks Filter Topology Matrix

noncomputable section

open scoped Classical

/-! ## What is used of `StepCouplings` for one sector -/

structure SecOut {ρ χ : Type} [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ] (W : ρ → χ → ℝ)
    (n : ℕ) (B D C₁ C₂ c ε e Cm : ℝ) (Lm : ℝ → ℝ → ℝ) (nm : ℝ → ℝ → ℕ) where
  ν : (ρ ≃ χ) → ℝ
  K : (ρ ≃ χ) → Circuit ρ → ℝ
  Us : Circuit ρ → Finset ρ
  near : ρ → Finset ρ
  ν0 : ∀ h, 0 ≤ ν h
  ν1 : ∑ h, ν h = 1
  νs : ∀ h, ν h ≠ 0 → ∀ u, W u (h u) ≠ 0
  νpos : ∀ h : ρ ≃ χ, (∀ u, W u (h u) ≠ 0) → 0 < ν h
  K0 : ∀ h c, 0 ≤ K h c
  adm : ∀ h c, K h c ≠ 0 → AdmLength c (circL B D n)
  nz : ∀ h c, K h c ≠ 0 → ∀ u ∈ c.rows, W u (h (c.σ u)) ≠ 0
  bal : ∀ h c, (∀ u, W u (h u) ≠ 0) → ν h * K h c = ν (c.act h) * K (c.act h) c.rev
  Urev : ∀ c, Us c.rev = Us c
  Ucard : ∀ c, ((Us c).card : ℝ) ≤ (n : ℝ) ^ C₁
  rowsU : ∀ c : Circuit ρ, AdmLength c (circL B D n) → c.rows ⊆ Us c
  loc : ∀ h h' c, (∀ u, W u (h u) ≠ 0) → (∀ u, W u (h' u) ≠ 0) → (∀ u ∈ Us c, h u = h' u) →
    K h c = K h' c
  nearc : ∀ x, ((near x).card : ℝ) ≤ (n : ℝ) ^ C₁
  nears : ∀ x c, x ∈ Us c → ∃ u ∈ near x, u ∈ c.rows
  sum_le : ∀ h, (∀ u, W u (h u) ≠ 0) → ∀ u,
    ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c ≤ C₂
  step_le : ∀ h, (∀ u, W u (h u) ≠ 0) → ∀ u v,
    ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = v), K h c ≤ C₂ * W u (h v)
  avail : ∀ h, (∀ u, W u (h u) ≠ 0) → ∀ S : Finset ρ, (S.card : ℝ) ≤ (n : ℝ) ^ e → ∃ Ex : Finset ρ,
    (Ex.card : ℝ) ≤ ε * S.card ∧
    (∀ u, u ∉ Ex → ∀ r, r ∉ Ex → c * W u (h r) ≤
      ∑ e ∈ univ.filter (fun e : Circuit ρ => u ∈ e.rows ∧ e.σ u = r ∧
        ∀ v ∈ e.rows, v ∈ S → v = u ∨ v = r), K h e) ∧
    ∀ u, u ∉ Ex → ∑ v ∈ S ∪ Ex, W u (h v) ≤ 1 / 2
  marg : ∀ u v, |prob ν (fun h => h u = v) - W u v| ≤ ε * W u v
  dens : ∀ h, ν h ≤ Real.exp ((1 + ε) * Fintype.card ρ) * ∏ u, W u (h u)
  conc : ∀ c' M₂ : ℝ, nm c' M₂ ≤ n → ∀ d : ℕ, (d : ℝ) ≤ Real.exp ((n : ℝ) ^ c') →
    ∀ A : ρ → χ → Matrix (Fin d) (Fin d) ℝ,
      (∀ u v, (A u v).PosSemidef ∧ ((n : ℝ) ^ (-(Lm c' M₂)) • 1 - A u v).PosSemidef) →
      (1 - ∑ u, ∑ v, W u v • A u v).PosSemidef →
      prob ν (fun h => ¬ (Cm • 1 - ∑ u, A u (h u)).PosSemidef) ≤ Real.exp (-(n : ℝ) ^ M₂)

lemma theta_bounds : 0 ≤ theta ∧ theta ≤ 1 := by
  unfold theta
  have h1 : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by norm_num)
  have h2 : Real.exp (-1) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by norm_num)
  have := Real.exp_pos (-2 : ℝ)
  constructor <;> linarith

/-- `StepCouplingsC` in the form used here. -/
lemma sec_out {Cm : ℝ} (hC : StepCouplingsC Cm) : ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧
    ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∃ C₁ : ℝ, ∀ cd : ℝ, 0 < cd → ∀ nn : ℕ → ℕ,
    ∀ e : ℝ, 1 ≤ e → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∃ Lm : ℝ → ℝ → ℝ, ∃ nm : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ρ χ : Type) [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ] (W : ρ → χ → ℝ),
      SectorData a B D cd nn n W → Nonempty (SecOut W n B D C₁ C₂ c (ε n) e Cm Lm nm) := by
  obtain ⟨C₂, c, h2, hc, H⟩ := hC
  refine ⟨max C₂ 2, c, lt_of_lt_of_le h2 (le_max_left _ _), hc, fun a B D ha ha1 hB hD => ?_⟩
  obtain ⟨C₁, H⟩ := H a B D ha ha1 hB hD
  refine ⟨C₁, fun cd hcd nn e he => ?_⟩
  obtain ⟨ε, hε, Lm, nm, n₀, H⟩ := H cd hcd nn e he
  have hε' : Tendsto (fun n => max (ε n) 0) atTop (𝓝 0) := by
    simpa using hε.max (tendsto_const_nhds (x := (0 : ℝ)))
  have small : ∀ᶠ n in atTop, |ε n| ≤ 1 := by
    have h := hε.abs
    rw [abs_zero] at h
    exact h.eventually_le_const one_pos
  obtain ⟨n₁, h₁⟩ := eventually_atTop.1 small
  refine ⟨fun n => max (ε n) 0, hε', fun n => le_max_right _ _, Lm, nm, max n₀ n₁,
    fun n hn ρ χ _ _ _ _ W hW => ?_⟩
  have hsmall := h₁ n (le_trans (le_max_right _ _) hn)
  obtain ⟨μ, K, Us, near, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ :=
    H n (le_trans (le_max_left _ _) hn) ρ χ W hW
  set Z := ∑ h' ∈ univ.filter (fun h' : ρ ≃ χ => ∀ u, W u (h' u) ≠ 0), μ h' with hZ
  have Zpos : 0 < Z := by
    obtain ⟨h, hh⟩ := exists_matching W hW.bisto.nonneg hW.bisto.row hW.bisto.col
    exact lt_of_lt_of_le (p2 h hh)
      (single_le_sum (fun x _ => p1 x) (mem_filter.2 ⟨mem_univ _, hh⟩))
  have νeq : ∀ h, muHat W μ h = (if ∀ u, W u (h u) ≠ 0 then μ h else 0) / Z := fun h => by
    unfold muHat
    rw [hZ]
  have νsup : ∀ h : ρ ≃ χ, (∀ u, W u (h u) ≠ 0) → muHat W μ h = μ h / Z := fun h hh => by
    rw [νeq, if_pos hh]
  have νns : ∀ h : ρ ≃ χ, ¬ (∀ u, W u (h u) ≠ 0) → muHat W μ h = 0 := fun h hh => by
    rw [νeq, if_neg hh, zero_div]
  have ν0 : ∀ h, 0 ≤ muHat W μ h := fun h => by
    rw [νeq]
    refine div_nonneg ?_ Zpos.le
    split_ifs
    · exact p1 h
    · exact le_rfl
  have act_supp : ∀ (h : ρ ≃ χ) (d : Circuit ρ), (∀ u, W u (h u) ≠ 0) → K h d ≠ 0 →
      ∀ u, W u (d.act h u) ≠ 0 := by
    intro h d hh hk u
    change W u (h (d.σ u)) ≠ 0
    by_cases hu : u ∈ d.rows
    · exact (p4 h d hk).2 u hu
    · rw [circuit_fix d hu]; exact hh u
  have inst : ∀ i : Fintype (Circuit ρ), i = circuitFintype ρ := fun i => Subsingleton.elim _ _
  have le_eps : ε n ≤ max (ε n) 0 := le_max_left _ _
  refine ⟨{
    ν := muHat W μ
    K := K
    Us := Us
    near := near
    ν0 := ν0
    ν1 := ?_
    νs := fun h hh => by
      by_contra c
      exact hh (νns h c)
    νpos := fun h hh => by rw [νsup h hh]; exact div_pos (p2 h hh) Zpos
    K0 := p3
    adm := fun h d hk => (p4 h d hk).1
    nz := fun h d hk => (p4 h d hk).2
    bal := fun h d hh => ?_
    Urev := fun d => (p6 d).1
    Ucard := fun d => (p6 d).2
    rowsU := p7
    loc := p8
    nearc := fun x => (p9 x).1
    nears := fun x => (p9 x).2
    sum_le := fun h hh u => ?_
    step_le := fun h hh u v => ?_
    avail := fun h hh S hS => ?_
    marg := fun u v => (p11 u v).trans
      (mul_le_mul_of_nonneg_right le_eps (hW.bisto.nonneg u v))
    dens := fun h => (p12 h).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
      (prod_nonneg fun u _ => hW.bisto.nonneg _ _))
    conc := p13 }⟩
  · rw [sum_congr rfl fun h _ => νeq h, ← sum_div, ← sum_filter, ← hZ, div_self Zpos.ne']
  · have bal := p5 h d hh
    by_cases hk : K h d = 0
    · rw [hk, mul_zero] at bal ⊢
      by_cases ha : ∀ u, W u (d.act h u) ≠ 0
      · rw [νsup _ ha, div_mul_eq_mul_div, ← bal, zero_div]
      · rw [νns _ ha, zero_mul]
    · rw [νsup h hh, νsup _ (act_supp h d hh hk), div_mul_eq_mul_div, div_mul_eq_mul_div, bal]
  · obtain ⟨i, _, _, q, _⟩ := p10 h hh
    obtain rfl := inst i
    exact le_of_eq_of_le (sum_congr (by ext; simp) fun _ _ => rfl) ((q u).trans (le_max_left _ _))
  · obtain ⟨i, _, q, _⟩ := p10 h hh
    obtain rfl := inst i
    have hq := (abs_le.1 (q u v)).2
    have W0 := hW.bisto.nonneg u (h v)
    have t1 := mul_le_mul_of_nonneg_right theta_bounds.2 W0
    have e1 := mul_le_mul_of_nonneg_right ((le_abs_self (ε n)).trans hsmall) W0
    have h2W : (2 : ℝ) * W u (h v) ≤ max C₂ 2 * W u (h v) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) W0
    have final := sub_le_iff_le_add.1 hq
    refine le_of_eq_of_le (sum_congr (by ext; simp) fun _ _ => rfl)
      (final.trans (le_trans ?_ h2W))
    linarith
  · obtain ⟨i, _, _, _, q⟩ := p10 h hh
    obtain rfl := inst i
    obtain ⟨Ex, e1, e2, e3⟩ := q S hS
    refine ⟨Ex, e1.trans (mul_le_mul_of_nonneg_right le_eps (Nat.cast_nonneg _)),
      fun u hu r hr => ?_, fun u hu => ?_⟩
    · exact (e2 u hu r hr).trans_eq (sum_congr (by ext; simp) fun _ _ => rfl)
    · exact le_of_eq_of_le (sum_congr (by ext; simp) fun _ _ => rfl) (e3 u hu)

/-! ## The sectors of a system of levels with landmarks -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

abbrev SRow (lev : ι → ZMod k) (R : Finset (ι × ι)) (s : ZMod k) :=
  {x : ι // lev x = s ∧ x ∉ exits R}

abbrev SCol (lev : ι → ZMod k) (R : Finset (ι × ι)) (s : ZMod k) :=
  {y : ι // lev y = s + 1 ∧ y ∉ entries R}

def sW (lev : ι → ZMod k) (R : Finset (ι × ι)) (Ps : ι → ι → ℝ) (s : ZMod k)
    (u : SRow lev R s) (v : SCol lev R s) : ℝ := Ps u.1 v.1

variable {lev : ι → ZMod k} {R : Finset (ι × ι)} {Ps : ι → ι → ℝ}

lemma sum_sW_row (F : FreeWeights lev R Ps) (s : ZMod k) (u : SRow lev R s) (g : ι → ℝ) :
    ∑ v : SCol lev R s, Ps u.1 v.1 * g v.1 = ∑ y, Ps u.1 y * g y := by
  rw [← sum_subtype (univ.filter fun y => lev y = s + 1 ∧ y ∉ entries R) (fun y => by simp)
    (fun y => Ps u.1 y * g y), sum_filter_of_ne]
  intro y _ h
  have := F.supp u.1 y (left_ne_zero_of_mul h)
  exact ⟨by rw [this.1, u.2.1], this.2.2⟩

lemma sum_sW_col (F : FreeWeights lev R Ps) (s : ZMod k) (v : SCol lev R s) (g : ι → ℝ) :
    ∑ u : SRow lev R s, Ps u.1 v.1 * g u.1 = ∑ x, Ps x v.1 * g x := by
  rw [← sum_subtype (univ.filter fun x => lev x = s ∧ x ∉ exits R) (fun x => by simp)
    (fun x => Ps x v.1 * g x), sum_filter_of_ne]
  intro x _ h
  have := F.supp x v.1 (left_ne_zero_of_mul h)
  refine ⟨?_, this.2.1⟩
  have e := this.1
  rw [v.2.1] at e
  exact (add_right_cancel e).symm

lemma sector_data {a B D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ}
    (L : LandmarkData a B D cd nn n lev R Ps) (s : ZMod k) :
    SectorData a B D cd nn n (sW lev R Ps s) := by
  have F := L.weights
  have card_le : ∀ (p : ι → Prop) [DecidablePred p], Fintype.card {x // p x} ≤ Fintype.card ι :=
    fun p _ => Fintype.card_subtype_le p
  refine ⟨⟨fun _ _ => F.nonneg _ _, fun u => ?_, fun v => ?_⟩, ⟨fun u => ?_, fun v => ?_, ?_⟩,
    ?_, ?_⟩
  · have h := sum_sW_row F s u (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans (F.row _ u.2.2)
  · have h := sum_sW_col F s v (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans (F.col _ v.2.2)
  · change ((univ.filter fun v : SCol lev R s => Ps u.1 v.1 ≠ 0).card : ℝ) ≤ _
    refine le_trans ?_ (L.dispersed.row_deg u.1)
    exact_mod_cast card_le_card_of_injOn (t := univ.filter fun y => Ps u.1 y ≠ 0)
      (fun v : SCol lev R s => v.1)
      (fun v hv => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩))
      Subtype.val_injective.injOn
  · change ((univ.filter fun u : SRow lev R s => Ps u.1 v.1 ≠ 0).card : ℝ) ≤ _
    refine le_trans ?_ (L.dispersed.col_deg v.1)
    exact_mod_cast card_le_card_of_injOn (t := univ.filter fun x => Ps x v.1 ≠ 0)
      (fun u : SRow lev R s => u.1)
      (fun u hu => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩))
      Subtype.val_injective.injOn
  · intro C hC S T hS hT f g
    set f' : ι → ℝ := fun x => if h : lev x = s ∧ x ∉ exits R then f ⟨x, h⟩ else 0 with hf
    set g' : ι → ℝ := fun y => if h : lev y = s + 1 ∧ y ∉ entries R then g ⟨y, h⟩ else 0 with hg
    have fe : ∀ u : SRow lev R s, f' u.1 = f u := fun u => by simp only [hf, dif_pos u.2]
    have ge : ∀ v : SCol lev R s, g' v.1 = g v := fun v => by simp only [hg, dif_pos v.2]
    set S' := S.map (Function.Embedding.subtype _) with hS'
    set T' := T.map (Function.Embedding.subtype _) with hT'
    have h := L.dispersed.localNorm C hC S' T' (by rwa [hS', card_map]) (by rwa [hT', card_map])
      f' g'
    simp only [hS', hT', sum_map, Function.Embedding.coe_subtype, fe, ge] at h
    exact h
  · intro f g
    set f' : ι → ℝ := fun x => if h : lev x = s ∧ x ∉ exits R then f ⟨x, h⟩ else 0 with hf
    set g' : ι → ℝ := fun y => if h : lev y = s + 1 ∧ y ∉ entries R then g ⟨y, h⟩ else 0 with hg
    have fe : ∀ u : SRow lev R s, f' u.1 = f u := fun u => by simp only [hf, dif_pos u.2]
    have ge : ∀ v : SCol lev R s, g' v.1 = g v := fun v => by simp only [hg, dif_pos v.2]
    have I : ∀ x, x ∈ levelSet lev s \ exits R ↔ lev x = s ∧ x ∉ exits R := fun x => by
      simp [levelSet]
    have J : ∀ y, y ∈ levelSet lev (s + 1) \ entries R ↔ lev y = s + 1 ∧ y ∉ entries R :=
      fun y => by simp [levelSet]
    obtain ⟨m, hm⟩ := L.gap s f' g'
    refine ⟨m, ?_⟩
    have inner : ∀ x, ∑ y ∈ levelSet lev (s + 1) \ entries R, Ps x y * (f' x - g' y) ^ 2 =
        ∑ v : SCol lev R s, Ps x v.1 * (f' x - g' v.1) ^ 2 := fun x =>
      sum_subtype _ J (fun y => Ps x y * (f' x - g' y) ^ 2)
    rw [sum_subtype _ I (fun x => (f' x - m) ^ 2), sum_subtype _ J (fun y => (g' y - m) ^ 2),
      sum_congr rfl fun x _ => inner x, sum_subtype _ I (fun x =>
        ∑ v : SCol lev R s, Ps x v.1 * (f' x - g' v.1) ^ 2)] at hm
    simp only [fe, ge] at hm
    exact hm
  · refine le_trans ?_ L.size
    rcases Nat.eq_zero_or_pos (Fintype.card (SRow lev R s)) with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast card_le _)

/-! ## Gluing matchings into a permutation of the pieces -/

variable (W : PartialWiring lev R) (F : FreeWeights lev R Ps)

lemma partner {x : ι} (h : x ∈ exits R) : ∃ y, (x, y) ∈ R := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 h
  exact ⟨p.2, hp⟩

def glueFun (lev : ι → ZMod k) (R : Finset (ι × ι)) (m : ∀ s, SRow lev R s ≃ SCol lev R s) (x : ι) :
    ι :=
  if h : x ∈ exits R then (partner h).choose else (m (lev x) ⟨x, rfl, h⟩).1

lemma glueFun_exit (m : ∀ s, SRow lev R s ≃ SCol lev R s) {x : ι} (h : x ∈ exits R) :
    (x, glueFun lev R m x) ∈ R := by
  unfold glueFun
  rw [dif_pos h]
  exact (partner h).choose_spec

lemma glueFun_free (m : ∀ s, SRow lev R s ≃ SCol lev R s) (s : ZMod k) (u : SRow lev R s) :
    glueFun lev R m u.1 = (m s u).1 := by
  obtain ⟨x, hx, hf⟩ := u
  subst hx
  unfold glueFun
  rw [dif_neg hf]

include W in
lemma glueFun_inj (m : ∀ s, SRow lev R s ≃ SCol lev R s) : Function.Injective (glueFun lev R m) := by
  intro x x' e
  have ent : ∀ z, z ∈ exits R → glueFun lev R m z ∈ entries R := fun z hz =>
    mem_image.2 ⟨_, glueFun_exit m hz, rfl⟩
  have fr : ∀ z (hz : z ∉ exits R), glueFun lev R m z = (m (lev z) ⟨z, rfl, hz⟩).1 := fun z hz =>
    glueFun_free m (lev z) ⟨z, rfl, hz⟩
  by_cases h : x ∈ exits R <;> by_cases h' : x' ∈ exits R
  · exact (W.matching _ (glueFun_exit m h) _ (glueFun_exit m h')).2 e
  · refine absurd (ent x h) ?_
    rw [e, fr x' h']
    exact (m _ _).2.2
  · refine absurd (ent x' h') ?_
    rw [← e, fr x h]
    exact (m _ _).2.2
  · rw [fr x h, fr x' h'] at e
    have lv : lev x = lev x' := by
      have h1 := (m (lev x) ⟨x, rfl, h⟩).2.1
      have h2 := (m (lev x') ⟨x', rfl, h'⟩).2.1
      rw [e, h2] at h1
      exact (add_right_cancel h1).symm
    have g1 := glueFun_free m (lev x') ⟨x, lv, h⟩
    have g2 := glueFun_free m (lev x') ⟨x', rfl, h'⟩
    have g3 : (m (lev x') ⟨x, lv, h⟩).1 = (m (lev x') ⟨x', rfl, h'⟩).1 := by
      rw [← g1, ← g2, fr x h, fr x' h']; exact e
    exact congrArg Subtype.val ((m (lev x')).injective (Subtype.ext g3))

def glue (m : ∀ s, SRow lev R s ≃ SCol lev R s) : Equiv.Perm ι :=
  Equiv.ofBijective (glueFun lev R m) (Finite.injective_iff_bijective.1 (glueFun_inj W m))

lemma glue_apply (m : ∀ s, SRow lev R s ≃ SCol lev R s) (x : ι) :
    glue W m x = glueFun lev R m x := rfl

lemma glue_free (m : ∀ s, SRow lev R s ≃ SCol lev R s) (s : ZMod k) (u : SRow lev R s) :
    glue W m u.1 = (m s u).1 := glueFun_free m s u

lemma glue_injective : Function.Injective (glue W) := by
  intro m m' e
  funext s
  refine Equiv.ext fun u => Subtype.ext ?_
  rw [← glue_free W m s u, ← glue_free W m' s u, e]

variable [NeZero k]

/-- Permutations of the pieces that extend the landmarks and stay on the support. -/
def Om (R : Finset (ι × ι)) (Ps : ι → ι → ℝ) : Finset (Equiv.Perm ι) :=
  univ.filter fun w => (∀ p ∈ R, w p.1 = p.2) ∧ ∀ x, x ∉ exits R → Ps x (w x) ≠ 0

lemma mem_Om {w : Equiv.Perm ι} :
    w ∈ Om R Ps ↔ (∀ p ∈ R, w p.1 = p.2) ∧ ∀ x, x ∉ exits R → Ps x (w x) ≠ 0 := by
  simp [Om]

include F in
lemma glue_mem (m : ∀ s, SRow lev R s ≃ SCol lev R s)
    (hm : ∀ s u, sW lev R Ps s u (m s u) ≠ 0) : glue W m ∈ Om R Ps := by
  refine mem_Om.2 ⟨fun p hp => ?_, fun x hx => ?_⟩
  · have h : p.1 ∈ exits R := mem_image_of_mem _ hp
    exact (W.matching _ (glueFun_exit m h) p hp).1 rfl
  · rw [glue_free W m (lev x) ⟨x, rfl, hx⟩]
    exact hm (lev x) ⟨x, rfl, hx⟩

lemma exit_entry (W : PartialWiring lev R) {w : Equiv.Perm ι} (hw : w ∈ Om R Ps) (x : ι) :
    x ∈ exits R ↔ w x ∈ entries R := by
  have h := (mem_Om.1 hw).1
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := partner hx
    exact mem_image.2 ⟨(x, y), hy, (h _ hy).symm⟩
  · intro hx
    obtain ⟨p, hp, e⟩ := mem_image.1 hx
    have : p.1 = x := w.injective ((h p hp).trans e)
    exact this ▸ mem_image_of_mem _ hp

include W F in
lemma lev_Om {w : Equiv.Perm ι} (hw : w ∈ Om R Ps) (x : ι) : lev (w x) = lev x + 1 := by
  by_cases hx : x ∈ exits R
  · obtain ⟨y, hy⟩ := partner hx
    rw [(mem_Om.1 hw).1 _ hy]
    exact W.step _ hy
  · exact (F.supp _ _ ((mem_Om.1 hw).2 x hx)).1

def mtFun {w : Equiv.Perm ι} (hw : w ∈ Om R Ps) (s : ZMod k) (u : SRow lev R s) :
    SCol lev R s :=
  ⟨w u.1, by rw [lev_Om W F hw, u.2.1], fun h => u.2.2 ((exit_entry W hw _).2 h)⟩

def mt {w : Equiv.Perm ι} (hw : w ∈ Om R Ps) (s : ZMod k) : SRow lev R s ≃ SCol lev R s :=
  Equiv.ofBijective (mtFun W F hw s) (by
    refine ⟨fun u u' e => Subtype.ext (w.injective (congrArg Subtype.val e)), fun v => ?_⟩
    have e : w (w.symm v.1) = v.1 := w.apply_symm_apply _
    have hx : w.symm v.1 ∉ exits R := fun h => v.2.2 (e ▸ (exit_entry W hw _).1 h)
    refine ⟨⟨w.symm v.1, ?_, hx⟩, Subtype.ext e⟩
    have := lev_Om W F hw (w.symm v.1)
    rw [e, v.2.1] at this
    exact (add_right_cancel this).symm)

lemma mt_apply {w : Equiv.Perm ι} (hw : w ∈ Om R Ps) (s : ZMod k) (u : SRow lev R s) :
    (mt W F hw s u).1 = w u.1 := rfl

lemma mt_supp {w : Equiv.Perm ι} (hw : w ∈ Om R Ps) (s : ZMod k) (u : SRow lev R s) :
    sW lev R Ps s u (mt W F hw s u) ≠ 0 := (mem_Om.1 hw).2 u.1 u.2.2

lemma glue_mt {w : Equiv.Perm ι} (hw : w ∈ Om R Ps) : glue W (mt W F hw) = w := by
  refine Equiv.ext fun x => ?_
  by_cases hx : x ∈ exits R
  · have h := glueFun_exit (mt W F hw) hx
    exact ((mem_Om.1 hw).1 _ h).symm
  · exact glue_free W _ (lev x) ⟨x, rfl, hx⟩

/-! ## The product law -/

variable (ν : ∀ s, (SRow lev R s ≃ SCol lev R s) → ℝ)

def law (h : Equiv.Perm ι) : ℝ := ∑ m, if glue W m = h then ∏ s, ν s (m s) else 0

lemma law_push (g : Equiv.Perm ι → ℝ) :
    ∑ h, law W ν h * g h = ∑ m, (∏ s, ν s (m s)) * g (glue W m) := by
  unfold law
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

lemma prob_law (E : Equiv.Perm ι → Prop) :
    prob (law W ν) E = ∑ m, if E (glue W m) then ∏ s, ν s (m s) else 0 := by
  have h := law_push W ν (fun h => if E h then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  unfold prob
  exact h

lemma law_glue (m : ∀ s, SRow lev R s ≃ SCol lev R s) : law W ν (glue W m) = ∏ s, ν s (m s) := by
  unfold law
  rw [sum_eq_single m]
  · rw [if_pos rfl]
  · intro m' _ ne
    rw [if_neg fun c => ne (glue_injective W c)]
  · exact fun c => absurd (mem_univ _) c

include F in
lemma law_supp (νs : ∀ s h, ν s h ≠ 0 → ∀ u, sW lev R Ps s u (h u) ≠ 0) {h : Equiv.Perm ι}
    (hh : law W ν h ≠ 0) : h ∈ Om R Ps ∧ ∃ m, glue W m = h := by
  obtain ⟨m, _, hm⟩ := exists_ne_zero_of_sum_ne_zero hh
  split_ifs at hm with e
  · subst e
    exact ⟨glue_mem W F m fun s => νs s _ (fun c => hm (prod_eq_zero (mem_univ s) c)), m, rfl⟩
  · exact absurd rfl hm

include F in
lemma productLaw_ok (ν0 : ∀ s h, 0 ≤ ν s h) (ν1 : ∀ s, ∑ h, ν s h = 1)
    (νs : ∀ s h, ν s h ≠ 0 → ∀ u, sW lev R Ps s u (h u) ≠ 0) {ε εn : ℝ} (ε0 : 0 ≤ ε) (hε : ε ≤ εn)
    (marg : ∀ s u v, |prob (ν s) (fun h => h u = v) - sW lev R Ps s u v| ≤ ε * sW lev R Ps s u v)
    (dens : ∀ s h, ν s h ≤ Real.exp ((1 + ε) * Fintype.card (SRow lev R s)) *
      ∏ u, sW lev R Ps s u (h u)) :
    ProductLawOK R Ps εn (law W ν) := by
  have law0 : ∀ h, 0 ≤ law W ν h := fun h => sum_nonneg fun m _ => by
    split_ifs
    · exact prod_nonneg fun s _ => ν0 _ _
    · exact le_rfl
  refine ⟨law0, ?_, fun h hh => ?_, fun x hx y => ?_, fun h => ?_⟩
  · have h := law_push W ν (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    exact sum_pi_mass ν ν1
  · exact mem_Om.1 (law_supp W F ν νs hh).1
  · have P0 : 0 ≤ Ps x y := F.nonneg _ _
    have e : prob (law W ν) (fun h => h x = y) =
        ∑ a, ν (lev x) a * (if (a ⟨x, rfl, hx⟩).1 = y then 1 else 0) := by
      rw [prob_law, ← sum_pi_one ν ν1 (lev x) (fun a => if (a ⟨x, rfl, hx⟩).1 = y then 1 else 0)]
      refine sum_congr rfl fun m _ => ?_
      rw [glue_free W m (lev x) ⟨x, rfl, hx⟩, mul_ite, mul_one, mul_zero]
      split_ifs <;> rfl
    rw [e]
    by_cases hy : lev y = lev x + 1 ∧ y ∉ entries R
    · have e2 : ∑ a, ν (lev x) a * (if (a ⟨x, rfl, hx⟩).1 = y then 1 else 0) =
          prob (ν (lev x)) (fun a => a ⟨x, rfl, hx⟩ = ⟨y, hy⟩) := by
        unfold prob
        refine sum_congr rfl fun a _ => ?_
        rw [mul_ite, mul_one, mul_zero]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (Subtype.ext h1) h2
        · exact absurd (congrArg Subtype.val h2) h1
        · rfl
      rw [e2]
      exact (marg (lev x) ⟨x, rfl, hx⟩ ⟨y, hy⟩).trans (mul_le_mul_of_nonneg_right hε P0)
    · have z : Ps x y = 0 := by
        by_contra c
        exact hy ⟨(F.supp _ _ c).1, (F.supp _ _ c).2.2⟩
      have e2 : ∑ a, ν (lev x) a * (if (a ⟨x, rfl, hx⟩).1 = y then 1 else 0) = 0 :=
        sum_eq_zero fun a _ => by
          rw [if_neg (fun c : (a ⟨x, rfl, hx⟩).1 = y => hy (c ▸ (a ⟨x, rfl, hx⟩).2)), mul_zero]
      rw [e2, z]; simp
  · have rhs0 : 0 ≤ Real.exp ((1 + εn) * (univ \ exits R).card) *
        ∏ x ∈ univ \ exits R, Ps x (h x) :=
      mul_nonneg (Real.exp_pos _).le (prod_nonneg fun x _ => F.nonneg _ _)
    by_cases hh : law W ν h = 0
    · rw [hh]; exact rhs0
    obtain ⟨_, m, rfl⟩ := law_supp W F ν νs hh
    rw [law_glue]
    have fib : ∀ s, (univ \ exits R).filter (fun x => lev x = s) =
        univ.filter fun x => lev x = s ∧ x ∉ exits R := fun s => by
      ext x; simp [and_comm]
    have card : ((univ \ exits R).card : ℝ) = ∑ s, (Fintype.card (SRow lev R s) : ℝ) := by
      rw [card_eq_sum_card_fiberwise (f := lev) (t := univ) fun _ _ => mem_univ _, Nat.cast_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [fib, Fintype.card_subtype]
    have prodP : ∏ x ∈ univ \ exits R, Ps x (glue W m x) =
        ∏ s, ∏ u : SRow lev R s, sW lev R Ps s u (m s u) := by
      rw [← prod_fiberwise (univ \ exits R) lev (fun x => Ps x (glue W m x))]
      refine prod_congr rfl fun s _ => ?_
      rw [fib, prod_subtype (p := fun x => lev x = s ∧ x ∉ exits R) _ (fun x => by simp)]
      exact prod_congr rfl fun u _ => by rw [glue_free W m s u]; rfl
    rw [prodP, card, mul_sum, Real.exp_sum, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun s _ => ν0 _ _) fun s _ => (dens s (m s)).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (prod_nonneg fun u _ => F.nonneg _ _)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

include F in
lemma matrix_conc (ν0 : ∀ s h, 0 ≤ ν s h) (ν1 : ∀ s, ∑ h, ν s h = 1) {d : ℕ} (C C' η δ p : ℝ)
    (C0 : 0 ≤ C) (δ0 : 0 < δ) (η0 : 0 ≤ η) (hC' : C * (1 + k * δ) ≤ C')
    (H : ∀ s, ∀ A : SRow lev R s → SCol lev R s → Matrix (Fin d) (Fin d) ℝ,
      (∀ u v, (A u v).PosSemidef ∧ ((η * δ⁻¹) • 1 - A u v).PosSemidef) →
      (1 - ∑ u, ∑ v, sW lev R Ps s u v • A u v).PosSemidef →
      prob (ν s) (fun h => ¬ (C • 1 - ∑ u, A u (h u)).PosSemidef) ≤ p)
    (A : ι → ι → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ x y, (A x y).PosSemidef ∧ (η • 1 - A x y).PosSemidef)
    (hsum : (1 - ∑ x, ∑ y, Ps x y • A x y).PosSemidef) :
    prob (law W ν) (fun h => ¬ (C' • 1 - ∑ x ∈ univ \ exits R, A x (h x)).PosSemidef) ≤
      k * p := by
  set E : ZMod k → Matrix (Fin d) (Fin d) ℝ := fun s =>
    ∑ u : SRow lev R s, ∑ v : SCol lev R s, sW lev R Ps s u v • A u.1 v.1 with hE
  set X : ∀ s, (SRow lev R s ≃ SCol lev R s) → Matrix (Fin d) (Fin d) ℝ := fun s a =>
    ∑ u, A u.1 (a u).1 with hX
  have bad : ∀ s, prob (ν s) (fun a => ¬ (C • (E s + δ • 1) - X s a).PosSemidef) ≤ p := fun s =>
    sector_conc (sW lev R Ps s) (fun _ _ => F.nonneg _ _) (ν s) (ν0 s) C η δ p δ0 η0 (H s)
      (fun u v => A u.1 v.1) (fun u v => hA _ _)
  -- the total of the sectors
  have Esum : ∑ s, E s = ∑ x, ∑ y, Ps x y • A x y := by
    have inner : ∀ s (u : SRow lev R s),
        ∑ v : SCol lev R s, sW lev R Ps s u v • A u.1 v.1 = ∑ y, Ps u.1 y • A u.1 y := by
      intro s u
      change ∑ v : SCol lev R s, Ps u.1 v.1 • A u.1 v.1 = _
      rw [← sum_subtype (univ.filter fun y => lev y = s + 1 ∧ y ∉ entries R) (fun y => by simp)
        (fun y => Ps u.1 y • A u.1 y), sum_filter_of_ne]
      intro y _ h
      have c : Ps u.1 y ≠ 0 := fun c => h (by rw [c, zero_smul])
      have := F.supp u.1 y c
      exact ⟨by rw [this.1, u.2.1], this.2.2⟩
    have s1 : ∀ s, E s = ∑ x ∈ (univ \ exits R).filter (fun x => lev x = s),
        ∑ y, Ps x y • A x y := by
      intro s
      simp only [hE, inner]
      rw [← sum_subtype (p := fun x => lev x = s ∧ x ∉ exits R)
        ((univ \ exits R).filter (fun x => lev x = s)) (fun x => by simp [and_comm])
        (fun x => ∑ y, Ps x y • A x y)]
    rw [sum_congr rfl fun s _ => s1 s, sum_fiberwise]
    refine sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun y _ => ?_
    have hx' : x ∈ exits R := by simpa using hx
    have : Ps x y = 0 := by
      by_contra c
      exact (F.supp _ _ c).2.1 hx'
    rw [this, zero_smul]
  have Xsum : ∀ m : ∀ s, SRow lev R s ≃ SCol lev R s,
      ∑ x ∈ univ \ exits R, A x (glue W m x) = ∑ s, X s (m s) := by
    intro m
    rw [← sum_fiberwise (univ \ exits R) lev (fun x => A x (glue W m x))]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_subtype (p := fun x => lev x = s ∧ x ∉ exits R) _ (fun x => by simp [and_comm])]
    exact sum_congr rfl fun u _ => by rw [glue_free W m s u]
  have mass0 : ∀ m : ∀ s, SRow lev R s ≃ SCol lev R s, 0 ≤ ∏ s, ν s (m s) := fun m =>
    prod_nonneg fun s _ => ν0 _ _
  have good : ∀ m : ∀ s, SRow lev R s ≃ SCol lev R s,
      (∀ s, (C • (E s + δ • 1) - X s (m s)).PosSemidef) →
      (C' • 1 - ∑ x ∈ univ \ exits R, A x (glue W m x)).PosSemidef := by
    intro m hm
    have h1 := psd_sum univ (fun s => C • (E s + δ • 1) - X s (m s)) fun s _ => hm s
    have h2 := hsum.smul C0
    have h3 : ((C' - C * (1 + k * δ)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      PosSemidef.one.smul (sub_nonneg.2 hC')
    have e : C' • (1 : Matrix (Fin d) (Fin d) ℝ) - ∑ x ∈ univ \ exits R, A x (glue W m x) =
        (∑ s, (C • (E s + δ • 1) - X s (m s))) + C • (1 - ∑ x, ∑ y, Ps x y • A x y) +
          (C' - C * (1 + k * δ)) • 1 := by
      have c : ∑ s : ZMod k, δ • (1 : Matrix (Fin d) (Fin d) ℝ) = ((k : ℝ) * δ) • 1 := by
        rw [sum_const, card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [Xsum, ← Esum, sum_sub_distrib, ← smul_sum, sum_add_distrib, c]
      module
    rw [e]
    exact (h1.add h2).add h3
  rw [prob_law]
  have union : ∀ m : ∀ s, SRow lev R s ≃ SCol lev R s,
      (if ¬ (C' • 1 - ∑ x ∈ univ \ exits R, A x (glue W m x)).PosSemidef then
        ∏ s, ν s (m s) else 0) ≤
      ∑ t, (∏ s, ν s (m s)) * (if ¬ (C • (E t + δ • 1) - X t (m t)).PosSemidef then 1 else 0) := by
    intro m
    have nn : ∀ t ∈ univ, 0 ≤ (∏ s, ν s (m s)) *
        (if ¬ (C • (E t + δ • 1) - X t (m t)).PosSemidef then (1 : ℝ) else 0) := fun t _ =>
      mul_nonneg (mass0 m) (by split_ifs <;> norm_num)
    split_ifs with h
    · exact sum_nonneg nn
    · obtain ⟨t, ht⟩ := not_forall.1 fun c => h (good m c)
      refine le_trans ?_ (single_le_sum nn (mem_univ t))
      rw [if_pos ht, mul_one]
  refine (sum_le_sum (g := fun m => ∑ t, (∏ s, ν s (m s)) *
      (if ¬ (C • (E t + δ • 1) - X t (m t)).PosSemidef then (1 : ℝ) else 0)) fun m _ => by
    convert union m).trans ?_
  rw [sum_comm]
  have each : ∀ t, ∑ m : ∀ s, SRow lev R s ≃ SCol lev R s, (∏ s, ν s (m s)) *
      (if ¬ (C • (E t + δ • 1) - X t (m t)).PosSemidef then (1 : ℝ) else 0) ≤ p := by
    intro t
    rw [sum_pi_one ν ν1 t (fun a => if ¬ (C • (E t + δ • 1) - X t a).PosSemidef then 1 else 0)]
    refine le_trans (le_of_eq ?_) (bad t)
    unfold prob
    exact sum_congr rfl fun a _ => by rw [mul_ite, mul_one, mul_zero]; split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1
  refine (sum_le_sum fun t _ => each t).trans_eq ?_
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

end

end Realization.Landmarks
