module

public import IndepPos.Mixing

/-!
# Poincaré inequality on the truncated family

`Est S x` : the move of `x` at `S` is *essential*; either `x` is a kept element of `R` (vertical move), or `x` is outside
`R` and the part of `S` in `R` is contained in the cores of both ends (link). `gamma_gap` : a Poincaré inequality on `Γ`
for the essential moves, deduced from the one on `base`.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The cube -/

/-- Variance on the cube of the subsets of `U`. -/
lemma cube_var (g : Finset V → ℝ) (U : Finset V) :
    2 ^ U.card * ∑ Y ∈ U.powerset, g Y ^ 2 - (∑ Y ∈ U.powerset, g Y) ^ 2 ≤
      2 ^ U.card * ∑ Y ∈ U.powerset, ∑ r ∈ Y, (g Y - g (Y.erase r)) ^ 2 := by
  induction U using Finset.induction_on generalizing g with
  | empty => simp
  | insert a U ha ih =>
    have h0 := ih g
    have h1 := ih fun Y => g (insert a Y)
    simp only [sum_powerset_insert ha, card_insert_of_notMem ha, pow_succ (2 : ℝ) U.card]
    set N : ℝ := 2 ^ U.card with hN
    have hNpos : 0 < N := by positivity
    have e1 : ∑ Y ∈ U.powerset, ∑ r ∈ insert a Y, (g (insert a Y) - g ((insert a Y).erase r)) ^ 2 =
        ∑ Y ∈ U.powerset, (g (insert a Y) - g Y) ^ 2 +
          ∑ Y ∈ U.powerset, ∑ r ∈ Y, (g (insert a Y) - g (insert a (Y.erase r))) ^ 2 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun Y hY => ?_
      have haY : a ∉ Y := fun h => ha (mem_powerset.1 hY h)
      rw [sum_insert haY, erase_insert haY]
      congr 1
      refine sum_congr rfl fun r hr => ?_
      rw [erase_insert_of_ne (by rintro rfl; exact haY hr)]
    rw [e1]
    set S0 := ∑ Y ∈ U.powerset, g Y
    set S1 := ∑ Y ∈ U.powerset, g (insert a Y)
    set Q0 := ∑ Y ∈ U.powerset, g Y ^ 2
    set Q1 := ∑ Y ∈ U.powerset, g (insert a Y) ^ 2
    set E0 := ∑ Y ∈ U.powerset, ∑ r ∈ Y, (g Y - g (Y.erase r)) ^ 2
    set E1 := ∑ Y ∈ U.powerset, ∑ r ∈ Y, (g (insert a Y) - g (insert a (Y.erase r))) ^ 2
    set D := ∑ Y ∈ U.powerset, (g (insert a Y) - g Y) ^ 2 with hD
    have h2 : (S1 - S0) ^ 2 ≤ N * D := by
      have := sq_sum_le_card_mul_sum_sq (s := U.powerset) (f := fun Y => g (insert a Y) - g Y)
      rw [sum_sub_distrib, card_powerset] at this
      push_cast at this
      exact this
    have hD0 : 0 ≤ N * D := (sq_nonneg _).trans h2
    nlinarith [sq_nonneg (S1 + S0)]

/-- Poincaré inequality on the cube of the subsets of `U`. -/
lemma cube_gap (g : Finset V → ℝ) (U : Finset V) : ∃ c : ℝ, ∑ Y ∈ U.powerset, (g Y - c) ^ 2 ≤
    ∑ Y ∈ U.powerset, ∑ r ∈ Y, (g Y - g (Y.erase r)) ^ 2 := by
  have h := cube_var g U
  set N : ℝ := 2 ^ U.card with hN
  have hNpos : 0 < N := by positivity
  refine ⟨(∑ Y ∈ U.powerset, g Y) / N, ?_⟩
  set c := (∑ Y ∈ U.powerset, g Y) / N with hc
  have hS : ∑ Y ∈ U.powerset, g Y = N * c := by rw [hc]; field_simp
  have e : ∑ Y ∈ U.powerset, (g Y - c) ^ 2 = ∑ Y ∈ U.powerset, g Y ^ 2 - N * c ^ 2 := by
    have : ∑ Y ∈ U.powerset, (g Y - c) ^ 2 =
        ∑ Y ∈ U.powerset, g Y ^ 2 - 2 * c * ∑ Y ∈ U.powerset, g Y + ∑ _Y ∈ U.powerset, c ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun Y _ => by ring
    rw [this, hS, sum_const, card_powerset, nsmul_eq_mul]
    push_cast; ring
  rw [e]
  rw [hS] at h
  have : N * (∑ Y ∈ U.powerset, g Y ^ 2 - N * c ^ 2) ≤
      N * ∑ Y ∈ U.powerset, ∑ r ∈ Y, (g Y - g (Y.erase r)) ^ 2 := by linarith
  exact le_of_mul_le_mul_left this hNpos

namespace Setup

variable {s : Setup V}

/-! ## Blocks -/

lemma union_sdiff_R {X Y : Finset V} (hX : X ∈ s.base) (hY : Y ⊆ s.R) : (X ∪ Y) \ s.R = X := by
  ext a
  have := (mem_base.1 hX).2
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact h
    · exact absurd (hY h) h'
  · exact fun h => ⟨Or.inl h, fun h' => disjoint_left.1 this h h'⟩

lemma union_inter_R {X Y : Finset V} (hX : X ∈ s.base) (hY : Y ⊆ s.R) : (X ∪ Y) ∩ s.R = Y := by
  ext a
  have := (mem_base.1 hX).2
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h' (disjoint_left.1 this h)
    · exact h
  · exact fun h => ⟨Or.inr h, hY h⟩

lemma av_union {X Y : Finset V} (hY : Y ⊆ s.R) : s.av (X ∪ Y) = s.av X :=
  av_congr fun a ha => by
    rw [mem_union]
    exact ⟨fun h => h.resolve_right fun h' => ha (hY h'), Or.inl⟩

lemma union_mem_Γ {X Y : Finset V} (hX : X ∈ s.base) (hY : Y ⊆ s.kept X) : X ∪ Y ∈ s.Γ := by
  have hYR := hY.trans (kept_subset_R X)
  rw [mem_Γ, union_inter_R hX hYR, kept_congr (av_union hYR)]
  refine ⟨fun a ha b hb hadj => ?_, hY⟩
  rw [mem_union] at ha hb
  have hav : ∀ r ∈ Y, ∀ a ∈ X, ¬ s.H.Adj r a := fun r hr => (mem_av.1 (kept_subset X (hY hr))).2
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (mem_base.1 hX).1 a ha b hb hadj
  · exact hav b hb a ha hadj.symm
  · exact hav a ha b hb hadj
  · exact s.indep a (hYR ha) b (hYR hb) hadj

lemma sdiff_R_mem_base {S : Finset V} (hS : s.Ind S) : S \ s.R ∈ s.base :=
  mem_base.2 ⟨hS.mono sdiff_subset, sdiff_disjoint⟩

/-- Sum over the truncated family, block by block. -/
lemma sum_Γ (F : Finset V → ℝ) :
    ∑ S ∈ s.Γ, F S = ∑ X ∈ s.base, ∑ Y ∈ (s.kept X).powerset, F (X ∪ Y) := by
  rw [← sum_fiberwise_of_maps_to (s := s.Γ) (t := s.base) (g := fun S => S \ s.R)
    fun S hS => sdiff_R_mem_base (mem_Γ.1 hS).1]
  refine sum_congr rfl fun X hX => ?_
  symm
  refine sum_bij (fun Y _ => X ∪ Y) (fun Y hY => ?_) (fun Y hY Y' hY' h => ?_) (fun S hS => ?_) fun _ _ => rfl
  · have hY := mem_powerset.1 hY
    exact mem_filter.2 ⟨union_mem_Γ hX hY, union_sdiff_R hX (hY.trans (kept_subset_R X))⟩
  · have hY := (mem_powerset.1 hY).trans (kept_subset_R X)
    have hY' := (mem_powerset.1 hY').trans (kept_subset_R X)
    rw [← union_inter_R hX hY, h, union_inter_R hX hY']
  · obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    subst hS2
    refine ⟨S ∩ s.R, mem_powerset.2 ?_, sdiff_union_inter S s.R⟩
    rw [kept_congr (av_sdiff_R S)]
    exact (mem_Γ.1 hS1).2

/-! ## Essential moves -/

/-- Horizontal essential move. -/
def link (s : Setup V) (S : Finset V) (p : V) : Prop :=
  p ∉ s.R ∧ (∀ a ∈ S, a ∉ s.R → ¬ s.H.Adj p a) ∧ S ∩ s.R ⊆ s.core S ∩ s.core (tog p S)

/-- Essential move. -/
def Est (s : Setup V) (S : Finset V) (x : V) : Prop := x ∈ s.kept S ∨ s.link S x

instance (S : Finset V) : DecidablePred (s.link S) := fun p => by unfold link; infer_instance
instance (S : Finset V) : DecidablePred (s.Est S) := fun p => by unfold Est; infer_instance

/-- Energy of the essential moves. -/
noncomputable def EΓ (s : Setup V) (f : Finset V → ℝ) : ℝ :=
  ∑ S ∈ s.Γ, ∑ x ∈ univ.filter (s.Est S), (f S - f (tog x S)) ^ 2

/-- Poincaré inequality on `Γ` for the essential moves. -/
def GammaGap (s : Setup V) (K : ℝ) : Prop :=
  ∀ f : Finset V → ℝ, ∃ c : ℝ, ∑ S ∈ s.Γ, (f S - c) ^ 2 ≤ K * s.EΓ f

/-- Common core of `X` and `X.erase v`. -/
def cc (s : Setup V) (X : Finset V) (v : V) : Finset V := s.core X ∩ s.core (X.erase v)

/-- Vertical energy of a block. -/
noncomputable def vert (s : Setup V) (f : Finset V → ℝ) (X : Finset V) : ℝ :=
  ∑ Y ∈ (s.kept X).powerset, ∑ r ∈ Y, (f (X ∪ Y) - f (X ∪ Y.erase r)) ^ 2

/-- Energy of the links between two blocks. -/
noncomputable def hor (s : Setup V) (f : Finset V → ℝ) (X : Finset V) (v : V) : ℝ :=
  ∑ Y ∈ (s.cc X v).powerset, (f (X ∪ Y) - f (X.erase v ∪ Y)) ^ 2

lemma vert_nonneg (f : Finset V → ℝ) (X : Finset V) : 0 ≤ s.vert f X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma hor_nonneg (f : Finset V → ℝ) (X : Finset V) (v : V) : 0 ≤ s.hor f X v := sum_nonneg fun _ _ => sq_nonneg _

lemma cc_subset (X : Finset V) (v : V) : s.cc X v ⊆ s.kept X := inter_subset_left.trans (core_subset X)
lemma cc_subset' (X : Finset V) (v : V) : s.cc X v ⊆ s.kept (X.erase v) := inter_subset_right.trans (core_subset _)

lemma energy_split (f : Finset V → ℝ) :
    ∑ X ∈ s.base, (s.vert f X + ∑ v ∈ X, s.hor f X v) ≤ s.EΓ f := by
  unfold EΓ
  rw [sum_Γ]
  refine sum_le_sum fun X hX => ?_
  have e1 : ∑ v ∈ X, s.hor f X v = ∑ Y ∈ (s.kept X).powerset, ∑ v ∈ X.filter (fun v => Y ⊆ s.cc X v),
      (f (X ∪ Y) - f (X.erase v ∪ Y)) ^ 2 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    unfold hor
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext Y
    rw [mem_powerset, mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans (cc_subset X v), h⟩, fun h => h.2⟩
  rw [e1, vert, ← sum_add_distrib]
  refine sum_le_sum fun Y hY => ?_
  have hY := mem_powerset.1 hY
  have hYR := hY.trans (kept_subset_R X)
  have hXR := (mem_base.1 hX).2
  have hdis : Disjoint Y (X.filter fun v => Y ⊆ s.cc X v) :=
    disjoint_left.2 fun a ha ha' => disjoint_left.1 hXR (mem_filter.1 ha').1 (hYR ha)
  have e2 : ∀ r ∈ Y, X ∪ Y.erase r = tog r (X ∪ Y) := fun r hr => by
    rw [tog_of_mem (mem_union_right _ hr), erase_union_distrib,
      erase_eq_of_notMem fun h => disjoint_left.1 hXR h (hYR hr)]
  have e3 : ∀ v ∈ X, X.erase v ∪ Y = tog v (X ∪ Y) := fun v hv => by
    rw [tog_of_mem (mem_union_left _ hv), erase_union_distrib,
      erase_eq_of_notMem (s := Y) fun h => disjoint_left.1 hXR hv (hYR h)]
  have e4 : ∑ r ∈ Y, (f (X ∪ Y) - f (X ∪ Y.erase r)) ^ 2 = ∑ r ∈ Y, (f (X ∪ Y) - f (tog r (X ∪ Y))) ^ 2 :=
    sum_congr rfl fun r hr => by rw [e2 r hr]
  have e5 : ∑ v ∈ X.filter (fun v => Y ⊆ s.cc X v), (f (X ∪ Y) - f (X.erase v ∪ Y)) ^ 2 =
      ∑ v ∈ X.filter (fun v => Y ⊆ s.cc X v), (f (X ∪ Y) - f (tog v (X ∪ Y))) ^ 2 :=
    sum_congr rfl fun v hv => by rw [e3 v (mem_filter.1 hv).1]
  rw [e4, e5, ← sum_union hdis]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rcases mem_union.1 hx with hx | hx
  · left; rw [kept_congr (av_union hYR)]; exact hY hx
  · right
    obtain ⟨hxX, hxY⟩ := mem_filter.1 hx
    refine ⟨disjoint_left.1 hXR hxX, fun a ha haR hadj => ?_, ?_⟩
    · rcases mem_union.1 ha with ha | ha
      · exact (mem_base.1 hX).1 x hxX a ha hadj
      · exact haR (hYR ha)
    · rw [union_inter_R hX hYR, core_congr (av_union hYR), ← e3 x hxX, core_congr (av_union hYR)]
      exact hxY

/-- **The truncated family has a polynomial gap** if the truncated weights on `base` do. -/
theorem gamma_gap {K : ℝ} (hK : 0 ≤ K) (h : s.BaseGap K) (hV : 0 < Fintype.card V) :
    s.GammaGap (2 + K * (12 * 2 ^ (s.Δ + 2) * Fintype.card V)) := by
  intro f
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast hV
  have hc : ∀ X : Finset V, ∃ c : ℝ, ∑ Y ∈ (s.kept X).powerset, (f (X ∪ Y) - c) ^ 2 ≤ s.vert f X := fun X =>
    cube_gap (fun Y => f (X ∪ Y)) (s.kept X)
  choose c hc using hc
  obtain ⟨m, hm⟩ := h c
  refine ⟨m, ?_⟩
  set VV := ∑ X ∈ s.base, s.vert f X with hVV
  set HH := ∑ X ∈ s.base, ∑ v ∈ X, s.hor f X v with hHH
  have hVV0 : 0 ≤ VV := sum_nonneg fun X _ => vert_nonneg f X
  have hHH0 : 0 ≤ HH := sum_nonneg fun X _ => sum_nonneg fun v _ => hor_nonneg f X v
  have hE : VV + HH ≤ s.EΓ f := by
    rw [hVV, hHH, ← sum_add_distrib]; exact energy_split f
  -- comparison of the constants of neighbouring blocks
  have h1 : ∀ X, ∀ v ∈ X, s.nu X * (c X - c (X.erase v)) ^ 2 ≤
      3 * 2 ^ (s.Δ + 2) * (s.vert f X + s.hor f X v + s.vert f (X.erase v)) := by
    intro X v hv
    set J := s.cc X v with hJ
    have k1 : 2 ^ J.card * (c X - c (X.erase v)) ^ 2 ≤
        3 * (s.vert f X + s.hor f X v + s.vert f (X.erase v)) := by
      have a1 : ∑ Y ∈ J.powerset, (f (X ∪ Y) - c X) ^ 2 ≤ s.vert f X :=
        (sum_le_sum_of_subset_of_nonneg (powerset_mono.2 (cc_subset X v)) fun _ _ _ => sq_nonneg _).trans (hc X)
      have a2 : ∑ Y ∈ J.powerset, (f (X.erase v ∪ Y) - c (X.erase v)) ^ 2 ≤ s.vert f (X.erase v) :=
        (sum_le_sum_of_subset_of_nonneg (powerset_mono.2 (cc_subset' X v)) fun _ _ _ => sq_nonneg _).trans (hc _)
      calc 2 ^ J.card * (c X - c (X.erase v)) ^ 2 = ∑ _Y ∈ J.powerset, (c X - c (X.erase v)) ^ 2 := by
            rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ Y ∈ J.powerset, 3 * ((f (X ∪ Y) - c X) ^ 2 + (f (X ∪ Y) - f (X.erase v ∪ Y)) ^ 2 +
              (f (X.erase v ∪ Y) - c (X.erase v)) ^ 2) := by
            refine sum_le_sum fun Y _ => ?_
            nlinarith [sq_nonneg ((f (X ∪ Y) - c X) + (f (X ∪ Y) - f (X.erase v ∪ Y))),
              sq_nonneg ((f (X ∪ Y) - c X) + (f (X.erase v ∪ Y) - c (X.erase v))),
              sq_nonneg ((f (X ∪ Y) - f (X.erase v ∪ Y)) - (f (X.erase v ∪ Y) - c (X.erase v)))]
        _ ≤ _ := by
            rw [← mul_sum, sum_add_distrib, sum_add_distrib]
            unfold hor
            linarith
    have k2 : s.nu X ≤ 2 ^ (s.Δ + 2) * 2 ^ J.card := by
      unfold nu
      rw [← pow_add]
      refine pow_le_pow_right₀ one_le_two ?_
      have := (card_core (s := s) X v).1
      rw [tog_of_mem hv] at this
      change _ ≤ J.card + s.Δ + 2 at this
      omega
    calc _ ≤ 2 ^ (s.Δ + 2) * 2 ^ J.card * (c X - c (X.erase v)) ^ 2 := mul_le_mul_of_nonneg_right k2 (sq_nonneg _)
      _ = 2 ^ (s.Δ + 2) * (2 ^ J.card * (c X - c (X.erase v)) ^ 2) := by ring
      _ ≤ 2 ^ (s.Δ + 2) * (3 * (s.vert f X + s.hor f X v + s.vert f (X.erase v))) :=
          mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = _ := by ring
  have h2 : s.En c ≤ 3 * 2 ^ (s.Δ + 2) * (2 * n * (VV + HH)) := by
    have a1 : ∑ X ∈ s.base, ∑ v ∈ X, s.vert f X ≤ n * VV := by
      rw [hVV, mul_sum]
      refine sum_le_sum fun X _ => ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (vert_nonneg f X)
      rw [hn]; exact_mod_cast card_le_univ X
    have a2 : ∑ X ∈ s.base, ∑ v ∈ X, s.vert f (X.erase v) ≤ n * VV := by
      have e1 : ∑ X ∈ s.base, ∑ v ∈ X, s.vert f (X.erase v) =
          ∑ v : V, ∑ X ∈ s.base.filter (fun X => v ∈ X), s.vert f (X.erase v) := by
        simp only [sum_filter]
        rw [sum_comm]
        exact sum_congr rfl fun X _ => by rw [sum_ite_mem, univ_inter]
      rw [e1]
      refine (sum_le_sum fun v _ => sum_erase_le (s.vert f) (vert_nonneg f) v).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    unfold En
    calc _ ≤ ∑ X ∈ s.base, ∑ v ∈ X, 3 * 2 ^ (s.Δ + 2) * (s.vert f X + s.hor f X v + s.vert f (X.erase v)) :=
          sum_le_sum fun X _ => sum_le_sum fun v hv => h1 X v hv
      _ = 3 * 2 ^ (s.Δ + 2) * (∑ X ∈ s.base, ∑ v ∈ X, s.vert f X + HH +
            ∑ X ∈ s.base, ∑ v ∈ X, s.vert f (X.erase v)) := by
          simp only [← mul_sum, sum_add_distrib]; rw [hHH]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
  have h3 : ∑ S ∈ s.Γ, (f S - m) ^ 2 ≤ 2 * VV + 2 * ∑ X ∈ s.base, s.nu X * (c X - m) ^ 2 := by
    rw [sum_Γ, hVV, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    have a1 : s.nu X * (c X - m) ^ 2 = ∑ _Y ∈ (s.kept X).powerset, (c X - m) ^ 2 := by
      rw [sum_const, card_powerset, nsmul_eq_mul]; unfold nu; push_cast; ring
    rw [a1]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hc X) two_pos.le) le_rfl)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun Y _ => ?_
    nlinarith [sq_nonneg ((f (X ∪ Y) - c X) - (c X - m))]
  have h4 := mul_le_mul_of_nonneg_left h2 hK
  have h5 : K * (3 * 2 ^ (s.Δ + 2) * (2 * n * (VV + HH))) ≤ K * (3 * 2 ^ (s.Δ + 2) * (2 * n * s.EΓ f)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE ?_) ?_) hK <;> positivity
  have e : (2 + K * (12 * 2 ^ (s.Δ + 2) * n)) * s.EΓ f =
      2 * s.EΓ f + 2 * (K * (3 * 2 ^ (s.Δ + 2) * (2 * n * s.EΓ f))) := by ring
  rw [e]
  linarith

end Setup

end IndepPos
