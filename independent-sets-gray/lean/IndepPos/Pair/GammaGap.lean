module

public import IndepPos.Pair.Mixing

/-!
# Poincaré inequality on the truncated family (general case)

Same proof as `IndepPos/GammaGap.lean`; inside a block, the inequality comes from `gap_of_narrow`.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Pack

variable {s : Pack V}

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

lemma av_union {X Y : Finset V} (hY : Y ⊆ s.R) : s.av (X ∪ Y) = s.av X := av_congr (eqv_union hY)

lemma sdiff_R_mem_base {S : Finset V} (hS : s.Ind S) : S \ s.R ∈ s.base :=
  mem_base.2 ⟨hS.mono sdiff_subset, sdiff_disjoint⟩

lemma union_indep {X Y : Finset V} (hX : X ∈ s.base) (hY : Y ∈ sub s.H (s.av X)) : s.Ind (X ∪ Y) := by
  obtain ⟨hY1, hY2⟩ := mem_sub.1 hY
  intro a ha b hb hadj
  have hXR := (mem_base.1 hX).2
  have hav : ∀ r ∈ Y, ∀ a ∈ X, ¬ s.H.Adj r a := fun r hr a ha =>
    (mem_av.1 (hY1 hr)).2 a ha (disjoint_left.1 hXR ha)
  rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
  · exact (mem_base.1 hX).1 a ha b hb hadj
  · exact hav b hb a ha hadj.symm
  · exact hav a ha b hb hadj
  · exact hY2 a ha b hb hadj

/-- Sum over a family of independent sets, block by block. -/
lemma sum_blocks (K : Finset V → Finset V) (hK : ∀ Z Z', (∀ a ∉ s.R, a ∈ Z ↔ a ∈ Z') → K Z = K Z')
    (hK' : ∀ Z, K Z ⊆ s.av Z) (F : Finset V → ℝ) :
    ∑ S ∈ univ.filter (fun S => s.Ind S ∧ S ∩ s.R ⊆ K S), F S = ∑ X ∈ s.base, ∑ Y ∈ sub s.H (K X), F (X ∪ Y) := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun S => s.Ind S ∧ S ∩ s.R ⊆ K S) (t := s.base)
    (g := fun S => S \ s.R) fun S hS => sdiff_R_mem_base (mem_filter.1 hS).2.1]
  refine sum_congr rfl fun X hX => ?_
  symm
  have hKR : K X ⊆ s.R := (hK' X).trans (av_subset X)
  refine sum_bij (fun Y _ => X ∪ Y) (fun Y hY => ?_) (fun Y hY Y' hY' h => ?_) (fun S hS => ?_) fun _ _ => rfl
  · have hY1 := (mem_sub.1 hY).1
    have hYR := hY1.trans hKR
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, union_indep hX (sub_mono (hK' X) hY), ?_⟩, union_sdiff_R hX hYR⟩
    rw [union_inter_R hX hYR, hK _ _ (eqv_union hYR)]; exact hY1
  · have hY := (mem_sub.1 hY).1.trans hKR
    have hY' := (mem_sub.1 hY').1.trans hKR
    rw [← union_inter_R hX hY, h, union_inter_R hX hY']
  · obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    subst hS2
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hS1
    refine ⟨S ∩ s.R, mem_sub.2 ⟨?_, h1.mono inter_subset_left⟩, sdiff_union_inter S s.R⟩
    rw [hK _ _ (eqv_sdiff S)]; exact h2

lemma sum_Γ (hs : s.Good) (F : Finset V → ℝ) :
    ∑ S ∈ s.Γ, F S = ∑ X ∈ s.base, ∑ Y ∈ sub s.H (s.kept X), F (X ∪ Y) :=
  sum_blocks s.kept hs.kept_congr hs.kept_sub F

lemma sum_all (F : Finset V → ℝ) :
    ∑ S ∈ s.all, F S = ∑ X ∈ s.base, ∑ Y ∈ sub s.H (s.av X), F (X ∪ Y) := by
  rw [← sum_blocks s.av (fun _ _ h => av_congr h) (fun _ => subset_rfl) F]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  rw [mem_all, mem_filter]
  exact ⟨fun h => ⟨mem_univ _, h, inter_R_subset_av h⟩, fun h => h.2.1⟩

lemma union_mem_Γ (hs : s.Good) {X Y : Finset V} (hX : X ∈ s.base) (hY : Y ∈ sub s.H (s.kept X)) : X ∪ Y ∈ s.Γ := by
  have hYR := (mem_sub.1 hY).1.trans ((hs.kept_sub X).trans (av_subset X))
  rw [mem_Γ, union_inter_R hX hYR, hs.kept_congr _ _ (eqv_union hYR)]
  exact ⟨union_indep hX (sub_mono (hs.kept_sub X) hY), (mem_sub.1 hY).1⟩

/-! ## Essential moves -/

/-- Horizontal essential move. -/
def link (s : Pack V) (S : Finset V) (p : V) : Prop :=
  p ∉ s.R ∧ (∀ a ∈ S, a ∉ s.R → ¬ s.H.Adj p a) ∧ S ∩ s.R ⊆ s.jj S p

/-- Essential move. -/
def Est (s : Pack V) (S : Finset V) (x : V) : Prop := (x ∈ s.kept S ∧ x ∈ s.mob S) ∨ s.link S x

instance (S : Finset V) : DecidablePred (s.link S) := fun p => by unfold link; infer_instance
instance (S : Finset V) : DecidablePred (s.Est S) := fun p => by unfold Est; infer_instance

/-- Energy of the essential moves. -/
noncomputable def EΓ (s : Pack V) (f : Finset V → ℝ) : ℝ :=
  ∑ S ∈ s.Γ, ∑ x ∈ univ.filter (s.Est S), (f S - f (tog x S)) ^ 2

/-- Poincaré inequality on `Γ` for the essential moves. -/
def GammaGap (s : Pack V) (K : ℝ) : Prop :=
  ∀ f : Finset V → ℝ, ∃ c : ℝ, ∑ S ∈ s.Γ, (f S - c) ^ 2 ≤ K * s.EΓ f

/-- Vertical energy of a block. -/
noncomputable def vert (s : Pack V) (f : Finset V → ℝ) (X : Finset V) : ℝ :=
  ∑ Y ∈ sub s.H (s.kept X), ∑ r ∈ Y, (f (X ∪ Y) - f (X ∪ Y.erase r)) ^ 2

/-- Energy of the links between two blocks. -/
noncomputable def hor (s : Pack V) (f : Finset V → ℝ) (X : Finset V) (v : V) : ℝ :=
  ∑ Y ∈ sub s.H (s.jj X v), (f (X ∪ Y) - f (X.erase v ∪ Y)) ^ 2

lemma vert_nonneg (f : Finset V → ℝ) (X : Finset V) : 0 ≤ s.vert f X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma hor_nonneg (f : Finset V → ℝ) (X : Finset V) (v : V) : 0 ≤ s.hor f X v := sum_nonneg fun _ _ => sq_nonneg _

lemma energy_split (hs : s.Good) (f : Finset V → ℝ) :
    ∑ X ∈ s.base, (s.vert f X + ∑ v ∈ X, s.hor f X v) ≤ s.EΓ f := by
  unfold EΓ
  rw [sum_Γ hs]
  refine sum_le_sum fun X hX => ?_
  have e1 : ∑ v ∈ X, s.hor f X v = ∑ Y ∈ sub s.H (s.kept X), ∑ v ∈ X.filter (fun v => Y ⊆ s.jj X v),
      (f (X ∪ Y) - f (X.erase v ∪ Y)) ^ 2 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    unfold hor
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext Y
    rw [mem_sub, mem_filter, mem_sub]
    exact ⟨fun h => ⟨⟨h.1.trans (hs.jj_sub X v), h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [e1, vert, ← sum_add_distrib]
  refine sum_le_sum fun Y hY => ?_
  have hYI := union_indep hX (sub_mono (hs.kept_sub X) hY)
  have hY := (mem_sub.1 hY).1
  have hYR := hY.trans ((hs.kept_sub X).trans (av_subset X))
  have hXR := (mem_base.1 hX).2
  have hdis : Disjoint Y (X.filter fun v => Y ⊆ s.jj X v) :=
    disjoint_left.2 fun a ha ha' => disjoint_left.1 hXR (mem_filter.1 ha').1 (hYR ha)
  have e2 : ∀ r ∈ Y, X ∪ Y.erase r = tog r (X ∪ Y) := fun r hr => by
    rw [tog_of_mem (mem_union_right _ hr), erase_union_distrib,
      erase_eq_of_notMem fun h => disjoint_left.1 hXR h (hYR hr)]
  have e3 : ∀ v ∈ X, X.erase v ∪ Y = tog v (X ∪ Y) := fun v hv => by
    rw [tog_of_mem (mem_union_left _ hv), erase_union_distrib,
      erase_eq_of_notMem (s := Y) fun h => disjoint_left.1 hXR hv (hYR h)]
  have e4 : ∑ r ∈ Y, (f (X ∪ Y) - f (X ∪ Y.erase r)) ^ 2 = ∑ r ∈ Y, (f (X ∪ Y) - f (tog r (X ∪ Y))) ^ 2 :=
    sum_congr rfl fun r hr => by rw [e2 r hr]
  have e5 : ∑ v ∈ X.filter (fun v => Y ⊆ s.jj X v), (f (X ∪ Y) - f (X.erase v ∪ Y)) ^ 2 =
      ∑ v ∈ X.filter (fun v => Y ⊆ s.jj X v), (f (X ∪ Y) - f (tog v (X ∪ Y))) ^ 2 :=
    sum_congr rfl fun v hv => by rw [e3 v (mem_filter.1 hv).1]
  rw [e4, e5, ← sum_union hdis]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rcases mem_union.1 hx with hx | hx
  · left; rw [hs.kept_congr _ _ (eqv_union hYR)]
    exact ⟨hY hx, mob_self hYI (mem_union_right _ hx)⟩
  · right
    obtain ⟨hxX, hxY⟩ := mem_filter.1 hx
    refine ⟨disjoint_left.1 hXR hxX, fun a ha haR hadj => ?_, ?_⟩
    · rcases mem_union.1 ha with ha | ha
      · exact (mem_base.1 hX).1 x hxX a ha hadj
      · exact haR (hYR ha)
    · rw [union_inter_R hX hYR, hs.jj_congr _ _ _ (eqv_union hYR)]
      exact hxY

/-- Constant for one block. -/
noncomputable def Kb (s : Pack V) : ℝ :=
  2 * Fintype.card V * (Fintype.card V + 1) ^ 5 * (4 ^ s.Δ * Fintype.card V + 1)

lemma one_le_Kb (hV : 0 < Fintype.card V) : 1 ≤ s.Kb := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  unfold Kb
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))) ?_
  have : 0 ≤ (4 : ℝ) ^ s.Δ * Fintype.card V := by positivity
  linarith

lemma block_gap {U : Finset V} (hU : U ⊆ s.R) (g : Finset V → ℝ) : ∃ c : ℝ, ∑ Y ∈ sub s.H U, (g Y - c) ^ 2 ≤
    s.Kb * ∑ Y ∈ sub s.H U, ∑ r ∈ Y, (g Y - g (Y.erase r)) ^ 2 := by
  have h := gap_of_narrow s.H Uᶜ s.deg (fun I F _ _ hI hF y hy => by
    have h1 : symmDiff I F ⊆ U := fun a ha => by
      by_contra hc
      rcases mem_symmDiff.1 ha with h | h
      · exact disjoint_left.1 hI h.1 (mem_compl.2 hc)
      · exact disjoint_left.1 hF h.1 (mem_compl.2 hc)
    exact ((card_le_card (filter_subset_filter _ (h1.trans hU))).trans (s.pair y (hU (h1 hy)))).trans one_le_two)
  obtain ⟨c, hc⟩ := h g
  have e : univ.filter (fun X : Finset V => (∀ a ∈ X, ∀ b ∈ X, ¬ s.H.Adj a b) ∧ Disjoint X Uᶜ) = sub s.H U := by
    ext Y
    rw [mem_filter, mem_sub, ← subset_compl_iff_disjoint_right, compl_compl]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨mem_univ _, h.2, h.1⟩⟩
  rw [e] at hc
  exact ⟨c, hc⟩

lemma nu_le_card (hs : s.Good) (X : Finset V) : s.nu X ≤ (sub s.H (s.kept X)).card := by
  unfold nu
  rcases lt_or_ge (s.sz X) (2 ^ s.θ) with h | h
  · rw [hs.kept_small X h]; exact_mod_cast min_le_left _ _
  · exact_mod_cast (min_le_right _ _).trans (hs.kept_ge X h)

lemma card_le_nu (hs : s.Good) (X : Finset V) : ((sub s.H (s.kept X)).card : ℝ) ≤ 2 ^ s.c * s.nu X := by
  rcases lt_or_ge (s.sz X) (2 ^ s.θ) with h | h
  · unfold nu
    rw [hs.kept_small X h, min_eq_left h.le]
    have h1 : (1 : ℝ) ≤ 2 ^ s.c := one_le_pow₀ one_le_two
    have h2 : (0 : ℝ) ≤ s.sz X := Nat.cast_nonneg _
    change (s.sz X : ℝ) ≤ _
    nlinarith
  · rw [nu_eq h]; exact_mod_cast hs.kept_le X h

/-- **The truncated family has a polynomial gap** if the truncated weights on `base` do. -/
theorem gamma_gap (hs : s.Good) {K : ℝ} (hK : 0 ≤ K) (h : s.BaseGap K) (hV : 0 < Fintype.card V) :
    s.GammaGap (2 * s.Kb + K * (12 * 4 ^ s.c * s.Kb * Fintype.card V)) := by
  intro f
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast hV
  have hKb := one_le_Kb (s := s) hV
  set κ := s.Kb with hκ
  have hc : ∀ X : Finset V, ∃ c : ℝ, ∑ Y ∈ sub s.H (s.kept X), (f (X ∪ Y) - c) ^ 2 ≤ s.Kb * s.vert f X := fun X =>
    block_gap ((hs.kept_sub X).trans (av_subset X)) fun Y => f (X ∪ Y)
  choose c hc using hc
  obtain ⟨m, hm⟩ := h c
  refine ⟨m, ?_⟩
  set VV := ∑ X ∈ s.base, s.vert f X with hVV
  set HH := ∑ X ∈ s.base, ∑ v ∈ X, s.hor f X v with hHH
  have hVV0 : 0 ≤ VV := sum_nonneg fun X _ => vert_nonneg f X
  have hHH0 : 0 ≤ HH := sum_nonneg fun X _ => sum_nonneg fun v _ => hor_nonneg f X v
  have hE : VV + HH ≤ s.EΓ f := by
    rw [hVV, hHH, ← sum_add_distrib]; exact energy_split hs f
  -- comparison of the constants of neighbouring blocks
  have h1 : ∀ X, ∀ v ∈ X, X ∈ s.base → s.nu X * (c X - c (X.erase v)) ^ 2 ≤
      3 * 2 ^ s.c * κ * (s.vert f X + s.hor f X v + s.vert f (X.erase v)) := by
    intro X v hv hX
    have hvR : v ∉ s.R := disjoint_left.1 (mem_base.1 hX).2 hv
    set J := s.jj X v with hJ
    have hJ1 : J ⊆ s.kept X := hs.jj_sub X v
    have hJ2 : J ⊆ s.kept (X.erase v) := by
      rw [hJ, ← hs.jj_symm X v, tog_of_mem hv]; exact hs.jj_sub _ _
    have k1 : ((sub s.H J).card : ℝ) * (c X - c (X.erase v)) ^ 2 ≤
        3 * (κ * s.vert f X + s.hor f X v + κ * s.vert f (X.erase v)) := by
      have a1 : ∑ Y ∈ sub s.H J, (f (X ∪ Y) - c X) ^ 2 ≤ κ * s.vert f X :=
        (sum_le_sum_of_subset_of_nonneg (sub_mono hJ1) fun _ _ _ => sq_nonneg _).trans (hc X)
      have a2 : ∑ Y ∈ sub s.H J, (f (X.erase v ∪ Y) - c (X.erase v)) ^ 2 ≤ κ * s.vert f (X.erase v) :=
        (sum_le_sum_of_subset_of_nonneg (sub_mono hJ2) fun _ _ _ => sq_nonneg _).trans (hc _)
      calc ((sub s.H J).card : ℝ) * (c X - c (X.erase v)) ^ 2 = ∑ _Y ∈ sub s.H J, (c X - c (X.erase v)) ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ Y ∈ sub s.H J, 3 * ((f (X ∪ Y) - c X) ^ 2 + (f (X ∪ Y) - f (X.erase v ∪ Y)) ^ 2 +
              (f (X.erase v ∪ Y) - c (X.erase v)) ^ 2) := by
            refine sum_le_sum fun Y _ => ?_
            nlinarith [sq_nonneg ((f (X ∪ Y) - c X) + (f (X ∪ Y) - f (X.erase v ∪ Y))),
              sq_nonneg ((f (X ∪ Y) - c X) + (f (X.erase v ∪ Y) - c (X.erase v))),
              sq_nonneg ((f (X ∪ Y) - f (X.erase v ∪ Y)) - (f (X.erase v ∪ Y) - c (X.erase v)))]
        _ ≤ _ := by
            rw [← mul_sum, sum_add_distrib, sum_add_distrib]
            unfold hor
            linarith
    have k2 : s.nu X ≤ 2 ^ s.c * (sub s.H J).card := by
      refine (nu_le_card hs X).trans ?_
      have b1 := card_sub_le (H := s.H) J (s.kept X)
      have b2 : (s.kept X \ J).card ≤ s.c := by
        rw [card_sdiff_of_subset hJ1]; have h9 := hs.jj_card X v hvR; rw [← hJ] at h9; omega
      exact_mod_cast b1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos b2))
    have k3 := vert_nonneg (s := s) f X
    have k4 := hor_nonneg (s := s) f X v
    have k5 := vert_nonneg (s := s) f (X.erase v)
    calc _ ≤ 2 ^ s.c * ((sub s.H J).card : ℝ) * (c X - c (X.erase v)) ^ 2 := mul_le_mul_of_nonneg_right k2 (sq_nonneg _)
      _ = 2 ^ s.c * (((sub s.H J).card : ℝ) * (c X - c (X.erase v)) ^ 2) := by ring
      _ ≤ 2 ^ s.c * (3 * (κ * s.vert f X + s.hor f X v + κ * s.vert f (X.erase v))) :=
          mul_le_mul_of_nonneg_left k1 (by positivity)
      _ ≤ 2 ^ s.c * (3 * (κ * s.vert f X + κ * s.hor f X v + κ * s.vert f (X.erase v))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = _ := by ring
  have h2 : s.En c ≤ 3 * 2 ^ s.c * κ * (2 * n * (VV + HH)) := by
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
    calc _ ≤ ∑ X ∈ s.base, ∑ v ∈ X, 3 * 2 ^ s.c * κ * (s.vert f X + s.hor f X v + s.vert f (X.erase v)) :=
          sum_le_sum fun X _ => sum_le_sum fun v hv => h1 X v hv ‹_›
      _ = 3 * 2 ^ s.c * κ * (∑ X ∈ s.base, ∑ v ∈ X, s.vert f X + HH +
            ∑ X ∈ s.base, ∑ v ∈ X, s.vert f (X.erase v)) := by
          simp only [← mul_sum, sum_add_distrib]; rw [hHH]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
  have h3 : ∑ S ∈ s.Γ, (f S - m) ^ 2 ≤ 2 * (κ * VV) + 2 * (2 ^ s.c * ∑ X ∈ s.base, s.nu X * (c X - m) ^ 2) := by
    rw [sum_Γ hs, hVV]
    simp only [mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    have a1 : ∑ _Y ∈ sub s.H (s.kept X), (c X - m) ^ 2 ≤ 2 ^ s.c * (s.nu X * (c X - m) ^ 2) := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (card_le_nu hs X) (sq_nonneg _)
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hc X) two_pos.le) (mul_le_mul_of_nonneg_left a1 two_pos.le))
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun Y _ => ?_
    nlinarith [sq_nonneg ((f (X ∪ Y) - c X) - (c X - m))]
  have hE0 : 0 ≤ s.EΓ f := by linarith
  have h4 := hm.trans (mul_le_mul_of_nonneg_left h2 hK)
  have h5 : K * (3 * 2 ^ s.c * κ * (2 * n * (VV + HH))) ≤ K * (3 * 2 ^ s.c * κ * (2 * n * s.EΓ f)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE ?_) ?_) hK <;> positivity
  have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity : (0 : ℝ) ≤ 2 ^ s.c)
  have h7 : κ * VV ≤ κ * s.EΓ f := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e4 : (4 : ℝ) ^ s.c = 2 ^ s.c * 2 ^ s.c := by rw [← mul_pow]; norm_num
  have e : (2 * κ + K * (12 * 4 ^ s.c * κ * n)) * s.EΓ f =
      2 * (κ * s.EΓ f) + 2 * (2 ^ s.c * (K * (3 * 2 ^ s.c * κ * (2 * n * s.EΓ f)))) := by rw [e4]; ring
  rw [e]
  linarith

end Pack

end IndepPos
