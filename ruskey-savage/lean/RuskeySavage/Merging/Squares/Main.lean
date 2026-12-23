module

public import RuskeySavage.Merging.Squares.FreeWeights

@[expose] public section

/-!
# Landmarks connected by squares

`stepSkeleton_of`: `StepSkeleton` follows from `StepMix`, `StepCandidates` and `StepPaths`.
The constants are chosen in the order of the proof; `d` and `t` do not
depend on `k`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined Filter Topology
open Classical

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ} {l : ℕ}

/-! ## The retained squares as one family -/

/-- Enumeration of the squares indexed by a finite set. -/
noncomputable def enum (A : Finset ι) (sq : ι → SkelSquare ι) (i : Fin A.card) : SkelSquare ι :=
  sq (A.equivFin.symm i).1

section Family

variable {Typ A Z Mn : Finset ι} {H : ℕ} {sqA sqZ sqM : ι → SkelSquare ι}
  (hRet : Retained Lk inn out lev Typ H A Z Mn sqA sqZ sqM)
include hRet

/-- All the retained squares. -/
noncomputable def fam (A Z Mn : Finset ι) (sqA sqZ sqM : ι → SkelSquare ι) :
    Fin A.card ⊕ Fin Z.card ⊕ Fin Mn.card → SkelSquare ι :=
  allSq (enum A sqA) (enum Z sqZ) (enum Mn sqM)

omit hRet in
lemma fam_mem (j : Fin A.card ⊕ Fin Z.card ⊕ Fin Mn.card) :
    ∃ u, (u ∈ A ∧ fam A Z Mn sqA sqZ sqM j = sqA u) ∨ (u ∈ Z ∧ fam A Z Mn sqA sqZ sqM j = sqZ u) ∨
      (u ∈ Mn ∧ fam A Z Mn sqA sqZ sqM j = sqM u) := by
  rcases j with j | j | j
  · exact ⟨_, Or.inl ⟨(A.equivFin.symm j).2, rfl⟩⟩
  · exact ⟨_, Or.inr (Or.inl ⟨(Z.equivFin.symm j).2, rfl⟩)⟩
  · exact ⟨_, Or.inr (Or.inr ⟨(Mn.equivFin.symm j).2, rfl⟩)⟩

lemma fam_cand (j : Fin A.card ⊕ Fin Z.card ⊕ Fin Mn.card) :
    IsCand Lk inn out lev (fam A Z Mn sqA sqZ sqM j) := by
  obtain ⟨u, ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩⟩ := fam_mem (sqA := sqA) (sqZ := sqZ) (sqM := sqM) j <;> rw [e]
  · exact (hRet.candA u h).1
  · exact (hRet.candZ u h).1
  · exact (hRet.candM u h).1

lemma fam_inj {j j' : Fin A.card ⊕ Fin Z.card ⊕ Fin Mn.card}
    (h : fam A Z Mn sqA sqZ sqM j = fam A Z Mn sqA sqZ sqM j') : j = j' := by
  have key : ∀ (S : Finset ι) (i i' : Fin S.card), (S.equivFin.symm i).1 = (S.equivFin.symm i').1 →
      i = i' := fun S i i' e => S.equivFin.symm.injective (Subtype.ext e)
  have mA := fun j => (A.equivFin.symm j).2
  have mZ := fun j => (Z.equivFin.symm j).2
  have mM := fun j => (Mn.equivFin.symm j).2
  rcases j with j | j | j <;> rcases j' with j' | j' | j'
  · rw [key A j j' (((hRet.candA _ (mA j)).2.symm.trans (congrArg SkelSquare.s₁ h)).trans
      (hRet.candA _ (mA j')).2)]
  · exact absurd h (hRet.injA _ (mA j) _ (mZ j'))
  · exact absurd h.symm ((hRet.injM _ (mM j')).1 _ (mA j))
  · exact absurd h.symm (hRet.injA _ (mA j') _ (mZ j))
  · rw [key Z j j' (((hRet.candZ _ (mZ j)).2.symm.trans (congrArg SkelSquare.t₁ h)).trans
      (hRet.candZ _ (mZ j')).2)]
  · exact absurd h.symm ((hRet.injM _ (mM j')).2 _ (mZ j))
  · exact absurd h ((hRet.injM _ (mM j)).1 _ (mA j'))
  · exact absurd h ((hRet.injM _ (mM j)).2 _ (mZ j'))
  · rw [key Mn j j' (((hRet.candM _ (mM j)).2.1.symm.trans (congrArg SkelSquare.s₁ h)).trans
      (hRet.candM _ (mM j')).2.1)]

lemma fam_far {j j' : Fin A.card ⊕ Fin Z.card ⊕ Fin Mn.card} (h : j ≠ j') :
    ∀ x ∈ (fam A Z Mn sqA sqZ sqM j).pieces, ∀ y ∈ (fam A Z Mn sqA sqZ sqM j').pieces,
      ¬ Near inn out H x y :=
  hRet.far _ _ (fam_mem j) (fam_mem j') fun e => h (fam_inj hRet e)

lemma fam_disj {j j' : Fin A.card ⊕ Fin Z.card ⊕ Fin Mn.card} (h : j ≠ j') :
    Disjoint (fam A Z Mn sqA sqZ sqM j).pieces (fam A Z Mn sqA sqZ sqM j').pieces :=
  Finset.disjoint_left.2 fun x hx hx' => fam_far hRet h x hx x hx' (near_refl _ _)

omit hRet in
/-- The set of all the pieces of the retained squares. -/
lemma mem_all {x : ι} : x ∈ Retained.all A Z Mn sqA sqZ sqM ↔
    ∃ j, x ∈ (fam A Z Mn sqA sqZ sqM j).pieces := by
  unfold Retained.all
  simp only [mem_union, mem_biUnion]
  constructor
  · rintro ((⟨u, hu, hx⟩ | ⟨u, hu, hx⟩) | ⟨u, hu, hx⟩)
    · refine ⟨Sum.inl (A.equivFin ⟨u, hu⟩), ?_⟩
      show x ∈ (sqA (A.equivFin.symm (A.equivFin ⟨u, hu⟩)).1).pieces
      rw [Equiv.symm_apply_apply]; exact hx
    · refine ⟨Sum.inr (Sum.inl (Z.equivFin ⟨u, hu⟩)), ?_⟩
      show x ∈ (sqZ (Z.equivFin.symm (Z.equivFin ⟨u, hu⟩)).1).pieces
      rw [Equiv.symm_apply_apply]; exact hx
    · refine ⟨Sum.inr (Sum.inr (Mn.equivFin ⟨u, hu⟩)), ?_⟩
      show x ∈ (sqM (Mn.equivFin.symm (Mn.equivFin ⟨u, hu⟩)).1).pieces
      rw [Equiv.symm_apply_apply]; exact hx
  · rintro ⟨j, hx⟩
    obtain ⟨u, ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩⟩ := fam_mem (sqA := sqA) (sqZ := sqZ) (sqM := sqM) j <;>
      rw [e] at hx
    · exact Or.inl (Or.inl ⟨u, h, hx⟩)
    · exact Or.inl (Or.inr ⟨u, h, hx⟩)
    · exact Or.inr ⟨u, h, hx⟩

/-- Labels of the pieces of the squares are unique. -/
lemma fam_src_inj {p p' : (Fin A.card ⊕ Fin Z.card ⊕ Fin Mn.card) × Bool}
    (h : src (fam A Z Mn sqA sqZ sqM p.1) p.2 = src (fam A Z Mn sqA sqZ sqM p'.1) p'.2) : p = p' := by
  have h1 : p.1 = p'.1 := by
    by_contra hne
    exact Finset.disjoint_left.1 (fam_disj hRet hne) (src_mem _ _) (by rw [h]; exact src_mem _ _)
  refine Prod.ext h1 ?_
  rw [h1] at h
  exact (four_ne (fam_cand hRet p'.1).four).1 _ _ h

lemma fam_tgt_inj {p p' : (Fin A.card ⊕ Fin Z.card ⊕ Fin Mn.card) × Bool}
    (h : tgt (fam A Z Mn sqA sqZ sqM p.1) p.2 = tgt (fam A Z Mn sqA sqZ sqM p'.1) p'.2) : p = p' := by
  have h1 : p.1 = p'.1 := by
    by_contra hne
    exact Finset.disjoint_left.1 (fam_disj hRet hne) (tgt_mem _ _) (by rw [h]; exact tgt_mem _ _)
  refine Prod.ext h1 ?_
  rw [h1] at h
  exact (four_ne (fam_cand hRet p'.1).four).2.1 _ _ h

lemma fam_tgt_ne {p p' : (Fin A.card ⊕ Fin Z.card ⊕ Fin Mn.card) × Bool} :
    tgt (fam A Z Mn sqA sqZ sqM p.1) p.2 ≠ src (fam A Z Mn sqA sqZ sqM p'.1) p'.2 := by
  intro h
  have h1 : p.1 = p'.1 := by
    by_contra hne
    exact Finset.disjoint_left.1 (fam_disj hRet hne) (tgt_mem _ _) (h ▸ src_mem _ _)
  rw [h1] at h
  exact (four_ne (fam_cand hRet p'.1).four).2.2 _ _ h.symm

end Family

/-! ## Admissible pairs -/

/-- A length in the window `[2T, 2T + k)` with a prescribed residue. -/
lemma exists_len {k : ℕ} (hk : 0 < k) (T : ℕ) (u v : ZMod k) :
    ∃ b, 2 * T ≤ b ∧ b < 2 * T + k ∧ v = u + (b : ZMod k) := by
  have : NeZero k := ⟨hk.ne'⟩
  refine ⟨2 * T + (v - u - ((2 * T : ℕ) : ZMod k)).val, by omega, ?_, ?_⟩
  · have := ZMod.val_lt (v - u - ((2 * T : ℕ) : ZMod k)); omega
  · rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring

/-- The pair `(x, y)` is admissible: some length of the window gives it at least half of the mean mass. -/
def Adm (inn out : ι → Place n) (W : Sym2 (Place n) → ℝ) (l T k : ℕ) (x y : ι) : Prop :=
  ∃ b, 2 * T ≤ b ∧ b < 2 * T + k ∧ 1 / (4 * (l : ℝ)) ≤ powM (passM inn out W) b x y

/-- Order of the constants: real thresholds in `n`. -/
lemma thresholds (a B C F E₀ : ℝ) (k c t : ℕ) (ha : 0 < a) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hF : F = B + 2 * C + 33) (hE : E₀ = 10 * F + 100) (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ 2 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2)) ∧ (n : ℝ) ^ (-(a / 2)) < 1 ∧
      (n : ℝ) ^ (-(B + 1)) ≤ 1 / 2 * (n : ℝ) ^ (-B) ∧ c * (n : ℝ) ^ (-a) < 1 ∧
      (∀ T : ℝ, T ≤ (n : ℝ) ^ (B + C + 26) → 3 * T + k ≤ (n : ℝ) ^ F) ∧
      32 * (k : ℝ) ≤ (n : ℝ) ^ 2 ∧
      ∀ d : ℝ, t * (2 * (n : ℝ) ^ (-d) * (c * (n : ℝ) ^ (-a)) +
        (n : ℝ) ^ (-(E₀ + 5)) * ((n : ℝ) ^ (-d) * (n : ℝ) ^ (F + 15))) ≤ (n : ℝ) ^ (-d) / 4 := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(a / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < a / 2)).comp hcast
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp hcast
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hcast
  have h4 : Tendsto (fun n : ℕ => (t : ℝ) * (2 * (c * (n : ℝ) ^ (-a)) + (n : ℝ) ^ (-(1 : ℝ)))) atTop
      (𝓝 0) := by
    simpa using (((h2.const_mul (c : ℝ)).const_mul 2).add h3).const_mul (t : ℝ)
  have h5 : Tendsto (fun n : ℕ => (c : ℝ) * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa using h2.const_mul (c : ℝ)
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (((h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (h4.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
      (h5.eventually (gt_mem_nhds one_pos)))
  refine ⟨max n₀ (32 * k + 3), fun n hn => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ := h n ((le_max_left _ _).trans hn)
  have hn1 : 32 * k + 3 ≤ n := (le_max_right _ _).trans hn
  have hnr : 32 * (k : ℝ) + 3 ≤ n := by exact_mod_cast hn1
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by linarith
  have hge : (1 : ℝ) ≤ n := by linarith
  refine ⟨by omega, ?_, by linarith, ?_, e3, fun T hT => ?_, ?_, fun d => ?_⟩
  · have e4 : (n : ℝ) ^ (-a) = (n : ℝ) ^ (-(a / 2)) * (n : ℝ) ^ (-(a / 2)) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [e4]
    have e5 : 0 < (n : ℝ) ^ (-(a / 2)) := Real.rpow_pos_of_pos hn0 _
    nlinarith
  · have e4 : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
    have e5 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hn0 (by norm_num)]; linarith
    rw [e4, mul_comm]
    exact mul_le_mul_of_nonneg_right e5 (Real.rpow_nonneg hn0.le _)
  · have e4 : (n : ℝ) ^ (B + C + 26) * n ≤ (n : ℝ) ^ F := by
      calc (n : ℝ) ^ (B + C + 26) * n = (n : ℝ) ^ (B + C + 26) * (n : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (B + C + 27) := by rw [← Real.rpow_add hn0]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hge (by rw [hF]; linarith)
    have e5 : (1 : ℝ) ≤ (n : ℝ) ^ (B + C + 26) := Real.one_le_rpow hge (by linarith)
    nlinarith
  · nlinarith
  · have e4 : (n : ℝ) ^ (-(E₀ + 5)) * (n : ℝ) ^ (F + 15) ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hge (by rw [hE, hF]; linarith)
    have e5 : 0 ≤ (n : ℝ) ^ (-d) := Real.rpow_nonneg hn0.le _
    have e6 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    calc _ = (n : ℝ) ^ (-d) * (t * (2 * (c * (n : ℝ) ^ (-a)) +
          (n : ℝ) ^ (-(E₀ + 5)) * (n : ℝ) ^ (F + 15))) := by ring
      _ ≤ (n : ℝ) ^ (-d) * (t * (2 * (c * (n : ℝ) ^ (-a)) + (n : ℝ) ^ (-(1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) e6) e5
      _ ≤ (n : ℝ) ^ (-d) * (1 / 4) := mul_le_mul_of_nonneg_left e2 e5
      _ = _ := by ring

/-- **Landmarks connected by squares.** This follows from the two-target lemma, the lemma on distant squares and the
lemma on disjoint connections. -/
theorem _root_.Combined.stepSkeleton_of (hMix : StepMix) (hCand : StepCandidates) (hPath : StepPaths) :
    StepSkeleton := by
  intro a B C ha hB hC
  -- constants
  obtain ⟨F, hF⟩ : ∃ F, F = B + 2 * C + 33 := ⟨_, rfl⟩
  obtain ⟨E₀, hE⟩ : ∃ E₀, E₀ = 10 * F + 100 := ⟨_, rfl⟩
  have hFp : 0 < F := by linarith
  obtain ⟨Hr, hRem⟩ := remaining a B C ha hB
  obtain ⟨H₀, hH₀⟩ : ∃ H₀, H₀ = max 1 Hr := ⟨_, rfl⟩
  obtain ⟨j1, n1, hs1⟩ := spread a (E₀ + 5) ha (by linarith)
  obtain ⟨J₁, hJ₁⟩ : ∃ J₁, J₁ = max ⌈E₀ + H₀ + 3⌉₊ j1 := ⟨_, rfl⟩
  obtain ⟨j2, n2, hs2⟩ := spread a (E₀ + 5 * J₁ + 20) ha (by
    have : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
    linarith)
  obtain ⟨J₂, hJ₂⟩ : ∃ J₂, J₂ = max (J₁ + 3) j2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 20 * J₂ := ⟨_, rfl⟩
  obtain ⟨j3, n3, hs3⟩ := spread a (5 * (10 * (H : ℝ) + 100) + 200) ha (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈(10 * (H : ℝ) + 103) * 8 / a⌉₊ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (J₂ + 1 + j3 + r) := ⟨_, rfl⟩
  have hteven : Even t := ⟨J₂ + 1 + j3 + r, by omega⟩
  have hJ₁le : ⌈E₀ + H₀ + 3⌉₊ ≤ J₁ := hJ₁ ▸ le_max_left _ _
  have hJ₂le : J₁ + 3 ≤ J₂ := hJ₂ ▸ le_max_left _ _
  have hH1 : 1 ≤ H₀ := hH₀ ▸ le_max_left _ _
  have hHr : Hr ≤ H₀ := hH₀ ▸ le_max_right _ _
  have hPar : PathParams F E₀ H₀ J₁ J₂ H t := ⟨hE, (Nat.ceil_le.1 hJ₁le), hJ₂le, hH, by omega⟩
  have htd : 10 * (H : ℝ) + 100 + 2 < a / 2 * t / 8 := by
    have h1 : (10 * (H : ℝ) + 103) * 8 / a ≤ r := hr ▸ Nat.le_ceil _
    rw [div_le_iff₀ ha] at h1
    have h2 : (2 * (r : ℝ)) ≤ t := by exact_mod_cast (by omega : 2 * r ≤ t)
    nlinarith
  refine ⟨10 * (H : ℝ) + 100, t, by positivity, hteven, htd, J₁ + J₂ + 3, fun k hk => ?_⟩
  have hk3 : 3 ≤ k := by omega
  obtain ⟨n4, hMix⟩ := hMix a B C k ha hB hC hk3
  obtain ⟨n5, hCand⟩ := hCand a B C H t k ha hB hC hk3 hteven
  obtain ⟨n6, hPath⟩ := hPath a B C F E₀ H₀ J₁ J₂ H t k ha hB hC (by linarith) hPar hteven hk3
  obtain ⟨ε, hε, n7, hRem⟩ := hRem (6 * J₂ + 4) (by omega)
  obtain ⟨n8, hε8⟩ := eventually_atTop.1 (hε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨n9, hthr⟩ := thresholds a B C F E₀ k (6 * J₂ + 4) t ha hC hB hF hE (by omega)
  refine ⟨(1 / 2) ^ t / 4, 4 * 2 ^ t, by positivity, by positivity,
    n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9, fun n hn M o P Lk ι _ inn out lev W l hD => ?_⟩
  obtain ⟨hn1, th1, th2, th3, th4, th5, th6, th7⟩ := hthr n (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hεn : ε n ≤ 1 / 2 := hε8 n (by omega)
  have hS := hD.pieces
  -- mixing
  obtain ⟨T, Typ, hT1, hT2, hTyp, hmax, hmix⟩ := hMix n (by omega) M o P Lk ι _ inn out lev W l hD
  -- dispersion
  have hsp1 := hs1 n (by omega) B C k M o P Lk ι _ inn out lev W l hD J₁ (hJ₁ ▸ le_max_right _ _)
  have hsp2 := hs2 n (by omega) B C k M o P Lk ι _ inn out lev W l hD J₂ (hJ₂ ▸ le_max_right _ _)
  have hsp3 := hs3 n (by omega) B C k M o P Lk ι _ inn out lev W l hD (t / 2) (by omega)
  -- squares
  obtain ⟨A, Z, Mn, sqA, sqZ, sqM, hRet, hcard, hcardM, hacc⟩ :=
    hCand n (by omega) M o P Lk ι _ inn out lev W l Typ hD hTyp fun j i hji => hsp3 j i (by omega)
  have hl : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hD.l_low
  have hχ : 0 < (n : ℝ) ^ (-(10 * (H : ℝ) + 100)) := Real.rpow_pos_of_pos hnpos _
  have hN : A.card + Z.card ≤ Mn.card := by
    have h1 : ((A.card + Z.card : ℕ) : ℝ) ≤ Mn.card := by
      refine hcard.trans (le_trans ?_ hcardM)
      have h2 : 0 ≤ (l : ℝ) * (n : ℝ) ^ (-(10 * (H : ℝ) + 100)) := by positivity
      nlinarith
    exact_mod_cast h1
  have hN0 : 0 < Mn.card := by
    have h1 : (0 : ℝ) < Mn.card := lt_of_lt_of_le (by positivity) hcardM
    exact_mod_cast h1
  -- admissible pairs
  have hopp : ∀ {p q : Place n}, s(p, q) ∈ Lk → (ptype o p).2 ≠ (ptype o q).2 := by
    intro p q h
    rw [ptype_link hS h]
    cases (ptype o p).2 <;> simp
  have h₁ : ∀ x (i : Fin Mn.card), ∃ b, Adm inn out W l T k x (src (enum Mn sqM i) b) := by
    intro x i
    obtain ⟨hc, -, -, hTy⟩ := hRet.candM _ (Mn.equivFin.symm i).2
    obtain ⟨b, hb1, hb2, hb3⟩ := exists_len (by omega) T (lev x) (lev (enum Mn sqM i).s₁)
    rcases (hmix b hb1 hb2).1 x _ (hTy (src_mem (enum Mn sqM i) false)) _
      (hTy (src_mem (enum Mn sqM i) true)) hb3 (hc.lev_s.trans hb3) (hopp hc.outs) with h | h
    · exact ⟨false, b, hb1, hb2, h⟩
    · exact ⟨true, b, hb1, hb2, h⟩
  have h₂ : ∀ y (i : Fin Mn.card), ∃ b, Adm inn out W l T k (tgt (enum Mn sqM i) b) y := by
    intro y i
    obtain ⟨hc, -, -, hTy⟩ := hRet.candM _ (Mn.equivFin.symm i).2
    obtain ⟨b, hb1, hb2, hb3⟩ := exists_len (by omega) T (lev (enum Mn sqM i).t₁) (lev y)
    have h3 : lev (enum Mn sqM i).t₂ = lev (enum Mn sqM i).t₁ := hc.lev_t₂.trans hc.lev_t₁.symm
    rcases (hmix b hb1 hb2).2 y _ (hTy (tgt_mem (enum Mn sqM i) false)) _
      (hTy (tgt_mem (enum Mn sqM i) true)) hb3 (by rw [hb3]; exact congrArg (· + _) h3.symm)
      (hopp hc.inns) with h | h
    · exact ⟨false, b, hb1, hb2, h⟩
    · exact ⟨true, b, hb1, hb2, h⟩
  -- demands
  obtain ⟨stL, glL, hDem⟩ := exists_demands (enum A sqA) (enum Z sqZ) (enum Mn sqM) hN0 hN h₁ h₂
  choose len hlen using hDem.adm
  -- paths
  obtain ⟨path, hp1, hp2, hp3, hp4, hp5⟩ := hPath n (by omega) M o P Lk ι _ inn out lev W l T Typ A Z Mn
    sqA sqZ sqM _ inferInstance (stP (fam A Z Mn sqA sqZ sqM) stL) (glP (fam A Z Mn sqA sqZ sqM) glL) len
    hD (th5 T hT2) hRet hsp1 hsp2 hsp3 hmax
    (fun j h1 h2 i hi U hU U' hU' x => (hacc j h1 h2).2 i hi U hU U' hU' x)
    (fun i i' h => hDem.st_inj (fam_tgt_inj hRet h)) (fun i i' h => hDem.gl_inj (fam_src_inj hRet h))
    (fun i i' => fam_tgt_ne hRet)
    (fun i => ⟨mem_all.2 ⟨_, tgt_mem _ _⟩, mem_all.2 ⟨_, src_mem _ _⟩⟩)
    (fun i => ⟨(hlen i).1, (hlen i).2.1, (hlen i).2.2⟩)
  -- touched pieces
  obtain ⟨D, hDm⟩ : ∃ D : Finset ι, ∀ x, x ∈ D ↔
      x ∈ Retained.all A Z Mn sqA sqZ sqM ∨ ∃ i, x ∈ path i :=
    ⟨univ.filter fun x => x ∈ Retained.all A Z Mn sqA sqZ sqM ∨ ∃ i, x ∈ path i, fun x => by simp⟩
  obtain ⟨hDloc, hDmass⟩ := hp4 D hDm
  have hloc : ∀ x, ∀ T' ⊆ D, (∀ y ∈ T', Near inn out H₀ x y) → T'.card ≤ 6 * J₂ + 4 := fun x T' h1 h2 =>
    (card_le_card fun y hy => mem_filter.2 ⟨h1 hy, h2 y hy⟩).trans (hDloc x)
  have hSys : SysOK Lk inn out lev W (fam A Z Mn sqA sqZ sqM) stL glL path :=
    { cand := fam_cand hRet, disj := fun j j' h => fam_disj hRet h, st_inj := hDem.st_inj
      gl_inj := hDem.gl_inj, conn := hDem.conn, head := fun i => (hp1 i).1, last := fun i => (hp1 i).2.1
      nodup := fun i => (hp1 i).2.2.1, chain := fun i => (hp1 i).2.2.2, pdisj := hp2
      inter := fun i x hx hj => hp3 i x hx (mem_all.2 hj) }
  have hLoc : Local inn out H J₁ J₂ k (enum A sqA) (enum Z sqZ) (enum Mn sqM) stL glL path D A Z :=
    { far := fun j j' h => fam_far hRet h
      J_le := by omega
      k_gt := by omega
      mem_A := fun z hz => ⟨A.equivFin ⟨z, hz⟩, by
        show z = (sqA (A.equivFin.symm (A.equivFin ⟨z, hz⟩)).1).s₁
        rw [Equiv.symm_apply_apply]; exact (hRet.candA z hz).2.symm⟩
      mem_Z := fun z hz => ⟨Z.equivFin ⟨z, hz⟩, by
        show z = (sqZ (Z.equivFin.symm (Z.equivFin ⟨z, hz⟩)).1).t₁
        rw [Equiv.symm_apply_apply]; exact (hRet.candZ z hz).2.symm⟩
      mem_D := fun x hx => ((hDm x).1 hx).imp mem_all.1 id
      prox := fun i m x hx j hz hj => hp5 i m x hx _ (fam_mem j) hz hj
      noA := fun i j => (hDem.firstA i j).2
      noZ := fun i j => (hDem.secondZ i j).2 }
  have hWl : ∀ x y, W s(out x, inn y) ≠ 0 → s(out x, inn y) ∈ Lk ∧ lev y = lev x + 1 := fun x y h =>
    pass_ne hD h
  have hRD : ∀ x y, (x, y) ∈ RS (fam A Z Mn sqA sqZ sqM) path → x ∈ D ∧ y ∈ D := by
    intro x y h
    rcases mem_RS.1 h with ⟨j, b, rfl, rfl⟩ | ⟨i, m, h1, h2⟩
    · exact ⟨(hDm _).2 (Or.inl (mem_all.2 ⟨j, src_mem _ _⟩)), (hDm _).2 (Or.inl (mem_all.2 ⟨j, tgt_mem _ _⟩))⟩
    · exact ⟨(hDm _).2 (Or.inr ⟨i, List.mem_of_getElem? h1⟩), (hDm _).2 (Or.inr ⟨i, List.mem_of_getElem? h2⟩)⟩
  -- removal of the landmarks
  obtain ⟨Ws, hWs⟩ := hRem n (by omega) k M o P Lk ι _ inn out lev W l
    (RS (fam A Z Mn sqA sqZ sqM) path) D hD hSys.R_fun hSys.R_inj
    (fun x y h => ⟨(hSys.R_link hWl x y h).1, (hSys.R_link hWl x y h).2, hRD x y h⟩)
    (fun x T' h1 h2 => hloc x T' h1 fun y hy => near_mono hHr (h2 y hy))
  refine ⟨RS (fam A Z Mn sqA sqZ sqM) path, Ws, A, Z, _, inferInstance, fam A Z Mn sqA sqZ sqM, ?_, ?_,
    hSys.skeletonOK⟩
  · refine landmarkData_of hD hWs hεn hn1 th1 th2 th3 (c := 6 * J₂ + 4) th4 (fun x T' h => ?_)
      hSys.R_fun hSys.R_inj (hSys.R_link hWl)
    refine hloc x T' (fun y hy => ?_) fun y hy => near_mono hH1 (near_link hD (hWl x y (h y hy).2).1)
    obtain ⟨x', hx'⟩ := (h y hy).1
    exact (hRD x' y hx').2
  · refine access_of (e := E₀ + 5) (f := F + 15) (c := 6 * J₂ + 4) hD hSys hLoc hWs hεn (by omega) hn1 hRD
      (fun x T' h1 h2 => hloc x T' h1 fun y hy => near_mono hH1 (h2 y hy)) (fun x y => ?_)
      (fun j h1 h2 => (hacc j h1 h2).1) hDmass (th7 _)
    exact ⟨hsp1 J₁ 0 (by omega) _ (by simp) (passM inn out W) (by simp) x y,
      hsp1 J₁ 0 (by omega) _ (by simp) (passM inn out W) (by simp) x y⟩

end Combined.Skel
