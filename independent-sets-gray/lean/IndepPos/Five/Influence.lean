module

public import Mathlib

/-!
# Total influence of a vertex in graphs of maximum degree at most five, fugacity one

`row_sum` : in the uniform measure on the independent sets of `G[S]`, where `G[S]` has maximum degree at most five,
`∑ v, |P(v ∣ r) - P(v ∣ ¬r)| ≤ 1000`. Everything is counting of independent sets.
-/

@[expose] public section


namespace IndepPos.Five

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Independent subsets of `S`. -/
def F (S : Finset V) : Finset (Finset V) := S.powerset.filter fun X => ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b

/-- Probability that `v` is occupied. -/
noncomputable def occ (S : Finset V) (v : V) : ℝ := (((F G S).filter fun X => v ∈ X).card : ℝ) / (F G S).card

/-- Neighbours of `r` in `S`. -/
def Nb (S : Finset V) (r : V) : Finset V := (S.erase r).filter (G.Adj r)

/-- What remains of `S` when `r` is occupied. -/
def Sd (S : Finset V) (r : V) : Finset V := S.erase r \ Nb G S r

/-- Influence of `r` on `v`. -/
noncomputable def dlt (S : Finset V) (r v : V) : ℝ :=
  occ G (Sd G S r) v + (if v = r then 1 else 0) - occ G (S.erase r) v

variable {G}

lemma mem_F {S X : Finset V} : X ∈ F G S ↔ X ⊆ S ∧ ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b := by
  simp [F]

lemma empty_mem_F (S : Finset V) : ∅ ∈ F G S := mem_F.2 ⟨empty_subset _, by simp⟩

lemma card_F_pos (S : Finset V) : (0 : ℝ) < (F G S).card := by
  exact_mod_cast card_pos.2 ⟨∅, empty_mem_F S⟩

lemma F_mono {S T : Finset V} (h : S ⊆ T) : F G S ⊆ F G T := fun X hX =>
  mem_F.2 ⟨(mem_F.1 hX).1.trans h, (mem_F.1 hX).2⟩

lemma Sd_sub (S : Finset V) (r : V) : Sd G S r ⊆ S.erase r := sdiff_subset

lemma filter_notMem (S : Finset V) (u : V) : (F G S).filter (fun X => u ∉ X) = F G (S.erase u) := by
  ext X
  simp only [mem_filter, mem_F, subset_erase]
  tauto

lemma filter_mem {S : Finset V} {u : V} (hu : u ∈ S) :
    (F G S).filter (fun X => u ∈ X) = (F G (Sd G S u)).image (insert u) := by
  ext X
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hX, huX⟩
    obtain ⟨h1, h2⟩ := mem_F.1 hX
    refine ⟨X.erase u, mem_F.2 ⟨fun a ha => ?_, fun a ha b hb => h2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩,
      insert_erase huX⟩
    obtain ⟨hau, haX⟩ := mem_erase.1 ha
    refine mem_sdiff.2 ⟨mem_erase.2 ⟨hau, h1 haX⟩, fun h => h2 u huX a haX (mem_filter.1 h).2⟩
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨h1, h2⟩ := mem_F.1 hY
    have hn : ∀ a ∈ Y, ¬ G.Adj u a := fun a ha h => by
      obtain ⟨k1, k2⟩ := mem_sdiff.1 (h1 ha)
      exact k2 (mem_filter.2 ⟨k1, h⟩)
    refine ⟨mem_F.2 ⟨insert_subset hu fun a ha => mem_of_mem_erase (Sd_sub S u (h1 ha)), fun a ha b hb => ?_⟩,
      mem_insert_self _ _⟩
    rcases mem_insert.1 ha with e | ha <;> rcases mem_insert.1 hb with e' | hb
    · rw [e, e']; exact G.irrefl
    · rw [e]; exact hn b hb
    · rw [e']; exact fun h => hn a ha h.symm
    · exact h2 a ha b hb

lemma notMem_of_F_Sd {S Y : Finset V} {u : V} (hY : Y ∈ F G (Sd G S u)) : u ∉ Y := fun h =>
  notMem_erase u S (Sd_sub S u ((mem_F.1 hY).1 h))

lemma insert_injOn (S : Finset V) (u : V) : Set.InjOn (insert u) (F G (Sd G S u) : Set (Finset V)) := by
  intro X hX Y hY h
  rw [← erase_insert (notMem_of_F_Sd hX), h, erase_insert (notMem_of_F_Sd hY)]

lemma sum_F_split {S : Finset V} {u : V} (hu : u ∈ S) (φ : Finset V → ℝ) :
    ∑ X ∈ F G S, φ X = ∑ Y ∈ F G (Sd G S u), φ (insert u Y) + ∑ X ∈ F G (S.erase u), φ X := by
  rw [← sum_filter_add_sum_filter_not (F G S) (fun X => u ∈ X), filter_mem hu, filter_notMem,
    sum_image (insert_injOn S u)]

lemma card_F_split {S : Finset V} {u : V} (hu : u ∈ S) :
    ((F G S).card : ℝ) = (F G (Sd G S u)).card + (F G (S.erase u)).card := by
  have := sum_F_split (G := G) hu fun _ => 1
  simpa using this

lemma occ_self {S : Finset V} {u : V} (hu : u ∈ S) : occ G S u = (F G (Sd G S u)).card / (F G S).card := by
  unfold occ
  rw [filter_mem hu, card_image_of_injOn (insert_injOn S u)]

lemma occ_notMem {S : Finset V} {u : V} (hu : u ∉ S) : occ G S u = 0 := by
  unfold occ
  rw [filter_eq_empty_iff.2 fun X hX h => hu ((mem_F.1 hX).1 h)]
  simp

lemma occ_pos {S : Finset V} {u : V} (hu : u ∈ S) : 0 < occ G S u := by
  rw [occ_self hu]; exact div_pos (card_F_pos _) (card_F_pos _)

lemma occ_le_half {S : Finset V} {u : V} (hu : u ∈ S) : occ G S u ≤ 1 / 2 := by
  rw [occ_self hu, div_le_iff₀ (card_F_pos _), card_F_split hu]
  have : ((F G (Sd G S u)).card : ℝ) ≤ (F G (S.erase u)).card := by
    exact_mod_cast card_le_card (F_mono (Sd_sub S u))
  linarith

lemma one_sub_occ {S : Finset V} {u : V} (hu : u ∈ S) :
    ((F G (S.erase u)).card : ℝ) = (1 - occ G S u) * (F G S).card := by
  have h := (card_F_pos (G := G) S).ne'
  rw [occ_self hu, sub_mul, one_mul, div_mul_cancel₀ _ h, card_F_split hu]; ring

/-- Removing `u` changes the marginals by `-occ u` times the influence of `u`. -/
lemma occ_step {S : Finset V} {u : V} (hu : u ∈ S) (v : V) :
    occ G (S.erase u) v - occ G S v = -(occ G S u * dlt G S u v) := by
  have hz := (card_F_pos (G := G) S).ne'
  have h0 := (card_F_pos (G := G) (S.erase u)).ne'
  have h1 := (card_F_pos (G := G) (Sd G S u)).ne'
  have key : (((F G S).filter fun X => v ∈ X).card : ℝ) =
      (((F G (Sd G S u)).filter fun X => v ∈ X).card : ℝ) + (if v = u then ((F G (Sd G S u)).card : ℝ) else 0)
        + ((F G (S.erase u)).filter fun X => v ∈ X).card := by
    have e : ∀ A : Finset (Finset V), ((A.filter fun X => v ∈ X).card : ℝ) = ∑ X ∈ A, if v ∈ X then (1 : ℝ) else 0 :=
      fun A => by rw [sum_boole]
    rw [e, e, e, sum_F_split hu]
    congr 1
    by_cases hvu : v = u
    · subst hvu
      rw [if_pos rfl]
      have a : ∑ Y ∈ F G (Sd G S v), (if v ∈ Y then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun Y hY => if_neg (notMem_of_F_Sd hY)
      rw [a, zero_add]
      simp
    · rw [if_neg hvu, add_zero]
      exact sum_congr rfl fun Y _ => by simp [hvu]
  have hp : occ G S u * (occ G (Sd G S u) v + if v = u then 1 else 0) =
      ((((F G (Sd G S u)).filter fun X => v ∈ X).card : ℝ) + (if v = u then ((F G (Sd G S u)).card : ℝ) else 0))
        / (F G S).card := by
    rw [occ_self hu]; unfold occ
    split_ifs <;> field_simp <;> ring
  have hq : (1 - occ G S u) * occ G (S.erase u) v =
      (((F G (S.erase u)).filter fun X => v ∈ X).card : ℝ) / (F G S).card := by
    have : 1 - occ G S u = (F G (S.erase u)).card / (F G S).card := by
      rw [one_sub_occ hu, mul_div_cancel_right₀ _ hz]
    rw [this]; unfold occ; field_simp
  have htot : occ G S v = occ G S u * (occ G (Sd G S u) v + if v = u then 1 else 0)
      + (1 - occ G S u) * occ G (S.erase u) v := by
    rw [hp, hq, ← add_div, ← key]; rfl
  unfold dlt
  rw [htot]; ring

/-- Removing the elements of `N` one at a time. -/
lemma chain (S N : Finset V) (hN : N ⊆ S) : ∃ (p : V → ℝ) (T : V → Finset V),
    (∀ u ∈ N, u ∈ T u ∧ T u ⊆ S ∧ p u = occ G (T u) u) ∧
    ((F G (S \ N)).card : ℝ) = (∏ u ∈ N, (1 - p u)) * (F G S).card ∧
    ∀ v, occ G (S \ N) v - occ G S v = -∑ u ∈ N, p u * dlt G (T u) u v := by
  induction N using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => ∅, by simp, by simp, by simp⟩
  | insert a N ha ih =>
    rw [insert_subset_iff] at hN
    obtain ⟨p, T, h1, h2, h3⟩ := ih hN.2
    have haS : a ∈ S \ N := mem_sdiff.2 ⟨hN.1, ha⟩
    have hne : ∀ u ∈ N, u ≠ a := fun u hu h => ha (h ▸ hu)
    set p' := Function.update p a (occ G (S \ N) a) with hp'
    set T' := Function.update T a (S \ N) with hT'
    have ep : ∀ u ∈ N, p' u = p u := fun u hu => Function.update_of_ne (hne u hu) _ _
    have eT : ∀ u ∈ N, T' u = T u := fun u hu => Function.update_of_ne (hne u hu) _ _
    have epa : p' a = occ G (S \ N) a := Function.update_self _ _ _
    have eTa : T' a = S \ N := Function.update_self _ _ _
    refine ⟨p', T', fun u hu => ?_, ?_, fun v => ?_⟩
    · rcases mem_insert.1 hu with e | hu
      · rw [e, epa, eTa]; exact ⟨haS, sdiff_subset, rfl⟩
      · rw [ep u hu, eT u hu]; exact h1 u hu
    · have eP : ∏ u ∈ N, (1 - p' u) = ∏ u ∈ N, (1 - p u) := prod_congr rfl fun u hu => by rw [ep u hu]
      rw [sdiff_insert, one_sub_occ haS, h2, prod_insert ha, epa, eP]
      ring
    · have s := occ_step (G := G) haS v
      have e : ∑ u ∈ N, p' u * dlt G (T' u) u v = ∑ u ∈ N, p u * dlt G (T u) u v :=
        sum_congr rfl fun u hu => by rw [ep u hu, eT u hu]
      rw [sdiff_insert, sum_insert ha, epa, eTa, e]
      linarith [h3 v]

/-! ## The contraction -/

lemma univariate {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 16 * (1 - y) * y ^ 4 ≤ 97 / 100 * (1 + y ^ 4) := by
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (sq_nonneg (y - 3 / 4)), mul_nonneg h0 (sq_nonneg (y - 3 / 4)),
    sq_nonneg (y - 3 / 4), mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) (sq_nonneg (y - 3 / 4)),
    mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

lemma prod_le_pow (s : Finset V) (p : V → ℝ) (hs : s.card ≤ 4) (hp : ∀ u ∈ s, 0 ≤ p u ∧ p u ≤ 1) :
    ∏ u ∈ s, (1 - p u) ≤ (1 - (∑ u ∈ s, p u) / 4) ^ 4 := by
  have hk : (s.card : ℝ) ≤ 4 := by exact_mod_cast hs
  set w : Option V → ℝ := fun o => o.elim (1 - s.card / 4) fun _ => 1 / 4 with hw
  set z : Option V → ℝ := fun o => o.elim 1 fun u => 1 - p u with hz
  have hw0 : ∀ o ∈ s.insertNone, 0 ≤ w o := by
    rintro (_ | u) _
    · simp only [hw, Option.elim]; linarith
    · simp only [hw, Option.elim]; norm_num
  have hw1 : ∑ o ∈ s.insertNone, w o = 1 := by
    rw [sum_insertNone]; simp only [hw, Option.elim, sum_const, nsmul_eq_mul]; ring
  have hz0 : ∀ o ∈ s.insertNone, 0 ≤ z o := by
    rintro (_ | u) h
    · simp [hz]
    · simp only [hz, Option.elim]; have := (hp u (by simpa using h)).2; linarith
  have h := Real.geom_mean_le_arith_mean_weighted s.insertNone w z hw0 hw1 hz0
  rw [prod_insertNone, sum_insertNone] at h
  simp only [hw, hz, Option.elim, Real.one_rpow, one_mul, mul_one] at h
  have hx : ∀ u ∈ s, 0 ≤ 1 - p u := fun u hu => by have := (hp u hu).2; linarith
  rw [Real.finsetProd_rpow s _ hx] at h
  have e : 1 - (s.card : ℝ) / 4 + ∑ u ∈ s, 1 / 4 * (1 - p u) = 1 - (∑ u ∈ s, p u) / 4 := by
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  rw [e] at h
  have h4 := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg hx) _) h 4
  rw [← Real.rpow_natCast, ← Real.rpow_mul (prod_nonneg hx)] at h4
  norm_num at h4
  exact h4

lemma contraction (s : Finset V) (p : V → ℝ) (hs : s.card ≤ 4) (hp : ∀ u ∈ s, 0 ≤ p u ∧ p u ≤ 1) :
    (∏ u ∈ s, (1 - p u)) * (∑ u ∈ s, Real.sqrt (p u)) ^ 2 ≤ 97 / 100 * (1 + ∏ u ∈ s, (1 - p u)) := by
  set P := ∏ u ∈ s, (1 - p u) with hP
  set y := 1 - (∑ u ∈ s, p u) / 4 with hy
  have hP0 : 0 ≤ P := prod_nonneg fun u hu => by have := (hp u hu).2; linarith
  have hPy : P ≤ y ^ 4 := prod_le_pow s p hs hp
  have hk : (s.card : ℝ) ≤ 4 := by exact_mod_cast hs
  have hS0 : 0 ≤ ∑ u ∈ s, p u := sum_nonneg fun u hu => (hp u hu).1
  have hS4 : ∑ u ∈ s, p u ≤ 4 :=
    ((sum_le_sum fun u hu => (hp u hu).2).trans (by simp)).trans hk
  have hQ : (∑ u ∈ s, Real.sqrt (p u)) ^ 2 ≤ 16 * (1 - y) := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [sum_congr rfl fun u hu => Real.sq_sqrt (hp u hu).1]
    have := mul_le_mul_of_nonneg_right hk hS0
    rw [hy]; linarith
  have hu := univariate (y := y) (by rw [hy]; linarith) (by rw [hy]; linarith)
  refine (mul_le_mul_of_nonneg_left hQ hP0).trans ?_
  rcases le_total (16 * (1 - y)) (97 / 100) with h | h
  · have := mul_le_mul_of_nonneg_left h hP0
    linarith
  · have := mul_le_mul_of_nonneg_right hPy (sub_nonneg.2 h)
    nlinarith

/-! ## Total influence -/

variable (G) in
/-- Sum of the absolute influences of `r`, itself included. -/
noncomputable def row (S : Finset V) (r : V) : ℝ := ∑ v, |dlt G S r v|

lemma dlt_self (S : Finset V) (u : V) : dlt G S u u = 1 := by
  unfold dlt
  rw [occ_notMem (fun h => notMem_erase u S (Sd_sub S u h)), occ_notMem (notMem_erase u S), if_pos rfl]; ring

/-- One step of the recursion. -/
lemma row_le {S : Finset V} {r : V} (hr : r ∈ S) (hd : ∀ u ∈ S, (Nb G S u).card ≤ 5) :
    ∃ (p : V → ℝ) (T : V → Finset V),
      (∀ u ∈ Nb G S r, u ∈ T u ∧ T u ⊂ S ∧ (Nb G (T u) u).card ≤ 4 ∧ p u = occ G (T u) u) ∧
      occ G S r * (1 + ∏ u ∈ Nb G S r, (1 - p u)) = ∏ u ∈ Nb G S r, (1 - p u) ∧
      row G S r ≤ 1 + ∑ u ∈ Nb G S r, p u * row G (T u) u := by
  obtain ⟨p, T, h1, h2, h3⟩ := chain (G := G) (S.erase r) (Nb G S r) (filter_subset _ _)
  refine ⟨p, T, fun u hu => ?_, ?_, ?_⟩
  · obtain ⟨k1, k2, k3⟩ := h1 u hu
    obtain ⟨huS, hadj⟩ := mem_filter.1 hu
    obtain ⟨hur, huS⟩ := mem_erase.1 huS
    refine ⟨k1, k2.trans_ssubset (erase_ssubset hr), ?_, k3⟩
    have hsub : Nb G (T u) u ⊆ (Nb G S u).erase r := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      obtain ⟨hwu, hwT⟩ := mem_erase.1 hw1
      obtain ⟨hwr, hwS⟩ := mem_erase.1 (k2 hwT)
      exact mem_erase.2 ⟨hwr, mem_filter.2 ⟨mem_erase.2 ⟨hwu, hwS⟩, hw2⟩⟩
    have hrN : r ∈ Nb G S u := mem_filter.2 ⟨mem_erase.2 ⟨hur.symm, hr⟩, hadj.symm⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hrN] at this
    have := hd u huS
    omega
  · have hz := (card_F_pos (G := G) (S.erase r)).ne'
    have e : occ G S r * (((F G (Sd G S r)).card : ℝ) + (F G (S.erase r)).card) = (F G (Sd G S r)).card := by
      rw [← card_F_split hr, occ_self hr, div_mul_cancel₀ _ (card_F_pos S).ne']
    have e' : ((F G (Sd G S r)).card : ℝ) = (∏ u ∈ Nb G S r, (1 - p u)) * (F G (S.erase r)).card := h2
    rw [e'] at e
    refine mul_right_cancel₀ hz ?_
    linear_combination e
  · unfold row
    rw [← add_sum_erase univ (fun v => |dlt G S r v|) (mem_univ r), dlt_self, abs_one]
    refine add_le_add le_rfl ?_
    have hp : ∀ u ∈ Nb G S r, 0 ≤ p u := fun u hu => by
      rw [(h1 u hu).2.2]; exact (occ_pos (h1 u hu).1).le
    have hv : ∀ v ∈ univ.erase r, |dlt G S r v| ≤ ∑ u ∈ Nb G S r, p u * |dlt G (T u) u v| := by
      intro v hv
      have e : dlt G S r v = -∑ u ∈ Nb G S r, p u * dlt G (T u) u v := by
        rw [← h3 v]; unfold dlt Sd; rw [if_neg (ne_of_mem_erase hv), add_zero]
      rw [e, abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun u hu => ?_)
      rw [abs_mul, abs_of_nonneg (hp u hu)]
    refine (sum_le_sum hv).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun u hu => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => abs_nonneg _) (hp u hu)

/-- A vertex with at most four neighbours has total influence at most `200 / √(occ r)`. -/
lemma row_bound (S : Finset V) : (∀ u ∈ S, (Nb G S u).card ≤ 5) → ∀ r ∈ S, (Nb G S r).card ≤ 4 →
    row G S r * Real.sqrt (occ G S r) ≤ 200 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hd r hr h4
    obtain ⟨p, T, h1, h2, h3⟩ := row_le (G := G) hr hd
    have hp : ∀ u ∈ Nb G S r, 0 < p u ∧ p u ≤ 1 / 2 := fun u hu => by
      rw [(h1 u hu).2.2.2]; exact ⟨occ_pos (h1 u hu).1, occ_le_half (h1 u hu).1⟩
    have hrow : ∀ u ∈ Nb G S r, p u * row G (T u) u ≤ 200 * Real.sqrt (p u) := by
      intro u hu
      obtain ⟨k1, k2, k3, k4⟩ := h1 u hu
      have hd' : ∀ w ∈ T u, (Nb G (T u) w).card ≤ 5 := fun w hw =>
        (card_le_card (filter_subset_filter _ (erase_subset_erase _ k2.subset))).trans (hd w (k2.subset hw))
      have h := ih (T u) k2 hd' u k1 k3
      rw [← k4] at h
      have hs := Real.mul_self_sqrt (hp u hu).1.le
      have := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (p u))
      rw [mul_assoc, hs, mul_comm] at this
      exact this
    set P := ∏ u ∈ Nb G S r, (1 - p u) with hP
    set Q := ∑ u ∈ Nb G S r, Real.sqrt (p u) with hQ
    have hP0 : 0 ≤ P := prod_nonneg fun u hu => by have := (hp u hu).2; linarith
    have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hc : P * Q ^ 2 ≤ 97 / 100 * (1 + P) :=
      contraction _ p h4 fun u hu => ⟨(hp u hu).1.le, by have := (hp u hu).2; linarith⟩
    have hr0 := occ_pos (G := G) hr
    have hr1 := occ_le_half (G := G) hr
    set q := occ G S r with hq
    have hqQ : q * Q ^ 2 ≤ 97 / 100 := by
      have : (1 + P) * (q * Q ^ 2) ≤ (1 + P) * (97 / 100) := by
        have e : (1 + P) * (q * Q ^ 2) = P * Q ^ 2 := by linear_combination Q ^ 2 * h2
        rw [e]; linarith
      exact le_of_mul_le_mul_left this (by linarith)
    set a := Real.sqrt q with ha
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have ha2 : a ^ 2 = q := Real.sq_sqrt hr0.le
    have ha1 : a ≤ 1 := by nlinarith
    have haQ : a * Q ≤ 985 / 1000 := by
      have : (a * Q) ^ 2 ≤ (985 / 1000 : ℝ) ^ 2 := by rw [mul_pow, ha2]; exact hqQ.trans (by norm_num)
      exact (pow_le_pow_iff_left₀ (mul_nonneg ha0 hQ0) (by norm_num) two_ne_zero).1 this
    have hsum : ∑ u ∈ Nb G S r, p u * row G (T u) u ≤ 200 * Q := by
      rw [hQ, mul_sum]; exact sum_le_sum hrow
    have hcard : ((Nb G S r).card : ℝ) ≤ 4 := by exact_mod_cast h4
    have hrow1 : row G S r ≤ 1 + 200 * Q := h3.trans (add_le_add le_rfl hsum)
    have := mul_le_mul_of_nonneg_right hrow1 ha0
    linarith

/-- **Total influence** for maximum degree at most five. -/
theorem row_sum {S : Finset V} (hd : ∀ u ∈ S, (Nb G S u).card ≤ 5) {r : V} (hr : r ∈ S) : row G S r ≤ 1000 := by
  obtain ⟨p, T, h1, -, h3⟩ := row_le (G := G) hr hd
  have hterm : ∀ u ∈ Nb G S r, p u * row G (T u) u ≤ 142 := by
    intro u hu
    obtain ⟨k1, k2, k3, k4⟩ := h1 u hu
    have hd' : ∀ w ∈ T u, (Nb G (T u) w).card ≤ 5 := fun w hw =>
      (card_le_card (filter_subset_filter _ (erase_subset_erase _ k2.subset))).trans (hd w (k2.subset hw))
    have h := row_bound (T u) hd' u k1 k3
    rw [← k4] at h
    have p0 : 0 ≤ p u := by rw [k4]; exact (occ_pos k1).le
    have p1 : p u ≤ 1 / 2 := by rw [k4]; exact occ_le_half k1
    have hs := Real.mul_self_sqrt p0
    have s0 := Real.sqrt_nonneg (p u)
    have s1 : Real.sqrt (p u) ≤ 71 / 100 := by nlinarith
    have := mul_le_mul_of_nonneg_right h s0
    rw [mul_assoc, hs, mul_comm] at this
    linarith
  have h5 : ((Nb G S r).card : ℝ) ≤ 5 := by exact_mod_cast hd r hr
  have := sum_le_sum hterm
  rw [sum_const, nsmul_eq_mul] at this
  linarith

end IndepPos.Five
