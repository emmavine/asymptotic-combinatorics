module

public import BoundedDegree.Small.Reverse

@[expose] public section

/-!
# The probability that a configuration is simple (Proposition V.3)

`log P(simple) = - Σ_B 1/w(B) + O(s²/M) Σ_B 1/w(B)`, the sum over all precise loops and double edges.
-/

namespace BoundedDegree.Small

open Finset Equiv
open scoped Classical

noncomputable section

variable {H V Γ : Type*} [Fintype H] [DecidableEq H] {X : H → V} {γ : H → Γ} {s : ℕ} {Ms : ℝ}

/-- The size of the cell of the pair `e`. -/
def mce (γ : H → Γ) (e : Sym2 H) : ℝ := mc γ e.out.1

/-- `w(B)`: the product of the cell sizes of the pairs of the event. -/
def wt (γ : H → Γ) (B : Finset (Sym2 H)) : ℝ := ∏ e ∈ B, mce γ e

lemma mce_mk {a b : H} (h : γ a = γ b) : mce γ s(a, b) = mc γ a := by
  unfold mce mc
  have hm : (s(a, b) : Sym2 H).out.1 ∈ (s(a, b) : Sym2 H) := Sym2.out_fst_mem _
  rcases Sym2.mem_iff.1 hm with e | e
  · rw [e]
  · rw [e, h]

/-- All the precise loops. -/
def loops (X : H → V) (γ : H → Γ) : Finset (Finset (Sym2 H)) := univ.filter (IsLoop X γ)

/-- All the precise double edges. -/
def doubles (X : H → V) (γ : H → Γ) : Finset (Finset (Sym2 H)) := univ.filter (IsDouble X γ)

lemma mem_loops {B : Finset (Sym2 H)} : B ∈ loops X γ ↔ IsLoop X γ B := by simp [loops]

lemma mem_doubles {B : Finset (Sym2 H)} : B ∈ doubles X γ ↔ IsDouble X γ B := by simp [doubles]

lemma card_double {B : Finset (Sym2 H)} (h : IsDouble X γ B) : B.card = 2 := by
  obtain ⟨a, b, c, d, hac, -, -, hbd, hab, -, -, rfl⟩ := h
  refine card_pair fun e => ?_
  rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
  · exact hac h
  · exact hab (by rw [h, ← hbd])

lemma disjoint_loops_doubles : Disjoint (loops X γ) (doubles X γ) := by
  refine disjoint_left.2 fun B h1 h2 => ?_
  have c2 := card_double (mem_doubles.1 h2)
  obtain ⟨a, b, -, -, -, rfl⟩ := mem_loops.1 h1
  rw [card_singleton] at c2
  omega

lemma avoid_insert (F : Finset (Finset (Sym2 H))) (B : Finset (Sym2 H)) :
    avoid γ (insert B F) = avoid γ F \ hit γ F B := by
  ext σ
  simp only [mem_sdiff, mem_avoid, mem_hit, mem_insert, forall_eq_or_imp]
  tauto

lemma card_avoid_insert (F : Finset (Finset (Sym2 H))) (B : Finset (Sym2 H)) :
    ((avoid γ (insert B F)).card : ℝ) = (avoid γ F).card - (hit γ F B).card := by
  have h : hit γ F B ⊆ avoid γ F := filter_subset _ _
  rw [avoid_insert, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]

/-- The elementary inequality for one factor of the product. -/
lemma log_one_sub_est {q w Ms s2 : ℝ} (hMs : 0 < Ms) (hw : Ms ≤ w) (hs : 1 ≤ s2) (hbig : 168 * s2 ≤ Ms)
    (h1 : (1 - 62 * s2 / Ms) / w ≤ q) (h2 : q ≤ (1 + 84 * s2 / Ms) / w) (hw1 : 1 ≤ w) :
    q ≤ 1 / 2 ∧ |Real.log (1 - q) + 1 / w| ≤ 100 * s2 / Ms * (1 / w) := by
  have hw0 : 0 < w := lt_of_lt_of_le hMs hw
  set t := s2 / Ms with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hMs.le
  have ht1 : t ≤ 1 / 168 := by
    rw [ht, div_le_iff₀ hMs]; linarith
  have e1 : 62 * s2 / Ms = 62 * t := by rw [ht]; ring
  have e2 : 84 * s2 / Ms = 84 * t := by rw [ht]; ring
  have e3 : 100 * s2 / Ms = 100 * t := by rw [ht]; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3]
  have hu : 1 / w ≤ 1 / Ms := one_div_le_one_div_of_le hMs hw
  have hMt : 1 / Ms ≤ t := by rw [ht]; exact div_le_div_of_nonneg_right hs hMs.le
  have hu0 : 0 ≤ 1 / w := by positivity
  set u := 1 / w with hudef
  have h1' : (1 - 62 * t) * u ≤ q := by rw [hudef, mul_one_div]; exact h1
  have h2' : q ≤ (1 + 84 * t) * u := by rw [hudef, mul_one_div]; exact h2
  have hut : u ≤ t := hu.trans hMt
  have hq0 : 0 ≤ q := le_trans (mul_nonneg (by linarith) hu0) h1'
  have hq32 : q ≤ 3 / 2 * u := h2'.trans (mul_le_mul_of_nonneg_right (by linarith) hu0)
  have hqh : q ≤ 1 / 2 := by linarith
  refine ⟨hqh, ?_⟩
  have hq1 : 0 < 1 - q := by linarith
  have l1 := Real.log_le_sub_one_of_pos hq1
  have l2 := Real.one_sub_inv_le_log_of_pos hq1
  have l3 : -q - 2 * q ^ 2 ≤ 1 - (1 - q)⁻¹ := by
    have : (1 - q)⁻¹ ≤ 1 + q + 2 * q ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hq1]
      nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 1 - 2 * q by linarith)]
    linarith
  have hq2 : 2 * q ^ 2 ≤ 5 * (t * u) := by
    have a : q ^ 2 ≤ (3 / 2 * u) ^ 2 := pow_le_pow_left₀ hq0 hq32 2
    have b : u * u ≤ t * u := mul_le_mul_of_nonneg_right hut hu0
    have c : 0 ≤ t * u := mul_nonneg ht0 hu0
    nlinarith
  have htu : 0 ≤ t * u := mul_nonneg ht0 hu0
  have e4 : 100 * t * u = 100 * (t * u) := by ring
  have e5 : (1 - 62 * t) * u = u - 62 * (t * u) := by ring
  have e6 : (1 + 84 * t) * u = u + 84 * (t * u) := by ring
  rw [abs_le]
  constructor <;> linarith

/-- The induction over the bad events. -/
def Good (X : H → V) (γ : H → Γ) (s : ℕ) (Ms : ℝ) (F : Finset (Finset (Sym2 H))) : Prop :=
  0 < (avoid γ F).card ∧
    |Real.log (avoid γ F).card - Real.log (conf γ).card + ∑ B ∈ F, 1 / wt γ B|
      ≤ 100 * (s : ℝ) ^ 2 / Ms * ∑ B ∈ F, 1 / wt γ B

lemma good_empty (hne : (conf γ).Nonempty) : Good X γ s Ms ∅ := by
  have e : avoid γ (∅ : Finset (Finset (Sym2 H))) = conf γ :=
    filter_true_of_mem fun σ _ B hB => absurd hB (notMem_empty _)
  refine ⟨by rw [e]; exact hne.card_pos, ?_⟩
  rw [e, sum_empty, sub_self, zero_add, abs_zero, mul_zero]

lemma good_insert (S : Setting X γ s Ms) (hbig : 168 * (s : ℝ) ^ 2 ≤ Ms) (h1M : 1 ≤ Ms)
    {F : Finset (Finset (Sym2 H))} {B : Finset (Sym2 H)} (hB : B ∉ F) (hG : Good X γ s Ms F)
    (hw : Ms ≤ wt γ B)
    (hlow : (1 - 62 * (s : ℝ) ^ 2 / Ms) * (avoid γ F).card ≤ wt γ B * (hit γ F B).card)
    (hup : wt γ B * (hit γ F B).card ≤ (1 + 84 * (s : ℝ) ^ 2 / Ms) * (avoid γ F).card) :
    Good X γ s Ms (insert B F) := by
  obtain ⟨hpos, hlog⟩ := hG
  have hMs := S.Ms_pos
  have hs2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.one_le)
  have hw0 : 0 < wt γ B := lt_of_lt_of_le hMs hw
  have hE : (0 : ℝ) < (avoid γ F).card := by exact_mod_cast hpos
  set q : ℝ := (hit γ F B).card / (avoid γ F).card with hq
  have h1 : (1 - 62 * (s : ℝ) ^ 2 / Ms) / wt γ B ≤ q := by
    rw [hq, div_le_div_iff₀ hw0 hE, mul_comm ((hit γ F B).card : ℝ)]
    exact hlow
  have h2 : q ≤ (1 + 84 * (s : ℝ) ^ 2 / Ms) / wt γ B := by
    rw [hq, div_le_div_iff₀ hE hw0, mul_comm ((hit γ F B).card : ℝ)]
    exact hup
  obtain ⟨hqh, hest⟩ := log_one_sub_est hMs hw hs2 hbig h1 h2 (h1M.trans hw)
  have hcard : ((avoid γ (insert B F)).card : ℝ) = (avoid γ F).card * (1 - q) := by
    rw [card_avoid_insert, hq]
    field_simp
  have hpos' : (0 : ℝ) < (avoid γ (insert B F)).card := by
    rw [hcard]; exact mul_pos hE (by linarith)
  refine ⟨by exact_mod_cast hpos', ?_⟩
  rw [hcard, Real.log_mul hE.ne' (by linarith : (1 : ℝ) - q ≠ 0), sum_insert hB, mul_add]
  have e : Real.log (avoid γ F).card + Real.log (1 - q) - Real.log (conf γ).card
        + (1 / wt γ B + ∑ B ∈ F, 1 / wt γ B)
      = (Real.log (1 - q) + 1 / wt γ B)
        + (Real.log (avoid γ F).card - Real.log (conf γ).card + ∑ B ∈ F, 1 / wt γ B) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hest hlog)

lemma adm_loops {F : Finset (Finset (Sym2 H))} (h : F ⊆ loops X γ) : Adm X γ F :=
  ⟨fun B hB => Or.inl (mem_loops.1 (h hB)), Or.inl fun B hB => mem_loops.1 (h hB)⟩

lemma adm_doubles {T : Finset (Finset (Sym2 H))} (h : T ⊆ doubles X γ) : Adm X γ (loops X γ ∪ T) := by
  refine ⟨fun B hB => ?_, Or.inr fun B hB => mem_union_left _ (mem_loops.2 hB)⟩
  rcases mem_union.1 hB with hB | hB
  exacts [Or.inl (mem_loops.1 hB), Or.inr (mem_doubles.1 (h hB))]

lemma good_loops (S : Setting X γ s Ms) (hbig : 168 * (s : ℝ) ^ 2 ≤ Ms) (h1M : 1 ≤ Ms)
    (hne : (conf γ).Nonempty) : ∀ F ⊆ loops X γ, Good X γ s Ms F := by
  intro F
  induction F using Finset.induction_on with
  | empty => exact fun _ => good_empty hne
  | insert B F hB ih =>
    intro hsub
    rw [insert_subset_iff] at hsub
    have hF := hsub.2
    obtain ⟨x, y, hxy, hX, hγ, rfl⟩ := mem_loops.1 hsub.1
    have hw : wt γ {s(x, y)} = mc γ x := by rw [wt, prod_singleton, mce_mk hγ]
    have hrev := reverse_loop S (adm_loops hF) (fun B hB => mem_loops.1 (hF hB)) hxy hX hγ hB
    refine good_insert S hbig h1M hB (ih hF) (by rw [hw]; exact S.cell x) (by rw [hw]; exact hrev) ?_
    rw [hw]
    have hm := S.mc_pos x
    have hMs := S.Ms_pos
    have hE : (0 : ℝ) ≤ (avoid γ F).card := Nat.cast_nonneg _
    have hhit : (hit γ F {s(x, y)}).card ≤ (withPairs γ F [(x, y)]).card := by
      refine card_le_card fun σ hσ => ?_
      obtain ⟨h1, h2⟩ := mem_hit.1 hσ
      refine mem_withPairs.2 ⟨h1, fun p hp => ?_⟩
      rw [List.mem_singleton] at hp
      subst hp
      exact (sat_loop (mem_avoid.1 h1).1 hxy).1 h2
    have hstep := upper_step S.one_le S.deg (adm_loops hF) x y [] (by simp) hγ (by simp)
    rw [withPairs_nil] at hstep
    have hstep' : (mc γ x - 14 * s ^ 2) * ((hit γ F {s(x, y)}).card : ℝ) ≤ (avoid γ F).card :=
      le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hhit) (by
        have h28 : 28 * (s : ℝ) ^ 2 ≤ mc γ x := S.big.trans (S.cell x)
        have : (0 : ℝ) ≤ (s : ℝ) ^ 2 := sq_nonneg _
        linarith)) hstep
    have hMm : Ms ≤ mc γ x := S.cell x
    set m := mc γ x
    set h : ℝ := ((hit γ F {s(x, y)}).card : ℝ) with hh
    have h0 : 0 ≤ h := Nat.cast_nonneg _
    set t := (s : ℝ) ^ 2 / Ms with ht
    have ht0 : 0 ≤ t := div_nonneg (sq_nonneg _) hMs.le
    have ht1 : t ≤ 1 / 168 := by rw [ht, div_le_iff₀ hMs]; linarith
    have e2 : 84 * (s : ℝ) ^ 2 / Ms = 84 * t := by rw [ht]; ring
    rw [e2]
    have hsm : (s : ℝ) ^ 2 ≤ t * m := by
      have : (s : ℝ) ^ 2 = t * Ms := by rw [ht, div_mul_cancel₀ _ hMs.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_left hMm ht0
    -- `m h (1 - 14 t) ≤ E`
    have a : m * h * (1 - 14 * t) ≤ (avoid γ F).card := by
      refine le_trans ?_ hstep'
      have e : (m - 14 * (s : ℝ) ^ 2) * h - m * h * (1 - 14 * t) = 14 * h * (t * m - (s : ℝ) ^ 2) := by ring
      have : 0 ≤ 14 * h * (t * m - (s : ℝ) ^ 2) := mul_nonneg (by linarith) (by linarith)
      linarith
    have b : 1 ≤ (1 + 84 * t) * (1 - 14 * t) := by
      have e : (1 + 84 * t) * (1 - 14 * t) = 1 + t * (70 - 1176 * t) := by ring
      have : 0 ≤ t * (70 - 1176 * t) := mul_nonneg ht0 (by linarith)
      linarith
    have c : m * h * 1 ≤ m * h * ((1 + 84 * t) * (1 - 14 * t)) :=
      mul_le_mul_of_nonneg_left b (mul_nonneg hm.le h0)
    have d := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + 84 * t by linarith)
    have e : m * h * ((1 + 84 * t) * (1 - 14 * t)) = (1 + 84 * t) * (m * h * (1 - 14 * t)) := by ring
    linarith

lemma good_all (S : Setting X γ s Ms) (hbig : 168 * (s : ℝ) ^ 2 ≤ Ms) (h1M : 1 ≤ Ms)
    (hne : (conf γ).Nonempty) : ∀ T ⊆ doubles X γ, Good X γ s Ms (loops X γ ∪ T) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    rw [union_empty]
    exact good_loops S hbig h1M hne _ Subset.rfl
  | insert B T hB ih =>
    intro hsub
    rw [insert_subset_iff] at hsub
    have hT := hsub.2
    have hBd := mem_doubles.1 hsub.1
    have hBF : B ∉ loops X γ ∪ T := by
      rw [mem_union, not_or]
      exact ⟨fun h => disjoint_left.1 disjoint_loops_doubles h hsub.1, hB⟩
    rw [union_insert]
    have hadm := adm_doubles (X := X) (γ := γ) hT
    obtain ⟨a, b, c, d, hac, hbd, hXac, hXbd, hXab, hγab, hγcd, rfl⟩ := hBd
    have hab : a ≠ b := fun h => hXab (by rw [h])
    have hcd : c ≠ d := fun h => hXab (by rw [hXac, hXbd, h])
    have had : a ≠ d := fun h => hXab (by rw [h, ← hXbd])
    have hcb : c ≠ b := fun h => hXab (by rw [hXac, h])
    have hne' : (s(a, b) : Sym2 H) ≠ s(c, d) := fun e => by
      rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
      exacts [hac h, had h]
    have hw : wt γ {s(a, b), s(c, d)} = mc γ a * mc γ c := by
      rw [wt, prod_pair hne', mce_mk hγab, mce_mk hγcd]
    have hrev := reverse_double S hadm (fun B hB => mem_union_left _ (mem_loops.2 hB)) hac hbd hXac hXbd hXab
      hγab hγcd hBF
    have hMs := S.Ms_pos
    have hMa : Ms ≤ mc γ a := S.cell a
    have hMc : Ms ≤ mc γ c := S.cell c
    have h1c : 1 ≤ mc γ c := h1M.trans hMc
    refine good_insert S hbig h1M hBF (ih hT) ?_ (by rw [hw]; exact hrev) ?_
    · rw [hw]
      exact le_trans hMa (le_mul_of_one_le_right (S.mc_pos a).le h1c)
    rw [hw]
    set F := loops X γ ∪ T with hF
    have hE : (0 : ℝ) ≤ (avoid γ F).card := Nat.cast_nonneg _
    have hhit : (hit γ F {s(a, b), s(c, d)}).card ≤ (withPairs γ F [(a, b), (c, d)]).card := by
      refine card_le_card fun σ hσ => ?_
      obtain ⟨h1, h2⟩ := mem_hit.1 hσ
      have h3 := (sat_double (mem_avoid.1 h1).1 hab hcd).1 h2
      refine mem_withPairs.2 ⟨h1, fun p hp => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [h3.1, h3.2]
    have s1 := upper_step S.one_le S.deg hadm a b [(c, d)] (by simp) hγab (by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨hac.symm, hcb, had.symm, hbd.symm⟩)
    have s2 := upper_step S.one_le S.deg hadm c d [] (by simp) hγcd (by simp)
    rw [withPairs_nil] at s2
    have pos : ∀ u : H, 0 ≤ mc γ u - 14 * (s : ℝ) ^ 2 := by
      intro u
      have h28 : 28 * (s : ℝ) ^ 2 ≤ mc γ u := S.big.trans (S.cell u)
      have : (0 : ℝ) ≤ (s : ℝ) ^ 2 := sq_nonneg _
      linarith
    set h : ℝ := ((hit γ F {s(a, b), s(c, d)}).card : ℝ) with hh
    have h0 : 0 ≤ h := Nat.cast_nonneg _
    have hstep : (mc γ c - 14 * s ^ 2) * ((mc γ a - 14 * s ^ 2) * h) ≤ (avoid γ F).card := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pos c)) s2
      exact le_trans (mul_le_mul_of_nonneg_left (by rw [hh]; exact_mod_cast hhit) (pos a)) s1
    set t := (s : ℝ) ^ 2 / Ms with ht
    have ht0 : 0 ≤ t := div_nonneg (sq_nonneg _) hMs.le
    have ht1 : t ≤ 1 / 168 := by rw [ht, div_le_iff₀ hMs]; linarith
    have e2 : 84 * (s : ℝ) ^ 2 / Ms = 84 * t := by rw [ht]; ring
    rw [e2]
    have st : (s : ℝ) ^ 2 = t * Ms := by rw [ht, div_mul_cancel₀ _ hMs.ne']
    have low : ∀ u : H, mc γ u * (1 - 14 * t) ≤ mc γ u - 14 * s ^ 2 := by
      intro u
      have : t * Ms ≤ t * mc γ u := mul_le_mul_of_nonneg_left (S.cell u) ht0
      rw [st]
      nlinarith
    have h14 : 0 ≤ 1 - 14 * t := by linarith
    have a1 : mc γ a * mc γ c * h * ((1 - 14 * t) * (1 - 14 * t)) ≤ (avoid γ F).card := by
      refine le_trans ?_ hstep
      have i1 := mul_le_mul_of_nonneg_right (low a) h0
      have i2 := mul_le_mul (low c) i1 (mul_nonneg (mul_nonneg (S.mc_pos a).le h14) h0) (pos c)
      refine le_trans (le_of_eq ?_) i2
      ring
    have b : 1 ≤ (1 + 84 * t) * ((1 - 14 * t) * (1 - 14 * t)) := by
      have e : (1 + 84 * t) * ((1 - 14 * t) * (1 - 14 * t)) = 1 + t * (56 - 2156 * t + 16464 * t ^ 2) := by ring
      have : 0 ≤ t * (56 - 2156 * t + 16464 * t ^ 2) :=
        mul_nonneg ht0 (by nlinarith [sq_nonneg t])
      linarith
    have c' : mc γ a * mc γ c * h * 1
        ≤ mc γ a * mc γ c * h * ((1 + 84 * t) * ((1 - 14 * t) * (1 - 14 * t))) :=
      mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg (S.mc_pos a).le (S.mc_pos c).le) h0)
    have d' := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 1 + 84 * t by linarith)
    have e : mc γ a * mc γ c * h * ((1 + 84 * t) * ((1 - 14 * t) * (1 - 14 * t)))
        = (1 + 84 * t) * (mc γ a * mc γ c * h * ((1 - 14 * t) * (1 - 14 * t))) := by ring
    linarith

/-- **Proposition V.3.** -/
theorem log_prob_simple (S : Setting X γ s Ms) (hbig : 168 * (s : ℝ) ^ 2 ≤ Ms) (h1M : 1 ≤ Ms)
    (hne : (conf γ).Nonempty) : Good X γ s Ms (loops X γ ∪ doubles X γ) :=
  good_all S hbig h1M hne _ Subset.rfl

end

end BoundedDegree.Small
