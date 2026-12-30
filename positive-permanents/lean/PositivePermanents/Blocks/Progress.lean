module

public import PositivePermanents.Blocks.Gap

@[expose] public section

/-! Retaining choices while peeling disjoint blocks of independent trials. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical Pointwise

noncomputable section

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {p : I → G → ℝ} {S A : Finset G} {J B R K : Finset I} {Q L k : ℕ} {α τ : ℝ}

def flex (T : Finset G) := if 1 < T.card then T.card else 0

structure Experiment (p : I → G → ℝ) (J : Finset I) (S : Finset G)
    (Q L : ℕ) (α τ : ℝ) : Prop where
  sample : ∀ i, Sampling univ (p i)
  order : Fintype.card G ≤ Q
  cut : Cut Q L α τ
  gap : Gap L α τ (block p J) S

namespace Experiment

variable (h : Experiment p J S Q L α τ)

include h in
theorem options (B : Finset I) : (choices (block p B) τ).Nonempty :=
  choices_nonempty (block_sample h.sample _) h.order h.cut.positive
    (by linarith [h.cut.small,h.cut.delta])

include h in
theorem peel (hb : B ⊆ R) (z : G) :
    ∃ b ∈ choices (block p B) τ, block p R z ≤ block p (R \ B) (z-b) + Q*τ := by
  let f (b : G) := block p (R \ B) (z-b)
  obtain ⟨b,hb',hm⟩ := exists_max_image _ f (h.options B)
  refine ⟨b,hb',?_⟩
  have hf := block_sample h.sample B
  have hg := block_sample h.sample (R \ B)
  have he (y : G) : block p B y * f y ≤ block p B y * f b + τ := by
    have hu := prob_nonneg hf y
    by_cases hy : y ∈ choices (block p B) τ
    · exact (mul_le_mul_of_nonneg_left (hm y hy) hu).trans
        (le_add_of_nonneg_right h.cut.positive.le)
    exact (mul_le_of_le_one_right hu (prob_le_one hg _)).trans
      ((le_of_not_ge (fun hh => hy (mem_choices.mpr hh))).trans
        (le_add_of_nonneg_left (mul_nonneg hu (prob_nonneg hg _))))
  rw [block_split p hb]
  refine (sum_le_sum (s:=univ) (fun y _ => he y)).trans ?_
  rw [sum_add_distrib,← sum_mul,hf.total,one_mul,sum_const,nsmul_eq_mul,card_univ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h.order)
    h.cut.positive.le)

/-- Partial sumset with a residual law. The two inequalities quantify both directions
of the approximation, without having to enumerate partitions. -/
structure Track (h : Experiment p J S Q L α τ) (R : Finset I) (k : ℕ) (A : Finset G) :
    Prop where
  lower : ∀ a ∈ A, ∀ b, τ^k * block p R b ≤ block p J (a+b)
  lift : ∀ x ∈ S, ∃ a ∈ A, α - k*(Q*τ) ≤ block p R (x-a)

theorem start : h.Track J 0 {0} := by
  constructor
  · intro a ha b
    simp [mem_singleton.mp ha]
  intro x hx
  exact ⟨0,mem_singleton_self _,by simpa using h.gap.high x hx⟩

variable {h}

theorem Track.advance (t : h.Track R k A) (hb : B ⊆ R) :
    h.Track (R \ B) (k+1) (A + choices (block p B) τ) := by
  constructor
  · intro x hx z
    obtain ⟨a,ha,b,hb',rfl⟩ := mem_add.mp hx
    rw [add_assoc,pow_succ,mul_assoc]
    refine le_trans ?_ (t.lower a ha _)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.cut.positive.le _)
    exact (mul_le_mul_of_nonneg_right (mem_choices.mp hb')
      (prob_nonneg (block_sample h.sample _) _)).trans (block_term h.sample hb b z)
  intro x hx
  obtain ⟨a,ha,he⟩ := t.lift x hx
  obtain ⟨b,hb',hb''⟩ := h.peel hb (x-a)
  refine ⟨a+b,add_mem_add ha hb',?_⟩
  rw [← sub_sub,Nat.cast_succ]
  linarith only [he,hb'']

theorem Track.realize (t : h.Track R k A) (hk : k ≤ L)
    {a b : G} (ha : a ∈ A) (hb : τ ≤ block p R b) : a+b ∈ S := by
  by_contra hn
  have hp := h.cut.positive
  have he := pow_le_pow_of_le_one hp.le (by linarith [h.cut.half] : τ ≤ 1)
    (Nat.succ_le_succ hk)
  rw [pow_succ τ k] at he
  exact (not_lt.mpr ((he.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hp.le _))).trans
    (t.lower a ha b))) (h.gap.low _ hn)

theorem Track.aperiodic (t : h.Track R k A) (hk : k ≤ L) : Aperiodic A := by
  intro u hu
  apply h.gap.free u
  intro x hx
  obtain ⟨a,ha,he⟩ := t.lift x hx
  have hl : τ ≤ block p R (x-a) := by
    have hh := mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k:ℝ) ≤ L) h.cut.delta.le
    linarith only [hh,h.cut.room,h.cut.tiny,he]
  have hv := t.realize hk (mem_periods.mp hu a ha) hl
  rwa [show a+u+(x-a) = x+u by abel] at hv

theorem Track.growth (t : h.Track R k A) (hb : B ⊆ R) (hk : k < L) :
    2*A.card + flex (choices (block p B) τ) ≤ 2*(A + choices (block p B) τ).card :=
  sumset_growth ((t.advance hb).aperiodic hk) (h.options B)

variable (h)

theorem singles (hs : K ⊆ J) (hk : K.card ≤ L) :
    ∃ A, h.Track (J \ K) K.card A ∧
      2 + (∑ i ∈ K, flex (choices (p i) τ)) ≤ 2*A.card ∧
      ∀ z : I → G, (∀ i ∈ K, z i ∈ choices (p i) τ) → ∑ i ∈ K, z i ∈ A := by
  induction K using Finset.induction_on with
  | empty => exact ⟨{0},by simpa using h.start,by simp,by simp⟩
  | @insert i K hi ih =>
    rw [card_insert_of_notMem hi] at hk
    obtain ⟨A,t,ha,hz⟩ := ih ((subset_insert _ _).trans hs) (by omega)
    have hb : ({i} : Finset I) ⊆ J \ K :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hs (mem_insert_self _ _),hi⟩)
    have ht := t.advance hb
    have he : (J \ K) \ {i} = J \ insert i K := by ext x; simp; tauto
    rw [he,block_singleton] at ht
    rw [card_insert_of_notMem hi]
    refine ⟨_,ht,?_,?_⟩
    · have hh := t.growth hb hk
      rw [block_singleton] at hh
      rw [sum_insert hi]
      omega
    intro z h'
    rw [sum_insert hi,add_comm (z i)]
    exact add_mem_add (hz z (fun _ hx => h' _ (mem_insert_of_mem hx))) (h' i (mem_insert_self _ _))

include h in
theorem capacity (hs : K ⊆ J) (hk : K.card ≤ L) :
    2 + (∑ i ∈ K, flex (choices (p i) τ)) ≤ 2 * Fintype.card G := by
  obtain ⟨A,_,ha,_⟩ := h.singles hs hk
  exact ha.trans (Nat.mul_le_mul_left _ (card_le_univ A))

include h in
theorem realize (hs : K ⊆ J) (hk : K.card ≤ L) (hr : ∑ i ∈ J \ K, risk (p i) ≤ 1/2)
    (z : I → G) (hz : ∀ i ∈ K, z i ∈ choices (p i) τ) : ∑ i ∈ K, z i ∈ S := by
  obtain ⟨A,t,_,hh⟩ := h.singles hs hk
  have hu := (block_risk h.sample _).1.trans hr
  unfold risk at hu
  simpa only [add_zero] using t.realize hk (hh z hz) (show τ ≤ block p (J \ K) 0 by
    linarith [h.cut.half])

end Experiment

end

end PositivePermanents.Blocks
