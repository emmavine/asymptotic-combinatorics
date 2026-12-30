module

public import NearTransversals.TableWeights

@[expose] public section

/-! A distinguished triple may be revealed first. Each duplicate then costs at most one atom. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {w : Array3 n}

def tri (v : I → Box n) (i : I) := tagged univ (v i)

def paired (v : I → Box n) := ∀ i, Twin (tri v) i

def past (σ : Ranking I) (i : I) (v : I → Box n) := (before σ i).image v

def fee (s : Finset (Box n)) (x : Box n) : ℝ := if x ∈ s then (n:ℝ)^2 else 1

theorem fee_pos (s : Finset (Box n)) (x : Box n) : 0 ≤ fee s x := by
  unfold fee
  split <;> positivity

theorem past_update (σ : Ranking I) {i j : I} (h : σ j ≤ σ i)
    (v : I → Box n) (x : Box n) : past σ j (update v i x) = past σ j v := by
  apply image_congr
  intro t ht
  have hn : t ≠ i := fun e => (lt_of_lt_of_le (mem_before.mp ht) h).ne (congrArg σ e)
  exact update_of_ne hn x v

theorem fee_sum (hw : Polystochastic w) (hn : 0 < n) (σ : Ranking I)
    (i : I) (v : I → Box n) :
    ∑ x, probability w x * fee (past σ i v) x ≤ 1 + (Fintype.card I:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let s := past σ i v
  have hp (x : Box n) : probability w x * fee s x ≤ probability w x + if x ∈ s then 1 else 0 := by
    by_cases h : x ∈ s
    · rw [fee, if_pos h, if_pos h, probability, div_mul_cancel₀ _ (by positivity)]
      exact (hw.raw_le x).trans (le_add_of_nonneg_left (hw.prob_nonneg x))
    · simp [fee,h]
  have ht := sum_le_sum (s := univ) (fun x _ => hp x)
  rw [sum_add_distrib, hw.prob_total hn, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul, mul_one] at ht
  have hc : s.card ≤ Fintype.card I := card_image_le.trans (card_le_univ _)
  exact ht.trans (add_le_add le_rfl (by exact_mod_cast hc))

theorem price_product {v : I → Box n} (hp : paired v) (hn : 0 < n) (σ : Ranking I) :
    (n:ℝ)^Fintype.card I ≤ ∏ i, fee (past σ i v) (v i) := by
  have hc (i : I) : rewarded (tri v) σ i ↔ v i ∈ past σ i v := by
    have hc := (hp i).1
    rw [rewarded, or_iff_right (by omega : (tri v i).card ≠ 1), and_iff_right hc, past, mem_image]
    constructor
    · rintro ⟨j,hj,h⟩
      exact ⟨j,hj,tagged_injective h⟩
    · rintro ⟨j,hj,h⟩
      exact ⟨j,hj,congrArg (tagged univ) h⟩
  have hbad : badRows (tri v) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (mem_filter.mp hi).2 (Or.inl (hp i))
  have hs : Short (tri v) := fun i => (hp i).1.le
  have he := rewards_bound hs σ
  rw [hbad,card_empty,zero_add] at he
  calc
    _ ≤ (n:ℝ)^(2*(rewards (tri v) σ).card) :=
      pow_le_pow_right₀ (by exact_mod_cast hn) he
    _ = ∏ _i ∈ rewards (tri v) σ, (n:ℝ)^2 := by rw [prod_const,pow_mul]
    _ = _ := by
      rw [rewards, prod_filter]
      simp only [fee,hc]

variable {B : ℝ} {g : Box n → ℝ} {r : I}

def tilt (r : I) (B : ℝ) (g : Box n → ℝ) (i : I) (x : Box n) :=
  if i = r then g x / B else (1:ℝ)

def ticket (w : Array3 n) (σ : Ranking I) (r : I) (B : ℝ) (g : Box n → ℝ) (i : I)
    (v : I → Box n) : ℝ :=
  probability w (v i) * fee (past σ i v) (v i) * tilt r B g i (v i)

theorem ticket_bound (hw : Polystochastic w) (hn : 0 < n) (hB : 0 < B) (hg : ∀ x, 0 ≤ g x)
    (he : ∑ x, probability w x * g x ≤ B)
    {σ : Ranking I} (hσ : before σ r = ∅) :
    NearTransversals.Reveal.Sequential σ (1+(Fintype.card I:ℝ)) (ticket w σ r B g) where
  nonneg i v := by
    refine mul_nonneg (mul_nonneg (hw.prob_nonneg _) (fee_pos _ _)) ?_
    unfold tilt
    split
    · exact div_nonneg (hg _) hB.le
    · exact zero_le_one
  past i j hij v x := by
    have hn' : j ≠ i := fun e => hij.ne (congrArg σ e)
    simp only [ticket,past_update σ hij.le,update_of_ne hn']
  bound i v := by
    simp only [ticket,past_update σ (i := i) le_rfl,update_self]
    by_cases h : i = r
    · subst i
      simp only [tilt, if_true, past, hσ, image_empty, fee, notMem_empty, if_false, mul_one,
        ← mul_div_assoc, ← sum_div]
      exact ((div_le_iff₀ hB).mpr (by simpa using he)).trans (le_add_of_nonneg_right (by positivity))
    · simp only [tilt, if_neg h, mul_one]
      exact fee_sum hw hn σ i v

theorem ranking_first (r : I) : ∃ σ : Ranking I, before σ r = ∅ := by
  let e := Fintype.equivFin I
  let z : Fin (Fintype.card I) := ⟨0,Fintype.card_pos_iff.mpr ⟨r⟩⟩
  let σ := e.trans (Equiv.swap (e r) z)
  have he : σ r = z := Equiv.swap_apply_left _ _
  refine ⟨σ,eq_empty_of_forall_notMem ?_⟩
  intro i hi
  rw [mem_before,he] at hi
  exact Nat.not_lt_zero (σ i).val hi

def probWord (w : Array3 n) (v : I → Box n) : ℝ := ∏ i, probability w (v i)

theorem probWord_nonneg (hw : Polystochastic w) (v : I → Box n) :
    0 ≤ probWord w v := prod_nonneg fun _ _ => hw.prob_nonneg _

theorem paired_moment (hw : Polystochastic w) (hn : 0 < n) (hB : 0 < B) (hg : ∀ x, 0 ≤ g x)
    (he : ∑ x, probability w x * g x ≤ B) (r : I) :
    (n:ℝ)^Fintype.card I *
      (∑ v : I → Box n, if paired v then probWord w v * g (v r) else 0) ≤
      (1+(Fintype.card I:ℝ))^Fintype.card I * B := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨σ,hσ⟩ := ranking_first r
  have ht := ticket_bound hw hn hB hg he hσ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht.sum (by positivity)) hB.le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun v _ => ?_
  split
  · rename_i hp
    have htilt : ∏ i, tilt r B g i (v i) = g (v r) / B := by
      rw [prod_eq_single r]
      · simp [tilt]
      · intro i _ hi
        simp [tilt,hi]
      · simp
    simp only [ticket,prod_mul_distrib,htilt]
    calc
      _ ≤ (∏ i, fee (past σ i v) (v i)) * (probWord w v * g (v r)) :=
        mul_le_mul_of_nonneg_right (price_product hp hn σ) (mul_nonneg (probWord_nonneg hw v) (hg _))
      _ = _ := by unfold probWord; field_simp
  · rw [mul_zero]
    exact mul_nonneg (prod_nonneg fun _ _ => ht.nonneg _ _) hB.le

end Full

end

end PerfectCovers
