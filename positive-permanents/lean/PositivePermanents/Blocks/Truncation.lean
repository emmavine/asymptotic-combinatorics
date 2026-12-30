module

public import PositivePermanents.Blocks.Replacement
public import PositivePermanents.Blocks.Hall

@[expose] public section

/-! Moving the discarded probability to a retained choice and rounding the resulting counts. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]
  {d n Q L : ℕ} {a : Labels d n G} {w : Weights d n} {F : Finset (Coord d n)}
  {α τ : ℝ} {S : Finset G}

theorem truncate_one {f : G → ℝ} (hf : Sampling univ f)
    (hq : Fintype.card G ≤ Q) (ht : 0 < τ) (hs : Q*τ < 1) :
    ∃ g : G → ℝ, Sampling univ g ∧ (∀ y ∉ choices f τ, g y = 0) ∧
      ∀ y, |g y - f y| ≤ Q*τ := by
  obtain ⟨z,hz⟩ := choices_nonempty hf hq ht hs
  let r (x : G) := if x ∈ choices f τ then x else z
  have hr (x : G) : r x ∈ choices f τ := by unfold r; split <;> assumption
  refine ⟨imageLaw univ f r,image_sample hf r,?_,?_⟩
  · intro y hy
    refine sum_eq_zero fun x _ => if_neg (fun (h : r x = y) => hy (h ▸ hr x))
  intro y
  have hu (x : G) : |(if r x = y then f x else 0) - (if x = y then f x else 0)| ≤ τ := by
    by_cases hx : x ∈ choices f τ
    · rw [show r x = x from if_pos hx,sub_self,abs_zero]
      exact ht.le
    have hl := prob_nonneg hf x
    have hh := le_of_not_ge (fun h => hx (mem_choices.mpr h))
    split <;> split <;> simp [abs_of_nonneg hl,hh,ht.le]
  have he : f y = ∑ x, if x = y then f x else 0 := by simp
  rw [imageLaw,he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) (fun x _ => hu x)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) ht.le

theorem truncate_all (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (hq : Fintype.card G ≤ Q) (ht : Cut Q L α τ) (hF : F.card ≤ L) (a : Labels d n G) :
    ∃ g : Coord d n → G → ℝ, (∀ v, Sampling univ (g v)) ∧
      (∀ v y, y ∉ allowed w a F τ v → g v y = 0) ∧
      ∀ i y, |(∑ t, g (i,t) y) - ∑ t, replacement w a F (i,t) y| ≤ L*(Q*τ) := by
  have hf := replacement_sample hd hn hw a F
  have hp (v : Coord d n) : ∃ f : G → ℝ, Sampling univ f ∧
      (∀ y ∉ allowed w a F τ v, f y = 0) ∧
      (∀ y, |f y - replacement w a F v y| ≤ Q*τ) ∧
      (v ∉ F → f = replacement w a F v) := by
    by_cases hv : v ∈ F
    · obtain ⟨g,hg,hs,hu⟩ := truncate_one (hf v) hq ht.positive
        (by linarith [ht.small,ht.delta])
      exact ⟨g,hg,hs,hu,fun h => False.elim (h hv)⟩
    refine ⟨_,hf v,?_,fun y => by simpa using ht.delta.le,fun _ => rfl⟩
    intro y hy
    rw [fixed_allowed hv ht.positive (by linarith [ht.half]),mem_singleton] at hy
    simp [replacement,hv,Ne.symm hy]
  choose g hs hu he using hp
  refine ⟨g,hs,hu,?_⟩
  intro i y
  let W := (univ : Finset (Fin n)).filter (fun t => (i,t) ∈ F)
  have hc : W.card ≤ L := by
    refine le_trans (card_le_card_of_injOn (fun t => (i,t)) ?_ ?_) hF
    · exact fun _ hx => (mem_filter.mp hx).2
    exact fun x _ y _ h => (Prod.mk.inj h).2
  rw [← sum_sub_distrib,← sum_subset (subset_univ W) (f:=fun t =>
    g (i,t) y - replacement w a F (i,t) y) (by
      intro t ht' h
      rw [(he (i,t)).2 (fun hv => h (mem_filter.mpr ⟨ht',hv⟩)),sub_self])]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=W)
    (fun t _ => (he (i,t)).1 y)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ht.delta.le

/-- An estimate on the untruncated counts, with the exact slack needed to apply Hall. -/
def Accurate (w : Weights d n) (a : Labels d n G) (F : Finset (Coord d n))
    (Q L : ℕ) (τ : ℝ) : Prop :=
  ∀ i y, |(∑ t, replacement w a F (i,t) y) - (n:ℝ)/Fintype.card G| + L*(Q*τ) <
    1 / (Fintype.card G:ℝ)

theorem Selection.correct (hs : Selection w a F S Q L τ)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (hq : Fintype.card G ≤ Q) (ht : Cut Q L α τ) (ha : Accurate w a F Q L τ)
    (hp : ∀ m : ℕ, n = Fintype.card G * m → Even d ∨ Odd (Fintype.card G) ∨ Even m) :
    balance a ∈ S := by
  obtain ⟨g,hg,hu,he⟩ := truncate_all hd hn hw hq ht hs.size a
  have h : Fractional (allowed w a F τ) g := by
    refine ⟨hg,hu,?_⟩
    intro i y
    have h' := ha i y
    rw [add_comm] at h'
    exact (abs_sub_le _ _ _).trans_lt ((add_le_add (he i y) le_rfl).trans_lt h')
  have hv : τ ≤ 1 := by linarith [ht.half]
  obtain ⟨b,hb,hz⟩ := h.zero_sum hd (hs.flexibility ht.positive hv) hp
  exact hs.balance_mem ht.positive hv hb hz

end

end PositivePermanents.Blocks
