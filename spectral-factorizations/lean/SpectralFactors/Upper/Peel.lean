module

public import SpectralFactors.Upper.Matching
public import SpectralFactors.Upper.Statement

@[expose] public section

/-! Count the first matching and the residual factorization. -/

namespace SpectralFactors.Upper

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {G M : Edges V} {d : ℕ}

def tails (F : Fin (d + 1) → Edges V) (i : Fin d) : Edges V := F i.succ

def families (G : Edges V) (d : ℕ) := univ.filter (Factorization G d)

lemma residual_regular (hr : Regular G (d + 1)) (h : M ∈ matchings G) :
    Regular (G \ M) d := by
  obtain ⟨hM,hm⟩ := mem_matchings.mp h
  intro x
  have he := deg_sdiff hM x
  rw [hr x, hm x] at he
  omega

lemma residual_colors {F : Fin (d + 1) → Edges V} (h : Factorization G (d + 1) F) :
    Factorization (G \ F 0) d (tails F) := by
  constructor
  · intro i
    refine ⟨?_,(h.1 i.succ).2⟩
    intro e he
    have hg := (h.1 i.succ).1 he
    refine mem_sdiff.mpr ⟨hg,fun h₀ => ?_⟩
    exact (Fin.succ_ne_zero i) ((h.2 e hg).unique he h₀)
  intro e he
  obtain ⟨hg,h₀⟩ := mem_sdiff.mp he
  obtain ⟨i,hi,hu⟩ := h.2 e hg
  have hn : i ≠ 0 := by rintro rfl; exact h₀ hi
  obtain ⟨j,rfl⟩ : ∃ j : Fin d, i = j.succ := ⟨i.pred hn,(Fin.succ_pred i hn).symm⟩
  exact ⟨j,hi,fun k hk => Fin.succ_injective d (hu k.succ hk)⟩

lemma tail_count (G M : Edges V) (d : ℕ) :
    ((families G (d+1)).filter (fun F => F 0 = M)).card ≤ col (G \ M) d := by
  apply card_le_card_of_injOn tails
  · intro F hF
    obtain ⟨hf,he⟩ := mem_filter.mp hF
    have h := residual_colors (mem_filter.mp hf).2
    rw [he] at h
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  · intro F hF K hK he
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (mem_filter.mp hF).2.trans (mem_filter.mp hK).2.symm
    · exact congrFun he j

lemma peel (G : Edges V) (d : ℕ) :
    col G (d + 1) ≤ ∑ M ∈ matchings G, col (G \ M) d := by
  have h : Set.MapsTo (fun F : Fin (d+1) → Edges V => F 0)
      ↑(families G (d+1)) ↑(matchings G) :=
    fun F hF => mem_matchings.mpr ((mem_filter.mp hF).2.1 0)
  change (families G (d + 1)).card ≤ _
  rw [card_eq_sum_card_fiberwise h]
  exact sum_le_sum fun M _ => tail_count G M d

lemma col_zero (G : Edges V) : col G 0 ≤ 1 :=
  card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _

lemma cost_succ (d : ℕ) :
    cost (d + 1) = cost d + log (d+1).factorial / ((d+1:ℕ) : ℝ) := by
  unfold cost
  rw [sum_range_succ]
  push_cast
  rfl

theorem exactBound : Exact := by
  intro V _ G d hs hr
  induction d generalizing G with
  | zero =>
    have h : (col G 0 : ℝ) ≤ 1 := by exact_mod_cast col_zero G
    simpa [cost] using h
  | succ d ih =>
    let n := (Fintype.card V : ℝ) / 2
    have hh (M : Edges V) (hm : M ∈ matchings G) :
        (col (G \ M) d : ℝ) ≤ exp (n * cost d) :=
      ih (G \ M) (hs.sub sdiff_subset) (residual_regular hr hm)
    have hcast : (col G (d + 1) : ℝ) ≤ ∑ M ∈ matchings G, (col (G \ M) d : ℝ) := by
      exact_mod_cast peel G d
    refine hcast.trans ((sum_le_sum hh).trans ?_)
    rw [sum_const,nsmul_eq_mul,cost_succ,mul_add,exp_add,mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right (matching_bound hs hr) (exp_pos _).le

end

end SpectralFactors.Upper
