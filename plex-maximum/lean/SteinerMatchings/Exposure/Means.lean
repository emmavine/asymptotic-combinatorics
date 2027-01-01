module

public import SteinerMatchings.Exposure.Collisions

@[expose] public section

/-! The expected gain from a retained part of a row. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {d n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

variable {A : I → Finset (Fin n)} {i : I} {T : Finset (Fin n)}

theorem inter_old (h : T ⊆ A i) (σ : Ranking I) :
    T ∩ seen A σ i = (T ∩ common A i).filter (fun x => ¬First σ i (owners A x)) := by
  ext x
  rw [mem_inter,mem_filter,mem_inter,← mem_seen]
  exact ⟨fun e => ⟨⟨e.1,old_common _ σ i (mem_inter.mpr ⟨h e.1,e.2⟩)⟩,e.2⟩,
    fun e => ⟨e.1.1,e.2⟩⟩

theorem seen_mean (h : T ⊆ A i) :
    ((T ∩ common A i).card:ℝ) / 2 ≤ 𝔼 σ : Ranking I, ((T ∩ seen A σ i).card:ℝ) := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  have he (σ : Ranking I) : ((T ∩ seen A σ i).card:ℝ) =
      ∑ x ∈ T ∩ common A i, (1 - flag (First σ i (owners A x))) := by
    rw [inter_old h,← show ∑ _ ∈ (T ∩ common A i).filter
        (fun x => ¬First σ i (owners A x)), (1:ℝ) =
        (((T ∩ common A i).filter (fun x => ¬First σ i (owners A x))).card:ℝ)
        by simp, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hh : First σ i (owners A x) <;> simp [flag,hh]
  simp only [he,expect_sum_comm,expect_sub_distrib,Fintype.expect_const]
  rw [show ((T ∩ common A i).card:ℝ)/2 = ∑ _ ∈ T ∩ common A i, (1:ℝ)/2
    by rw [sum_const,nsmul_eq_mul,mul_one_div]]
  refine sum_le_sum fun x hx => ?_
  rw [mean_first (mem_owners.mpr (h (mem_inter.mp hx).1))]
  have hc : (2:ℝ) ≤ (owners A x).card := by exact_mod_cast (mem_common.mp (mem_inter.mp hx).2).2
  linarith [one_div_le_one_div_of_le (by norm_num) hc]

theorem split_retained (h : T ⊆ A i) :
    (T ∩ common A i).card + (T ∩ lone A i).card = T.card := by
  rw [show T ∩ common A i = T \ lone A i by
    ext x
    simp only [common,mem_inter,mem_sdiff]
    exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,h e.1,e.2⟩⟩]
  exact card_sdiff_add_card_inter _ _

variable (S : I → Finset (Fin d)) (v : I → Word d n) (i : I)

def earned (S : I → Finset (Fin d)) (v : I → Word d n) (i : I) (σ : Ranking I) :=
  2 * ties (S i) (v i) + 2 * (keep (S i) (v i) ∩ seen (supports S v) σ i).card +
    (marked S v i).card

def average (S : I → Finset (Fin d)) (v : I → Word d n) (i : I) :=
  𝔼 σ : Ranking I, (earned S v i σ:ℝ)

theorem mean_keep :
    ((keep (S i) (v i)).card:ℝ) + ties (S i) (v i) ≤ average S v i := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  have hh : keep (S i) (v i) ⊆ supports S v i := keep_sub _ _
  have ht := seen_mean hh
  have he := split_retained hh
  have hl := loss_bound S v i
  simp only [average,earned,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,expect_add_distrib,
    Fintype.expect_const,← mul_expect]
  have hc : ((keep (S i) (v i)).card:ℝ) ≤
      (keep (S i) (v i) ∩ common (supports S v) i).card +
      (marked S v i).card + ties (S i) (v i) := by
    exact_mod_cast (show (keep (S i) (v i)).card ≤
      (keep (S i) (v i) ∩ common (supports S v) i).card + (marked S v i).card +
      ties (S i) (v i) by omega)
  linarith

theorem mean_wide (hd : 4 ≤ d) (hs : 3 ≤ (S i).card) : 3 ≤ average S v i := by
  refine le_trans ?_ (mean_keep S v i)
  norm_cast
  have he := ties_sum (S i) (v i)
  by_cases hu : S i = univ
  · have hc : (S i).card = d := by rw [hu,card_univ,Fintype.card_fin]
    have hh := keep_large (S i) (v i)
    omega
  · rw [keep_eq hu]
    omega

theorem mean_short (hd : 4 ≤ d) (hs : (S i).card ≤ 2) :
    ((S i).card:ℝ) ≤ average S v i := by
  refine le_trans ?_ (mean_keep S v i)
  have hn : S i ≠ univ := by intro e; rw [e,card_univ,Fintype.card_fin] at hs; omega
  rw [keep_eq hn,add_comm,← Nat.cast_add,ties_sum]

end Exposure

end

end SteinerMatchings
