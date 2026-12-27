module

public import HamRows.Steps
public import Intercalates.Mean.Main
public import Variance.BlockUI.Estimate

/-!
# The uniform law

`EU_last`: under the uniform law `p_{r,t}` has the law of `p_{t,t}` (the last row), because `p` depends only on the row `r` and on the set of
all the rows.
-/

@[expose] public section

namespace HamRows.Msq

open Finset Equiv Intercalates
open Intercalates.Assembly

variable {n : ℕ}

theorem EU_mono_latin {f g : (Fin n → Perm (Fin n)) → ℝ} (h : ∀ F ∈ latinSquares n, f F ≤ g F) : EU n f ≤ EU n g := by
  unfold EU
  rw [smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum h) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem EU_sum {ι : Type*} (S : Finset ι) (f : ι → (Fin n → Perm (Fin n)) → ℝ) : EU n (fun F => ∑ i ∈ S, f i F) = ∑ i ∈ S, EU n (f i) := by
  unfold EU
  rw [sum_comm, smul_sum]

theorem rect_rounds {t : ℕ} (ht : t ≤ n) {F : Fin n → Perm (Fin n)} (hF : F ∈ latinSquares n) : Rect (rounds t F) := by
  refine List.pairwise_iff_getElem.2 fun i k hi hk ik c e => ?_
  have L := mem_latinSquares.1 hF
  have hi' : i < t := by rwa [length_rounds] at hi
  have hk' : k < t := by rwa [length_rounds] at hk
  have e' : ext F i c = ext F k c := by simpa [rounds] using e
  rw [ext_of_lt F (hi'.trans_le ht), ext_of_lt F (hk'.trans_le ht)] at e'
  obtain ⟨u, _, hu⟩ := L c (F ⟨k, hk'.trans_le ht⟩ c)
  have := (hu _ e').trans (hu _ rfl).symm
  exact ik.ne (congrArg Fin.val this)

theorem row_rounds {t i : ℕ} (hi : i < t) (F : Fin n → Perm (Fin n)) : row (rounds t F) i = ext F i := getD_rounds hi F

theorem ex_iff {G G' : Fin n → Fin n → Prop} [DecidableRel G] [DecidableRel G'] (e : ∀ c s, G c s ↔ G' c s) (f : Perm (Fin n) → ℝ) :
    ex G f = ex G' f := by
  have m : matchings G = matchings G' := by
    ext σ; rw [mem_matchings, mem_matchings]; exact forall_congr' fun c => e c _
  unfold ex; rw [m]

theorem mem_rounds {t : ℕ} (ht : t ≤ n) (F : Fin n → Perm (Fin n)) (σ : Perm (Fin n)) : σ ∈ rounds t F ↔ ∃ i : Fin n, i.val < t ∧ F i = σ := by
  unfold rounds
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le ht⟩, i.2, (ext_of_lt F _).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, ext_of_lt F i.2⟩

/-- **The last row.** -/
theorem EU_last {t r : ℕ} (ht : t ≤ n) (hr : r < t) (g : ℝ → ℝ) :
    EU n (fun F => g (pH (rounds t F) r)) = EU n fun F => g (pH (rounds t F) (t - 1)) := by
  have rn : r < n := hr.trans_le ht
  have tn : t - 1 < n := by omega
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Perm (Fin n), ρ = swap ⟨r, rn⟩ ⟨t - 1, tn⟩ := ⟨_, rfl⟩
  rw [← EU_comp_perm ρ fun F => g (pH (rounds t F) r)]
  congr 1
  funext F
  congr 1
  unfold pH
  have small : ∀ i : Fin n, i.val < t → (ρ i).val < t := by
    intro i hi
    rw [hρ, swap_apply_def]
    split_ifs
    · show t - 1 < t; omega
    · exact hr
    · exact hi
  have inv : ∀ i, ρ (ρ i) = i := fun i => by rw [hρ, swap_apply_self]
  have host : ∀ c s, hostG (rounds t (F ∘ ρ)) c s ↔ hostG (rounds t F) c s := by
    intro c s
    unfold hostG
    refine forall_congr' fun σ => imp_congr ?_ Iff.rfl
    rw [mem_rounds ht, mem_rounds ht]
    constructor
    · rintro ⟨i, hi, e⟩; exact ⟨ρ i, small i hi, e⟩
    · rintro ⟨i, hi, e⟩; exact ⟨ρ i, small i hi, by rw [Function.comp_apply, inv]; exact e⟩
  rw [ex_iff host]
  congr 1
  funext σ
  rw [row_rounds hr, row_rounds (by omega), ext_of_lt _ rn, ext_of_lt _ tn, Function.comp_apply, hρ, swap_apply_left]

end HamRows.Msq
