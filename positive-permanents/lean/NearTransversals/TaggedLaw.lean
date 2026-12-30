module

public import NearTransversals.LineLaw

@[expose] public section

/-! Marginalization onto the disjoint union of the three alphabets. -/

namespace NearTransversals

open Finset Reveal
open scoped BigOperators Classical

noncomputable section

abbrev Places := Finset (Fin 3)

variable {n : ℕ} {p : Box n → ℝ} {S : Places} {R : ℝ}

def tagged (S : Places) (v : Box n) : Finset (Coord n) :=
  S.image (fun i => (i,v i))

@[simp] theorem tagged_card (S : Places) (v : Box n) : (tagged S v).card = S.card := by
  rw [tagged,card_image_of_injective]
  exact fun _ _ he => congrArg Prod.fst he

@[simp] theorem mem_tagged {v : Box n} {i : Fin 3} {x : Fin n} :
    (i,x) ∈ tagged S v ↔ i ∈ S ∧ v i = x := by simp [tagged]

theorem tagged_notRepeated (S : Places) (v : Box n) :
    ¬ Repeated S.card (tagged S v) := by
  simp only [Repeated, tagged_card]
  omega

theorem LineLaw.tagged_one (h : LineLaw p) (S : Places) (c : Coord n) :
    ∑ v, p v * flag (c ∈ tagged S v) ≤ 18/n := by
  obtain ⟨i,x⟩ := c
  refine le_trans (sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left
    (flag_mono (fun he => (mem_tagged.mp he).2)) (h.nonneg v))) ?_
  exact (h.one i x).trans (by gcongr; norm_num)

theorem LineLaw.tagged_two (h : LineLaw p) (S : Places) (c d : Coord n) (hne : c ≠ d) :
    ∑ v, p v * flag (c ∈ tagged S v ∧ d ∈ tagged S v) ≤ 36/(n:ℝ)^2 := by
  obtain ⟨i,x⟩ := c
  obtain ⟨j,y⟩ := d
  by_cases hij : i = j
  · subst j
    have hh (v : Box n) : ¬ ((i,x) ∈ tagged S v ∧ (i,y) ∈ tagged S v) := by
      rintro ⟨h1,h2⟩
      exact hne (Prod.ext rfl ((mem_tagged.mp h1).2.symm.trans (mem_tagged.mp h2).2))
    simp only [flag_neg (hh _),mul_zero,sum_const_zero]
    positivity
  refine le_trans (sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left
    (flag_mono (fun he => And.intro (mem_tagged.mp he.1).2 (mem_tagged.mp he.2).2))
    (h.nonneg v))) ?_
  exact (h.two hij x y).trans (by gcongr; norm_num)

theorem LineLaw.tagged_law (h : LineLaw p) (hs : S.Nonempty) (hr : 0 < R)
    (hp : S.card = 2 → ∑ v, p v ≤ 1/R) : Law n R S.card (push p (tagged S)) := by
  refine push_law h.nonneg ?_ h.total (h.tagged_one S) (h.tagged_two S) ?_ ?_ ?_
  · intro v _
    exact ⟨card_pos.mpr hs,(card_le_univ _).trans (by simp), Or.inl (tagged_card S v)⟩
  · by_cases he : S.card = 2
    · simpa only [tagged_card,flag_pos he,mul_one] using hp he
    · simp only [tagged_card,flag_neg he,mul_zero,sum_const_zero]
      positivity
  · simp only [flag_neg (tagged_notRepeated _ _),mul_zero,sum_const_zero]
    positivity
  · intro a
    simp only [flag_neg (tagged_notRepeated _ _),mul_zero,zero_mul,sum_const_zero]
    positivity

variable {I : Type*} [Fintype I] [DecidableEq I]

def occurrences (T : I → Places) (i : Fin 3) : Finset I := univ.filter (fun j => i ∈ T j)

theorem tagged_hist (T : I → Places) (v : I → Box n) (i : Fin 3) :
    slice (multiplicity (fun j => (T j).card) (fun j => tagged (T j) (v j))) i =
      Words.hist (occurrences T i) (fun j => v j i) := by
  funext x
  simp only [Reveal.slice, Reveal.multiplicity, copies, if_neg (tagged_notRepeated _ _),
    owners, mem_tagged, sum_const, smul_eq_mul, mul_one, Words.hist, occurrences, filter_filter]

end

end NearTransversals
