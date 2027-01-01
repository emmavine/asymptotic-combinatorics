module

public import LatinPlexes.Statement

@[expose] public section

/-! Degree totals, tightness and the effect of deleting one cell. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Upper

variable {n : ℕ}

@[simp] theorem mem {L : Square n} {S : Finset (Cell n)} {r k : ℕ} :
    S ∈ plexes L r k ↔ S.card = k ∧ Bounded L r S := by
  simp [plexes]

theorem total_degree (L : Square n) (S : Finset (Cell n)) (i : Fin 3) :
    ∑ x, degree L S i x = S.card := by
  simpa [degree] using sum_fiberwise S (label L i) (fun _ => (1:ℕ))

theorem tight {L : Square n} {S : Finset (Cell n)} {r : ℕ} :
    S ∈ plexes L r (r*n) ↔ ∀ i x, degree L S i x = r := by
  rw [mem]
  constructor
  · rintro ⟨hc,hh⟩ i x
    have hu : ∑ y, degree L S i y = ∑ _y : Fin n, r := by
      rw [total_degree,hc]
      simp [mul_comm]
    exact (sum_eq_sum_iff_of_le (fun y _ => hh i y)).mp hu x (mem_univ _)
  · intro h
    exact ⟨by rw [← total_degree L S 0]; simp [h,mul_comm],fun i x => (h i x).le⟩

theorem latin_table {G : Type} [Group G] (e : G ≃ Fin n) : IsLatin (table e) := by
  exact ⟨fun i => (e.symm.trans ((Equiv.mulLeft (e.symm i)).trans e)).bijective,
    fun j => (e.symm.trans ((Equiv.mulRight (e.symm j)).trans e)).bijective⟩

theorem erase_degree {L : Square n} {S : Finset (Cell n)} {r : ℕ}
    (hs : S ∈ plexes L r (r*n)) {e : Cell n} (he : e ∈ S)
    (i : Fin 3) (x : Fin n) :
    degree L (S.erase e) i x < r ↔ label L i e = x := by
  have ht := tight.mp hs i x
  unfold degree at *
  rw [filter_erase]
  by_cases h : label L i e = x
  · have hm : e ∈ S.filter (fun z => label L i z = x) := mem_filter.mpr ⟨he,h⟩
    rw [card_erase_of_mem hm,ht]
    have ht' : 0 < r := ht ▸ card_pos.mpr ⟨e,hm⟩
    exact iff_of_true (Nat.sub_lt ht' (by decide)) h
  · have hm : e ∉ S.filter (fun z => label L i z = x) := by simp [h]
    simp [erase_eq_of_notMem hm,ht,h]

end Upper

end

end LatinPlexes
