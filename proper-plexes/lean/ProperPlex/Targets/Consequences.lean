module

public import ProperPlex.Targets.Binary
public import ProperPlex.Targets.Cyclic

@[expose] public section

namespace ProperPlex
open Finset

/-- Binary specialization, with the smaller parameter needed for the largest part. -/
theorem dense_of_ordered (h : OrderedPartitions) : DensePlexes := by
  intro α hα _ ε hε
  obtain ⟨N,hN,hmain⟩ :=
    h (min α (1/7)) (lt_min hα (by norm_num)) 2 (by decide) ε hε
  refine ⟨N,hN,fun n hn => ?_⟩
  have hn9 : 9 ≤ n := hN.trans hn
  obtain ⟨hl,ht⟩ := hmain n hn
  constructor
  · intro L hL k hd ho
    have hc : latinOK n (n-k) := by
      unfold latinOK at *
      rw [Nat.odd_iff, Nat.even_iff] at ho ⊢
      omega
    exact (hl L hL _ (hd.two hα ho hc)).binary hL.regular (by omega) (hd.le hα)
  · intro B hB k hd ho
    have hf : 3 ∣ ((n-1)/2)*n := (steiner_obstruction n B hB _ _ hB.regular.full).2
    have hc : steinerOK n ((n-1)/2-k) := by
      unfold steinerOK
      rw [Nat.sub_mul]
      exact Nat.dvd_sub hf ho
    exact (ht B hB _ (hd.two hα ho hc)).binary hB.regular (by omega) (hd.le hα)

/-- Taking a fixed central even size suffices for the proper-plex question. -/
theorem pula_of_dense (h : DensePlexes) : Pula := by
  obtain ⟨N,hN,hn⟩ := h (1/4) (by norm_num) (by norm_num) 1 (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn' L hL
  let k := 2 * (n / 4)
  have hn9 := hN.trans hn'
  have hk : 0 < k ∧ k < n ∧ n ≤ 4*k ∧ 4*k ≤ 3*n := by unfold k; omega
  have hd : Dense (1/4) n k := by
    have ha : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hk.2.2.1
    have hb : 4 * (k : ℝ) ≤ 3 * n := by exact_mod_cast hk.2.2.2
    constructor <;> linarith
  have ho : latinOK n k := Or.inr ⟨n/4, two_mul _⟩
  obtain ⟨s, hs⟩ := ((hn n hn').1 L hL k hd ho).1
  exact ⟨k, hk.1, hk.2.1, s, hs, hs.complement hL.regular⟩

end ProperPlex
