module

public import DenseHost.Main

@[expose] public section

/-!
# The class of hosts contains graphs which are not complete

A test that the theorems on dense hosts are not only about the complete graph. More generally the complement of an
`s`-regular graph with `s` small is a host (`host_complement` in `Hosts.lean`).
-/

namespace DenseHost

open Finset
open scoped Classical

/-- The perfect matching `{0,1}, {2,3}, ...` on `2n` vertices. -/
def pairing (n : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj u v := u ≠ v ∧ u.val / 2 = v.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem pairing_regular (n : ℕ) : IsRegular (pairing n) 1 := by
  intro v
  rw [card_eq_one]
  have hv := v.isLt
  refine ⟨⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, by split_ifs <;> omega⟩, ?_⟩
  ext w
  have hw := w.isLt
  simp only [mem_filter, mem_univ, true_and, mem_singleton, pairing, ne_eq, Fin.ext_iff]
  split_ifs <;> constructor <;> intro h <;> omega

/-- For `n` large the complement of `pairing n` is a host, not complete, which has a one-factorization. -/
theorem hosts_not_complete : ∀ᶠ n : ℕ in Filter.atTop,
    (pairing n)ᶜ ≠ ⊤ ∧ IsHost (1 / 2) (1 / 20) (pairing n)ᶜ (2 * n - 2) ∧ 0 < numOrdered (pairing n)ᶜ (2 * n - 2) := by
  have ht : Filter.Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) - 1 / 20)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (fun n => by simp; omega) Filter.tendsto_id))
  obtain ⟨n₀, h₀⟩ := DenseHost.mainStatement.1 (1 / 2) (by norm_num) (1 / 20) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
  filter_upwards [ht.eventually_ge_atTop 4, Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop n₀] with n h4 h2 hn
  have hH : IsHost (1 / 2) (1 / 20) (pairing n)ᶜ (2 * n - 2) :=
    host_complement (pairing_regular n) (by omega) (by omega) (by push_cast at h4 ⊢; linarith)
  refine ⟨fun e => ?_, hH, ?_⟩
  · have : (pairing n)ᶜ.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [e]; simp [Fin.ext_iff]
    exact this.2 ⟨by simp [Fin.ext_iff], by norm_num⟩
  · have h := h₀ n hn _ _ hH
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_div] at h
    norm_num at h

end DenseHost
