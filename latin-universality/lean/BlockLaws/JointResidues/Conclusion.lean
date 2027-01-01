module

public import BlockLaws.JointResidues.Marginal
public import BlockLaws.Latin.Conclusion

@[expose] public section

namespace BlockLaws.JointResidues

open Finset Filter
open scoped Topology

variable {n D i j k : ℕ}

noncomputable section


open Boxes

theorem rate_zero {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun m => 1 / scale (n m)^21) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop (show (0:ℝ) < 21/160 by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp hn)
  simpa only [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _), scale_rate,one_div] using hh

/-- The maximal modulus can refer to a different free block at each order. -/
theorem critical_of_estimates (hB : BoxEstimate) (hS : Residues.CriticalModulus) :
    Critical := by
  intro i j k hi hj hk η hη n ℓ hn Q s t u h
  constructor
  · intro hu
    have hu' : (univ : Finset (Block 1 i j k)).Nonempty :=
      ⟨((0,⟨0,hi⟩,⟨0,hj⟩),⟨0,hk⟩),mem_univ _⟩
    choose b _hmem hb using (fun m => univ.exists_mem_eq_sup hu' (ℓ m))
    let l := fun m => ℓ m (b m)
    let s' := fun m => binary (n m) (b m).1.2.1 (s m)
    let t' := fun m => binary (n m) (b m).1.2.2 (t m)
    let u' := fun m => binary (n m) (b m).2 (u m)
    have h' : ∀ᶠ m in atTop, Latin (Q m) ∧ Residues.Interior (n m) η (s' m) ∧
        Residues.Interior (n m) η (t' m) ∧ Residues.Interior (n m) η (u' m) ∧ 2 ≤ l m := by
      filter_upwards [h] with m hm
      obtain ⟨hQ,hs,ht,hv,hl⟩ := hm
      exact ⟨hQ,binary_interior _ hs,binary_interior _ ht,binary_interior _ hv,hl _⟩
    have hp : ∀ m, peak (ℓ m) = l m := hb
    simp_rw [hp]
    apply (hS η hη n l hn Q s' t' u' h').mp
    intro ε hε
    filter_upwards [h,hu ε hε] with m hm hr
    obtain ⟨-,hs,ht,hv,hl⟩ := hm
    exact marginal_bound (Q m) hs.1 ht.1 hv.1 (ℓ m) (fun d => by have := hl d; omega)
      ε hr (b m)
  · intro hp
    obtain ⟨C,hC,N,hN,hc⟩ := hB i j k hi hj hk η hη
    have ht : Tendsto (fun m => C * ((peak (ℓ m):ℝ) / n m + 1 / scale (n m)^21))
        atTop (𝓝 0) := by
      simpa only [add_zero,mul_zero] using (hp.add (rate_zero hn)).const_mul C
    have hp' : Tendsto (fun m => C * ((peak (ℓ m):ℝ) / n m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hp.const_mul C
    intro ε hε
    filter_upwards [h,hn.eventually (eventually_ge_atTop N),
      ht.eventually (gt_mem_nhds hε),hp'.eventually (gt_mem_nhds zero_lt_one)] with m hm hmN hlim hsize
    obtain ⟨hQ,hs,ht',hv,hl⟩ := hm
    have hn' : 0 < (n m:ℝ) := by exact_mod_cast (show 0 < n m by omega)
    have hsiz : C * (peak (ℓ m):ℝ) ≤ n m := by
      change C * ((peak (ℓ m):ℝ) / (n m:ℝ)) < 1 at hsize
      rw [← mul_div_assoc,div_lt_iff₀ hn',one_mul] at hsize
      exact hsize.le
    intro a
    exact (hc (n m) hmN (Q m) (s m) (t m) (u m) hQ hs ht' hv (ℓ m)
      (fun d => by have := hl d; omega) hsiz a).trans (le_of_lt hlim)

end
end BlockLaws.JointResidues
