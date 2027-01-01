module

public import SpectralFactors.Closeout.Quota

@[expose] public section

/-! A cyclic detour changes the row while preserving the bridge bit. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}
    {W : I × Bool → Edges V} {s t : I × Bool}

lemma rotate_moves {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  cases n with
  | zero => omega
  | succ n =>
    intro he
    have hh := congrArg Fin.val he
    rw [coe_finRotate] at hh
    split at hh
    · rename_i h
      rw [h,Fin.val_last] at hh
      omega
    omega

lemma shift_rows (hi : 2 ≤ Fintype.card I) : ∃ σ : Equiv.Perm I, ∀ i, σ i ≠ i := by
  let e := Fintype.equivFin I
  refine ⟨e.trans ((finRotate _).trans e.symm),?_⟩
  intro i he
  have hh := congrArg e he
  change e (e.symm (finRotate _ (e i))) = e i at hh
  rw [Equiv.apply_symm_apply] at hh
  exact rotate_moves hi _ hh

lemma routes {C H : I × Bool → Edges V} {m k t : ℝ} (hi : 2 ≤ Fintype.card I)
    (hr : ∀ s u : I × Bool, s.1 ≠ u.1 → Transfer.Rich C H m k t s u) :
    ∃ σ : Equiv.Perm (I × Bool), Transfer.Routes C H m k t σ := by
  obtain ⟨τ,hτ⟩ := shift_rows hi
  let σ := Equiv.prodCongr τ (Equiv.refl Bool)
  refine ⟨σ,?_⟩
  intro s u _
  by_cases h : s.1 = u.1
  · have hh : (σ s).1 ≠ s.1 := hτ _
    exact .inr ⟨hr _ _ hh.symm,hr _ _ (by rw [← h]; exact hh)⟩
  exact .inl (hr _ _ h)

theorem transfer [Nonempty V] (h : Input f B U P) :
    ∃ W, Admissible f B W ∧ (∀ s, ((W s).card:ℤ) = quota f B U P s) ∧
      Transfer.Close (start f B P) W (budget R d (Fintype.card V)) (cap R d) := by
  have hi : 2 ≤ Fintype.card I := h.rows.symm ▸ f.scale.rows_two
  obtain ⟨σ,hσ⟩ := routes hi (fun s t => rich (s:=s) (t:=t) h)
  exact Transfer.exact_quota σ (supply h) hσ (quota_sum h) (quota_close h)
end

end SpectralFactors.Closeout
