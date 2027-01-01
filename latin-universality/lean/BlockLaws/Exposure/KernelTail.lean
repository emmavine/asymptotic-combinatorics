module

public import BlockLaws.Exposure.KernelMean

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {n D i j : ℕ} {p : Colour i → ℝ} {q : Colour j → ℝ}
    {A : Array3 n D} {L K H : ℝ}

/-- The matrix of means need only have bounded row and column sums.
    Its individual entries need not be small. -/
structure Controlled (M μ : Kernel n) (K H : ℝ) : Prop where
  diag : ∀ t, |M t t| ≤ (n:ℝ) * K
  osc : ∀ y t, |M y t - μ y t| ≤ 32*K*Real.sqrt n*H
  rows : ∀ y, ∑ t, |μ y t| ≤ (n:ℝ)*K
  cols : ∀ t, ∑ y, |μ y t| ≤ (n:ℝ)*K

def typical (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (u v : Pair D i j) (K H : ℝ) (X : Paint n i) : Prop :=
  Controlled (kernel A p u v X) (meanKernel A p u v) K H ∧
  |diagonal q u.2.2 v.2.2 (kernel A p u v X) -
    avg (iid p) (fun T => diagonal q u.2.2 v.2.2 (kernel A p u v T))| ≤
      32 * (n:ℝ) * K * Real.sqrt n * H

theorem kernel_tail (hn : 0 < n) (hp : IsLaw p) (hA : Bounded A L)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (u v : Pair D i j) (y t : Fin n) :
    mass (iid p) (fun X => 32 * L^2 * Real.sqrt n * H <
      |kernel A p u v X y t - meanKernel A p u v y t|) ≤ 2 * risk H := by
  have hL' : 0 < L := by linarith
  have h := uniform_mcdiarmid hp hn (show 0 < 4*L^2 by positivity) hH
    (fun X => kernel A p u v X y t) (kernel_change hp hA hL u v y t)
  rw [show (8:ℝ)*(4*L^2) = 32*L^2 by ring] at h
  exact (mass_mono (iid_law (Fin n) hp) (fun _ hx => le_of_lt hx)).trans h

theorem diagonal_tail (hn : 0 < n) (hp : IsLaw p) (hq : IsLaw q) (hA : Bounded A L)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (u v : Pair D i j) :
    mass (iid p) (fun X => 32 * (n:ℝ) * L^2 * Real.sqrt n * H <
      |diagonal q u.2.2 v.2.2 (kernel A p u v X) -
       avg (iid p) (fun T => diagonal q u.2.2 v.2.2 (kernel A p u v T))|) ≤
      2 * risk H := by
  have hL' : 0 < L := by linarith
  have h := uniform_mcdiarmid hp hn (show 0 < 4*(n:ℝ)*L^2 by positivity) hH
    (fun X => diagonal q u.2.2 v.2.2 (kernel A p u v X)) (diagonal_change hp hq hA hL u v)
  rw [show (8:ℝ)*(4*(n:ℝ)*L^2) = 32*n*L^2 by ring] at h
  exact (mass_mono (iid_law (Fin n) hp) (fun _ hx => le_of_lt hx)).trans h

theorem typical_tail (hn : 0 < n) (hp : IsLaw p) (hq : IsLaw q) (hA : Bounded A L)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (u v : Pair D i j) :
    mass (iid p) (fun X => ¬ typical A p q u v (L^2) H X) ≤
      ((n:ℝ)^2 + 1) * (2 * risk H) := by
  let entry (w : Fin n × Fin n) (X : Paint n i) :=
    32 * L^2 * Real.sqrt n * H < |kernel A p u v X w.1 w.2 - meanKernel A p u v w.1 w.2|
  have hm := mass_cover_uniform (iid_law (Fin n) hp) (S := fun X => ∃ w, entry w X)
    entry (fun _ h => h) (fun w => kernel_tail hn hp hA hL hH u v w.1 w.2)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq] at hm
  rw [add_mul,one_mul]
  refine le_trans (mass_cover (iid_law (Fin n) hp) ?_) (add_le_add hm
    (diagonal_tail hn hp hq hA hL hH u v))
  intro X hx
  by_contra! h
  have he (y t : Fin n) : |kernel A p u v X y t - meanKernel A p u v y t| ≤
      32 * L^2 * Real.sqrt n * H := le_of_not_gt (h.1 (y,t))
  exact hx ⟨⟨fun t => kernel_bound hp hA X u v t t,he,mean_kernel_row hp hA hL u v,
    mean_kernel_col hp hA hL u v⟩,h.2⟩

end
end BlockLaws.Exposure
