module

public import ProperPlex.Rate.Main
public import ProperPlex.Assembly.Main

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Selection Probabilities Fourier Window

theorem assembly : Assembly := by
  intro α ha m _ η hη L _
  refine ⟨massOrder m L η,?_⟩
  intro n r _ h hj V E _ _ _ _ ρ q w b A k G X p ok Γ s hg hc hp hk hv hgrid hlow
  exact mass_lower_of_centers s h.scale ha h.tails hg hc hp (fun i => (hk.2.1 i).2)
    hv hgrid hk.1 hη hj hlow

theorem quantitative {α : ℝ} {m : ℕ} {L : ℝ} {n r : ℕ} [NeZero n]
    (ha : 0 < α) (hL : Adequate m α L) (h : Large α m 1 L n r)
    (ht : cost L + 100 ≤ (r : ℝ)) : Rate.Exponential α m n r := by
  intro V E _ _ _ _ ρ q w b A k G X p ok Γ s hg hc hp hk hv hgrid
  exact mass_exponential_of_centers s h.scale ha h.tails hg hc hp (fun i => (hk.2.1 i).2)
    hv hgrid hk.1 ht (h.boxes ha hL hg hc hk hp hv hgrid s)

theorem central_products : CentralProducts := products assembly

end

end ProperPlex.Central
