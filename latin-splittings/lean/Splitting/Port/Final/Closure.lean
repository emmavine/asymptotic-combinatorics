module

/- Adapted from ProperPlex/Final/Closure.lean of the library ProperPlex. -/

public import Splitting.Port.Uniform.Main
public import Splitting.Port.Assembly.Main

@[expose] public section

/-! # The counting theorem from the existence of the laws alone -/

namespace ProperPlex.Central
open Finset Selection Probabilities Fourier Window Stein

/-- The smaller constant β of the law is used in the whole analysis; the sizes of the
statement are then also admissible for β. -/
theorem central_products (h : SplitLaws) : CentralProducts := by
  intro α ha m hm η hη
  obtain ⟨β, hb, hle, h⟩ := h α ha
  obtain ⟨R, hR⟩ := h m hm η hη
  obtain ⟨L, hL⟩ := adequate_exists m β
  obtain ⟨N, hN, hn⟩ := large_eventually hL η (max R (massOrder m L η))
  refine ⟨N, hN, fun n hle' => ?_⟩
  obtain ⟨hd, hj⟩ := hn n hle'
  obtain ⟨hj₁, hj₂⟩ := max_le_iff.mp hj
  let _ : NeZero n := ⟨hd.scale.n_pos.ne'⟩
  have hw : Combine β m η L n (logLevel n) := by
    intro V E _ _ _ _ ρ q w b A k G X p ok Γ s hg hc hp hk hv hgrid hlow
    exact mass_lower_of_centers s hd.scale hb hd.tails hg hc hp (fun i => (hk.2 i).2)
      hv hgrid hk.1 hη hj₂ hlow
  obtain ⟨h₁, h₂⟩ := hR n (logLevel n) hd.scale hj₁
  exact ⟨fun S hS k hk => hd.latin hb hL hw hS (sizes_mono hle hk) (h₁ S hS k hk),
    fun B hB k hk => hd.steiner hb hL hw hB (sizes_mono hle hk) (h₂ B hB k hk)⟩

end ProperPlex.Central

namespace Splitting

/-- Existence and counting of all ordered partitions, from the laws of the colours. -/
theorem ordered_splittings_of_laws (h : ProperPlex.SplitLaws) : OrderedSplittings :=
  ProperPlex.ordered_of_products (ProperPlex.Central.central_products h)

end Splitting
