module

public import Resolutions.AssemblyTools
public import Resolutions.Final.Geometries

/-!
# The main theorem, from the theorems A, B and C
-/

@[expose] public section

namespace Resolutions

open Finset Filter

theorem main_of (hB : TheoremZeroSum) (hA : TheoremGeometries) (hC : TheoremEven) : TheoremMain := by
  obtain ⟨c₁, p₁, h₁⟩ := hB
  obtain ⟨c₂, p₂, C₂, d₂, h₂⟩ := hA
  obtain ⟨c₃, p₃, C₃, d₃, h₃⟩ := hC
  have l₁ : min c₁ (min c₂ c₃) ≤ c₁ := min_le_left _ _
  have l₂ : min c₁ (min c₂ c₃) ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have l₃ : min c₁ (min c₂ c₃) ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min c₁ (min c₂ c₃)) (1 / 2) := ⟨_, rfl⟩
  have p : 0 < c := by rw [hc]; exact lt_min (lt_min p₁ (lt_min p₂ p₃)) (by norm_num)
  have l₀ : c ≤ min c₁ (min c₂ c₃) := by rw [hc]; exact min_le_left _ _
  have l₁ := l₀.trans l₁
  have l₂ := l₀.trans l₂
  have l₃ := l₀.trans l₃
  have l₄ : c ≤ min c₁ (1 / 2) := le_min l₁ (by rw [hc]; exact min_le_right _ _)
  refine ⟨c, p, fun K => ?_, ?_, ?_, fun K => ?_⟩
  · obtain ⟨C, n₀, h⟩ := h₁ K
    refine ⟨max C 0, max n₀ 1, fun W _ _ _ ι _ V E U hn S G => ?_⟩
    have hn₀ : n₀ ≤ Fintype.card W := (le_max_left _ _).trans hn
    refine ⟨⟨fun pos => ?_, fun b => (h W ι V E U hn₀ S G b).1⟩, fun b =>
      (h W ι V E U hn₀ S G b).2.trans (power_mono ((le_max_right _ _).trans hn) l₁ (le_max_left _ _) (le_max_right _ _))⟩
    obtain ⟨⟨f, hf⟩⟩ := (Nat.card_pos_iff.1 pos).1
    exact theoremNecessary W ι E _ f (fun t ht => (S.triple t ht).2) hf
  · obtain ⟨m, hm⟩ := eventually_atTop.1 (pos_of_estimate p₂ C₂)
    refine ⟨max C₂ 0, max d₂ (max m 1), fun d hd => ?_⟩
    obtain ⟨e₁, e₂⟩ := h₂ d ((le_max_left _ _).trans hd)
    obtain ⟨a₁, a₂, -⟩ := large_pow d
    have dm : m ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
    have d1 : 1 ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
    exact ⟨⟨hm _ (dm.trans a₁) _ e₁, estimate_mono (d1.trans a₁) l₂ (le_max_left _ _) (le_max_right _ _) e₁⟩,
      hm _ (dm.trans a₂) _ e₂, estimate_mono (d1.trans a₂) l₂ (le_max_left _ _) (le_max_right _ _) e₂⟩
  · obtain ⟨m, hm⟩ := eventually_atTop.1 (pos_of_estimate p₃ C₃)
    refine ⟨max C₃ 0, max d₃ (max m 1), fun d hd => ?_⟩
    obtain ⟨low, e⟩ := h₃ d ((le_max_left _ _).trans hd)
    obtain ⟨-, -, a⟩ := large_pow d
    have dm : m ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
    have d1 : 1 ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
    exact ⟨low, hm _ (dm.trans a) _ e, estimate_mono (d1.trans a) l₃ (le_max_left _ _) (le_max_right _ _) e⟩
  · obtain ⟨C, d₀, h⟩ := PrescribedP.prescribed_of p₁ h₁ K
    refine ⟨max C 0, max d₀ 1, fun d hd ι _ => ?_⟩
    obtain ⟨a₁, a₂, -⟩ := large_pow d
    have d1 : 1 ≤ d := (le_max_right _ _).trans hd
    obtain ⟨g₁, g₂⟩ := h d ((le_max_left _ _).trans hd) ι
    exact ⟨fun F hι P => ⟨(g₁ F hι P).1, estimate_mono (d1.trans a₁) l₄ (le_max_left _ _) (le_max_right _ _) (g₁ F hι P).2⟩,
      fun F hι P => ⟨(g₂ F hι P).1, estimate_mono (d1.trans a₂) l₄ (le_max_left _ _) (le_max_right _ _) (g₂ F hι P).2⟩⟩

end Resolutions
