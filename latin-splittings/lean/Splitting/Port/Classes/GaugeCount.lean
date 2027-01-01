module

/- Adapted from ProperPlex/Classes/GaugeCount.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.Decomposition

/-! # Record at most three coordinates per colour for grid gauges -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {m : ℕ} {A : E → Finset V} {ok : ℕ → Prop}

/-- It suffices that the gauges are determined by at most three samples. -/
theorem gauge_count (Γ : Gauges A ok) (b : Fin m) (M : ℕ) [NeZero M]
    (sample : Fin 3 → V) (index : V → Fin 3)
    (h : ∀ γ, Γ.mem γ → ∀ v, γ v = γ (sample (index v))) :
    (gaugeSet Γ b M).card ≤ M ^ (3 * m) := by
  let S := gaugeSet Γ b M
  let record (a : S) (x : Free b × Fin 3) : ZMod M := a.val (x.1, sample x.2)
  have he (a : S) (i : Free b) (v : V) : a.val (i, v) = record a (i, index v) := by
    obtain ⟨γ, hg, ha⟩ := mem_gaugeSet.mp a.property
    apply coord_inj
    exact (ha i v).trans ((Turns.of_eq (h _ (hg i) v)).trans (ha i (sample (index v))).symm)
  have hinj : Function.Injective record := by
    intro a d had
    refine Subtype.ext (funext fun x => ?_)
    exact (he a x.1 x.2).trans ((congrFun had (x.1, index x.2)).trans (he d x.1 x.2).symm)
  have hc := Fintype.card_le_of_injective record hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_prod, free_card, Fintype.card_fin,
    ZMod.card] at hc
  exact hc.trans (Nat.pow_le_pow_right (NeZero.pos M) (by omega))

variable {n : ℕ}

theorem latin_gauge_count (L : Square n) (hn : 0 < n) (b : Fin m) (M : ℕ) [NeZero M] :
    (gaugeSet (latinGauges L) b M).card ≤ M ^ (3 * m) := by
  apply gauge_count _ _ _ (fun i => (i, ⟨0, hn⟩)) Prod.fst
  rintro γ ⟨β, _, hb⟩ ⟨i, x⟩
  exact (hb i x).trans (hb i _).symm

theorem steiner_gauge_count {B : System n} (hB : IsSteiner B) (hn : 0 < n)
    (b : Fin m) (M : ℕ) [NeZero M] :
    (gaugeSet (steinerGauges hB) b M).card ≤ M ^ (3 * m) := by
  apply gauge_count _ _ _ (fun _ => ⟨0, hn⟩) (fun _ => 0)
  rintro γ ⟨β, _, hb⟩ v
  exact (hb v).trans (hb _).symm

end ProperPlex.Fourier

end
