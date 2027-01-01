module

public import ProperPlex.Rate.Product

@[expose] public section

namespace ProperPlex.Rate
open Finset

noncomputable section

open Selection Probabilities Fourier Covariance Window Stein
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Γ : Gauges A ok}
  {U : Directions b A q w D p} {M : ℕ} [NeZero M] {L : ℝ} {a z : Domain b V M}
  {e : E} {i j : Fin m}

variable {K : ℝ}

variable {η : ℝ}

open Central Colors

theorem Ordered.binary {C : ℝ} {j : ℕ} (ht : Ordered A C n ρ (twoSizes ρ j))
    (hr : regular A ρ) (hd : 0 < ρ) (hj : j ≤ ρ) : Single A C n ρ j := by
  unfold Ordered at ht
  rw [binary_entropy hd hj,binary_count hr] at ht
  exact ht

theorem single_rate (h : OrderedRate) : DenseRate := by
  intro α hα _
  obtain ⟨C,hC,N,hN,hmain⟩ :=
    h (min α (1/7)) (lt_min hα (by norm_num)) 2 (by decide)
  refine ⟨C,hC,N,hN,fun n hn => ?_⟩
  have hn9 : 9 ≤ n := hN.trans hn
  obtain ⟨hl,ht⟩ := hmain n hn
  constructor
  · intro S hS j hd ho
    have hc : latinOK n (n-j) := by
      unfold latinOK at *
      rw [Nat.odd_iff,Nat.even_iff] at ho ⊢
      omega
    exact (hl S hS _ (hd.two hα ho hc)).binary hS.regular (by omega) (hd.le hα)
  · intro B hB j hd ho
    have hf : 3 ∣ ((n-1)/2)*n := (steiner_obstruction n B hB _ _ hB.regular.full).2
    have hc : steinerOK n ((n-1)/2-j) := by
      unfold steinerOK
      rw [Nat.sub_mul]
      exact Nat.dvd_sub hf ho
    exact (ht B hB _ (hd.two hα ho hc)).binary hB.regular (by omega) (hd.le hα)

end

end ProperPlex.Rate
