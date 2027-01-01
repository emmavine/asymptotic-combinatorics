module

public import ProperPlex.Probabilities.Model

@[expose] public section

namespace ProperPlex.Probabilities
open Finset

noncomputable section

open Selection
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r k : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ} {D G : Finset E} {s : Stage V E r}
  {p W : E → ℝ} {φ η : V → ℝ} {δ ε : E → ℝ}

theorem match_budget (hs : Scale n r) (I J : Finset (Fin r)) :
    I.card * (8 * ((r : ℝ)^3)^2 / (n : ℝ)^20) +
    J.card * (8 * ((r : ℝ)^3)^2 / (n : ℝ)^20) ≤ 1 / (n : ℝ)^10 := by
  have hn := hs.n_pos
  have hI : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hJ : J.card ≤ r := (card_le_univ J).trans_eq (Fintype.card_fin r)
  have hI' : (I.card : ℝ) ≤ r := by exact_mod_cast hI
  have hJ' : (J.card : ℝ) ≤ r := by exact_mod_cast hJ
  calc
    _ ≤ r * (8 * ((r : ℝ)^3)^2 / (n : ℝ)^20) +
        r * (8 * ((r : ℝ)^3)^2 / (n : ℝ)^20) := by gcongr
    _ = (16 * (r : ℝ)^7) / (n : ℝ)^20 := by ring
    _ ≤ _ := by
      have hb : 16 * r^7 ≤ n^10 :=
        (hs.pow_budget (by have := hs.large; omega : 16 ≤ r) (by decide : 7 < 1000)).trans
          (Nat.le_self_pow (by decide) _)
      field_simp
      exact_mod_cast hb

theorem match_all (hs : Scale n r) (hc : C ≤ (r : ℝ)^2) (hg : Geometry A n ρ q w)
    (h : s.Final C n q A Γ ((n : ℝ)^20)) (hk : ok k)
    (hm : Matched A G q w k r s.θ (s.rows A) W n)
    (hdef : p = meanWeight A q w k G + W)
    (hp : ∀ v, starSum A p v = (k : ℝ)) (hz : ∀ e ∉ active A s.X, p e = 0)
    (hφ : restrictedEnergy A (active A s.X) φ ≤ (r : ℝ)^4) :
    (∀ e ∈ active A s.X, |residual A φ e| ≤ 1/(r : ℝ)^6) ∧
    Fits p k φ (residual A φ) (1 / (n : ℝ)^10) := by
  obtain ⟨I,J,ξ,ht,he⟩ := modeling hs hc hg h hk hφ
  refine ⟨fun e ha => (he e ha).1,?_⟩
  have h0 (i) : Fits p k (s.θ i) (s.rows A i) (8 * ((r : ℝ)^3)^2 / (n : ℝ)^20) := by
    rw [hdef]
    exact Fits.elementary hm i
  have hI := Fits.sum I (fun i _ => h0 i)
  have hJ := Fits.sum J (fun i _ => h0 i)
  apply (((hI.sub hJ).mono (match_budget hs I J)).shift hp ξ).congr ht
  intro e
  by_cases ha : e ∈ active A s.X
  · rw [(he e ha).2]
  · simp only [hz e ha, zero_mul]

theorem corrected_support (ht : triples A) (X : Finset V) (B : Finset E)
    (hw : ∀ e ∉ active A X, W e = 0) (q w k : ℕ) :
    ∀ e ∉ active A X, (meanWeight A q w k (retained A X B) + W) e = 0 := by
  intro e he
  rw [Pi.add_apply, meanWeight_support (retained_supported ht _ _ _) _ _ _ he, hw e he, add_zero]

theorem corrected_sums (hl : WeightLaw A q w)
    (hw : ∀ v, starSum A W v = 0) (hG : 0 < G.card) (hw' : 0 < w) (k : ℕ) (v : V) :
    starSum A (meanWeight A q w k G + W) v = (k : ℝ) := by
  rw [starSum]
  simp only [Pi.add_apply,sum_add_distrib]
  exact (congrArg₂ (· + ·) (meanWeight_star hl hG hw' k v) (hw v)).trans (add_zero _)

end

end ProperPlex.Probabilities
