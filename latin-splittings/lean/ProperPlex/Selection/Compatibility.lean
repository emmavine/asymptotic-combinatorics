module

public import ProperPlex.Selection.Mix

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n k K : ℕ} {ok : ℕ → Prop}
  {D G : Finset E} {θ : ι → V → ℝ} {δ : ι → E → ℝ}

theorem target_integral (hw : WeightLaw A q w) (hG : 0 < G.card) (hw' : 0 < w)
    (hd : ∀ i, Lifts A (θ i) (δ i)) (k r : ℕ) (i : ι) :
    ∃ z : ℤ, ((w * G.card * r : ℕ) : ℝ) * target A q w k G θ δ i = z := by
  have hn : (G.card : ℝ) ≠ 0 := by positivity
  have hh : (w : ℝ) ≠ 0 := by positivity
  have ht := Turns.sum (s := G) (fun f _ => (hd i).psi_turns hw f)
  rw [sum_const,nsmul_eq_mul] at ht
  obtain ⟨z,hz⟩ := ht
  refine ⟨-(r : ℤ) * k * z,?_⟩
  rw [target, meanWeight_eval, hz]
  push_cast
  field_simp
  ring

/-- On each short integral test the row values are constant on the retained family. -/
def Stable (A : E → Finset V) (q : ℕ) (D G : Finset E) (δ : ι → E → ℝ)
    (L U : ℝ) : Prop :=
  ∀ a : ι → ℤ, (∀ i, |(a i : ℝ)| ≤ U) →
    ∀ b, (∑ e ∈ D, |combination δ a e - cellSum A b e|) < L →
    ∃ P, ∀ f ∈ G, psi A q (combination δ a) f = P

theorem fill_reserved {y : E → ℝ} {φ : V → ℝ} (hy : Lifts A φ y)
    (b : V → ℝ) (D : Finset E) :
    ∃ y' : E → ℝ, Lifts A φ y' ∧ (∀ e ∈ D, y' e = y e) ∧
      (∑ e, |y' e - cellSum A b e|) ≤
        (∑ e ∈ D, |y e - cellSum A b e|) + ((univ \ D).card : ℝ) := by
  let y' (e : E) := if e ∈ D then y e else y e - (round (y e - cellSum A b e) : ℝ)
  have he (e) (h : e ∈ D) : y' e = y e := if_pos h
  refine ⟨y',?_,he,?_⟩
  · intro e
    apply Turns.trans _ (hy e)
    by_cases h : e ∈ D
    · exact Turns.of_eq (he e h)
    · exact ⟨-round (y e - cellSum A b e),by simp [y',h,sub_eq_add_neg]⟩
  · rw [← sum_sdiff (subset_univ D), add_comm]
    apply add_le_add
    · exact le_of_eq (sum_congr rfl fun e h => by rw [he e h])
    · calc
        _ ≤ ∑ _e ∈ univ \ D, (1 : ℝ) := by
          apply sum_le_sum
          intro e h
          have ho := (mem_sdiff.mp h).2
          dsimp [y']
          rw [if_neg ho, sub_right_comm]
          exact (abs_sub_round _).trans (by norm_num)
        _ = _ := by simp

theorem Stable.compatible {L U : ℝ} (h : Stable A q D G δ L U)
    (hs : Supported A q D G) (hG : 16*n*K < G.card)
    (hK : L + ((univ \ D).card : ℝ) ≤ K) (ha : ArithmeticLaw A n q w K ok)
    (hd : ∀ i, Lifts A (θ i) (δ i)) (hk : ok k) :
    Compatible A D δ L U (target A q w k G θ δ) := by
  intro a hu b hb
  obtain ⟨P,hP⟩ := h a hu b hb
  obtain ⟨y,hy,hy',hc⟩ := fill_reserved (mix_lifts hd a) b D
  have hp (f) (hf : f ∈ G) : psi A q y f = P := (hs.change hf hy').trans (hP f hf)
  have hh := ha (mix θ a) y hy b (hc.trans ((add_le_add_left hb.le _).trans hK))
    G hG P hp k hk
  rw [target_mix,meanWeight_eval]
  have hsum : ∑ f ∈ G, psi A q (combination δ a) f = G.card * P := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl hP
  have hne : (G.card : ℝ) ≠ 0 := by exact_mod_cast (show G.card ≠ 0 by omega)
  rw [hsum,← mul_assoc,div_mul_cancel₀ _ hne]
  exact hh.integral

end

end ProperPlex.Selection
