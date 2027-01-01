module

public import ProperPlex.Probabilities.Normalization
public import ProperPlex.Probabilities.LowEnergy

@[expose] public section

namespace ProperPlex.Probabilities
open Finset

noncomputable section

open Selection
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r k : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ} {D G : Finset E} {s : Stage V E r}
  {p W : E → ℝ} {φ η : V → ℝ} {δ ε : E → ℝ}

structure Single (A : E → Finset V) (n r ρ k : ℕ) (D G : Finset E) (p : E → ℝ) : Prop where
  stars : ∀ v, starSum A p v = (k : ℝ)
  zero : ∀ e ∉ D, p e = 0
  bounds : ∀ e ∈ D, ((k : ℝ) / ρ) / 2 - 100/(r : ℝ)^3 ≤ p e ∧
                    p e ≤ 3 * ((k : ℝ) / ρ) / 2 + 100/(r : ℝ)^3
  typical : ∀ e ∈ G, |p e - (k : ℝ) / ρ| ≤ 100/(r : ℝ)^3
  phases : ∀ φ : V → ℝ, restrictedEnergy A D φ ≤ (r : ℝ)^4 →
    Fits p k φ (residual A φ) (1 / (n : ℝ)^10)

structure Common (A : E → Finset V) (n r : ℕ) (X : Finset V) (G : Finset E) : Prop where
  letters : X.card ≤ r^24
  loss : (univ \ G).card ≤ n * r^25
  avoid : ∀ e ∈ G, Disjoint (A e) X
  outside : ∀ v ∉ X, (star A v \ G).card * r^3 ≤ 2*n
  flat : ∀ φ : V → ℝ, restrictedEnergy A (active A X) φ ≤ (r : ℝ)^4 →
    ∀ e ∈ active A X, |residual A φ e| ≤ 1/(r : ℝ)^6

theorem single (hs : Scale n r) (hc : C ≤ (r : ℝ)^2) (hg : Geometry A n ρ q w)
    (h : s.Final C n q A Γ ((n : ℝ)^20)) (ha : ArithmeticLaw A n q w (r^50) ok)
    (hk : ok k) (hle : k ≤ ρ) :
    ∃ p, Single A n r ρ k (active A s.X) (retained A s.X s.B) p := by
  obtain ⟨W,hw,hw',hb,hm⟩ := h.adjust hs hg ha hk
  let G := retained A s.X s.B
  let p := meanWeight A q w k G + W
  have hn : 0 < G.card := lt_of_le_of_lt (Nat.zero_le _) (h.toValid.many hs hg)
  have hp := corrected_sums hg.law hw' hn hg.weight_pos k
  have hz := corrected_support hg.three s.X s.B hw q w k
  refine ⟨p,hp,hz,?_,?_,fun φ hφ => (match_all hs hc hg h hk hm rfl hp hz hφ).2⟩
  · intro e he
    have H := abs_le.mp (corrected_bound hs hg h.toValid hle hb e he)
    have hκ : 0 ≤ (k : ℝ) / ρ := by positivity
    obtain ⟨h₁,h₂⟩ := active_factor hg.three s.B he
    have h₁' := mul_le_mul_of_nonneg_right h₁ hκ
    have h₂' := mul_le_mul_of_nonneg_right h₂ hκ
    dsimp only [p,G]
    constructor <;> linarith only [H.1,H.2,h₁',h₂']
  · intro e he
    have H := corrected_bound hs hg h.toValid hle hb e (retained_active hg.three _ _ he)
    rw [retained_factor hg.three he,show (2 : ℝ) * ((k : ℝ) / ρ) / 2 = k / (ρ : ℝ) by ring] at H
    exact H

theorem common (hs : Scale n r) (hc : C ≤ (r : ℝ)^2) (hg : Geometry A n ρ q w)
    (h : s.Final C n q A Γ ((n : ℝ)^20)) (hk : ok k) :
    Common A n r s.X (retained A s.X s.B) := by
  have hx := h.toValid.letter_bound (by have := hs.large; omega)
  refine ⟨hx,h.toValid.retained_loss hs hg,fun _ he => (mem_retained.mp he).1,?_,?_⟩
  · intro v hv
    obtain ⟨hl,hd⟩ := retain_loss hg.linear h.included hv
    have hx' : s.X.card * r^3 ≤ n := by
      apply (Nat.mul_le_mul_right _ hx).trans
      rw [show r^24 * r^3 = r^27 by ring]
      exact hs.pow_le (by decide)
    apply (Nat.mul_le_mul_right _ hl).trans
    rw [Nat.add_mul]
    omega
  · intro φ hφ e he
    obtain ⟨_,_,_,_,hh⟩ := modeling hs hc hg h hk hφ
    exact (hh e he).1

theorem choose (hs : Scale n r) (hc : C ≤ (r : ℝ)^2) (hg : Geometry A n ρ q w)
    (ha : ArithmeticLaw A n q w (r^50) ok) (hp : SmallPacking C c n A Γ)
    (he : (r : ℝ)^55 ≤ c*n) (h0 : ok 0) :
    ∃ X G, Common A n r X G ∧
      ∀ k, ok k → k ≤ ρ → ∃ p, Single A n r ρ k (active A X) G p := by
  obtain ⟨t,h⟩ := Stage.select hg.three hg.linear (by have := hs.large; omega) hs.n_pos
    hg.reg hg.law hg.q_le hg.degree_hi hp hs.upper he ((n : ℝ)^20)
  exact ⟨_,_,common hs hc hg h h0,fun _ hk hle => single hs hc hg h ha hk hle⟩

end

end ProperPlex.Probabilities
