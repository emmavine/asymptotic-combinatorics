module

public import SpectralFactors.Reserve.Statement

@[expose] public section

/-! The regular reserve follows from edge sampling and exact adjustment. -/

namespace SpectralFactors.Reserve

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double Bisect

/-- Two units of the common budget suffice even when different graphs use
the same product coordinates. -/
def SamplingStep : Prop :=
  ∀ {V : Type} [Fintype V] {P : FinProd} {G : Edges V} {U : Finset V}
    {d : ℕ} {p a Q δ w : ℝ} {R : Sample P (Finset V)}, Draw d p a Q δ →
    Simple G → Carried G U → (∀ x, deg G x ≤ d) → Expands (copies G) (tube U) a →
    (∀ i, (R.bag G i).card ≤ 1) → (∀ e ∈ G, R.density e = p) →
    w ≤ Q → (∀ x ∈ U, |p*deg G x - Q| ≤ w) →
    Guard P d 2 (fun ω => Expands (copies (R.sel G ω)) (tube U) (p*a/2) ∧
      Close (R.sel G ω) U Q (w+δ))

def AdjustStep : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {U A : Finset V}
    {Q a ε z : ℝ} {s : ℕ}, Adjustment Q a ε z s →
    Simple G → Carried G U → Close G U Q ε → Expands (copies G) (tube U) a →
    Half G U A a ε → ∃ R ⊆ G, (∀ x ∈ U, deg R x = s) ∧
      Expands (copies R) (tube U) (a/2)

def CoinStep : Prop :=
  ∀ (V : Type) [Fintype V] {p : ℝ}, 0 < p → p ≤ 1 →
    ∃ (P : FinProd) (R : Sample P (Finset V)),
      (∀ G i, (R.bag G i).card ≤ 1) ∧ ∀ e, R.density e = p

theorem assemble (hcoin : CoinStep) (hsam : SamplingStep) (hadj : AdjustStep) :
    RegularReserve := by
  intro V _ G d s u θ L Q a ε z h hs hr hev he hn
  obtain ⟨P,T,hT,hp⟩ := hcoin V h.thin.pos h.prob
  have hx := Double.far hs hr h.input h.input_le he hn
  rw [← tube_univ] at hx
  have hm (x : V) (_ : x ∈ (univ : Finset V)) : |θ*deg G x - Q| ≤ 0 := by
    rw [hr x,h.scale,sub_self,abs_zero]
  have hg := hsam h.thin hs (carried_univ _) (fun x => (hr x).le) hx (hT G)
    (fun e _ => hp e) h.thin.target.le hm
  have pay : (2:ℝ) ≤ Budget.base d ^ 30 :=
    (Budget.base_two h.thin.size).trans (le_self_pow₀ (Budget.base_one d) (by norm_num))
  obtain ⟨ω,_,hex,hc⟩ := hg.exists_pos pay
  rw [zero_add] at hc
  have hs' := hs.sub (T.sel_sub G ω)
  have he' := hex.weaken h.expansion
  obtain ⟨A,hA⟩ := halve h.bisect hs' (carried_univ _) (by rwa [card_univ]) hc he'
  obtain ⟨R,hR,hr',hx'⟩ := hadj h.adjust hs' (carried_univ _) hc he' hA
  exact ⟨R,hR.trans (T.sel_sub _ _),fun x => hr' x (mem_univ _),by rwa [tube_univ] at hx'⟩
end

end SpectralFactors.Reserve
