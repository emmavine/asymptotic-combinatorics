module

public import SpectralFactors.Transfer.Room

@[expose] public section

/-! A direct transfer and composition of transfers. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Transfer

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {C Q E : I → Edges V} {q : I → ℤ} {s t i : I} {m K D : ℝ}

/-- Net movement and a bound on the number of changes, part by part. -/
structure Move (G : Edges V) (C E Q Q' : I → Edges V) (K : ℝ)
    (s t : I) (cost : I → ℕ) : Prop where
  valid : Valid G E Q'
  limit : ∀ i x, (deg (gap (C i) (Q' i)) x : ℝ) ≤ K
  net : ∀ i, (Q' i).card + unitAt s i = (Q i).card + unitAt t i
  spent : ∀ i, (gap (C i) (Q' i)).card ≤ (gap (C i) (Q i)).card + cost i

def bill (s t : I) (i : I) := unitAt s i + unitAt t i

theorem direct (h : Supply G C E m K D) (hv : Valid G E Q) (hc : Close C Q m K)
    (hr : Rich C E m K D s t) :
    ∃ Q', Move G C E Q Q' K s t (bill s t) := by
  obtain ⟨e,he,ha,hs,ht⟩ := room h hv hc hr
  refine ⟨change Q s t e,valid_change hv hr.1 he ha,change_local hc h.cap hs ht,
    size_change hv hr.1 he,?_⟩
  intro i
  rw [bill,← Nat.add_assoc]
  exact change_cost C Q s t e i

namespace Move

variable {Q' Q'' : I → Edges V} {a b c : I → ℕ} {u : I}

lemma close (h : Move G C E Q Q' K s t a)
    (ha : ∀ i, ((gap (C i) (Q i)).card : ℝ) + a i ≤ m) : Close C Q' m K := by
  intro i
  refine ⟨?_,h.limit i⟩
  apply le_trans _ (ha i)
  exact_mod_cast h.spent i

lemma mono (h : Move G C E Q Q' K s t a)
    (hab : ∀ i, a i ≤ b i) : Move G C E Q Q' K s t b :=
  ⟨h.valid,h.limit,h.net,fun i => (h.spent i).trans (Nat.add_le_add_left (hab i) _)⟩

lemma compose (h : Move G C E Q Q' K s u a) (h' : Move G C E Q' Q'' K u t b)
    (hc : ∀ i, a i + b i ≤ c i) : Move G C E Q Q'' K s t c := by
  refine ⟨h'.valid,h'.limit,?_,?_⟩
  · intro i
    have := h.net i
    have := h'.net i
    omega
  · intro i
    have := h.spent i
    have := h'.spent i
    have := hc i
    omega

end Move

end Transfer

end

end SpectralFactors
