module

public import ProperPlex.Arithmetic.Labels
public import ProperPlex.LatinParity.Main

@[expose] public section

namespace ProperPlex
open Finset

noncomputable section

/-- Only the value on a sufficiently large constant family is used.
The error parameter is measured in turns. -/
def ArithmeticLaw {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : E → Finset V) (n q w K : ℕ) (ok : ℕ → Prop) : Prop :=
  ∀ (θ : V → ℝ) (δ : E → ℝ), Lifts A θ δ →
    ∀ b : V → ℝ, (∑ e, |δ e - cellSum A b e|) ≤ (K : ℝ) →
    ∀ (G : Finset E), 16*n*K < G.card →
    ∀ P : ℝ, (∀ f ∈ G, psi A q δ f = P) →
    ∀ k, ok k → Turns ((k : ℝ) * ∑ v, θ v) ((k : ℝ) / w * P)

theorem Turns.divides {w k : ℕ} {x P : ℝ} (hw : 0 < w) (h : Turns P (w * x))
    (hk : w ∣ k) : Turns ((k : ℝ) * x) ((k : ℝ) / w * P) := by
  obtain ⟨l,rfl⟩ := hk
  have hn : (w : ℝ) ≠ 0 := by positivity
  convert h.symm.mul_nat l using 1
  · push_cast
    ring
  · push_cast
    field_simp

theorem Turns.factor {w k : ℕ} {x P : ℝ} (h : Turns x (P / w)) :
    Turns ((k : ℝ)*x) ((k : ℝ) / w * P) := by
  convert h.mul_nat k using 1
  ring

variable {n K : ℕ} {L : Square n} {δ : Fin n × Fin n → ℝ}
  {θ : Fin 3 × Fin n → ℝ} {j : Fin n × Fin n → ℤ} {P : ℝ} {J : ℤ}

theorem Remainder.latin_even (h : Remainder (latin L) n n 2 n K δ P j J)
    (hL : IsLatin L) (hl : Lifts (latin L) θ δ) (ho : Odd n) (hK : 1 ≤ K)
    (hn : (10000*(8*K))^10 ≤ n) : Even J := by
  have hn' : 0 < n := by
    have := Nat.odd_iff.mp ho
    omega
  let _ : NeZero n := ⟨hn'.ne'⟩
  have hc := hL.phase_const hl P hn'
  have ha := h.adjusted (latin_triples L) hn' hl
  obtain ⟨ψ,hψ⟩ := latin_labels hn' _ hc ha
  have hs (i : Fin 3) (v : Fin n) : (∑ e, if label L i e = v then j e else 0) = J := by
    have hj := h.same (i,v)
    simpa only [starSum,star,sum_filter,mem_latin] using hj
  exact latin_odd_even (label L) hL.labels ψ J j hψ hs h.small (by omega) hn ho

theorem Remainder.latin_division (h : Remainder (latin L) n n 2 n K δ P j J)
    (hL : IsLatin L) (hl : Lifts (latin L) θ δ) (ho : Odd n)
    (hp : Turns P ((2 : ℝ) * ∑ v, θ v)) (hj : Even J) :
    Turns (∑ v, θ v) (P / 2) := by
  obtain ⟨r,hr⟩ := hp.symm
  obtain ⟨z,hz⟩ := hl.total hL.regular
  have hJ := h.order
  norm_num only [Nat.cast_ofNat] at hJ
  have he : (n : ℤ) * r = -2*z - J := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith [congrArg (fun t : ℝ => n * t) hr]
  have hr' : Even r := by
    obtain ⟨a,ha⟩ := ho
    obtain ⟨b,hb⟩ := hj
    refine ⟨-z - b - a*r, ?_⟩
    rw [ha,hb] at he
    push_cast at he
    linarith
  obtain ⟨r',hr'⟩ := hr'
  refine ⟨r', ?_⟩
  rw [hr',Int.cast_add] at hr
  linarith

theorem latin_arithmetic (hL : IsLatin L) (hK : 1 ≤ K) (hn : (10000*(8*K))^10 ≤ n) :
    ArithmeticLaw (latin L) n n 2 K (latinOK n) := by
  intro θ δ hl b hb G hg P hp k hk
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hg)
  have hc := hl.psi_turns hL.weightLaw f
  rw [hp f hf] at hc
  rcases hk with ho | he
  · have hc' := close_of_frequent hL.weightLaw (latin_triples L) hL.regular le_rfl le_rfl hb hg hp
    obtain ⟨j,J,hj⟩ := exists_remainder hL.weightLaw (latin_triples L) hL.regular
      le_rfl le_rfl hb hl hc hc' (0,f.1)
    have hpar := hj.latin_even hL hl ho hK hn
    have hd := hj.latin_division hL hl ho (by simpa using hc) hpar
    apply Turns.factor (w := 2)
    simpa using hd
  · exact Turns.divides (w := 2) (by decide) hc (even_iff_two_dvd.mp he)

end

end ProperPlex
