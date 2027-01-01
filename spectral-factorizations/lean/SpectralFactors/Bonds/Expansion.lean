module

public import SpectralFactors.Bonds.Sides
public import SpectralFactors.Rare.Tail
public import SpectralFactors.Budget.Guard

@[expose] public section

/-! Preserving every edge boundary by sampling in blocks of size two. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Bonds

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G : Edges V} {U T S : Finset V} {d j : ℕ}
variable {R : Sample P (Finset V)}

open Budget

lemma support (hd : 1 ≤ d) {m k : ℕ} (hm : m ≤ d*k) :
    2*Budget.rate d*m ≤ time d*k := by
  have hn := rate_pos d
  have hc : (d:ℝ) ≤ base d ^ 2 :=
    (le_base d).trans (le_self_pow₀ (base_one d) (by decide))
  calc
    _ ≤ 2*Budget.rate d*(d*k) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
    _ ≤ 2*Budget.rate d*(base d^2*k) := by gcongr
    _ ≤ time d*k := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((pay hd).trans (time_ge hd)) (Nat.cast_nonneg _)

lemma local_cut {a p : ℝ} (hd1 : 1 ≤ d) (hd : ∀ x, deg G x ≤ d)
    (hb : ∀ i, (R.bag G i).card ≤ 2) (hp : 0 < p) (hlo : ∀ e ∈ G, p ≤ R.density e)
    (hx : Expands G U a) (ht : 96*time d ≤ p*a)
    (hs : S ⊆ U) (hne : S.Nonempty) (hmin : S.card ≤ (U \ S).card) :
    Cert P (Budget.rate d)
      (fun i => if i ∈ R.uses (cut G S) then exp (-(time d*S.card)) else 0)
      (fun ω => p*a/2 * S.card ≤ (cut (R.sel G ω) S).card) := by
  have he := hx S hs
  rw [min_eq_left hmin] at he
  have hm : p*a*S.card ≤ R.mass (cut G S) := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left he hp.le).trans ?_
    unfold Sample.mass
    convert sum_le_sum (s:=cut G S) (fun e he => hlo e (cut_sub G S he)) using 1
    simp [mul_comm]
  have h1 : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr hne
  have hf : 1 ≤ time d * S.card := by nlinarith [time_ge hd1]
  have hr := support hd1 (cut_size (R:=R) hd S)
  have hc : 24*(time d * S.card) ≤ (1/2)*(R.mass (cut G S)/2) := by
    linarith only [hm,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  apply (Rare.certified R (cut G S) (fun i =>
    (card_le_card (R.bag_mono (cut_sub _ _) i)).trans (hb i))
    (by norm_num) (by norm_num) hf (by linarith) hc hr).imp
  intro ω h
  rw [cut_sel]
  linarith only [hm,(abs_le.mp h).1]

theorem expansion {a p : ℝ} (hd1 : 1 ≤ d) (hg : Simple G) (hu : Carried G U)
    (hd : ∀ x, deg G x ≤ d) (hb : ∀ i, (R.bag G i).card ≤ 2)
    (hp : 0 < p) (hlo : ∀ e ∈ G, p ≤ R.density e)
    (hx : Expands G U a) (ht : 96*time d ≤ p*a) :
    Guard P d 1 (fun ω => Expands (R.sel G ω) U (p*a/2)) := by
  let g (S : Finset V) (ω : P.Outcome) := p*a/2 * S.card ≤ (cut (R.sel G ω) S).card
  have hc (j) (hj : j ∈ Ico 1 (U.card + 1)) (i) :
      (((sides G U j).filter (fun S => i ∈ R.uses (cut G S))).card : ℝ) ≤
        (base d^10)^j := by
    unfold base
    exact_mod_cast cut_count (U:=U) hg hd hd1 hb (mem_Ico.mp hj).1 i
  have hl (j) (_hj : j ∈ Ico 1 (U.card+1)) (S) (hs : S ∈ sides G U j) :
      Cert P (Budget.rate d)
        (fun i => if i ∈ R.uses (cut G S) then exp (-(time d * j)) else 0) (g S) := by
    obtain ⟨hsub,rfl,hm,hj'⟩ := mem_sides.mp hs
    exact local_cut hd1 hd hb hp hlo hx ht hsub hj'.1 hm
  have hz := base_pos d
  simp only [Guard,one_mul]
  apply (Cert.ranked (U.card+1) (sides G U) (fun S => R.uses (cut G S)) g
    (by positivity) (by linarith only [cost hd1,fee_le_one d]) (cost hd1) hc hl).imp
  intro ω hω
  by_contra hf
  obtain ⟨S,hs,hm,hl,hj,_⟩ := Trees.witness (hg.sub (R.sel_sub G ω))
    (hu.sub (R.sel_sub G ω)) hf
  exact hl.not_ge (hω S.card
    (mem_Ico.mpr ⟨card_pos.mpr hj.1, Nat.lt_succ.mpr (card_le_card hs)⟩) S
    (mem_sides.mpr ⟨hs,rfl,hm,hj.mono (nbr_mono (R.sel_sub G ω))⟩))

end Bonds

end

end SpectralFactors
