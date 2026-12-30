module

public import LatinPlexes.Upper.Conclusion
public import LatinPlexes.Data

@[expose] public section

/-! Assembly of the uniform conclusions from four intermediate estimates. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Assembly

variable {n r k : ℕ}

theorem volume_pos (hn : 0 < n) (hr : 0 < r) (hk : k ≤ r*n) :
    0 < volume n r k := by
  have hd := Nat.descFactorial_pos.mpr hk
  have hf := Nat.factorial_pos k
  unfold volume NearTransversals.latinFactor NearTransversals.falling
  positivity

theorem scale_eq (n r k : ℕ) : scale n r k =
    volume n r k / (r.factorial : ℝ)^(3*n) * correction r := by
  unfold volume NearTransversals.latinFactor NearTransversals.falling scale
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem compare {ε a V F b c s : ℝ} (he : 0 < ε) (hv : 0 < V)
    (hf : 0 < F) (hb : 1 ≤ b) (hc : 0 < c)
    (hs : |s / (b*V) - c| ≤ ε*c/2) (ha : |a*F-s| ≤ ε*c/2 * V) :
    |a - b * (V/F*c)| ≤ ε * (b * (V/F*c)) := by
  have hb' : 0 < b := by linarith
  have h : (a - b * (V/F*c)) * F = (a*F-s) + (s/(b*V)-c)*(b*V) := by
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hf
  conv_lhs => rhs; rw [← abs_of_pos hf]
  rw [← abs_mul,h]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_pos (mul_pos hb' hv)]
  refine (add_le_add ha (mul_le_mul_of_nonneg_right hs (mul_pos hb' hv).le)).trans ?_
  calc
    _ ≤ ε*c/2 * (b*V) + ε*c/2 * (b*V) := by
      gcongr
      exact le_mul_of_one_le_left hv.le hb
    _ = _ := by field_simp; ring

def Normalized (n r k : ℕ) (L : Square n) (ε b : ℝ) : Prop :=
  |(count L r k : ℝ) - b * scale n r k| ≤ ε * (b * scale n r k)

theorem reduce (t : Transfer) (u : Unweight) (hr : 1 ≤ r) (h : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n → ∀ L : Square n, IsLatin L →
      ∀ b : ℝ, 1 ≤ b → Test L r (r*n-h) b δ → Normalized n r (r*n-h) L ε b := by
  have hc := Upper.correction_pos r
  have hx : 0 < ε * correction r / 2 := by positivity
  obtain ⟨δ,hd,ht⟩ := t r hr _ hx
  obtain ⟨N,hu⟩ := u r hr h _ hx
  refine ⟨δ,hd,N,fun n hn hn' L hL b hb H => ?_⟩
  have hp : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos _
  unfold Normalized
  rw [scale_eq]
  exact compare he (volume_pos hn' hr (Nat.sub_le _ _)) (pow_pos hp _) hb hc
    (ht n hn' L hL _ (Nat.sub_le _ _) b hb H) (hu n hn L hL)

theorem partial_result (t : Transfer) (u : Unweight) (p : PartialInput) :
    PartialEstimate := by
  intro r hr h hh ε he
  obtain ⟨δ,hd,N,hN⟩ := reduce t u hr h he
  obtain ⟨M,hM⟩ := p r hr h hh δ hd
  let K := max h (max M N)
  have hk : h ≤ K := le_max_left _ _
  refine ⟨K,hh.trans hk,hk.trans (Nat.le_mul_of_pos_left K hr),fun n hn L hL => ?_⟩
  have hn' := (le_max_right h (max M N)).trans hn
  have ha := hN n ((le_max_right M N).trans hn') (hh.trans (hk.trans hn)) L hL 1 le_rfl
    (hM n ((le_max_left M N).trans hn') L)
  simpa only [Normalized,one_mul] using ha

theorem group_result (t : Transfer) (u : Unweight) (g : GroupInput) :
    GroupEstimate := by
  intro r hr hev ε he
  obtain ⟨δ,hd,N,hN⟩ := reduce t u hr 0 he
  obtain ⟨M,hM⟩ := g r hr hev δ hd
  refine ⟨max 1 (max M N),le_max_left _ _,fun n hn G _ e => ?_⟩
  have hn' := (le_max_right 1 (max M N)).trans hn
  have hn1 := (le_max_left 1 (max M N)).trans hn
  let : Fintype G := Fintype.ofEquiv _ e.symm
  have hq : (1:ℝ) ≤ Nat.card (Abelianization G) := by
    change (1:ℝ) ≤ Nat.card (Group.Abelianization G)
    exact_mod_cast (Nat.card_pos (α := Group.Abelianization G))
  have ha := hN n ((le_max_right M N).trans hn') hn1 (table e) (Upper.latin_table e) _ hq
    (hM n ((le_max_left M N).trans hn') G e)
  simpa only [Normalized,Nat.sub_zero,Upper.scale_full hn1 hr,full] using ha

theorem assemble (t : Transfer) (u : Unweight) (p : PartialInput) (g : GroupInput) :
    UniversalUpper ∧ AbelianSharp ∧ GroupEstimate ∧ PartialEstimate ∧ OneShort := by
  have a := partial_result t u p
  have b := group_result t u g
  have c := Upper.near_of_partial a
  exact ⟨Upper.upper c, Upper.sharp b, b, a, Upper.one_short c⟩

end Assembly

end

end LatinPlexes
