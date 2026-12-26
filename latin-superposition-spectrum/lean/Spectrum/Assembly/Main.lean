module

public import Spectrum.Main
public import Spectrum.Amplify.Main
public import Spectrum.AM.Main
public import Spectrum.Small.Sharp
public import Spectrum.Small.Odd
public import Spectrum.Repair.Main
public import Spectrum.Weak.Main

/-!
# The assembly: Theorem A from the amplification and the repair lemma
-/

@[expose] public section

namespace Spectrum

open Finset Equiv Real

theorem assembly (am : AsratianMirumian) : StepAssembly := by
  intro amp rep
  obtain ⟨n₀, A⟩ := amp
  obtain ⟨C, n₁, R⟩ := rep
  set C0 := max C 0 with hC0
  have C00 : 0 ≤ C0 := le_max_right _ _
  refine ⟨51 * C0 + 50, max (max n₀ n₁) 250000, fun n hn J hJ m cov r r8 rr => ?_⟩
  have h0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h1 : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have big : 250000 ≤ n := le_trans (le_max_right _ _) hn
  have n0 : 0 < n := by omega
  have nR : (250000 : ℝ) ≤ n := by exact_mod_cast big
  have nn : (0 : ℝ) < n := by linarith
  obtain ⟨F, S0⟩ := exists_square hJ
  obtain ⟨S, Ssmall, -, range⟩ := A n h0 J F S0
  obtain ⟨e, rfl⟩ : ∃ e, r = n + e := ⟨r - n, by omega⟩
  have e8 : 8 ≤ e := by omega
  refine value_of_realises S0 n0 (T := ?T) (e := e) ?_
  case T => exact if e ≤ 4 * n then S else S ∪ Sᶜ
  by_cases small : e ≤ 4 * n
  · rw [if_pos small]; exact range e e8 small
  rw [if_neg small]
  set T := Sᶜ with hT
  set d := T.card with hd
  have dS : d + S.card = n := by
    have h : S.card + d = Fintype.card (Fin n) := card_add_card_compl S
    rw [Fintype.card_fin] at h
    omega
  have lg : 1 ≤ log n := by
    rw [le_log_iff_exp_le nn]
    have := exp_one_lt_d9
    linarith
  set s := √(n * log n) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have sn : √(n : ℝ) ≤ s := by
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left lg nn.le
    linarith
  have S50 : (S.card : ℝ) ≤ 50 * s := Ssmall.trans (by linarith)
  have d9 : 9 * n ≤ 10 * d := by
    have q : (500 : ℝ) ≤ √(n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith
    have q2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt nn.le
    have h : (10 : ℝ) * S.card ≤ n := by
      have := mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg (n : ℝ))
      linarith
    have h' : 10 * S.card ≤ n := by exact_mod_cast h
    omega
  have dn : d ≤ n := by omega
  set ie : {c // c ∈ T} ≃ Fin d := T.equivFin with hie
  set H : Fin d → Perm (Fin n) := fun i => F (ie.symm i).1 with hH
  have Hsym : ∀ i x, J x (H i x) = (ie.symm i).1 := fun i x => S0.cell _ x
  have Hinj : ∀ x, Function.Injective fun i => H i x := by
    intro x i i' h
    have h1 := Hsym i x
    have h2 := Hsym i' x
    change H i x = H i' x at h
    rw [h] at h1
    exact ie.symm.injective (Subtype.ext (h1.symm.trans h2))
  obtain ⟨col, hc⟩ := cov
  have total : n + m = d + (m + S.card) := by omega
  set col' : Fin n → Fin n → Fin (d + (m + S.card)) := fun x y => finCongr total (col (x, y)) with hcol'
  have distinct : ∀ x y x' y', col' x y = col' x' y' → (x, y) ≠ (x', y') → x ≠ x' ∧ y ≠ y' ∧ J x y ≠ J x' y' :=
    fun x y x' y' e ne => hc (x, y) (x', y') ne ((finCongr total).injective e)
  obtain ⟨H', ms, σ, σinj, count⟩ := R n h1 d (m + S.card) d9 dn H Hinj col' (by
    intro c c' x x' e h
    by_cases q : (x, H c x) = (x', H c' x')
    · exact Prod.mk.inj q
    obtain ⟨a, b, -⟩ := distinct _ _ _ _ e q
    rcases h with h | h
    · exact absurd h a
    · exact absurd h b)
  set G : Fin n → Perm (Fin n) := fun c => if h : c ∈ T then H' (ie ⟨c, h⟩) else F c with hG
  have Gin : ∀ i, G (ie.symm i).1 = H' i := by
    intro i
    simp only [hG, dif_pos (ie.symm i).2, Subtype.coe_eta, Equiv.apply_symm_apply]
  have Gout : ∀ c ∉ T, G c = F c := fun c h => by simp only [hG, dif_neg h]
  -- sums over the names of `T` are sums over `Fin d`
  have sumT : ∀ f : Fin n → ℕ, ∑ c ∈ T, f c = ∑ i : Fin d, f (ie.symm i).1 := by
    intro f
    rw [← sum_coe_sort T f]
    exact (Equiv.sum_comp ie.symm fun c : {c // c ∈ T} => f c.1).symm
  have gm : ∀ x y, mult G x y = mult F x y := by
    intro x y
    unfold mult
    rw [card_filter, card_filter, ← sum_add_sum_compl T, ← sum_add_sum_compl T (fun c => if F c x = y then 1 else 0)]
    congr 1
    · rw [sumT, sumT]
      simp only [Gin]
      have h := ms x y
      unfold mult at h
      rw [card_filter, card_filter] at h
      exact h
    · exact sum_congr rfl fun c hc => by rw [Gout c (mem_compl.1 hc)]
  set E := exc J G with hE
  have real_ : Realises J F T E := ⟨G, Gout, gm, rfl⟩
  have cnt : (univ.filter fun p : Fin d × Fin n => col' p.2 (H' p.1 p.2) = σ p.1).card ≤ E + d := by
    have each : ∀ i, (univ.filter fun x => col' x (H' i x) = σ i).card ≤ nsym J (H' i) := by
      intro i
      unfold nsym
      refine card_le_card_of_injOn (fun x => J x (H' i x)) (fun x _ => mem_coe.2 (mem_image_of_mem _ (mem_univ x)))
        fun x hx x' hx' h => ?_
      by_contra ne
      have a := (mem_filter.1 (mem_coe.1 hx)).2
      have b := (mem_filter.1 (mem_coe.1 hx')).2
      exact (distinct _ _ _ _ (a.trans b.symm) fun q => ne (Prod.mk.inj q).1).2.2 h
    have split : (univ.filter fun p : Fin d × Fin n => col' p.2 (H' p.1 p.2) = σ p.1).card =
        ∑ i, (univ.filter fun x => col' x (H' i x) = σ i).card := by
      rw [card_filter, Fintype.sum_prod_type]
      simp only [card_filter]
    rw [split]
    refine (sum_le_sum fun i _ => (each i).trans (show nsym J (H' i) ≤ (nsym J (H' i) - 1) + 1 by omega)).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    refine Nat.add_le_add_right ?_ _
    have h : ∑ i : Fin d, (nsym J (H' i) - 1) = ∑ c ∈ T, (nsym J (G c) - 1) := by
      rw [sumT]
      simp only [Gin]
    rw [h]
    exact sum_le_sum_of_subset (subset_univ _)
  -- the excess is large enough
  have enough : e ≤ 4 * n + E := by
    have cntR : (d : ℝ) * n - C * n * ((m + S.card : ℕ) + s) ≤ E + d :=
      count.trans (by exact_mod_cast cnt)
    have bR : ((m + S.card : ℕ) : ℝ) + s ≤ m + 51 * s := by
      push_cast; linarith
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ ((m + S.card : ℕ) : ℝ) + s := add_nonneg (Nat.cast_nonneg _) s0
    have c1 : C * n * ((m + S.card : ℕ) + s) ≤ C0 * n * (m + 51 * s) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) nn.le) bR b0 (mul_nonneg C00 nn.le)
    have dR : (d : ℝ) + S.card = n := by exact_mod_cast dS
    have dd : (n : ℝ) * n - 50 * (n * s) ≤ d * n := by
      have h := mul_le_mul_of_nonneg_right (show (n : ℝ) - 50 * s ≤ d by linarith) nn.le
      linarith
    have dn' : (d : ℝ) ≤ n := by exact_mod_cast dn
    have rr' : (n : ℝ) + e ≤ (n : ℝ) ^ 2 - (51 * C0 + 50) * n * (m + s) := by exact_mod_cast rr
    have extra : 0 ≤ C0 * n * (50 * m) + 50 * (n * m) :=
      add_nonneg (mul_nonneg (mul_nonneg C00 nn.le) (by linarith)) (by positivity)
    have key : (e : ℝ) ≤ 4 * n + E := by
      have e1 : (51 * C0 + 50) * n * (m + s) =
          C0 * n * (m + 51 * s) + (C0 * n * (50 * m) + 50 * (n * m)) + 50 * (n * s) := by ring
      have e2 : (n : ℝ) ^ 2 = n * n := by ring
      linarith
    exact_mod_cast key
  have dis : Disjoint S T := disjoint_compl_right
  exact interval S0 n0 am dis (u := 8) (v := 4 * n) range (by rw [← hd]; omega) (by omega) real_ e e8
    (by omega)

theorem results : Results where
  sharp := sharp
  small := smallExcess
  am := AM.asratianMirumian
  amplify := stepAmplify
  repair := repair
  few := fewTransversals
  assembly := assembly AM.asratianMirumian

end Spectrum
