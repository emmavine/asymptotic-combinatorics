module

public import SteinerMaxima.Rigid.Covariance

@[expose] public section

/-! A small squared product defect forces small mean or small total variance. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling SteinerMatchings.Signs
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n} {q : Word d n → ℝ}
  {w : Column n} {μ : ℂ} {V : ℝ}

theorem numeric_variance {N M W K R : ℝ} (hn : 100 ≤ N) (hm : 0 ≤ M)
    (hv : 0 ≤ W) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (hd : 0 ≤ δ) (he : M*W ≤ (N-1)*(K+R)+2*W) (hp : (N-2)*K ≤ 4*W) (hu : R^2 ≤ W*δ) :
    M^2*W ≤ 200*W + 2*N^2*δ := by
  rcases hv.eq_or_lt with h0|hw
  · subst W
    simp only [mul_zero,zero_add]
    positivity
  have hh : M*W ≤ 10*W + N*R := by linarith only [he,hp,hk,hr,mul_le_mul_of_nonneg_right hn hk]
  have hs := pow_le_pow_left₀ (mul_nonneg hm hw.le) hh 2
  apply le_of_mul_le_mul_left _ hw
  linarith only [hs,sq_nonneg (10*W-N*R),mul_le_mul_of_nonneg_left hu (sq_nonneg N)]

theorem variance_product (h : Rigid.Scale d n δ) (hq : DistinctLaw q) (c : Centered w μ V 2) :
    ‖∑ z, w z‖^2 * V ≤ 200*V + 2*(n:ℝ)^2*av q (fun x => ‖phaseProd w univ x-1‖^2) := by
  have hd := h.lo
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let s := (univ.erase a).erase b
  have ha : a ∉ s := by simp [s]
  have hb : b ∉ s := by simp [s]
  have hs : insert a (insert b s) = univ := by
    unfold s
    rw [insert_erase (by simp [Ne.symm hab] : b ∈ univ.erase a),insert_erase (mem_univ a)]
  have hc : s.card+1+1 = d := by
    have hh := congrArg Finset.card hs
    rwa [card_insert_of_notMem (by simp [hab,ha]),card_insert_of_notMem hb,card_univ,
      Fintype.card_fin] at hh
  have hc' : (s.card:ℝ) ≤ 2 := by exact_mod_cast (show s.card ≤ 2 by have := h.hi; omega)
  let A := cav q (fun x => fluct w μ (x a)*phaseProd w s x)
  let B := cav q (fun x => fluct w μ (x a)*(conj (w (x a))*conj (w (x b))))
  refine numeric_variance (K := ‖A‖) (R := ‖B-A‖) (by linarith [h.big])
    (norm_nonneg _) c.nonneg (norm_nonneg _) (norm_nonneg _)
    (av_nonneg hq (fun _ => sq_nonneg _)) ?_ ?_ (shift_error h hq c a b s ha hb hab hs)
  · refine (pair_eval h hq c a b hab).trans ?_
    have hl : ‖B‖ ≤ ‖A‖ + ‖B-A‖ := by
      rw [add_comm]
      exact norm_le_norm_sub_add B A
    exact add_le_add (mul_le_mul_of_nonneg_left hl (by linarith [h.big])) le_rfl
  · have hh := shift_prod h hq c s a ha (by omega)
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hc' _) (norm_nonneg A)).trans
      (hh.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [Nat.cast_nonneg (α := ℝ) s.card]) c.nonneg))

theorem numeric_split {N M W T : ℝ} (hn : 100000000 ≤ N) (hm : 0 ≤ M)
    (hv : 0 ≤ W) (hv' : W ≤ 1) (he : M^2*W ≤ 200*W + 2*N^2*T)
    (hc : M^2 = N^2*(1-W)) (hp : 0 < δ) (hd : δ ≤ 1/100000000000000) (ht : N*T ≤ 100*δ) :
    M^2 ≤ N/10000 ∨ N*W ≤ 1600*δ := by
  have hn' : 0 < N := by linarith
  have hu := mul_le_mul_of_nonneg_left ht hn'.le
  by_cases hh : W ≥ 1/2
  · left
    linarith only [hn,he,hu,hv',mul_le_mul_of_nonneg_left hd hn'.le,
      mul_le_mul_of_nonneg_left hh (sq_nonneg M)]
  · right
    have hh' : N^2/2 ≤ M^2 := by
      linarith only [hc,mul_le_mul_of_nonneg_left (le_of_not_ge hh) (sq_nonneg N)]
    have hk : 800 ≤ N^2 := by nlinarith
    apply le_of_mul_le_mul_left _ hn'
    linarith only [he,hu,mul_le_mul_of_nonneg_right hh' hv,mul_le_mul_of_nonneg_right hk hv,
      mul_nonneg hn'.le hp.le]

theorem close_to_center (h : Rigid.Scale d n δ) (c : Centered w μ V 2)
    (hs : (n:ℝ)*V ≤ 1600*δ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∑ i, ‖w i-z‖^2 ≤ 10000*δ := by
  have hne : (univ : Finset (Fin n)).Nonempty :=
    card_pos.mp (by simpa using h.nat)
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le (f := fun z => ‖fluct w μ z‖^2)
      (g := fun _ => V) hne (by rw [c.sum_sq]; simp)
  refine ⟨w t,c.unit t,?_⟩
  calc
    _ ≤ ∑ z, (2*‖fluct w μ z‖^2 + 2*V) := by
      refine sum_le_sum fun z _ => ?_
      have hh := Signs.norm_sub_sq_le (w z) μ (w t)
      rw [norm_sub_rev μ (w t)] at hh
      unfold fluct at *
      linarith only [hh,ht]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,c.sum_sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith only [hs,h.pos]

theorem dichotomy : Dichotomy := by
  intro b m ε h F hF f g hf hg he
  let u := fun i => f i * conj (g i)
  have hu : UnitCol u := by intro i; simp [u,norm_mul,hf i,hg i]
  obtain ⟨r,W,hm,c⟩ := h.center hu
  have hs : ‖∑ z, u z‖^2 = (m:ℝ)^2 * (1-W) := by
    rw [← hm,norm_mul,mul_pow,c.eq]
    simp
  have hv := variance_product h (h.law hF) c
  rcases numeric_split h.big (norm_nonneg _) c.nonneg (by rw [c.eq]; nlinarith [sq_nonneg ‖r‖])
      hv hs h.pos h.small he with ha|ha
  · exact .inl ha
  right
  obtain ⟨z,hz,hclose⟩ := close_to_center h c ha
  refine ⟨z,hz,?_⟩
  have hid (i) : ‖f i-z*g i‖ = ‖u i-z‖ := by
    conv_lhs => rw [← mul_one ‖_ - _‖,← hg i,← Complex.norm_conj (g i),← norm_mul,
      sub_mul,mul_assoc z,unit_star (hg i),mul_one]
  simpa only [hid] using hclose

end

end SteinerMaxima.Rigid
