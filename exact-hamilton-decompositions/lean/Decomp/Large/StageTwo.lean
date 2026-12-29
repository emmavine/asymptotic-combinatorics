module

public import Decomp.Large.StageOne

@[expose] public section

/-!
# The reservoir, second stage

A perfect matching if the remaining degree is odd, and a graph of polynomial degree close to the host.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Sector Decomp.Thin Decomp.Extract Decomp.Commutator

set_option maxHeartbeats 1600000 in
/-- **Second stage**: a perfect matching `M` if the remaining degree is odd (`e = 1`), and a graph `S₀` of degree `2 t₀` close to the host. -/
theorem stage_two {V : Type} [Fintype V] [DecidableEq V] {κ θ c d w kk : ℕ} {y γ : ℝ} {G K₁ : SimpleGraph V} {I J : Finset V}
    (H : Sz κ θ c d w y γ) (hN : (Fintype.card V : ℝ) ≤ Real.exp w) (hS : Shape G I J) (hr : IsRegular G d) (gapG : HasBlockGap (walkMatrix G d) I J γ)
    (k1 : K₁ ≤ G) (k2 : IsRegular K₁ kk) (kk2 : (kk : ℝ) ≤ 2 * (κ + 1) * c) :
    ∃ (M S₀ : SimpleGraph V) (e t₀ h₂ : ℕ), M ≤ G \ K₁ ∧ IsRegular M e ∧ e ≤ 1 ∧ S₀ ≤ G \ (K₁ ⊔ M) ∧ IsRegular S₀ (2 * t₀) ∧ c ≤ t₀ ∧ t₀ < 2 * c ∧ t₀ ≤ h₂ ∧
      kk + e ≤ d ∧ d - (kk + e) = 2 * h₂ ∧ IsNear G d S₀ (2 * t₀) (γ * y ^ 2 / 5) := by
  set x : ℝ := (w : ℝ) with hx
  have x0 := H.x0
  have y0 := H.y0
  have xy := H.xy
  have y1 := H.y1
  have γ0 := H.γ0
  have γ1 := H.γ1
  have γ2 := H.γ2
  have F1 := H.F1
  have F1' := H.F1'
  have dF := H.dF
  have dF' := H.dF'
  have dF'' := H.dF''
  have c0 := H.c0
  have d0 := H.d0
  have cr0 := H.cr0
  have dr0 := H.dr0
  have c1 := H.c1
  have cd1 := H.cd1
  have xc := H.xc
  have yp := H.yp
  have ypos := H.ypos
  have κy1 := H.κy1
  have κ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have w1 : 1 ≤ w := by
    have : (1 : ℝ) ≤ w := by linarith [H.xκ]
    exact_mod_cast this
  have dγ0 : 0 < d * γ := by positivity
  have small := fun (m : ℕ) (hm : (m : ℝ) ≤ (2 * κ + 8) * c) => H.small hm
  have κc : 0 ≤ κ * (c : ℝ) := by positivity
  obtain ⟨sk2, sk3, sk4⟩ := small kk (by linarith)
  -- the perfect matching
  set G₁ := G \ K₁ with hG₁
  have G₁r : IsRegular G₁ (d - kk) := sdiff_regular k1 hr k2
  have d₁ : ((d - kk : ℕ) : ℝ) = d - kk := Nat.cast_sub sk3.le
  obtain ⟨M, e, hM, Mr, ee, hpar⟩ : ∃ (M : SimpleGraph V) (e : ℕ), M ≤ G₁ ∧ IsRegular M e ∧ e ≤ 1 ∧ Even (d - kk - e) := by
    rcases Nat.even_or_odd (d - kk) with h | h
    · exact ⟨⊥, 0, bot_le, fun v => by
        have : (⊥ : SimpleGraph V).neighborSet v = ∅ := by ext; simp
        rw [this, Set.ncard_empty], by norm_num, by simpa using h⟩
    · have hd1 : 0 < d - kk := h.pos
      have g1 : HasBlockGap (walkMatrix G₁ (d - kk)) I J (γ / 2) :=
        Graphs.blockGap_mono (near_gap (near_remove k1 hr k2 sk3) hS hr d0 (hS.mono sdiff_le) G₁r hd1 gapG) (by
          have : γ * y ^ 2 / 10 ≤ γ / 2 := by have := mul_le_mul_of_nonneg_left (yp 2 (by norm_num)) γ0.le
                                              linarith
          linarith)
      obtain ⟨M, m1, m2⟩ := perfect_matching G₁r h fun C h1 h2 => by
        refine le_trans ?_ (bd_gap (hS.mono sdiff_le) hd1 (by positivity) g1 C)
        have h3 : ((d - kk : ℕ) : ℝ) ≤ min (#C : ℝ) #Cᶜ := le_min (by exact_mod_cast h1.le) (by exact_mod_cast h2.le)
        have h4 : (2 : ℝ) ≤ (d - kk : ℕ) * (γ / 2) := by
          rw [d₁]
          have h5 : d * γ * (9 / 10) ≤ (d - kk) * γ := by nlinarith
          have h6 : (1 : ℝ) ≤ d * γ * (1 / 10000) := c1.trans (dF'.trans (mul_le_mul_of_nonneg_left (yp 30 (by norm_num)) dγ0.le))
          linarith
        have h7 : (0 : ℝ) ≤ (d - kk : ℕ) := Nat.cast_nonneg _
        have h8 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (d - kk : ℕ) * (γ / 2) / 2)
        nlinarith
      exact ⟨M, 1, m1, m2, le_rfl, Nat.Odd.sub_odd h odd_one⟩
  have er1 : (e : ℝ) ≤ 1 := by exact_mod_cast ee
  -- the rest and its splitting
  have dKM : ∀ v z, K₁.Adj v z → ¬ M.Adj v z := fun v z h h' => (hM h').2 h
  have KM : K₁ ⊔ M ≤ G := sup_le k1 (hM.trans sdiff_le)
  have KMr := sup_regular dKM k2 Mr
  obtain ⟨sm2, sm3, sm4⟩ := small (kk + e) (by push_cast; linarith)
  set G₂ := G \ (K₁ ⊔ M) with hG₂
  have G₂r : IsRegular G₂ (d - (kk + e)) := sdiff_regular KM hr KMr
  obtain ⟨h₂, hh₂⟩ : ∃ h₂, d - (kk + e) = 2 * h₂ := by
    obtain ⟨m, hm⟩ := hpar; exact ⟨m, by omega⟩
  have near2 : IsNear G d G₂ (2 * h₂) (γ * y ^ 2 / 10) := fun f => by
    have := near_remove KM hr KMr sm3 f
    rw [hh₂] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    rw [← hh₂]; exact sm4
  have h₂r : (d : ℝ) * (9 / 10) ≤ 2 * h₂ := by
    have : ((d - (kk + e) : ℕ) : ℝ) = 2 * h₂ := by rw [hh₂]; push_cast; ring
    rw [Nat.cast_sub sm3.le] at this; linarith
  rw [hh₂] at G₂r
  have ch₂ : c ≤ h₂ := by have : (c : ℝ) ≤ h₂ := by linarith
                          exact_mod_cast this
  obtain ⟨ι, _, _, S, t, s1, s2, s3, s4⟩ := splitting G₂r w1 hN c0 ch₂
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at s3; omega
  obtain ⟨t1, t2, t3, t4⟩ := s4 i₀
  set S₀ := S i₀ with hS₀
  set t₀ := t i₀ with ht₀
  have S₀G₂ : S₀ ≤ G₂ := fun v z h => by rw [← s2]; exact ⟨i₀, mem_univ _, h⟩
  have t1r : (c : ℝ) ≤ t₀ := by exact_mod_cast t2
  have t2r : (t₀ : ℝ) ≤ 2 * c := by exact_mod_cast t3.le
  have sqwc : 70 * √(x / c) ≤ γ * y ^ 2 / 10 := by
    have h1 : √(x / c) ≤ γ * y ^ 9 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_le_iff₀ cr0]
      calc x ≤ c * γ ^ 2 * y ^ 19 := H.xc'
        _ ≤ c * γ ^ 2 * y ^ 18 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one y0.le (by linarith) (by norm_num)) (by positivity)
        _ = _ := by ring
    have h3 : γ * y ^ 9 = γ * y ^ 2 * y ^ 7 := by ring
    have h4 : γ * y ^ 2 * y ^ 7 ≤ γ * y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left (yp 7 (by norm_num)) (by positivity)
    have h5 : 0 < γ * y ^ 2 := by positivity
    linarith
  have tle : t₀ ≤ h₂ := by rw [← s3]; exact single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (mem_univ i₀)
  refine ⟨M, S₀, e, t₀, h₂, hM, Mr, ee, S₀G₂, t1, t2, t3, tle, sm3.le, hh₂, fun f => (near2.trans t4 f).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))⟩
  linarith

end Decomp.Large
