module

public import RuskeySavage.Paths.Marks.DemandChange
public import RuskeySavage.Paths.Marks.Positions
public import RuskeySavage.Crossing.SmallChange

@[expose] public section

/-!
# The marking proposition, the other tests

* `window_family`: no window of `L₀` consecutive edges of `F` survives; `short_of_windows`: then every
  component keeps fewer than `L₀` edges;
* `recv_family`: the received quantities are small;
* `far_family`: after `j` steps of the walk they are polynomially small;
* `balance_family`: the balance on a region, a global test.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} {M F : Finset (Sym2 (V n))} {o : Option (Fin n)} {Y : Sym2 (V n) → ℝ}

/-! ## Long paths are cut -/

/-- A window survives. -/
def winBad (𝒲 : Finset (Finset (Sym2 (V n)))) (S : Finset (Sym2 (V n))) (ω : Sym2 (V n) → Bool) : Prop :=
  S ∈ 𝒲 ∧ ∀ g ∈ S, ω g = false

lemma window_family {C q : ℝ} {h0 : 0 ≤ q} {h1 : q ≤ 1} {𝒲 : Finset (Finset (Sym2 (V n)))} {L : ℕ}
    (hW : ∀ S ∈ 𝒲, S.card = L) (hmult : ∀ g, ∀ T ⊆ 𝒲, (∀ S ∈ T, g ∈ S) → T.card ≤ L)
    (hL : (L : ℝ) ≤ (n : ℝ) ^ C) (hq : Real.log n ^ 2 ≤ q * L) :
    TestFamily C n (coin n q h0 h1) (winBad 𝒲) := by
  classical
  have hL0 : (0 : ℝ) ≤ (n : ℝ) ^ C := (Nat.cast_nonneg L).trans hL
  refine local_family _ (fun S => if S ∈ 𝒲 then S else ∅) (fun S ω η he => ?_) (fun S => ?_)
    (fun S => ?_) fun g T hT => ?_
  · by_cases hS : S ∈ 𝒲
    · rw [if_pos hS] at he
      unfold winBad
      refine propext (and_congr_right fun _ => forall₂_congr fun g hg => ?_)
      rw [he g (mem_coe.2 hg)]
    · unfold winBad; simp only [hS, false_and]
  · split_ifs with hS
    · rw [hW S hS]; exact hL
    · simpa using hL0
  · by_cases hS : S ∈ 𝒲
    · have h2 := prob_all h0 h1 S false
      have h3 : (coin n q h0 h1).prob (winBad 𝒲 S) = (1 - q) ^ L := by
        rw [← hW S hS]
        simp only [Bool.false_eq_true, if_false] at h2
        rw [← h2]
        congr 1
        funext ω
        unfold winBad; simp only [hS, true_and]
      rw [h3]
      calc (1 - q) ^ L ≤ Real.exp (-q) ^ L :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) L
        _ = Real.exp (-(q * L)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    · have h3 : (coin n q h0 h1).prob (winBad 𝒲 S) = 0 := by
        rw [FinProd.prob_eq_expect]
        have : ∀ ω : (coin n q h0 h1).Outcome, (if winBad 𝒲 S ω then (1 : ℝ) else 0) = 0 := fun ω =>
          if_neg fun h => hS h.1
        rw [FinProd.expect_congr _ this, FinProd.expect_const]
      rw [h3]; positivity
  · refine le_trans ?_ hL
    exact_mod_cast hmult g T (fun S hS => by
      by_contra h2; have := hT S hS; rw [if_neg h2] at this; simp at this) fun S hS => by
      have := hT S hS
      split_ifs at this
      · exact this
      · simp at this

open Classical in
/-- If no window survives, the components keep fewer than `L` edges. -/
lemma short_of_windows {L : ℕ} {𝒲 : Finset (Finset (Sym2 (V n)))} (hF : F ⊆ freeE M)
    (hW1 : ∀ S ∈ 𝒲, S ⊆ F)
    (hW2 : ∀ H' ⊆ M ∪ F, ∀ u, L ≤ ((F ∩ H').filter fun g => InComp H' u g).card → ∃ S ∈ 𝒲, S ⊆ H')
    {ω : Sym2 (V n) → Bool} (h : ∀ S, ¬ winBad 𝒲 S ω) (u : V n) :
    ((kept F ω).filter fun g => InComp (M ∪ kept F ω) u g).card < L := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S, hS, hSH⟩ := hW2 (M ∪ kept F ω) (union_subset_union_right (kept_subset F ω)) u
    (hcon.trans (card_le_card fun g hg => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hg
      exact mem_filter.2 ⟨mem_inter.2 ⟨kept_subset F ω h1, mem_union_right _ h1⟩, h2⟩))
  refine h S ⟨hS, fun g hg => ?_⟩
  rcases mem_union.1 (hSH hg) with h1 | h1
  · exact absurd h1 (mem_freeE.1 (hF (hW1 S hS hg))).2
  · exact (mem_kept.1 h1).2

/-! ## Received quantities -/

/-- Hypotheses on the numbers used by the tests, with `C` the exponent of the families. -/
structure RecvNum (a B C ε t : ℝ) (j n : ℕ) : Prop where
  large : 8 ≤ n
  wlo : 0 ≤ 1 - epsCut n
  whi : 1 - epsCut n ≤ 1
  pi0 : 0 ≤ piP n
  pi1 : piP n < 1
  pi : piP n * (4 / ε) ≤ 1
  t0 : 0 < t
  t1 : t ≤ 1
  expo : 2 * Real.exp (-(t ^ 2 / (4 * (4 * (n : ℝ) ^ (-a))))) ≤ Real.exp (-(Real.log n) ^ 2)
  half : 2 * (n : ℝ) ^ (-a) ≤ 1 / 2
  epsn : 8 / ε ≤ (n : ℝ) ^ (2 : ℝ)
  steps : (8 * j * 4 : ℝ) ^ ((j : ℝ) / 2) ≤ n
  pow : ((2 * (n + 1) ^ (j + 1) * 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ C

section Recv

variable {a B C ε t : ℝ} {j : ℕ} (h : RecvData a ε M F o Y) (hN : RecvNum a B C ε t j n)

include h hN

lemma recv_family :
    TestFamily C n (coin n (piP n) hN.pi0 hN.pi1.le) fun (v : V n) ω =>
      t * wdeg Y v < |recv o M F Y (chg F (kept F ω)) v| := by
  classical
  have hle : ((2 * (n + 1) ^ 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ C := by
    refine le_trans ?_ hN.pow
    have : (n + 1) ^ 1 ≤ (n + 1) ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast (by omega : 2 * (n + 1) ^ 1 ≤ 2 * (n + 1) ^ (j + 1) * 2)
  refine local_family _ (fun v => locE F v 1) (fun v ω η he => ?_) (fun v => ?_) (fun v => ?_)
    fun g T hT => ?_
  · rw [h.recv_congr fun g hg => he g (mem_coe.2 hg)]
  · refine le_trans ?_ hle
    exact_mod_cast card_locE_le h.degF v 1
  · exact (h.recv_prob hN.wlo hN.whi hN.pi0 hN.pi1 hN.pi (by have := hN.large; omega) hN.t0 hN.t1 v).trans
      hN.expo
  · refine le_trans ?_ hle
    have := mult_of_center (fun v => locE F v 1) id 1 1 (fun v g hg => (mem_locE.1 hg).2)
      (fun x => card_le_one.2 fun y hy z hz => by
        rw [show y = x from (mem_filter.1 hy).2, show z = x from (mem_filter.1 hz).2]) g T hT
    exact_mod_cast (by omega : T.card ≤ 2 * (n + 1) ^ 1)

/-- **Second test**: after `j` steps. -/
lemma far_family (ha : 0 < a) (hB : 0 < B)
    (hj : j = ⌊2 * ((5 * 2 + 2 * B + 5) + 1) / a⌋₊ + 1)
    (hc : ∀ (ω : Sym2 (V n) → Bool) (u : V n), |chg F (kept F ω) u| ≤ 2) :
    TestFamily C n (coin n (piP n) hN.pi0 hN.pi1.le) fun (t : Bool × V n) ω =>
      (n : ℝ) ^ (-B) < |iterP (walkOf (inner o Y t.1)) j
        (normDef o Y (fun v => -recv o M F Y (chg F (kept F ω)) v) t.1) t.2| := by
  classical
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hN.large
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hY := h.weight
  set P := coin n (piP n) hN.pi0 hN.pi1.le with hP
  -- normalized received quantities
  set ξ : Bool → V n → P.Outcome → ℝ := fun b v ω =>
    normDef o Y (fun v => -recv o M F Y (chg F (kept F ω)) v) b v with hξ
  have hξcongr : ∀ b v ω η, (∀ g ∈ locE F v 1, ω g = η g) → ξ b v ω = ξ b v η := fun b v ω η he => by
    simp only [hξ, normDef]; rw [h.recv_congr he]
  set K : Bool → V n → V n → ℝ := fun b y w =>
    iterP (walkOf (inner o Y b)) j (fun v => if v = w then 1 else 0) y with hK
  have hXw : ∀ b, IsWeight (freeE M) (inner o Y b) := fun b => inner_weight hY b
  have hP0 := fun b => walkOf_nonneg (hXw b)
  have hP1 := fun b => sum_walkOf_le (hXw b)
  have hKnn : ∀ b y w, 0 ≤ K b y w := fun b y w =>
    iterP_nonneg (hP0 b) (fun v => by split_ifs <;> norm_num) j y
  have hKsum : ∀ b y, ∑ w, |K b y w| ≤ 1 := fun b y => by
    have h1 : ∑ w, |K b y w| = iterP (walkOf (inner o Y b)) j (fun _ => 1) y := by
      rw [iterP_eq_sum]
      exact sum_congr rfl fun w _ => by rw [abs_of_nonneg (hKnn b y w), mul_one]
    rw [h1]
    exact (le_abs_self _).trans (abs_iterP_le (hP0 b) (hP1 b) zero_le_one (fun _ => by simp) j y)
  have hadj : ∀ b u v, walkOf (inner o Y b) u v ≠ 0 → (Q n).Adj u v := fun b u v huv =>
    freeE_adj ((hXw b).mem_of_ne fun h0 => huv (by unfold walkOf; rw [h0, zero_div]))
  have hKfar : ∀ b y w, K b y w ≠ 0 → hammingDist y w ≤ j := fun b y w hyw => by
    obtain ⟨p, hp⟩ := exists_walk_of_iterP (hadj b) w j y (by convert hyw)
    exact (hammingDist_le_length p).trans hp.le
  have hKle : ∀ b y w, K b y w ≤ (n : ℝ) ^ (-(5 * 2 + 2 * B + 5)) := fun b y w => by
    have := dispersion_explicit (n := n) (pos := fun v : V n => v) (P := walkOf (inner o Y b)) (c₀ := 4)
      ha (show 0 < 5 * 2 + 2 * B + 5 by linarith) (by norm_num) hj hN.steps (hP0 b) (hP1 b) (hadj b)
      (fun u x => by
        rw [filter_eq' univ x, if_pos (mem_univ x), sum_singleton]
        unfold walkOf
        by_cases h1 : regBit o u = b
        · have h2 : wdeg Y u / 2 ≤ wdeg (inner o Y b) u := by
            subst h1; exact inner_deg_low hY h.high h.quot hN.half u
          have h4 : 0 < wdeg (inner o Y b) u := by linarith [h.pos u]
          rw [div_le_iff₀ h4]
          calc inner o Y b s(u, x) ≤ 2 * (n : ℝ) ^ (-a) * wdeg Y u :=
                (inner_le hY b _).trans (quot_two hY h.high h.quot u x)
            _ = 4 * (n : ℝ) ^ (-a) * (wdeg Y u / 2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
        · rw [wdeg_inner_off hY h1, div_zero]; positivity) le_rfl y w
    convert this
  have hξb : ∀ b v ω, |ξ b v ω| ≤ (n : ℝ) ^ (2 : ℝ) := fun b v ω => by
    simp only [hξ, normDef]
    split_ifs with h1
    · have h2 : wdeg Y v / 2 ≤ wdeg (inner o Y b) v := by
        subst h1; exact inner_deg_low hY h.high h.quot hN.half v
      have h4 : 0 < wdeg (inner o Y b) v := by linarith [h.pos v]
      rw [abs_div, abs_mul, abs_sgn, one_mul, abs_neg, abs_of_pos h4, div_le_iff₀ h4]
      have h5 := h.recv_abs hc ω v
      have h6 : 0 ≤ 8 / ε := by have := h.eps_pos; positivity
      calc _ ≤ 4 / ε * wdeg Y v := h5
        _ = 8 / ε * (wdeg Y v / 2) := by ring
        _ ≤ 8 / ε * wdeg (inner o Y b) v := mul_le_mul_of_nonneg_left h2 h6
        _ ≤ _ := mul_le_mul_of_nonneg_right hN.epsn h4.le
    · rw [abs_zero]; positivity
  have hξE : ∀ b v, P.expect (ξ b v) = 0 := fun b v => by
    simp only [hξ, normDef]
    split_ifs with h1
    · have h2 : ∀ ω : P.Outcome, sgn v * -recv o M F Y (chg F (kept F ω)) v / wdeg (inner o Y b) v =
          (-(sgn v / wdeg (inner o Y b) v)) * recv o M F Y (chg F (kept F ω)) v := fun ω => by ring
      rw [FinProd.expect_congr _ h2, expect_smul, expect_recv hN.pi0 hN.pi1, mul_zero]
    · rw [FinProd.expect_const]
  have hsq : ((2 * (n + 1) ^ 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : 2 * (n + 1) ^ 1 ≤ n ^ 2 := by have := hN.large; nlinarith
    exact_mod_cast this
  refine local_family _ (fun t => locE F t.2 (j + 1)) (fun t ω η he => ?_) (fun t => ?_) (fun t => ?_)
    fun g T hT => ?_
  · have h1 : ∀ w, K t.1 t.2 w * ξ t.1 w ω = K t.1 t.2 w * ξ t.1 w η := fun w => by
      by_cases hw : K t.1 t.2 w = 0
      · rw [hw, zero_mul, zero_mul]
      · rw [hξcongr t.1 w ω η fun g hg => he g (mem_coe.2 (locE_mono (by
          have := hKfar _ _ _ hw; omega) hg))]
    have h2 : ∀ ω : P.Outcome, iterP (walkOf (inner o Y t.1)) j
        (normDef o Y (fun v => -recv o M F Y (chg F (kept F ω)) v) t.1) t.2 =
          ∑ w, K t.1 t.2 w * ξ t.1 w ω := fun ω => iterP_eq_sum _ _ _ _
    rw [h2, h2]
    simp only [h1]
  · refine le_trans ?_ hN.pow
    have := card_locE_le h.degF t.2 (j + 1)
    exact_mod_cast (by omega : (locE F t.2 (j + 1)).card ≤ 2 * (n + 1) ^ (j + 1) * 2)
  · have h1 := mean_explicit hN.large (C := 2) (p := B) (by norm_num) hB P (ξ t.1)
      (fun v => locE F v 1) (K t.1 t.2) (hξb t.1) (fun v ω η he => hξcongr t.1 v ω η fun g hg =>
        he g (mem_coe.2 hg)) (fun v => le_trans (by exact_mod_cast card_locE_le h.degF v 1) hsq)
      (fun g => by
        refine le_trans ?_ hsq
        have := mult_of_center (fun v => locE F v 1) id 1 1 (fun v g hg => (mem_locE.1 hg).2)
          (fun x => card_le_one.2 fun y hy z hz => by
            rw [show y = x from (mem_filter.1 hy).2, show z = x from (mem_filter.1 hz).2]) g
          (univ.filter fun v => g ∈ locE F v 1) fun v hv => (mem_filter.1 hv).2
        exact_mod_cast (by omega : (univ.filter fun v => g ∈ locE F v 1).card ≤ 2 * (n + 1) ^ 1))
      (by simp [hξE])
      ((hKsum _ _).trans (Real.one_le_rpow hn1 (by norm_num))) fun v => by
        rw [abs_of_nonneg (hKnn _ _ _)]
        refine (hKle _ _ _).trans_eq ?_
        congr 1; ring
    refine le_trans (le_of_eq ?_) (h1.trans (two_exp_le (by linarith)))
    congr 1
    funext ω
    rw [iterP_eq_sum]
  · refine le_trans ?_ hN.pow
    exact_mod_cast mult_of_center (fun t : Bool × V n => locE F t.2 (j + 1)) Prod.snd (j + 1) 2
      (fun t g hg => (mem_locE.1 hg).2) (fun x => by
        have : (univ.filter fun t : Bool × V n => t.2 = x) ⊆ {(false, x), (true, x)} := by
          rintro ⟨b, y⟩ ht
          have : y = x := (mem_filter.1 ht).2
          subst this; cases b <;> simp
        exact (card_le_card this).trans card_le_two) g T hT

end Recv

/-! ## Balance on a region -/

/-- The balance of the change on the region `false` is too large. -/
def balBad (F : Finset (Sym2 (V n))) (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (p : ℝ) (_ : Unit)
    (ω : Sym2 (V n) → Bool) : Prop :=
  ∃ s, o = some s ∧ freeDir M s * (n : ℝ) ^ (-p) < |∑ v ∈ region (some s) false, sgn v * chg F (kept F ω) v|

lemma balance_family {C p : ℝ} (hF : F ⊆ freeE M) (hc : InCase M o) (h0 : 0 ≤ piP n) (h1 : piP n < 1)
    (hwlo : 0 ≤ 1 - epsCut n) (hwhi : 1 - epsCut n ≤ 1) (hn1 : 1 ≤ n) (hC0 : 0 ≤ C)
    (hexp : ∀ x : ℝ, (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ x →
      2 * Real.exp (-(2 * (x * (n : ℝ) ^ (-p)) ^ 2 / x)) ≤ Real.exp (-x * (n : ℝ) ^ (-C))) :
    TestFamily C n (coin n (piP n) h0 h1.le) (balBad F M o p) := by
  classical
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hC1 : 1 ≤ (n : ℝ) ^ C := Real.one_le_rpow hn1' hC0
  set P := coin n (piP n) h0 h1.le with hP
  cases ho : o with
  | none =>
    have hf : ∀ u ω, ¬ balBad F M none p u ω := fun u ω ⟨s, hs, _⟩ => by simp at hs
    refine ⟨fun _ => ∅, fun _ => False, fun _ => 2 ^ (freeExp * (n : ℝ)), fun t ω η _ => ?_, fun t h => absurd h id,
      fun g => ?_, ?_, fun t _ => ⟨?_, ?_, ?_⟩⟩
    · exact propext (iff_of_false (hf _ _) (hf _ _))
    · simp; positivity
    · simp; exact hC1
    · exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith))
    · simp; positivity
    · have h3 : P.prob (balBad F M none p t) = 0 := by
        rw [FinProd.prob_eq_expect]
        have : ∀ ω : P.Outcome, (if balBad F M none p t ω then (1 : ℝ) else 0) = 0 := fun ω =>
          if_neg (hf _ _)
        rw [FinProd.expect_congr _ this, FinProd.expect_const]
      rw [h3]; positivity
  | some s =>
    rw [ho] at hc
    have hm : (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ freeDir M s := by
      exact hc.1
    have hm0 : (0 : ℝ) < freeDir M s := lt_of_lt_of_le (by positivity) hm
    set I := F.filter fun g => IsDir s g with hI
    have hIc : I.card ≤ freeDir M s := by
      unfold freeDir Wcount
      refine card_le_card fun g hg => ?_
      obtain ⟨h2, h3⟩ := mem_filter.1 hg
      exact mem_filter.2 ⟨mem_univ _, mem_freeE.1 (hF h2), h3⟩
    -- the balance as a sum over the edges
    set β : Sym2 (V n) → ℝ := fun g => ∑ v ∈ region (some s) false, if v ∈ g then sgn v else 0 with hβ
    have hβ0 : ∀ g ∈ F, ¬ IsDir s g → β g = 0 := fun g hg hd => by
      have h2 := hF hg
      induction g using Sym2.ind with
      | h x y =>
        obtain ⟨i, hi⟩ := adj_iff_flip.1 (freeE_adj h2)
        have hi' : y = fl i x := hi
        subst hi'
        have his : s ≠ i := fun h => hd (isDir_mk_iff.2 h)
        have hne : x ≠ fl i x := (RuskeySavage.flip_ne i x).symm
        have h3 : ∀ v : V n, (if v ∈ s(x, fl i x) then sgn v else 0) =
            (if v = x then sgn x else 0) + if v = fl i x then sgn (fl i x) else 0 := fun v => by
          by_cases hv : v = x
          · subst hv
            rw [if_pos (Sym2.mem_mk_left _ _), if_pos rfl, if_neg hne, add_zero]
          · by_cases hv' : v = fl i x
            · subst hv'
              rw [if_pos (Sym2.mem_mk_right _ _), if_neg hne.symm, if_pos rfl, zero_add]
            · rw [if_neg fun h => (Sym2.mem_iff.1 h).elim hv hv', if_neg hv, if_neg hv', add_zero]
        simp only [hβ, h3]
        rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
        have h4 : fl i x ∈ region (some s) false ↔ x ∈ region (some s) false := by
          rw [mem_region_some, mem_region_some, fl_other his]
        by_cases hx : x ∈ region (some s) false
        · rw [if_pos hx, if_pos (h4.2 hx), sgn_fl]; ring
        · rw [if_neg hx, if_neg fun h => hx (h4.1 h)]; ring
    have hβ1 : ∀ g, IsDir s g → |β g| ≤ 1 := fun g ⟨x, hx⟩ => by
      have h3 : β g = ∑ v ∈ (region (some s) false).filter (fun v => v ∈ g), sgn v := by
        rw [sum_filter]
      have h4 : ((region (some s) false).filter fun v => v ∈ g).card ≤ 1 := by
        refine card_le_one.2 fun y hy z hz => ?_
        obtain ⟨h5, h6⟩ := mem_filter.1 hy
        obtain ⟨h7, h8⟩ := mem_filter.1 hz
        rw [mem_region_some] at h5 h7
        rw [hx, Sym2.mem_iff] at h6 h8
        have h9 : (fl s x) s = !x s := fl_same s x
        rcases h6 with rfl | rfl <;> rcases h8 with rfl | rfl
        · rfl
        · change (fl s y) s = false at h7; rw [h9, h5] at h7; simp at h7
        · change (fl s z) s = false at h5; rw [h9, h7] at h5; simp at h5
        · rfl
      rw [h3]
      calc _ ≤ ∑ v ∈ (region (some s) false).filter (fun v => v ∈ g), |sgn v| := abs_sum_le_sum_abs _ _
        _ = ((region (some s) false).filter fun v => v ∈ g).card := by
            simp only [abs_sgn]; rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 1 := by exact_mod_cast h4
    set f : P.Outcome → ℝ := fun ω => ∑ v ∈ region (some s) false, sgn v * chg F (kept F ω) v with hf
    have hfeq : ∀ ω, f ω = (1 - epsCut n) * ∑ g ∈ I, β g * (gone g ω - piP n) := fun ω => by
      have h2 : ∑ g ∈ I, β g * (gone g ω - piP n) = ∑ g ∈ F, β g * (gone g ω - piP n) := by
        refine sum_subset (filter_subset _ _) fun g hg hgI => ?_
        rw [hβ0 g hg fun hd => hgI (mem_filter.2 ⟨hg, hd⟩), zero_mul]
      rw [h2]
      simp only [hf, chg_eq h1, hβ]
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun g _ => sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hfdep : ∀ ω η : P.Outcome, (∀ g ∈ I, ω g = η g) → f ω = f η := fun ω η he => by
      rw [hfeq, hfeq]; congr 1
      refine sum_congr rfl fun g hg => ?_
      unfold gone; rw [he g hg]
    have hEf : P.expect f = 0 := by
      simp only [hf]
      rw [expect_sum]
      refine sum_eq_zero fun v _ => ?_
      rw [expect_smul, expect_chg h0 h1, mul_zero]
    set c : P.ι → ℝ := fun g => if g ∈ I then 1 else 0 with hcdef
    have hbd : P.BoundedDiff f c := fun g ω η he => by
      simp only [hcdef]
      by_cases hg : g ∈ I
      · rw [if_pos hg, hfeq, hfeq, ← mul_sub, ← sum_sub_distrib,
          sum_eq_single_of_mem g hg fun g' _ hne => by
            unfold gone; rw [he g' hne, sub_self], ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hwlo]
        have h2 : |gone g ω - piP n - (gone g η - piP n)| ≤ 1 := by
          rw [sub_sub_sub_cancel_right]; unfold gone; split_ifs <;> norm_num
        have h3 : |β g| * |gone g ω - piP n - (gone g η - piP n)| ≤ 1 :=
          mul_le_one₀ (hβ1 g (mem_filter.1 hg).2) (abs_nonneg _) h2
        exact mul_le_one₀ hwhi (by positivity) h3
      · rw [if_neg hg, hfdep ω η fun g' hg' => he g' fun h => hg (h ▸ hg'), sub_self, abs_zero]
    have hV : ∑ g, c g ^ 2 ≤ freeDir M s := by
      have h2 : ∑ g, c g ^ 2 = ∑ g : Sym2 (V n), if g ∈ I then (1 : ℝ) else 0 :=
        sum_congr rfl fun g _ => by simp only [hcdef]; split_ifs <;> norm_num
      rw [h2, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hIc
    refine ⟨fun _ => I, fun _ => False, fun _ => freeDir M s, fun t ω η he => ?_, fun t h => absurd h id,
      fun g => ?_, ?_, fun t _ => ⟨?_, ?_, ?_⟩⟩
    · unfold balBad
      refine propext (exists_congr fun s' => and_congr_right fun hs' => ?_)
      obtain rfl := Option.some.inj hs'
      have h2 := hfdep ω η fun g hg => he g (mem_coe.2 hg)
      simp only [hf] at h2
      rw [h2]
    · simp; positivity
    · simp; exact hC1
    · exact (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith))).trans hm
    · calc (I.card : ℝ) ≤ freeDir M s := by exact_mod_cast hIc
        _ ≤ _ := le_mul_of_one_le_right hm0.le hC1
    · have h2 := prob_le_two_exp P hbd hm0 hV (t := freeDir M s * (n : ℝ) ^ (-p)) (by positivity)
      refine (P.prob_mono fun ω hω => ?_).trans (h2.trans (hexp _ hm))
      obtain ⟨s', hs', h3⟩ := hω
      obtain rfl := Option.some.inj hs'
      rw [hEf, sub_zero]; exact h3.le

end Combined.Proofs.Mk
