module

public import Jackson.PairLaw

/-! # A random reply in the ordinary setting: the directions of the pairs are chosen by coins -/

@[expose] public section

namespace Jackson
open Finset Real Function Realization ArcMarginals

lemma half_dev {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) {m τ : ℝ} (hA : A.card ≤ m) (h0 : 0 ≤ τ) (h1 : τ ≤ m)
    (hm : 0 < m) : (coins ι (1/2) (by norm_num) (by norm_num)).prob (fun ω => ¬ |(hits A ω : ℝ) - A.card / 2| ≤ τ) ≤
      2 * exp (-(τ ^ 2 / (2 * m))) := by
  set P := coins ι (1/2) (by norm_num) (by norm_num) with hP
  set t := τ / m with ht
  have t0 : 0 ≤ t := div_nonneg h0 hm.le
  have t1 : t ≤ 1 := (div_le_one hm).2 h1
  have b1 := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_nonneg t0]; exact t1))).2
  have b2 := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -t) (by rw [abs_neg, abs_of_nonneg t0]; exact t1))).2
  have u1 := upper_tail (p := 1/2) (by norm_num) (by norm_num) A t0 (A.card / 2 + τ)
  have u2 := lower_tail (p := 1/2) (by norm_num) (by norm_num) A t0 (A.card / 2 - τ)
  have c0 : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
  have e : t * τ = 2 * (τ ^ 2 / (2 * m)) := by rw [ht]; field_simp
  have e2 : m * t ^ 2 = 2 * (τ ^ 2 / (2 * m)) := by rw [ht]; field_simp
  have e3 : (A.card : ℝ) * t ^ 2 ≤ m * t ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  refine (P.prob_mono (B := fun ω => (A.card : ℝ) / 2 + τ ≤ hits A ω ∨ (hits A ω : ℝ) ≤ A.card / 2 - τ)
    fun ω h => ?_).trans ((ProbTools.prob_or_le _ _ _).trans ?_)
  · rw [not_le, lt_abs] at h
    rcases h with h | h
    · left; linarith
    · right; linarith
  · rw [two_mul (exp _)]
    refine add_le_add (u1.trans (exp_le_exp.2 ?_)) (u2.trans (exp_le_exp.2 ?_))
    · nlinarith
    · nlinarith

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `x` represents its pair. -/
def rep (F : V → V) (x : V) : Prop := Fintype.equivFin V x < Fintype.equivFin V (F x)

noncomputable instance (F : V → V) (x : V) : Decidable (rep F x) := by unfold rep; infer_instance

/-- Orientation given by coins. -/
noncomputable def orient (F : V → V) (c : V → Bool) (x : V) : Bool := if rep F x then c x else !c (F x)

lemma rep_flip {F : V → V} (hF : Involutive F) {x : V} (h : F x ≠ x) : rep F (F x) ↔ ¬ rep F x := by
  unfold rep; rw [hF x, not_lt]
  refine ⟨le_of_lt, fun h' => lt_of_le_of_ne h' fun e => h ((Fintype.equivFin V).injective e)⟩

lemma orient_flip {F : V → V} (hF : Involutive F) (c : V → Bool) {x : V} (h : F x ≠ x) : orient F c (F x) ≠ orient F c x := by
  have := rep_flip hF h
  unfold orient
  by_cases h' : rep F x
  · simp [h', this, hF x]
  · simp [h', this]

lemma coins_weight (c : V → Bool) :
    (coins V (1/2) (by norm_num) (by norm_num)).weight c = (1/2 : ℝ) ^ Fintype.card V := by
  change ∏ i : V, (if c i then (1/2:ℝ) else 1 - 1/2) = _
  rw [prod_congr rfl (g := fun _ => (1/2:ℝ)) fun i _ => by split_ifs <;> norm_num]
  simp

/-- Two points of different pairs have different directions with probability `1/2`. -/
lemma orient_half {F : V → V} (hF : Involutive F) {x y : V} (hx : F x ≠ x) (hy : F y ≠ y) (h1 : y ≠ x) (h2 : y ≠ F x) :
    ∑ c : V → Bool, (coins V (1/2) (by norm_num) (by norm_num)).weight c * (if orient F c x ≠ orient F c y then 1 else 0) = 1 / 2 := by
  let z : V := if rep F x then x else F x
  have hzx : ∀ c : V → Bool, orient F (update c z (!c z)) x = !orient F c x := fun c => by
    unfold orient
    by_cases h : rep F x
    · have : z = x := by simp [z, h]
      simp [h, this]
    · have : z = F x := by simp [z, h]
      simp [h, this]
  have hzy : ∀ c : V → Bool, orient F (update c z (!c z)) y = orient F c y := fun c => by
    have n1 : y ≠ z := by simp only [z]; split_ifs; exacts [h1, h2]
    have n2 : F y ≠ z := by
      simp only [z]; split_ifs
      · exact fun e => h2 (by rw [← e, hF])
      · exact fun e => h1 (hF.injective e)
    unfold orient
    rw [update_of_ne n1, update_of_ne n2]
  have inv : Involutive fun c : V → Bool => update c z (!c z) := fun c => by
    ext i; by_cases h : i = z
    · subst h; simp
    · simp [update_of_ne h]
  simp only [coins_weight]
  set w := (1/2 : ℝ) ^ Fintype.card V with hw
  have s1 : ∑ c : V → Bool, w * (if orient F c x ≠ orient F c y then (1:ℝ) else 0) =
      ∑ c : V → Bool, w * (if orient F c x = orient F c y then (1:ℝ) else 0) := by
    rw [← Equiv.sum_comp (inv.toPerm _) (fun c : V → Bool => w * (if orient F c x = orient F c y then (1:ℝ) else 0))]
    refine sum_congr rfl fun c _ => ?_
    simp only [Involutive.coe_toPerm, hzx, hzy]
    cases orient F c x <;> cases orient F c y <;> simp
  have s2 : ∑ c : V → Bool, w * (if orient F c x ≠ orient F c y then (1:ℝ) else 0) +
      ∑ c : V → Bool, w * (if orient F c x = orient F c y then (1:ℝ) else 0) = 1 := by
    rw [← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun c _ => ?_) (coins V (1/2) (by norm_num) (by norm_num)).sum_weight
    refine Eq.trans ?_ (coins_weight c).symm
    by_cases h : orient F c x = orient F c y <;> simp [h, hw]
  linarith

set_option maxHeartbeats 3200000 in
open Classical in
theorem ordLaw {ε₀ : ℝ} (hε : 0 < ε₀) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (F : V → V) (H Z : SimpleGraph V) (d : ℝ), Involutive F →
    log (Fintype.card V) ≤ 4 * log n ^ 2 → 0 < d → ε₀ * log n ^ 2 ≤ log (d / 2) →
    d ≤ 2 * (univ.filter fun x => F x ≠ x).card →
    3 * log (Fintype.card V) ≤ d / (1024 * n ^ 2) → (n : ℝ) ≤ Fintype.card V →
    (∀ x, F x ≠ x → |((univ.filter fun y => Usable F H Z x y).card : ℝ) - d| ≤ d / (4 * n)) →
    (∀ A B : Finset V, Disjoint A B → (eb H A B : ℝ) ≤ d * (A.card * B.card / Fintype.card V + (A.card + B.card) / 200)) →
    ∃ ν, ReplyLaw F H Z ν ∧ ∀ x y, Usable F H Z x y → |pr ν x y - 1 / d| ≤ 2 / (√n * d) := by
  obtain ⟨n₁, h1⟩ := pairLaw hε
  refine ⟨max n₁ 100, fun n hn V _ _ F H Z d hF hu hd hd1 hd2 hn1 hn2 hdeg hexp => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  have N1 : (100:ℝ) ≤ n := by exact_mod_cast hn.2
  have N0 : (0:ℝ) < n := by linarith
  set v : ℝ := (Fintype.card V : ℝ) with hv
  have v0 : 0 < v := by linarith
  set P := coins V (1/2) (by norm_num) (by norm_num) with hP
  -- number of entries
  have ent : ∀ c, 2 * Fintype.card (Ent F (orient F c)) = (univ.filter fun x => F x ≠ x).card := fun c => by
    rw [Fintype.card_subtype, two_mul]
    have e2 : (univ.filter fun x => F x ≠ x ∧ orient F c x = true).card = (univ.filter fun x => F x ≠ x ∧ ¬ orient F c x = true).card := by
      refine card_bij (fun x _ => F x) (fun x hx => ?_) (fun a _ b _ h => hF.injective h) (fun y hy => ⟨F y, ?_, hF y⟩)
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢
        have := orient_flip hF c hx.1; rw [hx.2] at this
        exact ⟨by rw [hF]; exact hx.1.symm, this⟩
      · simp only [mem_filter, mem_univ, true_and] at hy ⊢
        have := orient_flip hF c hy.1
        refine ⟨by rw [hF]; exact hy.1.symm, ?_⟩
        by_contra h'; exact this (by rw [Bool.eq_false_iff.2 h', Bool.eq_false_iff.2 hy.2])
    have e3 := card_filter_add_card_filter_not (s := univ.filter fun x => F x ≠ x) (fun x => orient F c x = true)
    rw [filter_filter, filter_filter, ← e2] at e3
    exact e3
  -- good orientations
  set τ := d / (16 * n) with hτ
  have τ0 : 0 < τ := by positivity
  have τd : τ ≤ 2 * d := by rw [hτ, div_le_iff₀ (by positivity)]; nlinarith
  let A : V → Finset V := fun x => univ.filter fun y => Usable F H Z x y
  have Ac : ∀ x, F x ≠ x → ((A x).card : ℝ) ≤ 2 * d := fun x hx => by
    have := (abs_le.1 (hdeg x hx)).2
    have h3 : d / (4 * n) ≤ d := div_le_self hd.le (by linarith)
    simp only [A]; linarith
  let A1 : V → Finset V := fun x => (A x).filter fun y => rep F y
  let A2 : V → Finset V := fun x => ((A x).filter fun y => ¬ rep F y).image F
  let G : (V → Bool) → Prop := fun c => ∀ x, F x ≠ x → |(hits (A1 x) c : ℝ) - (A1 x).card / 2| ≤ τ ∧
    |(hits (A2 x) c : ℝ) - (A2 x).card / 2| ≤ τ
  have A2c : ∀ x, (A2 x).card = ((A x).filter fun y => ¬ rep F y).card := fun x => card_image_of_injective _ hF.injective
  have cnt : ∀ c x, (((A x).filter fun y => orient F c y = true).card : ℝ) = hits (A1 x) c + ((A2 x).card - hits (A2 x) c) := by
    intro c x
    have e1 : ((A x).filter fun y => orient F c y = true).card =
        (((A x).filter fun y => rep F y).filter fun y => c y = true).card + (((A x).filter fun y => ¬ rep F y).filter fun y => ¬ c (F y) = true).card := by
      rw [← card_filter_add_card_filter_not (s := (A x).filter fun y => orient F c y = true) (fun y => rep F y)]
      congr 1
      · congr 1; ext y; simp only [mem_filter, orient]
        by_cases h : rep F y <;> simp [h]
      · congr 1; ext y; simp only [mem_filter, orient]
        by_cases h : rep F y <;> simp [h]
    have e2 : hits (A2 x) c = (((A x).filter fun y => ¬ rep F y).filter fun y => c (F y) = true).card := by
      rw [hits, filter_image, card_image_of_injective _ hF.injective]
    have e3 := card_filter_add_card_filter_not (s := (A x).filter fun y => ¬ rep F y) (fun y => c (F y) = true)
    rw [e1, e2, A2c, ← e3]; push_cast
    simp only [hits, A1]; ring
  have Gdeg : ∀ c, G c → ∀ x, F x ≠ x →
      |((univ.filter fun y => orient F c y ≠ orient F c x ∧ Usable F H Z x y).card : ℝ) - d / 2| ≤ d / 2 / n := by
    intro c hc x hx
    obtain ⟨g1, g2⟩ := hc x hx
    have cc : ((A x).card : ℝ) = (A1 x).card + (A2 x).card := by
      rw [A2c, ← Nat.cast_add, card_filter_add_card_filter_not]
    have t1 := cnt c x
    have t2 := card_filter_add_card_filter_not (s := A x) (fun y => orient F c y = true)
    have t2' : (((A x).filter fun y => orient F c y = true).card : ℝ) + ((A x).filter fun y => ¬ orient F c y = true).card = (A x).card := by
      exact_mod_cast t2
    have hA := hdeg x hx
    change |((A x).card : ℝ) - d| ≤ _ at hA
    have key : |((univ.filter fun y => orient F c y ≠ orient F c x ∧ Usable F H Z x y).card : ℝ) - (A x).card / 2| ≤ 2 * τ := by
      have q1 : |(((A x).filter fun y => orient F c y = true).card : ℝ) - (A x).card / 2| ≤ 2 * τ := by
        rw [t1, cc]; rw [abs_le] at g1 g2 ⊢; constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]
      cases hox : orient F c x
      · convert q1 using 5
        ext y; simp only [A, mem_filter, mem_univ, true_and]
        cases orient F c y <;> simp
      · have : (univ.filter fun y => orient F c y ≠ true ∧ Usable F H Z x y) = (A x).filter fun y => ¬ orient F c y = true := by
          ext y; simp only [A, mem_filter, mem_univ, true_and]; tauto
        rw [this]
        rw [abs_le] at q1 ⊢; constructor <;> linarith [q1.1, q1.2]
    have e1 : d / (4 * n) = 1 / 4 * (d / n) := by field_simp
    have e2 : τ = 1 / 16 * (d / n) := by rw [hτ]; field_simp
    have e3 : d / 2 / n = 1 / 2 * (d / n) := by field_simp
    rw [e1] at hA; rw [e2] at key; rw [e3]
    have : 0 < d / n := by positivity
    rw [abs_le] at hA key ⊢; constructor <;> linarith [hA.1, hA.2, key.1, key.2]
  -- probability of a bad orientation
  set β := P.prob (fun c => ¬ G c) with hβ
  have β0 : 0 ≤ β := P.prob_nonneg _
  have β1 : β ≤ 4 / v ^ 2 := by
    have ex : exp (-(τ ^ 2 / (2 * (2 * d)))) ≤ 1 / v ^ 3 := by
      have : τ ^ 2 / (2 * (2 * d)) = d / (1024 * n ^ 2) := by rw [hτ]; field_simp; norm_num
      rw [this, exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [← exp_log (pow_pos v0 3), log_pow]; push_cast
      exact exp_le_exp.2 hn1
    have u : β ≤ ∑ x : V, 4 * (1 / v ^ 3) := by
      refine (P.prob_mono (B := fun c => ∃ x ∈ (univ : Finset V), F x ≠ x ∧ (¬ |(hits (A1 x) c : ℝ) - (A1 x).card / 2| ≤ τ ∨
        ¬ |(hits (A2 x) c : ℝ) - (A2 x).card / 2| ≤ τ)) fun c hc => ?_).trans ((ProbTools.prob_exists_le P univ _).trans (sum_le_sum fun x _ => ?_))
      · simp only [G, not_forall] at hc
        obtain ⟨x, hx, h⟩ := hc
        exact ⟨x, mem_univ _, hx, not_and_or.1 h⟩
      · by_cases hx : F x ≠ x
        swap
        · simp only [hx, false_and, P.prob_false]; positivity
        refine (P.prob_mono fun c h => h.2).trans ((ProbTools.prob_or_le P _ _).trans ?_)
        have c1 : ((A1 x).card : ℝ) ≤ 2 * d := (Nat.cast_le.2 (card_filter_le _ _)).trans (Ac x hx)
        have c2 : ((A2 x).card : ℝ) ≤ 2 * d := by rw [A2c]; exact (Nat.cast_le.2 (card_filter_le _ _)).trans (Ac x hx)
        have b1 := half_dev (A1 x) c1 τ0.le τd (by linarith)
        have b2 := half_dev (A2 x) c2 τ0.le τd (by linarith)
        linarith
    refine u.trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, ← hv]; field_simp
  set s := √(n:ℝ) with hs
  have s2 : s ^ 2 = n := sq_sqrt N0.le
  have s10 : 10 ≤ s := le_sqrt_of_sq_le (by linarith)
  have s0 : 0 < s := by linarith
  have β2 : β ≤ 1 / 8 * (1 / s) := by
    refine β1.trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : s ≤ n := by rw [← s2]; nlinarith
    nlinarith
  have compl : P.prob G + β = 1 := by
    have a1 := P.prob_eq G
    have a2 := P.prob_eq fun c => ¬ G c
    rw [hβ, a1, a2, ← sum_add_distrib]
    refine Eq.trans ?_ P.sum_weight
    exact sum_congr rfl fun ω _ => by by_cases h : G ω <;> simp [h]
  have si : 1 / s ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) s10
  have Gpos : 0 < P.prob G := by linarith
  have hlaw : ∀ c, G c → ∃ ν, ReplyLaw F H Z ν ∧ ∀ x y, Usable F H Z x y →
      (orient F c x = orient F c y → pr ν x y = 0) ∧
      (orient F c x ≠ orient F c y → |pr ν x y - 1 / (d / 2)| ≤ 1 / (s * (d / 2))) := fun c hc => by
    have e := ent c
    have e' : 2 * (Fintype.card (Ent F (orient F c)) : ℝ) = ((univ.filter fun x => F x ≠ x).card : ℝ) := by exact_mod_cast e
    have le : ((univ.filter fun x => F x ≠ x).card : ℝ) ≤ v := by
      rw [hv]; exact Nat.cast_le.2 (card_le_univ _)
    refine h1 n hn.1 V F (orient F c) H Z (d / 2) (v / 2) hF (fun x hx => orient_flip hF c hx) ?_ (by linarith) hd1
      (by linarith) (by linarith) (Gdeg c hc) (fun A B hAB => ?_)
    · refine le_trans ?_ hu
      have hpos : (0:ℝ) < Fintype.card (Ent F (orient F c)) := by linarith
      exact log_le_log hpos (by linarith)
    · refine (hexp A B hAB).trans (le_of_eq ?_)
      field_simp; ring
  choose! ν hν1 hν2 using hlaw
  have w0 := P.weight_nonneg
  refine ⟨fun Q => (∑ c, if G c then P.weight c * ν c Q else 0) / P.prob G, ⟨fun Q => ?_, ?_, fun Q hQ => ?_⟩, fun x y hxy => ?_⟩
  · refine div_nonneg (sum_nonneg fun c _ => ?_) Gpos.le
    split_ifs with h
    · exact mul_nonneg (w0 c) ((hν1 c h).nonneg Q)
    · exact le_rfl
  · rw [← sum_div, div_eq_one_iff_eq Gpos.ne', sum_comm]
    refine Eq.trans ?_ (P.prob_eq G).symm
    refine sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [← mul_sum, (hν1 c h).sum_one, mul_one]
    · simp
  · have : ∑ c, (if G c then P.weight c * ν c Q else 0) ≠ 0 := fun e => hQ (by simp only [e, zero_div])
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero this
    split_ifs at hc with h
    · exact (hν1 c h).supp Q (right_ne_zero_of_mul hc)
    · exact absurd rfl hc
  · have e0 : pr (fun Q => (∑ c, if G c then P.weight c * ν c Q else 0) / P.prob G) x y =
        (∑ c, if G c then P.weight c * pr (ν c) x y else 0) / P.prob G := by
      simp only [pr]
      have e : ∀ Q : V → V, (if Q x = y then (∑ c, if G c then P.weight c * ν c Q else 0) / P.prob G else 0) =
          (∑ c, if G c then P.weight c * (if Q x = y then ν c Q else 0) else 0) / P.prob G := fun Q => by
        split_ifs with h
        · rfl
        · simp
      simp only [e]
      rw [← sum_div, sum_comm]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      split_ifs with h
      · rw [← mul_sum]
      · simp
    rw [e0]
    have half := orient_half hF hxy.1 hxy.2.1 hxy.2.2.1.ne' hxy.2.2.2.1
    set S := ∑ c, (if G c then P.weight c * pr (ν c) x y else 0) with hS
    have i1 : 1 / (d / 2) = 2 * (1 / d) := by field_simp
    have i2 : 1 / (s * (d / 2)) = 2 * (1 / d) * (1 / s) := by field_simp
    set D := 1 / d with hD
    set r := 1 / s with hr
    have D0 : 0 < D := by positivity
    have r0 : 0 < r := by positivity
    have up : S ≤ 2 * D * (1 + r) * (1 / 2) := by
      rw [← half, mul_sum]
      refine sum_le_sum fun c _ => ?_
      by_cases hc : G c
      · rw [if_pos hc]
        by_cases ho : orient F c x = orient F c y
        · rw [(hν2 c hc x y hxy).1 ho]; simp [ho]
        · have := (abs_le.1 ((hν2 c hc x y hxy).2 ho)).2
          rw [i1, i2] at this
          rw [if_pos ho]
          have := mul_le_mul_of_nonneg_left (show pr (ν c) x y ≤ 2 * D * (1 + r) by linarith) (w0 c)
          exact this.trans (le_of_eq (by ring))
      · rw [if_neg hc]
        exact mul_nonneg (by positivity) (mul_nonneg (w0 c) (by split_ifs <;> norm_num))
    have dn : 2 * D * (1 - r) * (1 / 2 - β) ≤ S := by
      have h0 : 0 ≤ 2 * D * (1 - r) := mul_nonneg (by positivity) (by linarith)
      have e2 : 1 / 2 - β = ∑ c : V → Bool, (P.weight c * (if orient F c x ≠ orient F c y then 1 else 0) - if ¬ G c then P.weight c else 0) :=
        ((sum_sub_distrib _ _).trans (congrArg₂ _ half (P.prob_eq _).symm)).symm
      rw [e2, mul_sum]
      refine sum_le_sum fun c _ => ?_
      by_cases hc : G c
      · simp only [hc, not_true_eq_false, if_false, if_true, sub_zero]
        by_cases ho : orient F c x = orient F c y
        · rw [(hν2 c hc x y hxy).1 ho]; simp [ho]
        · have := (abs_le.1 ((hν2 c hc x y hxy).2 ho)).1
          rw [i1, i2] at this
          rw [if_pos ho]
          have := mul_le_mul_of_nonneg_left (show 2 * D * (1 - r) ≤ pr (ν c) x y by linarith) (w0 c)
          exact (le_of_eq (by ring)).trans this
      · simp only [hc, not_false_eq_true, if_false, if_true]
        refine mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.2 ?_)
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]; exact w0 c
    have G1 : P.prob G = 1 - β := by linarith
    have goal : 2 / (s * d) = 2 * r * D := by rw [hr, hD]; field_simp
    rw [goal, abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ Gpos, G1]
      nlinarith [mul_pos D0 r0, mul_nonneg D0.le β0, mul_nonneg (mul_nonneg D0.le β0) r0.le]
    · rw [sub_le_iff_le_add, div_le_iff₀ Gpos, G1]
      nlinarith [mul_pos D0 r0, mul_nonneg D0.le β0, mul_nonneg (mul_nonneg D0.le β0) r0.le]

end Jackson
