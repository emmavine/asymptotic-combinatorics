module

public import OneFactorizations.Cumulants.SetFun

/-!
# The size of a cumulant with weak interactions

The set function is `ρ(T) ∏_U (1 + φ_U(T))`, where `ρ` is multiplicative over the labels and `φ_U` couples the labels of `U` and
is of size `N ^ (-max 1 (|U| - 1))`. Its joint cumulant is of size `N ^ (1 - χ)` for `χ` labels.
-/

@[expose] public section

namespace HamBip.Cluster

open Finset Filter OneFactorizations.Cumulants OneFactorizations.Cumulants.SF
open scoped Classical

variable {α L : Type*} [DecidableEq α] [DecidableEq L]

/-! ## The cumulant vanishes if the set function factorizes -/

theorem cum_split {f : SF α} (h : f ∅ = 1) {E S : Finset α} {c d : α} (hc : c ∈ S) (cE : c ∈ E) (hd : d ∈ S)
    (dE : d ∉ E) (split : ∀ T ⊆ S, f T = f (T.filter (· ∈ E)) * f (T.filter (· ∉ E))) : cum f S = 0 := by
  set F : SF α := fun T => if T ⊆ E then f T else 0 with hF
  set G : SF α := fun T => if Disjoint T E then f T else 0 with hG
  have F0 : F ∅ = 1 := by simp [hF, h]
  have G0 : G ∅ = 1 := by simp [hG, h]
  have prod : ∀ T ⊆ S, f T = (F * G) T := by
    intro T hT
    rw [SF.mul_apply, sum_eq_single (T.filter (· ∈ E))]
    · have a : T.filter (· ∈ E) ⊆ E := fun x hx => (mem_filter.1 hx).2
      have e : T \ T.filter (· ∈ E) = T.filter (· ∉ E) := by
        ext x; simp only [Finset.mem_sdiff, mem_filter]; tauto
      have b : Disjoint (T.filter (· ∉ E)) E := disjoint_left.2 fun x hx => (mem_filter.1 hx).2
      simp only [hF, hG, e, if_pos a, if_pos b]
      exact split T hT
    · intro U hU ne
      simp only [hF, hG]
      split_ifs with p q <;> simp
      refine absurd ?_ ne
      ext x
      rw [mem_filter]
      constructor
      · exact fun hx => ⟨mem_powerset.1 hU hx, p hx⟩
      · rintro ⟨hx, xE⟩
        by_contra no
        exact disjoint_left.1 q (Finset.mem_sdiff.2 ⟨hx, no⟩) xE
    · intro no
      exact absurd (mem_powerset.2 (filter_subset _ _)) no
  have invF : ∀ U : Finset α, ¬U ⊆ E → SF.inv F U = 0 := by
    intro U
    induction U using Finset.strongInduction with
    | _ U ih =>
      intro nU
      have ne : U ≠ ∅ := fun e => nU (e ▸ empty_subset _)
      rw [SF.inv_apply, if_neg ne, neg_eq_zero]
      refine sum_eq_zero fun T hT => ?_
      obtain ⟨T0, TU⟩ := mem_erase.1 hT
      have TU := mem_powerset.1 TU
      by_cases TE : T ⊆ E
      · have : ¬U \ T ⊆ E := fun q => nU fun x hx => by
          by_cases xT : x ∈ T
          exacts [TE xT, q (Finset.mem_sdiff.2 ⟨hx, xT⟩)]
        rw [ih _ (sdiff_ssubset TU (nonempty_iff_ne_empty.2 T0)) this, mul_zero]
      · simp only [hF, if_neg TE, zero_mul]
  have DG : SF.D c G = 0 := by
    refine SF.ext fun U => ?_
    rw [D_apply]
    split_ifs with q
    · simp only [hG]
      rw [if_neg fun dis => disjoint_left.1 dis q cE]
      rfl
    · rfl
  have inv : SF.inv (F * G) = SF.inv F * SF.inv G := by
    symm
    have FG0 : (F * G) ∅ = 1 := by rw [← prod ∅ (empty_subset _), h]
    refine inv_unique FG0 ?_
    have a1 := mul_inv F0
    have a2 := mul_inv G0
    linear_combination (G * SF.inv G) * a1 + a2
  have om1 : om c (F * G) = om c F := by
    rw [om, om, inv, D_mul, DG, mul_zero, add_zero]
    have a2 := mul_inv G0
    linear_combination (SF.inv F * SF.D c F) * a2
  rw [cum_eq h hc, om_congr prod c, om1, om, SF.mul_apply]
  refine sum_eq_zero fun U hU => ?_
  by_cases UE : U ⊆ E
  · rw [D_apply]
    split_ifs with q
    · have : ¬S \ U ⊆ E := fun w => dE (by
        by_cases dU : d ∈ U
        exacts [UE dU, w (Finset.mem_sdiff.2 ⟨hd, dU⟩)])
      simp only [hF, if_neg this, mul_zero]
    · rw [mul_zero]
  · rw [invF U UE, zero_mul]

/-! ## The cumulant is a polynomial in the values -/

/-- A function of the finite sets, seen as a set function. -/
abbrev asF (f : Finset α → ℝ) : SF α := f

noncomputable def invP (S : Finset α) : MvPolynomial (Finset α) ℝ :=
  if S = ∅ then 1 else -∑ T ∈ (S.powerset.erase ∅).attach, MvPolynomial.X T.1 * invP (S \ T.1)
  termination_by S.card
  decreasing_by
    obtain ⟨h1, h2⟩ := mem_erase.1 T.2
    rw [mem_powerset] at h2
    have h3 := card_pos.2 (nonempty_iff_ne_empty.2 h1)
    have h4 := card_le_card h2
    have h5 := card_sdiff_of_subset h2
    omega

theorem eval_invP (f : Finset α → ℝ) (S : Finset α) : MvPolynomial.eval f (invP S) = SF.inv (asF f) S := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    rw [invP, SF.inv_apply]
    split_ifs with h
    · rw [map_one]
    rw [map_neg, map_sum, ← sum_attach (S.powerset.erase ∅) fun T => f T * SF.inv (asF f) (S \ T)]
    congr 1
    refine sum_congr rfl fun T _ => ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 T.2
    rw [mem_powerset] at h2
    rw [map_mul, MvPolynomial.eval_X, ih _ (sdiff_ssubset h2 (nonempty_iff_ne_empty.2 h1))]

theorem cum_poly {S : Finset α} {c : α} (hc : c ∈ S) :
    ∃ P : MvPolynomial (Finset α) ℝ, ∀ f : Finset α → ℝ, f ∅ = 1 → cum (asF f) S = MvPolynomial.eval f P := by
  refine ⟨∑ T ∈ S.powerset, invP T * (if c ∈ S \ T then MvPolynomial.X (S \ T) else 0), fun f f0 => ?_⟩
  rw [cum_eq (f := asF f) f0 hc, om, SF.mul_apply, map_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [map_mul, eval_invP, D_apply]
  split_ifs
  · rw [MvPolynomial.eval_X]
  · rw [map_zero]

/-! ## Connected families of sets of labels -/

/-- No set of the family meets both sides of a nontrivial division of the labels. -/
def Conn [Fintype L] (𝓕 : Finset (Finset L)) : Prop :=
  ∀ A : Finset L, A.Nonempty → A ≠ univ → ∃ U ∈ 𝓕, ¬U ⊆ A ∧ ¬Disjoint U A

theorem conn_count [Fintype L] {𝓕 : Finset (Finset L)} (h : Conn 𝓕) (l : L) :
    Fintype.card L - 1 ≤ ∑ U ∈ 𝓕, max 1 (U.card - 1) := by
  have key : ∀ k (A : Finset L), A.Nonempty → (Aᶜ).card = k → k ≤ ∑ U ∈ 𝓕.filter (fun U => ¬U ⊆ A), max 1 (U.card - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro A ne hk
      rcases Nat.eq_zero_or_pos k with k0 | k0
      · omega
      have nu : A ≠ univ := by
        intro e
        rw [e, compl_univ, card_empty] at hk
        omega
      obtain ⟨U, hU, h1, h2⟩ := h A ne nu
      have meet : (U ∩ A).Nonempty := by
        rw [not_disjoint_iff] at h2
        obtain ⟨x, a, b⟩ := h2
        exact ⟨x, mem_inter.2 ⟨a, b⟩⟩
      have out : (U \ A).Nonempty := sdiff_nonempty.2 h1
      have split : (Aᶜ).card = ((A ∪ U)ᶜ).card + (U \ A).card := by
        rw [← card_union_of_disjoint]
        · congr 1
          ext x
          simp only [mem_compl, mem_union, Finset.mem_sdiff]
          tauto
        · refine disjoint_left.2 fun x a b => ?_
          exact (mem_compl.1 a) (mem_union_right _ (Finset.mem_sdiff.1 b).1)
      have lt : ((A ∪ U)ᶜ).card < k := by have := card_pos.2 out; omega
      have rec_ := ih _ lt (A ∪ U) (ne.mono subset_union_left) rfl
      have small : (U \ A).card ≤ max 1 (U.card - 1) := by
        have a := card_sdiff_add_card_inter U A
        have b := card_pos.2 meet
        omega
      have sub : insert U (𝓕.filter fun V => ¬V ⊆ A ∪ U) ⊆ 𝓕.filter fun V => ¬V ⊆ A := by
        intro V hV
        rcases mem_insert.1 hV with rfl | hV
        · exact mem_filter.2 ⟨hU, h1⟩
        · obtain ⟨a, b⟩ := mem_filter.1 hV
          exact mem_filter.2 ⟨a, fun q => b (q.trans subset_union_left)⟩
      have nin : U ∉ 𝓕.filter fun V => ¬V ⊆ A ∪ U := fun q => (mem_filter.1 q).2 subset_union_right
      refine le_trans ?_ (sum_le_sum_of_subset sub)
      rw [sum_insert nin]
      omega
  have := key _ {l} (singleton_nonempty l) rfl
  rw [card_compl, card_singleton] at this
  exact this.trans (sum_le_sum_of_subset (filter_subset _ _))

/-! ## The bound -/

/-- `∏ (1 + a) ^ d - 1` is linear in the size of the `a`. -/
theorem prod_near {β : Type*} (s : Finset β) (d : β → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : β → ℝ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 → (∀ x ∈ s, |a x| ≤ ε) →
      |∏ x ∈ s, (1 + a x) ^ d x - 1| ≤ C * ε := by
  have one : ∀ (k : ℕ) (t : ℝ), |t| ≤ 1 → |(1 + t) ^ k - 1| ≤ (2 ^ k - 1) * |t| := by
    intro k t ht
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (1 + t) ^ (k + 1) - 1 = ((1 + t) ^ k - 1) * (1 + t) + t := by ring
      have b : |1 + t| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
      have p : (0 : ℝ) ≤ 2 ^ k - 1 := by
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        linarith
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul ih b (abs_nonneg _) (mul_nonneg p (abs_nonneg _))
      rw [pow_succ]
      linarith
  induction s using Finset.induction with
  | empty => exact ⟨0, le_rfl, fun a ε _ _ _ => by simp⟩
  | insert y s hy ih =>
    obtain ⟨C, C0, h⟩ := ih
    set D : ℝ := 2 ^ d y - 1 with hD
    have D0 : 0 ≤ D := by
      have : (1 : ℝ) ≤ 2 ^ d y := one_le_pow₀ (by norm_num)
      linarith
    refine ⟨C + D + C * D, by positivity, fun a ε e0 e1 ha => ?_⟩
    have h1 := h a ε e0 e1 fun x hx => ha x (mem_insert_of_mem hx)
    have ay := ha y (mem_insert_self _ _)
    have h2 : |(1 + a y) ^ d y - 1| ≤ D * ε :=
      (one _ _ (ay.trans e1)).trans (mul_le_mul_of_nonneg_left ay D0)
    rw [prod_insert hy]
    set P := ∏ x ∈ s, (1 + a x) ^ d x with hP
    set Q := (1 + a y) ^ d y with hQ
    have e : Q * P - 1 = (P - 1) + (Q - 1) + (Q - 1) * (P - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_mul _ _).le).trans ?_)
    have m : |Q - 1| * |P - 1| ≤ (D * ε) * (C * ε) := mul_le_mul h2 h1 (abs_nonneg _) (mul_nonneg D0 e0)
    have : (D * ε) * (C * ε) ≤ C * D * ε := by
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg C0 D0) e0)
      linarith
    linarith

variable [Fintype α] [Fintype L]

theorem cum_le (lab : α → L) (surj : Function.Surjective lab) (c : α) (ρ : ℕ → Finset α → ℝ) (ρ0 : ∀ N, ρ N ∅ = 1)
    (mult : ∀ N (A B : Finset α), Disjoint (A.image lab) (B.image lab) → ρ N (A ∪ B) = ρ N A * ρ N B)
    (B : ℝ) (B1 : 1 ≤ B) (ρB : ∀ N T, |ρ N T| ≤ B)
    (φ : ℕ → Finset L → Finset α → ℝ) (loc : ∀ N U T, φ N U T = φ N U (T.filter fun a => lab a ∈ U))
    (zero : ∀ N U T, (∃ l ∈ U, ∀ a ∈ T, lab a ≠ l) → φ N U T = 0) (empty : ∀ N T, φ N ∅ T = 0)
    (bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ U T, U.Nonempty → |φ N U T| ≤ C * ((N : ℝ)⁻¹) ^ max 1 (U.card - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      |cum (α := α) (fun T => ρ N T * ∏ U : Finset L, (1 + φ N U T)) univ| ≤
        C * ((N : ℝ)⁻¹) ^ (Fintype.card L - 1) := by
  obtain ⟨P, hP⟩ := cum_poly (S := univ) (mem_univ c)
  obtain ⟨Cφ, Cφ0, hφ⟩ := bound
  -- the function with the interactions of the family `𝓖` only
  set m : ℕ → Finset (Finset L) → SF α := fun N 𝓖 T => ρ N T * ∏ U ∈ 𝓖, (1 + φ N U T) with hm
  have m0 : ∀ N 𝓖, m N 𝓖 ∅ = 1 := by
    intro N 𝓖
    simp only [hm, ρ0 N, one_mul]
    refine prod_eq_one fun U _ => ?_
    rcases U.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · rw [empty, add_zero]
    · rw [zero N U ∅ ⟨l, hl, fun a ha => absurd ha (notMem_empty _)⟩, add_zero]
  set W : ((Finset α) →₀ ℕ) → ℕ → Finset L → ℝ := fun d N U => ∏ T ∈ d.support, (1 + φ N U T) ^ d T - 1 with hW
  set k : ℕ → ((Finset α) →₀ ℕ) → ℝ := fun N d => P.coeff d * ∏ T ∈ d.support, ρ N T ^ d T with hk
  set g : ℕ → Finset (Finset L) → ℝ := fun N 𝓕 => ∑ d ∈ P.support, k N d * ∏ U ∈ 𝓕, W d N U with hg
  set K0' : ((Finset α) →₀ ℕ) → ℝ := fun d => |P.coeff d| * ∏ T ∈ d.support, B ^ d T with hK0
  have kb : ∀ N d, |k N d| ≤ K0' d := by
    intro N d
    simp only [hk, hK0, abs_mul, abs_prod, abs_pow]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (abs_nonneg _) _)
      fun T _ => pow_le_pow_left₀ (abs_nonneg _) (ρB N T) _) (abs_nonneg _)
  have K00 : ∀ d, 0 ≤ K0' d := fun d => mul_nonneg (abs_nonneg _)
    (prod_nonneg fun _ _ => pow_nonneg (le_trans zero_le_one B1) _)
  have expand : ∀ N 𝓖, cum (m N 𝓖) univ = ∑ 𝓕 ∈ 𝓖.powerset, g N 𝓕 := by
    intro N 𝓖
    rw [hP _ (m0 N 𝓖), MvPolynomial.eval_eq]
    simp only [hg]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sum, ← prod_one_add]
    have e : ∏ T ∈ d.support, m N 𝓖 T ^ d T = (∏ T ∈ d.support, ρ N T ^ d T) * ∏ U ∈ 𝓖, (1 + W d N U) := by
      simp only [hm, mul_pow, prod_mul_distrib, ← prod_pow]
      congr 1
      rw [Finset.prod_comm]
      refine prod_congr rfl fun U _ => ?_
      simp only [hW]; ring
    rw [e, hk]; ring
  have vanish : ∀ N 𝓕, ¬Conn 𝓕 → g N 𝓕 = 0 := by
    intro N 𝓕
    induction 𝓕 using Finset.strongInduction with
    | _ 𝓕 ih =>
      intro nc
      have nc' := nc
      unfold Conn at nc'
      push Not at nc'
      obtain ⟨A, ne, nu, split⟩ := nc'
      -- every subfamily divides in the same way
      have zer : cum (m N 𝓕) univ = 0 := by
        obtain ⟨l, hl⟩ := ne
        obtain ⟨l', hl'⟩ : ∃ l, l ∉ A := by
          by_contra q
          push Not at q
          exact nu (eq_univ_of_forall q)
        obtain ⟨a, ha⟩ := surj l
        obtain ⟨b, hb⟩ := surj l'
        set E := univ.filter fun x => lab x ∈ A with hE
        have inE : ∀ x, x ∈ E ↔ lab x ∈ A := fun x => by simp [hE]
        refine cum_split (m0 N 𝓕) (E := E) (mem_univ a) ((inE a).2 (ha ▸ hl)) (mem_univ b)
          (fun q => hl' (hb ▸ (inE b).1 q)) fun T _ => ?_
        have rT : ρ N T = ρ N (T.filter (· ∈ E)) * ρ N (T.filter (· ∉ E)) := by
          rw [← mult]
          · rw [filter_union_filter_not_eq]
          · refine disjoint_left.2 fun x h1 h2 => ?_
            obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
            obtain ⟨z, hz, e⟩ := mem_image.1 h2
            refine (mem_filter.1 hz).2 ((inE z).2 ?_)
            rw [e]
            exact (inE y).1 (mem_filter.1 hy).2
        have one : ∀ U ∈ 𝓕, 1 + φ N U T = (1 + φ N U (T.filter (· ∈ E))) * (1 + φ N U (T.filter (· ∉ E))) := by
          intro U hU
          rcases U.eq_empty_or_nonempty with rfl | Une
          · simp only [empty, add_zero, mul_one]
          by_cases UA : U ⊆ A
          · have e1 : φ N U (T.filter (· ∈ E)) = φ N U T := by
              rw [loc N U T, loc N U (T.filter (· ∈ E)), filter_filter]
              congr 1
              refine filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨(inE x).2 (UA h), h⟩⟩
            have e2 : φ N U (T.filter (· ∉ E)) = 0 := by
              obtain ⟨u, hu⟩ := Une
              refine zero N U _ ⟨u, hu, fun x hx q => (mem_filter.1 hx).2 ((inE x).2 ?_)⟩
              rw [q]; exact UA hu
            rw [e1, e2, add_zero, mul_one]
          · have dis : Disjoint U A := by
              by_contra q
              exact UA (by
                by_contra w
                exact q (split U hU w))
            have e2 : φ N U (T.filter (· ∉ E)) = φ N U T := by
              rw [loc N U T, loc N U (T.filter (· ∉ E)), filter_filter]
              congr 1
              refine filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨fun q => ?_, h⟩⟩
              exact disjoint_left.1 dis h ((inE x).1 q)
            have e1 : φ N U (T.filter (· ∈ E)) = 0 := by
              obtain ⟨u, hu⟩ := Une
              refine zero N U _ ⟨u, hu, fun x hx q => disjoint_left.1 dis hu ?_⟩
              rw [← q]; exact (inE x).1 (mem_filter.1 hx).2
            rw [e1, e2, add_zero, one_mul]
        simp only [hm]
        rw [rT, prod_congr rfl one, prod_mul_distrib]
        ring
      have sub : ∑ 𝓖 ∈ 𝓕.powerset, g N 𝓖 = g N 𝓕 := by
        refine sum_eq_single 𝓕 (fun 𝓖 h𝓖 ne𝓖 => ?_) fun h => absurd (mem_powerset.2 Subset.rfl) h
        have s := mem_powerset.1 h𝓖
        refine ih 𝓖 (Finset.ssubset_iff_subset_ne.2 ⟨s, ne𝓖⟩) fun cn => nc fun B b1 b2 => ?_
        obtain ⟨U, hU, x⟩ := cn B b1 b2
        exact ⟨U, s hU, x⟩
      rw [← sub, ← expand, zer]
  -- the connected families
  have each : ∀ 𝓕 : Finset (Finset L), ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      |g N 𝓕| ≤ C * ((N : ℝ)⁻¹) ^ (Fintype.card L - 1) := by
    intro 𝓕
    by_cases cn : Conn 𝓕
    swap
    · exact ⟨0, le_rfl, Eventually.of_forall fun N => by rw [vanish N 𝓕 cn, abs_zero, zero_mul]⟩
    by_cases e𝓕 : ∅ ∈ 𝓕
    · refine ⟨0, le_rfl, Eventually.of_forall fun N => ?_⟩
      have : g N 𝓕 = 0 := by
        refine sum_eq_zero fun d _ => ?_
        rw [prod_eq_zero e𝓕, mul_zero]
        simp only [hW, empty, add_zero, one_pow, prod_const_one, sub_self]
      rw [this, abs_zero, zero_mul]
    choose K K0 hK using fun d : (Finset α) →₀ ℕ => prod_near d.support d
    have count := conn_count cn (lab c)
    refine ⟨∑ d ∈ P.support, K0' d * ∏ _U ∈ 𝓕, K d * Cφ, sum_nonneg fun d _ => mul_nonneg (K00 d)
      (prod_nonneg fun _ _ => mul_nonneg (K0 d) Cφ0), ?_⟩
    have small : ∀ᶠ N : ℕ in atTop, Cφ * (N : ℝ)⁻¹ ≤ 1 ∧ 1 ≤ N := by
      have t : Tendsto (fun N : ℕ => Cφ * (N : ℝ)⁻¹) atTop (nhds (Cφ * 0)) :=
        tendsto_inv_atTop_nhds_zero_nat.const_mul Cφ
      rw [mul_zero] at t
      exact (t.eventually_le_const one_pos).and (eventually_ge_atTop 1)
    filter_upwards [hφ, small] with N h1 h2
    have N1 : (1 : ℝ) ≤ N := by exact_mod_cast h2.2
    have i0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    have i1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ N1
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun d _ => ?_
    rw [abs_mul, abs_prod, mul_assoc]
    refine mul_le_mul (kb N d) ?_ (prod_nonneg fun _ _ => abs_nonneg _) (K00 d)
    have w : ∀ U ∈ 𝓕, |W d N U| ≤ (K d * Cφ) * ((N : ℝ)⁻¹) ^ max 1 (U.card - 1) := by
      intro U hU
      have Une : U.Nonempty := nonempty_iff_ne_empty.2 fun e => e𝓕 (e ▸ hU)
      have le1 : Cφ * ((N : ℝ)⁻¹) ^ max 1 (U.card - 1) ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ Cφ0) h2.1
        calc ((N : ℝ)⁻¹) ^ max 1 (U.card - 1) ≤ ((N : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one i0 i1 (le_max_left _ _)
          _ = _ := pow_one _
      have := hK d (fun T => φ N U T) _ (mul_nonneg Cφ0 (pow_nonneg i0 _)) le1 fun T _ => h1 U T Une
      rw [mul_assoc]
      exact this
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) w).trans ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one i0 i1 count)
      (prod_nonneg fun _ _ => mul_nonneg (K0 d) Cφ0)
  choose C C0 hC using each
  refine ⟨∑ 𝓕 ∈ (univ : Finset (Finset L)).powerset, C 𝓕, sum_nonneg fun 𝓕 _ => C0 𝓕, ?_⟩
  have all := ((univ : Finset (Finset L)).powerset.eventually_all).2 fun 𝓕 _ => hC 𝓕
  filter_upwards [all] with N h
  have e : (fun T => ρ N T * ∏ U : Finset L, (1 + φ N U T)) = m N univ := rfl
  rw [e, expand, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

end HamBip.Cluster
