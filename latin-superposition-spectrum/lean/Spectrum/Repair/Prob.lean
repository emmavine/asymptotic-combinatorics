module

public import Mathlib

/-!
# Finite product probability: independence, exponential bounds, the local lemma

The local lemma is proved for arbitrary product laws, in the asymmetric form.
-/

@[expose] public section

namespace Spectrum.Prob

open Finset Real
open scoped Classical

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- A product law: the variable `i` takes the value `a` with probability `q i a`. -/
structure Law (q : ι → α → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ q i a
  total : ∀ i, ∑ a, q i a = 1

variable (q : ι → α → ℝ)

noncomputable def wt (ω : ι → α) : ℝ := ∏ i, q i (ω i)

noncomputable def E (f : (ι → α) → ℝ) : ℝ := ∑ ω, wt q ω * f ω

noncomputable def Pr (A : (ι → α) → Prop) : ℝ := E q fun ω => if A ω then 1 else 0

/-- `f` depends on the variables of `s` only. -/
def Local (s : Finset ι) (f : (ι → α) → ℝ) : Prop := ∀ ω ω', (∀ i ∈ s, ω i = ω' i) → f ω = f ω'

variable {q} (L : Law q)
include L

theorem wt_nonneg (ω : ι → α) : 0 ≤ wt q ω := prod_nonneg fun i _ => L.nonneg i _

theorem E_one : E q (fun _ => 1) = 1 := by
  unfold E wt
  simp only [mul_one]
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => L.total i

theorem E_const (c : ℝ) : E q (fun _ => c) = c := by
  have : E q (fun _ => c) = E q (fun _ => 1) * c := by
    unfold E
    rw [sum_mul]
    exact sum_congr rfl fun ω _ => by ring
  rw [this, E_one L, one_mul]

theorem E_mono {f g : (ι → α) → ℝ} (h : ∀ ω, f ω ≤ g ω) : E q f ≤ E q g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (wt_nonneg L ω)

theorem E_nonneg {f : (ι → α) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ E q f :=
  sum_nonneg fun ω _ => mul_nonneg (wt_nonneg L ω) (h ω)

omit L in
theorem E_add (f g : (ι → α) → ℝ) : E q (fun ω => f ω + g ω) = E q f + E q g := by
  unfold E
  rw [← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by ring

omit L in
theorem E_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → α) → ℝ) : E q (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, E q (f k) := by
  unfold E
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => mul_sum _ _ _

omit L in
theorem E_mul_const (c : ℝ) (f : (ι → α) → ℝ) : E q (fun ω => c * f ω) = c * E q f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => by ring

/-- Functions of disjoint sets of variables are independent. -/
theorem E_indep {s t : Finset ι} {f g : (ι → α) → ℝ} (hf : Local s f) (hg : Local t g) (d : Disjoint s t) :
    E q (fun ω => f ω * g ω) = E q f * E q g := by
  set mix : (ι → α) × (ι → α) → (ι → α) × (ι → α) := fun x =>
    (fun i => if i ∈ s then x.2 i else x.1 i, fun i => if i ∈ s then x.1 i else x.2 i) with hmix
  have inv : Function.Involutive mix := by
    intro x
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases h : i ∈ s <;> simp [hmix, h]
  have weight : ∀ x, wt q (mix x).1 * wt q (mix x).2 = wt q x.1 * wt q x.2 := by
    intro x
    unfold wt
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ s <;> simp [hmix, h, mul_comm]
  have H : ∀ x, f (mix x).1 * g (mix x).1 = f x.2 * g x.1 := by
    intro x
    rw [hf _ x.2 (fun i hi => by simp [hmix, hi]), hg _ x.1 (fun i hi => by
      have h : i ∉ s := fun a => disjoint_left.mp d a hi
      simp [hmix, h])]
  have key : ∑ x : (ι → α) × (ι → α), wt q x.1 * wt q x.2 * (f x.1 * g x.1) =
      ∑ x : (ι → α) × (ι → α), wt q x.1 * wt q x.2 * (f x.2 * g x.1) := by
    rw [← Equiv.sum_comp (inv.toPerm mix) fun x => wt q x.1 * wt q x.2 * (f x.1 * g x.1)]
    refine sum_congr rfl fun x _ => ?_
    change wt q (mix x).1 * wt q (mix x).2 * (f (mix x).1 * g (mix x).1) = _
    rw [weight, H]
  have l : ∑ x : (ι → α) × (ι → α), wt q x.1 * wt q x.2 * (f x.1 * g x.1) =
      E q (fun ω => f ω * g ω) * E q (fun _ => 1) := by
    unfold E
    rw [sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have r : ∑ x : (ι → α) × (ι → α), wt q x.1 * wt q x.2 * (f x.2 * g x.1) = E q g * E q f := by
    unfold E
    rw [sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [E_one L, mul_one] at l
  rw [← l, key, r, mul_comm]

theorem E_prod {κ : Type*} [DecidableEq κ] (K : Finset κ) (s : κ → Finset ι) (f : κ → (ι → α) → ℝ)
    (hf : ∀ k ∈ K, Local (s k) (f k)) (d : (K : Set κ).PairwiseDisjoint s) :
    E q (fun ω => ∏ k ∈ K, f k ω) = ∏ k ∈ K, E q (f k) := by
  induction K using Finset.induction_on with
  | empty => simpa using E_one L
  | insert a K ha ih =>
    have e : (fun ω => ∏ k ∈ insert a K, f k ω) = fun ω => f a ω * ∏ k ∈ K, f k ω := by
      funext ω; rw [prod_insert ha]
    have loc : Local (K.biUnion s) fun ω => ∏ k ∈ K, f k ω := fun ω ω' h =>
      prod_congr rfl fun k hk => hf k (mem_insert_of_mem hk) ω ω' fun i hi => h i (mem_biUnion.2 ⟨k, hk, hi⟩)
    have dis : Disjoint (s a) (K.biUnion s) := (disjoint_biUnion_right _ _ _).2 fun k hk =>
      d (mem_insert_self _ _) (mem_insert_of_mem hk) fun e => ha (e ▸ hk)
    rw [e, E_indep L (hf a (mem_insert_self _ _)) loc dis, prod_insert ha,
      ih (fun k hk => hf k (mem_insert_of_mem hk)) (d.subset (coe_subset.2 (subset_insert _ _)))]

/-! ## Exponential bounds for sums of independent variables -/

variable {κ : Type*} [DecidableEq κ] {K : Finset κ} {s : κ → Finset ι} {X : κ → (ι → α) → ℝ}

theorem mgf (loc : ∀ k ∈ K, Local (s k) (X k)) (d : (K : Set κ).PairwiseDisjoint s) (l : ℝ) :
    E q (fun ω => exp (l * ∑ k ∈ K, X k ω)) = ∏ k ∈ K, E q fun ω => exp (l * X k ω) := by
  have e : (fun ω => exp (l * ∑ k ∈ K, X k ω)) = fun ω => ∏ k ∈ K, exp (l * X k ω) := by
    funext ω; rw [mul_sum, exp_sum]
  rw [e]
  exact E_prod L K s (fun k ω => exp (l * X k ω)) (fun k hk ω ω' h => by simp only [loc k hk ω ω' h]) d

/-- Upper tail: the sum exceeds twice a bound of the mean plus `t` with probability at most `exp (-t / M)`. -/
theorem upper_tail (loc : ∀ k ∈ K, Local (s k) (X k)) (d : (K : Set κ).PairwiseDisjoint s) {M mu t : ℝ} (M0 : 0 < M)
    (bd : ∀ k ∈ K, ∀ ω, 0 ≤ X k ω ∧ X k ω ≤ M) (mean : ∑ k ∈ K, E q (X k) ≤ mu) :
    Pr q (fun ω => 2 * mu + t ≤ ∑ k ∈ K, X k ω) ≤ exp (-(t / M)) := by
  have markov : Pr q (fun ω => 2 * mu + t ≤ ∑ k ∈ K, X k ω) ≤
      exp (-((2 * mu + t) / M)) * E q (fun ω => exp (1 / M * ∑ k ∈ K, X k ω)) := by
    rw [← E_mul_const]
    refine E_mono L fun ω => ?_
    split_ifs with h
    · rw [← exp_add]
      refine one_le_exp ?_
      have : (2 * mu + t) / M ≤ 1 / M * ∑ k ∈ K, X k ω := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right h M0.le
      linarith
    · positivity
  have each : ∀ k ∈ K, E q (fun ω => exp (1 / M * X k ω)) ≤ exp (2 / M * E q (X k)) := by
    intro k hk
    have pt : ∀ ω, exp (1 / M * X k ω) ≤ 1 + 2 / M * X k ω := by
      intro ω
      obtain ⟨a, b⟩ := bd k hk ω
      have x1 : 1 / M * X k ω ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one M0]; exact b
      have x0 : 0 ≤ 1 / M * X k ω := by
        have : 0 ≤ 1 / M := by positivity
        exact mul_nonneg this a
      have h := abs_exp_sub_one_le (x := 1 / M * X k ω) (by rw [abs_of_nonneg x0]; exact x1)
      rw [abs_of_nonneg x0] at h
      have := (le_abs_self _).trans h
      have e : 2 / M * X k ω = 2 * (1 / M * X k ω) := by ring
      linarith
    refine (E_mono L pt).trans ?_
    rw [E_add, E_const L, E_mul_const]
    have := add_one_le_exp (2 / M * E q (X k))
    linarith
  have prod : E q (fun ω => exp (1 / M * ∑ k ∈ K, X k ω)) ≤ exp (2 / M * mu) := by
    rw [mgf L loc d]
    refine (prod_le_prod₀ (fun k _ => E_nonneg L fun ω => (exp_pos _).le) each).trans ?_
    rw [← exp_sum]
    refine exp_le_exp.2 ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left mean (by positivity)
  refine markov.trans ((mul_le_mul_of_nonneg_left prod (exp_pos _).le).trans (le_of_eq ?_))
  rw [← exp_add]
  congr 1
  ring

/-- Lower tail for indicators: the sum is at most `5 mu / 7` with probability at most `exp (-mu / 30)`. -/
theorem lower_tail (loc : ∀ k ∈ K, Local (s k) (X k)) (d : (K : Set κ).PairwiseDisjoint s) {mu : ℝ}
    (mu0 : 0 ≤ mu) (bd : ∀ k ∈ K, ∀ ω, 0 ≤ X k ω ∧ X k ω ≤ 1) (mean : mu ≤ ∑ k ∈ K, E q (X k)) :
    Pr q (fun ω => ∑ k ∈ K, X k ω ≤ 5 * mu / 7) ≤ exp (-(mu / 50)) := by
  have markov : Pr q (fun ω => ∑ k ∈ K, X k ω ≤ 5 * mu / 7) ≤
      exp (1 / 4 * (5 * mu / 7)) * E q (fun ω => exp (-(1 / 4) * ∑ k ∈ K, X k ω)) := by
    rw [← E_mul_const]
    refine E_mono L fun ω => ?_
    split_ifs with h
    · rw [← exp_add]
      exact one_le_exp (by linarith)
    · positivity
  have c : exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have := add_one_le_exp (1 / 4 : ℝ)
    linarith
  have each : ∀ k ∈ K, E q (fun ω => exp (-(1 / 4) * X k ω)) ≤ exp (-(1 / 5) * E q (X k)) := by
    intro k hk
    have pt : ∀ ω, exp (-(1 / 4) * X k ω) ≤ 1 + -(1 / 5) * X k ω := by
      intro ω
      obtain ⟨a, b⟩ := bd k hk ω
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(1 / 4 : ℝ)))
        (show 0 ≤ 1 - X k ω by linarith) a (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
      rw [mul_comm]
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_left c a
      linarith
    refine (E_mono L pt).trans ?_
    rw [E_add, E_const L, E_mul_const]
    have := add_one_le_exp (-(1 / 5) * E q (X k))
    linarith
  have prod : E q (fun ω => exp (-(1 / 4) * ∑ k ∈ K, X k ω)) ≤ exp (-(1 / 5) * mu) := by
    rw [mgf L loc d]
    refine (prod_le_prod₀ (fun k _ => E_nonneg L fun ω => (exp_pos _).le) each).trans ?_
    rw [← exp_sum]
    refine exp_le_exp.2 ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonpos_left mean (by norm_num)
  refine markov.trans ((mul_le_mul_of_nonneg_left prod (exp_pos _).le).trans ?_)
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  linarith

/-! ## Existence -/

theorem exists_good {A : (ι → α) → Prop} (h : Pr q (fun ω => ¬A ω) < 1) : ∃ ω, 0 < wt q ω ∧ A ω := by
  by_contra no
  push Not at no
  have : E q (fun _ => 1) ≤ Pr q (fun ω => ¬A ω) := by
    refine sum_le_sum fun ω _ => ?_
    rcases (wt_nonneg L ω).lt_or_eq with w | w
    · simp [no ω w]
    · rw [← w, zero_mul, zero_mul]
  rw [E_one L] at this
  linarith

theorem Pr_union {κ : Type*} (s : Finset κ) (A : κ → (ι → α) → Prop) :
    Pr q (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, Pr q (A k) := by
  unfold Pr
  rw [← E_sum]
  refine E_mono L fun ω => ?_
  have nn : ∀ k ∈ s, (0 : ℝ) ≤ if A k ω then 1 else 0 := fun k _ => by split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨k, hk, a⟩ := h
    have := single_le_sum nn hk
    rwa [if_pos a] at this
  · exact sum_nonneg nn

/-! ## The local lemma -/

theorem local_lemma {κ : Type*} [DecidableEq κ] (S : Finset κ) (V : κ → Finset ι) (B : κ → (ι → α) → Prop)
    (loc : ∀ j ∈ S, ∀ ω ω', (∀ i ∈ V j, ω i = ω' i) → (B j ω ↔ B j ω'))
    (small : ∀ j ∈ S, Pr q (B j) ≤ 1 / 4)
    (dep : ∀ j ∈ S, ∑ k ∈ S.filter (fun k => ¬Disjoint (V j) (V k)), Pr q (B k) ≤ 1 / 4) :
    ∃ ω, 0 < wt q ω ∧ ∀ j ∈ S, ¬B j ω := by
  set av : Finset κ → (ι → α) → ℝ := fun T ω => if ∀ j ∈ T, ¬B j ω then 1 else 0 with hav
  set Z : Finset κ → ℝ := fun T => E q (av T) with hZ
  have av0 : ∀ T ω, 0 ≤ av T ω := fun T ω => by simp only [hav]; split_ifs <;> norm_num
  have Bloc : ∀ j ∈ S, Local (V j) fun ω => if B j ω then (1 : ℝ) else 0 := by
    intro j hj ω ω' h
    simp only [loc j hj ω ω' h]
  have avloc : ∀ T ⊆ S, Local (T.biUnion V) (av T) := by
    intro T sub ω ω' h
    have e : (∀ j ∈ T, ¬B j ω) ↔ ∀ j ∈ T, ¬B j ω' :=
      forall₂_congr fun j hj => not_congr (loc j (sub hj) ω ω' fun i hi => h i (mem_biUnion.2 ⟨j, hj, hi⟩))
    simp only [hav, e]
  have main : ∀ N : ℕ, ∀ T : Finset κ, T.card = N → T ⊆ S → 0 < Z T ∧
      ∀ j ∈ S, E q (fun ω => (if B j ω then 1 else 0) * av T ω) ≤ 2 * Pr q (B j) * Z T := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro T cT sub
      have step : ∀ j ∈ S, ∀ U : Finset κ, U.card < N → U ⊆ S → ∀ k, k ∈ S → k ∉ U →
          (0 < Z (insert k U)) := by
        intro _ _ U cU subU k kS kU
        obtain ⟨z, h⟩ := ih U.card cU U rfl subU
        have e : Z (insert k U) = Z U - E q (fun ω => (if B k ω then 1 else 0) * av U ω) := by
          have : ∀ ω, av (insert k U) ω = av U ω - (if B k ω then 1 else 0) * av U ω := by
            intro ω
            simp only [hav, forall_mem_insert]
            by_cases b : B k ω <;> simp [b]
          simp only [hZ, E]
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun ω _ => by rw [this]; ring
        have h1 := h k kS
        have h2 := small k kS
        have h3 := mul_le_mul_of_nonneg_right h2 z.le
        linarith
      have Zpos : 0 < Z T := by
        rcases T.eq_empty_or_nonempty with e | ⟨k, kT⟩
        · have : Z T = 1 := by
            simp only [hZ, hav, e]
            simpa using E_one L
          rw [this]; norm_num
        have c : (T.erase k).card < N := by rw [card_erase_of_mem kT, ← cT]; have := card_pos.2 ⟨k, kT⟩; omega
        have h := step k (sub kT) (T.erase k) c ((erase_subset _ _).trans sub) k (sub kT) (notMem_erase _ _)
        rwa [insert_erase kT] at h
      refine ⟨Zpos, fun j jS => ?_⟩
      set T1 := T.filter fun k => ¬Disjoint (V j) (V k) with hT1
      set T2 := T.filter fun k => Disjoint (V j) (V k) with hT2
      have T2S : T2 ⊆ S := (filter_subset _ _).trans sub
      -- the event is independent of `T2`
      have ind : E q (fun ω => (if B j ω then 1 else 0) * av T2 ω) = Pr q (B j) * Z T2 := by
        refine E_indep L (Bloc j jS) (avloc T2 T2S) ?_
        exact (disjoint_biUnion_right _ _ _).2 fun k hk => (mem_filter.1 hk).2
      have mono : E q (fun ω => (if B j ω then 1 else 0) * av T ω) ≤
          E q (fun ω => (if B j ω then 1 else 0) * av T2 ω) := by
        refine E_mono L fun ω => mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
        simp only [hav]
        split_ifs with a b
        · exact le_rfl
        · exact absurd (fun k hk => a k (mem_of_mem_filter _ hk)) b
        all_goals norm_num
      have Pj : 0 ≤ Pr q (B j) := E_nonneg L fun ω => by split_ifs <;> norm_num
      have half : Z T2 ≤ 2 * Z T := by
        rcases T1.eq_empty_or_nonempty with e | ⟨k0, k0T⟩
        · have : T2 = T := by
            refine filter_true_of_mem fun k hk => by_contra fun c => ?_
            have : k ∈ T1 := mem_filter.2 ⟨hk, c⟩
            rw [e] at this
            exact notMem_empty _ this
          rw [this]; linarith
        have lt : T2.card < N := by
          rw [← cT]
          refine card_lt_card ((filter_subset _ _).ssubset_of_ne fun e => ?_)
          have m : k0 ∈ T2 := by
            rw [show T2 = T from e]; exact mem_of_mem_filter _ k0T
          exact (mem_filter.1 k0T).2 (mem_filter.1 m).2
        obtain ⟨z2, h⟩ := ih T2.card lt T2 rfl T2S
        have lower : Z T2 - ∑ k ∈ T1, E q (fun ω => (if B k ω then 1 else 0) * av T2 ω) ≤ Z T := by
          rw [← E_sum]
          have : E q (av T2) ≤ E q (fun ω => av T ω + ∑ k ∈ T1, (if B k ω then 1 else 0) * av T2 ω) := by
            refine E_mono L fun ω => ?_
            have nn : ∀ k ∈ T1, (0 : ℝ) ≤ (if B k ω then 1 else 0) * av T2 ω := fun k _ =>
              mul_nonneg (by split_ifs <;> norm_num) (av0 _ _)
            by_cases a : ∀ k ∈ T2, ¬B k ω
            swap
            · have : av T2 ω = 0 := if_neg a
              rw [this]
              have := av0 T ω
              simpa using this
            have a2 : av T2 ω = 1 := if_pos a
            by_cases b : ∀ k ∈ T, ¬B k ω
            · have : av T ω = 1 := if_pos b
              rw [this, a2]
              have := sum_nonneg nn
              rw [a2] at this
              linarith
            push Not at b
            obtain ⟨k, kT, bk⟩ := b
            have k1 : k ∈ T1 := mem_filter.2 ⟨kT, fun c => a k (mem_filter.2 ⟨kT, c⟩) bk⟩
            have s1 := single_le_sum nn k1
            rw [if_pos bk, one_mul, a2] at s1
            have := av0 T ω
            rw [a2]
            linarith
          rw [E_add] at this
          simp only [hZ]
          linarith
        have s : ∑ k ∈ T1, E q (fun ω => (if B k ω then 1 else 0) * av T2 ω) ≤ 1 / 2 * Z T2 := by
          refine (sum_le_sum fun k hk => h k (sub (mem_of_mem_filter _ hk))).trans ?_
          rw [← sum_mul, ← mul_sum]
          have d : ∑ k ∈ T1, Pr q (B k) ≤ 1 / 4 := by
            refine le_trans (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ =>
              E_nonneg L fun ω => by split_ifs <;> norm_num) (dep j jS)
            exact mem_filter.2 ⟨sub (mem_of_mem_filter _ hk), (mem_filter.1 hk).2⟩
          have := mul_le_mul_of_nonneg_right d z2.le
          linarith
        linarith
      refine mono.trans (ind.le.trans ?_)
      have := mul_le_mul_of_nonneg_left half Pj
      linarith
  have z := (main S.card S rfl Subset.rfl).1
  have : Pr q (fun ω => ¬¬∀ j ∈ S, ¬B j ω) = Z S := by
    simp only [Pr, hZ, hav, not_not]
  by_contra no
  push Not at no
  have : Z S ≤ 0 := by
    refine sum_nonpos fun ω _ => ?_
    rcases (wt_nonneg L ω).lt_or_eq with w | w
    · obtain ⟨j, jS, b⟩ := no ω w
      have : av S ω = 0 := if_neg fun h => h j jS b
      rw [this, mul_zero]
    · rw [← w, zero_mul]
  linarith

end Spectrum.Prob
