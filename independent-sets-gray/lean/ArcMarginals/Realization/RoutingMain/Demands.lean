module

public import ArcMarginals.Realization.RoutingMain.General
public import ArcMarginals.Toolbox.Paths.Erase

@[expose] public section

/-!
# The two kinds of demands, and the simple paths they give
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Realization.RoutingMain

open Finset ArcMarginals Toolbox Toolbox.Skel Toolbox.Mix Toolbox.Proofs Toolbox.Paths
open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ]
  {U : κ → ι → ι → ℝ} {tr : κ → κ} {S : Finset ι} {L : ℕ}

lemma dir_mats (hU : Mats U tr) (k : κ) (e : Bool) : dir (U k) e = U (if e then k else tr k) := by
  cases e
  · funext a b
    exact (hU.transpose k a b).symm
  · rfl

/-- Type (i): a walk of `len` steps from `x` conditioned to end at `y`; each half stops `T` steps before the
other end. -/
noncomputable def bridgeDemand (hU : Mats U tr) (k : κ) {x y : ι} (hx : x ∈ S) (hy : y ∈ S) {len T l : ℕ}
    (hl : 0 < l) (hmax : ∀ s ≥ T, ∀ a b, powM (U k) s a b ≤ 2 / l)
    (hadm : 1 / (4 * (l : ℝ)) ≤ powM (U k) len x y) (hL : len ≤ L) : Demand U S L where
  Om := Fin (len + 1) → ι
  p := bridge (U k) len x y
  p_nonneg := bridge_nonneg (hU.nonneg k) _ _ _
  p_sum := bridge_sum (lt_of_lt_of_le
    (by have : (0 : ℝ) < l := by exact_mod_cast hl
        positivity) (show 1 / (4 * (l : ℝ)) ≤ _ by convert hadm)).ne'
  st e := if e then x else y
  mat e := if e then k else tr k
  live _ _ τ := τ + T ≤ len
  pos e ω τ := Toolbox.Paths.pos e ω τ
  st_mem e := by cases e <;> assumption
  pos_zero e ω h _ := by
    obtain ⟨h1, h2, -⟩ := bridge_ne h
    cases e
    · show ex (rv ω) 0 = y
      rw [ex_rv _ (Nat.zero_le _), Nat.sub_zero]; exact h2
    · exact h1
  live_le _ _ τ h := by omega
  live_mono _ _ τ q h := by omega
  step e ω τ h hl' := by
    obtain ⟨-, -, h3⟩ := bridge_ne h
    cases e
    · show U (tr k) (ex (rv ω) τ) (ex (rv ω) (τ + 1)) ≠ 0
      rw [ex_rv _ (by omega), ex_rv _ (by omega), hU.transpose]
      have h4 := h3 (len - (τ + 1)) (by omega)
      rwa [show len - (τ + 1) + 1 = len - τ by omega] at h4
    · exact h3 τ (by omega)
  one e τ φ hφ := by
    rw [← dir_mats hU k e]
    by_cases c : τ + T ≤ len
    · simp only [if_pos c]
      exact bridge_one (hU.nonneg k) hl (by convert hmax) (by convert hadm) hφ e c
    · simp only [if_neg c, mul_zero, sum_const_zero]
      refine mul_nonneg (by norm_num) (it_nonneg (fun a b => ?_) hφ _ _)
      rw [dir_mats hU]; exact hU.nonneg _ _ _
  two e τ q ψ hψ := by
    rw [← dir_mats hU k e]
    by_cases c : τ + q + T ≤ len
    · simp only [if_pos c]
      exact bridge_two (hU.nonneg k) hl (by convert hmax) (by convert hadm) hψ e c
    · simp only [if_neg c, mul_zero, sum_const_zero]
      have n : ∀ a b, 0 ≤ dir (U k) e a b := fun a b => by
        rw [dir_mats hU]; exact hU.nonneg _ _ _
      exact mul_nonneg (by norm_num) (it_nonneg n (fun v => it_nonneg n (hψ v) _ _) _ _)

/-! ## Free walks -/

lemma walkSum_one {A : ι → ι → ℝ} (row : ∀ x, ∑ y, A x y = 1) (b : ℕ) (x : ι) :
    walkSum A b (fun _ => 1) x = 1 := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    show ∑ y, A x y * walkSum A b (fun _ => 1) y = 1
    simp only [ih, mul_one]
    exact row x

lemma walkSum_at_zero {A : ι → ι → ℝ} (row : ∀ x, ∑ y, A x y = 1) (r : ℕ) (g : ι → ℝ) (w : ι) :
    walkSum A r (fun ω => g (ω 0)) w = g w := by
  rw [walkSum_head A r (fun v _ => g v) w]
  have h := walkSum_const A r (g w) (fun _ => 1) w
  rw [walkSum_one row, mul_one] at h
  simpa using h

/-- Law of the walk of `b` steps from `x`. -/
noncomputable def walkLaw (A : ι → ι → ℝ) (b : ℕ) (x : ι) (ω : Fin (b + 1) → ι) : ℝ :=
  if ω 0 = x then pathW A ω else 0

lemma walkLaw_mean (A : ι → ι → ℝ) (b : ℕ) (x : ι) (F : (ℕ → ι) → ℝ) :
    ∑ ω, walkLaw A b x ω * F (ex ω) = walkSum A b F x := by
  rw [← sum_pathW]
  exact sum_congr rfl fun ω _ => by unfold walkLaw; split_ifs <;> simp

/-- Type (ii): the ordinary walk of `len` steps from `x`; only the half `true` exists. -/
noncomputable def freeDemand (hU : Mats U tr) (k : κ) (row : ∀ a, ∑ b, U k a b = 1) {x : ι} (hx : x ∈ S)
    {len : ℕ} (hL : len ≤ L) : Demand U S L where
  Om := Fin (len + 1) → ι
  p := walkLaw (U k) len x
  p_nonneg ω := by
    unfold walkLaw pathW
    split_ifs
    exacts [prod_nonneg fun _ _ => hU.nonneg _ _ _, le_rfl]
  p_sum := by
    have h := walkLaw_mean (U k) len x (fun _ => 1)
    simp only [mul_one] at h
    rw [h, walkSum_one row]
  st _ := x
  mat _ := k
  live e _ τ := e = true ∧ τ ≤ len
  pos _ ω τ := ex ω τ
  st_mem _ := hx
  pos_zero _ ω h _ := by
    unfold walkLaw at h
    split_ifs at h with c
    · show ω ⟨min 0 len, _⟩ = x
      rw [← c]; exact congrArg ω (Fin.ext (by simp))
    · exact absurd rfl h
  live_le _ _ τ h := h.2.trans hL
  live_mono _ _ τ q h := ⟨h.1, by have := h.2; omega⟩
  step _ ω τ h hl := by
    unfold walkLaw at h
    split_ifs at h with c
    · have hs : τ < len := by have := hl.2; omega
      intro h0
      refine h (prod_eq_zero (mem_univ (⟨τ, hs⟩ : Fin len)) ?_)
      have e1 : ex ω τ = ω (Fin.castSucc ⟨τ, hs⟩) := by
        unfold ex; congr 1; ext; simp; omega
      have e2 : ex ω (τ + 1) = ω (Fin.succ ⟨τ, hs⟩) := by
        unfold ex; congr 1; ext; simp; omega
      rw [← e1, ← e2]; exact h0
    · exact absurd rfl h
  one e τ φ hφ := by
    have n0 : 0 ≤ iterP (U k) τ φ x := it_nonneg (hU.nonneg k) hφ _ _
    by_cases c : e = true ∧ τ ≤ len
    · simp only [if_pos c]
      obtain ⟨r, hr⟩ : ∃ r, len = τ + r := ⟨len - τ, by have := c.2; omega⟩
      have h : ∑ ω, walkLaw (U k) len x ω * φ (ex ω τ) = iterP (U k) τ φ x := by
        rw [walkLaw_mean (U k) len x (fun ω => φ (ω τ)), hr]
        refine (walkSum_shift (U k) τ r (fun ω => φ (ω 0)) x).trans ?_
        exact congrArg (fun f => iterP (U k) τ f x) (funext fun w => walkSum_at_zero row r φ w)
      rw [h]; linarith
    · simp only [if_neg c, mul_zero, sum_const_zero]
      exact mul_nonneg (by norm_num) n0
  two e τ q ψ hψ := by
    have n0 : 0 ≤ iterP (U k) τ (fun v => iterP (U k) q (ψ v) v) x :=
      it_nonneg (hU.nonneg k) (fun v => it_nonneg (hU.nonneg k) (hψ v) _ _) _ _
    by_cases c : e = true ∧ τ + q ≤ len
    · simp only [if_pos c]
      obtain ⟨r, hr⟩ : ∃ r, len = τ + (q + r) := ⟨len - τ - q, by have := c.2; omega⟩
      have h : ∑ ω, walkLaw (U k) len x ω * ψ (ex ω τ) (ex ω (τ + q)) =
          iterP (U k) τ (fun v => iterP (U k) q (ψ v) v) x := by
        rw [walkLaw_mean (U k) len x (fun ω => ψ (ω τ) (ω (τ + q))), hr]
        refine (walkSum_shift (U k) τ (q + r) (fun ω => ψ (ω 0) (ω q)) x).trans ?_
        refine congrArg (fun f => iterP (U k) τ f x) (funext fun v => ?_)
        rw [walkSum_head (U k) (q + r) (fun v ω => ψ v (ω q)) v]
        refine (walkSum_shift (U k) q r (fun ω => ψ v (ω 0)) v).trans ?_
        exact congrArg (fun f => iterP (U k) q f v) (funext fun w => walkSum_at_zero row r (ψ v) w)
      rw [h]; linarith
    · simp only [if_neg c, mul_zero, sum_const_zero]
      exact mul_nonneg (by norm_num) n0

/-! ## The paths -/

variable {BS : Finset ι} {N : ι → ι → Prop} {J μ : ℕ} {Δ : Type} [Fintype Δ] {Q : Δ → Demand U S L}

/-- A simple path of the support with given ends, inside a set of points. -/
structure PathIn (A : ι → ι → ℝ) (x y : ι) (V : Finset ι) (p : List ι) : Prop where
  head : p.head? = some x
  last : p.getLast? = some y
  nodup : p.Nodup
  chain : p.IsChain fun a b => A a b ≠ 0
  sub : ∀ z ∈ p, z ∈ V

lemma pathIn_of_walk (A : ι → ι → ℝ) (b : ℕ) (f : ℕ → ι) (V : Finset ι) (h : ∀ s < b, A (f s) (f (s + 1)) ≠ 0)
    (hV : ∀ s ≤ b, f s ∈ V) : ∃ p, PathIn A (f 0) (f b) V p := by
  obtain ⟨p, h1, h2, h3, h4, h5⟩ := Toolbox.Paths.erase (fun a c => A a c ≠ 0) b f h
  refine ⟨p, h1, h2, h3, h4, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hz
  obtain ⟨s, hs, e, -⟩ := h5 m z hm
  exact e ▸ hV s hs

theorem bridge_path (hU : Mats U tr) (k : κ) {x y : ι} (hx : x ∈ S) (hy : y ∈ S) {len T l : ℕ}
    (hl : 0 < l) (hmax : ∀ s ≥ T, ∀ a b, powM (U k) s a b ≤ 2 / l)
    (hadm : 1 / (4 * (l : ℝ)) ≤ powM (U k) len x y) (hL : len ≤ L) (hT : 2 * T ≤ len)
    (ω : ∀ i, (Q i).Om) (h : Success Q BS N J μ ω) (i : Δ)
    (hi : Q i = bridgeDemand hU k hx hy hl hmax hadm hL) : ∃ p, PathIn (U k) x y (pts Q ω i) p := by
  have key : ∀ (D : Demand U S L) (ω : D.Om), D = bridgeDemand hU k hx hy hl hmax hadm hL → D.p ω ≠ 0 →
      ∀ V : Finset ι, (∀ e τ, D.live e ω τ → D.pos e ω τ ∈ V) → ∃ p, PathIn (U k) x y V p := by
    rintro D ω rfl hp V hV
    obtain ⟨h1, h2, h3⟩ := bridge_ne (ω := (ω : Fin (len + 1) → ι)) hp
    have vis : ∀ s ≤ len, ex (ω : Fin (len + 1) → ι) s ∈ V := by
      intro s hs
      by_cases c : s + T ≤ len
      · exact hV true s c
      · have m : ex (rv (ω : Fin (len + 1) → ι)) (len - s) ∈ V :=
          hV false (len - s) (show len - s + T ≤ len by omega)
        have e := ex_rv (ω : Fin (len + 1) → ι) (s := len - s) (Nat.sub_le _ _)
        rw [Nat.sub_sub_self hs] at e
        exact (congrArg (· ∈ V) e).mp m
    have p := pathIn_of_walk (U k) len (ex (ω : Fin (len + 1) → ι)) V h3 vis
    rwa [h1, h2] at p
  exact key (Q i) (ω i) hi (h.pos_prob i) _ fun e τ l => (mem_pts Q).2 ⟨e, τ, l, rfl⟩

/-- A free walk gives a path from `x` whose other end is at distance more than `J` from `S`. -/
theorem free_path (hU : Mats U tr) (k : κ) (row : ∀ a, ∑ b, U k a b = 1) {x : ι} (hx : x ∈ S) {len : ℕ}
    (hL : len ≤ L) (hJ : J ≤ len) (ω : ∀ i, (Q i).Om) (h : Success Q BS N J μ ω) (i : Δ)
    (hi : Q i = freeDemand hU k row hx hL) :
    ∃ y p, PathIn (U k) x y (pts Q ω i) p ∧ y ∉ BS := by
  have key : ∀ (D : Demand U S L) (ω : D.Om), D = freeDemand hU k row hx hL → D.p ω ≠ 0 →
      ∀ V : Finset ι, (∀ e τ, D.live e ω τ → D.pos e ω τ ∈ V) →
        (∀ e τ, D.live e ω τ → D.pos e ω τ ∈ BS → τ < J) → ∃ y p, PathIn (U k) x y V p ∧ y ∉ BS := by
    rintro D ω rfl hp V hV far
    have h1 : ex (ω : Fin (len + 1) → ι) 0 = x := (freeDemand hU k row hx hL).pos_zero true ω hp
      ⟨rfl, Nat.zero_le _⟩
    have h3 : ∀ s < len, U k (ex (ω : Fin (len + 1) → ι) s) (ex (ω : Fin (len + 1) → ι) (s + 1)) ≠ 0 :=
      fun s hs => (freeDemand hU k row hx hL).step true ω s hp ⟨rfl, hs⟩
    obtain ⟨p, hp'⟩ := pathIn_of_walk (U k) len (ex (ω : Fin (len + 1) → ι)) V h3
      fun s hs => hV true s ⟨rfl, hs⟩
    rw [h1] at hp'
    refine ⟨_, p, hp', fun c => ?_⟩
    have := far true len ⟨rfl, le_rfl⟩ c
    omega
  exact key (Q i) (ω i) hi (h.pos_prob i) _ (fun e τ l => (mem_pts Q).2 ⟨e, τ, l, rfl⟩)
    fun e τ l c => h.near_BS l c

end Realization.RoutingMain
