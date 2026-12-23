module

public import RuskeySavage.Foundations

@[expose] public section

/-!
# A law on the subsets of a forest with prescribed local laws

`F` is a loopless acyclic set of edges. At every vertex `v` a law `P v` on the subsets of the edges at `v` is
given, such that each edge `e` at `v` is taken with probability `x e`. Then the weight
`∏_v P_v(S ∩ δv) / ∏_e x_e^{[e ∈ S]} (1 - x_e)^{[e ∉ S]}` is a probability on the subsets `S` of `F` whose
trace at every vertex has the law `P v`. This is the law of the selection in one tree, without rooting.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset RuskeySavage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `F` at `v`. -/
def inc (F : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) := F.filter fun e => v ∈ e

lemma mem_inc {F : Finset (Sym2 V)} {v : V} {e : Sym2 V} : e ∈ inc F v ↔ e ∈ F ∧ v ∈ e := mem_filter

/-- Local laws at the vertices of `F` with marginals `x`. -/
structure LocalFamily (F : Finset (Sym2 V)) (x : Sym2 V → ℝ) (P : V → Finset (Sym2 V) → ℝ) : Prop where
  nonneg : ∀ v T, 0 ≤ P v T
  sum : ∀ v, ∑ T ∈ (inc F v).powerset, P v T = 1
  marg : ∀ v, ∀ e ∈ inc F v, ∑ T ∈ (inc F v).powerset, (if e ∈ T then P v T else 0) = x e

/-- The probability that an edge is in the state `b`. -/
def edgeP (x : Sym2 V → ℝ) (e : Sym2 V) (b : Prop) [Decidable b] : ℝ := if b then x e else 1 - x e

/-- The weight of the subset `S`. -/
noncomputable def fweight (F : Finset (Sym2 V)) (x : Sym2 V → ℝ) (P : V → Finset (Sym2 V) → ℝ)
    (S : Finset (Sym2 V)) : ℝ :=
  (∏ v, P v (S ∩ inc F v)) / ∏ e ∈ F, edgeP x e (e ∈ S)

/-- At a leaf the local law is that of its single edge. -/
lemma leaf_values {F : Finset (Sym2 V)} {x : Sym2 V → ℝ} {P : V → Finset (Sym2 V) → ℝ}
    (h : LocalFamily F x P) {l : V} {e : Sym2 V} (hl : inc F l = {e}) :
    P l {e} = x e ∧ P l ∅ = 1 - x e := by
  have hp : ({e} : Finset (Sym2 V)).powerset = {∅, {e}} := by
    rw [← insert_empty_eq, powerset_insert]; rfl
  have h1 := h.sum l
  have h2 := h.marg l e (by rw [hl]; exact mem_singleton_self e)
  rw [hl, hp, sum_pair (singleton_ne_empty e).symm] at h1 h2
  simp only [notMem_empty, if_false, mem_singleton, if_true, zero_add] at h2
  exact ⟨h2, by linarith⟩

theorem forest_local {x : Sym2 V → ℝ} :
    ∀ (F : Finset (Sym2 V)), IsLoopless F → IsAcyc F → ∀ (P : V → Finset (Sym2 V) → ℝ),
      LocalFamily F x P → ∀ (v : V) (h : Finset (Sym2 V) → ℝ),
      ∑ S ∈ F.powerset, fweight F x P S * h (S ∩ inc F v) =
        ∑ T ∈ (inc F v).powerset, P v T * h T := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hloop hac P hP v h
    rcases F.eq_empty_or_nonempty with rfl | hne
    · have e0 : ∀ u, inc (∅ : Finset (Sym2 V)) u = ∅ := fun u => by simp [inc]
      have p1 : ∀ u, P u ∅ = 1 := fun u => by
        have := hP.sum u
        rwa [e0, powerset_empty, sum_singleton] at this
      simp [fweight, e0, p1]
    -- a leaf `l` with its edge `e = s(l, w)`
    obtain ⟨l, hl⟩ := hac F Subset.rfl hne
    obtain ⟨e, he⟩ := card_eq_one.1 (show (inc F l).card = 1 from hl)
    have heF : e ∈ F := (mem_inc.1 (he ▸ mem_singleton_self e)).1
    have hle : l ∈ e := (mem_inc.1 (he ▸ mem_singleton_self e)).2
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hle
    have hlw : l ≠ w := fun q => hloop e heF (by rw [hw, q]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hwe : w ∈ e := by rw [hw]; exact Sym2.mem_mk_right _ _
    set F' := F.erase e with hF'
    have inc' : ∀ u, inc F' u = (inc F u).erase e := fun u => by
      unfold inc; rw [hF', filter_erase]
    have l0 : inc F' l = ∅ := by rw [inc', he]; simp
    have other : ∀ u, u ≠ l → u ≠ w → inc F' u = inc F u := by
      intro u h1 h2
      rw [inc', erase_eq_of_notMem]
      intro q
      have := (mem_inc.1 q).2
      rw [hw, Sym2.mem_iff] at this
      rcases this with a | a
      exacts [h1 a, h2 a]
    have ew : e ∈ inc F w := mem_inc.2 ⟨heF, hwe⟩
    have incw : inc F w = insert e (inc F' w) := by rw [inc', insert_erase ew]
    have enw : e ∉ inc F' w := by rw [inc']; exact notMem_erase _ _
    set P' : V → Finset (Sym2 V) → ℝ := fun u T =>
      if u = w then P w T + P w (insert e T) else if u = l then (if T = ∅ then 1 else 0) else P u T
      with hP'
    have P'w : ∀ T, P' w T = P w T + P w (insert e T) := fun T => by simp [hP']
    have P'l : ∀ T, P' l T = if T = ∅ then 1 else 0 := fun T => by simp [hP', hlw]
    have P'o : ∀ u, u ≠ l → u ≠ w → ∀ T, P' u T = P u T := fun u h1 h2 T => by simp [hP', h1, h2]
    have sumw : ∀ g : Finset (Sym2 V) → ℝ, ∑ T ∈ (inc F w).powerset, g T =
        ∑ T ∈ (inc F' w).powerset, (g T + g (insert e T)) := by
      intro g
      rw [incw, sum_powerset_insert enw, sum_add_distrib]
    have hfam : LocalFamily F' x P' := by
      refine ⟨fun u T => ?_, fun u => ?_, fun u f hf => ?_⟩
      · simp only [hP']
        split_ifs
        exacts [add_nonneg (hP.nonneg _ _) (hP.nonneg _ _), zero_le_one, le_rfl, hP.nonneg _ _]
      · rcases eq_or_ne u w with rfl | hu
        · simp only [P'w]
          rw [← sumw]; exact hP.sum u
        rcases eq_or_ne u l with rfl | hu'
        · simp [l0, P'l]
        rw [other u hu' hu]
        simp only [P'o u hu' hu]
        exact hP.sum u
      · rcases eq_or_ne u w with rfl | hu
        · have hfe : f ≠ e := fun q => enw (q ▸ hf)
          have hf' : f ∈ inc F u := by rw [inc'] at hf; exact mem_of_mem_erase hf
          rw [← hP.marg u f hf', sumw]
          refine sum_congr rfl fun T _ => ?_
          simp only [P'w, mem_insert, hfe, false_or]
          split_ifs <;> simp
        rcases eq_or_ne u l with rfl | hu'
        · rw [l0] at hf; exact absurd hf (notMem_empty f)
        rw [other u hu' hu] at hf ⊢
        simp only [P'o u hu' hu]
        exact hP.marg u f hf
    have key := ih F' (erase_ssubset heF) (fun f hf => hloop f (mem_of_mem_erase hf))
      (hac.mono (erase_subset _ _)) P' hfam
    -- splitting on the state of `e`
    have split : ∀ g : Finset (Sym2 V) → ℝ,
        ∑ S ∈ F.powerset, g S = ∑ S ∈ F'.powerset, (g S + g (insert e S)) := by
      intro g
      conv_lhs => rw [← insert_erase heF]
      rw [sum_powerset_insert (notMem_erase e F), sum_add_distrib]
    obtain ⟨leaf1, leaf0⟩ := leaf_values hP he
    set r : Bool → Finset (Sym2 V) → ℝ := fun i T =>
      P w (if i then insert e T else T) / P' w T with hr
    have fact : ∀ S ∈ F'.powerset,
        fweight F x P S = fweight F' x P' S * r false (S ∩ inc F' w) ∧
        fweight F x P (insert e S) = fweight F' x P' S * r true (S ∩ inc F' w) := by
      intro S hS
      rw [mem_powerset] at hS
      have heS : e ∉ S := fun q => notMem_erase e F (hS q)
      have D : ∀ S' : Finset (Sym2 V), (∀ f ∈ F', (f ∈ S' ↔ f ∈ S)) →
          ∏ f ∈ F, edgeP x f (f ∈ S') = edgeP x e (e ∈ S') * ∏ f ∈ F', edgeP x f (f ∈ S) := by
        intro S' hag
        rw [← mul_prod_erase F _ heF, ← hF']
        congr 1
        refine prod_congr rfl fun f hf => ?_
        unfold edgeP
        by_cases q : f ∈ S
        · rw [if_pos q, if_pos ((hag f hf).2 q)]
        · rw [if_neg q, if_neg fun a => q ((hag f hf).1 a)]
      set R := ∏ u ∈ (univ.erase w).erase l, P u (S ∩ inc F u) with hR
      have split3 : ∀ f : V → ℝ, ∏ u, f u = f w * (f l * ∏ u ∈ (univ.erase w).erase l, f u) := by
        intro f
        rw [← mul_prod_erase univ f (mem_univ w), ← mul_prod_erase (univ.erase w) f
          (mem_erase.2 ⟨hlw, mem_univ l⟩)]
      have restP' : ∏ u, P' u (S ∩ inc F' u) = P' w (S ∩ inc F' w) * R := by
        rw [split3 (fun u => P' u (S ∩ inc F' u))]
        rw [l0, inter_empty, P'l, if_pos rfl, one_mul]
        congr 1
        refine prod_congr rfl fun u hu => ?_
        rw [mem_erase, mem_erase] at hu
        rw [other u hu.1 hu.2.1, P'o u hu.1 hu.2.1]
      have inter_inc : S ∩ inc F w = S ∩ inc F' w := by
        rw [incw, inter_insert_of_notMem heS]
      have inter_inc' : (insert e S) ∩ inc F w = insert e (S ∩ inc F' w) := by
        rw [incw, ← insert_inter_distrib]
      have l1 : S ∩ inc F l = ∅ := by
        rw [he]; exact inter_singleton_of_notMem heS
      have l2 : (insert e S) ∩ inc F l = {e} := by
        rw [he, inter_singleton_of_mem (mem_insert_self _ _)]
      have N0 : ∏ u, P u (S ∩ inc F u) = P w (S ∩ inc F' w) * ((1 - x e) * R) := by
        rw [split3 (fun u => P u (S ∩ inc F u))]
        rw [inter_inc, l1, leaf0, hR]
      have N1 : ∏ u, P u ((insert e S) ∩ inc F u) =
          P w (insert e (S ∩ inc F' w)) * (x e * R) := by
        rw [split3 (fun u => P u ((insert e S) ∩ inc F u))]
        rw [inter_inc', l2, leaf1]
        congr 2
        refine prod_congr rfl fun u hu => ?_
        rw [mem_erase, mem_erase] at hu
        congr 1
        rw [← other u hu.1 hu.2.1, insert_inter_of_notMem]
        intro q
        exact notMem_erase e F (mem_inc.1 q).1
      -- the factor `x_e` or `1 - x_e` of the leaf cancels that of the edge
      set T := S ∩ inc F' w with hT
      have Tsub : T ∈ (inc F' w).powerset := mem_powerset.2 inter_subset_right
      have zero_q : ∀ i : Bool, edgeP x e (i = true) = 0 → P w (if i then insert e T else T) = 0 := by
        intro i hz
        have msum := hP.marg w e ew
        have tsum := hP.sum w
        rw [sumw] at msum tsum
        have m1 : ∑ T ∈ (inc F' w).powerset, P w (insert e T) = x e := by
          rw [← msum]
          refine sum_congr rfl fun U hU => ?_
          have : e ∉ U := fun q => enw (mem_powerset.1 hU q)
          simp [this]
        cases i
        · have h1 : x e = 1 := by
            simp [edgeP] at hz; linarith
          have m0 : ∑ T ∈ (inc F' w).powerset, P w T = 0 := by
            rw [sum_add_distrib, m1] at tsum; linarith
          simpa using (sum_eq_zero_iff_of_nonneg fun U _ => hP.nonneg _ _).1 m0 T Tsub
        · have h0 : x e = 0 := by simpa [edgeP] using hz
          rw [h0] at m1
          simpa using (sum_eq_zero_iff_of_nonneg fun U _ => hP.nonneg _ _).1 m1 T Tsub
      have main : ∀ i : Bool, P w (if i then insert e T else T) * (edgeP x e (i = true) * R) /
            (edgeP x e (i = true) * ∏ f ∈ F', edgeP x f (f ∈ S)) =
          (P' w T * R / ∏ f ∈ F', edgeP x f (f ∈ S)) * r i T := by
        intro i
        have lhs : P w (if i then insert e T else T) * (edgeP x e (i = true) * R) /
            (edgeP x e (i = true) * ∏ f ∈ F', edgeP x f (f ∈ S)) =
            P w (if i then insert e T else T) * R / ∏ f ∈ F', edgeP x f (f ∈ S) := by
          rcases eq_or_ne (edgeP x e (i = true)) 0 with hz | hz
          · rw [zero_q i hz]; simp
          · rw [mul_left_comm, mul_div_mul_left _ _ hz]
        have rhs : P' w T * r i T = P w (if i then insert e T else T) := by
          simp only [hr]
          rcases eq_or_ne (P' w T) 0 with hz | hz
          · rw [hz, zero_mul]
            rw [P'w] at hz
            have a := hP.nonneg w T
            have b := hP.nonneg w (insert e T)
            cases i <;> simp <;> linarith
          · rw [mul_div_cancel₀ _ hz]
        rw [lhs, ← rhs]; ring
      constructor
      · unfold fweight
        rw [N0, D S (fun _ _ => Iff.rfl), restP']
        have := main false
        simpa [edgeP, heS] using this
      · unfold fweight
        rw [N1, D (insert e S) (fun f hf => by
          rw [mem_insert, or_iff_right]; exact (mem_erase.1 hf).1), restP']
        have := main true
        simpa [edgeP] using this
    -- conclusion
    have rsum : ∀ S, fweight F' x P' S * (r false (S ∩ inc F' w) + r true (S ∩ inc F' w)) =
        fweight F' x P' S := by
      intro S
      rcases eq_or_ne (P' w (S ∩ inc F' w)) 0 with hz | hz
      · have : fweight F' x P' S = 0 := by
          unfold fweight
          rw [prod_eq_zero (mem_univ w) hz, zero_div]
        rw [this, zero_mul]
      · have : r false (S ∩ inc F' w) + r true (S ∩ inc F' w) = 1 := by
          simp only [hr, Bool.false_eq_true, if_false, if_true]
          rw [← add_div, ← P'w, div_self hz]
        rw [this, mul_one]
    rw [split]
    rcases eq_or_ne v l with rfl | hvl
    · have step : ∀ S ∈ F'.powerset,
          fweight F x P S * h (S ∩ inc F v) + fweight F x P (insert e S) * h (insert e S ∩ inc F v) =
          fweight F' x P' S * (fun T => r false T * h ∅ + r true T * h {e}) (S ∩ inc F' w) := by
        intro S hS
        have heS : e ∉ S := fun q => notMem_erase e F (mem_powerset.1 hS q)
        rw [(fact S hS).1, (fact S hS).2, he, inter_singleton_of_notMem heS,
          inter_singleton_of_mem (mem_insert_self _ _)]
        ring
      rw [sum_congr rfl step, key w (fun T => r false T * h ∅ + r true T * h {e}), he,
        show ({e} : Finset (Sym2 V)).powerset = {∅, {e}} by rw [← insert_empty_eq, powerset_insert]; rfl,
        sum_pair (singleton_ne_empty e).symm, leaf0, leaf1]
      have pr : ∀ i : Bool, ∀ T, P' w T * r i T = P w (if i then insert e T else T) := by
        intro i T
        simp only [hr]
        rcases eq_or_ne (P' w T) 0 with hz | hz
        · rw [hz, zero_mul]
          rw [P'w] at hz
          have a := hP.nonneg w T
          have b := hP.nonneg w (insert e T)
          cases i <;> simp <;> linarith
        · rw [mul_div_cancel₀ _ hz]
      have step2 : ∀ T, P' w T * (r false T * h ∅ + r true T * h {e}) =
          P w T * h ∅ + P w (insert e T) * h {e} := by
        intro T
        have a := pr false T
        have b := pr true T
        simp only [Bool.false_eq_true, if_false, if_true] at a b
        rw [← a, ← b]; ring
      simp_rw [step2]
      have msum := hP.marg w e ew
      have tsum := hP.sum w
      rw [sumw] at msum tsum
      have m1 : ∑ T ∈ (inc F' w).powerset, P w (insert e T) = x e := by
        rw [← msum]
        refine sum_congr rfl fun U hU => ?_
        have : e ∉ U := fun q => enw (mem_powerset.1 hU q)
        simp [this]
      have m0 : ∑ T ∈ (inc F' w).powerset, P w T = 1 - x e := by
        rw [sum_add_distrib, m1] at tsum; linarith
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, m0, m1]
    rcases eq_or_ne v w with rfl | hvw
    · have step : ∀ S ∈ F'.powerset,
          fweight F x P S * h (S ∩ inc F v) + fweight F x P (insert e S) * h (insert e S ∩ inc F v) =
          fweight F' x P' S * (fun T => r false T * h T + r true T * h (insert e T)) (S ∩ inc F' v) := by
        intro S hS
        have heS : e ∉ S := fun q => notMem_erase e F (mem_powerset.1 hS q)
        rw [(fact S hS).1, (fact S hS).2, incw, inter_insert_of_notMem heS, ← insert_inter_distrib]
        ring
      rw [sum_congr rfl step, key v (fun T => r false T * h T + r true T * h (insert e T)), sumw]
      refine sum_congr rfl fun T _ => ?_
      have pr : ∀ i : Bool, P' v T * r i T = P v (if i then insert e T else T) := by
        intro i
        simp only [hr]
        rcases eq_or_ne (P' v T) 0 with hz | hz
        · rw [hz, zero_mul]
          rw [P'w] at hz
          have a := hP.nonneg v T
          have b := hP.nonneg v (insert e T)
          cases i <;> simp <;> linarith
        · rw [mul_div_cancel₀ _ hz]
      have a := pr false
      have b := pr true
      simp only [Bool.false_eq_true, if_false, if_true] at a b
      rw [← a, ← b]; ring
    · have step : ∀ S ∈ F'.powerset,
          fweight F x P S * h (S ∩ inc F v) + fweight F x P (insert e S) * h (insert e S ∩ inc F v) =
          fweight F' x P' S * h (S ∩ inc F' v) := by
        intro S hS
        have ne : e ∉ inc F v := by
          intro q
          have := (mem_inc.1 q).2
          rw [hw, Sym2.mem_iff] at this
          rcases this with a | a
          exacts [hvl a, hvw a]
        rw [(fact S hS).1, (fact S hS).2, insert_inter_of_notMem ne, other v hvl hvw]
        conv_rhs => rw [← rsum S]
        ring
      rw [sum_congr rfl step, key v h, other v hvl hvw]
      simp only [P'o v hvl hvw]

/-- The total mass is one. -/
theorem fweight_sum {F : Finset (Sym2 V)} {x : Sym2 V → ℝ} {P : V → Finset (Sym2 V) → ℝ}
    (hl : IsLoopless F) (ha : IsAcyc F) (hP : LocalFamily F x P) :
    ∑ S ∈ F.powerset, fweight F x P S = 1 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · have e0 : ∀ u, inc (∅ : Finset (Sym2 V)) u = ∅ := fun u => by simp [inc]
    have p1 : ∀ u, P u ∅ = 1 := fun u => by
      have := hP.sum u
      rwa [e0, powerset_empty, sum_singleton] at this
    simp [fweight, e0, p1]
  · induction e using Sym2.ind with
    | h a b =>
      have := forest_local F hl ha P hP a (fun _ => 1)
      simp only [mul_one] at this
      rw [this, hP.sum]

end Combined.Draw
