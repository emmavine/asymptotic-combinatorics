module

public import RuskeySavage.Foundations.Averaging
public import RuskeySavage.Foundations.FiniteProbability
public import RuskeySavage.Foundations.ProbabilityAndBalls

@[expose] public section

/-!
# The Lovász local lemma
-/

open Finset Real

noncomputable section

namespace RuskeySavage

namespace LocalLemma

variable (P : FinProd) {E : Type} [DecidableEq E] (A : E → P.Outcome → Prop)

def avoid (S : Finset E) (ω : P.Outcome) : Prop := ∀ e ∈ S, ¬A e ω

def q (S : Finset E) : ℝ := P.prob (avoid P A S)

omit [DecidableEq E] in
lemma q_empty : q P A ∅ = 1 := by
  classical
  simp [q, FinProd.prob, avoid, P.sum_weight]

lemma q_insert (S : Finset E) (e : E) :
    q P A (insert e S) + P.prob (fun ω => A e ω ∧ avoid P A S ω) = q P A S := by
  classical
  unfold q
  rw [P.prob_eq, P.prob_eq, P.prob_eq, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  have hi : avoid P A (insert e S) ω ↔ ¬A e ω ∧ avoid P A S ω := by simp [avoid]
  by_cases h : A e ω <;> by_cases ht : avoid P A S ω <;> simp [hi, h, ht]

lemma chain {x : E → ℝ} (hx : ∀ i, x i < 1) {S : Finset E}
    (hi : ∀ T ⊂ S, ∀ e ∉ T, (1-x e) * q P A T ≤ q P A (insert e T))
    (B T : Finset E) (hs : B ∪ T ⊆ S) (hd : Disjoint B T) :
    (∏ i ∈ B, (1 - x i)) * q P A T ≤ q P A (B ∪ T) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B he ih =>
    rw [prod_insert he, insert_union, mul_assoc]
    rw [insert_union] at hs
    rw [Finset.disjoint_insert_left] at hd
    have hn : e ∉ B ∪ T := by simp [he, hd.1]
    have hlt : B ∪ T ⊂ S := ssubset_iff.mpr ⟨e, hn, hs⟩
    exact (mul_le_mul_of_nonneg_left (ih hlt.1 hd.2) (sub_nonneg.mpr (hx e).le)).trans
      (hi _ hlt _ hn)

variable [Fintype E] (dep : E → Finset P.ι)

def neighbors (e : E) :=
  univ.filter (fun f => f ≠ e ∧ ¬ Disjoint (dep e) (dep f))

omit [DecidableEq E] [Fintype E] in
lemma avoid_dep (ha : ∀ e, P.DependsOn (A e) (dep e)) (S : Finset E) :
    P.DependsOn (avoid P A S) ↑(S.biUnion dep) := by
  intro ω η h
  have he (e) (he : e ∈ S) : A e ω = A e η :=
    ha e _ _ fun i hi => h i (mem_biUnion.mpr ⟨e, he, hi⟩)
  exact propext (forall_congr' fun e => forall_congr' fun he' => by rw [he e he'])

lemma step (ha : ∀ e, P.DependsOn (A e) (dep e)) (x : E → ℝ)
    (hx : ∀ e, x e ∈ Set.Ico (0:ℝ) 1)
    (hp : ∀ e, P.prob (A e) ≤ x e * ∏ f ∈ neighbors P dep e, (1 - x f))
    (S : Finset E) (e : E) (he : e ∉ S) :
    (1-x e) * q P A S ≤ q P A (insert e S) := by
  induction S using Finset.strongInductionOn generalizing e with
  | _ S ih =>
    let N := neighbors P dep e
    let B := S ∩ N
    let T := S \ N
    have hut : B ∪ T = S := by rw [union_comm]; exact sdiff_union_inter _ _
    have hbt : Disjoint B T := disjoint_left.mpr fun _ hb ht =>
      (mem_sdiff.mp ht).2 (mem_inter.mp hb).2
    have ht : Disjoint (dep e) (T.biUnion dep) := by
      rw [disjoint_biUnion_right]
      intro f hf
      obtain ⟨hf, hfn⟩ := mem_sdiff.mp hf
      by_contra hn
      exact hfn (mem_filter.mpr ⟨mem_univ _, fun h => he (h ▸ hf), hn⟩)
    have hsmall : P.prob (fun ω => A e ω ∧ avoid P A S ω) ≤
        P.prob (A e) * q P A T := by
      rw [q, ← P.prob_independent (ha e) (avoid_dep P A dep ha T) ht]
      exact P.prob_mono fun ω h => ⟨h.1, fun f hf => h.2 f (mem_sdiff.mp hf).1⟩
    have hchain := chain P A (fun f => (hx f).2) (S := S) ih B T hut.subset hbt
    rw [hut] at hchain
    have hx' (f) : 0 ≤ 1 - x f := sub_nonneg.mpr (hx f).2.le
    have hprod : ∏ f ∈ N, (1-x f) ≤ ∏ f ∈ B, (1-x f) := by
      exact prod_le_prod_of_subset_of_le_one₀ inter_subset_right
        (fun f _ => hx' f) (fun f _ _ => sub_le_self _ (hx f).1)
    have hbd : P.prob (fun ω => A e ω ∧ avoid P A S ω) ≤ x e * q P A S := by
      refine hsmall.trans ?_
      refine (mul_le_mul_of_nonneg_right ((hp e).trans
        (mul_le_mul_of_nonneg_left hprod (hx e).1)) (P.prob_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hchain (hx e).1
    linarith [q_insert P A S e]

/-- **Lovász local lemma**, asymmetric form: if the events satisfy the usual condition, then with positive probability
none of them occurs. -/
theorem asymmetric (ha : ∀ e, P.DependsOn (A e) (dep e)) (x : E → ℝ)
    (hx : ∀ e, x e ∈ Set.Ico (0:ℝ) 1)
    (hp : ∀ e, P.prob (A e) ≤ x e * ∏ f ∈ neighbors P dep e, (1 - x f))
    (S : Finset E) :
    ∏ e ∈ S, (1-x e) ≤ P.prob (fun ω => ∀ e ∈ S, ¬A e ω) := by
  have h := chain P A (fun e => (hx e).2) (S := S)
    (fun T _ => step P A dep ha x hx hp T) S ∅ (by simp) (by simp)
  rwa [q_empty, mul_one, union_empty] at h

end LocalLemma

end RuskeySavage
