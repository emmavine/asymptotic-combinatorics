module

public import Decomp.Prob.Space
public import Decomp.Color.Propagation

@[expose] public section

/-!
# Growing sequences of arcs

A sequence of different arcs grows from `(x, c)` if the first one contains `x` and proposes `c`, and if each other one is in conflict
with a previous one. (Lists are written with the last arc at the head.) `weight_all` and `weight_hit` bound the sum of the
probabilities over all sequences of a given length, and over those which touch another vertex `y`: the second one is smaller by
a factor `1 / p`, because at most two arcs lead from a given arc to `y`.
-/

noncomputable section

namespace Decomp.Color

open Finset Function ArcMarginals Decomp.Prob

variable {V E κ : Type}

/-- Growing sequences, the last arc at the head. -/
def Grow (G : OGraph V E) (W : E → κ → Prop) (x : V) (c : κ) : List E → Prop
  | [] => False
  | s :: T => (T = [] ∧ G.Inc s x ∧ W s c) ∨ (Grow G W x c T ∧ s ∉ T ∧ ∃ u ∈ T, Conf G W s u)

/-- The sequence touches `y`. -/
def Hits (G : OGraph V E) (y : V) (S : List E) : Prop := ∃ s ∈ S, G.Inc s y

variable {G : OGraph V E}

lemma grow_congr {W W' : E → κ → Prop} {x : V} {c : κ} {T : List E} (h : ∀ u ∈ T, ∀ d, W u d ↔ W' u d) :
    Grow G W x c T ↔ Grow G W' x c T := by
  induction T with
  | nil => exact Iff.rfl
  | cons s T ih =>
    have h1 := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h2 := h s List.mem_cons_self
    have h3 : (∃ u ∈ T, Conf G W s u) ↔ ∃ u ∈ T, Conf G W' s u :=
      exists_congr fun u => and_congr_right fun hu => and_congr_right fun _ => exists_congr fun d => by
        rw [h2 d, h u (List.mem_cons_of_mem _ hu) d]
    simp only [Grow, h1, h2, h3]

/-- A growing sequence can be continued along a walk in the conflict graph. -/
lemma grow_reach {W : E → κ → Prop} {x : V} {c : κ} {T : List E} (hT : Grow G W x c T) {h : E} (hh : h ∈ T) {j : ℕ} {g : E}
    (hr : Reach (Conf G W) j h g) :
    ∃ T', Grow G W x c T' ∧ (∀ z ∈ T, z ∈ T') ∧ g ∈ T' ∧ T'.length ≤ T.length + j := by
  induction j generalizing g with
  | zero => cases hr; exact ⟨T, hT, fun _ hz => hz, hh, le_rfl⟩
  | succ j ih =>
    rcases hr with hr | ⟨k, hr, hk⟩
    · obtain ⟨T', h1, h2, h3, h4⟩ := ih hr
      exact ⟨T', h1, h2, h3, h4.trans (Nat.le_succ _)⟩
    · obtain ⟨T', h1, h2, h3, h4⟩ := ih hr
      by_cases hg : g ∈ T'
      · exact ⟨T', h1, h2, hg, h4.trans (Nat.le_succ _)⟩
      · exact ⟨g :: T', Or.inr ⟨h1, hg, k, h3, Conf.symm _ _ hk⟩, fun z hz => List.mem_cons_of_mem _ (h2 z hz),
          List.mem_cons_self, by rw [List.length_cons]; omega⟩

/-! ### Sums over lists -/

/-- The sum of `f` over all lists of length `m`. -/
def listSum (E : Type) [Fintype E] : ℕ → (List E → ℝ) → ℝ
  | 0, f => f []
  | m + 1, f => listSum E m fun T => ∑ s, f (s :: T)

section

variable [Fintype E]

lemma listSum_mono {m : ℕ} {f g : List E → ℝ} (h : ∀ T, T.length = m → f T ≤ g T) : listSum E m f ≤ listSum E m g := by
  induction m generalizing f g with
  | zero => exact h [] rfl
  | succ m ih => exact ih fun T hT => sum_le_sum fun s _ => h _ (by simp [hT])

lemma listSum_congr {m : ℕ} {f g : List E → ℝ} (h : ∀ T, T.length = m → f T = g T) : listSum E m f = listSum E m g :=
  le_antisymm (listSum_mono fun T hT => (h T hT).le) (listSum_mono fun T hT => (h T hT).ge)

lemma listSum_add {m : ℕ} (f g : List E → ℝ) : listSum E m (fun T => f T + g T) = listSum E m f + listSum E m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [listSum, sum_add_distrib, ih]

lemma listSum_mul {m : ℕ} (c : ℝ) (f : List E → ℝ) : listSum E m (fun T => c * f T) = c * listSum E m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [listSum, ← mul_sum, ih]

lemma listSum_sum {α : Type*} {m : ℕ} (s : Finset α) (f : α → List E → ℝ) :
    ∑ a ∈ s, listSum E m (f a) = listSum E m fun T => ∑ a ∈ s, f a T := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [listSum, ih]
    exact listSum_congr fun T _ => sum_comm

/-- Union over the lists of length `m`. -/
lemma prob_list_le (P : FinProd) {m : ℕ} (Q : List E → P.Outcome → Prop) :
    P.prob (fun ω => ∃ T, T.length = m ∧ Q T ω) ≤ listSum E m fun T => P.prob (Q T) := by
  induction m generalizing Q with
  | zero =>
    refine P.prob_mono ?_
    rintro ω ⟨T, hT, h⟩
    rwa [List.length_eq_zero_iff.mp hT] at h
  | succ m ih =>
    refine (P.prob_mono ?_).trans ((ih fun T ω => ∃ s ∈ (univ : Finset E), Q (s :: T) ω).trans
      (listSum_mono fun T _ => ProbTools.prob_exists_le P _ _))
    rintro ω ⟨T, hT, h⟩
    obtain ⟨s, T', rfl⟩ := List.exists_cons_of_length_eq_add_one hT
    exact ⟨T', by simpa using hT, s, mem_univ _, h⟩

end

end Decomp.Color
