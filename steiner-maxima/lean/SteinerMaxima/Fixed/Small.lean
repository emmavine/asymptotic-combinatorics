module

public import SteinerMaxima.Equations.Recurrence
public import SteinerMaxima.Prices.Conclusion

@[expose] public section

/-! Bounds with a persistent requirement at a fixed order. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations

namespace Fixed

variable {n : ℕ}
variable {u : Phase n} {F : Field n} {L : ℕ} {C E : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z : Fin n}

structure Small (u : Phase n) (F : Field n) (L : ℕ) (C E : ℝ) : Prop where
  fresh : Fresh u F
  compatible : Compatible F
  phase : ∀ i, ‖u i‖ ≤ 2
  nonneg : 0 ≤ C
  pos : 0 ≤ E
  plain : ∀ H S, H.card + S.card ≤ L → ‖F H S‖ ≤ C
  marked : ∀ H S, S.Nonempty → H.card + S.card ≤ L → ‖F H S‖ ≤ E

def U (u : Phase n) (l : List (Fin n)) : ℂ := (l.map fun y => -u y).prod

def losses (u : Phase n) (H : Site n) (l : List (Fin n)) : ℝ :=
  (l.map (loss u H)).sum

lemma losses_nonneg (u : Phase n) (H : Site n) (l : List (Fin n)) :
    0 ≤ losses u H l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact add_nonneg (loss_nonneg u H x) ih

lemma U_cons (u : Phase n) (x : Fin n) (l : List (Fin n)) :
    U u (x :: l) = -u x * U u l := rfl

lemma losses_cons (u : Phase n) (H : Site n) (x : Fin n) (l : List (Fin n)) :
    losses u H (x :: l) = loss u H x + losses u H l := rfl

lemma norm_U (hu : ∀ i, ‖u i‖ ≤ 2) (l : List (Fin n)) :
    ‖U u l‖ ≤ 2^l.length := by
  induction l with
  | nil => simp [U]
  | cons x l ih =>
    rw [U_cons, norm_mul, norm_neg, List.length_cons, pow_succ']
    exact mul_le_mul (hu x) ih (norm_nonneg _) (by norm_num)

lemma word_compatible (u : Phase n) (hc : Compatible F) (l : List (Fin n)) :
    Compatible (act (D u) l F) := by
  induction l with
  | nil => exact hc
  | cons x l ih =>
    intro H S z hz hs
    rw [act_cons, Module.End.mul_apply, D_apply, ih H S z hz hs, mul_zero, sub_zero]
    exact ih.word [x] H S z hz hs

lemma word_size (hu : ∀ i, ‖u i‖ ≤ 2) (hL : H.card + S.card + l.length ≤ L)
    (h : ∀ H' S' : Site n, (∀ z ∈ S, z ∉ l → z ∈ S') →
      H'.card + S'.card ≤ L → ‖F H' S'‖ ≤ C) :
    ‖act (D u) l F H S‖ ≤ 3^l.length * C := by
  induction l generalizing H S with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul]
    exact h H S (fun z hz _ => hz) (by simpa using hL)
  | cons y l ih =>
    simp only [List.length_cons] at hL
    have hs : (S.erase y).card ≤ S.card := card_erase_le
    have hh := card_insert_le y H
    have ha := ih (H:=H) (S:=S) (by omega) (by
      intro A B he
      apply h A B
      exact fun z hz hn => he z hz (fun hm => hn (List.mem_cons_of_mem _ hm)))
    have hb := ih (H:=insert y H) (S:=S.erase y) (by omega) (by
      intro A B he
      apply h A B
      intro z hz hn
      simp only [List.mem_cons, not_or] at hn
      exact he z (mem_erase.mpr ⟨hn.1,hz⟩) hn.2)
    have hN : ‖N y (act (D u) l F) H S‖ ≤ 3^l.length * C := by
      rw [N_apply]
      split
      · rw [norm_zero]
        exact (norm_nonneg _).trans ha
      · exact hb
    rw [act_cons, Module.End.mul_apply, D_apply, List.length_cons, pow_succ']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    linarith only [hN, mul_le_mul (hu y) ha (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

lemma Small.raw (h : Small u F L C E) (hl : H.card + S.card + l.length ≤ L) :
    ‖act (D u) l F H S‖ ≤ 3^l.length * C :=
  word_size h.phase hl fun A B _ => h.plain A B

lemma Small.survive (h : Small u F L C E) (hl : H.card + S.card + l.length ≤ L)
    (hz : z ∈ S) (hn : z ∉ l) : ‖act (D u) l F H S‖ ≤ 3^l.length * E :=
  word_size h.phase hl fun A B he => h.marked A B ⟨z, he z hz hn⟩

end Fixed

end

end SteinerMaxima
