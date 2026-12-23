module

public import SpanningTree.Kruskal
public import SpanningTree.Bernoulli

/-!
# Variance of the number of components
-/

@[expose] public section

open Finset
open scoped Classical

namespace SpanningTree

variable {E : Type*} [Fintype E]

/-- Averaging over the state of the edge `e`. -/
noncomputable def av (t : ℝ) (e : E) (Φ : Finset E → ℝ) (S : Finset E) : ℝ :=
  (1 - t) * Φ (S.erase e) + t * Φ (insert e S)

lemma Ex_av (t : ℝ) (e : E) (Φ : Finset E → ℝ) : Ex t (av t e Φ) = Ex t Φ := by
  rw [Ex_cond e t Φ, ← Ex_mul, ← Ex_mul, ← Ex_add]; rfl

lemma insert_erase' (e f : E) (S : Finset E) (h : f ≠ e) :
    (insert f S).erase e = insert f (S.erase e) := Finset.erase_insert_of_ne h

lemma var_step (t : ℝ) (e : E) (Φ : Finset E → ℝ) :
    Ex t (fun S => Φ S ^ 2) = Ex t (fun S => av t e Φ S ^ 2)
      + t * (1 - t) * Ex t (fun S => (Φ (insert e S) - Φ (S.erase e)) ^ 2) := by
  rw [← Ex_av t e (fun S => Φ S ^ 2), ← Ex_mul, ← Ex_add]
  congr 1; funext S; unfold av; ring

lemma diff_av {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (e f : E) (Φ : Finset E → ℝ) :
    Ex t (fun S => (av t e Φ (insert f S) - av t e Φ (S.erase f)) ^ 2)
      ≤ Ex t (fun S => (Φ (insert f S) - Φ (S.erase f)) ^ 2) := by
  by_cases hef : f = e
  · subst hef
    have : ∀ S, av t f Φ (insert f S) - av t f Φ (S.erase f) = 0 := by
      intro S; unfold av
      rw [Finset.erase_insert_eq_erase, Finset.erase_idem, Finset.insert_idem,
        Finset.insert_erase_eq_insert]
      ring
    simp only [this]
    rw [show (fun _ : Finset E => (0 : ℝ) ^ 2) = fun _ => 0 by simp, Ex_const]
    exact Ex_nonneg h0 h1 fun S => sq_nonneg _
  · rw [← Ex_av t e (fun S => (Φ (insert f S) - Φ (S.erase f)) ^ 2)]
    refine Ex_mono h0 h1 fun S => ?_
    unfold av
    rw [insert_erase' e f S hef, Finset.insert_comm e f S, Finset.erase_right_comm (a := f),
      show insert e (S.erase f) = (insert e S).erase f from
        (insert_erase' f e S (Ne.symm hef)).symm]
    set a := Φ (insert f (S.erase e)) - Φ ((S.erase e).erase f)
    set b := Φ (insert f (insert e S)) - Φ ((insert e S).erase f)
    have : (1 - t) * Φ (insert f (S.erase e)) + t * Φ (insert f (insert e S))
        - ((1 - t) * Φ ((S.erase e).erase f) + t * Φ ((insert e S).erase f))
        = (1 - t) * a + t * b := by simp only [a, b]; ring
    rw [this]
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))]

/-- Efron–Stein inequality for independent edges. -/
lemma efron_stein {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (F : Finset E) :
    ∀ Φ : Finset E → ℝ, (∀ e ∉ F, ∀ S, Φ (insert e S) = Φ (S.erase e)) →
      Ex t (fun S => Φ S ^ 2) - Ex t Φ ^ 2
        ≤ t * (1 - t) * ∑ e ∈ F, Ex t (fun S => (Φ (insert e S) - Φ (S.erase e)) ^ 2) := by
  induction F using Finset.induction_on with
  | empty =>
    intro Φ h
    have hc : ∀ S, Φ S = Φ ∅ := by
      intro S
      induction S using Finset.induction_on with
      | empty => rfl
      | insert e S he ih => rw [h e (by simp), Finset.erase_eq_of_notMem he, ih]
    have : Φ = fun _ => Φ ∅ := funext hc
    rw [this]; simp only [Ex_const]; simp
  | insert e F he ih =>
    intro Φ h
    have h2 := ih (av t e Φ) (fun f hf S => by
      by_cases hfe : f = e
      · subst hfe; unfold av
        rw [Finset.erase_insert_eq_erase, Finset.erase_idem, Finset.insert_idem,
          Finset.insert_erase_eq_insert]
      · have hf' : f ∉ insert e F := by simp [hfe, hf]
        unfold av
        rw [insert_erase' e f S hfe, Finset.insert_comm e f S, h f hf', h f hf',
          Finset.erase_right_comm, insert_erase' f e S (Ne.symm hfe)])
    rw [Ex_av] at h2
    rw [var_step t e Φ, Finset.sum_insert he, mul_add]
    have h3 : t * (1 - t) * ∑ f ∈ F, Ex t (fun S => (av t e Φ (insert f S) - av t e Φ (S.erase f)) ^ 2)
        ≤ t * (1 - t) * ∑ f ∈ F, Ex t (fun S => (Φ (insert f S) - Φ (S.erase f)) ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => diff_av h0 h1 e f Φ)
        (mul_nonneg h0 (sub_nonneg.2 h1))
    linarith

namespace MGraph
variable {V : Type*} [Fintype V] {M : MGraph V E}

/-- At most `|V|` edges of `S` are bridges of `S`. -/
lemma sum_bridges (S : Finset E) :
    ∑ e ∈ S, ((M.cc (S.erase e) : ℝ) - M.cc S) ≤ Fintype.card V := by
  obtain ⟨F, hFS, hF⟩ := exists_greedy (M := M) (fun _ => 0) S
  have h1 := hF 0
  simp only [le_refl, Finset.filter_true] at h1
  have hcc : M.cc F = M.cc S := by unfold cc; rw [h1.1]
  have h2 : ∀ e ∈ S, ((M.cc (S.erase e) : ℝ) - M.cc S) ≤ if e ∈ F then 1 else 0 := by
    intro e he
    split_ifs with h
    · have a1 := cc_insert (M := M) (S.erase e) e
      rw [Finset.insert_erase he] at a1
      have : M.cc (S.erase e) ≤ M.cc S + 1 := by split_ifs at a1 <;> omega
      have : (M.cc (S.erase e) : ℝ) ≤ M.cc S + 1 := by exact_mod_cast this
      linarith
    · have : M.cc (S.erase e) ≤ M.cc F := cc_anti fun f hf =>
        Finset.mem_erase.2 ⟨fun h' => h (h' ▸ hf), hFS hf⟩
      rw [hcc] at this
      have : (M.cc (S.erase e) : ℝ) ≤ M.cc S := by exact_mod_cast this
      linarith
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Nat.cast_le.2 ?_
  have : (S.filter fun e => e ∈ F).card ≤ F.card :=
    Finset.card_le_card fun e he => (Finset.mem_filter.1 he).2
  omega

lemma variance_cc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Ex t (fun S => ((M.cc S : ℝ) - Ex t fun S => (M.cc S : ℝ)) ^ 2) ≤ Fintype.card V := by
  set m := Ex t fun S => (M.cc S : ℝ) with hm
  have e1 : Ex t (fun S => ((M.cc S : ℝ) - m) ^ 2) = Ex t (fun S => (M.cc S : ℝ) ^ 2) - m ^ 2 := by
    have : (fun S => ((M.cc S : ℝ) - m) ^ 2)
        = fun S => ((M.cc S : ℝ) ^ 2 + m ^ 2) - (2 * m) * (M.cc S : ℝ) := by funext S; ring
    rw [this, Ex_sub, Ex_add, Ex_const, Ex_mul, ← hm]; ring
  rw [e1]
  refine (efron_stein h0 h1 univ (fun S => (M.cc S : ℝ)) (by simp)).trans ?_
  have h2 : ∀ e : E, t * Ex t (fun S => ((M.cc (insert e S) : ℝ) - M.cc (S.erase e)) ^ 2)
      = Ex t (fun S => if e ∈ S then (M.cc (S.erase e) : ℝ) - M.cc S else 0) := by
    intro e
    rw [Ex_cond e t (fun S => if e ∈ S then (M.cc (S.erase e) : ℝ) - M.cc S else 0)]
    simp only [Finset.notMem_erase, if_false, Ex_const, mul_zero, zero_add,
      Finset.mem_insert_self, if_true, Finset.erase_insert_eq_erase]
    congr 2; funext S
    have a1 := cc_insert (M := M) (S.erase e) e
    rw [Finset.insert_erase_eq_insert] at a1
    have a2 : (M.cc (insert e S) : ℝ) + (if M.conn (S.erase e) (M.src e) (M.tgt e) then 0 else 1)
        = M.cc (S.erase e) := by exact_mod_cast a1
    rw [← a2]; split_ifs <;> ring
  have h3 : t * ∑ e, Ex t (fun S => ((M.cc (insert e S) : ℝ) - M.cc (S.erase e)) ^ 2)
      ≤ Fintype.card V := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun e _ => h2 e, ← Ex_sum,
      ← Ex_const (E := E) t (Fintype.card V : ℝ)]
    refine Ex_mono h0 h1 fun S => ?_
    rw [← Finset.sum_filter]
    simpa using sum_bridges (M := M) S
  have h4 : 0 ≤ t * ∑ e, Ex t (fun S => ((M.cc (insert e S) : ℝ) - M.cc (S.erase e)) ^ 2) :=
    mul_nonneg h0 (Finset.sum_nonneg fun e _ => Ex_nonneg h0 h1 fun S => sq_nonneg _)
  calc _ = (1 - t) * (t * ∑ e, Ex t (fun S => ((M.cc (insert e S) : ℝ) - M.cc (S.erase e)) ^ 2)) := by
        ring
    _ ≤ 1 * (t * ∑ e, Ex t (fun S => ((M.cc (insert e S) : ℝ) - M.cc (S.erase e)) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) h4
    _ ≤ _ := by linarith

/-- Central moments of the number of components. -/
lemma moment_cc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {p : ℕ} (hp : 2 ≤ p) :
    Ex t (fun S => |(M.cc S : ℝ) - Ex t fun S => (M.cc S : ℝ)| ^ p)
      ≤ (Fintype.card V : ℝ) ^ (p - 1) := by
  set m := Ex t fun S => (M.cc S : ℝ) with hm
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Ex_nonneg h0 h1 fun S => Nat.cast_nonneg _
  have hm1 : m ≤ n := by
    rw [hm, ← Ex_const (E := E) t n]
    exact Ex_mono h0 h1 fun S => Nat.cast_le.2 (cc_le_card S)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have h2 : ∀ S, |(M.cc S : ℝ) - m| ^ (q + 2) ≤ n ^ q * ((M.cc S : ℝ) - m) ^ 2 := by
    intro S
    have a1 : (M.cc S : ℝ) ≤ n := Nat.cast_le.2 (cc_le_card S)
    have a2 : (0 : ℝ) ≤ M.cc S := Nat.cast_nonneg _
    have a3 : |(M.cc S : ℝ) - m| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
    rw [pow_add, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) a3 _) (sq_nonneg _)
  refine (Ex_mono h0 h1 h2).trans ?_
  rw [Ex_mul, show q + 2 - 1 = q + 1 by omega, pow_succ]
  exact mul_le_mul_of_nonneg_left (variance_cc h0 h1) (by positivity)

end MGraph
end SpanningTree
