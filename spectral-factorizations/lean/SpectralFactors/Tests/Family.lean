module

public import SpectralFactors.Tests.Mass

@[expose] public section

/-! Combining finite families of tests. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

variable {P : FinProd} {r : ℝ}

namespace Cert

variable {b c : P.ι → ℝ} {g f : P.Outcome → Prop}

theorem imp (h : Cert P r b g) (hf : ∀ ω, g ω → f ω) : Cert P r b f := by
  obtain ⟨A,ha,hg⟩ := h
  exact ⟨A,ha,fun ω hw => hf ω (hg ω hw)⟩

theorem mono (h : Cert P r b g) (hb : ∀ i, b i ≤ c i) : Cert P r c g := by
  obtain ⟨A,ha,hg⟩ := h
  exact ⟨A,fun i => (ha i).trans (hb i),hg⟩

theorem pure (hb : ∀ i, 0 ≤ b i) (hg : ∀ ω, g ω) : Cert P r b g :=
  ⟨∅,by simpa using hb,fun ω _ => hg ω⟩

theorem both (hg : Cert P r b g) (hf : Cert P r c f) :
    Cert P r (fun i => b i + c i) (fun ω => g ω ∧ f ω) := by
  obtain ⟨A,ha,hg⟩ := hg
  obtain ⟨B,hb,hf⟩ := hf
  refine ⟨A ∪ B,?_,fun ω hw =>
    ⟨hg ω (fun e he => hw e (mem_union_left _ he)),
     hf ω (fun e he => hw e (mem_union_right _ he))⟩⟩
  intro i
  have he : (∑ e ∈ A ∪ B, e.charge i) + (∑ e ∈ A ∩ B, e.charge i) =
      (∑ e ∈ A, e.charge i) + ∑ e ∈ B, e.charge i := sum_union_inter
  have hc : 0 ≤ ∑ e ∈ A ∩ B, e.charge i := sum_nonneg fun e _ => e.charge_nonneg i
  exact le_trans ((le_add_of_nonneg_right hc).trans_eq he) (add_le_add (ha i) (hb i))

theorem family {I : Type} (s : Finset I) (b : I → P.ι → ℝ) (g : I → P.Outcome → Prop)
    (h : ∀ j ∈ s, Cert P r (b j) (g j)) :
    Cert P r (fun i => ∑ j ∈ s, b j i) (fun ω => ∀ j ∈ s, g j ω) := by
  induction s using Finset.induction_on with
  | empty => exact pure (by simp) (by simp)
  | @insert j s hj ih =>
    have hh := (h j (mem_insert_self _ _)).both (ih fun k hk => h k (mem_insert_of_mem hk))
    simpa only [sum_insert hj, forall_mem_insert] using hh

theorem indexed {I : Type} (s : Finset I) (L : I → Finset P.ι) (a : ℝ)
    (C : ℝ) (g : I → P.Outcome → Prop)
    (h : ∀ j ∈ s, Cert P r (fun i => if i ∈ L j then a else 0) (g j))
    (ha : 0 ≤ a) (hc : ∀ i, ((s.filter (fun j => i ∈ L j)).card : ℝ) ≤ C) :
    Cert P r (fun _ => C * a) (fun ω => ∀ j ∈ s, g j ω) := by
  refine (family s (fun j i => if i ∈ L j then a else 0) g h).mono ?_
  intro i
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc i) ha

theorem event (S : Finset P.ι) (g : P.Outcome → Prop) (hdep : P.DependsOn g S)
    {t : ℝ} (ht : 1 ≤ t) (hpay : 2 * r * S.card ≤ t)
    (htail : P.prob (fun ω => ¬g ω) ≤ exp (-(2*t))) :
    Cert P r (fun i => if i ∈ S then exp (-t) else 0) g := by
  by_cases hs : S.Nonempty
  · let e : Test P r :=
      ⟨fun ω => ¬g ω, S,hs,fun ω η heq => congrArg Not (hdep ω η heq),t,ht,hpay,htail⟩
    exact ⟨{e},fun i => by rw [sum_singleton]; exact le_rfl,
      fun ω h => not_not.mp (h e (mem_singleton_self e))⟩
  · apply pure (fun i => ite_nonneg (exp_pos _).le le_rfl)
    intro ω
    by_contra hf
    have hg (η : P.Outcome) : ¬g η := by
      rw [← hdep ω η (fun i hi => (hs ⟨i,hi⟩).elim)]
      exact hf
    have hlt : exp (-(2*t)) < 1 := exp_lt_one_iff.mpr (by linarith)
    rw [P.prob_eq] at htail
    simp only [hg,not_false_eq_true,ite_true,P.sum_weight] at htail
    exact hlt.not_ge htail

end Cert

end

end SpectralFactors
