module

public import Splitting.Crossing.Count
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Uncharged cuts have zero net crossing

Four cells without jumps close up to a fourth letter. This forces the net crossing of
a light star to vanish as soon as neither of the two aligned cuts is charged. -/

namespace Splitting.Crossing
open Finset ProperPlex.LatinParity

theorem card_comp_le {α β : Type} [Fintype α] [Fintype β] {f : α → β}
    (hf : Function.Injective f) (P : β → Prop) [DecidablePred P] [DecidablePred fun a => P (f a)] :
    (univ.filter fun a => P (f a)).card ≤ (univ.filter P).card :=
  card_le_card_of_injOn f (fun a ha => by simpa using ha) hf.injOn

theorem card_first {β γ : Type} [Fintype β] [Fintype γ] (P : β → Prop) [DecidablePred P] :
    (univ.filter fun b : β × γ => P b.1).card = (univ.filter P).card * Fintype.card γ := by
  rw [show (univ.filter fun b : β × γ => P b.1) = (univ.filter P) ×ˢ (univ : Finset γ) by
    ext; simp, card_product, card_univ]

variable {n : ℕ} [NeZero n] {E : Type} [Fintype E]

namespace Labels

variable (d : Labels E n) {a b c : Fin 3}

/-- The cell with two prescribed letters of different types. -/
noncomputable def meet {i b : Fin 3} (h : i ≠ b) (v w : Fin n) : E :=
  (Equiv.ofBijective _ (d.hp i b h)).symm (v, w)

theorem meet_pair {i b : Fin 3} (h : i ≠ b) (v w : Fin n) :
    (d.p i (d.meet h v w), d.p b (d.meet h v w)) = (v, w) :=
  (Equiv.ofBijective _ (d.hp i b h)).apply_symm_apply (v, w)

theorem meet_fst {i b : Fin 3} (h : i ≠ b) (v w : Fin n) : d.p i (d.meet h v w) = v :=
  congrArg Prod.fst (d.meet_pair h v w)

theorem meet_snd {i b : Fin 3} (h : i ≠ b) (v w : Fin n) : d.p b (d.meet h v w) = w :=
  congrArg Prod.snd (d.meet_pair h v w)

theorem ext_cell {i b : Fin 3} (h : i ≠ b) {e f : E} (h₁ : d.p i e = d.p i f)
    (h₂ : d.p b e = d.p b f) : e = f :=
  (d.hp i b h).1 (Prod.ext h₁ h₂)

/-- Cells that carry a jump. -/
def jumps : Finset E := univ.filter fun e => d.j e ≠ 0

theorem jumps_card {K : ℕ} (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) : d.jumps.card ≤ n * K := by
  have h : (d.jumps.card : ℤ) ≤ ∑ e, |d.j e| := by
    unfold jumps
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun e _ => ?_
    split_ifs with h
    · exact_mod_cast Int.one_le_abs h
    · simp
  exact_mod_cast h.trans hK

theorem load_total {K : ℕ} (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (a : Fin 3) :
    (∑ s, d.load a s) ≤ n * K := by
  exact_mod_cast (d.sum_load a).trans hK

/-- Average of the load over the labels of one type. -/
theorem load_labels {K μ : ℕ} (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (a c : Fin 3)
    (hμ : ∀ t, (univ.filter fun x => d.ψ c x = t).card ≤ μ) (t : ZMod n) :
    (∑ x, d.load a (t - d.ψ c x)) ≤ μ * (n * K) := by
  calc
    _ = ∑ s, ∑ x with d.ψ c x = s, d.load a (t - d.ψ c x) :=
      (sum_fiberwise _ (d.ψ c) _).symm
    _ = ∑ s, (univ.filter fun x => d.ψ c x = s).card * d.load a (t - s) := by
      refine sum_congr rfl fun s _ => ?_
      rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, smul_eq_mul]
    _ ≤ ∑ s, μ * d.load a (t - s) := sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hμ s)
    _ = μ * ∑ s, d.load a s := by
      rw [← mul_sum]
      exact congrArg _ (Equiv.sum_comp (Equiv.subLeft t) (d.load a))
    _ ≤ _ := Nat.mul_le_mul_left _ (d.load_total hK a)

/-- Pairs of letters for which the second star crosses a cut given by the first. -/
theorem pairs_card {K μ : ℕ} (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (a c : Fin 3)
    (hμ : ∀ t, (univ.filter fun x => d.ψ c x = t).card ≤ μ) (t : ZMod n) :
    (univ.filter fun z : Fin n × Fin n => d.net c a z.2 (t - d.ψ c z.1) ≠ 0).card ≤
      μ * (n * K) := by
  refine le_trans ?_ (d.load_labels hK a c hμ t)
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  have h := d.nonzero_net c a (t - d.ψ c x)
  rw [card_filter] at h
  exact h

/-- Seven rare events can be avoided at once. -/
theorem avoid_seven {Ω : Type} [Fintype Ω] (P₁ P₂ P₃ P₄ P₅ P₆ P₇ : Ω → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] [DecidablePred P₄]
    [DecidablePred P₅] [DecidablePred P₆] [DecidablePred P₇] {b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℕ}
    (h₁ : (univ.filter P₁).card ≤ b₁) (h₂ : (univ.filter P₂).card ≤ b₂)
    (h₃ : (univ.filter P₃).card ≤ b₃) (h₄ : (univ.filter P₄).card ≤ b₄)
    (h₅ : (univ.filter P₅).card ≤ b₅) (h₆ : (univ.filter P₆).card ≤ b₆)
    (h₇ : (univ.filter P₇).card ≤ b₇)
    (ht : b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ < Fintype.card Ω) :
    ∃ ω, ¬ P₁ ω ∧ ¬ P₂ ω ∧ ¬ P₃ ω ∧ ¬ P₄ ω ∧ ¬ P₅ ω ∧ ¬ P₆ ω ∧ ¬ P₇ ω := by
  by_contra! hbad
  have point (ω : Ω) : 1 ≤ (if P₁ ω then 1 else 0) + (if P₂ ω then 1 else 0) +
      (if P₃ ω then 1 else 0) + (if P₄ ω then 1 else 0) + (if P₅ ω then 1 else 0) +
      (if P₆ ω then 1 else 0) + (if P₇ ω then 1 else 0) := by
    by_contra! hc
    have := hbad ω
    by_cases p₁ : P₁ ω <;> by_cases p₂ : P₂ ω <;> by_cases p₃ : P₃ ω <;>
      by_cases p₄ : P₄ ω <;> by_cases p₅ : P₅ ω <;> by_cases p₆ : P₆ ω <;>
      by_cases p₇ : P₇ ω <;> simp_all
  have total := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => point ω
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ] at total
  rw [card_filter] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  omega

/-- The quadrangle lemma. In a star with few jumps the net crossing vanishes at every cut
which is charged neither in itself nor after alignment. -/
theorem net_zero (h : Triple c a b) {K μ R T : ℕ}
    (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ))
    (hμ : ∀ t, (univ.filter fun x => d.ψ c x = t).card ≤ μ)
    (x₀ : Fin n) (s : ZMod n)
    (hT : (univ.filter fun e => d.j e ≠ 0 ∧ d.p c e = x₀).card ≤ T)
    (hs : R * d.load a s < n) (ht : R * d.load b (1 - s - d.ψ c x₀) < n)
    (hR : 8 ≤ R) (hTn : 8 * T ≤ n) (hKn : 32 * K ≤ n) (hμn : 8 * (μ * K) ≤ n) :
    d.net c a x₀ s = 0 := by
  classical
  set t := 1 - s - d.ψ c x₀ with htdef
  let Ω := Fin n × Fin n × Fin n
  -- ω = (y', x, x')
  let e₁ (ω : Ω) : E := d.meet h.ib.symm ω.1 x₀
  let e₂ (ω : Ω) : E := d.meet h.ib.symm ω.1 ω.2.2
  let e₃ (ω : Ω) : E := d.meet h.ic ω.2.1 (d.p b (e₁ ω))
  let e₄ (ω : Ω) : E := d.meet h.bc (d.p a (e₃ ω)) (d.p b (e₂ ω))
  let x₄ (ω : Ω) : Fin n := d.p c (e₄ ω)
  have a₁ (ω) : d.p a (e₁ ω) = ω.1 := d.meet_fst _ _ _
  have c₁ (ω) : d.p c (e₁ ω) = x₀ := d.meet_snd _ _ _
  have a₂ (ω) : d.p a (e₂ ω) = ω.1 := d.meet_fst _ _ _
  have c₂ (ω) : d.p c (e₂ ω) = ω.2.2 := d.meet_snd _ _ _
  have c₃ (ω) : d.p c (e₃ ω) = ω.2.1 := d.meet_fst _ _ _
  have b₃ (ω) : d.p b (e₃ ω) = d.p b (e₁ ω) := d.meet_snd _ _ _
  have a₄ (ω) : d.p a (e₄ ω) = d.p a (e₃ ω) := d.meet_fst _ _ _
  have b₄ (ω) : d.p b (e₄ ω) = d.p b (e₂ ω) := d.meet_snd _ _ _
  -- recovering the parameters
  have r₁ {ω ω' : Ω} (hh : d.p b (e₁ ω) = d.p b (e₁ ω')) : ω.1 = ω'.1 := by
    have := d.ext_cell h.ic ((c₁ ω).trans (c₁ ω').symm) hh
    rw [← a₁ ω, this, a₁]
  have r₁' {ω ω' : Ω} (hh : ω.1 = ω'.1) : e₁ ω = e₁ ω' := by simp only [e₁, hh]
  have r₂ {ω ω' : Ω} (h₁ : ω.1 = ω'.1) (hh : d.p b (e₂ ω) = d.p b (e₂ ω')) :
      ω.2.2 = ω'.2.2 := by
    have := d.ext_cell h.bc (((a₂ ω).trans h₁).trans (a₂ ω').symm) hh
    rw [← c₂ ω, this, c₂]
  have r₃ {ω ω' : Ω} (h₁ : ω.1 = ω'.1) (hh : d.p a (e₃ ω) = d.p a (e₃ ω')) :
      ω.2.1 = ω'.2.1 := by
    have := d.ext_cell h.bc hh (by rw [b₃, b₃, r₁' h₁])
    rw [← c₃ ω, this, c₃]
  have i₁ : Function.Injective (fun ω : Ω => (e₁ ω, ω.2)) := by
    intro ω ω' hh
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext (by rw [← a₁ ω, hh.1, a₁]) hh.2
  have i₂ : Function.Injective (fun ω : Ω => (e₂ ω, ω.2.1)) := by
    intro ω ω' hh
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext (by rw [← a₂ ω, hh.1, a₂])
      (Prod.ext hh.2 (by rw [← c₂ ω, hh.1, c₂]))
  have i₃ : Function.Injective (fun ω : Ω => (e₃ ω, ω.2.2)) := by
    intro ω ω' hh
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext (r₁ (by rw [← b₃, ← b₃, hh.1]))
      (Prod.ext (by rw [← c₃ ω, hh.1, c₃]) hh.2)
  have i₄ : Function.Injective (fun ω : Ω => (e₄ ω, ω.1)) := by
    intro ω ω' hh
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext hh.2 (Prod.ext (r₃ hh.2 (by rw [← a₄, ← a₄, hh.1]))
      (r₂ hh.2 (by rw [← b₄, ← b₄, hh.1])))
  have i₅ : Function.Injective (fun ω : Ω => (ω.2.1, (ω.1, ω.2.2))) := by
    intro ω ω' hh
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext hh.2.1 (Prod.ext hh.1 hh.2.2)
  have i₆ : Function.Injective (fun ω : Ω => (ω.2.2, (ω.1, ω.2.1))) := by
    intro ω ω' hh
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext hh.2.1 (Prod.ext hh.2.2 hh.1)
  have i₇ : Function.Injective (fun ω : Ω => ((ω.2.2, x₄ ω), ω.1)) := by
    intro ω ω' hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨⟨hx, h₄⟩, hy⟩ := hh
    have he₂ : e₂ ω = e₂ ω' := by simp only [e₂, hx, hy]
    have he₄ : e₄ ω = e₄ ω' := d.ext_cell h.ic h₄ (by rw [b₄, b₄, he₂])
    exact Prod.ext hy (Prod.ext (r₃ hy (by rw [← a₄, ← a₄, he₄])) hx)
  have hJ := d.jumps_card hK
  have n₁ := (card_comp_le i₁ (fun z => d.j z.1 ≠ 0 ∧ d.p c z.1 = x₀)).trans_eq
    (card_first (γ := Fin n × Fin n) (fun e => d.j e ≠ 0 ∧ d.p c e = x₀))
  have n₂ := (card_comp_le i₂ (fun z => d.j z.1 ≠ 0)).trans_eq
    (card_first (γ := Fin n) (fun e => d.j e ≠ 0))
  have n₃ := (card_comp_le i₃ (fun z => d.j z.1 ≠ 0)).trans_eq
    (card_first (γ := Fin n) (fun e => d.j e ≠ 0))
  have n₄ := (card_comp_le i₄ (fun z => d.j z.1 ≠ 0)).trans_eq
    (card_first (γ := Fin n) (fun e => d.j e ≠ 0))
  have n₅ := (card_comp_le i₅ (fun z => d.net c a z.1 s ≠ 0)).trans_eq
    (card_first (γ := Fin n × Fin n) (fun x => d.net c a x s ≠ 0))
  have n₆ := (card_comp_le i₆ (fun z => d.net c b z.1 t ≠ 0)).trans_eq
    (card_first (γ := Fin n × Fin n) (fun x => d.net c b x t ≠ 0))
  have n₇ := (card_comp_le i₇ (fun z => d.net c a z.1.2 (1 - t - d.ψ c z.1.1) ≠ 0)).trans_eq
    (card_first (γ := Fin n) (fun z : Fin n × Fin n => d.net c a z.2 (1 - t - d.ψ c z.1) ≠ 0))
  have l₅ := d.nonzero_net c a s
  have l₆ := d.nonzero_net c b t
  have l₇ := d.pairs_card hK a c hμ (1 - t)
  simp only [Fintype.card_prod, Fintype.card_fin] at n₁ n₂ n₃ n₄ n₅ n₆ n₇
  have hn := NeZero.pos n
  have hp : 0 < n * (n * n) := by positivity
  let N := n * (n * n)
  have q₁ : 8 * ((univ.filter fun e => d.j e ≠ 0 ∧ d.p c e = x₀).card * (n * n)) ≤ N := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 8 hT).trans hTn)
  have q₂ : 32 * (d.jumps.card * n) ≤ N := by
    calc
      _ ≤ 32 * (n * K * n) := by gcongr
      _ = (32 * K) * (n * n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hKn
  have small {u v : ℕ} (hu : u ≤ v) (hv : R * v < n) : 8 * (u * (n * n)) ≤ N := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (((Nat.mul_le_mul hR hu).trans_lt hv).le)
  have q₅ := small l₅ hs
  have q₆ := small l₆ ht
  have q₇ : 8 * ((univ.filter fun z : Fin n × Fin n =>
      d.net c a z.2 (1 - t - d.ψ c z.1) ≠ 0).card * n) ≤ N := by
    calc
      _ ≤ 8 * (μ * (n * K) * n) := by gcongr
      _ = (8 * (μ * K)) * (n * n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hμn
  have good : ∃ ω : Ω, d.j (e₁ ω) = 0 ∧ d.j (e₂ ω) = 0 ∧ d.j (e₃ ω) = 0 ∧ d.j (e₄ ω) = 0 ∧
      d.net c a ω.2.1 s = 0 ∧ d.net c b ω.2.2 t = 0 ∧
      d.net c a (x₄ ω) (1 - t - d.ψ c ω.2.2) = 0 := by
    have hΩ : Fintype.card Ω = N := by simp [Ω, N, Fintype.card_prod]
    have q₂' : 32 * ((univ.filter fun e => d.j e ≠ 0).card * n) ≤ N := q₂
    obtain ⟨ω, g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := avoid_seven _ _ _ _ _ _ _ n₁ n₂ n₃ n₄ n₅ n₆ n₇
      (by
        rw [hΩ]
        change 0 < N at hp
        omega)
    exact ⟨ω, not_not.mp fun h => g₁ ⟨h, c₁ ω⟩, not_not.mp g₂, not_not.mp g₃, not_not.mp g₄,
      not_not.mp g₅, not_not.mp g₆, not_not.mp g₇⟩
  obtain ⟨ω, z₁, z₂, z₃, z₄, z₅, z₆, z₇⟩ := good
  have g₁ := d.cell h (e₁ ω)
  have g₂ := d.cell h (e₂ ω)
  have g₃ := d.cell h (e₃ ω)
  have g₄ := d.cell h (e₄ ω)
  rw [z₁, Int.cast_zero, c₁] at g₁
  rw [z₂, Int.cast_zero, c₂, a₂, ← a₁ ω] at g₂
  rw [z₃, Int.cast_zero, c₃, b₃] at g₃
  rw [z₄, Int.cast_zero, a₄, b₄] at g₄
  have close : d.ψ c (x₄ ω) = d.ψ c ω.2.1 + d.ψ c ω.2.2 - d.ψ c x₀ := by
    linear_combination g₄ - g₂ - g₃ + g₁
  have f₀ := d.net_formula h x₀ s
  have f₅ := d.net_formula h ω.2.1 s
  have f₆ := d.net_formula h ω.2.2 (1 - t - d.ψ c ω.2.2)
  have f₇ := d.net_formula h (x₄ ω) (1 - t - d.ψ c ω.2.2)
  have back : d.net c a ω.2.2 (1 - t - d.ψ c ω.2.2) = 0 := by
    rw [← d.net_align h, show 1 - (1 - t - d.ψ c ω.2.2) - d.ψ c ω.2.2 = t by ring]
    exact z₆
  rw [z₅] at f₅
  rw [back, show 1 - (1 - t - d.ψ c ω.2.2) - d.ψ c ω.2.2 = t by ring] at f₆
  rw [z₇, close, show 1 - (1 - t - d.ψ c ω.2.2) - (d.ψ c ω.2.1 + d.ψ c ω.2.2 - d.ψ c x₀) =
    1 - s - d.ψ c ω.2.1 by rw [htdef]; ring] at f₇
  rw [← htdef] at f₀
  have hz : (n : ℤ) * d.net c a x₀ s = 0 := by
    rw [f₀]
    linarith
  exact (mul_eq_zero.mp hz).resolve_left (pos (n := n)).ne'

end Labels

end Splitting.Crossing
