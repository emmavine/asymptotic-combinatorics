module

public import ArcMarginals.Realization.OneClassMain.Packets
public import ArcMarginals.Realization.OneClassMain.LevelData
public import ArcMarginals.Realization.OneClassMain.Pieces

@[expose] public section

/-!
# Push-forward of a law, and the density of a circuit of the pieces
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClassMain

open Finset Filter Topology ArcMarginals Realization.OneClass Realization.Slicing

section Push

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

/-- Image of a law. -/
noncomputable def push (f : α → β) (ν : α → ℝ) (b : β) : ℝ := ∑ a, if f a = b then ν a else 0

lemma prob_push (f : α → β) (ν : α → ℝ) (E : β → Prop) : prob (push f ν) E = prob ν (fun a => E (f a)) := by
  classical
  unfold prob push
  have h : ∀ b, (if E b then ∑ a, (if f a = b then ν a else 0) else 0)
      = ∑ a, if f a = b then (if E (f a) then ν a else 0) else 0 := by
    intro b
    by_cases c : E b
    · rw [if_pos c]
      refine sum_congr rfl fun a _ => ?_
      by_cases d : f a = b
      · rw [if_pos d, if_pos d, if_pos (d ▸ c)]
      · rw [if_neg d, if_neg d]
    · rw [if_neg c]
      symm
      refine sum_eq_zero fun a _ => ?_
      by_cases d : f a = b
      · rw [if_pos d, if_neg (d ▸ c)]
      · rw [if_neg d]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq]
  simp

lemma sum_push (f : α → β) (ν : α → ℝ) : ∑ b, push f ν b = ∑ a, ν a := by
  unfold push
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq]; simp

lemma push_apply {f : α → β} (fi : Function.Injective f) (ν : α → ℝ) (a : α) : push f ν (f a) = ν a := by
  classical
  unfold push
  rw [sum_eq_single a (fun b _ h => if_neg fun c => h (fi c)) (fun h => absurd (mem_univ _) h), if_pos rfl]

lemma push_ne_zero {f : α → β} {ν : α → ℝ} {b : β} (h : push f ν b ≠ 0) : ∃ a, f a = b ∧ ν a ≠ 0 := by
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at ha with c
  · exact ⟨a, c, ha⟩
  · exact absurd rfl ha

end Push

lemma prob_mix {α Ω : Type} [Fintype α] [Fintype Ω] (q : Ω → ℝ) (ν : Ω → α → ℝ) (E : α → Prop) :
    prob (fun a => ∑ ω, q ω * ν ω a) E = ∑ ω, q ω * prob (ν ω) E := by
  classical
  unfold prob
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] {grp : ι → G} {k : ℕ}
  [NeZero k] (hdiv : ∀ g, k ∣ Fintype.card (Mem grp g))

/-- The weight of one level map. -/
noncomputable def w0 (grp : ι → G) (k : ℕ) [NeZero k] : ℝ := ∏ g, (Fintype.card (Bal grp k g) : ℝ)⁻¹

lemma weight_eq (ω : (levelProd grp k hdiv).Outcome) : (levelProd grp k hdiv).weight ω = w0 grp k := rfl

/-- **The density of the levels**: `k^{-N}` up to `exp(o(N))`. -/
lemma w0_le {m : ℕ} {T : ℝ} (hdiv : ∀ g, k ∣ Fintype.card (Mem grp g))
    (size : ∀ g, (Fintype.card (Mem grp g) : ℝ) ≤ T) (T0 : 0 ≤ T)
    (count : Fintype.card G * k * m ≤ Fintype.card ι) :
    w0 grp k * (k : ℝ) ^ Fintype.card ι * (T + 1) ^ 0 ≤ (T + 1) ^ (Fintype.card G * k) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have each : ∀ g, (Fintype.card (Bal grp k g) : ℝ)⁻¹ * (k : ℝ) ^ Fintype.card (Mem grp g) ≤ (T + 1) ^ k := by
    intro g
    haveI := bal_nonempty hdiv g
    have B0 : (0 : ℝ) < Fintype.card (Bal grp k g) := by exact_mod_cast Fintype.card_pos
    obtain ⟨c, hc⟩ := hdiv g
    have h := pow_le_card_balanced (α := Mem grp g) (κ := ZMod k) (c := c) (by rw [ZMod.card]; exact hc)
    rw [ZMod.card] at h
    have e : (univ.filter fun s : Mem grp g → ZMod k => ∀ j, cnt s j * k = Fintype.card (Mem grp g)).card
        = Fintype.card (Bal grp k g) := by
      exact (Fintype.card_subtype (α := Mem grp g → ZMod k)
        (fun s => ∀ j, (univ.filter fun u => s u = j).card * k = Fintype.card (Mem grp g))).symm.trans
        (by exact Fintype.card_congr (Equiv.refl _))
    rw [e] at h
    have h' : (k : ℝ) ^ Fintype.card (Mem grp g)
        ≤ ((Fintype.card (Mem grp g) : ℝ) + 1) ^ k * Fintype.card (Bal grp k g) := by exact_mod_cast h
    rw [inv_mul_le_iff₀ B0, mul_comm]
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ B0.le)
    exact pow_le_pow_left₀ (by positivity) (add_le_add_left (size g) 1) k
  have tot : ∑ g, Fintype.card (Mem grp g) = Fintype.card ι := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv grp)
  have h := Finset.prod_le_prod₀ (s := univ) (fun g _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (pow_nonneg k0.le _)) fun g _ => each g
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, tot, prod_const, card_univ, ← pow_mul, mul_comm k] at h
  rw [pow_zero, mul_one]
  exact h

/-- At most `k` level maps go up by one along a given circuit of the pieces. -/
lemma card_compatible [Nonempty ι] {τ : Equiv.Perm ι} (hτ : IsCircuit τ) (S : Finset (levelProd grp k hdiv).Outcome)
    (hS : ∀ ω ∈ S, ∀ p, lev hdiv ω (τ p) = lev hdiv ω p + 1) : S.card ≤ k := by
  obtain ⟨p0⟩ := ‹Nonempty ι›
  have h : S.card ≤ (univ : Finset (ZMod k)).card := by
    refine card_le_card_of_injOn (fun ω => lev hdiv ω p0) (fun _ _ => mem_univ _) fun ω hω ω' hω' e => ?_
    have it : ∀ (ω : (levelProd grp k hdiv).Outcome), ω ∈ S → ∀ j : ℕ,
        lev hdiv ω ((τ ^ j) p0) = lev hdiv ω p0 + j := by
      intro ω h j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hS ω h, ih]
        push_cast; ring
    have all : ∀ p, lev hdiv ω p = lev hdiv ω' p := by
      intro p
      obtain ⟨j, hj⟩ := (hτ p0 p).exists_nat_pow_eq
      simp only at e
      rw [← hj, it ω hω, it ω' hω', e]
    funext g
    refine Subtype.ext (funext fun u => ?_)
    rw [← lev_mem hdiv ω g u, ← lev_mem hdiv ω' g u]
    exact all u.1
  rwa [card_univ, ZMod.card] at h

end Realization.OneClassMain
