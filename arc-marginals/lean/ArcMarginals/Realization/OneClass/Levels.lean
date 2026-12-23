module

public import ArcMarginals.Realization.Steps

@[expose] public section

/-!
# Slicing the pieces into levels
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClass

open Finset Filter Topology ArcMarginals

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] {grp : ι → G} {k : ℕ}
  [NeZero k]

/-- Members of the packet `g`. -/
abbrev Mem (grp : ι → G) (g : G) := {u : ι // grp u = g}

/-- Balanced level maps of one packet. -/
abbrev Bal (grp : ι → G) (k : ℕ) [NeZero k] (g : G) :=
  {s : Mem grp g → ZMod k // ∀ j, (univ.filter fun u => s u = j).card * k = Fintype.card (Mem grp g)}

lemma bal_nonempty (hdiv : ∀ g, k ∣ Fintype.card (Mem grp g)) (g : G) : Nonempty (Bal grp k g) := by
  obtain ⟨m, hm⟩ := hdiv g
  have e : Mem grp g ≃ ZMod k × Fin m :=
    Fintype.equivOfCardEq (by rw [hm, Fintype.card_prod, ZMod.card, Fintype.card_fin])
  refine ⟨⟨fun u => (e u).1, fun j => ?_⟩⟩
  have h : (univ.filter fun u => (e u).1 = j).card = m := by
    have : (univ.filter fun u => (e u).1 = j)
        = univ.image (fun i : Fin m => e.symm (j, i)) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        exact ⟨(e u).2, by rw [← h, Prod.mk.eta, e.symm_apply_apply]⟩
      · rintro ⟨i, rfl⟩
        rw [e.apply_symm_apply]
    rw [this, card_image_of_injective _ (fun i i' h => by simpa using e.symm.injective h),
      card_univ, Fintype.card_fin]
  rw [h, hm, mul_comm]

/-- Translation of a balanced map. -/
def balShift {g : G} (c : ZMod k) : Bal grp k g ≃ Bal grp k g where
  toFun s := ⟨fun u => s.1 u + c, fun j => by
    have := s.2 (j - c)
    simpa only [eq_sub_iff_add_eq] using this⟩
  invFun s := ⟨fun u => s.1 u - c, fun j => by
    have := s.2 (j + c)
    simpa only [sub_eq_iff_eq_add] using this⟩
  left_inv s := Subtype.ext (funext fun u => by simp)
  right_inv s := Subtype.ext (funext fun u => by simp)

/-- One uniform balanced level map per packet. -/
noncomputable def levelProd (grp : ι → G) (k : ℕ) [NeZero k]
    (hdiv : ∀ g, k ∣ Fintype.card (Mem grp g)) : FinProd where
  ι := G
  Ω g := Bal grp k g
  instDΩ _ := Classical.decEq _
  p g _ := (Fintype.card (Bal grp k g) : ℝ)⁻¹
  p_nonneg _ _ := by positivity
  p_sum g := by
    haveI := bal_nonempty hdiv g
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast Fintype.card_ne_zero

variable (hdiv : ∀ g, k ∣ Fintype.card (Mem grp g))

/-- The level of a piece. -/
def lev (ω : (levelProd grp k hdiv).Outcome) (u : ι) : ZMod k := (ω (grp u) : Bal grp k (grp u)).1 ⟨u, rfl⟩

lemma lev_mem (ω : (levelProd grp k hdiv).Outcome) (g : G) (u : Mem grp g) :
    lev hdiv ω u.1 = (ω g : Bal grp k g).1 u := by
  obtain ⟨u, rfl⟩ := u; rfl

/-- Translation of all the packets of `S`. -/
def shift (S : Finset G) (c : ZMod k) :
    (levelProd grp k hdiv).Outcome ≃ (levelProd grp k hdiv).Outcome :=
  Equiv.piCongrRight fun g : G =>
    (balShift (grp := grp) (g := g) (if g ∈ S then c else 0) : Bal grp k g ≃ Bal grp k g)

lemma lev_shift (S : Finset G) (c : ZMod k) (ω : (levelProd grp k hdiv).Outcome) (u : ι) :
    lev hdiv (shift hdiv S c ω) u = lev hdiv ω u + if grp u ∈ S then c else 0 := rfl

lemma weight_shift (S : Finset G) (c : ZMod k) (ω : (levelProd grp k hdiv).Outcome) :
    (levelProd grp k hdiv).weight (shift hdiv S c ω) = (levelProd grp k hdiv).weight ω := rfl

/-- A `ZMod k`-valued variable that some translation moves by any constant is uniform. -/
lemma prob_uniform (X : (levelProd grp k hdiv).Outcome → ZMod k) (S : Finset G)
    (hX : ∀ c ω, X (shift hdiv S c ω) = X ω + c) (j : ZMod k) :
    (levelProd grp k hdiv).prob (fun ω => X ω = j) = 1 / k := by
  classical
  have h : ∀ j', (levelProd grp k hdiv).prob (fun ω => X ω = j')
      = (levelProd grp k hdiv).prob (fun ω => X ω = j) := by
    intro j'
    unfold FinProd.prob
    refine (Equiv.sum_comp (shift hdiv S (j' - j)) _).symm.trans (sum_congr rfl fun ω _ => ?_)
    have : X (shift hdiv S (j' - j) ω) = j' ↔ X ω = j := by
      rw [hX]
      constructor
      · intro h; linear_combination h
      · intro h; rw [h]; ring
    by_cases c : X ω = j
    · rw [if_pos c, if_pos (this.2 c), weight_shift]
    · rw [if_neg c, if_neg (mt this.1 c)]
  have total : ∑ j', (levelProd grp k hdiv).prob (fun ω => X ω = j') = 1 := by
    unfold FinProd.prob
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun ω _ => ?_) (levelProd grp k hdiv).sum_weight
    refine (sum_eq_single (X ω) (fun b _ h => if_neg (Ne.symm h)) (fun h => absurd (mem_univ _) h)).trans
      (if_pos rfl)
  simp only [h] at total
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at total
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [eq_div_iff k0, mul_comm]
  exact total

lemma prob_lev (u : ι) (j : ZMod k) :
    (levelProd grp k hdiv).prob (fun ω => lev hdiv ω u = j) = 1 / k :=
  prob_uniform hdiv (fun ω => lev hdiv ω u) {grp u}
    (fun c ω => by rw [lev_shift, if_pos (mem_singleton_self _)]) j

/-- Two pieces in different packets: the difference of their levels is uniform. -/
lemma prob_lev_diff (u v : ι) (huv : grp u ≠ grp v) (d : ZMod k) :
    (levelProd grp k hdiv).prob (fun ω => lev hdiv ω v - lev hdiv ω u = d) = 1 / k :=
  prob_uniform hdiv (fun ω => lev hdiv ω v - lev hdiv ω u) {grp v}
    (fun c ω => by
      rw [lev_shift, lev_shift, if_pos (mem_singleton_self _), if_neg (by simpa using huv)]
      ring) d

/-- Every level holds `|ι| / k` pieces. -/
lemma card_level (ω : (levelProd grp k hdiv).Outcome) (j : ZMod k) :
    (levelSet (lev hdiv ω) j).card * k = Fintype.card ι := by
  classical
  have h1 : (levelSet (lev hdiv ω) j).card
      = ∑ g, (univ.filter fun u : Mem grp g => (ω g : Bal grp k g).1 u = j).card := by
    unfold levelSet
    rw [card_eq_sum_card_fiberwise (f := grp) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun g _ => ?_
    refine (card_bij (fun u _ => u.1) (fun u hu => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => ?_)).symm
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨by rwa [lev_mem], u.2⟩
    · simp only [mem_filter, mem_univ, true_and] at hu
      refine ⟨⟨u, hu.2⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [← lev_mem hdiv ω g ⟨u, hu.2⟩]
      exact hu.1
  rw [h1, sum_mul]
  rw [sum_congr rfl fun g _ => (ω g : Bal grp k g).2 j, ← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv grp)

/-- Places active for the copy `j`: exits of level `j`, entries of level `j+1`. -/
def act (ω : (levelProd grp k hdiv).Outcome) (j : Fin k) (z : ι ⊕ ι) : Bool :=
  Sum.elim (fun u => decide (lev hdiv ω u = (ZMod.finEquiv k j)))
    (fun v => decide (lev hdiv ω v = ZMod.finEquiv k j + 1)) z

end Realization.OneClass
