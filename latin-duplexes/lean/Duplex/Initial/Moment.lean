module

public import Duplex.Initial.Charge

@[expose] public section

/-!
# The initial roles with a direction

The keys contain the arc of the phase of the direction. Their number is at most `n ^ 0.46`, hence few cells are rare.
-/

namespace Duplex.Initial
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Output K hL E η Q J h F₀ I} {b : Signature.Basis O.layers.last}
  {p q : Letter n} {t ω : ℝ} {ψ : Phase n}

/-- The number of arcs. -/
def arcs (E : Exps) (n : ℕ) (t : ℝ) : ℕ := ⌈n ^ᵣ (1 + 4 * E.Δ) / t⌉₊

theorem arcs_ge (H : Setting K E η Q J h) (ht : 0 < t) : (arcs E n t : ℝ)⁻¹ ≤ t * n ^ᵣ (-1 - 4 * E.Δ) := by
  have h1 : 0 < n ^ᵣ (1 + 4 * E.Δ) / t := div_pos (H.large.pos _) ht
  refine (inv_anti₀ h1 (Nat.le_ceil _)).trans_eq ?_
  rw [inv_div, div_eq_mul_inv, H.large.inv]
  congr 2
  ring

theorem good_arc (H : Setting K E η Q J h) (hd : K.Direction t h ψ) (hp : p ∈ K.act) (hq : q ∈ K.act) (hpq : p.1 ≠ q.1)
    [NeZero (arcs E n t)] : Good O b (arcKey K p q (O.sel.X 0) (arcs E n t) (turn K O.last t h ψ)) := fun P P' hS _ hP hP' hk => by
  have hη := H.margin
  have hl := H.large
  have ht := hd.pos
  refine ⟨sigs_fst H X_last hp hq hpq hS (by
    have h1 := congrArg Prod.fst hk
    simpa only [Prod.fst_sum, arcKey] using h1), fun j => ?_⟩
  refine (sigs_near (b := b) H hd X_last hp hq hpq hS hk j).trans ?_
  have hb := b.t_pos j
  have h1 : (#P + #P' : ℝ) * (1 / arcs E n t) ≤ 4 * n ^ᵣ (E.s₀ + E.Δ + E.ε) * (t * n ^ᵣ (-1 - 4 * E.Δ)) := by
    rw [one_div]
    exact mul_le_mul (by linarith) (arcs_ge H ht) (by positivity) (by have := hl.pos (E.s₀ + E.Δ + E.ε); positivity)
  have h2 : n ^ᵣ (E.u / 2 + 3 * η) * b.t j / t * (4 * n ^ᵣ (E.s₀ + E.Δ + E.ε) * (t * n ^ᵣ (-1 - 4 * E.Δ))) =
      4 * n ^ᵣ (E.u / 2 + 3 * η + (E.s₀ + E.Δ + E.ε) + (-1 - 4 * E.Δ)) * b.t j := by
    have h3 : ∀ x y z w : ℝ, x * w / t * (4 * y * (t * z)) = 4 * (x * y * z) * w := fun x y z w => by field_simp
    rw [h3, hl.mul, hl.mul]
  refine (mul_le_mul_of_nonneg_left h1 (by have := hl.pos (E.u / 2 + 3 * η); positivity)).trans (h2.trans_le ?_)
  exact mul_le_mul_of_nonneg_right (hl.absorb (by linarith [H.Q_large]) (by expo E)) hb.le

/-- **The number of keys.** -/
theorem card_arc (H : Setting K E η Q J h) (hd : K.Direction t h ψ) (ht : t ≤ n ^ᵣ 1.001) (hp : p ∈ K.act) (hq : q ∈ K.act)
    (hpq : p.1 ≠ q.1) : (Nat.card (exactGroup L K.act K.H p q) : ℝ) * arcs E n t ≤ n ^ᵣ 0.46 := by
  have hη := H.margin
  have hl := H.large
  have ht0 := hd.pos
  set c : ℝ := (Nat.card (exactGroup L K.act K.H p q) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have h1 : c * (n ^ᵣ 1.55 / t) ≤ n ^ᵣ 1.001 := (mul_le_mul_of_nonneg_left (le_max_right _ _) hc).trans (hd.group p hp q hq hpq)
  have h2 : c / t ≤ n ^ᵣ (-0.549) := by
    have h3 : c / t = c * (n ^ᵣ 1.55 / t) * n ^ᵣ (-1.55) := by
      rw [← hl.inv]
      have := hl.pos 1.55
      field_simp
    rw [h3]
    exact hl.le_mul h1 le_rfl (hl.pos _).le (by norm_num)
  have h3 : c ≤ n ^ᵣ 0.452 := by
    rw [← div_mul_cancel₀ c ht0.ne']
    exact hl.le_mul h2 ht ht0.le (by norm_num)
  have h4 : c * (n ^ᵣ (1 + 4 * E.Δ) / t) ≤ n ^ᵣ 0.452 := by
    rw [mul_div_assoc', mul_comm c, mul_div_assoc]
    exact hl.le_mul (le_refl (n ^ᵣ (1 + 4 * E.Δ))) h2 (by positivity) (by expo E)
  have h5 : (arcs E n t : ℝ) ≤ n ^ᵣ (1 + 4 * E.Δ) / t + 1 := (Nat.ceil_lt_add_one (div_pos (hl.pos _) ht0).le).le
  refine (mul_le_mul_of_nonneg_left h5 hc).trans ?_
  rw [mul_add, mul_one]
  exact hl.le_add h4 h3 (by expo E) (by expo E)

/-- **The case of one direction.** -/
theorem initial_moment (H : Setting K E η Q J h) (hd : K.Direction t h ψ) (ht : t ≤ n ^ᵣ 1.001) {g : Exchange.Grid O.sel b.G}
    (ha : g.a = b.sig) (hball : ∀ (r : ℝ) (y : b.G), y ∈ g.gauge.ball r ↔ y.1 = 0 ∧ ∀ j, ‖y.2 j‖ ≤ r * b.t j) :
    ∃ Bad : Finset (Cell n), (#Bad : ℝ) ≤ n ^ᵣ (2 - E.u) ∧ ∀ f ∈ O.last.F, f ∉ Bad → ∃ kept, (g.request f kept).Initial g.site E n := by
  classical
  have hη := H.margin
  have hη0 := H.eta
  have hl := H.large
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair H
  obtain ⟨hfin, hcard⟩ := finite_dual H hp hq hpq
  have hN : NeZero (arcs E n t) := ⟨(Nat.ceil_pos.mpr (div_pos (hl.pos _) hd.pos)).ne'⟩
  have := Fintype.ofFinite (Dual K p q)
  set D := roles O (allowed O g.c)
  let κ := arcKey K p q (O.sel.X 0) (arcs E n t) (turn K O.last t h ψ)
  have hA : (Fintype.card (Dual K p q × ZMod (arcs E n t)) : ℝ) ≤ n ^ᵣ 0.46 := by
    rw [Fintype.card_prod, ZMod.card, ← Nat.card_eq_fintype_card, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)).trans (card_arc H hd ht hp hq hpq)
  refine exists_of_rare H ha hball (good_arc H hd hp hq hpq) (κ := κ) (hA.trans (hl.mono (by linarith)))
    (Z := {e ∈ D.R | D.Rare κ (few n + 1) e}) (fun e he hr => mem_filter.mpr ⟨he, hr⟩) ?_
  have h1 := card_le_mul_card_image (f := fun e => (D.ρ e, κ e)) ({e ∈ D.R | D.Rare κ (few n + 1) e} : Finset (Cell n)) (few n + 1)
    fun a ha => by
      obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      refine le_trans (card_le_card (t := D.cls κ (D.ρ e) (κ e)) fun e' he' => ?_) (le_of_lt (mem_filter.mp he).2)
      obtain ⟨h2, h3⟩ := mem_filter.mp he'
      exact Roles.mem_cls.mpr ⟨(mem_filter.mp h2).1, congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  have h2 : #(({e ∈ D.R | D.Rare κ (few n + 1) e} : Finset (Cell n)).image fun e => (D.ρ e, κ e)) ≤
      #(O.sel.X 0) * Fintype.card (Dual K p q × ZMod (arcs E n t)) := by
    rw [← card_univ, ← card_product]
    refine card_le_card fun a ha => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨D.role_X e (mem_filter.mp he).1, mem_univ _⟩
  have h3 := h1.trans (Nat.mul_le_mul_left _ h2)
  refine le_trans (by exact_mod_cast h3) (hl.le_mul (a := 0.40 + η) (b := 0.5) (few_le H) (Y := #(O.sel.X 0) *
    (Fintype.card (Dual K p q × ZMod (arcs E n t)) : ℝ)) ?_ (by positivity) (by expo E))
  exact hl.le_mul O.sel.card_X₀ hA (Nat.cast_nonneg _) (by expo E)

end

end Duplex.Initial
