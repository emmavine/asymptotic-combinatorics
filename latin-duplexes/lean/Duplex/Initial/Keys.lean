module

public import Duplex.Initial.Bridge

@[expose] public section

/-!
# Keys of cells

The key of a cell is the evaluation of the normalised exact phases of the core at its letters outside `X`. With a direction, the arc of
the phase of the direction is added. Two sets of cells with the same degrees in `X` and the same sum of keys have almost the same sum of
signatures: the finite part is the same, and the angles are close.
-/

namespace Duplex.Initial
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {X : Finset (Letter n)} {p q : Letter n}

/-- The additive functions on the normalised exact phases. -/
abbrev Dual (K : Core L) (p q : Letter n) : Type := exactGroup L K.act K.H p q →+ UnitAddCircle

/-- Evaluation at a letter. -/
def ev (K : Core L) (p q : Letter n) (w : Letter n) : Dual K p q :=
  (Pi.evalAddMonoidHom _ w).comp (exactGroup L K.act K.H p q).subtype

def key (K : Core L) (p q : Letter n) (X : Finset (Letter n)) (e : Cell n) : Dual K p q := osum L X (ev K p q) e

/-- The key with the arc of a phase. -/
def arcKey (K : Core L) (p q : Letter n) (X : Finset (Letter n)) (N : ℕ) (τ : Phase n) (e : Cell n) : Dual K p q × ZMod N :=
  (key K p q X e, Signature.arc N (osum L X τ e))

theorem key_apply (χ : exactGroup L K.act K.H p q) (e : Cell n) : key K p q X e χ = osum L X (χ : Phase n) e := by
  rw [key, osum, AddMonoidHom.finsetSum_apply]
  rfl

theorem sum_key_apply (χ : exactGroup L K.act K.H p q) (P : Finset (Cell n)) :
    (∑ e ∈ P, key K p q X e) χ = ∑ e ∈ P, osum L X (χ : Phase n) e := by
  rw [AddMonoidHom.finsetSum_apply]
  exact sum_congr rfl fun e _ => key_apply χ e

theorem sum_of_key {P P' : Finset (Cell n)} (h : ∑ e ∈ P, key K p q X e = ∑ e ∈ P', key K p q X e) :
    ∀ χ ∈ exactGroup L K.act K.H p q, ∑ e ∈ P, osum L X χ e = ∑ e ∈ P', osum L X χ e := fun χ hχ => by
  rw [← sum_key_apply ⟨χ, hχ⟩, ← sum_key_apply ⟨χ, hχ⟩, h]

/-- The sums of a phase, from the sums of the arcs. -/
theorem arc_sum {N : ℕ} [NeZero N] {τ : Phase n} {P P' : Finset (Cell n)}
    (h : ∑ e ∈ P, Signature.arc N (osum L X τ e) = ∑ e ∈ P', Signature.arc N (osum L X τ e)) :
    ‖∑ e ∈ P, osum L X τ e - ∑ e ∈ P', osum L X τ e‖ ≤ (#P + #P') * (1 / N) := by
  have h1 (Q : Finset (Cell n)) : ‖∑ e ∈ Q, osum L X τ e - ZMod.toAddCircle (∑ e ∈ Q, Signature.arc N (osum L X τ e))‖ ≤
      #Q * (1 / N) := by
    rw [map_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => Signature.norm_sub_arc (N := N) _).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have h2 := h1 P
  have h3 := h1 P'
  rw [h] at h2
  have h4 := norm_sub_le (∑ e ∈ P, osum L X τ e - ZMod.toAddCircle (∑ e ∈ P', Signature.arc N (osum L X τ e)))
    (∑ e ∈ P', osum L X τ e - ZMod.toAddCircle (∑ e ∈ P', Signature.arc N (osum L X τ e)))
  rw [sub_sub_sub_cancel_right] at h4
  linarith

/-! ## The signatures -/

variable {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {F₀ : Finset (Cell n)} {I : Finset (Letter n)}
  {O : Output K hL E η Q J h F₀ I} (b : Signature.Basis O.layers.last)

/-- The sum of the signatures of a set of cells. -/
def sigs (P : Finset (Cell n)) : b.G := ∑ e ∈ P, ∑ w ∈ latin L e, b.sig w

theorem sig_zero {w : Letter n} (hw : w ∈ O.last.X) : b.sig w = 0 := Signature.Layers.sig_X b (by rw [O.X_eq]; exact hw)

theorem sigs_hom (hX : X ⊆ O.last.X) {M : Type} [AddCommMonoid M] (φ : b.G →+ M) (P : Finset (Cell n)) :
    φ (sigs b P) = ∑ e ∈ P, osum L X (fun w => φ (b.sig w)) e := by
  rw [sigs, map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [map_sum]
  exact osum_all (fun w hw => by rw [sig_zero b (hX hw), map_zero]) e

variable {b} {P P' : Finset (Cell n)}

theorem sigs_fst (H : Setting K E η Q J h) (hX : X ⊆ O.last.X) (hp : p ∈ K.act) (hq : q ∈ K.act) (hpq : p.1 ≠ q.1)
    (hS : Same L X (live K O.last) P P') (hk : ∑ e ∈ P, key K p q X e = ∑ e ∈ P', key K p q X e) : (sigs b P - sigs b P').1 = 0 := by
  refine AddMonoidHom.ext fun χ => ?_
  have h1 (T : Finset (Cell n)) : (sigs b T).1 χ = ∑ e ∈ T, osum L X (χ : Phase n) e :=
    sigs_hom b hX ((AddMonoidHom.eval χ).comp (AddMonoidHom.fst _ _)) T
  rw [Prod.fst_sub, AddMonoidHom.sub_apply, h1, h1, AddMonoidHom.zero_apply, sub_eq_zero]
  refine exact_sum H.valid.extend H.valid.dense.inside hp hq hpq (O.sizes.admits H) hS (sum_of_key hk) fun e he => ?_
  have h2 := χ.2.2.2.2 e (by rw [last_C]; exact main_sub_dom he)
  rwa [last_L] at h2

theorem sigs_snd (hX : X ⊆ O.last.X) (j : Fin b.d) (T : Finset (Cell n)) : (sigs b T).2 j = ∑ e ∈ T, osum L X (b.θ j) e :=
  sigs_hom b hX ((Pi.evalAddMonoidHom _ j).comp (AddMonoidHom.snd _ _)) T

/-- **Without direction, equal keys give equal signatures.** -/
theorem sigs_eq {O : Output K hL E η Q J 0 F₀ I} {b : Signature.Basis O.layers.last} (H : Setting K E η Q J 0) (hX : X ⊆ O.last.X)
    (hp : p ∈ K.act) (hq : q ∈ K.act) (hpq : p.1 ≠ q.1) (hS : Same L X (live K O.last) P P')
    (hk : ∑ e ∈ P, key K p q X e = ∑ e ∈ P', key K p q X e) : sigs b P - sigs b P' = 0 := by
  refine Prod.ext (sigs_fst H hX hp hq hpq hS hk) (funext fun j => ?_)
  rw [Prod.snd_sub, Pi.sub_apply, sigs_snd hX, sigs_snd hX, exact_sum H.valid.extend H.valid.dense.inside hp hq hpq (O.sizes.admits H)
    hS (sum_of_key hk) (θ_exact b j), sub_self]
  rfl

/-- **With a direction, the angles are close.** -/
theorem sigs_near (H : Setting K E η Q J h) {t : ℝ} {ψ : Phase n} (hd : K.Direction t h ψ) (hX : X ⊆ O.last.X)
    (hp : p ∈ K.act) (hq : q ∈ K.act) (hpq : p.1 ≠ q.1) (hS : Same L X (live K O.last) P P') {N : ℕ} [NeZero N]
    (hk : ∑ e ∈ P, arcKey K p q X N (turn K O.last t h ψ) e = ∑ e ∈ P', arcKey K p q X N (turn K O.last t h ψ) e) (j : Fin b.d) :
    ‖(sigs b P - sigs b P').2 j‖ ≤ n ^ᵣ (E.u / 2 + 3 * η) * b.t j / t * ((#P + #P') * (1 / N)) := by
  have h1 := congrArg Prod.fst hk
  have h2 := congrArg Prod.snd hk
  simp only [Prod.fst_sum, Prod.snd_sum, arcKey] at h1 h2
  obtain ⟨k, h3, h4⟩ := θ_multiple H hd b j
  have h5 := exact_sum H.valid.extend H.valid.dense.inside hp hq hpq (O.sizes.admits H) hS (sum_of_key h1) h4
  have h6 (T : Finset (Cell n)) : ∑ e ∈ T, osum L X (b.θ j - k • turn K O.last t h ψ) e =
      ∑ e ∈ T, osum L X (b.θ j) e - k • ∑ e ∈ T, osum L X (turn K O.last t h ψ) e := by
    rw [smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [osum, osum, osum, smul_sum, ← sum_sub_distrib]
    rfl
  rw [h6, h6] at h5
  have h7 : (sigs b P - sigs b P').2 j = k • (∑ e ∈ P, osum L X (turn K O.last t h ψ) e - ∑ e ∈ P', osum L X (turn K O.last t h ψ) e) := by
    rw [Prod.snd_sub, Pi.sub_apply, sigs_snd hX, sigs_snd hX, smul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp h5
  rw [h7]
  refine (norm_zsmul_le _ _).trans (mul_le_mul ?_ (arc_sum h2) (norm_nonneg _) ?_)
  · rw [Int.norm_eq_abs, le_div_iff₀ hd.pos]
    exact h3
  · exact div_nonneg (mul_nonneg (H.large.pos _).le (b.t_pos j).le) hd.pos.le

/-! ## The number of keys -/

theorem finite_exact (H : Setting K E η Q J h) (hp : p ∈ K.act) (hq : q ∈ K.act) (hpq : p.1 ≠ q.1) :
    Finite (exactGroup L K.act K.H p q) ∧ (Nat.card (exactGroup L K.act K.H p q) : ℝ) ≤ n ^ᵣ (1 + η) := by
  have hη := H.margin
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h0 => by
    have := H.steps
    rw [h0] at this
    norm_num at this
  have h1 : Hot L K.hot K.H (n ^ᵣ (-(E.γ / 2))) :=
    H.valid.isHot.mono subset_rfl (H.large.absorb (by linarith [H.Q_large]) (by expo E))
  obtain ⟨h2, h3⟩ := exactGroup_card H.valid.dense (H.valid.dense.extend subset_rfl subset_rfl H.valid.dense.inside fun v h1 h2 => (h2 h1).elim)
    h1 hp hq hpq hJ (steps_ok H.large H.const₁ H.J_steps)
  refine ⟨h2, h3.trans ?_⟩
  have h4 := H.large.absorb (a := 1) H.const₂ le_rfl
  rwa [← H.large.self] at h4

theorem exists_pair (H : Setting K E η Q J h) : ∃ p ∈ K.act, ∃ q ∈ K.act, p.1 ≠ q.1 := by
  have hn := H.large.n_pos
  have h1 (i : Fin 3) : ∃ x ∈ K.act, x.1 = i := by
    have h2 := H.valid.dense.many i
    have h3 : 0 < #{v ∈ K.act | v.1 = i} := by
      have : (0 : ℝ) < #{v ∈ K.act | v.1 = i} := lt_of_lt_of_le (by positivity) h2
      exact_mod_cast this
    obtain ⟨x, hx⟩ := card_pos.mp h3
    exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  obtain ⟨p, hp, hp'⟩ := h1 0
  obtain ⟨q, hq, hq'⟩ := h1 1
  exact ⟨p, hp, q, hq, by rw [hp', hq']; decide⟩

end

end Duplex.Initial
