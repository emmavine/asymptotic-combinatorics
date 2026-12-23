module

public import ArcMarginals.Realization.Reduction.Energy

@[expose] public section

/-!
# Energy splitting, final conditioning, expansion of contracted arcs
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClass

open Finset Matrix Filter Topology Realization.Slicing Realization.Reduction

/-! ## Energy: it is enough to control the slow functions -/

/-- If the arcs of `σ` carry energy at most `K Q` on the slow space of the walk of `W`, then they carry energy
at most `max (2K) 8` times the block energy on all pairs of functions. -/
theorem thin_of_slow {V : Type} [Fintype V] [DecidableEq V] {W : V → V → ℝ} (hW : Bistochastic₂ W)
    (σ : Equiv.Perm V) {K : ℝ} (K0 : 0 ≤ K)
    (h : ∀ s ∈ slowSpace (placeWalk W) (1 / 2),
      ∑ x, (s (Sum.inl x) - s (Sum.inr (σ x))) ^ 2 ≤ K * Q1 W s)
    (f g : V → ℝ) : ∑ x, (f x - g (σ x)) ^ 2 ≤ max (2 * K) 8 * QW W f g := by
  classical
  obtain ⟨E⟩ := exists_basis W
  set φ : V ⊕ V → ℝ := Sum.elim f g with hφ
  set a : V ⊕ V → ℝ := (star E.U) *ᵥ φ with ha
  have eφ : E.U *ᵥ a = φ := by rw [ha, mulVec_mulVec, E.right, one_mulVec]
  obtain ⟨s, t, hst, hs, hQ, ht⟩ := fast_part hW E a
  rw [eφ] at hst hQ
  have hQW : Q1 W φ = QW W f g := by rw [Q1_elim]; rfl
  have split : ∀ x, (f x - g (σ x)) ^ 2
      ≤ 2 * (s (Sum.inl x) - s (Sum.inr (σ x))) ^ 2
        + (4 * t (Sum.inl x) ^ 2 + 4 * t (Sum.inr (σ x)) ^ 2) := by
    intro x
    have e1 : f x = s (Sum.inl x) + t (Sum.inl x) := by
      have := congrFun hst (Sum.inl x); simpa [hφ] using this
    have e2 : g (σ x) = s (Sum.inr (σ x)) + t (Sum.inr (σ x)) := by
      have := congrFun hst (Sum.inr (σ x)); simpa [hφ] using this
    rw [e1, e2]
    nlinarith [sq_nonneg (s (Sum.inl x) - s (Sum.inr (σ x)) - (t (Sum.inl x) - t (Sum.inr (σ x)))),
      sq_nonneg (t (Sum.inl x) + t (Sum.inr (σ x)))]
  have fast : ∑ x, (4 * t (Sum.inl x) ^ 2 + 4 * t (Sum.inr (σ x)) ^ 2) = 4 * ∑ z, t z ^ 2 := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp σ (fun y => t (Sum.inr y) ^ 2),
      Fintype.sum_sum_type]
    ring
  have s0 : 0 ≤ Q1 W s := Q1_nonneg hW s
  have t0 : 0 ≤ Q1 W t := Q1_nonneg hW t
  have m1 := mul_le_mul_of_nonneg_right (le_max_left (2 * K) 8) s0
  have m2 := mul_le_mul_of_nonneg_right (le_max_right (2 * K) 8) t0
  calc ∑ x, (f x - g (σ x)) ^ 2
      ≤ ∑ x, (2 * (s (Sum.inl x) - s (Sum.inr (σ x))) ^ 2
          + (4 * t (Sum.inl x) ^ 2 + 4 * t (Sum.inr (σ x)) ^ 2)) := sum_le_sum fun x _ => split x
    _ = 2 * (∑ x, (s (Sum.inl x) - s (Sum.inr (σ x))) ^ 2) + 4 * ∑ z, t z ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, fast]
    _ ≤ 2 * (K * Q1 W s) + 4 * (2 * Q1 W t) := by
        have := h s hs
        linarith
    _ ≤ max (2 * K) 8 * QW W f g := by
        rw [← hQW, ← hQ, mul_add]
        linarith

/-! ## Expansion of contracted arcs -/

section Expand

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A permutation of the pieces, expanded to the vertices: `inl p` is the entrance vertex of the piece `p`,
`inr i` the second vertex of the piece `c i` (a contracted arc). -/
noncomputable def expandFun (c : κ ↪ ι) (h : Equiv.Perm ι) : ι ⊕ κ → ι ⊕ κ :=
  Sum.elim (fun p => if hp : ∃ i, c i = p then Sum.inr hp.choose else Sum.inl (h p))
    (fun i => Sum.inl (h (c i)))

lemma expandFun_tail (c : κ ↪ ι) (h : Equiv.Perm ι) (i : κ) :
    expandFun c h (Sum.inl (c i)) = Sum.inr i := by
  have hp : ∃ j, c j = c i := ⟨i, rfl⟩
  simp only [expandFun, Sum.elim_inl, dif_pos hp]
  rw [c.injective hp.choose_spec]

lemma expandFun_free (c : κ ↪ ι) (h : Equiv.Perm ι) {p : ι} (hp : ¬ ∃ i, c i = p) :
    expandFun c h (Sum.inl p) = Sum.inl (h p) := by
  simp only [expandFun, Sum.elim_inl, dif_neg hp]

lemma expandFun_injective (c : κ ↪ ι) (h : Equiv.Perm ι) : Function.Injective (expandFun c h) := by
  rintro (p | i) (q | j) e
  · by_cases hp : ∃ a, c a = p <;> by_cases hq : ∃ b, c b = q
    · obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      rw [expandFun_tail, expandFun_tail, Sum.inr.injEq] at e
      rw [e]
    · obtain ⟨a, rfl⟩ := hp
      rw [expandFun_tail, expandFun_free c h hq] at e
      exact absurd e (by simp)
    · obtain ⟨b, rfl⟩ := hq
      rw [expandFun_tail, expandFun_free c h hp] at e
      exact absurd e (by simp)
    · rw [expandFun_free c h hp, expandFun_free c h hq, Sum.inl.injEq] at e
      rw [h.injective e]
  · exfalso
    by_cases hp : ∃ a, c a = p
    · obtain ⟨a, rfl⟩ := hp
      rw [expandFun_tail] at e
      exact Sum.inr_ne_inl e
    · rw [expandFun_free c h hp] at e
      exact hp ⟨j, (h.injective (Sum.inl.inj e)).symm⟩
  · exfalso
    by_cases hq : ∃ b, c b = q
    · obtain ⟨b, rfl⟩ := hq
      rw [expandFun_tail] at e
      exact Sum.inl_ne_inr e
    · rw [expandFun_free c h hq] at e
      exact hq ⟨i, h.injective (Sum.inl.inj e)⟩
  · have : c i = c j := h.injective (Sum.inl.inj e)
    rw [c.injective this]

/-- The expansion as a permutation. -/
noncomputable def expand (c : κ ↪ ι) (h : Equiv.Perm ι) : Equiv.Perm (ι ⊕ κ) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (expandFun_injective c h))

/-- The expansion of a circuit is a circuit. -/
theorem expand_circuit (c : κ ↪ ι) {h : Equiv.Perm ι} (hc : IsCircuit h) : IsCircuit (expand c h) := by
  set σ := expand c h with hσ
  have app : ∀ z, σ z = expandFun c h z := fun z => rfl
  have one : ∀ z, σ.SameCycle z (σ z) := fun z => ⟨1, by rw [zpow_one]⟩
  have step : ∀ p, σ.SameCycle (Sum.inl p) (Sum.inl (h p)) := by
    intro p
    by_cases hp : ∃ i, c i = p
    · obtain ⟨i, rfl⟩ := hp
      have h1 := one (Sum.inl (c i))
      have h2 := one (Sum.inr i)
      rw [app, expandFun_tail] at h1
      rw [app] at h2
      exact h1.trans h2
    · have := one (Sum.inl p)
      rwa [app, expandFun_free c h hp] at this
  have iter : ∀ (m : ℕ) p, σ.SameCycle (Sum.inl p) (Sum.inl ((h ^ m) p)) := by
    intro m p
    induction m with
    | zero => rw [pow_zero, Equiv.Perm.one_apply]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (step _)
  have inl : ∀ p q, σ.SameCycle (Sum.inl p) (Sum.inl q) := by
    intro p q
    obtain ⟨m, hm⟩ := (hc p q).exists_nat_pow_eq
    rw [← hm]
    exact iter m p
  have any : ∀ z, ∃ p, σ.SameCycle (Sum.inl p) z := by
    rintro (p | i)
    · exact ⟨p, Equiv.Perm.SameCycle.refl _ _⟩
    · refine ⟨c i, ?_⟩
      have := one (Sum.inl (c i))
      rwa [app, expandFun_tail] at this
  intro x y
  obtain ⟨p, hp⟩ := any x
  obtain ⟨q, hq⟩ := any y
  exact hp.symm.trans ((inl p q).trans hq)

end Expand

/-! ## The final conditioning -/

section Condition

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Conditioning a circuit law on thinness, when thinness fails with probability at most `δ` times the
smallest positive weight. -/
theorem approx_of_rare {W : V → V → ℝ} (hW : Bistochastic₂ W) [Nonempty V] {cls : V → ZMod 1}
    {π : Equiv.Perm V → ℝ} (law : CircuitLaw W π) {C ε δ η fl : ℝ} (ε0 : 0 ≤ ε) (δ0 : 0 ≤ δ)
    (dens : ∀ σ, π σ ≤ Real.exp (Fintype.card V + ε * Fintype.card V) * weight W σ)
    (marg_close : ∀ x y, |marg π x y - W x y| ≤ ε * W x y)
    (floor : ∀ x y, W x y ≠ 0 → fl ≤ W x y)
    (rare : prob π (fun σ => ¬ Thin cls W C σ) ≤ η) (η0 : 0 ≤ η) (η2 : η ≤ 1 / 2) (ηfl : η ≤ δ * fl) :
    ∃ π', ApproxLaw C (2 * ε + 4 * δ + 2 * η) W cls π' := by
  classical
  set Z := prob π (fun σ => Thin cls W C σ) with hZ
  have tot : Z + prob π (fun σ => ¬ Thin cls W C σ) = 1 := by
    rw [hZ, ← law.sum_one]
    unfold prob
    rw [← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    by_cases c : Thin cls W C σ <;> simp [c]
  have Zlo : 1 - η ≤ Z := by linarith
  have Zpos : 0 < Z := by linarith
  set π' : Equiv.Perm V → ℝ := fun σ => (if Thin cls W C σ then π σ else 0) / Z with hπ'
  have nn' : ∀ σ, 0 ≤ π' σ := fun σ => div_nonneg (by split_ifs; exacts [law.nonneg σ, le_rfl]) Zpos.le
  have supp : ∀ σ, π' σ ≠ 0 → π σ ≠ 0 ∧ Thin cls W C σ := by
    intro σ h
    by_cases c : Thin cls W C σ
    · refine ⟨fun h0 => h ?_, c⟩
      simp [hπ', h0]
    · exact absurd (by simp [hπ', c]) h
  have inv : Z⁻¹ ≤ 1 + 2 * η := by
    rw [inv_le_iff_one_le_mul₀ Zpos]
    have h1 : (1 + 2 * η) * (1 - η) ≤ (1 + 2 * η) * Z := mul_le_mul_of_nonneg_left Zlo (by linarith)
    have h2 : 0 ≤ η * (1 - 2 * η) := mul_nonneg η0 (by linarith)
    linarith
  have N1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine ⟨π', ⟨⟨nn', ?_, fun σ h => law.supp σ (supp σ h).1⟩, fun σ h => (supp σ h).2, fun x y => ?_,
    fun σ => ?_⟩⟩
  · simp only [hπ']
    rw [← sum_div, div_eq_one_iff_eq Zpos.ne', hZ]
    unfold prob
    exact sum_congr rfl fun σ _ => by congr
  · set A := prob π (fun σ => σ x = y ∧ Thin cls W C σ) with hA
    have e : marg π' x y = A / Z := by
      rw [hA]
      unfold marg prob
      rw [sum_div]
      refine sum_congr rfl fun σ _ => ?_
      by_cases c1 : σ x = y <;> by_cases c2 : Thin cls W C σ <;> simp [hπ', c1, c2]
    have le1 : A ≤ marg π x y := by
      unfold marg prob at *
      rw [hA]
      refine sum_le_sum fun σ _ => ?_
      by_cases c1 : σ x = y <;> by_cases c2 : Thin cls W C σ <;> simp [c1, c2, law.nonneg σ]
    have le2 : marg π x y ≤ A + η := by
      refine le_trans ?_ (add_le_add_right rare A)
      unfold marg prob
      rw [hA]
      unfold prob
      rw [← sum_add_distrib]
      refine sum_le_sum fun σ _ => ?_
      by_cases c1 : σ x = y <;> by_cases c2 : Thin cls W C σ <;> simp [c1, c2, law.nonneg σ]
    have A0 : 0 ≤ A := by
      rw [hA]; unfold prob
      refine sum_nonneg fun σ _ => ?_
      split_ifs <;> first | exact le_rfl | exact law.nonneg σ
    have mc := abs_le.1 (marg_close x y)
    have W0 := hW.nonneg x y
    have W1 : W x y ≤ 1 :=
      (single_le_sum (f := fun y => W x y) (fun y _ => hW.nonneg x y) (mem_univ y)).trans_eq (hW.row x)
    have eW : 0 ≤ (2 * ε + 4 * δ + 2 * η) * W x y := mul_nonneg (by linarith) W0
    rcases eq_or_ne (W x y) 0 with w0 | w0
    · have : marg π x y = 0 := by
        have h1 := marg_close x y
        rw [w0, mul_zero, sub_zero] at h1
        exact abs_nonpos_iff.1 h1
      have A00 : A = 0 := le_antisymm (this ▸ le1) A0
      rw [e, A00, zero_div, w0]; simp
    have ηW : η ≤ δ * W x y := ηfl.trans (mul_le_mul_of_nonneg_left (floor x y w0) δ0)
    have key : |A - Z * W x y| ≤ (ε + 2 * δ) * W x y := by
      have Z1 : Z ≤ 1 := by
        have : 0 ≤ prob π (fun σ => ¬ Thin cls W C σ) := by
          unfold prob
          refine sum_nonneg fun σ _ => ?_
          split_ifs <;> first | exact le_rfl | exact law.nonneg σ
        linarith
      have h1 : Z * W x y ≤ W x y := mul_le_of_le_one_left W0 Z1
      have h2 : (1 - η) * W x y ≤ Z * W x y := mul_le_mul_of_nonneg_right Zlo W0
      have h3 : η * W x y ≤ η := mul_le_of_le_one_right η0 W1
      have h4 : 0 ≤ δ * W x y := mul_nonneg δ0 W0
      rw [abs_le]
      constructor <;> linarith [mc.1, mc.2]
    rw [e, show A / Z - W x y = (A - Z * W x y) / Z by field_simp, abs_div, abs_of_pos Zpos,
      div_le_iff₀ Zpos]
    refine key.trans ?_
    have h1 : (1 / 2 : ℝ) ≤ Z := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 eW
    have h3 : 0 ≤ η * W x y := mul_nonneg η0 W0
    linarith
  · have w0 : 0 ≤ weight W σ := prod_nonneg fun x _ => hW.nonneg _ _
    have h1 : π' σ ≤ π σ * Z⁻¹ := by
      rw [← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ Zpos.le
      split_ifs <;> first | exact le_rfl | exact law.nonneg σ
    refine h1.trans ?_
    have h2 : Z⁻¹ ≤ Real.exp (2 * η * Fintype.card V) := by
      refine inv.trans ((add_comm _ _).le.trans ((Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)))
      exact le_mul_of_one_le_right (by linarith) N1
    refine (mul_le_mul (dens σ) h2 (inv_nonneg.2 Zpos.le) (mul_nonneg (Real.exp_pos _).le w0)).trans ?_
    rw [mul_right_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) w0
    have : 0 ≤ (ε + 4 * δ) * (Fintype.card V : ℝ) := mul_nonneg (by linarith) (by positivity)
    linarith

end Condition

end Realization.OneClass
