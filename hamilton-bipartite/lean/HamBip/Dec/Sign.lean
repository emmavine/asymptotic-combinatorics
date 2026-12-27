module

public import HamBip.Dec.Hits

/-!
# The signs

* `sign_balance`: `sg π ψ = 1` if all the pairs of rows and all the pairs of columns are Hamiltonian;
* `sum_sign`: if the cell `γ ∉ U` is free for `β ∉ U`, the mean of the sign of `τ_β τ'_β⁻¹` on `ZU U` is `0`. The involution exchanges two
  symbols in the two rows of a pair (or in the two columns): `M₀⁻¹ M₁` does not change;
* `exists_free`: a non-empty set of cells which is not full has a free cell for some other cell.
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open LatinSeq.SmallBlock (cells Tup mem_cells)
open scoped Classical

noncomputable section

variable {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))}

/-! ## The relation of the signs -/

theorem sign_long {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {σ : Perm X} (h : Long σ) :
    Perm.sign σ = -(-1) ^ Fintype.card X := by
  by_cases h1 : Fintype.card X = 1
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.1 h1.le
    rw [Subsingleton.elim σ 1, h1]; simp
  · have h2 : 2 ≤ Fintype.card X := by have := Fintype.card_pos (α := X); omega
    have ne : ∀ x, σ x ≠ x := fun x => LongCycle.Long.apply_ne h2 h x
    have sup : σ.support = univ := eq_univ_iff_forall.2 fun x => Perm.mem_support.2 (ne x)
    have cyc : σ.IsCycle := ⟨Classical.arbitrary X, ne _, fun y _ => h _ y⟩
    rw [cyc.sign, sup, card_univ]

theorem sign_ham [Nonempty (Fin n)] {M₀ M₁ : Perm (Fin n)} (h : IsHam M₀ M₁) : Perm.sign M₀ * Perm.sign M₁ = -(-1) ^ n := by
  have := sign_long (σ := M₀⁻¹ * M₁) h
  rw [Perm.sign_mul, Perm.sign_inv, Fintype.card_fin] at this
  exact this

theorem prod_pairs {A : Type*} [CommMonoid A] (f : Fin (2 * m) → A) : ∏ i, f i = ∏ a : Fin m, (f (ix a 0) * f (ix a 1)) := by
  rw [← prod_fiberwise_of_maps_to (t := (univ : Finset (Fin m))) (g := pr) fun _ _ => mem_univ _]
  refine prod_congr rfl fun a _ => ?_
  have : (univ.filter fun i : Fin (2 * m) => pr i = a) = {ix a 0, ix a 1} := by
    ext i; rw [mem_filter, mem_insert, mem_singleton, eq_ix]; simp
  rw [this, prod_pair (ix_ne a)]

/-- **The relation of the signs.** -/
theorem sign_rel (g : Tup (cells π) (cells ψ)) :
    (∏ j, Perm.sign (colM g j)) * ∏ u, Perm.sign (π u) = (∏ v, Perm.sign (ψ v)) * ∏ i, Perm.sign (rowM g i) := by
  have key : (prodCongrLeft fun j => colM g j : Perm (Fin n × Fin (2 * m))) * prodCongrRight (fun u => π u) =
      prodCongrRight (fun v => ψ v) * prodCongrLeft fun i => rowM g i := by
    refine Equiv.ext fun x => ?_
    obtain ⟨u, i⟩ := x
    have hu : u ∈ cells π (toLex (i, π u i)) := mem_cells.2 rfl
    have e1 : ψ (rowM g i u) i = π u i := mem_cells.1 (g (toLex (i, π u i)) ⟨u, hu⟩).2
    have e2 : colM g (π u i) u = rowM g i u := by
      have gen : ∀ (i' : Fin (2 * m)) (h' : u ∈ cells π (toLex (i', π u i))), i' = i →
          (g (toLex (i', π u i)) ⟨u, h'⟩).1 = (g (toLex (i, π u i)) ⟨u, hu⟩).1 := by
        intro i' h' e; subst e; rfl
      exact gen _ _ ((π u).symm_apply_apply i)
    change (colM g (π u i) u, π u i) = (rowM g i u, ψ (rowM g i u) i)
    rw [e1, e2]
  have := congrArg Perm.sign key
  rwa [Perm.sign_mul, Perm.sign_mul, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight, Perm.sign_prodCongrRight,
    Perm.sign_prodCongrLeft] at this

theorem sign_balance (hn : 1 ≤ n) (g : Tup (cells π) (cells ψ)) (h1 : ∀ a, RowH a g) (h2 : ∀ a, ColH a g) : sg π ψ = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have r := sign_rel g
  rw [prod_pairs, prod_pairs, prod_congr rfl fun a _ => sign_ham (h1 a), prod_congr rfl fun a _ => sign_ham (h2 a), mul_comm] at r
  have e : ∏ u, Perm.sign (π u) = ∏ v, Perm.sign (ψ v) := mul_right_cancel r
  unfold sg
  have e' : ∏ u, (Perm.sign (π u) : ℤ) = ∏ v, (Perm.sign (ψ v) : ℤ) := by
    have := congrArg (Units.val : ℤˣ → ℤ) e
    simpa using this
  rw [e', ← prod_mul_distrib]
  exact prod_eq_one fun v _ => by rcases Int.units_eq_one_or (Perm.sign (ψ v)) with h | h <;> rw [h] <;> rfl

/-! ## Two symbols exchanged -/

section relabel
variable {y₁ y₂ : Fin n}

/-- The exchange of `y₁` and `y₂` in a cell. -/
def swp (ψ : Fin n → Perm (Fin (2 * m))) (y₁ y₂ : Fin n) (c : Ce (2 * m)) : Perm {y // y ∈ cells ψ c} :=
  if h : y₁ ∈ cells ψ c ∧ y₂ ∈ cells ψ c then swap ⟨y₁, h.1⟩ ⟨y₂, h.2⟩ else 1

theorem swp_swp (c : Ce (2 * m)) : (swp ψ y₁ y₂ c).trans (swp ψ y₁ y₂ c) = Equiv.refl _ := by
  unfold swp; split_ifs
  · exact swap_swap _ _
  · rfl

theorem swp_val {c : Ce (2 * m)} (h : y₁ ∈ cells ψ c ∧ y₂ ∈ cells ψ c) (y : {y // y ∈ cells ψ c}) : (swp ψ y₁ y₂ c y).1 = swap y₁ y₂ y.1 := by
  unfold swp; rw [dif_pos h]
  by_cases e1 : y = ⟨y₁, h.1⟩
  · rw [e1, swap_apply_left, swap_apply_left]
  · by_cases e2 : y = ⟨y₂, h.2⟩
    · rw [e2, swap_apply_right, swap_apply_right]
    · rw [swap_apply_of_ne_of_ne e1 e2, swap_apply_of_ne_of_ne (fun q => e1 (Subtype.ext q)) fun q => e2 (Subtype.ext q)]

/-- `y₁` and `y₂` are exchanged in the cells of `D`. -/
def rl (y₁ y₂ : Fin n) (D : Finset (Ce (2 * m))) (g : Tup (cells π) (cells ψ)) : Tup (cells π) (cells ψ) := fun c =>
  if c ∈ D then (g c).trans (swp ψ y₁ y₂ c) else g c

theorem rl_rl (D : Finset (Ce (2 * m))) (g : Tup (cells π) (cells ψ)) : rl y₁ y₂ D (rl y₁ y₂ D g) = g := by
  funext c; unfold rl
  split_ifs
  · rw [Equiv.trans_assoc, swp_swp, Equiv.trans_refl]
  · rfl

/-- **The pair of lines remains Hamiltonian.** -/
theorem ham_rl (L : Line π ψ) (g : Tup (cells π) (cells ψ)) {c₀ c₁ : Ce (2 * m)} (h0 : c₀ ∈ L.D 0) (h1 : c₁ ∈ L.D 1)
    (m0 : y₁ ∈ cells ψ c₀ ∧ y₂ ∈ cells ψ c₀) (m1 : y₁ ∈ cells ψ c₁ ∧ y₂ ∈ cells ψ c₁) (D : Finset (Ce (2 * m)))
    (hD : ∀ c ∈ L.all, c ∈ D ↔ c = c₀ ∨ c = c₁) {M : Fin 2 → Perm (Fin n)} (hM : ∀ ε, L.IsMat g ε (M ε)) :
    L.Ham (rl y₁ y₂ D g) ↔ L.Ham g := by
  -- the cell of a line which contains `y₁` or `y₂`
  have key : ∀ ε, ∃ d ∈ L.D ε, (d = c₀ ∨ d = c₁) ∧ y₁ ∈ cells ψ d ∧ y₂ ∈ cells ψ d := by
    intro ε; fin_cases ε
    exacts [⟨c₀, h0, .inl rfl, m0⟩, ⟨c₁, h1, .inr rfl, m1⟩]
  have mat : ∀ ε, L.IsMat (rl y₁ y₂ D g) ε (swap y₁ y₂ * M ε) := by
    intro ε u
    obtain ⟨d, d1, d2, d3, d4⟩ := key ε
    obtain ⟨c, hc⟩ : ∃ c, L.ln ε (.inl u) = c := ⟨_, rfl⟩
    have ca : c ∈ L.all := hc ▸ L.ln_all ε _
    have cD : c ∈ L.D ε := hc ▸ L.ln_mem ε _
    have hu : u ∈ cells π c := in_inl.1 (hc ▸ L.ln_in ε _)
    have h := hM ε u
    have e0 : L.he ε (.inl u) = (c, .inl u) := by unfold Line.he; rw [hc]
    rw [e0, TD_apply, if_pos ca, edge_l g hu] at h
    have hMu : M ε u = (g c ⟨u, hu⟩).1 := (Sum.inr.inj (congrArg Prod.snd h)).symm
    rw [e0, TD_apply, if_pos ca, edge_l _ hu, Perm.mul_apply, hMu]
    have val : (rl y₁ y₂ D g c ⟨u, hu⟩).1 = swap y₁ y₂ (g c ⟨u, hu⟩).1 := by
      unfold rl
      by_cases hcD : c ∈ D
      · rw [if_pos hcD]
        have : y₁ ∈ cells ψ c ∧ y₂ ∈ cells ψ c := by
          rcases (hD c ca).1 hcD with e | e
          exacts [e ▸ m0, e ▸ m1]
        exact swp_val this _
      · rw [if_neg hcD]
        have no : ∀ y, y ∈ cells ψ d → y ≠ (g c ⟨u, hu⟩).1 := by
          intro y hy e
          have a1 := L.ln_uniq ε (.inr y) d d1 (in_inr.2 hy)
          have a2 := L.ln_uniq ε (.inr y) c cD (in_inr.2 (e ▸ (g c ⟨u, hu⟩).2))
          exact hcD ((hD c ca).2 (by rw [a2, ← a1]; exact d2))
        exact (swap_apply_of_ne_of_ne (no _ d3).symm (no _ d4).symm).symm
    unfold Line.he
    rw [← val]
    exact Prod.ext (L.ln_uniq ε _ c cD (in_inr.2 (rl y₁ y₂ D g c ⟨u, hu⟩).2)) rfl
  rw [Line.Ham, Line.Ham, ← L.ham_iff _ (mat 0) (mat 1), ← L.ham_iff _ (hM 0) (hM 1)]
  have : (swap y₁ y₂ * M 0)⁻¹ * (swap y₁ y₂ * M 1) = (M 0)⁻¹ * M 1 := by group
  unfold IsHam; rw [this]

end relabel

/-! ## The mean of the sign -/

/-- `γ` is free for `β`, when it is not yet shared: the other row and another column, or the other column and another row. -/
def Fr (β γ : Ce (2 * m)) : Prop :=
  ((ofLex γ).1 = sw (ofLex β).1 ∧ (ofLex γ).2 ≠ (ofLex β).2) ∨ ((ofLex γ).2 = sw (ofLex β).2 ∧ (ofLex γ).1 ≠ (ofLex β).1)

/-- The sign of `τ_β τ'_β⁻¹`. -/
def sgb (β : Ce (2 * m)) (τ τ' : Tup (cells π) (cells ψ)) : ℝ := ((Perm.sign ((τ β).trans (τ' β).symm : Perm {x // x ∈ cells π β}) : ℤ) : ℝ)

theorem sgb_neg {β : Ce (2 * m)} {σ σ' : Forth π ψ β} {y₁ y₂ : Fin n} (hy : y₁ ≠ y₂) (h : y₁ ∈ cells ψ β ∧ y₂ ∈ cells ψ β) :
    Perm.sign ((σ.trans (swp ψ y₁ y₂ β)).trans σ'.symm : Perm {x // x ∈ cells π β}) = -Perm.sign (σ.trans σ'.symm : Perm {x // x ∈ cells π β}) ∧
    Perm.sign (σ.trans (σ'.trans (swp ψ y₁ y₂ β)).symm : Perm {x // x ∈ cells π β}) = -Perm.sign (σ.trans σ'.symm : Perm {x // x ∈ cells π β}) := by
  have hy' : (⟨y₁, h.1⟩ : {y // y ∈ cells ψ β}) ≠ ⟨y₂, h.2⟩ := fun e => hy (congrArg Subtype.val e)
  have e0 : swp ψ y₁ y₂ β = swap ⟨y₁, h.1⟩ ⟨y₂, h.2⟩ := by unfold swp; rw [dif_pos h]
  have e1 : ((σ.trans (swp ψ y₁ y₂ β)).trans σ'.symm : Perm {x // x ∈ cells π β}) =
      swap (σ'.symm ⟨y₁, h.1⟩) (σ'.symm ⟨y₂, h.2⟩) * (σ.trans σ'.symm : Perm {x // x ∈ cells π β}) := by
    refine Equiv.ext fun x => ?_
    rw [Perm.mul_apply, e0]
    change σ'.symm (swap _ _ (σ x)) = swap _ _ (σ'.symm (σ x))
    exact (σ'.symm.injective.swap_apply _ _ _).symm
  have e2 : (σ.trans (σ'.trans (swp ψ y₁ y₂ β)).symm : Perm {x // x ∈ cells π β}) = ((σ.trans (swp ψ y₁ y₂ β)).trans σ'.symm : Perm {x // x ∈ cells π β}) := by
    refine Equiv.ext fun x => ?_
    change σ'.symm ((swp ψ y₁ y₂ β).symm (σ x)) = σ'.symm (swp ψ y₁ y₂ β (σ x))
    rw [e0, symm_swap]
  have s1 : Perm.sign (swap (σ'.symm ⟨y₁, h.1⟩) (σ'.symm ⟨y₂, h.2⟩)) = -1 := Perm.sign_swap fun e => hy' (σ'.symm.injective e)
  rw [e2, e1, Perm.sign_mul, s1, neg_one_mul]
  exact ⟨rfl, rfl⟩

theorem mem_D_or {k : ℕ} {π ψ : Fin n → Perm (Fin k)} (L : Line π ψ) {c d : Ce k} (hc : c ∈ L.all) (hd : d ∈ L.all)
    (h : ∀ ε, ¬(c ∈ L.D ε ∧ d ∈ L.D ε)) : (c ∈ L.D 0 ∧ d ∈ L.D 1) ∨ (d ∈ L.D 0 ∧ c ∈ L.D 1) := by
  rcases L.mem_all.1 hc with a | a <;> rcases L.mem_all.1 hd with b | b
  · exact absurd ⟨a, b⟩ (h 0)
  · exact .inl ⟨a, b⟩
  · exact .inr ⟨b, a⟩
  · exact absurd ⟨a, b⟩ (h 1)

/-- **The mean of the sign is `0` if there is a free cell.** -/
theorem sum_sign {U : Finset (Ce (2 * m))} {β γ : Ce (2 * m)} (hβ : β ∉ U) (hγ : γ ∉ U) (hf : Fr β γ)
    (two : ∃ y₁ y₂, y₁ ≠ y₂ ∧ (y₁ ∈ cells ψ β ∧ y₂ ∈ cells ψ β) ∧ y₁ ∈ cells ψ γ ∧ y₂ ∈ cells ψ γ) :
    ∑ q : Tup (cells π) (cells ψ) × Tup (cells π) (cells ψ), (if ZU U q.1 q.2 then sgb β q.1 q.2 else 0) = 0 := by
  obtain ⟨y₁, y₂, hy, h1, h2⟩ := two
  have βγ : γ ≠ β := by
    rintro rfl
    rcases hf with ⟨a, b⟩ | ⟨a, b⟩
    exacts [b rfl, b rfl]
  set D : Finset (Ce (2 * m)) := {β, γ} with hD
  have mD : ∀ c, c ∈ D ↔ c = β ∨ c = γ := fun c => by rw [hD, mem_insert, mem_singleton]
  have DU : ∀ c ∈ D, c ∉ U := fun c hc => by rcases (mD c).1 hc with rfl | rfl <;> assumption
  -- a line which contains the two cells keeps its property
  have keep : ∀ (L : Line π ψ) (g : Tup (cells π) (cells ψ)) (M : Fin 2 → Perm (Fin n)), (∀ ε, L.IsMat g ε (M ε)) → β ∈ L.all → γ ∈ L.all →
      (∀ ε, ¬(β ∈ L.D ε ∧ γ ∈ L.D ε)) → (L.Ham (rl y₁ y₂ D g) ↔ L.Ham g) := by
    intro L g M hM a b h
    rcases mem_D_or L a b h with ⟨c, d⟩ | ⟨c, d⟩
    · exact ham_rl L g c d h1 h2 D (fun c _ => mD c) hM
    · exact ham_rl L g c d h2 h1 D (fun c _ => (mD c).trans or_comm) hM
  have off : ∀ (L : Line π ψ) (g : Tup (cells π) (cells ψ)), β ∉ L.all → γ ∉ L.all → (L.Ham (rl y₁ y₂ D g) ↔ L.Ham g) := by
    intro L g a b
    refine ham_congr L fun c hc => if_neg fun q => ?_
    rcases (mD c).1 q with rfl | rfl
    exacts [a hc, b hc]
  have at' : ∀ g : Tup (cells π) (cells ψ), rl y₁ y₂ D g β = (g β).trans (swp ψ y₁ y₂ β) := fun g => if_pos ((mD β).2 (.inl rfl))
  rcases hf with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · -- the rows of `τ`
    have rows : ∀ g : Tup (cells π) (cells ψ), (∀ a, (RL a).Ham (rl y₁ y₂ D g)) ↔ ∀ a, (RL a).Ham g := by
      refine fun g => forall_congr' fun a => ?_
      by_cases ha : pr (ofLex β).1 = a
      · refine keep _ g (fun ε => rowM g (ix a ε)) (row_mat g a) (mem_RL'.2 ha) (mem_RL'.2 (by rw [f1, pr_sw, ha])) fun ε q => ?_
        have e1 : (ofLex β).1 = ix a ε := (mem_filter.1 q.1).2
        have e2 : (ofLex γ).1 = ix a ε := (mem_filter.1 q.2).2
        rw [f1, e1] at e2; exact sw_ne _ e2
      · exact off _ g (fun q => ha (mem_RL'.1 q)) fun q => ha (by have := mem_RL'.1 q; rwa [f1, pr_sw] at this)
    have mixe : ∀ τ τ' : Tup (cells π) (cells ψ), mix U (rl y₁ y₂ D τ) τ' = mix U τ τ' := by
      intro τ τ'; funext c; unfold mix
      split_ifs with hc
      · exact if_neg fun q => DU c q hc
      · rfl
    let Θ : Perm (Tup (cells π) (cells ψ) × Tup (cells π) (cells ψ)) :=
      ⟨fun q => (rl y₁ y₂ D q.1, q.2), fun q => (rl y₁ y₂ D q.1, q.2), fun q => Prod.ext (rl_rl D q.1) rfl, fun q => Prod.ext (rl_rl D q.1) rfl⟩
    have hs := Equiv.sum_comp Θ fun q => (if ZU U q.1 q.2 then sgb β q.1 q.2 else 0 : ℝ)
    have hn : ∀ q : Tup (cells π) (cells ψ) × Tup (cells π) (cells ψ), (if ZU U (Θ q).1 (Θ q).2 then sgb β (Θ q).1 (Θ q).2 else 0 : ℝ) =
        -(if ZU U q.1 q.2 then sgb β q.1 q.2 else 0) := by
      rintro ⟨τ, τ'⟩
      have z : ZU U (rl y₁ y₂ D τ) τ' ↔ ZU U τ τ' := by unfold ZU; rw [rows, mixe]
      have s : sgb β (rl y₁ y₂ D τ) τ' = -sgb β τ τ' := by
        unfold sgb; rw [at', (sgb_neg hy h1).1]; push_cast; rfl
      change (if ZU U (rl y₁ y₂ D τ) τ' then sgb β (rl y₁ y₂ D τ) τ' else 0 : ℝ) = _
      rw [s, if_congr z rfl rfl]; split_ifs <;> simp
    rw [sum_congr rfl fun q _ => hn q, sum_neg_distrib] at hs
    linarith
  · -- the columns of `τ'`
    have cols : ∀ g : Tup (cells π) (cells ψ), (∀ a, (CL a).Ham (rl y₁ y₂ D g)) ↔ ∀ a, (CL a).Ham g := by
      refine fun g => forall_congr' fun a => ?_
      by_cases ha : pr (ofLex β).2 = a
      · refine keep _ g (fun ε => colM g (ix a ε)) (col_mat g a) (mem_CL'.2 ha) (mem_CL'.2 (by rw [f1, pr_sw, ha])) fun ε q => ?_
        have e1 : (ofLex β).2 = ix a ε := (mem_filter.1 q.1).2
        have e2 : (ofLex γ).2 = ix a ε := (mem_filter.1 q.2).2
        rw [f1, e1] at e2; exact sw_ne _ e2
      · exact off _ g (fun q => ha (mem_CL'.1 q)) fun q => ha (by have := mem_CL'.1 q; rwa [f1, pr_sw] at this)
    have mixe : ∀ τ τ' : Tup (cells π) (cells ψ), mix U τ (rl y₁ y₂ D τ') = rl y₁ y₂ D (mix U τ τ') := by
      intro τ τ'; funext c
      by_cases hc : c ∈ U
      · have a1 : mix U τ (rl y₁ y₂ D τ') c = τ c := if_pos hc
        have a2 : rl y₁ y₂ D (mix U τ τ') c = mix U τ τ' c := if_neg fun q => DU c q hc
        have a3 : mix U τ τ' c = τ c := if_pos hc
        rw [a1, a2, a3]
      · have a1 : mix U τ (rl y₁ y₂ D τ') c = rl y₁ y₂ D τ' c := if_neg hc
        have a3 : mix U τ τ' c = τ' c := if_neg hc
        rw [a1]; unfold rl; rw [a3]
    let Θ : Perm (Tup (cells π) (cells ψ) × Tup (cells π) (cells ψ)) :=
      ⟨fun q => (q.1, rl y₁ y₂ D q.2), fun q => (q.1, rl y₁ y₂ D q.2), fun q => Prod.ext rfl (rl_rl D q.2), fun q => Prod.ext rfl (rl_rl D q.2)⟩
    have hs := Equiv.sum_comp Θ fun q => (if ZU U q.1 q.2 then sgb β q.1 q.2 else 0 : ℝ)
    have hn : ∀ q : Tup (cells π) (cells ψ) × Tup (cells π) (cells ψ), (if ZU U (Θ q).1 (Θ q).2 then sgb β (Θ q).1 (Θ q).2 else 0 : ℝ) =
        -(if ZU U q.1 q.2 then sgb β q.1 q.2 else 0) := by
      rintro ⟨τ, τ'⟩
      have z : ZU U τ (rl y₁ y₂ D τ') ↔ ZU U τ τ' := by unfold ZU; rw [mixe, cols]
      have s : sgb β τ (rl y₁ y₂ D τ') = -sgb β τ τ' := by
        unfold sgb; rw [at', (sgb_neg hy h1).2]; push_cast; rfl
      change (if ZU U τ (rl y₁ y₂ D τ') then sgb β τ (rl y₁ y₂ D τ') else 0 : ℝ) = _
      rw [s, if_congr z rfl rfl]; split_ifs <;> simp
    rw [sum_congr rfl fun q _ => hn q, sum_neg_distrib] at hs
    linarith

/-! ## The order of the cells -/

/-- **There is always a cell with a free cell in `D`.** -/
theorem exists_free (hm : 2 ≤ m) {D : Finset (Ce (2 * m))} (h0 : D.Nonempty) (h1 : D ≠ univ) : ∃ β ∉ D, ∃ γ ∈ D, Fr β γ := by
  by_contra hc
  push Not at hc
  refine h1 (eq_univ_iff_forall.2 fun e => ?_)
  -- `D` is closed for the relation
  have cl : ∀ i j i' j', toLex (i, j) ∈ D → ((i = sw i' ∧ j ≠ j') ∨ (j = sw j' ∧ i ≠ i')) → toLex (i', j') ∈ D := by
    intro i j i' j' h q
    by_contra h'
    exact hc _ h' _ h q
  -- three different indices
  have third : ∀ a b : Fin (2 * m), ∃ c, c ≠ a ∧ c ≠ b := by
    intro a b
    have : ({a, b} : Finset (Fin (2 * m))).card < (univ : Finset (Fin (2 * m))).card := by
      rw [card_univ, Fintype.card_fin]; exact lt_of_le_of_lt card_le_two (by omega)
    obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card this
    rw [mem_insert, mem_singleton, not_or] at hc
    exact ⟨c, hc⟩
  have row : ∀ i j j', toLex (i, j) ∈ D → toLex (i, j') ∈ D := by
    intro i j j' h
    obtain ⟨d, d1, d2⟩ := third j j'
    exact cl (sw i) d i j' (cl i j (sw i) d h (.inl ⟨(sw_sw i).symm, d1.symm⟩)) (.inl ⟨rfl, d2⟩)
  have col : ∀ i i' j, toLex (i, j) ∈ D → toLex (i', j) ∈ D := by
    intro i i' j h
    obtain ⟨d, d1, d2⟩ := third i i'
    exact cl d (sw j) i' j (cl i j d (sw j) h (.inr ⟨(sw_sw j).symm, d1.symm⟩)) (.inr ⟨rfl, d2⟩)
  obtain ⟨c, hc⟩ := h0
  exact row _ _ _ (col _ (ofLex e).1 _ (show toLex ((ofLex c).1, (ofLex c).2) ∈ D from hc))

end

end HamBip.Dec
