module

public import HamBip.Dec.Line

/-!
# All the bijections are fixed except one
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem)
open LatinSeq.SmallBlock (cells Tup mem_cells)
open HamiltonDecompositions.Crs (Reach PM contract)
open HamiltonDecompositions.LH (One Cl inv_of_mem ne_of_mem eq_of_notMem)
open scoped Classical

noncomputable section

variable {n k : ℕ} {π ψ : Fin n → Perm (Fin k)}

/-- The bijections of the cell `β`, from the symbols to the columns. -/
abbrev Back (π ψ : Fin n → Perm (Fin k)) (β : Ce k) := {y // y ∈ cells ψ β} ≃ {x // x ∈ cells π β}
/-- The bijections of the cell `β`, from the columns to the symbols. -/
abbrev Forth (π ψ : Fin n → Perm (Fin k)) (β : Ce k) := {x // x ∈ cells π β} ≃ {y // y ∈ cells ψ β}

variable {β : Ce k}

theorem mem_HDs {p : HE k n} : p ∈ HD π ψ {β} ↔ p.1 = β ∧ In π ψ β p.2 := by
  rw [mem_HD, mem_singleton]
  exact ⟨fun h => ⟨h.1, h.1 ▸ h.2⟩, fun h => ⟨h.1, h.1.symm ▸ h.2⟩⟩

/-! ## Matchings of one cell -/

/-- The matching of the half-edges of `β` given by a bijection. -/
def hat (r : Back π ψ β) : Perm (HE k n) where
  toFun p := match p with
    | (c, .inl u) => if h : u ∈ cells π β then (if c = β then (β, .inr (r.symm ⟨u, h⟩).1) else (c, .inl u)) else (c, .inl u)
    | (c, .inr v) => if h : v ∈ cells ψ β then (if c = β then (β, .inl (r ⟨v, h⟩).1) else (c, .inr v)) else (c, .inr v)
  invFun p := match p with
    | (c, .inl u) => if h : u ∈ cells π β then (if c = β then (β, .inr (r.symm ⟨u, h⟩).1) else (c, .inl u)) else (c, .inl u)
    | (c, .inr v) => if h : v ∈ cells ψ β then (if c = β then (β, .inl (r ⟨v, h⟩).1) else (c, .inr v)) else (c, .inr v)
  left_inv p := by
    obtain ⟨c, x⟩ := p
    rcases x with u | v
    · by_cases h : u ∈ cells π β <;> by_cases hc : c = β
      · subst hc
        have h2 := (r.symm ⟨u, h⟩).2
        simp [h]
      · simp [hc]
      · simp [h]
      · simp [hc]
    · by_cases h : v ∈ cells ψ β <;> by_cases hc : c = β
      · subst hc
        have h2 := (r ⟨v, h⟩).2
        simp [h]
      · simp [hc]
      · simp [h]
      · simp [hc]
  right_inv p := by
    obtain ⟨c, x⟩ := p
    rcases x with u | v
    · by_cases h : u ∈ cells π β <;> by_cases hc : c = β
      · subst hc
        have h2 := (r.symm ⟨u, h⟩).2
        simp [h]
      · simp [hc]
      · simp [h]
      · simp [hc]
    · by_cases h : v ∈ cells ψ β <;> by_cases hc : c = β
      · subst hc
        have h2 := (r ⟨v, h⟩).2
        simp [h]
      · simp [hc]
      · simp [h]
      · simp [hc]

theorem hat_r (r : Back π ψ β) (v : {y // y ∈ cells ψ β}) : hat r (β, .inr v.1) = (β, .inl (r v).1) := by
  change (if h : v.1 ∈ cells ψ β then _ else _) = _
  rw [dif_pos v.2, if_pos rfl]

theorem hat_l (r : Back π ψ β) (u : {x // x ∈ cells π β}) : hat r (β, .inl u.1) = (β, .inr (r.symm u).1) := by
  change (if h : u.1 ∈ cells π β then _ else _) = _
  rw [dif_pos u.2, if_pos rfl]

variable (g : Tup (cells π) (cells ψ))

theorem TDs_l (u : {x // x ∈ cells π β}) : TD g {β} (β, .inl u.1) = (β, .inr (g β u).1) := by
  rw [TD_apply, if_pos (mem_singleton_self _), edge_l g u.2]

theorem TDs_r (v : {y // y ∈ cells ψ β}) : TD g {β} (β, .inr v.1) = (β, .inl ((g β).symm v).1) := by
  rw [TD_apply, if_pos (mem_singleton_self _), edge_r g v.2]

/-- The half-edges of `β` form one cycle if and only if `g β` closes `r`. -/
theorem one_hat (r : Back π ψ β) (hne : (cells π β).Nonempty) : One (HD π ψ {β}) (hat r) (TD g {β}) ↔ Long ((g β).trans r) := by
  constructor
  · intro h x₀ y₀
    set θ : Perm {x // x ∈ cells π β} := (g β).trans r with hθ
    set T : Finset (HE k n) := (HD π ψ {β}).filter fun p =>
      (∃ u : {x // x ∈ cells π β}, p.2 = .inl u.1 ∧ θ.SameCycle x₀ u) ∨ ∃ v : {y // y ∈ cells ψ β}, p.2 = .inr v.1 ∧ θ.SameCycle x₀ (r v) with hT
    have mem : ∀ {p : HE k n}, p ∈ T ↔ p.1 = β ∧ ((∃ u : {x // x ∈ cells π β}, p.2 = .inl u.1 ∧ θ.SameCycle x₀ u) ∨
        ∃ v : {y // y ∈ cells ψ β}, p.2 = .inr v.1 ∧ θ.SameCycle x₀ (r v)) := by
      intro p
      rw [hT, mem_filter, mem_HDs]
      constructor
      · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        refine ⟨⟨a, ?_⟩, b⟩
        rcases b with ⟨u, e, -⟩ | ⟨v, e, -⟩
        · rw [e]; exact in_inl.2 u.2
        · rw [e]; exact in_inr.2 v.2
    have full := h T (filter_subset _ _) ⟨(β, .inl x₀.1), mem.2 ⟨rfl, .inl ⟨x₀, rfl, Perm.SameCycle.refl _ _⟩⟩⟩
      (fun p hp => by
        obtain ⟨a, b⟩ := mem.1 hp
        obtain ⟨c, x⟩ := p
        dsimp only at a b
        subst a
        rcases b with ⟨u, rfl, s⟩ | ⟨v, rfl, s⟩
        · rw [hat_l]; exact mem.2 ⟨rfl, .inr ⟨r.symm u, rfl, by rw [r.apply_symm_apply]; exact s⟩⟩
        · rw [hat_r]; exact mem.2 ⟨rfl, .inl ⟨r v, rfl, s⟩⟩)
      (fun p hp => by
        obtain ⟨a, b⟩ := mem.1 hp
        obtain ⟨c, x⟩ := p
        dsimp only at a b
        subst a
        rcases b with ⟨u, rfl, s⟩ | ⟨v, rfl, s⟩
        · rw [TDs_l]; exact mem.2 ⟨rfl, .inr ⟨g _ u, rfl, Perm.sameCycle_apply_right.2 s⟩⟩
        · rw [TDs_r]
          refine mem.2 ⟨rfl, .inl ⟨(g _).symm v, rfl, ?_⟩⟩
          rw [← Perm.sameCycle_apply_right]
          have : θ ((g _).symm v) = r v := by rw [hθ]; exact congrArg r ((g _).apply_symm_apply v)
          rw [this]; exact s)
    have hy : ((β, .inl y₀.1) : HE k n) ∈ HD π ψ {β} := mem_HDs.2 ⟨rfl, in_inl.2 y₀.2⟩
    rw [← full] at hy
    rcases (mem.1 hy).2 with ⟨u, e, s⟩ | ⟨v, e, -⟩
    · have : y₀ = u := Subtype.ext (Sum.inl.inj e)
      rw [this]; exact s
    · exact absurd e (by simp)
  · intro h T hT hne' c1 c2
    set θ : Perm {x // x ∈ cells π β} := (g β).trans r with hθ
    have step : ∀ u : {x // x ∈ cells π β}, ((β, .inl u.1) : HE k n) ∈ T → ((β, .inl (θ u).1) : HE k n) ∈ T := by
      intro u q
      have q1 := c2 _ q
      rw [TDs_l] at q1
      have q2 := c1 _ q1
      rwa [hat_r] at q2
    have pow : ∀ (i : ℕ) (u : {x // x ∈ cells π β}), ((β, .inl u.1) : HE k n) ∈ T → ((β, .inl ((θ ^ i) u).1) : HE k n) ∈ T := by
      intro i
      induction i with
      | zero => intro u q; exact q
      | succ i ih => intro u q; rw [pow_succ', Perm.mul_apply]; exact step _ (ih u q)
    obtain ⟨u₀, hu₀⟩ : ∃ u : {x // x ∈ cells π β}, ((β, .inl u.1) : HE k n) ∈ T := by
      obtain ⟨⟨c, x⟩, hp⟩ := hne'
      obtain ⟨a, b⟩ := mem_HDs.1 (hT hp)
      dsimp only at a b
      subst a
      rcases x with u | v
      · exact ⟨⟨u, in_inl.1 b⟩, hp⟩
      · have := c1 _ hp
        rw [hat_r r ⟨v, in_inr.1 b⟩] at this
        exact ⟨_, this⟩
    have left : ∀ u : {x // x ∈ cells π β}, ((β, .inl u.1) : HE k n) ∈ T := by
      intro u
      obtain ⟨i, hi⟩ := (h u₀ u).exists_nat_pow_eq
      rw [← hi]; exact pow i u₀ hu₀
    refine Subset.antisymm hT fun p hp => ?_
    obtain ⟨c, x⟩ := p
    obtain ⟨a, b⟩ := mem_HDs.1 hp
    dsimp only at a b
    subst a
    rcases x with u | v
    · exact left ⟨u, in_inl.1 b⟩
    · have := c1 _ (left (r ⟨v, in_inr.1 b⟩))
      rwa [hat_l, r.symm_apply_apply] at this

/-- A matching of the half-edges of `β` which changes the side is given by a bijection. -/
theorem exists_hat {M : Perm (HE k n)} (hM : M ∈ mOn (HD π ψ {β})) (side : ∀ p ∈ HD π ψ {β}, (M p).2.isLeft = !p.2.isLeft) :
    ∃ r : Back π ψ β, M = hat r := by
  have inv := inv_of_mem hM
  have hr : ∀ v : {y // y ∈ cells ψ β}, ∃ u : {x // x ∈ cells π β}, M (β, .inr v.1) = (β, .inl u.1) := by
    intro v
    have h : ((β, .inr v.1) : HE k n) ∈ HD π ψ {β} := mem_HDs.2 ⟨rfl, in_inr.2 v.2⟩
    obtain ⟨a, b⟩ := mem_HDs.1 (mOn_apply_mem hM h)
    have s := side _ h
    rcases hx : (M (β, .inr v.1)).2 with u | w
    · rw [hx] at b
      exact ⟨⟨u, in_inl.1 b⟩, Prod.ext a hx⟩
    · rw [hx] at s; simp at s
  have hl : ∀ u : {x // x ∈ cells π β}, ∃ v : {y // y ∈ cells ψ β}, M (β, .inl u.1) = (β, .inr v.1) := by
    intro u
    have h : ((β, .inl u.1) : HE k n) ∈ HD π ψ {β} := mem_HDs.2 ⟨rfl, in_inl.2 u.2⟩
    obtain ⟨a, b⟩ := mem_HDs.1 (mOn_apply_mem hM h)
    have s := side _ h
    rcases hx : (M (β, .inl u.1)).2 with w | v
    · rw [hx] at s; simp at s
    · rw [hx] at b
      exact ⟨⟨v, in_inr.1 b⟩, Prod.ext a hx⟩
  choose f hf using hr
  choose f' hf' using hl
  have i1 : ∀ v, f' (f v) = v := fun v => by
    have := inv (β, .inr v.1)
    rw [hf, hf'] at this
    exact Subtype.ext (Sum.inr.inj (congrArg Prod.snd this))
  have i2 : ∀ u, f (f' u) = u := fun u => by
    have := inv (β, .inl u.1)
    rw [hf', hf] at this
    exact Subtype.ext (Sum.inl.inj (congrArg Prod.snd this))
  refine ⟨⟨f, f', i1, i2⟩, Equiv.ext fun p => ?_⟩
  by_cases hp : p ∈ HD π ψ {β}
  · obtain ⟨c, x⟩ := p
    obtain ⟨a, b⟩ := mem_HDs.1 hp
    dsimp only at a b
    subst a
    rcases x with u | v
    · rw [hf' ⟨u, in_inl.1 b⟩]; exact (hat_l (⟨f, f', i1, i2⟩ : Back π ψ _) ⟨u, in_inl.1 b⟩).symm
    · rw [hf ⟨v, in_inr.1 b⟩]; exact (hat_r (⟨f, f', i1, i2⟩ : Back π ψ _) ⟨v, in_inr.1 b⟩).symm
  · rw [eq_of_notMem hM hp]
    obtain ⟨c, x⟩ := p
    rcases x with u | v
    · change _ = (if h : u ∈ cells π β then (if c = β then _ else _) else _)
      by_cases h : u ∈ cells π β
      · by_cases hc : c = β
        · exact absurd (mem_HDs.2 ⟨hc, in_inl.2 h⟩) hp
        · rw [dif_pos h, if_neg hc]
      · rw [dif_neg h]
    · change _ = (if h : v ∈ cells ψ β then (if c = β then _ else _) else _)
      by_cases h : v ∈ cells ψ β
      · by_cases hc : c = β
        · exact absurd (mem_HDs.2 ⟨hc, in_inr.2 h⟩) hp
        · rw [dif_pos h, if_neg hc]
      · rw [dif_neg h]

/-! ## The contraction -/

namespace Line

variable (L : Line π ψ)

/-- The pair of lines is one cycle. -/
def Ham : Prop := One (HD π ψ L.all) L.V (TD g L.all)

/-- The edges outside the cell `β`. -/
def G (β : Ce k) : Perm (HE k n) := TD g (L.all.erase β)

theorem sdiff_cell (β : Ce k) : HD π ψ L.all \ HD π ψ {β} = HD π ψ (L.all.erase β) := by
  ext p
  rw [mem_sdiff, mem_HD, mem_HD, mem_HD, mem_singleton, mem_erase]
  tauto

theorem G_mem (β : Ce k) : L.G g β ∈ mOn (HD π ψ L.all \ HD π ψ {β}) := by rw [sdiff_cell]; exact TD_mem g _

theorem G_congr {g' : Tup (cells π) (cells ψ)} (h : ∀ c ∈ L.all, c ≠ β → g c = g' c) : L.G g β = L.G g' β :=
  TD_congr g fun c hc => h c (mem_erase.1 hc).2 (mem_erase.1 hc).1

/-- The parity of a half-edge: line and side. -/
def ty (p : HE k n) : Bool := xor (decide (p.1 ∈ L.D 0)) p.2.isLeft

theorem ty_V {p : HE k n} (hp : p ∈ HD π ψ L.all) : L.ty (L.V p) = !L.ty p := by
  rcases L.mem_all.1 (mem_HD.1 hp).1 with h | h
  · have h' : L.ln 1 p.2 ∉ L.D 0 := fun e => L.disj' e (L.ln_mem 1 p.2)
    rw [L.V_zero hp h]; simp [ty, h, h']
  · have h' : p.1 ∉ L.D 0 := fun e => L.disj' e h
    have h2 : L.ln 0 p.2 ∈ L.D 0 := L.ln_mem 0 p.2
    rw [L.V_one hp h]; simp [ty, h', h2]

theorem ty_G {p : HE k n} (hp : p ∈ HD π ψ (L.all.erase β)) : L.ty (L.G g β p) = !L.ty p := by
  obtain ⟨h1, h2⟩ := mem_HD.1 hp
  have e : L.G g β p = edge g p := by unfold G; rw [TD_apply, if_pos h1]
  rw [e, ty, ty, edge_fst, (edge_ne g h2).1]; cases decide (p.1 ∈ L.D 0) <;> cases p.2.isLeft <;> rfl

theorem ty_reach {y w : HE k n} (h : Reach L.V (L.G g β) (HD π ψ {β}) y w) (hy : y ∈ HD π ψ (L.all.erase β)) : L.ty w = L.ty y := by
  have one : ∀ y ∈ HD π ψ (L.all.erase β), L.ty (L.V (L.G g β y)) = L.ty y ∧ L.V (L.G g β y) ∈ HD π ψ L.all := by
    intro y hy
    have m : L.G g β y ∈ HD π ψ (L.all.erase β) := by unfold G; exact mOn_apply_mem (TD_mem g _) hy
    have m' : L.G g β y ∈ HD π ψ L.all := by
      rw [← sdiff_cell] at m; exact (mem_sdiff.1 m).1
    exact ⟨by rw [L.ty_V m', L.ty_G g hy, Bool.not_not], mOn_apply_mem L.V_mem m'⟩
  induction h with
  | base _ => exact (one _ hy).1
  | step hb _ ih =>
    have := one _ hy
    rw [ih (by rw [← sdiff_cell]; exact mem_sdiff.2 ⟨this.2, hb⟩), this.1]

/-- The partner in the line of a half-edge of `β` is not in `β`. -/
theorem V_notMem {p : HE k n} (hβ : β ∈ L.all) (hp : p ∈ HD π ψ {β}) : L.V p ∉ HD π ψ {β} := by
  intro h
  obtain ⟨a, b⟩ := mem_HDs.1 hp
  have hp' : p ∈ HD π ψ L.all := mem_HD.2 ⟨a.symm ▸ hβ, a.symm ▸ b⟩
  have e := (mem_HDs.1 h).1
  rcases L.mem_all.1 hβ with h0 | h1
  · rw [L.V_zero hp' (a.symm ▸ h0)] at e
    exact L.disj' h0 (by have := L.ln_mem 1 p.2; rwa [show L.ln 1 p.2 = β from e] at this)
  · rw [L.V_one hp' (a.symm ▸ h1)] at e
    exact L.disj' (by have := L.ln_mem 0 p.2; rwa [show L.ln 0 p.2 = β from e] at this) h1

/-- **All the bijections are fixed except the one of `β`.** -/
theorem fibre (hβ : β ∈ L.all) (hne : (cells π β).Nonempty) :
    (∀ σ : Forth π ψ β, ¬L.Ham (Function.update g β σ)) ∨
      ∃ r : Back π ψ β, (∀ σ : Forth π ψ β, L.Ham (Function.update g β σ) ↔ Long (σ.trans r)) ∧ PM L.V (L.G g β) (HD π ψ {β}) (hat r) := by
  have hB : (HD π ψ {β}).Nonempty := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨(β, .inl u), mem_HDs.2 ⟨rfl, in_inl.2 hu⟩⟩
  have hBS : HD π ψ {β} ⊆ HD π ψ L.all := fun p hp => by
    obtain ⟨a, b⟩ := mem_HDs.1 hp
    exact mem_HD.2 ⟨a.symm ▸ hβ, a.symm ▸ b⟩
  have split : ∀ σ : Forth π ψ β, TD (Function.update g β σ) L.all = TD (Function.update g β σ) {β} * L.G g β := by
    intro σ
    rw [TD_split _ _ hβ]
    congr 1
    exact TD_congr _ fun c hc => Function.update_of_ne (mem_erase.1 hc).1 _ _
  rcases contract hB _ (HD π ψ L.all) L.V (L.G g β) hBS rfl L.V_mem (L.G_mem g β) with h | ⟨M, hM, h, hPM⟩
  · left
    intro σ
    unfold Ham
    rw [split σ]
    exact h _ (TD_mem _ _)
  · right
    have side : ∀ p ∈ HD π ψ {β}, (M p).2.isLeft = !p.2.isLeft := by
      intro p hp
      have nm := L.V_notMem hβ hp
      rcases hPM p hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 nm
      · have t1 := L.ty_reach g h2 (by rw [← sdiff_cell]; exact mem_sdiff.2 ⟨mOn_apply_mem L.V_mem (hBS hp), nm⟩)
        rw [L.ty_V (hBS hp)] at t1
        have e1 := (mem_HDs.1 (mOn_apply_mem hM hp)).1
        have e2 := (mem_HDs.1 hp).1
        unfold ty at t1
        rw [e1, e2] at t1
        cases hd : decide (β ∈ L.D 0) <;> cases hl : p.2.isLeft <;> cases hm : (M p).2.isLeft <;> simp [hd, hl, hm] at t1 ⊢
    obtain ⟨r, rfl⟩ := exists_hat hM side
    refine ⟨r, fun σ => ?_, hPM⟩
    unfold Ham
    rw [split σ, h _ (TD_mem _ _), one_hat _ r hne, Function.update_self]

end Line

end

end HamBip.Dec
