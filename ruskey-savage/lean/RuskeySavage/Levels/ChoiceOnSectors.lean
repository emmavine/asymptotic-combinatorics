module

public import RuskeySavage.Levels.GoodOutcome
public import RuskeySavage.Tools.Choice.Main
public import RuskeySavage.Merging.Squares.VisitsNearTarget

@[expose] public section

/-!
# The simultaneous choice on all the sectors

One vertex for each pair (sector, active place of its region). The weight is `W / (2 k)`, the multiplier of a vertex
is `2 k` if its place has the role required by the sector, and `0` otherwise. `sys_data`: the hypotheses (i) to (iii)
of the choice theorem hold, with exponents that do not depend on `k`. Two places of the same block are allowed to be
linked:
`c_{uv} = E(ℓ_u ℓ_v)` lies between `1` and `2`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ} {k : ℕ}

/-- Vertices: a sector and an active place of its region. -/
abbrev Vx (o : Option (Fin n)) (P : Finset (Sym2 (V n))) (k : ℕ) :=
  {q : Sct k × Place n // Active P q.2 ∧ regBit o q.2.1 = q.1.2.1}

section Defs

variable {ι : Type} [Fintype ι] {o : Option (Fin n)} {P : Finset (Sym2 (V n))}

/-- The weight. -/
noncomputable def sY (o : Option (Fin n)) (P : Finset (Sym2 (V n))) (k : ℕ) (W : Sym2 (Place n) → ℝ) :
    Sym2 (Vx o P k) → ℝ :=
  Sym2.lift ⟨fun u v => if u.1.1 = v.1.1 then W s(u.1.2, v.1.2) / (2 * k) else 0, fun u v => by
    show (if u.1.1 = v.1.1 then W s(u.1.2, v.1.2) / (2 * k) else 0) =
      if v.1.1 = u.1.1 then W s(v.1.2, u.1.2) / (2 * k) else 0
    rw [show s(u.1.2, v.1.2) = s(v.1.2, u.1.2) from Sym2.eq_swap]; exact if_congr eq_comm rfl rfl⟩

lemma sY_mk (W : Sym2 (Place n) → ℝ) (u v : Vx o P k) :
    sY o P k W s(u, v) = if u.1.1 = v.1.1 then W s(u.1.2, v.1.2) / (2 * k) else 0 := rfl

/-- The vertex is active: its place has the role required by its sector. -/
def Von (R : RoleSys ι (Bool × Bool) k) (pc : Place n → ι) (sn : Place n → Bool) (ω : R.Pr.Outcome)
    (u : Vx o P k) : Prop := PlRole R pc sn ω u.1.2 (secρ u.1.1 (ptype o u.1.2).2)

/-- The multiplier. -/
noncomputable def sL (R : RoleSys ι (Bool × Bool) k) (pc : Place n → ι) (sn : Place n → Bool) (u : Vx o P k)
    (ω : R.Pr.Outcome) : ℝ := if Von R pc sn ω u then 2 * k else 0

/-- `c_{uv}`. -/
noncomputable def sC (R : RoleSys ι (Bool × Bool) k) (pc : Place n → ι) (sn : Place n → Bool)
    (W : Sym2 (Place n) → ℝ) (e : Sym2 (Vx o P k)) : ℝ :=
  if sY o P k W e ≠ 0 then R.Pr.expect (fun ω => prodEnds (fun v => sL R pc sn v ω) e) else 1

/-- The system of the choice theorem. -/
noncomputable def sSys [NeZero k] (o : Option (Fin n)) (P : Finset (Sym2 (V n))) (R : RoleSys ι (Bool × Bool) k)
    (pc : Place n → ι) (sn : Place n → Bool) (W : Sym2 (Place n) → ℝ) :
    ChoiceSys n (Vx o P k) (Sct k × Bool) where
  pos u := u.1.2.1
  E := univ.filter fun e => sY o P k W e ≠ 0
  Y := sY o P k W
  Pr := R.Pr
  ix u := R.ix (pc u.1.2)
  el := sL R pc sn
  cc := sC R pc sn W
  lab u := (u.1.1, true)
  c _ := false

end Defs

/-- A place has the role of one sector only. -/
lemma sec_uniq {γ γ' : Sct k} {e : Bool} (h : secρ γ e = secρ γ' e) (hr : γ.2.1 = γ'.2.1) : γ = γ' := by
  obtain ⟨i, r, b⟩ := γ
  obtain ⟨i', r', b'⟩ := γ'
  simp only at hr
  subst hr
  unfold secρ at h
  simp only at h
  split_ifs at h with h1 h2 h2
  · have h3 : i = i' := congrArg Prod.snd h
    rw [h3, ← h1, ← h2]
  · exact absurd (congrArg Prod.fst h) (by simp)
  · exact absurd (congrArg Prod.fst h) (by simp)
  · have h3 : b = b' := by
      cases e <;> cases b <;> cases b' <;> simp at h1 h2 ⊢
    have h4 : i = i' := by have := congrArg Prod.snd h; simpa using this
    rw [h3, h4]

/-- Sums over the vertices. -/
lemma sum_vx {o : Option (Fin n)} {P : Finset (Sym2 (V n))} [NeZero k] (F : Sct k × Place n → ℝ) :
    ∑ u : Vx o P k, F u.1 = ∑ γ : Sct k, ∑ p : Place n,
      if Active P p ∧ regBit o p.1 = γ.2.1 then F (γ, p) else 0 := by
  rw [← Fintype.sum_prod_type (f := fun q : Sct k × Place n =>
    if Active P q.2 ∧ regBit o q.2.1 = q.1.2.1 then F q else 0), ← sum_filter]
  exact (sum_subtype _ (fun q => by simp) F).symm

section Main

variable {ι : Type} [Fintype ι] [NeZero k] {a B C t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool}
  {A : V n → Finset (V n)} {pa pb : ι → Place n} {R : RoleSys ι (Bool × Bool) k} {N₁ : ℕ} {c : ℝ}
  {pc : Place n → ι} {sn : Place n → Bool}
  (hQ : Prep a B C t₁ t₄ k M o P W Prot priv A pa pb R N₁ c) (hc : Coords P pa pb pc sn)
include hQ

/-- Degrees of the weight. -/
lemma sY_deg (u : Vx o P k) : wdeg (sY o P k W) u = 1 / (2 * k) := by
  have h1 : wdeg (sY o P k W) u = ∑ v : Vx o P k,
      (fun q : Sct k × Place n => if u.1.1 = q.1 then W s(u.1.2, q.2) / (2 * k) else 0) v.1 := rfl
  rw [h1]
  refine (sum_vx (o := o) (P := P) (k := k) fun q : Sct k × Place n =>
    if u.1.1 = q.1 then W s(u.1.2, q.2) / (2 * k) else 0).trans ?_
  rw [sum_eq_single u.1.1]
  · have h2 : ∀ p : Place n, (if Active P p ∧ regBit o p.1 = u.1.1.2.1 then
        (fun q : Sct k × Place n => if u.1.1 = q.1 then W s(u.1.2, q.2) / (2 * k) else 0) (u.1.1, p) else 0) =
        W s(u.1.2, p) / (2 * k) := by
      intro p
      by_cases h0 : W s(u.1.2, p) = 0
      · simp [h0]
      · rw [if_pos ⟨(hQ.wire.link _ _ h0).2.1, by rw [← Wiring.reg_eq hQ.wire h0]; exact u.2.2⟩]
        exact if_pos rfl
    rw [sum_congr rfl fun p _ => h2 p, ← sum_div]
    congr 1
    exact hQ.wire.deg_one _ u.2.1
  · intro γ _ hγ
    refine sum_eq_zero fun p _ => ?_
    split_ifs with h1 h2
    · exact absurd h2.symm hγ
    · rfl
    · rfl
  · exact fun h => absurd (mem_univ _) h

omit hQ in
lemma k_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)

omit hQ in
/-- Demand of a vertex. -/
lemma sL_cases (u : Vx o P k) (ω : R.Pr.Outcome) :
    1 / (2 * (k : ℝ)) * sL R pc sn u ω = if Von R pc sn ω u then 1 else 0 := by
  have := k_pos (k := k)
  unfold sL
  split_ifs
  · field_simp
  · ring

lemma sL_mean (u : Vx o P k) : R.Pr.expect (sL R pc sn u) = 1 := by
  have h0 := k_pos (k := k)
  have h1 : ∀ ω, sL R pc sn u ω = 2 * k * if Von R pc sn ω u then 1 else 0 := fun ω => by
    unfold sL; split_ifs <;> ring
  rw [R.Pr.expect_congr h1, Proofs.expect_smul]
  have h2 := hQ.role.unif (pc u.1.2) (need (sn u.1.2) (secρ u.1.1 (ptype o u.1.2).2))
  rw [R.Pr.prob_eq_expect] at h2
  have h3 : R.Pr.expect (fun ω => if Von R pc sn ω u then (1 : ℝ) else 0) = 1 / (2 * k) := by
    rw [← h2]; exact R.Pr.expect_congr fun ω => if_congr Iff.rfl rfl rfl
  rw [h3]; field_simp

lemma sL_dep (u : Vx o P k) : R.Pr.DependsOn (sL R pc sn u) {R.ix (pc u.1.2)} := by
  intro ω η h
  have h1 := hQ.role.dep (pc u.1.2) ω η (h _ rfl)
  unfold sL Von PlRole
  rw [h1]

include hc

/-- **`1 ≤ c_{uv} ≤ 2`** on the links. -/
lemma sC_bounds (hk : 2 ≤ k) {u v : Vx o P k} (h : sY o P k W s(u, v) ≠ 0) :
    1 ≤ R.Pr.expect (fun ω => sL R pc sn u ω * sL R pc sn v ω) ∧
      R.Pr.expect (fun ω => sL R pc sn u ω * sL R pc sn v ω) ≤ 2 ∧
      (R.ix (pc u.1.2) ≠ R.ix (pc v.1.2) → R.Pr.expect (fun ω => sL R pc sn u ω * sL R pc sn v ω) = 1) := by
  have h0 := k_pos (k := k)
  rw [sY_mk] at h
  split_ifs at h with hγ
  swap
  · exact absurd rfl h
  have hWn : W s(u.1.2, v.1.2) ≠ 0 := fun h' => h (by rw [h', zero_div])
  have hind : R.ix (pc u.1.2) ≠ R.ix (pc v.1.2) →
      R.Pr.expect (fun ω => sL R pc sn u ω * sL R pc sn v ω) = 1 := by
    intro hne
    rw [R.Pr.expect_independent (S := {R.ix (pc u.1.2)}) (T := {R.ix (pc v.1.2)})
      (by rw [coe_singleton]; exact sL_dep hQ u) (by rw [coe_singleton]; exact sL_dep hQ v)
      (Finset.disjoint_singleton.2 hne), sL_mean hQ, sL_mean hQ, one_mul]
  by_cases hix : R.ix (pc u.1.2) = R.ix (pc v.1.2)
  swap
  · rw [hind hix]; exact ⟨le_rfl, by norm_num, fun _ => rfl⟩
  -- two pieces of the same block
  have hl := hQ.wire.link _ _ hWn
  have hxy : pc u.1.2 ≠ pc v.1.2 := by
    intro h'
    rcases hc.same hQ.idx u.2.1 v.2.1 h' with h1 | h1
    · have := (mem_freeE.1 (freeHor_free hl.2.2.1)).1
      rw [h1] at this
      exact (show (Q n).Adj _ _ from this).ne rfl
    · exact hl.2.2.2 h1
  have hrest : pc u.1.2 ∉ R.rest := by
    intro hr
    have hr' := (hQ.role.rest_ix _ _ hix).1 hr
    refine hQ.inner (pc u.1.2) (pc v.1.2) (sn u.1.2) (sn v.1.2) ?_ ⟨hr, hr'⟩
    rw [hc.eq _ u.2.1, hc.eq _ v.2.1]; exact hWn
  have hne : need (sn u.1.2) (secρ u.1.1 (ptype o u.1.2).2) ≠ need (sn v.1.2) (secρ v.1.1 (ptype o v.1.2).2) := by
    intro h'
    have h1 : (secρ u.1.1 (ptype o u.1.2).2).2 = (secρ v.1.1 (ptype o v.1.2).2).2 := by
      have h2 := congrArg Prod.snd h'; exact h2
    rw [← hγ, Wiring.ptype_eq hQ.wire hWn] at h1
    have h2 : ((1 : ℕ) : ZMod k) ≠ 0 := cast_ne le_rfl (by omega)
    rw [Nat.cast_one] at h2
    unfold secρ at h1
    simp only at h1
    split_ifs at h1 with g1 g2 g2
    · exact absurd (g1.symm ▸ g2) (by cases u.1.1.2.2 <;> simp)
    · exact h2 (by simpa using h1.symm)
    · exact h2 (by simpa using h1)
    · revert g1 g2; cases (ptype o u.1.2).2 <;> cases u.1.1.2.2 <;> simp
  have hp := hQ.role.pair _ _ hxy hix hrest _ _ hne
  have h1 : ∀ ω, sL R pc sn u ω * sL R pc sn v ω = (2 * (k : ℝ)) ^ 2 * if (R.rl ω (pc u.1.2) =
      need (sn u.1.2) (secρ u.1.1 (ptype o u.1.2).2) ∧ R.rl ω (pc v.1.2) =
        need (sn v.1.2) (secρ v.1.1 (ptype o v.1.2).2)) then 1 else 0 := by
    intro ω
    unfold sL Von PlRole
    by_cases g1 : R.rl ω (pc u.1.2) = need (sn u.1.2) (secρ u.1.1 (ptype o u.1.2).2) <;>
      by_cases g2 : R.rl ω (pc v.1.2) = need (sn v.1.2) (secρ v.1.1 (ptype o v.1.2).2) <;> simp [g1, g2]
    ring
  have h2 : R.Pr.expect (fun ω => sL R pc sn u ω * sL R pc sn v ω) = (2 * (k : ℝ)) ^ 2 *
      R.Pr.prob (fun ω => R.rl ω (pc u.1.2) = need (sn u.1.2) (secρ u.1.1 (ptype o u.1.2).2) ∧
        R.rl ω (pc v.1.2) = need (sn v.1.2) (secρ v.1.1 (ptype o v.1.2).2)) := by
    rw [R.Pr.expect_congr h1, Proofs.expect_smul, R.Pr.prob_eq_expect]
  have h3 : (0 : ℝ) < (2 * (k : ℝ)) ^ 2 := by positivity
  rw [h2]
  refine ⟨?_, ?_, fun h' => absurd hix h'⟩
  · have := mul_le_mul_of_nonneg_left hp.1 h3.le
    rwa [mul_one_div_cancel h3.ne'] at this
  · have := mul_le_mul_of_nonneg_left hp.2 h3.le
    rwa [mul_div_cancel₀ _ h3.ne'] at this

end Main

end Combined.Lev
