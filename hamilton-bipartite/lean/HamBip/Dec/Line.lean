module

public import HamBip.Long.Edge
public import HamiltonDecompositions.DecPath

/-!
# Pairs of lines, and the contraction of all the cells but one

Two families `π`, `ψ` of permutations of the `k` indices define `k²` cells `c = (i, j)`; the vertex `x` is in `c` if its permutation
sends `i` to `j`. A `Line` is a pair of disjoint sets of cells `D 0`, `D 1`, each of which contains every vertex once: a pair of rows,
or a pair of columns. A family `g` of bijections of the cells gives two perfect matchings `L.mat g 0`, `L.mat g 1`.

* `ham_iff`: the pair of matchings is Hamiltonian if and only if the half-edges of the line form one cycle (`Crs`, `LH` of
  `HamiltonDecompositions`);
* `fibre`: when all the bijections are fixed except the one of a cell `β` of the line, either the pair is never Hamiltonian, or there
  is a bijection `r` between the two sides of `β` such that the pair is Hamiltonian if and only if `σ` closes `r`; `r` joins the ends
  of the paths outside `β` (`PM`).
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

variable {n k : ℕ}

abbrev Ce (k : ℕ) := Fin k ×ₗ Fin k
abbrev Ve (n : ℕ) := Fin n ⊕ Fin n
/-- Half-edges: a cell and a vertex. -/
abbrev HE (k n : ℕ) := Ce k × Ve n

variable (π ψ : Fin n → Perm (Fin k))

/-- The permutation of a vertex. -/
def ph : Ve n → Perm (Fin k) := Sum.elim π ψ

/-- The vertex `x` is in the cell `c`. -/
def In (c : Ce k) (x : Ve n) : Prop := ph π ψ x (ofLex c).1 = (ofLex c).2

variable {π ψ}

theorem in_inl {c : Ce k} {u : Fin n} : In π ψ c (.inl u) ↔ u ∈ cells π c := mem_cells.symm
theorem in_inr {c : Ce k} {v : Fin n} : In π ψ c (.inr v) ↔ v ∈ cells ψ c := mem_cells.symm

/-! ## The edges -/

variable (g : Tup (cells π) (cells ψ))

/-- The other end of the edge. -/
def edge (p : HE k n) : HE k n :=
  match p with
  | (c, .inl u) => if h : u ∈ cells π c then (c, .inr (g c ⟨u, h⟩).1) else (c, .inl u)
  | (c, .inr v) => if h : v ∈ cells ψ c then (c, .inl ((g c).symm ⟨v, h⟩).1) else (c, .inr v)

theorem edge_l {c : Ce k} {u : Fin n} (h : u ∈ cells π c) : edge g (c, .inl u) = (c, .inr (g c ⟨u, h⟩).1) := by simp [edge, h]
theorem edge_r {c : Ce k} {v : Fin n} (h : v ∈ cells ψ c) : edge g (c, .inr v) = (c, .inl ((g c).symm ⟨v, h⟩).1) := by simp [edge, h]

theorem edge_fst (p : HE k n) : (edge g p).1 = p.1 := by
  obtain ⟨c, x⟩ := p
  rcases x with u | v <;> simp only [edge] <;> split_ifs <;> rfl

theorem edge_edge (p : HE k n) : edge g (edge g p) = p := by
  obtain ⟨c, x⟩ := p
  rcases x with u | v
  · by_cases h : u ∈ cells π c
    · rw [edge_l g h, edge_r g (g c ⟨u, h⟩).2]; simp
    · simp [edge, h]
  · by_cases h : v ∈ cells ψ c
    · rw [edge_r g h, edge_l g ((g c).symm ⟨v, h⟩).2]; simp
    · simp [edge, h]

/-- An edge changes the side. -/
theorem edge_ne {p : HE k n} (h : In π ψ p.1 p.2) : (edge g p).2.isLeft = !p.2.isLeft ∧ In π ψ p.1 (edge g p).2 := by
  obtain ⟨c, x⟩ := p
  rcases x with u | v
  · rw [edge_l g (in_inl.1 h)]; exact ⟨rfl, in_inr.2 (g c _).2⟩
  · rw [edge_r g (in_inr.1 h)]; exact ⟨rfl, in_inl.2 ((g c).symm _).2⟩

theorem edge_not {p : HE k n} (h : ¬In π ψ p.1 p.2) : edge g p = p := by
  obtain ⟨c, x⟩ := p
  rcases x with u | v
  · have : u ∉ cells π c := fun e => h (in_inl.2 e)
    simp [edge, this]
  · have : v ∉ cells ψ c := fun e => h (in_inr.2 e)
    simp [edge, this]

/-- The half-edges of a set of cells. -/
def HD (π ψ : Fin n → Perm (Fin k)) (D : Finset (Ce k)) : Finset (HE k n) := univ.filter fun p => p.1 ∈ D ∧ In π ψ p.1 p.2

theorem mem_HD {D : Finset (Ce k)} {p : HE k n} : p ∈ HD π ψ D ↔ p.1 ∈ D ∧ In π ψ p.1 p.2 := by simp [HD]

/-- The edges of the cells of `D`. -/
def TD (D : Finset (Ce k)) : Perm (HE k n) where
  toFun p := if p.1 ∈ D then edge g p else p
  invFun p := if p.1 ∈ D then edge g p else p
  left_inv p := by
    by_cases h : p.1 ∈ D
    · simp only [h, if_true, edge_fst, edge_edge]
    · simp only [h, if_false]
  right_inv p := by
    by_cases h : p.1 ∈ D
    · simp only [h, if_true, edge_fst, edge_edge]
    · simp only [h, if_false]

theorem TD_apply (D : Finset (Ce k)) (p : HE k n) : TD g D p = if p.1 ∈ D then edge g p else p := rfl

theorem TD_mem (D : Finset (Ce k)) : TD g D ∈ mOn (HD π ψ D) := by
  rw [mem_mOn]
  refine ⟨fun p => (TD g D).left_inv p, fun p => ?_⟩
  rw [TD_apply, mem_HD]
  by_cases h : p.1 ∈ D
  · rw [if_pos h, and_iff_right h]
    refine ⟨fun ne => by_contra fun q => ne (edge_not g q), fun q e => ?_⟩
    have := (edge_ne g q).1
    rw [e] at this
    cases h : p.2.isLeft <;> simp [h] at this
  · rw [if_neg h]; simp [h]

/-- Only the cells of `D` matter. -/
theorem TD_congr {g' : Tup (cells π) (cells ψ)} {D : Finset (Ce k)} (h : ∀ c ∈ D, g c = g' c) : TD g D = TD g' D := by
  refine Equiv.ext fun p => ?_
  rw [TD_apply, TD_apply]
  split_ifs with hp
  · obtain ⟨c, x⟩ := p
    rcases x with u | v <;> simp only [edge, h c hp]
  · rfl

theorem TD_split (D : Finset (Ce k)) {β : Ce k} (hβ : β ∈ D) : TD g D = TD g {β} * TD g (D.erase β) := by
  refine Equiv.ext fun p => ?_
  rw [Perm.mul_apply, TD_apply, TD_apply, TD_apply]
  by_cases h : p.1 = β
  · rw [if_pos (h ▸ hβ), if_neg (show p.1 ∉ D.erase β from fun e => (mem_erase.1 e).1 h), if_pos (mem_singleton.2 h)]
  · by_cases hD : p.1 ∈ D
    · rw [if_pos hD, if_pos (mem_erase.2 ⟨h, hD⟩), edge_fst, if_neg (fun e => h (mem_singleton.1 e))]
    · rw [if_neg hD, if_neg (show p.1 ∉ D.erase β from fun e => hD (mem_erase.1 e).2), if_neg fun e => h (mem_singleton.1 e)]

/-! ## Pairs of lines -/

variable (π ψ) in
/-- Two disjoint sets of cells, each of which contains every vertex exactly once. -/
structure Line where
  D : Fin 2 → Finset (Ce k)
  ln : Fin 2 → Ve n → Ce k
  ln_mem : ∀ ε x, ln ε x ∈ D ε
  ln_in : ∀ ε x, In π ψ (ln ε x) x
  ln_uniq : ∀ ε x c, c ∈ D ε → In π ψ c x → c = ln ε x
  disj : Disjoint (D 0) (D 1)

namespace Line

variable (L : Line π ψ)

/-- All the cells. -/
def all : Finset (Ce k) := L.D 0 ∪ L.D 1

theorem mem_all {c : Ce k} : c ∈ L.all ↔ c ∈ L.D 0 ∨ c ∈ L.D 1 := mem_union

theorem disj' {c : Ce k} (h0 : c ∈ L.D 0) (h1 : c ∈ L.D 1) : False := disjoint_left.1 L.disj h0 h1

theorem ln_all (ε : Fin 2) (x : Ve n) : L.ln ε x ∈ L.all := by
  have h := L.ln_mem ε x
  fin_cases ε
  exacts [L.mem_all.2 (.inl h), L.mem_all.2 (.inr h)]

/-- The other half-edge at the same vertex. -/
def V : Perm (HE k n) where
  toFun p := if p ∈ HD π ψ L.all then (L.ln (if p.1 ∈ L.D 0 then 1 else 0) p.2, p.2) else p
  invFun p := if p ∈ HD π ψ L.all then (L.ln (if p.1 ∈ L.D 0 then 1 else 0) p.2, p.2) else p
  left_inv p := by
    by_cases h : p ∈ HD π ψ L.all
    · obtain ⟨h1, h2⟩ := mem_HD.1 h
      simp only [h, if_true]
      rw [if_pos (mem_HD.2 ⟨L.ln_all _ _, L.ln_in _ _⟩)]
      by_cases h0 : p.1 ∈ L.D 0
      · rw [if_pos h0, if_neg fun e => L.disj' e (L.ln_mem 1 p.2)]
        exact Prod.ext (L.ln_uniq 0 p.2 p.1 h0 h2).symm rfl
      · have h1' := (L.mem_all.1 h1).resolve_left h0
        rw [if_neg h0, if_pos (L.ln_mem 0 p.2)]
        exact Prod.ext (L.ln_uniq 1 p.2 p.1 h1' h2).symm rfl
    · simp only [h, if_false]
  right_inv p := by
    by_cases h : p ∈ HD π ψ L.all
    · obtain ⟨h1, h2⟩ := mem_HD.1 h
      simp only [h, if_true]
      rw [if_pos (mem_HD.2 ⟨L.ln_all _ _, L.ln_in _ _⟩)]
      by_cases h0 : p.1 ∈ L.D 0
      · rw [if_pos h0, if_neg fun e => L.disj' e (L.ln_mem 1 p.2)]
        exact Prod.ext (L.ln_uniq 0 p.2 p.1 h0 h2).symm rfl
      · have h1' := (L.mem_all.1 h1).resolve_left h0
        rw [if_neg h0, if_pos (L.ln_mem 0 p.2)]
        exact Prod.ext (L.ln_uniq 1 p.2 p.1 h1' h2).symm rfl
    · simp only [h, if_false]

theorem V_zero {p : HE k n} (h : p ∈ HD π ψ L.all) (h0 : p.1 ∈ L.D 0) : L.V p = (L.ln 1 p.2, p.2) := by
  change (if p ∈ HD π ψ L.all then _ else _) = _
  rw [if_pos h, if_pos h0]

theorem V_one {p : HE k n} (h : p ∈ HD π ψ L.all) (h1 : p.1 ∈ L.D 1) : L.V p = (L.ln 0 p.2, p.2) := by
  change (if p ∈ HD π ψ L.all then _ else _) = _
  rw [if_pos h, if_neg fun e => L.disj' e h1]

theorem V_mem : L.V ∈ mOn (HD π ψ L.all) := by
  rw [mem_mOn]
  refine ⟨fun p => L.V.left_inv p, fun p => ⟨fun ne => ?_, fun h e => ?_⟩⟩
  · by_contra h
    exact ne (if_neg h)
  · rcases L.mem_all.1 (mem_HD.1 h).1 with h0 | h1
    · rw [L.V_zero h h0] at e
      have : p.1 = L.ln 1 p.2 := (congrArg Prod.fst e).symm
      exact L.disj' h0 (this ▸ L.ln_mem 1 p.2)
    · rw [L.V_one h h1] at e
      have : p.1 = L.ln 0 p.2 := (congrArg Prod.fst e).symm
      exact L.disj' (this ▸ L.ln_mem 0 p.2) h1

/-- The half-edge of the vertex `x` in the line `ε`. -/
def he (ε : Fin 2) (x : Ve n) : HE k n := (L.ln ε x, x)

theorem he_mem (ε : Fin 2) (x : Ve n) : L.he ε x ∈ HD π ψ L.all := mem_HD.2 ⟨L.ln_all ε x, L.ln_in ε x⟩

theorem V_he0 (x : Ve n) : L.V (L.he 0 x) = L.he 1 x := L.V_zero (L.he_mem 0 x) (L.ln_mem 0 x)
theorem V_he1 (x : Ve n) : L.V (L.he 1 x) = L.he 0 x := L.V_one (L.he_mem 1 x) (L.ln_mem 1 x)

theorem exists_he {p : HE k n} (h : p ∈ HD π ψ L.all) : ∃ ε, p = L.he ε p.2 := by
  obtain ⟨h1, h2⟩ := mem_HD.1 h
  rcases L.mem_all.1 h1 with h0 | h1
  · exact ⟨0, Prod.ext (L.ln_uniq 0 p.2 p.1 h0 h2) rfl⟩
  · exact ⟨1, Prod.ext (L.ln_uniq 1 p.2 p.1 h1 h2) rfl⟩

/-- `M` is the matching of the line `ε`. -/
def IsMat (ε : Fin 2) (M : Perm (Fin n)) : Prop := ∀ u, TD g L.all (L.he ε (.inl u)) = L.he ε (.inr (M u))

theorem IsMat.symm {g : Tup (cells π) (cells ψ)} {ε : Fin 2} {M : Perm (Fin n)} (h : L.IsMat g ε M) (v : Fin n) :
    TD g L.all (L.he ε (.inr v)) = L.he ε (.inl (M.symm v)) := by
  have := h (M.symm v)
  rw [M.apply_symm_apply] at this
  rw [← this, inv_of_mem (TD_mem g L.all)]

/-- **A pair of lines is Hamiltonian if and only if its half-edges form one cycle.** -/
theorem ham_iff {M₀ M₁ : Perm (Fin n)} (h0 : L.IsMat g 0 M₀) (h1 : L.IsMat g 1 M₁) :
    IsHam M₀ M₁ ↔ One (HD π ψ L.all) L.V (TD g L.all) := by
  constructor
  · intro h T hT hne c1 c2
    -- the vertices of the first side whose half-edges are in `T`
    have flip0 : ∀ x, L.he 0 x ∈ T ↔ L.he 1 x ∈ T := fun x =>
      ⟨fun q => by rw [← L.V_he0]; exact c1 _ q, fun q => by rw [← L.V_he1]; exact c1 _ q⟩
    have step : ∀ u, L.he 0 (.inl u) ∈ T → L.he 0 (.inl ((M₀⁻¹ * M₁) u)) ∈ T := by
      intro u q
      have q1 := c2 _ ((flip0 _).1 q)
      rw [h1 u] at q1
      have q2 := c2 _ ((flip0 _).2 q1)
      rw [h0.symm L] at q2
      exact q2
    have pow : ∀ (i : ℕ) u, L.he 0 (.inl u) ∈ T → L.he 0 (.inl (((M₀⁻¹ * M₁) ^ i) u)) ∈ T := by
      intro i
      induction i with
      | zero => intro u q; exact q
      | succ i ih => intro u q; rw [pow_succ', Perm.mul_apply]; exact step _ (ih u q)
    obtain ⟨u₀, hu₀⟩ : ∃ u, L.he 0 (.inl u) ∈ T := by
      obtain ⟨p, hp⟩ := hne
      obtain ⟨ε, e⟩ := L.exists_he (hT hp)
      have hp0 : L.he 0 p.2 ∈ T := by
        rw [e] at hp
        fin_cases ε
        · exact hp
        · exact (flip0 _).2 hp
      rcases hx : p.2 with u | v
      · exact ⟨u, by rw [← hx]; exact hp0⟩
      · rw [hx] at hp0
        exact ⟨M₀.symm v, by rw [← h0.symm L]; exact c2 _ hp0⟩
    have left : ∀ u, L.he 0 (.inl u) ∈ T := by
      intro u
      obtain ⟨i, hi⟩ := (h u₀ u).exists_nat_pow_eq
      rw [← hi]; exact pow i u₀ hu₀
    have right : ∀ v, L.he 0 (.inr v) ∈ T := by
      intro v
      have := c2 _ (left (M₀.symm v))
      rwa [h0, M₀.apply_symm_apply] at this
    refine Subset.antisymm hT fun p hp => ?_
    have all0 : ∀ x, L.he 0 x ∈ T := fun x => by rcases x with u | v; exacts [left u, right v]
    obtain ⟨ε, e⟩ := L.exists_he hp
    rw [e]
    fin_cases ε
    · exact all0 _
    · exact (flip0 _).1 (all0 _)
  · intro h c d
    -- the half-edges of the vertices of the cycle of `c`
    let P : Ve n → Prop := Sum.elim (fun u => (M₀⁻¹ * M₁).SameCycle c u) fun v => (M₀⁻¹ * M₁).SameCycle c (M₀.symm v)
    have hP : ∀ v, P (.inr v) ↔ (M₀⁻¹ * M₁).SameCycle c (M₀.symm v) := fun v => Iff.rfl
    set T : Finset (HE k n) := (HD π ψ L.all).filter fun p => P p.2 with hT
    have full := h T (filter_subset _ _) ⟨L.he 0 (.inl c), mem_filter.2 ⟨L.he_mem _ _, Perm.SameCycle.refl _ c⟩⟩
      (fun p hp => by
        obtain ⟨a, b⟩ := mem_filter.1 hp
        refine mem_filter.2 ⟨mOn_apply_mem L.V_mem a, ?_⟩
        obtain ⟨ε, e⟩ := L.exists_he a
        rw [e]
        fin_cases ε
        · change P (L.V (L.he 0 p.2)).2; rw [L.V_he0]; exact b
        · change P (L.V (L.he 1 p.2)).2; rw [L.V_he1]; exact b)
      (fun p hp => by
        obtain ⟨a, b⟩ := mem_filter.1 hp
        refine mem_filter.2 ⟨mOn_apply_mem (TD_mem g L.all) a, ?_⟩
        obtain ⟨ε, e⟩ := L.exists_he a
        rw [e]
        obtain ⟨c', x⟩ := p
        dsimp only at b e ⊢
        have m1 : ∀ u, (M₀⁻¹ * M₁) u = M₀.symm (M₁ u) := fun u => rfl
        rcases x with u | v
        · fin_cases ε
          · change P (TD g L.all (L.he 0 (.inl u))).2
            rw [h0 u]; change (M₀⁻¹ * M₁).SameCycle c (M₀.symm (M₀ u)); rw [M₀.symm_apply_apply]; exact b
          · change P (TD g L.all (L.he 1 (.inl u))).2
            rw [h1 u]; change (M₀⁻¹ * M₁).SameCycle c (M₀.symm (M₁ u)); rw [← m1]; exact Perm.sameCycle_apply_right.2 b
        · fin_cases ε
          · change P (TD g L.all (L.he 0 (.inr v))).2
            rw [h0.symm L]; exact b
          · change P (TD g L.all (L.he 1 (.inr v))).2
            rw [h1.symm L]
            change (M₀⁻¹ * M₁).SameCycle c (M₁.symm v)
            rw [← Perm.sameCycle_apply_right, m1, M₁.apply_symm_apply]; exact b)
    have := L.he_mem 0 (.inl d)
    rw [← full] at this
    exact (mem_filter.1 this).2

end Line

end

end HamBip.Dec
