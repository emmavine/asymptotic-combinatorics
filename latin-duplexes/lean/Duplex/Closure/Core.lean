module

public import Duplex.Dense.Bridges
public import Duplex.Scales.Exponents

@[expose] public section

/-!
# The core of a Latin square

`Core L` contains the principal letters `act`, the hot letters `hot`, the domain `H`, a reference density `ref` and the allowed
centres `cen`. `Valid` contains what holds in all cases. Then there are two cases. In the first one, `Moment`, the projections of
the small lifts on `H` are the integer multiples of one function `t • h`, and there is a density with prescribed moment against
`h` for each centre. In the second one, `Exact`, these projections vanish; moreover all principal letters are hot, or there is
a `Reserve` of cold cells on which a phase, exact on `H`, takes small values which are not zero.
-/

namespace Duplex.Closure
open Finset ProperPlex Duplex.Dense Scales

noncomputable section

variable {n : ℕ}

/-- The cells of `D` which are not in `R` and not in the star of a letter of `A`. -/
def mask (L : Square n) (D R : Finset (Cell n)) (A : Finset (Letter n)) : Finset (Cell n) :=
  {e ∈ D | e ∉ R ∧ Disjoint (latin L e) A}

theorem mem_mask {L : Square n} {D R : Finset (Cell n)} {A : Finset (Letter n)} {e : Cell n} :
    e ∈ mask L D R A ↔ e ∈ D ∧ e ∉ R ∧ Disjoint (latin L e) A := mem_filter

theorem mask_sub (L : Square n) (D R : Finset (Cell n)) (A : Finset (Letter n)) : mask L D R A ⊆ D := filter_subset _ _

/-- Spectral gap of the reference density. -/
def refGap : ℝ := 1 / 10 ^ 4

/-- A density on `H` with sums `n` at the principal letters, bounded, with a small variance and a spectral gap. -/
structure Density (L : Square n) (act : Finset (Letter n)) (H : Finset (Cell n)) (ρ : Cell n → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ ρ e
  off : ∀ e ∉ H, ρ e = 0
  sum : ∀ v ∈ act, ∑ e with v ∈ latin L e, ρ e = n
  le : ∀ e, ρ e ≤ 6.06
  var : ∑ e, (ρ e - 1) ^ 2 ≤ 0.505 ^ 2 * (n : ℝ) ^ 2
  gap : ∀ X : Letter n → ℝ, (∀ v ∉ act, X v = 0) →
    |∑ e, (ρ e - 1) * cross L X e| ≤ (1 - refGap / 3) * n * ∑ v, X v ^ 2

structure Core (L : Square n) where
  act : Finset (Letter n)
  hot : Finset (Letter n)
  H : Finset (Cell n)
  ref : Cell n → ℝ
  cen : Finset (Cell n)

namespace Core

variable {L : Square n}

/-- The masks which the later parts use: few cells, few stars, and few cells at each remaining principal letter. -/
structure Admits (K : Core L) (R : Finset (Cell n)) (A : Finset (Letter n)) : Prop where
  stars : (#A : ℝ) ≤ n ^ᵣ 0.40
  cells : (#R : ℝ) ≤ n ^ᵣ 1.40
  light : ∀ v ∈ K.act, v ∉ A → (#{e ∈ R | v ∈ latin L e} : ℝ) ≤ n / 10 ^ 8

/-- The density of the domain. The number `σ` is the loss of degree. -/
structure Base (K : Core L) (σ : ℝ) : Prop where
  dense : Duplex.Dense L K.act K.H K.ref refGap
  /-- The loss is at most one half of what `dense` allows: there is room for a mask. -/
  room : ∀ v ∈ K.act, ∑ e with v ∈ latin L e ∧ e ∉ K.H, K.ref e ≤ refGap * n / 20
  small : (#K.actᶜ : ℝ) ≤ n ^ᵣ (1 - σ)
  even : ∀ i j, #{v ∈ K.act | v.1 = i} = #{v ∈ K.act | v.1 = j}

/-- Exact phases extend from a masked domain to `H`, up to a gauge. -/
def Extends (K : Core L) : Prop := ∀ R A, K.Admits R A → ∀ θ : Phase n,
  (∀ e ∈ mask L K.H R A, cellSum (latin L) θ e = 0) → ∃ ψ : Phase n, (∀ e ∈ K.H, cellSum (latin L) ψ e = 0) ∧
    ∃ γ : Fin 3 → UnitAddCircle, ∑ i, γ i = 0 ∧ ∀ v ∈ K.act, v ∉ A → θ v = ψ v + γ v.1

/-- The properties of all cores. -/
structure Valid (K : Core L) (σ : ℝ) : Prop extends K.Base σ where
  hot_sub : K.hot ⊆ K.act
  hot_cell : ∀ e ∈ K.H, ¬ Disjoint (latin L e) K.hot
  many : 0.3 * (n : ℝ) ^ 2 ≤ #{e ∈ K.H | latin L e ⊆ K.hot}
  loss : ∀ v ∈ K.act, (#{e | v ∈ latin L e ∧ e ∉ K.H ∧ ¬ Disjoint (latin L e) K.hot} : ℝ) ≤ n ^ᵣ (1 - σ)
  cen_sub : ∀ f ∈ K.cen, f ∈ K.H ∧ latin L f ⊆ K.hot
  extend : K.Extends

/-- One direction `t • h` on `H`, and its projections on the masked domains. -/
structure Direction (K : Core L) (t : ℝ) (h : Cell n → ℝ) (ψ : Phase n) : Prop where
  pos : 0 < t
  off : ∀ e ∉ K.H, h e = 0
  sum : ∀ v, ∑ e with v ∈ latin L e, h e = 0
  one : ∑ e, |h e| = 1
  sup : ∀ e, |h e| ≤ n ^ᵣ (-1.59)
  lift : Lift L K.H (n ^ᵣ (-0.5)) ψ (t • h)
  /-- The projection of `h` on a masked domain is close to `h`. -/
  near : ∀ R A, K.Admits R A →
    ∑ e ∈ mask L K.H R A, |proj L (K.act \ A) (mask L K.H R A) h e - h e| + ∑ e ∈ K.H \ mask L K.H R A, |h e| ≤ n ^ᵣ (-0.18)
  /-- The projections of small lifts are integer multiples. -/
  line : ∀ R A, K.Admits R A → ∀ θ z, Lift L (mask L K.H R A) (1 / 100) θ z →
    ∑ e ∈ mask L K.H R A, |z e| ≤ n ^ᵣ (1 + 1 / (2 * 10 ^ 6)) → ∃ k : ℤ,
      proj L (K.act \ A) (mask L K.H R A) z = (k * t) • proj L (K.act \ A) (mask L K.H R A) h ∧
        |(k : ℝ)| * t ≤ 2 * boundP refGap * ∑ e ∈ mask L K.H R A, |z e|
  group : ∀ p ∈ K.act, ∀ q ∈ K.act, p.1 ≠ q.1 →
    (Nat.card (exactGroup L K.act K.H p q) : ℝ) * max 1 (n ^ᵣ 1.55 / t) ≤ n ^ᵣ 1.001

/-- **First case**: a direction, of moderate size. -/
structure Moment (K : Core L) (ω t : ℝ) (h : Cell n → ℝ) (ψ : Phase n) : Prop extends K.Direction t h ψ where
  le : t ≤ n ^ᵣ (1 + ω / 100)
  hot_eq : K.hot = K.act
  card_cen : n ^ᵣ (2 - 3 * ω) ≤ #K.cen
  /-- For each centre, a density with a prescribed moment. -/
  dens : ∀ f ∈ K.cen, ∀ c : ℝ, |c| ≤ n ^ᵣ (-3 * ω) → ∃ ρ, Density L K.act K.H ρ ∧
    (∀ e ∈ K.H, n ^ᵣ (-3 * ω) ≤ ρ e) ∧ ∑ e ∈ K.H, ρ e * h e = -(n ^ 2 * h f) / 2 + c

/-- The projections of small lifts vanish on the masked domains. -/
def NoDirection (K : Core L) (ω : ℝ) : Prop := ∀ R A, K.Admits R A → ∀ θ z, Lift L (mask L K.H R A) (1 / 100) θ z →
  ∑ e ∈ mask L K.H R A, |z e| ≤ n ^ᵣ (1 + ω / 300) → proj L (K.act \ A) (mask L K.H R A) z = 0

/-- **Second case**: no direction. -/
structure Exact (K : Core L) (ω : ℝ) : Prop where
  cen_all : ∀ e ∈ K.H, latin L e ⊆ K.hot → e ∈ K.cen
  zero : K.NoDirection ω
  dens : ∃ ρ, Density L K.act K.H ρ ∧ ∀ e ∈ K.H, 1 / (8 * 10 ^ 30) ≤ ρ e

/-- Cold cells with small values of a phase which is exact on the core. -/
structure Reserve (K : Core L) (θ : Phase n) (res : Finset (Cell n)) : Prop where
  exact : ∀ e ∈ K.H, cellSum (latin L) θ e = 0
  cold : ∀ e ∈ res, latin L e ⊆ K.act ∧ Disjoint (latin L e) K.hot
  card : 0.9 * n ^ᵣ 1.86 ≤ #res
  val : ∀ e ∈ res, cellSum (latin L) θ e ≠ 0 ∧ ‖cellSum (latin L) θ e‖ ≤ n ^ᵣ (-0.56)

/-- The result of the construction of the core. -/
def Goal (N₀ : ℕ) : Prop := ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : Square n, Duplex.IsLatin L → ∃ K : Core L,
  (K.Valid 0.004 ∧ ∃ t h ψ, K.Moment (Exps.ω N₀) t h ψ) ∨
    (K.Valid (Exps.ω N₀ / 20) ∧ K.Exact (Exps.ω N₀) ∧ (K.hot = K.act ∨ ∃ θ res, K.Reserve θ res))

/-! ## Immediate consequences -/

variable {K : Core L} {σ η Q : ℝ} {R : Finset (Cell n)} {A : Finset (Letter n)}

/-- The masked domains are dense. -/
theorem Base.mask_dense (h : K.Base σ) (hL : Large η Q n) (hη : η ≤ 0.1) (hσ : η ≤ σ) (hQ : 10 ^ 8 ≤ Q) (hm : K.Admits R A) :
    Duplex.Dense L (K.act \ A) (mask L K.H R A) K.ref refGap := by
  have hn := h.dense.npos
  have h1 : (#A : ℝ) ≤ n / 10 ^ 8 := by
    have h2 := hL.absorb (a := 0.40) (b := 1) hQ (by linarith)
    rw [← hL.self] at h2
    rw [le_div_iff₀ (by norm_num)]
    linarith [hm.stars]
  have h3 (i : Fin 3) : (#{v ∈ K.act | v.1 = i} : ℝ) ≤ #{v ∈ K.act \ A | v.1 = i} + #A := by
    exact_mod_cast (card_le_card fun v hv => by
      simp only [mem_union, mem_filter, mem_sdiff] at hv ⊢
      tauto).trans (card_union_le _ _)
  have h4 : ∀ v ∈ K.act \ A, ∑ e with v ∈ latin L e ∧ e ∉ mask L K.H R A, K.ref e ≤ refGap * n / 10 := fun v hv => by
    obtain ⟨h5, h6⟩ := mem_sdiff.mp hv
    refine (loss_mask h.dense.square h.dense.nonneg h.dense.le R A h6).trans ?_
    have h7 := h.room v h5
    have h8 := hm.light v h5 h6
    rw [refGap] at h7 ⊢
    linarith
  refine h.dense.mask sdiff_subset (fun e he v hv => ?_) (fun i => ?_) h4
  · exact mem_sdiff.mpr ⟨h.dense.inside e (mask_sub _ _ _ _ he) hv, fun hA => disjoint_left.mp (mem_mask.mp he).2.2 hv hA⟩
  · have h5 : n ≤ #{v ∈ K.act | v.1 = i} + #K.actᶜ := by
      refine le_trans ?_ ((card_le_card (s := ({i} : Finset (Fin 3)) ×ˢ (univ : Finset (Fin n))) fun v hv => ?_).trans
        (card_union_le _ _))
      · simp
      · have h6 : v.1 = i := mem_singleton.mp (mem_product.mp hv).1
        by_cases h7 : v ∈ K.act
        · exact mem_union_left _ (mem_filter.mpr ⟨h7, h6⟩)
        · exact mem_union_right _ (mem_compl.mpr h7)
    have h6 : (n : ℝ) ≤ #{v ∈ K.act | v.1 = i} + #K.actᶜ := by exact_mod_cast h5
    have h7 := hL.absorb (a := 1 - σ) (b := 1) hQ (by linarith)
    rw [← hL.self] at h7
    have h8 := h.small
    linarith [h3 i]

namespace Valid

theorem isHot (h : K.Valid σ) : Hot L K.hot K.H (3 * n ^ᵣ (-σ)) where
  square := h.dense.square
  pos := h.dense.pos
  many := h.many.trans (by
    exact_mod_cast card_le_card fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)
  lost := by
    have hn := h.dense.npos
    have h1 : ({e | ¬ Disjoint (latin L e) K.hot ∧ e ∉ K.H} : Finset (Cell n)) ⊆
        K.hot.biUnion fun v => {e | v ∈ latin L e ∧ e ∉ K.H ∧ ¬ Disjoint (latin L e) K.hot} := fun e he => by
      obtain ⟨h2, h3⟩ := (mem_filter.mp he).2
      obtain ⟨v, h4, h5⟩ := not_disjoint_iff.mp h2
      exact mem_biUnion.mpr ⟨v, h5, mem_filter.mpr ⟨mem_univ _, h4, h3, h2⟩⟩
    have h2 : (#{e | ¬ Disjoint (latin L e) K.hot ∧ e ∉ K.H} : ℝ) ≤ ∑ v ∈ K.hot, n ^ᵣ (1 - σ) :=
      (Nat.cast_le.mpr ((card_le_card h1).trans card_biUnion_le)).trans (by
        push_cast
        exact sum_le_sum fun v hv => h.loss v (h.hot_sub hv))
    have h3 : (#K.hot : ℝ) ≤ 3 * n := by
      have h4 := card_le_univ K.hot
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h4
      exact_mod_cast h4
    rw [sum_const, nsmul_eq_mul] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_))
    rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one]
    ring

end Valid

end Core

end

end Duplex.Closure
