module

public import ArcMarginals.Blocks.Theorem
public import ArcMarginals.Applications.Products.Theorem

@[expose] public section

/-!
# Tests of the statement

1. With one block the hypotheses are those of the realization theorem for one class.
2. Two copies of an admissible matrix, exchanging one vertex, form a block system with two blocks and two
   passage vertices.
3. Such matrices exist at every large rank (walk on the product of `n` complete digraphs on three points).
-/

namespace Blocks

open Finset Filter Topology Realization

variable {a B D : ℝ} {nn : ℕ → ℕ} {n : ℕ}

/-! ## One block -/

lemma of_admissible {V : Type} [Fintype V] [DecidableEq V] {W : V → V → ℝ} {cls : V → ZMod 1}
    (h : Admissible a B D nn n W 1 cls) :
    BlockSystem a B D nn n (fun _ : V => PUnit.unit.{1}) (fun _ => PUnit.unit) W := by
  have hu : ∀ i : ZMod 1, classOf cls i = univ := fun i => by
    ext x
    simp [classOf, Subsingleton.elim (cls x) i]
  have hf : ∀ s : PUnit.{1}, (univ.filter fun _ : V => PUnit.unit = s) = univ := fun s =>
    filter_true_of_mem fun _ _ => Subsingleton.elim _ _
  refine
    { nonneg := h.bisto.nonneg
      row_sum := h.bisto.row
      col_sum := h.bisto.col
      support := fun _ _ _ => rfl
      size := fun s => by rw [hf, card_univ]; exact h.size
      gap := fun s => by
        have := h.gap 0
        rw [hu, hu] at this
        rw [hf]
        exact this
      floor := h.floor
      localNorm := fun s E hE P Q _ _ hP hQ => h.localNorm E hE P Q hP hQ
      diag := h.diag
      connected := fun u v => by
        rw [Subsingleton.elim u v]
      noDirect := fun _ _ hx => absurd rfl hx }

/-- With one block, `block_theorem` gives back the realization theorem for one class. -/
theorem one_block : ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∃ C₀ : ℝ, ∀ nn : ℕ → ℕ,
    ∃ n₀ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ) (cls : V → ZMod 1),
      Admissible a B D nn n W 1 cls → ∃ ν, RealizationLaw D C₀ (ε n) n W cls ν := by
  intro a B D ha ha1 hB hD
  obtain ⟨C₀, h⟩ := block_theorem a B D ha ha1 hB hD
  refine ⟨C₀, fun nn => ?_⟩
  obtain ⟨n₀, ε, hε, h⟩ := h nn
  refine ⟨n₀, ε, hε, fun n hn V _ _ W cls hW => ?_⟩
  obtain ⟨ν, hν⟩ := h n hn V PUnit _ _ W (of_admissible hW)
  refine ⟨ν, { law := hν.law, marginal := hν.marginal, ent := hν.ent, thin := ?_, pairs := hν.pairs }⟩
  intro σ hσ i f g
  have hu : classOf cls i = univ := by
    ext x
    simp [classOf, Subsingleton.elim (cls x) i]
  have := hν.thin σ hσ PUnit.unit f g
  rw [filter_true_of_mem fun _ _ => rfl] at this
  rwa [hu]

/-! ## Two copies exchanging one vertex -/

section Glued

variable {V0 : Type} [Fintype V0] [DecidableEq V0] (v0 : V0) (W0 : V0 → V0 → ℝ)

/-- The block in which a vertex of the two copies is a row: exchanged at `v0`. -/
def glRow (x : V0 × Bool) : Bool := if x.1 = v0 then !x.2 else x.2

/-- The block in which it is a column. -/
def glCol (x : V0 × Bool) : Bool := x.2

def glW (x y : V0 × Bool) : ℝ := if glRow v0 x = glCol y then W0 x.1 y.1 else 0

/-- The row `v` of the block `s`. -/
def rowEmb (s : Bool) : V0 ↪ V0 × Bool :=
  ⟨fun v => (v, if v = v0 then !s else s), fun _ _ h => congrArg Prod.fst h⟩

def colEmb (s : Bool) : V0 ↪ V0 × Bool := ⟨fun v => (v, s), fun _ _ h => congrArg Prod.fst h⟩

lemma glRow_iff (s : Bool) (x : V0 × Bool) : glRow v0 x = s ↔ rowEmb v0 s x.1 = x := by
  obtain ⟨v, b⟩ := x
  unfold glRow rowEmb
  by_cases h : v = v0 <;> cases b <;> cases s <;> simp [h]

lemma glRow_rowEmb (s : Bool) (v : V0) : glRow v0 (rowEmb v0 s v) = s := (glRow_iff v0 s _).2 rfl

lemma filter_row (s : Bool) : (univ.filter fun x => glRow v0 x = s) = univ.map (rowEmb v0 s) := by
  ext x
  simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
  constructor
  · exact fun h => ⟨x.1, (glRow_iff v0 s x).1 h⟩
  · rintro ⟨v, rfl⟩
    exact glRow_rowEmb v0 s v

lemma filter_col (s : Bool) : (univ.filter fun y : V0 × Bool => glCol y = s) = univ.map (colEmb s) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
  constructor
  · exact fun h => ⟨y.1, Prod.ext rfl h.symm⟩
  · rintro ⟨v, rfl⟩
    rfl

lemma glW_emb (s : Bool) (v w : V0) : glW v0 W0 (rowEmb v0 s v) (colEmb s w) = W0 v w := by
  unfold glW
  rw [if_pos (by rw [glRow_rowEmb]; rfl)]
  rfl

lemma glued {cls : V0 → ZMod 1} (h : Admissible a B D nn n W0 1 cls) :
    BlockSystem a B D nn n (glRow v0) glCol (glW v0 W0) := by
  have hu : ∀ i : ZMod 1, classOf cls i = univ := fun i => by
    ext x
    simp [classOf, Subsingleton.elim (cls x) i]
  have hsupp : ∀ x y, glW v0 W0 x y ≠ 0 → glRow v0 x = glCol y ∧ W0 x.1 y.1 ≠ 0 := by
    intro x y hxy
    unfold glW at hxy
    split_ifs at hxy with hc
    · exact ⟨hc, hxy⟩
    · exact absurd rfl hxy
  refine
    { nonneg := fun x y => by
        unfold glW
        split_ifs
        exacts [h.bisto.nonneg _ _, le_rfl]
      row_sum := fun x => ?_
      col_sum := fun y => ?_
      support := fun x y hxy => (hsupp x y hxy).1
      size := fun s => by
        rw [filter_row, card_map, card_univ]
        exact h.size
      gap := fun s f g => ?_
      floor := fun x y hxy => by
        obtain ⟨hc, h0⟩ := hsupp x y hxy
        unfold glW
        rw [if_pos hc]
        exact h.floor _ _ h0
      localNorm := fun s E hE P Q hPs hQs hP hQ f g => ?_
      diag := fun x => ?_
      connected := ?_
      noDirect := fun x y hx hy => ?_ }
  · rw [Fintype.sum_prod_type]
    refine (sum_congr rfl fun w _ => ?_).trans (h.bisto.row x.1)
    cases hx : glRow v0 x <;> simp [glW, glCol, hx]
  · rw [Fintype.sum_prod_type]
    refine (sum_congr rfl fun v _ => ?_).trans (h.bisto.col y.1)
    obtain ⟨w, c⟩ := y
    by_cases hv : v = v0 <;> cases c <;> simp [glW, glRow, glCol, hv]
  · obtain ⟨m, hm⟩ := h.gap 0 (fun v => f (rowEmb v0 s v)) (fun w => g (colEmb s w))
    refine ⟨m, ?_⟩
    rw [hu, hu] at hm
    rw [filter_row, filter_col]
    simp only [sum_map, glW_emb]
    exact hm
  · have hPe : ∀ x ∈ P, rowEmb v0 s x.1 = x := fun x hx => (glRow_iff v0 s x).1 (hPs x hx)
    have hQe : ∀ y ∈ Q, colEmb s y.1 = y := fun y hy => Prod.ext rfl (hQs y hy).symm
    have injP : Set.InjOn Prod.fst (P : Set (V0 × Bool)) := fun x hx y hy e => by
      rw [← hPe x hx, ← hPe y hy, e]
    have injQ : Set.InjOn Prod.fst (Q : Set (V0 × Bool)) := fun x hx y hy e => by
      rw [← hQe x hx, ← hQe y hy, e]
    have key := h.localNorm E hE (P.image Prod.fst) (Q.image Prod.fst)
      (by rwa [card_image_of_injOn injP]) (by rwa [card_image_of_injOn injQ])
      (fun v => f (rowEmb v0 s v)) (fun w => g (colEmb s w))
    simp only [sum_image injP, sum_image injQ] at key
    have e1 : ∑ x ∈ P, f (rowEmb v0 s x.1) ^ 2 = ∑ x ∈ P, f x ^ 2 :=
      sum_congr rfl fun x hx => by rw [hPe x hx]
    have e2 : ∑ y ∈ Q, g (colEmb s y.1) ^ 2 = ∑ y ∈ Q, g y ^ 2 :=
      sum_congr rfl fun y hy => by rw [hQe y hy]
    have e3 : ∑ x ∈ P, ∑ y ∈ Q, W0 x.1 y.1 * f (rowEmb v0 s x.1) * g (colEmb s y.1)
        = ∑ x ∈ P, ∑ y ∈ Q, glW v0 W0 x y * f x * g y :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
        rw [← glW_emb v0 W0 s x.1 y.1, hPe x hx, hQe y hy]
    rwa [e1, e2, e3] at key
  · unfold glW
    split_ifs
    exacts [h.diag _, rfl]
  · have adj : (blockGraph (glRow v0) glCol (id : V0 × Bool → V0 × Bool)).Adj false true := by
      refine ⟨Bool.false_ne_true, Or.inl ⟨(v0, false), rfl, ?_⟩⟩
      simp [glRow]
    intro u v
    cases u <;> cases v
    exacts [SimpleGraph.Reachable.refl _, adj.reachable, adj.reachable.symm, SimpleGraph.Reachable.refl _]
  · have hx0 : x.1 = v0 := by
      by_contra hc
      exact hx (by simp [glRow, glCol, hc])
    have hy0 : y.1 = v0 := by
      by_contra hc
      exact hy (by simp [glRow, glCol, hc])
    unfold glW
    split_ifs
    exacts [by rw [hx0, hy0]; exact h.diag _, rfl]

/-- `v0` gives two passage vertices. -/
lemma glued_passage (b : Bool) : glRow v0 (v0, b) ≠ glCol (v0, b) := by
  simp [glRow, glCol]

end Glued

/-! ## Non-vacuity -/

open Applications.Products in
/-- At every large rank there is a one-class admissible matrix. -/
theorem exists_one_class : ∀ᶠ n : ℕ in atTop, ∃ W : (Fin n → Fin 3) → (Fin n → Fin 3) → ℝ,
    Admissible (1 / 4) 4 2 (prodNN 3) n W 1 (fun _ => 0) := by
  have h1 := eventually_geometric (r := 1 - (((3 : ℕ) : ℝ) ^ 3)⁻¹) (by norm_num) (by norm_num)
    (2 * (K1 3 : ℝ)) (β := (((3 : ℕ) : ℝ) ^ 3)⁻¹) (by norm_num)
  filter_upwards [h1, eventually_ge_atTop (8 * K2 3 * 3 ^ 3), eventually_ge_atTop (2 * 3 ^ 3)] with n hflow hg hf
  have hn1 : 1 ≤ n := by omega
  set F : Fin n → Fin 3 → Fin 3 → Prop := fun _ a b => a ≠ b with hF
  have e01 : (0 : Fin 3) ≠ 1 := by decide
  have e12 : (1 : Fin 3) ≠ 2 := by decide
  have e20 : (2 : Fin 3) ≠ 0 := by decide
  have hsc : ∀ i, StronglyConnected (F i) := fun i a b => by
    by_cases hab : a = b
    · exact ⟨0, hab⟩
    · exact ⟨1, b, hab, rfl⟩
  have hper : ∀ i, IsPeriod (F i) 1 := fun i =>
    { dvd := fun _ _ _ => one_dvd _
      greatest := fun d hd => by
        have h2 : d ∣ 2 := hd 0 2 ⟨1, e01, 0, e01.symm, rfl⟩
        have h3 : d ∣ 3 := hd 0 3 ⟨1, e01, 2, e12, 0, e20, rfl⟩
        have := Nat.dvd_sub h3 h2
        simpa using this }
  have hgcd : (univ : Finset (Fin n)).gcd (fun _ => 1) = 1 :=
    Nat.dvd_one.1 (Finset.gcd_dvd (mem_univ (⟨0, hn1⟩ : Fin n)))
  have key := admissible_product (n := n) (α := fun _ => Fin 3) (F := F) (p := fun _ => 1)
    (h := fun _ _ => 0) (b := 3) hsc (fun _ _ h => h rfl) hper
    (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ => by simp) (by omega) (by omega) hf
    hflow (by exact_mod_cast hg)
  have gen : ∀ (r : ℕ) (c : (Fin n → Fin 3) → ZMod r), r = 1 →
      ((∀ k k' : ZMod r, (classOf c k).card = (classOf c k').card) →
        ∃ W : (Fin n → Fin 3) → (Fin n → Fin 3) → ℝ,
          Admissible (1 / 4) 4 2 (prodNN 3) n W r c ∧ ∀ x y, W x y ≠ 0 → Arc F x y) →
      ∃ W : (Fin n → Fin 3) → (Fin n → Fin 3) → ℝ, Admissible (1 / 4) 4 2 (prodNN 3) n W 1 (fun _ => 0) := by
    intro r c hr H
    subst hr
    obtain ⟨W, hW, -⟩ := H fun k k' => by rw [Subsingleton.elim k k']
    have : c = fun _ => 0 := funext fun _ => Subsingleton.elim (α := ZMod 1) _ _
    exact ⟨W, this ▸ hW⟩
  exact gen _ _ hgcd key

/-- The hypotheses of the block theorem hold, at every large rank, for a matrix with two blocks and two passage
vertices; hence its conclusion applies to it. -/
theorem nonvacuous : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (row col : V → Bool) (W : V → V → ℝ),
      BlockSystem (1 / 4) 4 2 (Applications.Products.prodNN 3) n row col W ∧
      (∃ v, row v ≠ col v) ∧ ∃ C₀ εn : ℝ, ∃ ν, BlockLaw 2 C₀ εn n row W ν := by
  obtain ⟨C₀, h⟩ := block_theorem (1 / 4) 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₁, ε, -, h⟩ := h (Applications.Products.prodNN 3)
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 exists_one_class
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  obtain ⟨W0, hW0⟩ := h2 n (le_of_max_le_right hn)
  set v0 : Fin n → Fin 3 := fun _ => 0
  have hsys := glued v0 W0 hW0
  obtain ⟨ν, hν⟩ := h n (le_of_max_le_left hn) _ Bool _ _ _ hsys
  exact ⟨_, inferInstance, inferInstance, _, _, _, hsys, ⟨(v0, false), glued_passage v0 false⟩,
    C₀, ε n, ν, hν⟩

end Blocks
