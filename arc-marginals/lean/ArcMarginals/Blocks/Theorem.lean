module

public import ArcMarginals.Blocks.Tools

@[expose] public section

/-!
# Elimination of the blocks, one at a time

The induction is carried by a general statement on *path systems*: rows `R`, columns `C`, and a bijection
`τ : C ≃ R` (the path entering at the column `y` leaves from the row `τ y`). A law is sought on the bijections
`σ : R ≃ C` of the support of `W` such that `τ ∘ σ` is a single cycle. Eliminating a block `s` replaces `τ` by
the first exit from the block, which depends on the circuit chosen in `s`.
-/

namespace Blocks

open Finset Filter Topology Realization

/-- The property provided by the realization theorem at rank `n`, for one class. -/
def MainAt (a B D C₀ εn : ℝ) (nn : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ) (r : ℕ) (cls : V → ZMod r),
    Admissible a B D nn n W r cls → ∃ ν, RealizationLaw D C₀ εn n W cls ν

/-- The conclusion for a path system. -/
structure PathLaw {R C S : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] [DecidableEq S]
    (D C₀ εn : ℝ) (n : ℕ) (row : R → S) (W : R → C → ℝ) (τ : C ≃ R) (ν : (R ≃ C) → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ ν σ
  sum_one : ∑ σ, ν σ = 1
  supp : ∀ σ, ν σ ≠ 0 → (∀ x, W x (σ x) ≠ 0) ∧ IsCircuit (σ.trans τ)
  marginal : ∀ x y, prob ν (fun σ => σ x = y) = W x y
  ent : (∑ x, ∑ y, Real.negMulLog (W x y)) - Fintype.card R - εn * Fintype.card R ≤ ∑ σ, Real.negMulLog (ν σ)
  thin : ∀ σ, ν σ ≠ 0 → ∀ (s : S) (f : R → ℝ) (g : C → ℝ),
    ∑ x ∈ univ.filter (fun x => row x = s), (f x - g (σ x)) ^ 2 ≤
      C₀ * ∑ x ∈ univ.filter (fun x => row x = s), ∑ y, W x y * (f x - g y) ^ 2
  pairs : ∀ x y x' y', (x, y) ≠ (x', y') →
    prob ν (fun σ => σ x = y ∧ σ x' = y') ≤ (n : ℝ) ^ D * W x y * W x' y'

/-! ## One block -/

section OneBlock

variable {R C S : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] [DecidableEq S]
  {a B D C₀ εn : ℝ} {nn : ℕ → ℕ} {n : ℕ} {row : R → S} {col : C → S} {W : R → C → ℝ}

/-- The block `s`, its columns renamed by `φ`. -/
def blockMatrix (W : R → C → ℝ) (s : S) (φ : {y // col y = s} ≃ {x // row x = s}) :
    {x // row x = s} → {x // row x = s} → ℝ :=
  fun x x' => W x.val (φ.symm x').val

lemma block_row_sum (h : Analytic a B D nn n row col W) {s : S} {x : R} (hx : row x = s) :
    ∑ y : {y // col y = s}, W x y.val = 1 := by
  rw [← sum_eq_sum_subtype (fun y => col y = s) (fun y => W x y) fun y hy => (h.support _ _ hy) ▸ hx]
  exact h.row_sum x

lemma block_col_sum (h : Analytic a B D nn n row col W) {s : S} {y : C} (hy : col y = s) :
    ∑ x : {x // row x = s}, W x.val y = 1 := by
  rw [← sum_eq_sum_subtype (fun x => row x = s) (fun x => W x y) fun x hx => (h.support _ _ hx).trans hy]
  exact h.col_sum y

lemma block_card (h : Analytic a B D nn n row col W) (s : S) :
    Fintype.card {x // row x = s} = Fintype.card {y // col y = s} := by
  have e : ∑ x : {x // row x = s}, ∑ y : {y // col y = s}, W x.val y.val
      = ∑ y : {y // col y = s}, ∑ x : {x // row x = s}, W x.val y.val := sum_comm
  rw [sum_congr rfl fun x _ => block_row_sum h x.2, sum_congr rfl fun y _ => block_col_sum h y.2] at e
  simpa using e

lemma classOf_one {V : Type} [Fintype V] [DecidableEq V] (i : ZMod 1) :
    classOf (fun _ : V => (0 : ZMod 1)) i = univ := by
  ext x
  simp [classOf, Subsingleton.elim i 0]

lemma block_admissible (h : Analytic a B D nn n row col W) (hn : 1 ≤ n) (hD : 1 ≤ D) (s : S)
    (φ : {y // col y = s} ≃ {x // row x = s}) (hφ : ∀ y, W (φ y).val y.val = 0) :
    Admissible a B D nn n (blockMatrix W s φ) 1 (fun _ => 0) := by
  have hcard : (univ.filter fun x => row x = s).card = Fintype.card {x // row x = s} :=
    (Fintype.card_subtype _).symm
  refine
    { bisto := ⟨fun x y => h.nonneg _ _, fun x => ?_, fun y => ?_⟩
      diag := fun x => ?_
      size := hcard ▸ h.size s
      r_pos := le_rfl
      r_le := ?_
      card_eq := fun i j => by rw [classOf_one, classOf_one]
      step := fun x y _ => Subsingleton.elim _ _
      gap := fun i => ?_
      floor := fun x y hxy => h.floor _ _ hxy
      localNorm := fun E hE P Q hP hQ => ?_ }
  · unfold blockMatrix
    rw [Equiv.sum_comp φ.symm fun y => W x.val y.val]
    exact block_row_sum h x.2
  · exact block_col_sum h (φ.symm y).2
  · have := hφ (φ.symm x)
    rwa [Equiv.apply_symm_apply] at this
  · rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hn) (zero_le_one.trans hD)
  · intro f g
    rw [classOf_one, classOf_one]
    set f0 : R → ℝ := fun x => if hx : row x = s then f ⟨x, hx⟩ else 0 with hf0
    set g0 : C → ℝ := fun y => if hy : col y = s then g (φ ⟨y, hy⟩) else 0 with hg0
    have ef : ∀ x : {x // row x = s}, f0 x.val = f x := fun x => by simp only [hf0, dif_pos x.2]
    have eg : ∀ y : {y // col y = s}, g0 y.val = g (φ y) := fun y => by simp only [hg0, dif_pos y.2]
    have sumC : ∀ G : C → ℝ, ∑ y ∈ univ.filter (fun y => col y = s), G y
        = ∑ x : {x // row x = s}, G (φ.symm x).val := fun G => by
      rw [sum_filter_subtype, Equiv.sum_comp φ.symm fun y => G y.val]
    obtain ⟨m, hm⟩ := h.gap s f0 g0
    refine ⟨m, ?_⟩
    simp only [sum_filter_subtype (fun x => row x = s), sumC, ef, eg, Equiv.apply_symm_apply] at hm
    exact hm
  · have key := h.localNorm s E hE (P.map (Function.Embedding.subtype _))
      (Q.map (φ.symm.toEmbedding.trans (Function.Embedding.subtype _)))
      (fun x hx => by
        obtain ⟨z, -, rfl⟩ := mem_map.1 hx
        exact z.2)
      (fun y hy => by
        obtain ⟨z, -, rfl⟩ := mem_map.1 hy
        exact (φ.symm z).2)
      (by rwa [card_map]) (by rwa [card_map])
    intro f g
    set f0 : R → ℝ := fun x => if hx : row x = s then f ⟨x, hx⟩ else 0 with hf0
    set g0 : C → ℝ := fun y => if hy : col y = s then g (φ ⟨y, hy⟩) else 0 with hg0
    have ef : ∀ x : {x // row x = s}, f0 x.val = f x := fun x => by simp only [hf0, dif_pos x.2]
    have eg : ∀ x : {x // row x = s}, g0 (φ.symm x).val = g x := fun x => by
      simp only [hg0, dif_pos (φ.symm x).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    have := key f0 g0
    simp only [sum_map, Function.Embedding.coe_subtype, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, ef, eg] at this
    exact this

/-- The realization theorem applied to the block `s`. -/
lemma block_law (hmain : MainAt a B D C₀ εn nn n) (h : Analytic a B D nn n row col W) (hn : 1 ≤ n)
    (hD : 1 ≤ D) (s : S) (φ : {y // col y = s} ≃ {x // row x = s}) (hφ : ∀ y, W (φ y).val y.val = 0) :
    ∃ ν, RealizationLaw D C₀ εn n (blockMatrix W s φ) (fun _ => (0 : ZMod 1)) ν :=
  hmain _ _ _ _ (block_admissible h hn hD s φ hφ)

lemma block_matEntropy (h : Analytic a B D nn n row col W) (s : S)
    (φ : {y // col y = s} ≃ {x // row x = s}) :
    matEntropy (blockMatrix W s φ) = ∑ x : {x // row x = s}, ∑ y, Real.negMulLog (W x.val y) := by
  unfold matEntropy blockMatrix
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.sum_comp φ.symm fun y => Real.negMulLog (W x.val y.val)]
  refine (sum_eq_sum_subtype (fun y => col y = s) (fun y => Real.negMulLog (W x.val y)) fun y hy => ?_).symm
  have : W x.val y ≠ 0 := fun h0 => hy (by simp [h0])
  exact (h.support _ _ this) ▸ x.2

lemma block_thin (h : Analytic a B D nn n row col W) (s : S) (φ : {y // col y = s} ≃ {x // row x = s})
    {π : Equiv.Perm {x // row x = s}} (hπ : Thin (fun _ => (0 : ZMod 1)) (blockMatrix W s φ) C₀ π)
    (f : R → ℝ) (g : C → ℝ) :
    ∑ x : {x // row x = s}, (f x.val - g (φ.symm (π x)).val) ^ 2 ≤
      C₀ * ∑ x : {x // row x = s}, ∑ y, W x.val y * (f x.val - g y) ^ 2 := by
  have := hπ 0 (fun x => f x.val) (fun x => g (φ.symm x).val)
  rw [classOf_one] at this
  refine this.trans_eq (congrArg _ (sum_congr rfl fun x _ => ?_))
  unfold blockMatrix
  rw [Equiv.sum_comp φ.symm fun y => W x.val y.val * (f x.val - g y.val) ^ 2]
  refine (sum_eq_sum_subtype (fun y => col y = s) (fun y => W x.val y * (f x.val - g y) ^ 2) fun y hy => ?_).symm
  exact (h.support _ _ (left_ne_zero_of_mul hy)) ▸ x.2

end OneBlock

/-! ## First exit from a block -/

section Exit

variable {R C S : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] [DecidableEq S]
  {row : R → S} {col : C → S} (τ : C ≃ R) (s : S)

/-- One step inside the block `s`, for the bijection `β` chosen in it. -/
def step (β : {x // row x = s} ≃ {y // col y = s}) (x : R) : R :=
  if h : row x = s then τ (β ⟨x, h⟩).val else x

variable {τ s} (β : {x // row x = s} ≃ {y // col y = s})

lemma step_pos {x : R} (h : row x = s) : step τ s β x = τ (β ⟨x, h⟩).val := dif_pos h

lemma step_cancel (k : ℕ) {u v : R} (hu : ∀ j < k, row ((step τ s β)^[j] u) = s)
    (hv : ∀ j < k, row ((step τ s β)^[j] v) = s)
    (h : (step τ s β)^[k] u = (step τ s β)^[k] v) : u = v := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    refine ih (fun j hj => hu j (by omega)) (fun j hj => hv j (by omega)) ?_
    have h1 := hu k (by omega)
    have h2 := hv k (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step_pos β h1, step_pos β h2] at h
    have := congrArg Subtype.val (β.injective (Subtype.ext (τ.injective h)))
    simpa using this

/-- If every point of the block eventually leaves it, the first exits form a bijection from the other columns
to the other rows. -/
lemma exists_exit (hcard : Fintype.card {y // ¬ col y = s} = Fintype.card {x // ¬ row x = s})
    (hex : ∀ y : {y // ¬ col y = s}, ∃ m, ¬ row ((step τ s β)^[m] (τ y.val)) = s) :
    ∃ τ' : {y // ¬ col y = s} ≃ {x // ¬ row x = s}, ∀ y, ∃ k,
      (τ' y).val = (step τ s β)^[k] (τ y.val) ∧ ∀ j < k, row ((step τ s β)^[j] (τ y.val)) = s := by
  classical
  set f : {y // ¬ col y = s} → {x // ¬ row x = s} :=
    fun y => ⟨(step τ s β)^[Nat.find (hex y)] (τ y.val), Nat.find_spec (hex y)⟩ with hf
  have hmin : ∀ y, ∀ j < Nat.find (hex y), row ((step τ s β)^[j] (τ y.val)) = s := fun y j hj =>
    not_not.1 (Nat.find_min (hex y) hj)
  have key : ∀ y1 y2 : {y // ¬ col y = s}, Nat.find (hex y1) ≤ Nat.find (hex y2) → f y1 = f y2 → y1 = y2 := by
    intro y1 y2 hle he
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have he' : (step τ s β)^[Nat.find (hex y1)] (τ y1.val)
        = (step τ s β)^[Nat.find (hex y1)] ((step τ s β)^[d] (τ y2.val)) := by
      rw [← Function.iterate_add_apply, ← hd]
      exact congrArg Subtype.val he
    have h0 := step_cancel β _ (hmin y1) (fun j hj => by
      rw [← Function.iterate_add_apply]
      exact hmin y2 _ (by omega)) he'
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Subtype.ext (τ.injective h0)
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd0
      rw [Nat.add_comm, Function.iterate_succ_apply', step_pos β (hmin y2 e (by omega))] at h0
      exact absurd ((τ.injective h0) ▸ (β _).2) y1.2
  have hinj : Function.Injective f := fun y1 y2 he => by
    rcases le_total (Nat.find (hex y1)) (Nat.find (hex y2)) with hle | hle
    · exact key y1 y2 hle he
    · exact (key y2 y1 hle he.symm).symm
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  exact ⟨Equiv.ofBijective f hbij, fun y => ⟨Nat.find (hex y), rfl, hmin y⟩⟩

end Exit

/-! ## The induction -/

section Induction

variable {a B D C₀ εn : ℝ} {nn : ℕ → ℕ} {n : ℕ}

theorem path_law (hmain : MainAt a B D C₀ εn nn n) (hn : 1 ≤ n) (hD : 1 ≤ D) :
    ∀ (k : ℕ) (R C S : Type) [Fintype R] [Fintype C] [Fintype S] [DecidableEq R] [DecidableEq C]
      [DecidableEq S] (row : R → S) (col : C → S) (W : R → C → ℝ) (τ : C ≃ R), Fintype.card S = k →
      Analytic a B D nn n row col W → (∀ y, W (τ y) y = 0) →
      (∀ x y, col (τ.symm x) ≠ row x → row (τ y) ≠ col y → W x y = 0) →
      (blockGraph row col τ).Preconnected → ∃ ν, PathLaw D C₀ εn n row W τ ν := by
  intro k
  induction k with
  | zero =>
    intro R C S _ _ _ _ _ _ row col W τ hk h _ _ _
    have : IsEmpty S := Fintype.card_eq_zero_iff.1 hk
    have : IsEmpty R := ⟨fun x => IsEmpty.false (row x)⟩
    have : IsEmpty C := ⟨fun y => IsEmpty.false (col y)⟩
    have huniv : (univ : Finset (R ≃ C)) = {τ.symm} := by
      ext σ
      simp only [mem_univ, mem_singleton, true_iff]
      exact Equiv.ext fun x => isEmptyElim x
    refine ⟨fun _ => 1,
      { nonneg := fun _ => zero_le_one
        sum_one := by rw [huniv, sum_singleton]
        supp := fun σ _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
        marginal := fun x => isEmptyElim x
        ent := ?_
        thin := fun σ _ s => isEmptyElim s
        pairs := fun x => isEmptyElim x }⟩
    simp
  | succ k ih =>
    intro R C S _ _ _ _ _ _ row col W τ hk h hloop hdir hconn
    classical
    -- a block whose removal keeps the digraph of blocks connected
    have hS : Nonempty S := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨s, hs⟩ : ∃ s : S, ((blockGraph row col τ).induce ({s}ᶜ : Set S)).Preconnected := by
      rcases subsingleton_or_nontrivial S with hsub | hnt
      · obtain ⟨s⟩ := hS
        exact ⟨s, fun u => absurd (Subsingleton.elim u.1 s) u.2⟩
      · have hG : (blockGraph row col τ).Connected := ⟨hconn⟩
        obtain ⟨s, hs⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
        exact ⟨s, hs.preconnected⟩
    -- the columns of `s` renamed as rows of `s`, following `τ` for the loops
    have hcard := block_card h s
    set p : {y // col y = s} → Prop := fun y => row (τ y.val) = s with hp
    set q : {x // row x = s} → Prop := fun x => col (τ.symm x.val) = s with hq
    let e1 : {y // p y} ≃ {x // q x} :=
      { toFun := fun y => ⟨⟨τ y.1.1, y.2⟩, by
          show col (τ.symm (τ y.1.1)) = s
          rw [τ.symm_apply_apply]; exact y.1.2⟩
        invFun := fun x => ⟨⟨τ.symm x.1.1, x.2⟩, by
          show row (τ (τ.symm x.1.1)) = s
          rw [τ.apply_symm_apply]; exact x.1.2⟩
        left_inv := fun y => by
          apply Subtype.ext; apply Subtype.ext
          exact τ.symm_apply_apply _
        right_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext
          exact τ.apply_symm_apply _ }
    have hcompl : Fintype.card {y // ¬ p y} = Fintype.card {x // ¬ q x} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard, Fintype.card_congr e1]
    obtain ⟨φ, hφp, hφn⟩ : ∃ φ : {y // col y = s} ≃ {x // row x = s},
        (∀ y, p y → (φ y).val = τ y.val) ∧ ∀ y, ¬ p y → ¬ q (φ y) := by
      let e2 := Fintype.equivOfCardEq hcompl
      refine ⟨(Equiv.sumCompl p).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl q)),
        fun y hy => ?_, fun y hy => ?_⟩
      · simp [Equiv.sumCompl_symm_apply_of_pos hy, e1]
      · simpa [Equiv.sumCompl_symm_apply_of_neg hy] using (e2 ⟨y, hy⟩).2
    have hφ0 : ∀ y, W (φ y).val y.val = 0 := by
      intro y
      by_cases hy : p y
      · rw [hφp y hy]; exact hloop _
      · refine hdir _ _ (fun hc => hφn y hy ?_) (fun hc => hy ?_)
        · exact hc.trans (φ y).2
        · exact hc.trans y.2
    obtain ⟨νs, hνs⟩ := block_law hmain h hn hD s φ hφ0
    -- the remaining system
    set row' : {x // ¬ row x = s} → {t : S // t ≠ s} := fun x => ⟨row x.1, x.2⟩ with hrow'
    set col' : {y // ¬ col y = s} → {t : S // t ≠ s} := fun y => ⟨col y.1, y.2⟩ with hcol'
    set W' : {x // ¬ row x = s} → {y // ¬ col y = s} → ℝ := fun x y => W x.1 y.1 with hW'
    have hsumC : ∀ x : {x // ¬ row x = s}, ∀ F : C → ℝ, (∀ y, F y ≠ 0 → W x.1 y ≠ 0) →
        ∑ y, F y = ∑ y : {y // ¬ col y = s}, F y.1 := fun x F hF =>
      sum_eq_sum_subtype _ F fun y hy hc => x.2 ((h.support _ _ (hF y hy)).trans hc)
    have hsumR : ∀ y : {y // ¬ col y = s}, ∀ F : R → ℝ, (∀ x, F x ≠ 0 → W x y.1 ≠ 0) →
        ∑ x, F x = ∑ x : {x // ¬ row x = s}, F x.1 := fun y F hF =>
      sum_eq_sum_subtype _ F fun x hx hc => y.2 ((h.support _ _ (hF x hx)).symm.trans hc)
    have hfR : ∀ (u : {t : S // t ≠ s}) (F : R → ℝ),
        ∑ x ∈ univ.filter (fun x => row' x = u), F x.1 = ∑ x ∈ univ.filter (fun x => row x = u.1), F x := by
      intro u F
      refine sum_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ e => Subtype.ext e)
        (fun x hx => ?_) (fun _ _ => rfl)
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact congrArg Subtype.val hx
      · simp only [mem_filter, mem_univ, true_and] at hx
        exact ⟨⟨x, hx ▸ u.2⟩, by simpa [hrow', Subtype.ext_iff] using hx, rfl⟩
    have hfC : ∀ (u : {t : S // t ≠ s}) (F : C → ℝ),
        ∑ y ∈ univ.filter (fun y => col' y = u), F y.1 = ∑ y ∈ univ.filter (fun y => col y = u.1), F y := by
      intro u F
      refine sum_bij (fun y _ => y.1) (fun y hy => ?_) (fun x _ y _ e => Subtype.ext e)
        (fun y hy => ?_) (fun _ _ => rfl)
      · simp only [mem_filter, mem_univ, true_and] at hy ⊢
        exact congrArg Subtype.val hy
      · simp only [mem_filter, mem_univ, true_and] at hy
        exact ⟨⟨y, hy ▸ u.2⟩, by simpa [hcol', Subtype.ext_iff] using hy, rfl⟩
    have h' : Analytic a B D nn n row' col' W' := by
      refine
        { nonneg := fun x y => h.nonneg _ _
          row_sum := fun x => ?_
          col_sum := fun y => ?_
          support := fun x y hxy => Subtype.ext (h.support _ _ hxy)
          size := fun u => ?_
          gap := fun u f g => ?_
          floor := fun x y hxy => h.floor _ _ hxy
          localNorm := fun u E hE P Q hP hQ hPc hQc f g => ?_ }
      · rw [show ∑ y, W' x y = ∑ y, W x.1 y from (hsumC x (fun y => W x.1 y) fun _ hy => hy).symm]
        exact h.row_sum _
      · rw [show ∑ x, W' x y = ∑ x, W x y.1 from (hsumR y (fun x => W x y.1) fun _ hx => hx).symm]
        exact h.col_sum _
      · have : (univ.filter fun x => row' x = u).card = (univ.filter fun x => row x = u.1).card := by
          have := hfR u (fun _ => 1)
          simp only [sum_const, nsmul_eq_mul, mul_one] at this
          exact_mod_cast this
        rw [this]
        exact h.size u.1
      · set f0 : R → ℝ := fun x => if hx : ¬ row x = s then f ⟨x, hx⟩ else 0 with hf0
        set g0 : C → ℝ := fun y => if hy : ¬ col y = s then g ⟨y, hy⟩ else 0 with hg0
        have ef : ∀ x : {x // ¬ row x = s}, f x = f0 x.1 := fun x => by simp only [hf0, dif_pos x.2]
        have eg : ∀ y : {y // ¬ col y = s}, g y = g0 y.1 := fun y => by simp only [hg0, dif_pos y.2]
        obtain ⟨m, hm⟩ := h.gap u.1 f0 g0
        refine ⟨m, ?_⟩
        simp only [ef, eg, hW']
        rw [hfR u fun x => (f0 x - m) ^ 2, hfC u fun y => (g0 y - m) ^ 2,
          hfR u fun x => ∑ y ∈ univ.filter (fun y => col' y = u), W x y.1 * (f0 x - g0 y.1) ^ 2]
        refine hm.trans_eq (sum_congr rfl fun x _ => ?_)
        exact (hfC u fun y => W x y * (f0 x - g0 y) ^ 2).symm
      · set f0 : R → ℝ := fun x => if hx : ¬ row x = s then f ⟨x, hx⟩ else 0 with hf0
        set g0 : C → ℝ := fun y => if hy : ¬ col y = s then g ⟨y, hy⟩ else 0 with hg0
        have ef : ∀ x : {x // ¬ row x = s}, f x = f0 x.1 := fun x => by simp only [hf0, dif_pos x.2]
        have eg : ∀ y : {y // ¬ col y = s}, g y = g0 y.1 := fun y => by simp only [hg0, dif_pos y.2]
        have := h.localNorm u.1 E hE (P.map (Function.Embedding.subtype _)) (Q.map (Function.Embedding.subtype _))
          (fun x hx => by
            obtain ⟨z, hz, rfl⟩ := mem_map.1 hx
            exact congrArg Subtype.val (hP z hz))
          (fun y hy => by
            obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
            exact congrArg Subtype.val (hQ z hz))
          (by rwa [card_map]) (by rwa [card_map]) f0 g0
        simp only [sum_map, Function.Embedding.coe_subtype] at this
        simp only [ef, eg, hW']
        exact this
    have hcard' : Fintype.card {y // ¬ col y = s} = Fintype.card {x // ¬ row x = s} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr τ, hcard]
    have hkS : Fintype.card {t : S // t ≠ s} = k := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hk]; omega
    -- if other blocks remain, some column of `s` is sent outside `s`
    have hout : Nonempty {y // ¬ col y = s} → ∃ y : {y // col y = s}, ¬ p y := by
      rintro ⟨y0⟩
      have hx0 : ¬ row (τ y0.1) = s ∨ ¬ ∀ x : {x // row x = s}, q x := by
        by_cases hr : row (τ y0.1) = s
        · refine Or.inr fun hall => y0.2 ?_
          have := hall ⟨τ y0.1, hr⟩
          simpa [hq] using this
        · exact Or.inl hr
      by_contra hcon
      push Not at hcon
      have hq_all : ∀ x : {x // row x = s}, q x := by
        have hp0 : Fintype.card {y // ¬ p y} = 0 :=
          Fintype.card_eq_zero_iff.2 ⟨fun y => y.2 (hcon y.1)⟩
        rw [hcompl] at hp0
        intro x
        by_contra hx
        exact (Fintype.card_eq_zero_iff.1 hp0).false ⟨x, hx⟩
      obtain ⟨t, ht⟩ : ∃ t, t ≠ s := by
        rcases hx0 with hr | hr
        · exact ⟨_, hr⟩
        · exact absurd hq_all hr
      obtain ⟨w⟩ := hconn s t
      obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart {s} rfl ht
      have hadj := d.adj
      rw [Set.mem_singleton_iff] at hd1 hd2
      rw [hd1] at hadj
      rcases hadj.2 with ⟨y, hy1, hy2⟩ | ⟨y, hy1, hy2⟩
      · exact hd2 (hy2.symm.trans (hcon ⟨y, hy1⟩))
      · have := hq_all ⟨τ y, hy2⟩
        simp only [hq, τ.symm_apply_apply] at this
        exact hd2 (hy1.symm.trans this)
    -- the rest of the construction, for a circuit `π` of the block
    have hrest : ∀ π : Equiv.Perm {x // row x = s}, νs π ≠ 0 →
        ∃ τ' : {y // ¬ col y = s} ≃ {x // ¬ row x = s},
          (∃ ν', PathLaw D C₀ εn n row' W' τ' ν') ∧
          ∀ σ' : {x // ¬ row x = s} ≃ {y // ¬ col y = s}, IsCircuit (σ'.trans τ') →
            IsCircuit ((glue (π.trans φ.symm) σ').trans τ) := by
      intro π hπ
      have hπc : IsCircuit π := (hνs.law.supp π hπ).1
      set β := π.trans φ.symm with hβ
      set M := step τ s β with hM
      have hMin : ∀ z : {x // row x = s}, row (M z.1) = s → M z.1 = (π z).1 := by
        intro z hz
        have e : M z.1 = τ (φ.symm (π z)).1 := step_pos β z.2
        rw [e] at hz ⊢
        rw [← hφp _ hz, φ.apply_symm_apply]
      have hleave : Nonempty {y // ¬ col y = s} → ∀ z : {x // row x = s}, ∃ m, ¬ row (M^[m] z.1) = s := by
        intro hne z0
        obtain ⟨y, hy⟩ := hout hne
        set z := π.symm (φ y) with hz
        have hzleave : ¬ row (M z.1) = s := by
          have e : M z.1 = τ (φ.symm (π z)).1 := step_pos β z.2
          rw [e, hz, π.apply_symm_apply, φ.symm_apply_apply]
          exact hy
        have walk : ∀ (j : ℕ) (w : {x // row x = s}), (π ^ j) w = z → ∃ m, ¬ row (M^[m] w.1) = s := by
          intro j
          induction j with
          | zero =>
            intro w hw
            rw [pow_zero, Equiv.Perm.one_apply] at hw
            exact ⟨1, by rw [Function.iterate_one, hw]; exact hzleave⟩
          | succ j ihj =>
            intro w hw
            by_cases hstay : row (M w.1) = s
            · obtain ⟨m, hm⟩ := ihj (π w) (by rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hw)
              exact ⟨m + 1, by rw [Function.iterate_succ_apply, hMin w hstay]; exact hm⟩
            · exact ⟨1, hstay⟩
        obtain ⟨j, hj⟩ := (hπc z0 z).exists_nat_pow_eq
        exact walk j z0 hj
      have hex : ∀ y : {y // ¬ col y = s}, ∃ m, ¬ row (M^[m] (τ y.1)) = s := by
        intro y
        by_cases hr : row (τ y.1) = s
        · exact hleave ⟨y⟩ ⟨_, hr⟩
        · exact ⟨0, hr⟩
      obtain ⟨τ', hτ'⟩ := exists_exit β hcard' hex
      have hloop' : ∀ y, W' (τ' y) y = 0 := by
        intro y
        by_contra hne
        obtain ⟨j, hj, hjs⟩ := hτ' y
        have hrc : row (τ' y).1 = col y.1 := h.support _ _ hne
        cases j with
        | zero =>
          rw [Function.iterate_zero_apply] at hj
          exact hne (by simp only [hW', hj]; exact hloop _)
        | succ j =>
          have hlast := hjs j (by omega)
          rw [← hM] at hj hlast
          rw [Function.iterate_succ_apply', show M (M^[j] (τ y.1)) = τ (β ⟨_, hlast⟩).1 from step_pos β hlast]
            at hj
          refine hne (hdir _ _ (fun hc => ?_) (fun hc => ?_))
          · rw [hj, τ.symm_apply_apply, (β _).2, ← hj] at hc
            exact (τ' y).2 hc.symm
          · have := hjs 0 (by omega)
            rw [Function.iterate_zero_apply] at this
            exact y.2 (hc.symm.trans this)
      have hdir' : ∀ x y, col' (τ'.symm x) ≠ row' x → row' (τ' y) ≠ col' y → W' x y = 0 := by
        intro x y hx hy
        by_contra hne
        have hrc : row x.1 = col y.1 := h.support _ _ hne
        refine hne (hdir _ _ (fun hc => ?_) (fun hc => ?_))
        · obtain ⟨j, hj, hjs⟩ := hτ' (τ'.symm x)
          rw [τ'.apply_symm_apply] at hj
          cases j with
          | zero =>
            rw [Function.iterate_zero_apply] at hj
            refine hx (Subtype.ext ?_)
            rw [hj, τ.symm_apply_apply] at hc
            show col (τ'.symm x).1 = row x.1
            rw [hj]; exact hc
          | succ j =>
            have hlast := hjs j (by omega)
            rw [Function.iterate_succ_apply', step_pos β hlast] at hj
            rw [hj, τ.symm_apply_apply, (β _).2, ← hj] at hc
            exact x.2 hc.symm
        · obtain ⟨j, hj, hjs⟩ := hτ' y
          cases j with
          | zero =>
            rw [Function.iterate_zero_apply] at hj
            refine hy (Subtype.ext ?_)
            show row (τ' y).1 = col y.1
            rw [hj]; exact hc
          | succ j =>
            have := hjs 0 (by omega)
            rw [Function.iterate_zero_apply] at this
            exact x.2 (hrc.trans (hc.symm.trans this))
      have hconn' : (blockGraph row' col' τ').Preconnected := by
        refine fun u v => SimpleGraph.Reachable.mono (G := (blockGraph row col τ).induce ({s}ᶜ : Set S))
          (fun a b hab => ?_) (hs ⟨u.1, u.2⟩ ⟨v.1, v.2⟩)
        have arc : ∀ a b : {t : S // t ≠ s}, (∃ y, col y = a.1 ∧ row (τ y) = b.1) →
            ∃ y, col' y = a ∧ row' (τ' y) = b := by
          rintro a b ⟨y, hy1, hy2⟩
          have hyc : ¬ col y = s := hy1 ▸ a.2
          have hyr : ¬ row (τ y) = s := hy2 ▸ b.2
          refine ⟨⟨y, hyc⟩, Subtype.ext hy1, Subtype.ext ?_⟩
          obtain ⟨j, hj, hjs⟩ := hτ' ⟨y, hyc⟩
          cases j with
          | zero =>
            rw [Function.iterate_zero_apply] at hj
            show row (τ' ⟨y, hyc⟩).1 = b.1
            rw [hj]; exact hy2
          | succ j => exact absurd (hjs 0 (by omega)) hyr
        refine ⟨fun e => hab.1 (congrArg Subtype.val e), ?_⟩
        exact hab.2.imp (arc ⟨a.1, a.2⟩ ⟨b.1, b.2⟩) (arc ⟨b.1, b.2⟩ ⟨a.1, a.2⟩)
      refine ⟨τ', ih _ _ _ row' col' W' τ' hkS h' hloop' hdir' hconn', fun σ' hσ' => ?_⟩
      set ρ : Equiv.Perm R := (glue β σ').trans τ with hρ
      have hρin : ∀ x, row x = s → ρ x = M x := fun x hx => by
        show τ (glue β σ' x) = M x
        rw [glue_pos (p := fun z => row z = s) β σ' hx, show M x = τ (β ⟨x, hx⟩).1 from step_pos β hx]
      have hρout : ∀ x : {x // ¬ row x = s}, ρ x.1 = τ (σ' x).1 := fun x => by
        show τ (glue β σ' x.1) = _
        rw [glue_neg (p := fun z => row z = s) β σ' x.2]
      have hiter : ∀ (j : ℕ) (x : R), (∀ i < j, row (M^[i] x) = s) → (ρ ^ j) x = M^[j] x := by
        intro j x
        induction j with
        | zero => simp
        | succ j ihj =>
          intro hj
          rw [pow_succ', Equiv.Perm.mul_apply, ihj (fun i hi => hj i (by omega)),
            hρin _ (hj j (by omega)), Function.iterate_succ_apply']
      have hnext : ∀ x : {x // ¬ row x = s}, ρ.SameCycle x.1 ((σ'.trans τ') x).1 := by
        intro x
        obtain ⟨j, hj, hjs⟩ := hτ' (σ' x)
        refine ⟨((j + 1 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, hρout, hiter j _ hjs]
        exact hj.symm
      have hout2 : ∀ x y : {x // ¬ row x = s}, ρ.SameCycle x.1 y.1 := by
        intro x y
        obtain ⟨j, hj⟩ := (hσ' x y).exists_nat_pow_eq
        have : ∀ j : ℕ, ρ.SameCycle x.1 (((σ'.trans τ') ^ j : Equiv.Perm _) x).1 := by
          intro j
          induction j with
          | zero => exact Equiv.Perm.SameCycle.refl _ _
          | succ j ihj =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact ihj.trans (hnext _)
        exact hj ▸ this j
      have hreach : ∀ x : R, Nonempty {x // ¬ row x = s} → ∃ z : {x // ¬ row x = s}, ρ.SameCycle x z.1 := by
        intro x ⟨x0⟩
        by_cases hx : row x = s
        · have hne : Nonempty {y // ¬ col y = s} := ⟨σ' x0⟩
          have hex' : ∃ m, ¬ row (M^[m] x) = s := hleave hne ⟨x, hx⟩
          refine ⟨⟨M^[Nat.find hex'] x, Nat.find_spec hex'⟩, ((Nat.find hex' : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast]
          exact hiter _ _ fun i hi => not_not.1 (Nat.find_min hex' hi)
        · exact ⟨⟨x, hx⟩, Equiv.Perm.SameCycle.refl _ _⟩
      intro x y
      by_cases hne : Nonempty {x // ¬ row x = s}
      · obtain ⟨z, hz⟩ := hreach x hne
        obtain ⟨w, hw⟩ := hreach y hne
        exact (hz.trans (hout2 z w)).trans hw.symm
      · have hall : ∀ x : R, row x = s := fun x => by
          by_contra hx
          exact hne ⟨⟨x, hx⟩⟩
        have hpow : ∀ (j : ℕ) (w : {x // row x = s}), (ρ ^ j) w.1 = ((π ^ j) w).1 := by
          intro j w
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [pow_succ', Equiv.Perm.mul_apply, ihj, pow_succ', Equiv.Perm.mul_apply,
              hρin _ (hall _), hMin _ (hall _)]
        obtain ⟨j, hj⟩ := (hπc ⟨x, hall x⟩ ⟨y, hall y⟩).exists_nat_pow_eq
        refine ⟨(j : ℤ), ?_⟩
        rw [zpow_natCast, hpow j ⟨x, hall x⟩, hj]
    -- the law: first the circuit of the block, then the rest
    choose τ' hlaw hcirc using hrest
    choose ν' hν' using hlaw
    set μ' : Equiv.Perm {x // row x = s} → ({x // ¬ row x = s} ≃ {y // ¬ col y = s}) → ℝ :=
      fun π => if hπ : νs π ≠ 0 then ν' π hπ else 0 with hμ'
    set μ : Equiv.Perm {x // row x = s} × ({x // ¬ row x = s} ≃ {y // ¬ col y = s}) → ℝ :=
      fun z => νs z.1 * μ' z.1 z.2 with hμ
    set G : Equiv.Perm {x // row x = s} × ({x // ¬ row x = s} ≃ {y // ¬ col y = s}) → (R ≃ C) :=
      fun z => glue (z.1.trans φ.symm) z.2 with hG
    have hGinj : Function.Injective G := by
      intro z w e
      obtain ⟨e1', e2'⟩ := glue_injective e
      refine Prod.ext (Equiv.ext fun x => ?_) e2'
      exact φ.symm.injective (DFunLike.congr_fun e1' x)
    have hμ'eq : ∀ π (hπ : νs π ≠ 0), μ' π = ν' π hπ := fun π hπ => dif_pos hπ
    have havg : ∀ F F' : Equiv.Perm {x // row x = s} → ℝ, (∀ π, νs π ≠ 0 → F π = F' π) →
        ∑ π, νs π * F π = ∑ π, νs π * F' π := fun F F' hF => sum_congr rfl fun π _ => by
      by_cases hπ : νs π = 0
      · simp [hπ]
      · rw [hF π hπ]
    have hprob : ∀ E : (R ≃ C) → Prop, ∀ [DecidablePred E],
        prob (push G μ) E = ∑ π, νs π * ∑ σ', if E (G (π, σ')) then μ' π σ' else 0 := by
      intro E _
      rw [prob_push]
      unfold prob
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun π _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun σ' _ => ?_
      by_cases hE : E (G (π, σ')) <;> simp [hE, hμ]
    have hGpos : ∀ π σ' (x : R) (hx : row x = s), G (π, σ') x = (φ.symm (π ⟨x, hx⟩)).1 :=
      fun π σ' x hx => by
      show glue (π.trans φ.symm) σ' x = _
      rw [glue_pos (p := fun z => row z = s) _ _ hx]; rfl
    have hGneg : ∀ π σ' (x : R) (hx : ¬ row x = s), G (π, σ') x = (σ' ⟨x, hx⟩).1 :=
      fun π σ' x hx => by
      show glue (π.trans φ.symm) σ' x = _
      rw [glue_neg (p := fun z => row z = s) _ _ hx]
    have hone : ∀ π, νs π ≠ 0 → ∑ σ', μ' π σ' = 1 := fun π hπ => by
      rw [hμ'eq π hπ]; exact (hν' π hπ).sum_one
    -- events that depend only on the block, or only on the rest
    have hin : ∀ E : Equiv.Perm {x // row x = s} → Prop, ∀ [DecidablePred E],
        ∑ π, νs π * (∑ σ', if E π then μ' π σ' else 0) = prob νs E := by
      intro E _
      unfold prob
      refine sum_congr rfl fun π _ => ?_
      by_cases hE : E π
      · simp only [if_pos hE]
        by_cases hπ : νs π = 0
        · simp [hπ]
        · rw [hone π hπ, mul_one]
      · simp [hE]
    have hrow : ∀ (x : R) (hx : row x = s) (y : C),
        prob νs (fun π => (φ.symm (π ⟨x, hx⟩)).1 = y) = W x y := by
      intro x hx y
      by_cases hy : col y = s
      · have key := hνs.marginal ⟨x, hx⟩ (φ ⟨y, hy⟩)
        unfold marg blockMatrix at key
        rw [φ.symm_apply_apply] at key
        rw [← key]
        refine prob_iff _ fun π => ?_
        constructor
        · intro e
          rw [← φ.symm_apply_eq]
          exact Subtype.ext e
        · intro e
          rw [e, φ.symm_apply_apply]
      · have h0 : W x y = 0 := by
          by_contra hne
          exact hy ((h.support _ _ hne) ▸ hx)
        rw [h0]
        unfold prob
        refine sum_eq_zero fun π _ => if_neg fun e => hy ?_
        exact e ▸ (φ.symm _).2
    have hW0 : ∀ x y, ¬ row x = s → col y = s → W x y = 0 := by
      intro x y hx hy
      by_contra hne
      exact hx ((h.support _ _ hne).trans hy)
    have hmargR : ∀ π, νs π ≠ 0 → ∀ (x : R) (hx : ¬ row x = s) (y : C),
        (∑ σ', if (σ' ⟨x, hx⟩).1 = y then μ' π σ' else 0) = W x y := by
      intro π hπ x hx y
      by_cases hy : col y = s
      · rw [hW0 x y hx hy]
        exact sum_eq_zero fun σ' _ => if_neg fun e => (σ' _).2 (e ▸ hy)
      · have key := (hν' π hπ).marginal ⟨x, hx⟩ ⟨y, hy⟩
        rw [hμ'eq π hπ, sum_ite_eq_prob]
        refine Eq.trans (prob_iff _ fun σ' => ?_) key
        exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    have hsum_νs : ∑ π, νs π = 1 := hνs.law.sum_one
    have hout_marg : ∀ (x : R) (hx : ¬ row x = s) (y : C),
        ∑ π, νs π * (∑ σ', if (σ' ⟨x, hx⟩).1 = y then μ' π σ' else 0) = W x y := by
      intro x hx y
      rw [havg _ (fun _ => W x y) fun π hπ => hmargR π hπ x hx y, ← sum_mul, hsum_νs, one_mul]
    have hmix : ∀ (x : R) (hx : row x = s) (y : C) (x' : R) (hx' : ¬ row x' = s) (y' : C),
        ∑ π, νs π * (∑ σ', if (φ.symm (π ⟨x, hx⟩)).1 = y ∧ (σ' ⟨x', hx'⟩).1 = y' then μ' π σ' else 0)
          = W x y * W x' y' := by
      intro x hx y x' hx' y'
      rw [← hrow x hx y]
      unfold prob
      rw [sum_mul]
      refine sum_congr rfl fun π _ => ?_
      by_cases hE : (φ.symm (π ⟨x, hx⟩)).1 = y
      · simp only [hE, true_and, if_true]
        by_cases hπ : νs π = 0
        · simp [hπ]
        · rw [hmargR π hπ x' hx' y']
      · simp [hE]
    have hnD : 1 ≤ (n : ℝ) ^ D := Real.one_le_rpow (by exact_mod_cast hn) (zero_le_one.trans hD)
    have hbig : ∀ x y x' y', W x y * W x' y' ≤ (n : ℝ) ^ D * W x y * W x' y' := by
      intro x y x' y'
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (h.nonneg _ _) (h.nonneg _ _)) hnD
    refine ⟨push G μ,
      { nonneg := push_nonneg G fun z => ?_
        sum_one := ?_
        supp := fun σ hσ => ?_
        marginal := fun x y => ?_
        ent := ?_
        thin := fun σ hσ t f g => ?_
        pairs := fun x y x' y' hne => ?_ }⟩
    · show 0 ≤ νs z.1 * μ' z.1 z.2
      by_cases hπ : νs z.1 = 0
      · simp [hπ]
      · rw [hμ'eq _ hπ]
        exact mul_nonneg (hνs.law.nonneg _) ((hν' _ hπ).nonneg _)
    · rw [sum_push, Fintype.sum_prod_type]
      simp only [hμ, ← mul_sum]
      rw [havg _ (fun _ => 1) fun π hπ => hone π hπ]
      simpa using hsum_νs
    · obtain ⟨⟨π, σ'⟩, rfl, hz⟩ := push_ne_zero hσ
      have hπ : νs π ≠ 0 := left_ne_zero_of_mul hz
      have hσ' : ν' π hπ σ' ≠ 0 := by
        rw [← hμ'eq π hπ]; exact right_ne_zero_of_mul hz
      obtain ⟨hs1, hs2⟩ := (hν' π hπ).supp σ' hσ'
      refine ⟨fun x => ?_, ?_⟩
      · by_cases hx : row x = s
        · rw [hGpos π σ' x hx]
          exact (hνs.law.supp π hπ).2 ⟨x, hx⟩
        · rw [hGneg π σ' x hx]
          exact hs1 ⟨x, hx⟩
      · have : τ' π hπ = τ' π hπ := rfl
        exact hcirc π hπ σ' hs2
    · rw [hprob]
      by_cases hx : row x = s
      · simp only [hGpos _ _ x hx]
        rw [hin fun π => (φ.symm (π ⟨x, hx⟩)).1 = y]
        exact hrow x hx y
      · simp only [hGneg _ _ x hx]
        exact hout_marg x hx y
    · rw [sum_negMulLog_push hGinj, Fintype.sum_prod_type]
      have hchain : ∀ π, ∑ σ', Real.negMulLog (μ (π, σ'))
          = Real.negMulLog (νs π) * (∑ σ', μ' π σ') + νs π * ∑ σ', Real.negMulLog (μ' π σ') := by
        intro π
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun σ' _ => ?_
        simp only [hμ, Real.negMulLog_mul]
        ring
      have hA : ∑ π, Real.negMulLog (νs π) * (∑ σ', μ' π σ') = entropy νs := by
        refine sum_congr rfl fun π _ => ?_
        by_cases hπ : νs π = 0
        · simp [hπ]
        · rw [hone π hπ, mul_one]
      set L : ℝ := (∑ x, ∑ y, Real.negMulLog (W' x y)) - Fintype.card {x // ¬ row x = s}
        - εn * Fintype.card {x // ¬ row x = s} with hL
      have hB : L ≤ ∑ π, νs π * ∑ σ', Real.negMulLog (μ' π σ') := by
        have e : L = ∑ π, νs π * L := by rw [← sum_mul, hsum_νs, one_mul]
        rw [e]
        refine sum_le_sum fun π _ => ?_
        by_cases hπ : νs π = 0
        · simp [hπ]
        · refine mul_le_mul_of_nonneg_left ?_ (hνs.law.nonneg _)
          rw [hμ'eq π hπ]
          exact (hν' π hπ).ent
      have hE := hνs.ent
      rw [block_matEntropy h s φ] at hE
      have hsplit : ∑ x, ∑ y, Real.negMulLog (W x y)
          = (∑ x : {x // row x = s}, ∑ y, Real.negMulLog (W x.1 y)) + ∑ x, ∑ y, Real.negMulLog (W' x y) := by
        rw [sum_split_subtype (fun x => row x = s)]
        refine congrArg _ (sum_congr rfl fun x _ => ?_)
        refine hsumC x (fun y => Real.negMulLog (W x.1 y)) fun y hy h0 => hy ?_
        simp [h0]
      have hc : (Fintype.card R : ℝ)
          = Fintype.card {x // row x = s} + Fintype.card {x // ¬ row x = s} := by
        rw [← Nat.cast_add, ← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl fun x => row x = s)]
      simp only [hchain]
      rw [sum_add_distrib, hA, hsplit, hc]
      rw [hL] at hB
      linarith
    · obtain ⟨⟨π, σ'⟩, rfl, hz⟩ := push_ne_zero hσ
      have hπ : νs π ≠ 0 := left_ne_zero_of_mul hz
      have hσ' : ν' π hπ σ' ≠ 0 := by
        rw [← hμ'eq π hπ]; exact right_ne_zero_of_mul hz
      by_cases ht : t = s
      · subst t
        rw [sum_filter_subtype, sum_filter_subtype (fun x => row x = s)
          (fun x => ∑ y, W x y * (f x - g y) ^ 2)]
        refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) (block_thin h s φ (hνs.thin π hπ) f g)
        rw [hGpos π σ' x.1 x.2]
      · have key := (hν' π hπ).thin σ' hσ' ⟨t, ht⟩ (fun x => f x.1) (fun y => g y.1)
        have e1' : ∑ x ∈ univ.filter (fun x => row x = t), (f x - g (G (π, σ') x)) ^ 2
            = ∑ x ∈ univ.filter (fun x => row' x = ⟨t, ht⟩), (f x.1 - g (σ' x).1) ^ 2 := by
          rw [← hfR ⟨t, ht⟩ fun x => (f x - g (G (π, σ') x)) ^ 2]
          refine sum_congr rfl fun x _ => ?_
          rw [hGneg π σ' x.1 x.2]
        have e2' : ∑ x ∈ univ.filter (fun x => row x = t), ∑ y, W x y * (f x - g y) ^ 2
            = ∑ x ∈ univ.filter (fun x => row' x = ⟨t, ht⟩), ∑ y, W' x y * (f x.1 - g y.1) ^ 2 := by
          rw [← hfR ⟨t, ht⟩ fun x => ∑ y, W x y * (f x - g y) ^ 2]
          refine sum_congr rfl fun x _ => ?_
          exact hsumC x (fun y => W x.1 y * (f x.1 - g y) ^ 2) fun y hy => left_ne_zero_of_mul hy
        rw [e1', e2']
        exact key
    · rw [hprob]
      by_cases hx : row x = s <;> by_cases hx' : row x' = s
      · simp only [hGpos _ _ x hx, hGpos _ _ x' hx']
        rw [hin fun π => (φ.symm (π ⟨x, hx⟩)).1 = y ∧ (φ.symm (π ⟨x', hx'⟩)).1 = y']
        by_cases hy : col y = s ∧ col y' = s
        · have hne' : ((⟨x, hx⟩, φ ⟨y, hy.1⟩) : {x // row x = s} × {x // row x = s})
              ≠ (⟨x', hx'⟩, φ ⟨y', hy.2⟩) := by
            intro e
            obtain ⟨e1', e2'⟩ := Prod.mk.inj e
            refine hne (Prod.ext (congrArg Subtype.val e1') ?_)
            exact congrArg Subtype.val (φ.injective e2')
          have key := hνs.pairs _ _ _ _ hne'
          unfold blockMatrix at key
          rw [φ.symm_apply_apply, φ.symm_apply_apply] at key
          refine le_of_eq_of_le ?_ key
          refine prob_iff _ fun π => and_congr ?_ ?_
          · rw [← φ.symm_apply_eq, Subtype.ext_iff]
          · rw [← φ.symm_apply_eq, Subtype.ext_iff]
        · refine le_of_eq_of_le (sum_eq_zero fun π _ => if_neg fun e => hy ?_)
            ((mul_nonneg (h.nonneg _ _) (h.nonneg _ _)).trans (hbig x y x' y'))
          exact ⟨e.1 ▸ (φ.symm _).2, e.2 ▸ (φ.symm _).2⟩
      · simp only [hGpos _ _ x hx, hGneg _ _ x' hx']
        rw [hmix x hx y x' hx' y']
        exact hbig _ _ _ _
      · simp only [hGneg _ _ x hx, hGpos _ _ x' hx']
        have key := hmix x' hx' y' x hx y
        simp only [and_comm] at key ⊢
        rw [key, mul_comm]
        exact hbig _ _ _ _
      · simp only [hGneg _ _ x hx, hGneg _ _ x' hx']
        have key : ∀ π, νs π ≠ 0 →
            (∑ σ', if (σ' ⟨x, hx⟩).1 = y ∧ (σ' ⟨x', hx'⟩).1 = y' then μ' π σ' else 0)
              ≤ (n : ℝ) ^ D * W x y * W x' y' := by
          intro π hπ
          by_cases hy : col y = s ∨ col y' = s
          · refine le_of_eq_of_le (sum_eq_zero fun σ' _ => if_neg fun e => ?_)
              ((mul_nonneg (h.nonneg _ _) (h.nonneg _ _)).trans (hbig x y x' y'))
            exact hy.elim (fun hc => (σ' _).2 (e.1 ▸ hc)) fun hc => (σ' _).2 (e.2 ▸ hc)
          · obtain ⟨hy1, hy2⟩ := not_or.1 hy
            have hne' : ((⟨x, hx⟩, ⟨y, hy1⟩) : {x // ¬ row x = s} × {y // ¬ col y = s})
                ≠ (⟨x', hx'⟩, ⟨y', hy2⟩) := by
              intro e
              obtain ⟨e1', e2'⟩ := Prod.mk.inj e
              exact hne (Prod.ext (congrArg Subtype.val e1') (congrArg Subtype.val e2'))
            have := (hν' π hπ).pairs _ _ _ _ hne'
            rw [hμ'eq π hπ, sum_ite_eq_prob]
            refine le_of_eq_of_le (prob_iff _ fun σ' => ?_) this
            exact and_congr ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
              ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
        have : ∑ π, νs π * ((n : ℝ) ^ D * W x y * W x' y') = (n : ℝ) ^ D * W x y * W x' y' := by
          rw [← sum_mul, hsum_νs, one_mul]
        rw [← this]
        refine sum_le_sum fun π _ => ?_
        by_cases hπ : νs π = 0
        · simp [hπ]
        · exact mul_le_mul_of_nonneg_left (key π hπ) (hνs.law.nonneg _)

end Induction

/-! ## The theorem -/

theorem block_theorem : BlockTheorem := by
  intro a B D ha ha1 hB hD
  obtain ⟨C₀, h⟩ := Realization.realization a B D ha ha1 hB hD
  refine ⟨C₀, fun nn => ?_⟩
  obtain ⟨n₀, ε, hε, h⟩ := h nn
  refine ⟨max n₀ 1, ε, hε, fun n hn V S _ _ _ _ row col W hW => ?_⟩
  have hmain : MainAt a B D C₀ (ε n) nn n := fun U _ _ W r cls hU => h n (le_of_max_le_left hn) U W r cls hU
  obtain ⟨ν, hν⟩ := path_law hmain (le_of_max_le_right hn) hD (Fintype.card S) V V S row col W
    (Equiv.refl V) rfl hW.toAnalytic (fun y => hW.diag y) (fun x y hx hy => hW.noDirect x y hx hy)
    hW.connected
  refine ⟨ν, ?_⟩
  exact
    { law := ⟨hν.nonneg, hν.sum_one, fun σ hσ => ⟨(hν.supp σ hσ).2, (hν.supp σ hσ).1⟩⟩
      marginal := fun x y => hν.marginal x y
      ent := hν.ent
      thin := hν.thin
      pairs := hν.pairs }

end Blocks
