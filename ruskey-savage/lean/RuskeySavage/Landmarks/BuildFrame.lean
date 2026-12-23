module

public import RuskeySavage.Landmarks.Sectors
public import RuskeySavage.Circuits.Main

@[expose] public section

/-!
# The landmark theorem: the `Frame` of a system of levels with landmarks, from the circuit theorem sector by sector
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 800000

namespace Combined.Landmarks

open Finset SimpleGraph RuskeySavage Combined Filter Topology

noncomputable section

open scoped Classical

instance circuitFintype (ρ : Type) [Fintype ρ] [DecidableEq ρ] : Fintype (Circuit ρ) :=
  Fintype.ofInjective (fun c => (c.σ, c.rows)) fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    cases a; cases b; simp_all

lemma circuit_fix {ρ : Type} [Fintype ρ] [DecidableEq ρ] (c : Circuit ρ) {u : ρ}
    (h : u ∉ c.rows) : c.σ u = u := by
  rcases c.valid with ⟨_, h2⟩ | ⟨h1, _⟩
  · rw [h2, Equiv.Perm.mem_support, not_not] at h; exact h
  · rw [h1]; rfl

lemma circuit_mem {ρ : Type} [Fintype ρ] [DecidableEq ρ] (c : Circuit ρ) {u : ρ}
    (h : u ∈ c.rows) : c.σ u ∈ c.rows := by
  rcases c.valid with ⟨_, h2⟩ | ⟨h1, _⟩
  · rw [h2] at h ⊢; exact Equiv.Perm.apply_mem_support.2 h
  · rw [h1]; exact h

variable {n k : ℕ} [NeZero k] {a B : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {R : Finset (ι × ι)} {Ws : Sym2 (Place n) → ℝ}

/-- What the circuit theorem says for one bistochastic matrix. -/
structure CircOut {ρ χ : Type} [Fintype ρ] [DecidableEq ρ] (W : ρ → χ → ℝ) (L Smax : ℕ)
    (C₁ C₂ c ε : ℝ) (n : ℕ) where
  mu : (ρ ≃ χ) → ℝ
  K : (ρ ≃ χ) → Circuit ρ → ℝ
  Us : Circuit ρ → Finset ρ
  near : ρ → Finset ρ
  mu0 : ∀ h, 0 < mu h
  K0 : ∀ h c, 0 ≤ K h c
  adm : ∀ h c, K h c ≠ 0 → c.rows.card = 1 ∨ (L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L)
  nz : ∀ h c, K h c ≠ 0 → ∀ u ∈ c.rows, W u (h (c.σ u)) ≠ 0
  bal : ∀ h c, (∀ u, W u (h u) ≠ 0) → mu h * K h c = mu (c.act h) * K (c.act h) c.rev
  Urev : ∀ c, Us c.rev = Us c
  Ucard : ∀ c, ((Us c).card : ℝ) ≤ (n : ℝ) ^ C₁
  rowsU : ∀ c : Circuit ρ, (c.rows.card = 1 ∨ (L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L)) →
    c.rows ⊆ Us c
  loc : ∀ h h' c, (∀ u, W u (h u) ≠ 0) → (∀ u, W u (h' u) ≠ 0) → (∀ u ∈ Us c, h u = h' u) →
    K h c = K h' c
  nearc : ∀ x, ((near x).card : ℝ) ≤ (n : ℝ) ^ C₁
  nears : ∀ x c, x ∈ Us c → ∃ u ∈ near x, u ∈ c.rows
  sum_le : ∀ h, (∀ u, W u (h u) ≠ 0) → ∀ u,
    ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c ≤ C₂
  step_le : ∀ h, (∀ u, W u (h u) ≠ 0) → ∀ u v,
    ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = v), K h c ≤ C₂ * W u (h v)
  avail : ∀ h, (∀ u, W u (h u) ≠ 0) → ∀ S : Finset ρ, S.card ≤ Smax → ∃ Ex : Finset ρ,
    (Ex.card : ℝ) ≤ ε * S.card ∧
    (∀ u, u ∉ Ex → ∀ r, r ∉ Ex → c * W u (h r) ≤
      ∑ e ∈ univ.filter (fun e : Circuit ρ => u ∈ e.rows ∧ e.σ u = r ∧
        ∀ v ∈ e.rows, v ∈ S → v = u ∨ v = r), K h e) ∧
    ∀ u, u ∉ Ex → ∑ v ∈ S ∪ Ex, W u (h v) ≤ 1 / 2

/-- The circuit theorem in this form. -/
lemma circ_out : ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧ ∀ a B : ℝ, 0 < a → 1 ≤ B → ∃ C₁ : ℝ,
    ∀ e : ℕ, 1 ≤ e → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ρ χ : Type) (_ : Fintype ρ) (_ : Fintype χ) (_ : DecidableEq ρ) (_ : DecidableEq χ) (pr : ρ → V n) (pc : χ → V n)
      (W : ρ → χ → ℝ),
      2 ≤ Fintype.card ρ → Fintype.card ρ ≤ 2 ^ (2 * n) →
      (∀ u, ∑ v, W u v = 1) → (∀ v, ∑ u, W u v = 1) →
      (∀ u v, 0 ≤ W u v ∧ W u v ≤ (n : ℝ) ^ (-a)) →
      (∀ g : ρ → ℝ, ∀ g' : χ → ℝ, ∃ m : ℝ, (n : ℝ) ^ (-B) *
        (∑ u, (g u - m) ^ 2 + ∑ v, (g' v - m) ^ 2) ≤ ∑ u, ∑ v, W u v * (g u - g' v) ^ 2) →
      (∀ u v, W u v ≠ 0 → (Q n).Adj (pr u) (pc v)) →
      (∀ x, ((univ.filter fun u => pr u = x).card : ℝ) ≤ 2) →
      (∀ x, ((univ.filter fun v => pc v = x).card : ℝ) ≤ 2) →
      Nonempty (CircOut W ⌈(n : ℝ) ^ (B + 4)⌉₊ (n ^ e) C₁ C₂ c (ε n) n) := by
  obtain ⟨C₂, c, h2, hc, H⟩ := stepCircuitsFixed
  refine ⟨C₂, c, h2, hc, fun a B ha hB => ?_⟩
  obtain ⟨C₁, H⟩ := H a B ha hB
  refine ⟨C₁, fun e he => ?_⟩
  obtain ⟨ε, hε, n₀, H⟩ := H 2 (e : ℝ) (by norm_num) (by exact_mod_cast he)
  refine ⟨ε, hε, n₀, fun n hn ρ χ _ _ _ _ pr pc W c1 c2 r col bd gap adj f1 f2 => ?_⟩
  obtain ⟨mu, K, Us, near, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    H n hn ρ χ inferInstance inferInstance inferInstance inferInstance pr pc W c1 c2 r col bd gap
      adj (fun x => by convert f1 x) (fun x => by convert f2 x)
  have inst : ∀ i : Fintype (Circuit ρ), i = circuitFintype ρ := fun i => Subsingleton.elim _ _
  refine ⟨⟨mu, K, Us, near, p1, p2, p3, p4, p5, fun c => (p6 c).1, fun c => (p6 c).2, p7, p8,
    fun x => (p9 x).1, fun x => (p9 x).2, fun h hh u => ?_, fun h hh u v => ?_,
    fun h hh S hS => ?_⟩⟩
  · obtain ⟨i, q1, _, _⟩ := p10 h hh
    obtain rfl := inst i
    exact le_of_eq_of_le (sum_congr (by ext; simp) fun _ _ => rfl) (q1 u)
  · obtain ⟨i, _, q2, _⟩ := p10 h hh
    obtain rfl := inst i
    exact le_of_eq_of_le (sum_congr (by ext; simp) fun _ _ => rfl) (q2 u v)
  · obtain ⟨i, _, _, q3⟩ := p10 h hh
    obtain rfl := inst i
    obtain ⟨Ex, e1, e2, e3⟩ := q3 S (by rw [Real.rpow_natCast]; exact_mod_cast hS)
    refine ⟨Ex, e1, fun u hu r hr => ?_, fun u hu => ?_⟩
    · exact (e2 u hu r hr).trans_eq (sum_congr (by ext; simp) fun _ _ => rfl)
    · exact le_of_eq_of_le (sum_congr (by ext; simp) fun _ _ => rfl) (e3 u hu)

/-! ## The global frame -/

abbrev Circ (o : Option (Fin n)) (out : ι → Place n) (lev : ι → ZMod k) (R : Finset (ι × ι)) :=
  Σ s : Sec k o, Circuit (Rows o out lev R s)

/-- Positions used by the dispersion estimates. -/
structure Geo (F_P : ι → ι → ℝ) (pd pa : ι → V n) (η : ℝ) : Prop where
  step : Proofs.StepHyp n 2 η F_P pd pa
  outdeg : ∀ u, (Nat.card {v // F_P u v ≠ 0} : ℝ) ≤ 2 * n
  indeg : ∀ u, (Nat.card {v // F_P v u ≠ 0} : ℝ) ≤ 2 * n

lemma two_per {α : Type*} [Fintype α] (p : α → Place n) (hp : Function.Injective p) (x : V n) :
    (univ.filter fun u => (p u).1 = x).card ≤ 2 := by
  have h : (univ.filter fun u => (p u).1 = x).card ≤ (univ : Finset Bool).card := by
    refine card_le_card_of_injOn (fun u => (p u).2) (fun _ _ => mem_coe.2 (mem_univ _))
      fun u hu v hv e => ?_
    refine hp (Prod.ext ?_ e)
    rw [(mem_filter.1 hu).2, (mem_filter.1 hv).2]
  simpa using h

lemma card_near_le {α : Type*} [Fintype α] (p : α → Place n) (hp : Function.Injective p)
    (x : V n) (S : Finset α) (h : ∀ u ∈ S, (Q n).Adj x (p u).1) : S.card ≤ 2 * n := by
  have h1 : S ⊆ (univ : Finset (Fin n)).biUnion fun j => univ.filter fun u => (p u).1 = fl j x := by
    intro u hu
    obtain ⟨j, hj⟩ := adj_iff_flip.1 (h u hu)
    exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun j _ => two_per p hp (fl j x)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

variable (D : LandmarkData a B k M o P Lk inn out lev R Ws)

include D

lemma geo (hn : 1 ≤ n) : Geo (secW Ws inn out) (fun x => (out x).1) (fun y => (inn y).1)
    ((n : ℝ) ^ (-a)) := by
  have row1 : ∀ x, ∑ y, secW Ws inn out x y ≤ 1 := fun x => by
    rw [row_eq D, D.row]; split_ifs <;> norm_num
  have col1 : ∀ y, ∑ x, secW Ws inn out x y ≤ 1 := fun y => by
    rw [col_eq D, D.col]; split_ifs <;> norm_num
  refine ⟨⟨fun _ _ => D.nonneg _, fun _ _ => D.max_le _, row1, col1,
    fun u v h => (key D h).2.2.2.2, fun x => ?_, fun x => ?_⟩, fun u => ?_, fun u => ?_⟩
  · have := two_per out D.pieces.out_inj x
    exact_mod_cast le_of_eq_of_le (by congr 1) this
  · have := two_per inn D.pieces.inn_inj x
    exact_mod_cast le_of_eq_of_le (by congr 1) this
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := card_near_le inn D.pieces.inn_inj (out u).1
      (univ.filter fun v => secW Ws inn out u v ≠ 0)
      (fun v hv => (key D (mem_filter.1 hv).2).2.2.2.2)
    exact_mod_cast this
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := card_near_le out D.pieces.out_inj (inn u).1
      (univ.filter fun v => secW Ws inn out v u ≠ 0)
      (fun v hv => (key D (mem_filter.1 hv).2).2.2.2.2.symm)
    exact_mod_cast this

/-- The spectral gap of a sector, in the form of the circuit theorem. -/
lemma sec_gap (s : Sec k o) (g : Rows o out lev R s → ℝ) (g' : Cols o inn lev R s → ℝ) :
    ∃ m : ℝ, (n : ℝ) ^ (-B) * (∑ u, (g u - m) ^ 2 + ∑ v, (g' v - m) ^ 2) ≤
      ∑ u, ∑ v, secW Ws inn out u.1 v.1 * (g u - g' v) ^ 2 := by
  set X := univ.filter fun p => InSector o inn out lev s.1.1 s.1.2 p with hX
  set Y := restrictTo Ws X with hY
  set pr : Rows o out lev R s → Place n := fun u => out u.1 with hpr
  set pc : Cols o inn lev R s → Place n := fun v => inn v.1 with hpc
  have pri : Function.Injective pr := fun a b h => Subtype.ext (D.pieces.out_inj h)
  have pci : Function.Injective pc := fun a b h => Subtype.ext (D.pieces.inn_inj h)
  have ne : ∀ u v, pr u ≠ pc v := fun u v h => D.pieces.inn_ne_out v.1 u.1 h.symm
  set f : Place n → ℝ := fun p => if h : ∃ u, pr u = p then g h.choose
    else if h : ∃ v, pc v = p then g' h.choose else 0 with hf
  have fr : ∀ u, f (pr u) = g u := by
    intro u
    have h : ∃ u', pr u' = pr u := ⟨u, rfl⟩
    simp only [hf, dif_pos h]
    rw [pri h.choose_spec]
  have fc : ∀ v, f (pc v) = g' v := by
    intro v
    have h : ¬ ∃ u, pr u = pc v := fun ⟨u, e⟩ => ne u v e
    have h' : ∃ v', pc v' = pc v := ⟨v, rfl⟩
    simp only [hf, dif_neg h, dif_pos h']
    rw [pci h'.choose_spec]
  have inX1 : ∀ u, pr u ∈ X := fun u => mem_filter.2 ⟨mem_univ _,
    Or.inl ⟨u.1, u.2.1, rfl, u.2.2.1⟩⟩
  have inX2 : ∀ v, pc v ∈ X := fun v => mem_filter.2 ⟨mem_univ _,
    Or.inr ⟨v.1, v.2.1, rfl, v.2.2.1⟩⟩
  have Yuv : ∀ u v, Y s(pr u, pc v) = secW Ws inn out u.1 v.1 := by
    intro u v
    rw [hY]
    unfold restrictTo
    rw [if_pos]
    · rfl
    intro p hp
    rcases Sym2.mem_iff.1 hp with rfl | rfl
    · exact inX1 u
    · exact inX2 v
  -- the support of `Y`
  have supp : ∀ e, Y e ≠ 0 → ∃ u v, e = s(pr u, pc v) := by
    intro e he
    have h1 : ∀ p ∈ e, p ∈ X := by
      by_contra h
      apply he
      rw [hY]; unfold restrictTo; rw [if_neg h]
    have h2 : Ws e ≠ 0 := by
      rw [hY] at he; unfold restrictTo at he; rwa [if_pos h1] at he
    induction e using Sym2.ind with
    | h p q =>
      obtain ⟨_, x, y, _, e'⟩ := D.supp p q h2
      have h3 : secW Ws inn out x y ≠ 0 := by unfold secW; rwa [← e']
      obtain ⟨ex, en, hl, ht, _⟩ := key D h3
      have mem1 := (mem_filter.1 (h1 (out x) (by rw [e']; exact Sym2.mem_mk_left _ _))).2
      have mem2 := (mem_filter.1 (h1 (inn y) (by rw [e']; exact Sym2.mem_mk_right _ _))).2
      have row : lev x = s.1.1 ∧ ptype o (out x) = s.1.2 := by
        rcases mem1 with ⟨x', hl', hp', ht'⟩ | ⟨y', _, hp', _⟩
        · have := D.pieces.out_inj hp'
          exact ⟨this ▸ hl', ht'⟩
        · exact absurd hp'.symm (D.pieces.inn_ne_out y' x)
      refine ⟨⟨x, row.1, row.2, ex⟩, ⟨y, by rw [hl, row.1], by rw [ht, row.2], en⟩, e'⟩
  have sumS : ∀ (φ : Sym2 (Place n) → ℝ), ∑ e, Y e * φ e =
      ∑ u, ∑ v, secW Ws inn out u.1 v.1 * φ s(pr u, pc v) := by
    intro φ
    have inj : Function.Injective fun p : Rows o out lev R s × Cols o inn lev R s =>
        s(pr p.1, pc p.2) := by
      intro a b h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (pri h1) (pci h2)
      · exact absurd h1 (ne _ _)
    rw [← Fintype.sum_prod_type']
    symm
    refine Eq.trans (sum_congr rfl fun p _ => by rw [← Yuv]) ?_
    rw [← sum_image (f := fun e => Y e * φ e) inj.injOn]
    refine sum_subset (subset_univ _) fun e _ he => ?_
    by_contra h
    have : Y e ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    obtain ⟨u, v, rfl⟩ := supp e this
    exact he (mem_image.2 ⟨(u, v), mem_univ _, rfl⟩)
  -- degrees
  have degr : ∀ u, wdeg Y (pr u) = 1 := by
    intro u
    rw [← sec_row D s u]
    unfold wdeg
    refine Eq.trans ?_ (sum_congr rfl fun v _ => Yuv u v)
    rw [← sum_image (f := fun q => Y s(pr u, q)) pci.injOn]
    symm
    refine sum_subset (subset_univ _) fun q _ hq => ?_
    by_contra h
    obtain ⟨u', v, e⟩ := supp _ h
    rcases Sym2.eq_iff.1 e with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hq (mem_image.2 ⟨v, mem_univ _, h2.symm⟩)
    · exact ne _ _ h1
  have degc : ∀ v, wdeg Y (pc v) = 1 := by
    intro v
    rw [← sec_col D s v]
    unfold wdeg
    have Yvu : ∀ u, Y s(pc v, pr u) = secW Ws inn out u.1 v.1 := fun u => by
      rw [Sym2.eq_swap]; exact Yuv u v
    refine Eq.trans ?_ (sum_congr rfl fun u _ => Yvu u)
    rw [← sum_image (f := fun q => Y s(pc v, q)) pri.injOn]
    symm
    refine sum_subset (subset_univ _) fun q _ hq => ?_
    by_contra h
    obtain ⟨u, v', e⟩ := supp _ h
    rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ne _ _ h1.symm
    · exact hq (mem_image.2 ⟨u, mem_univ _, h2.symm⟩)
  obtain ⟨m, hm⟩ := D.gap s.1.1 s.1.2 f
  refine ⟨m, ?_⟩
  change (n : ℝ) ^ (-B) * ∑ p, wdeg Y p * (f p - m) ^ 2 ≤ energy Y f at hm
  have en : energy Y f = ∑ u, ∑ v, secW Ws inn out u.1 v.1 * (g u - g' v) ^ 2 := by
    unfold energy
    rw [sumS (sqDiff f)]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    change _ * (f (pr u) - f (pc v)) ^ 2 = _
    rw [fr, fc]
  have var : ∑ u, (g u - m) ^ 2 + ∑ v, (g' v - m) ^ 2 ≤ ∑ p, wdeg Y p * (f p - m) ^ 2 := by
    have h1 : ∑ u, (g u - m) ^ 2 = ∑ p ∈ univ.image pr, wdeg Y p * (f p - m) ^ 2 := by
      rw [sum_image pri.injOn]
      exact sum_congr rfl fun u _ => by rw [degr, fr, one_mul]
    have h2 : ∑ v, (g' v - m) ^ 2 = ∑ p ∈ univ.image pc, wdeg Y p * (f p - m) ^ 2 := by
      rw [sum_image pci.injOn]
      exact sum_congr rfl fun v _ => by rw [degc, fc, one_mul]
    have dis : Disjoint (univ.image pr) (univ.image pc) := by
      rw [Finset.disjoint_left]
      intro p h h'
      obtain ⟨u, _, rfl⟩ := mem_image.1 h
      obtain ⟨v, _, e⟩ := mem_image.1 h'
      exact ne _ _ e.symm
    rw [h1, h2, ← sum_union dis]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => ?_
    refine mul_nonneg (sum_nonneg fun q _ => ?_) (sq_nonneg _)
    rw [hY]; unfold restrictTo; split_ifs
    · exact D.nonneg _
    · exact le_rfl
  rw [← en]
  exact le_trans (mul_le_mul_of_nonneg_left var (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hm

/-- **The frame.** `E` is the value of `ε_n` of the circuit theorem, made nonnegative. -/
lemma frame_exists (hn : 1 ≤ n) {C₁ C₂ c ε : ℝ} (C20 : 0 ≤ C₂) {L Smax : ℕ}
    (out_ : ∀ s : Sec k o, Nonempty (CircOut
      (fun (u : Rows o out lev R s) (v : Cols o inn lev R s) => secW Ws inn out u.1 v.1)
      L Smax C₁ C₂ c ε n)) :
    ∃ F : Frame ι (Circ o out lev R) n k, F.P = secW Ws inn out ∧ F.ex = ExitSet R ∧
      F.en = EntrySet R ∧ F.C₂ = C₂ ∧ F.L = L ∧ F.N = ⌊(n : ℝ) ^ C₁⌋₊ ∧
      F.Om = Omega inn out R Ws ∧
      ∀ w ∈ F.Om, ∀ S : Finset ι, S.card ≤ Smax → ∃ Ex : Finset ι,
        (Ex.card : ℝ) ≤ max ε 0 * S.card ∧
        (∀ u, ¬ F.ex u → u ∉ Ex → ∀ v, v ∉ Ex → c * F.P u (w v) ≤
          ∑ e ∈ univ.filter (fun e => u ∈ F.rows e ∧ F.sg e u = v ∧
            ∀ y ∈ F.rows e, y ∈ S → y = u ∨ y = v), F.K w e) ∧
        ∀ u, ¬ F.ex u → u ∉ Ex → ∑ v ∈ S ∪ Ex, F.P u (w v) ≤ 1 / 2 := by
  have O : ∀ s, CircOut
      (fun (u : Rows o out lev R s) (v : Cols o inn lev R s) => secW Ws inn out u.1 v.1)
      L Smax C₁ C₂ c ε n := fun s => (out_ s).some
  set Om := Omega inn out R Ws with hOm
  set N := ⌊(n : ℝ) ^ C₁⌋₊ with hN
  have leN : ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ C₁ → m ≤ N := fun m h => Nat.le_floor h
  -- membership of a row in a sector
  set In : Sec k o → ι → Prop := fun s x => lev x = s.1.1 ∧ ptype o (out x) = s.1.2 ∧
    ¬ ExitSet R x with hIn
  have uniq : ∀ s s' x, In s x → In s' x → s = s' := by
    intro s s' x h h'
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← h.1, ← h'.1]
    · rw [← h.2.1, ← h'.2.1]
  set sg : Circ o out lev R → Equiv.Perm ι := fun c => Equiv.Perm.ofSubtype c.2.σ with hsg
  set rows : Circ o out lev R → Finset ι := fun c =>
    c.2.rows.map (Function.Embedding.subtype _) with hrows
  set U : Circ o out lev R → Finset ι := fun c =>
    ((O c.1).Us c.2).map (Function.Embedding.subtype _) with hU
  set mt : ∀ w, w ∈ Om → ∀ s, Rows o out lev R s ≃ Cols o inn lev R s :=
    fun w hw s => mat D hw s with hmt
  set K : Equiv.Perm ι → Circ o out lev R → ℝ := fun w c =>
    if h : w ∈ Om then (O c.1).K (mt w h c.1) c.2 else 0 with hK
  set mu : Equiv.Perm ι → ℝ := fun w => if h : w ∈ Om then ∏ s, (O s).mu (mt w h s) else 1 with hmu
  have memrows : ∀ c x, x ∈ rows c ↔ ∃ h : In c.1 x, (⟨x, h⟩ : Rows o out lev R c.1) ∈ c.2.rows := by
    intro c x
    simp only [hrows, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩
    · rintro ⟨h, hm⟩; exact ⟨_, hm, rfl⟩
  have memU : ∀ c x, x ∈ U c ↔ ∃ h : In c.1 x,
      (⟨x, h⟩ : Rows o out lev R c.1) ∈ (O c.1).Us c.2 := by
    intro c x
    simp only [hU, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩
    · rintro ⟨h, hm⟩; exact ⟨_, hm, rfl⟩
  have sgin : ∀ (c : Circ o out lev R) (x : ι) (h : In c.1 x), sg c x = (c.2.σ ⟨x, h⟩).1 :=
    fun c x h => Equiv.Perm.ofSubtype_apply_of_mem c.2.σ h
  have sgno : ∀ (c : Circ o out lev R) (x : ι), ¬ In c.1 x → sg c x = x :=
    fun c x h => Equiv.Perm.ofSubtype_apply_of_not_mem c.2.σ h
  have supp : ∀ w (hw : w ∈ Om) s (u : Rows o out lev R s),
      secW Ws inn out u.1 (mt w hw s u).1 ≠ 0 := fun w hw s u => mat_supp D hw s u
  -- action on the matchings
  have mem_act : ∀ w, ∀ c, K w c ≠ 0 → w ∈ Om → w * sg c ∈ Om := by
    intro w c hk hw
    simp only [hK, dif_pos hw] at hk
    rw [hOm, mem_Omega]
    have hw' := mem_Omega.1 hw
    refine ⟨fun x y hxy => ?_, fun x hx => ?_⟩
    · rw [Equiv.Perm.mul_apply, sgno c x fun h => h.2.2 ⟨y, hxy⟩]
      exact hw'.1 x y hxy
    · rw [Equiv.Perm.mul_apply]
      by_cases h : In c.1 x
      · rw [sgin c x h]
        by_cases hm : (⟨x, h⟩ : Rows o out lev R c.1) ∈ c.2.rows
        · exact (O c.1).nz _ _ hk _ hm
        · rw [circuit_fix c.2 hm]; exact hw'.2 x hx
      · rw [sgno c x h]; exact hw'.2 x hx
  have mat_same : ∀ w (hw : w ∈ Om) (c : Circ o out lev R) (hw' : w * sg c ∈ Om),
      mt (w * sg c) hw' c.1 = c.2.act (mt w hw c.1) := by
    intro w hw c hw'
    refine Equiv.ext fun u => Subtype.ext ?_
    change w (sg c u.1) = w (c.2.σ u).1
    rw [sgin c u.1 u.2]
  have mat_other : ∀ w (hw : w ∈ Om) (c : Circ o out lev R) (hw' : w * sg c ∈ Om) (s),
      s ≠ c.1 → mt (w * sg c) hw' s = mt w hw s := by
    intro w hw c hw' s hs
    refine Equiv.ext fun u => Subtype.ext ?_
    change w (sg c u.1) = w u.1
    rw [sgno c u.1 fun h => hs (uniq _ _ _ u.2 h)]
  have inner : ∀ (s : Sec k o) (x : ι) (h : In s x) (f : Circ o out lev R → ℝ)
      (Q : Circ o out lev R → Prop) [DecidablePred Q] [DecidablePred fun e => Q ⟨s, e⟩],
      (∀ c, Q c → x ∈ rows c) →
      ∑ c ∈ univ.filter Q, f c = ∑ e ∈ univ.filter (fun e => Q ⟨s, e⟩), f ⟨s, e⟩ := by
    intro s x h f Q _ _ hQ
    refine (sum_bij (fun e _ => (⟨s, e⟩ : Circ o out lev R)) (fun e he => ?_) (fun a _ b _ e => ?_)
      (fun c hc => ?_) fun _ _ => rfl).symm
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩
    · exact eq_of_heq (Sigma.mk.inj e).2
    · have hq := (mem_filter.1 hc).2
      obtain ⟨hI, _⟩ := (memrows c x).1 (hQ c hq)
      obtain ⟨s', e⟩ := c
      obtain rfl := uniq _ _ _ hI h
      exact ⟨e, mem_filter.2 ⟨mem_univ _, hq⟩, rfl⟩
  have free_in : ∀ x, ¬ ExitSet R x → ∃ s : Sec k o, In s x := fun x hx => sec_of D hx
  have revs : ∀ c : Circ o out lev R, sg ⟨c.1, c.2.rev⟩ = (sg c)⁻¹ := by
    intro c
    change Equiv.Perm.ofSubtype c.2.σ⁻¹ = (Equiv.Perm.ofSubtype c.2.σ)⁻¹
    exact map_inv _ _
  let F : Frame ι (Circ o out lev R) n k :=
    { P := secW Ws inn out
      ex := ExitSet R
      en := EntrySet R
      lev := lev
      Om := Om
      mu := mu
      K := K
      sg := sg
      rows := rows
      rev := fun c => ⟨c.1, c.2.rev⟩
      U := U
      lvl := fun c => c.1.1.1
      L := L
      N := N
      C₂ := C₂
      C₂0 := C20
      P0 := fun _ _ => D.nonneg _
      Pex := fun _ _ h => ⟨(key D h).1, (key D h).2.1⟩
      row := fun x => by
        rw [row_eq D, D.row]
        by_cases h : ExitSet R x
        · exact Or.inr ⟨h, if_pos h⟩
        · exact Or.inl (if_neg h)
      row1 := fun x h => by rw [row_eq D, D.row, if_neg h]
      col := fun y => by rw [col_eq D, D.col]; split_ifs <;> norm_num
      col1 := fun y h => by rw [col_eq D, D.col, if_neg h]
      levw := fun w hw x => levw D hw x
      exen := fun w hw x => exen D hw x
      mu_pos := fun w hw => by
        simp only [hmu, dif_pos hw]
        exact prod_pos fun s _ => (O s).mu0 _
      K0 := fun w c => by
        simp only [hK]; split_ifs
        · exact (O c.1).K0 _ _
        · exact le_rfl
      sg_out := fun c x h => by
        by_cases hI : In c.1 x
        · rw [sgin c x hI, circuit_fix c.2 fun hm => h ((memrows c x).2 ⟨hI, hm⟩)]
        · exact sgno c x hI
      sg_in := fun c x h => by
        obtain ⟨hI, hm⟩ := (memrows c x).1 h
        rw [sgin c x hI]
        exact (memrows c _).2 ⟨(c.2.σ ⟨x, hI⟩).2, circuit_mem c.2 hm⟩
      rows_lev := fun c x h => ((memrows c x).1 h).1.1
      rows_free := fun c x h => ((memrows c x).1 h).1.2.2
      U_lev := fun c x h => ((memU c x).1 h).1.1
      K_adm := fun w c h => by
        simp only [hK] at h
        split_ifs at h with hw
        · simpa [hrows] using (O c.1).adm _ _ h
        · exact absurd rfl h
      rows_U := fun c h => by
        refine map_subset_map.2 ((O c.1).rowsU c.2 ?_)
        simpa [hrows] using h
      mem_act := fun w hw c h => mem_act w c h hw
      sg_rev := revs
      rows_rev := fun c => rfl
      lvl_rev := fun c => rfl
      U_rev := fun c => by simp only [hU, (O c.1).Urev]
      rev_rev := fun c => by
        obtain ⟨s, e⟩ := c
        refine Sigma.ext rfl (heq_of_eq ?_)
        obtain ⟨σ, r, v⟩ := e
        change Circuit.rev (Circuit.rev ⟨σ, r, v⟩) = ⟨σ, r, v⟩
        simp [Circuit.rev]
      balance := fun w hw c => by
        have hb := (O c.1).bal (mt w hw c.1) c.2 (supp w hw c.1)
        have e1 : K w c = (O c.1).K (mt w hw c.1) c.2 := by simp only [hK, dif_pos hw]
        by_cases hw' : w * sg c ∈ Om
        swap
        · have h0 : K w c = 0 := by
            by_contra h
            exact hw' (mem_act w c h hw)
          have h1 : K (w * sg c) ⟨c.1, c.2.rev⟩ = 0 := by simp only [hK, dif_neg hw']
          rw [h0, h1, mul_zero, mul_zero]
        have e2 : K (w * sg c) ⟨c.1, c.2.rev⟩ = (O c.1).K (c.2.act (mt w hw c.1)) c.2.rev := by
          simp only [hK, dif_pos hw']
          rw [mat_same w hw c hw']
        have m1 : mu w = (O c.1).mu (mt w hw c.1) *
            ∏ s ∈ univ.erase c.1, (O s).mu (mt w hw s) := by
          simp only [hmu, dif_pos hw]
          exact (mul_prod_erase univ (fun s => (O s).mu (mt w hw s)) (mem_univ c.1)).symm
        have m2 : mu (w * sg c) = (O c.1).mu (c.2.act (mt w hw c.1)) *
            ∏ s ∈ univ.erase c.1, (O s).mu (mt w hw s) := by
          simp only [hmu, dif_pos hw']
          rw [← mul_prod_erase univ (fun s => (O s).mu (mt (w * sg c) hw' s)) (mem_univ c.1),
            mat_same w hw c hw']
          congr 1
          exact prod_congr rfl fun s hs => by rw [mat_other w hw c hw' s (ne_of_mem_erase hs)]
        rw [e1, e2, m1, m2, mul_right_comm, hb]
        ring
      U_card := fun c => by
        simp only [hU, card_map]
        exact leN _ ((O c.1).Ucard _)
      K_loc := fun w hw w' hw' c h => by
        simp only [hK, dif_pos hw, dif_pos hw']
        refine (O c.1).loc _ _ _ (supp w hw c.1) (supp w' hw' c.1) fun u hu => ?_
        refine Subtype.ext ?_
        exact h u.1 ((memU c u.1).2 ⟨u.2, hu⟩)
      near := fun x => univ.biUnion fun s : Sec k o =>
        if h : In s x then ((O s).near ⟨x, h⟩).map (Function.Embedding.subtype _) else ∅
      near_card := fun x => by
        by_cases hx : ∃ s : Sec k o, In s x
        swap
        · rw [show (univ.biUnion fun s : Sec k o => if h : In s x then
              ((O s).near ⟨x, h⟩).map (Function.Embedding.subtype _) else ∅) = ∅ from ?_]
          · exact Nat.zero_le _
          refine eq_empty_of_forall_notMem fun y hy => ?_
          obtain ⟨s, _, h⟩ := mem_biUnion.1 hy
          rw [dif_neg fun h => hx ⟨s, h⟩] at h
          exact notMem_empty _ h
        obtain ⟨s, hs⟩ := hx
        refine le_trans (card_le_card (t := ((O s).near ⟨x, hs⟩).map
          (Function.Embedding.subtype _)) fun y hy => ?_) ?_
        · obtain ⟨s', _, h⟩ := mem_biUnion.1 hy
          by_cases h' : In s' x
          · obtain rfl := uniq _ _ _ h' hs
            rwa [dif_pos h'] at h
          · rw [dif_neg h'] at h
            exact absurd h (notMem_empty _)
        · rw [card_map]
          exact leN _ ((O s).nearc _)
      near_spec := fun x c h => by
        obtain ⟨hI, hm⟩ := (memU c x).1 h
        obtain ⟨u, hu, hr⟩ := (O c.1).nears _ _ hm
        refine ⟨u.1, mem_biUnion.2 ⟨c.1, mem_univ _, ?_⟩, (memrows c u.1).2 ⟨u.2, hr⟩⟩
        rw [dif_pos hI]
        exact Finset.mem_map.2 ⟨u, hu, rfl⟩
      sum_le := fun w hw x => by
        by_cases hx : ExitSet R x
        · refine le_trans (le_of_eq (sum_eq_zero fun c hc => ?_)) C20
          exact absurd hx (((memrows c x).1 (mem_filter.1 hc).2).1.2.2)
        obtain ⟨s, hs⟩ := free_in x hx
        rw [inner s x hs (K w) (fun c => x ∈ rows c) fun c h => h]
        refine le_of_eq_of_le (sum_congr ?_ fun e _ => ?_)
          ((O s).sum_le (mt w hw s) (supp w hw s) ⟨x, hs⟩)
        · ext e
          simp only [mem_filter, mem_univ, true_and, memrows]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩
        · simp only [hK, dif_pos hw]
      step_le := fun w hw x v => by
        have nn : 0 ≤ C₂ * secW Ws inn out x (w v) := mul_nonneg C20 (D.nonneg _)
        by_cases hx : ExitSet R x
        · refine le_trans (le_of_eq (sum_eq_zero fun c hc => ?_)) nn
          exact absurd hx (((memrows c x).1 (mem_filter.1 hc).2.1).1.2.2)
        obtain ⟨s, hs⟩ := free_in x hx
        by_cases hv : In s v
        swap
        · refine le_trans (le_of_eq (sum_eq_zero fun c hc => ?_)) nn
          obtain ⟨h1, h2⟩ := (mem_filter.1 hc).2
          obtain ⟨hI, _⟩ := (memrows c x).1 h1
          rw [sgin c x hI] at h2
          have : In c.1 v := h2 ▸ (c.2.σ ⟨x, hI⟩).2
          obtain rfl := uniq _ _ _ hI hs
          exact absurd this hv
        rw [inner s x hs (K w) (fun c => x ∈ rows c ∧ sg c x = v) fun c h => h.1]
        refine le_of_eq_of_le (sum_congr ?_ fun e _ => ?_)
          ((O s).step_le (mt w hw s) (supp w hw s) ⟨x, hs⟩ ⟨v, hv⟩)
        · ext e
          simp only [mem_filter, mem_univ, true_and, memrows, sgin ⟨s, e⟩ x hs]
          constructor
          · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, Subtype.ext h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨hs, h1⟩, congrArg Subtype.val h2⟩
        · simp only [hK, dif_pos hw] }
  refine ⟨F, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun w hw S hS => ?_⟩
  change w ∈ Om at hw
  -- the exceptional rows, sector by sector
  set Ss : ∀ s : Sec k o, Finset (Rows o out lev R s) := fun s =>
    S.subtype (fun x => lev x = s.1.1 ∧ ptype o (out x) = s.1.2 ∧ ¬ ExitSet R x) with hSs
  have Sc : ∀ s, (Ss s).card ≤ Smax := fun s => by
    refine le_trans ?_ hS
    rw [hSs]
    simp only [card_subtype]
    exact card_filter_le _ _
  have av := fun s => (O s).avail (mt w hw s) (supp w hw s) (Ss s) (Sc s)
  choose Ex e1 e2 e3 using av
  set E : Finset ι := univ.biUnion fun s => (Ex s).map (Function.Embedding.subtype _) with hE
  have memE : ∀ s (u : Rows o out lev R s), u.1 ∈ E ↔ u ∈ Ex s := by
    intro s u
    rw [hE, mem_biUnion]
    constructor
    · rintro ⟨s', _, h⟩
      obtain ⟨v, hv, e⟩ := Finset.mem_map.1 h
      change v.1 = u.1 at e
      have hs : s' = s := uniq _ _ _ (e ▸ v.2) u.2
      subst hs
      rwa [show v = u from Subtype.ext e] at hv
    · intro h
      exact ⟨s, mem_univ _, Finset.mem_map.2 ⟨u, h, rfl⟩⟩
  have Ssum : ∑ s, (Ss s).card ≤ S.card := by
    have h1 : ∀ s, (Ss s).card = (S.filter fun x => In s x).card := fun s => by
      rw [hSs]
      simp only [card_subtype]
      congr 1
    simp only [h1]
    simp only [card_filter]
    rw [sum_comm, card_eq_sum_ones]
    refine sum_le_sum fun x _ => ?_
    rw [← card_filter]
    refine card_le_one.2 fun s hs s' hs' => ?_
    exact uniq _ _ x (mem_filter.1 hs).2 (mem_filter.1 hs').2
  refine ⟨E, ?_, fun x hx hxE v hvE => ?_, fun x hx hxE => ?_⟩
  · have h1 : (E.card : ℝ) ≤ ∑ s, ((Ex s).card : ℝ) := by
      have : E.card ≤ ∑ s, (Ex s).card := by
        refine card_biUnion_le.trans (sum_le_sum fun s _ => ?_)
        rw [card_map]
      exact_mod_cast this
    refine h1.trans ?_
    have h2 : ∀ s, ((Ex s).card : ℝ) ≤ max ε 0 * (Ss s).card := fun s =>
      (e1 s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    refine (sum_le_sum fun s _ => h2 s).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Ssum) (le_max_right _ _)
  · change ¬ ExitSet R x at hx
    change c * secW Ws inn out x (w v) ≤ ∑ e ∈ univ.filter (fun e => x ∈ rows e ∧ sg e x = v ∧
      ∀ y ∈ rows e, y ∈ S → y = x ∨ y = v), K w e
    obtain ⟨s, hs⟩ := free_in x hx
    have nn : 0 ≤ ∑ e ∈ univ.filter (fun e => x ∈ rows e ∧ sg e x = v ∧
        ∀ y ∈ rows e, y ∈ S → y = x ∨ y = v), K w e := sum_nonneg fun e _ => by
      simp only [hK, dif_pos hw]; exact (O e.1).K0 _ _
    by_cases hz : secW Ws inn out x (w v) = 0
    · rw [hz, mul_zero]; exact nn
    have hv : In s v := by
      obtain ⟨_, _, hl, ht, _⟩ := key D hz
      have col : lev (w v) = s.1.1 + 1 ∧ ptype o (inn (w v)) = (s.1.2.1, !s.1.2.2) ∧
          ¬ EntrySet R (w v) :=
        ⟨by rw [hl, hs.1], by rw [ht, hs.2.1], (key D hz).2.1⟩
      have := rowmem D hw s ⟨w v, col⟩
      rwa [show w.symm (w v) = v from w.symm_apply_apply v] at this
    have xE : (⟨x, hs⟩ : Rows o out lev R s) ∉ Ex s := fun h => hxE ((memE s ⟨x, hs⟩).2 h)
    have vE : (⟨v, hv⟩ : Rows o out lev R s) ∉ Ex s := fun h => hvE ((memE s ⟨v, hv⟩).2 h)
    refine le_trans (e2 s ⟨x, hs⟩ xE ⟨v, hv⟩ vE) ?_
    rw [inner s x hs (K w) (fun e => x ∈ rows e ∧ sg e x = v ∧
      ∀ y ∈ rows e, y ∈ S → y = x ∨ y = v) fun c h => h.1]
    refine le_of_eq (sum_congr ?_ fun e _ => ?_).symm
    swap
    · simp only [hK, dif_pos hw]
    ext e
    simp only [mem_filter, mem_univ, true_and]
    rw [memrows, sgin ⟨s, e⟩ x hs]
    constructor
    · rintro ⟨⟨_, h1⟩, h2, h3⟩
      refine ⟨h1, Subtype.ext h2, fun y hy hyS => ?_⟩
      have := h3 y.1 ((memrows ⟨s, e⟩ y.1).2 ⟨y.2, hy⟩) (mem_subtype.1 hyS)
      exact this.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨hs, h1⟩, congrArg Subtype.val h2, fun y hy hyS => ?_⟩
      obtain ⟨hy', hm⟩ := (memrows ⟨s, e⟩ y).1 hy
      have := h3 ⟨y, hy'⟩ hm (mem_subtype.2 hyS)
      exact this.imp (fun h => congrArg Subtype.val h) fun h => congrArg Subtype.val h
  · change ¬ ExitSet R x at hx
    change ∑ v ∈ S ∪ E, secW Ws inn out x (w v) ≤ 1 / 2
    obtain ⟨s, hs⟩ := free_in x hx
    have xE : (⟨x, hs⟩ : Rows o out lev R s) ∉ Ex s := fun h => hxE ((memE s ⟨x, hs⟩).2 h)
    refine le_trans (le_of_eq ?_) (e3 s ⟨x, hs⟩ xE)
    change _ = ∑ v ∈ Ss s ∪ Ex s, secW Ws inn out x (w v.1)
    have h1 : ∑ v ∈ S ∪ E, secW Ws inn out x (w v) =
        ∑ v ∈ (S ∪ E).filter (fun v => In s v), secW Ws inn out x (w v) := by
      symm
      refine sum_filter_of_ne fun v _ h => ?_
      obtain ⟨_, en, hl, ht, _⟩ := key D h
      have col : lev (w v) = s.1.1 + 1 ∧ ptype o (inn (w v)) = (s.1.2.1, !s.1.2.2) ∧
          ¬ EntrySet R (w v) := ⟨by rw [hl, hs.1], by rw [ht, hs.2.1], en⟩
      have := rowmem D hw s ⟨w v, col⟩
      rwa [show w.symm (w v) = v from w.symm_apply_apply v] at this
    rw [h1]
    refine (sum_bij (fun (v : Rows o out lev R s) _ => v.1) (fun v hv => ?_)
      (fun a _ b _ e => Subtype.ext e) (fun v hv => ?_) fun _ _ => rfl).symm
    · refine mem_filter.2 ⟨?_, v.2⟩
      rcases mem_union.1 hv with h | h
      · exact mem_union_left _ (mem_subtype.1 h)
      · exact mem_union_right _ ((memE s v).2 h)
    · obtain ⟨h, hv'⟩ := mem_filter.1 hv
      refine ⟨⟨v, hv'⟩, mem_union.2 ?_, rfl⟩
      rcases mem_union.1 h with h | h
      · exact Or.inl (mem_subtype.2 h)
      · exact Or.inr ((memE s ⟨v, hv'⟩).1 h)

end

end Combined.Landmarks
