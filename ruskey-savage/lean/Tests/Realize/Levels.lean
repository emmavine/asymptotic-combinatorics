module

public import Tests.Realize.QuadraticLabel
public import Tests.Realize.Common

@[expose] public section

/-!
# A concrete realization of `LevelData` (conclusion of the levels theorem)

`exists_levelData`: there are a dimension `n`, a perfect matching `M` of `Q_n`, exponents `a, B, C` and a
system of `k = 4` levels, in one region and with `P = M`, that satisfies every field of `LevelData`,
including the prescribed squares (iii).

The matching flips one coordinate of the special row `xs`; which one depends on the vertex. The role
(entry or exit) and the level of a vertex are read on its label `lam v ∈ 𝔽₂³`; the four levels form a Gray
code, so that the step from an exit of level `i` to an entry of level `i + 1` adds a fixed `δ`. All the
weights are equal.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Realize

open Finset SimpleGraph RuskeySavage Combined

/-! ## Roles and levels, read on the label -/

/-- `true` for exits. -/
def ioF (f : F) : Bool := decide (f.1 = 0)

/-- Level: a Gray code of `ZMod 4`. -/
def lvF (f : F) : ZMod 4 := if f.2.1 = 0 then (if f.2.2 = 0 then 0 else 1) else
  if f.2.2 = 0 then 3 else 2

/-- The label of the role `(b, i)`. -/
def code (b : Bool) (i : ZMod 4) : F :=
  (if b then 0 else 1, if i = 0 ∨ i = 1 then 0 else 1, if i = 0 ∨ i = 3 then 0 else 1)

/-- The label of a vertex reached by the link of the walk: exit `i` to entry `i + 1`, and back. -/
def opp (f : F) : F := if ioF f then code false (lvF f + 1) else code true (lvF f - 1)

/-- The step added by such a link. -/
def sd (f : F) : F := f + opp f

/-- The step added by the matching. -/
def mu : F := (1, 0, 0)

lemma code_spec : ∀ (b : Bool) (i : ZMod 4), ioF (code b i) = b ∧ lvF (code b i) = i := by decide
lemma code_of : ∀ f : F, code (ioF f) (lvF f) = f := by decide
lemma add_sd : ∀ f : F, f + sd f = opp f := by decide
lemma sd_opp : ∀ f : F, sd (f + sd f) = sd f := by decide
lemma io_opp : ∀ f : F, ioF (f + sd f) = !ioF f := by decide
lemma io_mu : ∀ f : F, ioF (f + mu) = !ioF f := by decide
lemma lv_mu : ∀ f : F, lvF (f + mu) = lvF f := by decide
lemma mu_ne_sd : ∀ f : F, sd f ≠ mu := by decide
lemma sd_code_out : ∀ i : ZMod 4, sd (code true i) = code true i + code false (i + 1) := by decide
lemma sd_code_in : ∀ i : ZMod 4, sd (code false (i + 1)) = code true i + code false (i + 1) := by decide
lemma lv_step : ∀ f : F, ioF f = true → lvF (f + sd f) = lvF f + 1 := by decide

section Design

variable {n : ℕ} (ix : J ≃ Fin n)

/-- The special row of the matching. -/
def xs : RowX := ⟨fun r => r.1, fun g => ⟨(g, 0), rfl⟩⟩

/-- The partner of a vertex. -/
def mate (v : V n) : V n := fX ix (mu + RX ix v xs) xs v

lemma lam_mate (v : V n) : lam ix (mate ix v) = lam ix v + mu := by
  unfold mate; rw [lam_fX, add_assoc, F_self, add_zero]

lemma mate_mate (v : V n) : mate ix (mate ix v) = v := by
  unfold mate; rw [RX_fX]; exact fl_fl _ _

lemma even_mate (v : V n) : IsEvenV (mate ix v) ↔ ¬ IsEvenV v := by
  unfold mate; exact CubeParity.even_flip _ v

/-- The matching. -/
noncomputable def MM : Finset (Sym2 (V n)) := by
  classical exact univ.image fun v => s(v, mate ix v)

lemma mem_MM {u v : V n} : s(u, v) ∈ MM ix ↔ v = mate ix u := by
  classical
  unfold MM
  rw [mem_image]
  constructor
  · rintro ⟨w, -, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (mate_mate ix _).symm
  · rintro rfl; exact ⟨u, mem_univ _, rfl⟩

lemma perfect_MM : IsPerfectMatchingOf (Q n) (MM ix) := by
  classical
  have hdeg : ∀ v, deg (MM ix) v = 1 := by
    intro v
    unfold deg
    rw [card_eq_one]
    refine ⟨s(v, mate ix v), ?_⟩
    ext e
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
      rw [(mem_MM ix).1 he]
    · rintro rfl
      exact ⟨(mem_MM ix).2 rfl, Sym2.mem_mk_left _ _⟩
  refine ⟨⟨fun e he => ?_, fun v => (hdeg v).le⟩, hdeg⟩
  induction e using Sym2.ind with
  | h u v =>
    rw [(mem_MM ix).1 he]
    exact edge_flip_mem _ u

/-- Flips outside the special row are free edges. -/
lemma free_of_ne {u : V n} {j : Fin n} (h : ∀ a, j ≠ ix (Sum.inl (a, xs))) :
    s(u, fl j u) ∈ freeE (MM ix) := by
  refine mem_freeE.2 ⟨edge_flip_mem j u, fun hm => ?_⟩
  have := (mem_MM ix).1 hm
  exact h _ (flip_inj_left (v := u) this)

/-- Flips that do not add `mu` are free edges. -/
lemma free_of_lam {u : V n} {j : Fin n} {g : F} (h : lam ix (fl j u) = lam ix u + g) (hg : g ≠ mu) :
    s(u, fl j u) ∈ freeE (MM ix) := by
  refine mem_freeE.2 ⟨edge_flip_mem j u, fun hm => hg ?_⟩
  rw [(mem_MM ix).1 hm, lam_mate] at h
  exact (add_left_cancel h).symm

/-! ## Each derivative occurs once per row -/

/-- The coordinate of the row `r` that adds `g` at `u`. -/
def coord (g : F) (u : V n) : RowX ⊕ RowY → Fin n
  | Sum.inl x => ix (Sum.inl (g + RX ix u x, x))
  | Sum.inr y => ix (Sum.inr (g + RY ix u y, y))

lemma lam_coord (g : F) (u : V n) (r : RowX ⊕ RowY) :
    lam ix (fl (coord ix g u r) u) = lam ix u + g := by
  cases r with
  | inl x => rw [show fl (coord ix g u (Sum.inl x)) u = fX ix (g + RX ix u x) x u from rfl, lam_fX,
      add_assoc, F_self, add_zero]
  | inr y => rw [show fl (coord ix g u (Sum.inr y)) u = fY ix (g + RY ix u y) y u from rfl, lam_fY,
      add_assoc, F_self, add_zero]

lemma coord_inj (g : F) (u : V n) : Function.Injective (coord ix g u) := by
  rintro (x | y) (x' | y') h <;> simp only [coord, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq,
    Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rw [h.2]
  · rw [h.2]

lemma coord_surj {g : F} {u : V n} {j : Fin n} (h : lam ix (fl j u) = lam ix u + g) :
    ∃ r, coord ix g u r = j := by
  obtain ⟨⟨a, x⟩ | ⟨a, y⟩, rfl⟩ := ix.surjective j
  · refine ⟨Sum.inl x, ?_⟩
    have h1 := (lam_fX ix a x u).symm.trans h
    have h2 : a + RX ix u x = g := add_left_cancel h1
    simp only [coord, ← h2, add_assoc, F_self, add_zero]
  · refine ⟨Sum.inr y, ?_⟩
    have h1 := (lam_fY ix a y u).symm.trans h
    have h2 : a + RY ix u y = g := add_left_cancel h1
    simp only [coord, ← h2, add_assoc, F_self, add_zero]

noncomputable instance : Fintype RowX := Fintype.ofFinite _

/-- Number of rows. -/
noncomputable def NR : ℕ := Fintype.card (RowX ⊕ RowY)

lemma two_le_NR : 2 ≤ NR := by
  unfold NR
  rw [Fintype.card_sum]
  have h1 : 0 < Fintype.card RowX := Fintype.card_pos_iff.2 ⟨xs⟩
  have h2 : 0 < Fintype.card RowY := Fintype.card_pos_iff.2 ⟨(0, 0)⟩
  omega

lemma card_coord (g : F) (u : V n) :
    (univ.filter fun j : Fin n => lam ix (fl j u) = lam ix u + g).card = NR := by
  classical
  unfold NR
  rw [← card_univ, ← card_image_of_injective univ (coord_inj ix g u)]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_image]
  exact ⟨coord_surj ix, fun ⟨r, hr⟩ => hr ▸ lam_coord ix g u r⟩

/-! ## The links of the walk -/

/-- Links of the walk: exit `i` to entry `i + 1`. -/
def Good (u v : V n) : Prop := ∃ j, v = fl j u ∧ lam ix v = lam ix u + sd (lam ix u)

lemma Good.symm {u v : V n} (h : Good ix u v) : Good ix v u := by
  obtain ⟨j, rfl, h⟩ := h
  refine ⟨j, (fl_fl j u).symm, ?_⟩
  rw [h, sd_opp, add_assoc, F_self, add_zero]

lemma Good.free {u v : V n} (h : Good ix u v) : s(u, v) ∈ freeE (MM ix) := by
  obtain ⟨j, rfl, h⟩ := h
  exact free_of_lam ix h (mu_ne_sd _)

open Classical in
/-- Equal weights on the links of the walk. -/
noncomputable def WW (e : Sym2 (Place n)) : ℝ :=
  if ∃ u v, e = s((u, false), (v, false)) ∧ Good ix u v then (NR : ℝ)⁻¹ else 0

lemma WW_mk (p q : Place n) [Decidable (p.2 = false ∧ q.2 = false ∧ Good ix p.1 q.1)] :
    WW ix s(p, q) = if p.2 = false ∧ q.2 = false ∧ Good ix p.1 q.1 then (NR : ℝ)⁻¹ else 0 := by
  classical
  unfold WW
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨u, v, h, hg⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, hg⟩
    · exact ⟨rfl, rfl, hg.symm⟩
  · obtain ⟨u, a⟩ := p
    obtain ⟨v, b⟩ := q
    rintro ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h1 h2
    exact ⟨u, v, rfl, h3⟩

lemma WW_ne {p q : Place n} : WW ix s(p, q) ≠ 0 ↔ p.2 = false ∧ q.2 = false ∧ Good ix p.1 q.1 := by
  classical
  have : (NR : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by have := two_le_NR; positivity)
  rw [WW_mk]; split_ifs with h <;> simp [h, this]

lemma WW_deg (u : V n) : wdeg (WW ix) (u, false) = 1 := by
  classical
  unfold wdeg
  have h1 : ∀ q : Place n, WW ix s((u, false), q) =
      if q.2 = false ∧ Good ix u q.1 then (NR : ℝ)⁻¹ else 0 := fun q => by
    rw [WW_mk]; exact if_congr (by simp) rfl rfl
  rw [sum_congr rfl fun q _ => h1 q, ← sum_filter, sum_const, nsmul_eq_mul]
  have h2 : (univ.filter fun q : Place n => q.2 = false ∧ Good ix u q.1).card = NR := by
    rw [← card_coord ix (sd (lam ix u)) u]
    symm
    refine card_bij (fun j _ => (fl j u, false)) (fun j hj => ?_) (fun j _ j' _ h => ?_)
      (fun q hq => ?_)
    · exact mem_filter.2 ⟨mem_univ _, rfl, j, rfl, (mem_filter.1 hj).2⟩
    · exact flip_inj_left (v := u) (congrArg Prod.fst h)
    · obtain ⟨-, h1, j, h2, h3⟩ := mem_filter.1 hq
      exact ⟨j, mem_filter.2 ⟨mem_univ _, by rw [← h2]; exact h3⟩, Prod.ext h2.symm h1.symm⟩
  rw [h2]
  exact mul_inv_cancel₀ (by have := two_le_NR; positivity)

/-! ## Counting -/

/-- Common size of the classes of given label and parity. -/
noncomputable def ell : ℕ := by
  classical exact (univ.filter fun v : V n => lam ix v = 0 ∧ decide (IsEvenV v) = true).card

lemma card_class (f : F) (e : Bool) : (univ.filter fun v : V n =>
    lam ix v = f ∧ decide (IsEvenV v) = e).card = ell ix := by
  classical
  have hle : ∀ (f g : F) (e : Bool), (univ.filter fun v : V n =>
      lam ix v = f ∧ decide (IsEvenV v) = e).card ≤ (univ.filter fun v : V n =>
      lam ix v = f + g ∧ decide (IsEvenV v) = !e).card := by
    intro f g e
    refine card_le_card_of_injOn (fun v => fX ix (g + RX ix v xs) xs v) ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨rfl, rfl⟩ := hv
      refine ⟨by rw [lam_fX, add_assoc g, F_self, add_zero], ?_⟩
      have := CubeParity.even_flip (ix (Sum.inl (g + RX ix v xs, xs))) v
      rw [decide_eq_decide.2 this, decide_not]
    · intro v _ w _ h
      have h1 := congrArg (fun c => RX ix c xs) h
      simp only [RX_fX] at h1
      simp only [h1] at h
      exact (by rw [← fl_fl _ v, ← fl_fl _ w]; exact congrArg _ h)
  have hall : ∀ (f f' : F) (e : Bool), (univ.filter fun v : V n =>
      lam ix v = f ∧ decide (IsEvenV v) = e).card ≤ (univ.filter fun v : V n =>
      lam ix v = f' ∧ decide (IsEvenV v) = !e).card := fun f f' e => by
    have := hle f (f + f') e
    rwa [F_cancel] at this
  have h2 : ∀ (f f' : F) (e e' : Bool), (univ.filter fun v : V n =>
      lam ix v = f ∧ decide (IsEvenV v) = e).card ≤ (univ.filter fun v : V n =>
      lam ix v = f' ∧ decide (IsEvenV v) = e').card := by
    intro f f' e e'
    by_cases h : e' = !e
    · rw [h]; exact hall f f' e
    · have : e' = e := by revert h; cases e <;> cases e' <;> simp
      rw [this]
      have h3 := hall f' f' (!e)
      rw [Bool.not_not] at h3
      exact (hall f f' e).trans h3
  unfold ell
  exact le_antisymm (h2 _ _ _ _) (h2 _ _ _ _)

lemma sixteen_ell : 16 * ell ix = 2 ^ n := by
  classical
  have h1 : (univ : Finset (V n)).card = 2 ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← h1, card_eq_sum_card_fiberwise (f := fun v => (lam ix v, decide (IsEvenV v)))
    (t := (univ : Finset (F × Bool))) (fun _ _ => mem_coe.2 (mem_univ _))]
  have h2 : ∀ p : F × Bool, (univ.filter fun v : V n =>
      (lam ix v, decide (IsEvenV v)) = p).card = ell ix := fun p => by
    rw [← card_class ix p.1 p.2]
    exact congrArg card (filter_congr fun v _ => Prod.ext_iff)
  rw [sum_congr rfl fun p _ => h2 p, sum_const, smul_eq_mul]
  rfl

/-! ## The piece system -/

/-- Exits. -/
def io (v : V n) : Bool := ioF (lam ix v)

/-- The pieces, indexed by their exits. -/
abbrev Pc := {v : V n // io ix v = true}

/-- Level of a piece. -/
def lv (x : Pc ix) : ZMod 4 := lvF (lam ix x.1)

lemma io_mate (v : V n) : io ix (mate ix v) = !io ix v := by
  unfold io; rw [lam_mate]; exact io_mu _

/-- Entry and exit places. -/
def inP (x : Pc ix) : Place n := (mate ix x.1, false)

/-- Exit place. -/
def outP (x : Pc ix) : Place n := (x.1, false)

theorem pieces_MM : PieceSystem (MM ix) none (MM ix) (matchLinks (MM ix)) (inP ix) (outP ix) :=
  pieces_of_perfect (perfect_MM ix) (fun v => (mem_MM ix).2 rfl) (mate_mate ix) (io_mate ix)

/-- A vertex with label `code b i` has the role `(b, i)`. -/
lemma role_of_lam {v : V n} {b : Bool} {i : ZMod 4} (h : lam ix v = code b i) :
    HasRole (inP ix) (outP ix) (lv ix) (v, false) (b, i) := by
  have h1 : io ix v = b := by unfold io; rw [h]; exact (code_spec b i).1
  have h2 : lvF (lam ix v) = i := by rw [h]; exact (code_spec b i).2
  cases b with
  | true => exact ⟨⟨v, h1⟩, h2, rfl⟩
  | false =>
    refine ⟨⟨mate ix v, by rw [io_mate, h1]; rfl⟩, ?_, ?_⟩
    · unfold lv; simp only; rw [lam_mate, lv_mu]; exact h2
    · simp only [Bool.false_eq_true, if_false, inP, mate_mate]

/-- **(iii)**: every prescription of roles is realized by a square. -/
theorem squares_MM (p : Place n) (hp : Active (MM ix) p) (ρ₁ ρ₂ ρ₃ : Bool × ZMod 4) :
    ∃ q₁ q₂ q₃ : Place n, IsSquare (MM ix) (matchLinks (MM ix)) p q₁ q₂ q₃ ∧
      HasRole (inP ix) (outP ix) (lv ix) q₁ ρ₁ ∧ HasRole (inP ix) (outP ix) (lv ix) q₂ ρ₂ ∧
      HasRole (inP ix) (outP ix) (lv ix) q₃ ρ₃ := by
  have hM := perfect_MM ix
  obtain ⟨u, c⟩ := p
  have hc : c = false := (active_perfect hM _).1 hp
  subst hc
  set f₁ := code ρ₁.1 ρ₁.2 with hf₁
  set f₂ := code ρ₂.1 ρ₂.2 with hf₂
  set f₃ := code ρ₃.1 ρ₃.2 with hf₃
  -- an `X` row different from the special row, with second derivative `f₁ + f₂ + f₃ + λ u`
  let y : RowY := (0, 0)
  let y' : RowY := (0, 1)
  obtain ⟨x, hx, hx', -⟩ := exists_row (r₁ := y) (r₂ := y') (r₃ := (0, 2)) (by decide) (by decide)
    (by decide) (f₁ + f₂ + f₃ + lam ix u) mu 0
  have hne : x ≠ xs := fun h => by
    rw [h] at hx'; exact absurd hx' (by decide)
  set a := f₁ + lam ix u + RX ix u x with ha
  set b := f₂ + lam ix u + RY ix u y with hb
  have l1 : lam ix (fX ix a x u) = f₁ := by
    rw [lam_fX, ha, add_assoc (f₁ + lam ix u), F_self, add_zero, add_comm f₁, F_cancel]
  have l2 : lam ix (fY ix b y u) = f₂ := by
    rw [lam_fY, hb, add_assoc (f₂ + lam ix u), F_self, add_zero, add_comm f₂, F_cancel]
  have l3 : lam ix (fY ix b y (fX ix a x u)) = f₃ := by
    rw [lam_fY, l1, RY_fX, hx, hb]
    have : ∀ f₁ f₂ f₃ l z : F, f₁ + (f₂ + l + z + (z + (f₁ + f₂ + f₃ + l))) = f₃ := by
      intro f₁ f₂ f₃ l z
      rw [show f₁ + (f₂ + l + z + (z + (f₁ + f₂ + f₃ + l))) =
        (f₁ + f₁) + (f₂ + f₂) + (l + l) + (z + z) + f₃ by abel]
      simp only [F_self, zero_add]
    exact this _ _ _ _ _
  have hcomm : fY ix b y (fX ix a x u) = fX ix a x (fY ix b y u) := fl_comm' _ _ _
  have hX : ∀ v : V n, s(v, fX ix a x v) ∈ freeE (MM ix) := fun v =>
    free_of_ne ix fun a' h => hne (by
      have h' : a = a' ∧ x = xs := by simpa using h
      exact h'.2)
  have hY : ∀ v : V n, s(v, fY ix b y v) ∈ freeE (MM ix) := fun v =>
    free_of_ne ix fun a' h => by simp at h
  have hsgn : ∀ (j : Fin n) (v : V n), sgn (fl j v) = -sgn v := fun j v => sgn_fl j v
  have hs0 : ∀ v : V n, sgn v ≠ 0 := fun v => by unfold sgn; split_ifs <;> norm_num
  -- vertices of the same parity are never in the same piece unless equal
  have hpar : ∀ v w : V n, v ≠ w → sgn v = sgn w → ¬ SamePiece (MM ix) (v, false) (w, false) := by
    intro v w hvw hs h
    rcases reach_matching hM.1 h.2.2.2 with h1 | h1
    · exact hvw h1.symm
    · have := sgn_adj (show (Q n).Adj v w from hM.1.1 _ h1)
      exact hs0 w (by linarith)
  have d1 : u ≠ fY ix b y (fX ix a x u) := fun h => by
    have h1 : fY ix b y u = fX ix a x u := by
      conv_lhs => rw [h]
      exact fl_fl _ _
    have h2 := flip_inj_left (v := u) h1
    simp at h2
  have d2 : fX ix a x u ≠ fY ix b y u := fun h => by
    have h2 := flip_inj_left (v := u) h
    simp at h2
  refine ⟨(fX ix a x u, false), (fY ix b y u, false), (fY ix b y (fX ix a x u), false),
    ⟨?_, ?_, ?_, ?_, d1, d2, hpar _ _ d1 ?_, hpar _ _ d2 ?_⟩, role_of_lam ix l1, role_of_lam ix l2,
    role_of_lam ix l3⟩
  · exact mem_matchLinks.2 ⟨rfl, rfl, hX u⟩
  · exact mem_matchLinks.2 ⟨rfl, rfl, hY u⟩
  · exact mem_matchLinks.2 ⟨rfl, rfl, hY _⟩
  · rw [hcomm]; exact mem_matchLinks.2 ⟨rfl, rfl, hX _⟩
  · rw [hsgn, hsgn, neg_neg]
  · rw [hsgn, hsgn]

/-- Sector `(i, e)`, read on the vertices. -/
def SecV (i : ZMod 4) (e : Bool) (u : V n) : Prop :=
  (lam ix u = code true i ∧ decide (IsEvenV u) = e) ∨
    (lam ix u = code false (i + 1) ∧ decide (IsEvenV u) = !e)

lemma inSector_iff {i : ZMod 4} {t : Bool × Bool} {p : Place n} :
    InSector none (inP ix) (outP ix) (lv ix) i t p ↔ p.2 = false ∧ t.1 = false ∧ SecV ix i t.2 p.1 := by
  obtain ⟨u, c⟩ := p
  obtain ⟨t₁, t₂⟩ := t
  unfold InSector SecV
  constructor
  · rintro (⟨x, h1, h2, h3⟩ | ⟨x, h1, h2, h3⟩)
    · simp only [outP, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [ptype, regBit, Prod.mk.injEq] at h3
      refine ⟨rfl, h3.1.symm, Or.inl ⟨?_, h3.2⟩⟩
      have h4 : ioF (lam ix x.1) = true := x.2
      rw [← code_of (lam ix x.1), h4]; unfold lv at h1; rw [h1]
    · simp only [inP, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [ptype, regBit, Prod.mk.injEq] at h3
      refine ⟨rfl, h3.1.symm, Or.inr ⟨?_, h3.2⟩⟩
      have h4 : ioF (lam ix x.1) = true := x.2
      simp only
      rw [← code_of (lam ix (mate ix x.1)), lam_mate, io_mu, lv_mu, h4]
      unfold lv at h1; rw [h1]; rfl
  · rintro ⟨rfl, h1, h | h⟩ <;> simp only at h1 h <;> subst h1
    · obtain ⟨x, hx, hx'⟩ := role_of_lam ix h.1
      exact Or.inl ⟨x, hx, hx', by simp [ptype, regBit, h.2]⟩
    · obtain ⟨x, hx, hx'⟩ := role_of_lam ix h.1
      exact Or.inr ⟨x, hx, hx', by simp [ptype, regBit, h.2]⟩

/-- **(ii), gap**: every sector is connected. -/
theorem gap_MM (i : ZMod 4) (t : Bool × Bool) : ∃ c : ℝ, 0 < c ∧ HasGap (restrictTo (WW ix)
    (@Finset.filter _ (fun p => InSector none (inP ix) (outP ix) (lv ix) i t p)
      (Classical.decPred _) univ)) c := by
  classical
  have hW0 : ∀ e, 0 ≤ WW ix e := fun e => by
    unfold WW; split_ifs <;> positivity
  set S := @Finset.filter _ (fun p => InSector none (inP ix) (outP ix) (lv ix) i t p)
      (Classical.decPred _) univ with hS
  have hmem : ∀ p, p ∈ S ↔ p.2 = false ∧ t.1 = false ∧ SecV ix i t.2 p.1 := fun p => by
    rw [hS, @mem_filter _ _ (Classical.decPred _), inSector_iff]; simp
  refine exists_gap (fun e => ?_) fun p q hp hq => ?_
  · unfold restrictTo; split_ifs; exacts [hW0 e, le_rfl]
  · have hin : ∀ p, wdeg (restrictTo (WW ix) S) p ≠ 0 → p ∈ S := by
      intro p hp
      by_contra h
      refine hp (sum_eq_zero fun q _ => ?_)
      rw [restrictTo_mk, if_neg fun h' => h h'.1]
    obtain ⟨u, c⟩ := p
    obtain ⟨v, d⟩ := q
    obtain ⟨h1, ht, hu⟩ := (hmem _).1 (hin _ hp)
    obtain ⟨h2, -, hv⟩ := (hmem _).1 (hin _ hq)
    simp only at h1 h2 hu hv
    subst h1 h2
    set δ := code true i + code false (i + 1) with hδ
    -- the direction of the walk is `δ` on the sector
    have hsd : ∀ w, SecV ix i t.2 w → sd (lam ix w) = δ := by
      rintro w (h | h) <;> rw [h.1]
      · exact sd_code_out i
      · exact sd_code_in i
    have hLam : ∀ w, SecV ix i t.2 w → Lam δ ix w = code true i + if t.2 then 0 else δ := by
      rintro w (⟨h, h'⟩ | ⟨h, h'⟩) <;> unfold Lam <;> rw [h]
      · rw [← h']; simp
      · have h3 : t.2 = !decide (IsEvenV w) := by rw [h', Bool.not_not]
        rw [h3]
        by_cases hw : IsEvenV w
        · simp only [hw, if_true, decide_true, Bool.not_true, Bool.false_eq_true, if_false, add_zero, hδ]
          rw [F_cancel]
        · simp only [hw, if_false, decide_false, Bool.not_false, if_true, add_zero, hδ]
          rw [add_comm (code true i), F_cancel]
    -- a `δ`-step stays in the sector and is a link
    have hstep : ∀ w w', SecV ix i t.2 w → Mv ix δ w w' →
        SecV ix i t.2 w' ∧ restrictTo (WW ix) S s((w, false), (w', false)) ≠ 0 := by
      intro w w' hw hm
      have hs : SecV ix i t.2 w' := by
        obtain ⟨j, rfl, hj⟩ := hm
        have hev : decide (IsEvenV (fl j w)) = !decide (IsEvenV w) := by
          rw [decide_eq_decide.2 (CubeParity.even_flip j w), decide_not]
        rcases hw with ⟨h, h'⟩ | ⟨h, h'⟩
        · refine Or.inr ⟨?_, by rw [hev, h']⟩
          rw [hj, h, hδ, F_cancel]
        · refine Or.inl ⟨?_, by rw [hev, h', Bool.not_not]⟩
          rw [hj, h, hδ, add_comm (code true i), F_cancel]
      refine ⟨hs, ?_⟩
      rw [restrictTo_mk, if_pos ⟨(hmem _).2 ⟨rfl, ht, hw⟩, (hmem _).2 ⟨rfl, ht, hs⟩⟩, WW_ne]
      obtain ⟨j, hj, hj'⟩ := hm
      exact ⟨rfl, rfl, j, hj, by rw [hsd w hw]; exact hj'⟩
    have hmv : ∀ w w', Mv ix δ w w' → Mv ix δ w' w := by
      rintro w w' ⟨j, rfl, h⟩
      exact ⟨j, (fl_fl j w).symm, by rw [h, add_assoc, F_self, add_zero]⟩
    have hpath : ∀ w w', Cn ix δ w w' → (SecV ix i t.2 w ∨ SecV ix i t.2 w') →
        SecV ix i t.2 w ∧ SecV ix i t.2 w' ∧ Relation.EqvGen
          (fun a b : Place n => restrictTo (WW ix) S s(a, b) ≠ 0) (w, false) (w', false) := by
      intro w w' h
      induction h with
      | rel w w' h =>
        rintro (hw | hw)
        · obtain ⟨h1, h2⟩ := hstep _ _ hw h
          exact ⟨hw, h1, Relation.EqvGen.rel _ _ h2⟩
        · obtain ⟨h1, h2⟩ := hstep _ _ hw (hmv _ _ h)
          exact ⟨h1, hw, Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h2)⟩
      | refl w => rintro (hw | hw) <;> exact ⟨hw, hw, Relation.EqvGen.refl _⟩
      | symm w w' _ ih =>
        intro hw
        obtain ⟨h1, h2, h3⟩ := ih hw.symm
        exact ⟨h2, h1, Relation.EqvGen.symm _ _ h3⟩
      | trans w w' w'' _ _ ih1 ih2 =>
        rintro (hw | hw)
        · obtain ⟨h1, h2, h3⟩ := ih1 (Or.inl hw)
          obtain ⟨-, h5, h6⟩ := ih2 (Or.inl h2)
          exact ⟨h1, h5, Relation.EqvGen.trans _ _ _ h3 h6⟩
        · obtain ⟨h1, h2, h3⟩ := ih2 (Or.inr hw)
          obtain ⟨h4, -, h6⟩ := ih1 (Or.inr h1)
          exact ⟨h4, h2, Relation.EqvGen.trans _ _ _ h6 h3⟩
    exact (hpath u v (conn δ (by rw [hLam u hu, hLam v hv])) (Or.inl hu)).2.2

/-- **`LevelData` is satisfiable**, for the matching `MM`, `P = M`, one region and four levels. -/
theorem levelData_MM (hn : 2 ≤ n) : ∃ a B C : ℝ, 0 < a ∧ 1 ≤ B ∧ 1 ≤ C ∧
    LevelData a B C 4 (MM ix) none (MM ix) (matchLinks (MM ix)) (inP ix) (outP ix) (lv ix) (WW ix)
      (ell ix) := by
  classical
  have hN := two_le_NR
  have hN2 : (2 : ℝ) ≤ NR := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a, ha, ha'⟩ := exists_exp hn (c := (NR : ℝ)⁻¹) (by positivity) (by
    calc (NR : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hN2
      _ < 1 := by norm_num)
  -- a common gap for all the sectors
  choose cg hcg hgap using gap_MM ix
  let c₀ := (univ : Finset (ZMod 4 × Bool × Bool)).inf' ⟨(0, false, false), mem_univ _⟩
    (fun p => cg p.1 p.2)
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).2 fun p _ => hcg p.1 p.2
  obtain ⟨B, hB, hB'⟩ := exists_exp' hn hc₀
  have hW0 : ∀ e, 0 ≤ WW ix e := fun e => by
    unfold WW; split_ifs <;> positivity
  have h16 : (16 : ℝ) * ell ix = 2 ^ n := by exact_mod_cast sixteen_ell ix
  -- pieces of given level and given parity of the exit, or of the entry
  have hout : ∀ i e, (univ.filter fun x : Pc ix => lv ix x = i ∧
      (ptype none (outP ix x)).2 = e).card = ell ix := by
    intro i e
    rw [← card_class ix (code true i) e]
    refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h) fun v hv => ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_univ _, ?_, h2⟩
      have h4 : ioF (lam ix x.1) = true := x.2
      rw [← code_of (lam ix x.1), h4]; unfold lv at h1; rw [h1]
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
      refine ⟨⟨v, by unfold io; rw [h1]; exact (code_spec _ _).1⟩, mem_filter.2 ⟨mem_univ _, ?_, h2⟩, rfl⟩
      unfold lv; simp only; rw [h1]; exact (code_spec _ _).2
  have hpar : ∀ x : Pc ix, (ptype none (inP ix x)).2 = !(ptype none (outP ix x)).2 := fun x => by
    have key : ∀ u v : V n, (IsEvenV u ↔ ¬ IsEvenV v) → decide (IsEvenV u) = !decide (IsEvenV v) :=
      fun u v h => by rw [decide_eq_decide.2 h, decide_not]
    exact key _ _ (even_mate ix x.1)
  have hinn : ∀ i e, (univ.filter fun x : Pc ix => lv ix x = i ∧
      (ptype none (inP ix x)).2 = e).card = ell ix := by
    intro i e
    rw [← hout i (!e)]
    refine congrArg card (filter_congr fun x _ => and_congr_right fun _ => ?_)
    rw [hpar]; cases (ptype none (outP ix x)).2 <;> cases e <;> simp
  refine ⟨a, B, 4, ha, hB, by norm_num,
    { pieces := pieces_MM ix, l_low := ?_, l_high := ?_, count_inn := hinn, count_out := hout,
      count_type := ?_, nonneg := hW0, supp := ?_, deg_one := ?_, max_le := ?_, gap := ?_,
      squares := squares_MM ix }⟩
  · have h1 : (n : ℝ) ^ (-4 : ℝ) ≤ 1 / 16 := by
      rw [Real.rpow_neg (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn2 4
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  · have := sixteen_ell ix; omega
  · intro i e j j' hj
    obtain ⟨rfl, rfl⟩ := hj rfl
    have h1 : (univ.filter fun x : Pc ix => lv ix x = i ∧ ptype none (inP ix x) = (false, e) ∧
        ptype none (outP ix x) = (false, !e)).card = ell ix := by
      rw [← hinn i e]
      refine congrArg card (filter_congr fun x _ => and_congr_right fun _ => ?_)
      have h2 := hpar x
      constructor
      · rintro ⟨h, -⟩; rw [h]
      · intro h
        refine ⟨Prod.ext rfl h, Prod.ext rfl ?_⟩
        rw [h] at h2
        simp only [h2, Bool.not_not]
    have h2 : (n : ℝ) ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have h3 : (0 : ℝ) ≤ ell ix := Nat.cast_nonneg _
    have h4 : ((univ.filter fun x : Pc ix => lv ix x = i ∧ ptype none (inP ix x) = (false, e) ∧
        ptype none (outP ix x) = (false, !e)).card : ℝ) = ell ix := by exact_mod_cast h1
    rw [h4]
    nlinarith
  · intro p q h
    obtain ⟨h1, h2, h3⟩ := (WW_ne ix).1 h
    refine ⟨mem_matchLinks.2 ⟨h1, h2, h3.free⟩, ?_⟩
    obtain ⟨u, c⟩ := p
    obtain ⟨v, d⟩ := q
    simp only at h1 h2 h3
    subst h1 h2
    -- orient the link from the exit to the entry
    have key : ∀ u v : V n, io ix u = true → Good ix u v → ∃ x y : Pc ix, lv ix y = lv ix x + 1 ∧
        s(((u, false) : Place n), ((v, false) : Place n)) = s(outP ix x, inP ix y) := by
      rintro u v hu ⟨j, -, hj⟩
      have hv : io ix v = false := by
        unfold io at hu ⊢; rw [hj, io_opp, hu]; rfl
      refine ⟨⟨u, hu⟩, ⟨mate ix v, by rw [io_mate, hv]; rfl⟩, ?_, ?_⟩
      · unfold lv; simp only; rw [lam_mate, lv_mu, hj]; exact lv_step _ hu
      · simp only [outP, inP, mate_mate]
    by_cases hu : io ix u = true
    · exact key u v hu h3
    · obtain ⟨j, hj', hj⟩ := h3
      have hv : io ix v = true := by
        unfold io at hu ⊢; rw [hj, io_opp]; simpa using hu
      obtain ⟨x, y, h4, h5⟩ := key v u hv (Good.symm ix ⟨j, hj', hj⟩)
      exact ⟨x, y, h4, Sym2.eq_swap.trans h5⟩
  · intro p hp
    obtain ⟨u, c⟩ := p
    have hc : c = false := (active_perfect (perfect_MM ix) _).1 hp
    subst hc
    exact WW_deg ix u
  · intro e
    refine le_trans ?_ ha'
    unfold WW; split_ifs
    · exact le_rfl
    · positivity
  · intro i t
    refine (hgap i t).mono ?_ fun v => sum_nonneg fun q _ => ?_
    · exact hB'.trans (Finset.inf'_le (f := fun p : ZMod 4 × Bool × Bool => cg p.1 p.2)
        (mem_univ (i, t)))
    · rw [restrictTo_mk]; split_ifs; exacts [hW0 _, le_rfl]

/-- The matching is in case (a): every direction has at least `2^n / 4` free edges. -/
theorem inCase_MM : InCase (MM ix) none := by
  classical
  intro i
  -- a second coordinate that changes the derivative in direction `i`
  obtain ⟨j, hij, hD⟩ : ∃ j, j ≠ i ∧ ∀ v : V n, lam ix (fl i v) = lam ix v + mu →
      lam ix (fl i (fl j v)) ≠ lam ix (fl j v) + mu := by
    have key : ∀ a b : F, b ≠ 0 → a = mu → a + b ≠ mu := by decide
    obtain ⟨⟨a, x⟩ | ⟨a, y⟩, rfl⟩ := ix.surjective i
    · obtain ⟨y, hy⟩ := x.2 mu
      refine ⟨ix (Sum.inr (0, y)), by simp, fun v hv h => ?_⟩
      have h1 := add_left_cancel ((lam_fX ix a x v).symm.trans hv)
      have h2 := add_left_cancel ((lam_fX ix a x (fY ix 0 y v)).symm.trans h)
      rw [RX_fY, hy, ← add_assoc] at h2
      exact key _ mu (by decide) h1 h2
    · obtain ⟨r₂, r₃, h₁, h₂, h₃⟩ := exists_ne_row y
      obtain ⟨x, hx, -, -⟩ := exists_row h₁ h₂ h₃ mu 0 0
      refine ⟨ix (Sum.inl (0, x)), by simp, fun v hv h => ?_⟩
      have h1 := add_left_cancel ((lam_fY ix a y v).symm.trans hv)
      have h2 := add_left_cancel ((lam_fY ix a y (fX ix 0 x v)).symm.trans h)
      rw [RY_fX, hx, ← add_assoc] at h2
      exact key _ mu (by decide) h1 h2
  set A := univ.filter fun v : V n => v i = false with hA
  set S := A.filter fun v => lam ix (fl i v) ≠ lam ix v + mu with hS
  have hfi : ∀ v : V n, (fl j v) i = v i := fun v => flip_apply_ne (Ne.symm hij) v
  -- half of the vertices have `v i = false`, and at least half of these give a free edge
  have h1 : 2 ^ n ≤ 2 * A.card := by
    have hc : (univ : Finset (V n)).card = 2 ^ n := by
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hu : (univ : Finset (V n)) ⊆ A ∪ A.image (fl i) := by
      intro v _
      by_cases hv : v i = false
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ v, hv⟩)
      · refine mem_union_right _ (mem_image.2 ⟨fl i v, mem_filter.2 ⟨mem_univ _, ?_⟩, fl_fl i v⟩)
        rw [fl, flip_apply_self]; simpa using hv
    have h2 := (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    rw [hc] at h2; omega
  have h2 : A.card ≤ 2 * S.card := by
    have hu : A ⊆ S ∪ S.image (fl j) := by
      intro v hv
      by_cases h : lam ix (fl i v) = lam ix v + mu
      · refine mem_union_right _ (mem_image.2 ⟨fl j v, mem_filter.2 ⟨?_, hD v h⟩, fl_fl j v⟩)
        exact mem_filter.2 ⟨mem_univ _, by rw [hfi]; exact (mem_filter.1 hv).2⟩
      · exact mem_union_left _ (mem_filter.2 ⟨hv, h⟩)
    have h3 := (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    omega
  have h3 : S.card ≤ freeDir (MM ix) i := by
    unfold freeDir Wcount
    refine card_le_card_of_injOn (fun v => s(v, fl i v)) ?_ ?_
    · intro v hv
      have hv' := (mem_filter.1 (mem_coe.1 hv)).2
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨⟨edge_flip_mem i v, fun h => hv' ?_⟩, v, rfl⟩
      rw [(mem_MM ix).1 h, lam_mate]
    · intro v hv w hw h
      have hv' := (mem_filter.1 (mem_filter.1 (mem_coe.1 hv)).1).2
      have hw' := (mem_filter.1 (mem_filter.1 (mem_coe.1 hw)).1).2
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · rw [h1, fl, flip_apply_self, hw'] at hv'
        exact absurd hv' (by decide)
  have h4 : ((2 : ℕ) ^ n : ℝ) ≤ 4 * freeDir (MM ix) i := by
    have : 2 ^ n ≤ 4 * freeDir (MM ix) i := by omega
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ freeDir (MM ix) i := Nat.cast_nonneg _
  push_cast at h4
  linarith

end Design

/-- **The conclusion of the levels theorem is satisfiable**: there is a perfect matching in case (a)
with a system of four levels in one region that satisfies every field of `LevelData`. -/
theorem exists_levelData : ∃ (n : ℕ) (M : Finset (Sym2 (V n))) (a B C : ℝ)
    (Lk : Finset (Sym2 (Place n))) (ι : Type) (_ : Fintype ι) (inn out : ι → Place n)
    (lev : ι → ZMod 4) (W : Sym2 (Place n) → ℝ) (l : ℕ), 2 ≤ n ∧ IsPerfectMatchingOf (Q n) M ∧
      InCase M none ∧ 0 < a ∧ 1 ≤ B ∧ 1 ≤ C ∧ LevelData a B C 4 M none M Lk inn out lev W l := by
  obtain ⟨n, ⟨ix⟩⟩ : ∃ n, Nonempty (J ≃ Fin n) := ⟨_, ⟨Fintype.equivFin J⟩⟩
  have hn : 2 ≤ n := by
    by_contra h
    have h1 : ix (Sum.inr (0, (0, 0))) = ix (Sum.inr (0, (0, 1))) := by
      apply Fin.ext
      have h2 := (ix (Sum.inr (0, (0, 0)))).2
      have h3 := (ix (Sum.inr (0, (0, 1)))).2
      omega
    simp at h1
  obtain ⟨a, B, C, ha, hB, hC, hD⟩ := levelData_MM ix hn
  exact ⟨n, MM ix, a, B, C, _, _, _, _, _, _, _, _, hn, perfect_MM ix, inCase_MM ix, ha, hB, hC, hD⟩

end Combined.Realize
