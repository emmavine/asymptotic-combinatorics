module

public import Duplex.Signature.Families
public import Duplex.Exchange.Sizes

@[expose] public section

/-!
# The grid of signatures

From the layers of a selection, the signatures, the charges and the boxes satisfy all the requirements of the exchange of cells.
-/

namespace Duplex.Signature
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Patch Scales

noncomputable section

variable {n : ℕ} {L : Square n} {hL : IsLatin L} {E : Exps} {S : Exchange.Selection (Exchange.ofLatin hL) E} {η Q c v : ℝ} {J : ℕ}

/-- Number of indices, when the boxes are numbered. -/
theorem card_index {α : Type} [Finite α] (W : Finset α) {P : Fin (Nat.card α) → Prop} {inst : DecidablePred P}
    (h : ∀ β, P β → (Finite.equivFin α).symm β ∈ W) : #(@Finset.filter _ P inst univ) ≤ #W :=
  card_le_card_of_injOn (Finite.equivFin α).symm (fun β hβ => h β (mem_filter.mp hβ).2) (Finite.equivFin α).symm.injective.injOn

/-! The next lemmas hold for all the instances of decidability. -/

theorem mem_of_union {α β : Type*} {inst : DecidableEq β} {s : Finset α} {t : α → Finset β} {x : β}
    (h : x ∈ @Finset.biUnion α β inst s t) : ∃ i ∈ s, x ∈ t i := mem_biUnion.mp h

theorem outside_of_inter {V : Type*} {inst : DecidableEq V} {A X : Finset V} {x : V} (h : A ∩ X ⊆ {x}) :
    ∀ w ∈ A, w ≠ x → w ∉ X := fun _ hw hne hw' => hne (mem_singleton.mp (h (mem_inter.mpr ⟨hw, hw'⟩)))

theorem mem_of_inter {V : Type*} {inst : DecidableEq V} {A X : Finset V} {x : V} (h : A ∩ X = {x}) : x ∈ A :=
  (mem_inter.mp (h.symm ▸ mem_singleton_self x)).1

theorem mem_both {V : Type*} {inst : DecidableEq V} {A A' : Finset V} {x : V} (h : x ∈ A ∩ A') : x ∈ A ∧ x ∈ A' := mem_inter.mp h

namespace Layers

variable (Λ : Layers S η Q c v J)

/-- The last layer. -/
def last : Layer n E η Q c v J (E.s S.m) := Λ.layer S.m le_rfl

/-- **The last space has a basis.** -/
theorem exists_basis : Nonempty (Basis Λ.last) := Λ.last.exists_basis Λ.two

theorem last_square : Λ.last.F.L = L := Λ.square _ _

theorem last_dom : Λ.last.F.C = S.dom S.m := Λ.dom _ _

theorem latin_eq (i : ℕ) (hi : i ≤ S.m) (e : Cell n) : latin L e = latin (Λ.layer i hi).F.L e := by rw [Λ.square]

theorem mem_letters {x : Letter n} : x ∈ Λ.last.F.act ∪ Λ.last.F.sup ↔ x ∉ S.Xs := mem_union.trans (Λ.letters x)

variable {Λ} (b : Basis Λ.last)

/-- The signature is zero at the removed letters. -/
theorem sig_X {x : Letter n} (hx : x ∈ S.Xs) : b.sig x = 0 := b.sig_off fun h => Λ.mem_letters.mp h hx

theorem charge_X {x : Letter n} (hx : x ∈ S.Xs) : b.charge x = 0 := by
  refine b.charge_off fun e he hxe => ?_
  rw [Λ.last_dom] at he
  rw [Λ.last_square] at hxe
  obtain ⟨i, hi, h1⟩ := mem_of_union hx
  exact disjoint_left.mp (S.off i (Nat.lt_succ_iff.mp (mem_range.mp hi)) e he).2 hxe h1

include Λ in
theorem few_letters (hQ : E.top + 1000 ≤ Q) : (#(Λ.last.F.act ∪ Λ.last.F.sup)ᶜ : ℝ) ≤ n / 10 ^ 5 := by
  have hn := Λ.last.stage.large
  have h1 := S.card_Xs hn Λ.last.stage.margin hQ
  have h2 : (#(Λ.last.F.act ∪ Λ.last.F.sup)ᶜ : ℝ) ≤ #S.Xs := by
    refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
    by_contra h
    exact mem_compl.mp hx (Λ.mem_letters.mpr h)
  have hη := Λ.last.stage.margin
  have h3 : 10 ^ 5 * n ^ᵣ 0.35 ≤ n ^ᵣ 1 := hn.absorb (by linarith [Λ.last.stage.Q_large]) (by expo E)
  rw [← hn.self] at h3
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- The box of a signature, with its number. -/
def index (i : ℕ) (g : b.G) : Fin (Nat.card (b.Box i)) := Finite.equivFin (b.Box i) (boxOf (b.steps i) g)

theorem index_symm {i : ℕ} {g : b.G} {β : Fin (Nat.card (b.Box i))} (h : index b i g = β) :
    (Finite.equivFin (b.Box i)).symm β = boxOf (b.steps i) g := by
  rw [← h, index, Equiv.symm_apply_apply]

/-- **Few boxes**, for a set of signatures on which the three maps of every earlier layer are almost constant. -/
theorem few (hQ : E.top + 1000 ≤ Q) {i : ℕ} (hi : i < S.m) (T : Three (Λ.layer i hi.le) b) (u : Fin 3 → UnitAddCircle)
    {P : Fin (Nat.card (b.Box (i + 1))) → Prop} {inst : DecidablePred P}
    (hP : ∀ β, P β → ∃ g, index b (i + 1) g = β ∧
      ∀ l, ‖T.map l g - u l‖ ≤ (2 + 6 * boundP Λ.last.g) * small n E η (E.s i)) :
    (#(@Finset.filter _ P inst univ) : ℝ) ≤ n ^ᵣ (1 - 3 * E.s i + 300 * E.b) := by
  classical
  have := Fintype.ofFinite (b.Box (i + 1))
  let A : Finset (b.Box (i + 1)) := univ.filter fun β => ∃ g : b.G, boxOf (b.steps (i + 1)) g = β ∧
    ∀ l, ‖T.map l g - u l‖ ≤ (2 + 6 * boundP Λ.last.g) * small n E η (E.s i)
  refine le_trans (Nat.cast_le.mpr (card_index A fun β hβ => ?_)) (T.count (E.le_s i) (E.s_mono (Nat.le_succ i))
    (E.s_mono hi) (few_letters hQ) A u fun β hβ => (mem_filter.mp hβ).2)
  obtain ⟨g, h1, h2⟩ := hP β hβ
  exact mem_filter.mpr ⟨mem_univ _, g, (index_symm b h1).symm, h2⟩

theorem three_of_layer {i : ℕ} (hi : i < S.m) : Nonempty (Three (Λ.layer i hi.le) b) :=
  exists_three b (by rw [Λ.last_dom, Λ.dom]; exact S.anti i S.m hi.le le_rfl) (by rw [Λ.last_square, Λ.square])
    (Λ.len i hi.le) (Λ.lifts i hi.le) (Λ.three i hi)

/-! ## The three families -/

theorem few_cells (hQ : E.top + 1000 ≤ Q) {i : ℕ} (hi : i < S.m) {P : Fin (Nat.card (b.Box (i + 1))) → Prop}
    {inst : DecidablePred P} (hP : ∀ β, P β → ∃ e ∈ S.dom i, (∀ w ∈ latin L e, w ∉ S.Xs) ∧
      index b (i + 1) (∑ w ∈ latin L e, b.sig w) = β) :
    (#(@Finset.filter _ P inst univ) : ℝ) ≤ n ^ᵣ (1 - 3 * E.s i + 300 * E.b) := by
  obtain ⟨T⟩ := three_of_layer b hi
  refine few b hQ hi T (fun _ => 0) fun β hβ => ?_
  obtain ⟨e, he, h1, h2⟩ := hP β hβ
  refine ⟨_, h2, fun l => ?_⟩
  rw [← Λ.dom i hi.le] at he
  rw [Λ.latin_eq i hi.le] at h1 ⊢
  exact T.read_all he (fun w hw => Λ.mem_letters.mpr (h1 w hw)) l

theorem few_role (hQ : E.top + 1000 ≤ Q) {i : ℕ} (hi : i < S.m) {x : Letter n} (hx : x ∈ S.Xs)
    {P : Fin (Nat.card (b.Box (i + 1))) → Prop} {inst : DecidablePred P}
    (hP : ∀ β, P β → ∃ e ∈ S.dom i, x ∈ latin L e ∧ (∀ w ∈ latin L e, w ≠ x → w ∉ S.Xs) ∧
      index b (i + 1) (∑ w ∈ latin L e, b.sig w) = β) :
    (#(@Finset.filter _ P inst univ) : ℝ) ≤ n ^ᵣ (1 - 3 * E.s i + 300 * E.b) := by
  obtain ⟨T⟩ := three_of_layer b hi
  refine few b hQ hi T (fun l => T.γ l x.1 - T.ψ l x) fun β hβ => ?_
  obtain ⟨e, he, h0, h1, h2⟩ := hP β hβ
  refine ⟨_, h2, fun l => ?_⟩
  rw [← Λ.dom i hi.le] at he
  rw [Λ.latin_eq i hi.le] at h0 h1 ⊢
  exact T.read_one he h0 (fun h => Λ.mem_letters.mp h hx) (fun w hw hne => Λ.mem_letters.mpr (h1 w hw hne)) l

theorem few_diff (hQ : E.top + 1000 ≤ Q) {i : ℕ} (hi : i < S.m) {P : Fin (Nat.card (b.Box (i + 1))) → Prop}
    {inst : DecidablePred P} (hP : ∀ β, P β → ∃ e ∈ S.dom i, ∃ e' ∈ S.dom i, ∃ x, x ∈ latin L e ∧ x ∈ latin L e' ∧
      (∀ w ∈ latin L e, w ≠ x → w ∉ S.Xs) ∧ (∀ w ∈ latin L e', w ≠ x → w ∉ S.Xs) ∧
      index b (i + 1) (∑ w ∈ latin L e, b.sig w - ∑ w ∈ latin L e', b.sig w) = β) :
    (#(@Finset.filter _ P inst univ) : ℝ) ≤ n ^ᵣ (1 - 3 * E.s i + 300 * E.b) := by
  obtain ⟨T⟩ := three_of_layer b hi
  refine few b hQ hi T (fun _ => 0) fun β hβ => ?_
  obtain ⟨e, he, e', he', x, h0, h0', h1, h1', h2⟩ := hP β hβ
  refine ⟨_, h2, fun l => ?_⟩
  rw [← Λ.dom i hi.le] at he he'
  rw [Λ.latin_eq i hi.le] at h0 h0' h1 h1'
  rw [Λ.latin_eq i hi.le e, Λ.latin_eq i hi.le e']
  exact T.read_diff he he' h0 h0' (fun w hw hne => Λ.mem_letters.mpr (h1 w hw hne))
    (fun w hw hne => Λ.mem_letters.mpr (h1' w hw hne)) l

/-- **The grid.** -/
def grid (hQ : E.top + 1000 ≤ Q) : Exchange.Grid S b.G where
  a := b.sig
  c := b.charge
  gauge := Gauge.circles (b.Γ →+ UnitAddCircle) b.t fun j => (b.t_pos j).le
  M i := Nat.card (b.Box i)
  box := index b
  c_nonneg := b.charge_nonneg
  c_X _ hx := charge_X b hx
  c_sum := by
    have hn := Λ.last.stage.large
    have hη := Λ.last.stage.margin
    have hv := Λ.v_le
    exact b.charge_sum.trans (hn.absorb (by linarith [Λ.last.stage.Q_large]) (by expo E))
  near i _ g g' h := by
    obtain ⟨h1, h2⟩ := sub_of_box ((Finite.equivFin (b.Box i)).injective h)
    exact ⟨h1, fun j => (h2 j).trans ((b.one_div_steps i j).trans_eq (mul_comm _ _))⟩
  shift i _ β g := by
    obtain ⟨W, h1, h2⟩ := exists_shift (b.steps i) ((Finite.equivFin (b.Box i)).symm β) g
    refine (card_index W fun β' hβ' => ?_).trans (h1.trans ((Nat.pow_le_pow_right (by norm_num) b.d_le).trans (by norm_num)))
    obtain ⟨x, h3, h4⟩ := hβ'
    rw [index_symm b h4]
    exact h2 x (index_symm b h3).symm
  card_zero := by
    have hn := Λ.last.stage.large
    have hη := Λ.last.stage.margin
    refine (b.card_box (i := 0) (E.s_mono (Nat.zero_le _))).trans ?_
    have h1 : (n : ℝ) * n ^ᵣ (2 * E.s₀) = n ^ᵣ (1 + 2 * E.s₀) := by rw [← hn.mul, ← hn.self]
    rw [h1]
    exact hn.mono (by expo E)
  close_zero g := by
    obtain ⟨W, h1, h2⟩ := exists_close (b.steps 0) g (r := fun j => b.t j * err E n 0) (b.steps_lt 0)
    refine (card_index W fun β hβ => ?_).trans (h1.trans ((Nat.pow_le_pow_right (by norm_num) b.d_le).trans (by norm_num)))
    obtain ⟨x, h3, h4, h5⟩ := hβ
    rw [index_symm b h3]
    exact h2 x h4 fun j => (h5 j).trans_eq (mul_comm _ _)
  few_cells _ hi := few_cells b hQ hi fun _ ⟨e, he, h1, h2⟩ => ⟨e, he, fun _ hw hw' => disjoint_left.mp h1 hw hw', h2⟩
  few_role _ hi _ hx := few_role b hQ hi hx fun _ ⟨e, he, h1, h2⟩ =>
    ⟨e, he, mem_of_inter h1, outside_of_inter h1.subset, h2⟩
  few_diff _ hi := few_diff b hQ hi fun _ ⟨e, he, e', he', x, hx, h1, h1', h2⟩ =>
    ⟨e, he, e', he', x, (mem_both hx).1, (mem_both hx).2, outside_of_inter h1, outside_of_inter h1', h2⟩

/-! ## What the other parts use -/

section Output
variable (hQ : E.top + 1000 ≤ Q)

/-- The signature vanishes at the removed letters. -/
theorem grid_a_X {x : Letter n} (hx : x ∈ S.Xs) : (grid b hQ).a x = 0 := sig_X b hx

/-- The allowed errors: an exact finite part, and the unit `t j` for the angle `j`. -/
theorem mem_ball {r : ℝ} {g : b.G} : g ∈ (grid b hQ).gauge.ball r ↔ g.1 = 0 ∧ ∀ j, ‖g.2 j‖ ≤ r * b.t j := Iff.rfl

/-- **The maximum of the charges.** -/
theorem grid_c_le (x : Letter n) : (grid b hQ).c x ≤ n ^ᵣ (-E.s S.m + 4 * η) :=
  (b.charge_le x).trans (Λ.last.stage.large.absorb (by linarith [Λ.last.stage.Q_large]) (by linarith))

/-- **The small words of the corrected list are read on the signatures**, with integer frequencies and up to a gauge. -/
theorem exists_read_word (w : Fin Λ.last.p → ℤ)
    (hw : qnorm Λ.last.F.L Λ.last.F.C (icomb Λ.last.δ Λ.last.p w) ≤ n ^ᵣ (1 + E.γ)) :
    ∃ (χ : b.Γ) (h : Fin b.d → ℤ) (γ : Fin 3 → UnitAddCircle), ∑ i, γ i = 0 ∧
      (∀ j, |(h j : ℝ)| * b.t j ≤ 3 * qnorm Λ.last.F.L Λ.last.F.C (icomb Λ.last.δ Λ.last.p w)) ∧
      ∀ x ∉ S.Xs, ∑ i, w i • Λ.last.F.corr (Λ.last.φ i) (Λ.last.δ i) x = b.chr χ h (b.sig x) + γ x.1 := by
  obtain ⟨h, h1, h2⟩ := b.exists_coord w hw
  obtain ⟨χ, γ, h3, h4⟩ := b.exists_read (Frame.icomb_lift Λ.last.stage.isLift w) h h1
  refine ⟨χ, h, γ, h3, h2, fun x hx => ?_⟩
  rw [← h4 x (Λ.mem_letters.mpr hx), Frame.iword, icomb_apply]
  rw [Frame.corr_comb univ (fun i : Fin Λ.last.p => Λ.last.φ i) (fun i : Fin Λ.last.p => Λ.last.δ i) w, Finset.sum_apply]
  rfl

/-- The additive maps are small on the allowed errors. -/
theorem chr_le {r D : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) {g : b.G} (hg : g ∈ (grid b hQ).gauge.ball r) (χ : b.Γ) {h : Fin b.d → ℤ}
    (hh : ∀ j, |(h j : ℝ)| * b.t j ≤ D) : ‖b.chr χ h g‖ ≤ 2 * (r * D) := by
  obtain ⟨h1, h2⟩ := (mem_ball b hQ).mp hg
  rw [Basis.chr_apply, h1, AddMonoidHom.zero_apply, zero_add]
  have h3 (j : Fin b.d) : ‖h j • g.2 j‖ ≤ r * D := by
    have h4 := mul_le_mul_of_nonneg_left (hh j) hr
    refine (norm_zsmul_le _ _).trans ?_
    rw [Int.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (h2 j) (abs_nonneg _)).trans (le_trans (le_of_eq (by ring)) h4)
  have h6 : (b.d : ℝ) ≤ 2 := by exact_mod_cast b.d_le
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => h3 j).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h6 (mul_nonneg hr hD)

end Output

end Layers

end

end Duplex.Signature
