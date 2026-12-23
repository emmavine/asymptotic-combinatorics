module

public import Ruskey.Ext
public import Ruskey.Admissible

/-!
# The system of the linear extensions satisfies all the hypotheses
-/

@[expose] public section

namespace Ruskey

open Finset

variable {α : Type} [Fintype α] [PartialOrder α]

local notation "n" => Fintype.card α

/-- The sign of a linear extension, for a labelling of `α`. -/
noncomputable def chi (e : α ≃ Fin n) (x : LinExt α) : ℝ := ((Equiv.Perm.sign (x.1.trans e) : ℤˣ) : ℤ)

lemma chi_cases (e : α ≃ Fin n) (x : LinExt α) : chi e x = 1 ∨ chi e x = -1 := by
  unfold chi
  rcases Int.units_eq_one_or (Equiv.Perm.sign (x.1.trans e)) with h | h <;> rw [h] <;> simp

lemma mv_val {k : Fin (n - 1)} {x : LinExt α} (h : Free x k) : (mv k x).1 = (Equiv.swap (lo k) (hi k)).trans x.1 :=
  Equiv.ext fun p => mv_free h p

lemma chi_mv (e : α ≃ Fin n) (k : Fin (n - 1)) (x : LinExt α) (h : mv k x ≠ x) : chi e (mv k x) = -chi e x := by
  have hf := mv_ne_iff.1 h
  unfold chi
  rw [mv_val hf, Equiv.trans_assoc]
  have : (Equiv.swap (lo k) (hi k)).trans (x.1.trans e) = (x.1.trans e : Equiv.Perm (Fin n)) * Equiv.swap (lo k) (hi k) := rfl
  rw [this, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (lo_ne_hi k)]
  simp

lemma mv_inj (i j : Fin (n - 1)) (x : LinExt α) (h : mv i x = mv j x) (hx : mv i x ≠ x) : i = j := by
  have hi' := mv_ne_iff.1 hx
  have key : ∀ p, x.at (Equiv.swap (lo i) (hi i) p) ≠ x.at p → p = lo j ∨ p = hi j := by
    intro p hp
    by_contra hc
    push Not at hc
    rw [← mv_free hi', h, mv_at_of_ne x hc.1 hc.2] at hp
    exact hp rfl
  have h1 := key (lo i) (by rw [Equiv.swap_apply_left, Ne, x.at_inj]; exact (lo_ne_hi i).symm)
  have h2 := key (hi i) (by rw [Equiv.swap_apply_right, Ne, x.at_inj]; exact lo_ne_hi i)
  simp only [Fin.ext_iff, lo_val, hi_val] at h1 h2
  apply Fin.ext
  omega

/-- Two extensions which order the elements in the same way are equal. -/
lemma eq_of_mono {x y : LinExt α} (h : ∀ p q : Fin n, p < q → y.1.symm (x.at p) < y.1.symm (x.at q)) : x = y := by
  have hid : (fun p : Fin n => (y.1.symm (x.at p))) = id := by
    refine (StrictMono.range_inj (fun p q hpq => h p q hpq) strictMono_id).1 ?_
    rw [Set.range_id]
    exact (x.1.trans y.1.symm).surjective.range_eq
  exact LinExt.ext' fun p => (Equiv.symm_apply_eq _).1 (congrFun hid p)

/-- Position of an element. -/
def LinExt.pos (x : LinExt α) (c : α) : Fin n := x.1.symm c

lemma pos_mv {k : Fin (n - 1)} {x : LinExt α} (h : Free x k) (c : α) :
    (mv k x).pos c = Equiv.swap (lo k) (hi k) (x.pos c) := by
  unfold LinExt.pos
  rw [mv_val h]; rfl

/-- Code of an extension: the set of pairs of labels `a < b` in the right order. -/
noncomputable def code (e : α ≃ Fin n) (x : LinExt α) : Fin (n * n) → Bool := fun q =>
  decide ((finProdFinEquiv.symm q).1 < (finProdFinEquiv.symm q).2 ∧
    x.pos (e.symm (finProdFinEquiv.symm q).1) < x.pos (e.symm (finProdFinEquiv.symm q).2))

lemma code_inj (e : α ≃ Fin n) : Function.Injective (code e) := by
  intro x y h
  have key : ∀ a b : Fin n, a < b → (x.pos (e.symm a) < x.pos (e.symm b) ↔ y.pos (e.symm a) < y.pos (e.symm b)) := by
    intro a b hab
    have := congrFun h (finProdFinEquiv (a, b))
    simp only [code, Equiv.symm_apply_apply, hab, true_and, decide_eq_decide] at this
    exact this
  refine eq_of_mono fun p q hpq => ?_
  have hx : ∀ p, x.pos (x.at p) = p := fun p => x.1.symm_apply_apply p
  have hne : e (x.at p) ≠ e (x.at q) := fun hc => hpq.ne (x.at_inj.1 (e.injective hc))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := (key _ _ hlt).1 (by simpa [hx] using hpq)
    simpa [LinExt.pos] using this
  · have h1 := (key _ _ hlt).not.1 (by simpa [hx] using hpq.le)
    simp only [Equiv.symm_apply_apply, not_lt] at h1
    refine lt_of_le_of_ne h1 fun hc => hpq.ne ?_
    exact x.at_inj.1 (y.1.symm.injective hc)

lemma code_mv (e : α ≃ Fin n) (k : Fin (n - 1)) (x : LinExt α) (h : mv k x ≠ x) :
    Applications.Products.Hamming (α := fun _ : Fin (n * n) => Bool) (code e x) (code e (mv k x)) := by
  have hf := mv_ne_iff.1 h
  have hne : e (x.at (lo k)) ≠ e (x.at (hi k)) := fun hc => lo_ne_hi k (x.at_inj.1 (e.injective hc))
  have hx : ∀ p, x.pos (x.at p) = p := fun p => x.1.symm_apply_apply p
  have hx' : ∀ c, x.at (x.pos c) = c := fun c => x.1.apply_symm_apply c
  -- a pair of labels whose order changes is the pair of the exchanged entries
  have key : ∀ a b : Fin n, a < b →
      ¬ (x.pos (e.symm a) < x.pos (e.symm b) ↔ (mv k x).pos (e.symm a) < (mv k x).pos (e.symm b)) →
      (x.pos (e.symm a) = lo k ∧ x.pos (e.symm b) = hi k) ∨ (x.pos (e.symm a) = hi k ∧ x.pos (e.symm b) = lo k) := by
    intro a b hab hc
    rw [pos_mv hf, pos_mv hf] at hc
    have s1 := swap_spec (lo k) (hi k) (x.pos (e.symm a))
    have s2 := swap_spec (lo k) (hi k) (x.pos (e.symm b))
    have hpne : x.pos (e.symm a) ≠ x.pos (e.symm b) := fun hc => hab.ne (e.symm.injective (x.1.symm.injective hc))
    simp only [Fin.ext_iff, Fin.lt_def, lo_val, hi_val, ne_eq] at *
    omega
  have conv : ∀ a p, x.pos (e.symm a) = p → a = e (x.at p) := fun a p h => by rw [← h, hx']; simp
  have hlh : lo k < hi k := by simp [Fin.lt_def, lo_val, hi_val]
  have mk : ∀ a b : Fin n, a < b → (x.pos (e.symm a) = lo k ∧ x.pos (e.symm b) = hi k) ∨
        (x.pos (e.symm a) = hi k ∧ x.pos (e.symm b) = lo k) →
      Applications.Products.Hamming (α := fun _ : Fin (n * n) => Bool) (code e x) (code e (mv k x)) := by
    intro a b hab hpq
    refine ⟨finProdFinEquiv (a, b), ?_, fun q hq => ?_⟩
    · simp only [code, Equiv.symm_apply_apply, hab, true_and, ne_eq, decide_eq_decide]
      rw [pos_mv hf, pos_mv hf]
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
        simp [hlh, hlh.le]
    · obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp only [code, Equiv.symm_apply_apply, decide_eq_decide]
      by_cases hcd : c < d
      · simp only [hcd, true_and]
        by_contra hc
        have h3 := key c d hcd fun hc' => hc hc'.symm
        apply hq
        have : c = a ∧ d = b := by
          rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · exact ⟨(conv _ _ h4).trans (conv _ _ h1).symm, (conv _ _ h5).trans (conv _ _ h2).symm⟩
          · have e1 := (conv _ _ h4).trans (conv _ _ h2).symm
            have e2 := (conv _ _ h5).trans (conv _ _ h1).symm
            rw [e1, e2] at hcd; exact absurd hcd (not_lt.2 hab.le)
          · have e1 := (conv _ _ h4).trans (conv _ _ h2).symm
            have e2 := (conv _ _ h5).trans (conv _ _ h1).symm
            rw [e1, e2] at hcd; exact absurd hcd (not_lt.2 hab.le)
          · exact ⟨(conv _ _ h4).trans (conv _ _ h1).symm, (conv _ _ h5).trans (conv _ _ h2).symm⟩
        rw [this.1, this.2]
      · simp only [hcd, false_and]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact mk _ _ hlt (Or.inl ⟨by simp [hx], by simp [hx]⟩)
  · exact mk _ _ hlt (Or.inr ⟨by simp [hx], by simp [hx]⟩)

lemma card_linExt_le : (Fintype.card (LinExt α) : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := by
  classical
  have h1 : Fintype.card (LinExt α) ≤ n ^ n := by
    have h2 : Fintype.card (LinExt α) ≤ Fintype.card (Fin n ≃ α) :=
      Fintype.card_le_of_injective (fun x : LinExt α => x.1) Subtype.val_injective
    rw [Fintype.card_equiv (Fintype.equivFin α).symm, Fintype.card_fin] at h2
    exact h2.trans (Nat.factorial_le_pow _)
  have h3 : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  calc (Fintype.card (LinExt α) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast h1
    _ ≤ Real.exp n ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _
    _ = Real.exp ((n : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **The system of linear extensions is good**, for `ε χ`, `ε = ± 1`. -/
theorem good (hn : 2 ≤ n) (e : α ≃ Fin n) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Good' (exSys α) Pairs (fun x => ε * chi e x) n where
  two_le := hn
  hm := by omega
  contr := contracts hn
  chi x := by rcases hε with h | h <;> rcases chi_cases e x with h' | h' <;> rw [h, h'] <;> norm_num
  flip i x h := by
    change ε * chi e (mv i x) = _
    rw [chi_mv e i x h]; ring
  inj := mv_inj
  size := card_linExt_le
  code := ⟨n * n, code e, code_inj e, code_mv e⟩

/-! ## Degree and graph -/

lemma free_iff {x : LinExt α} {k : Fin (n - 1)} :
    Free x k ↔ ¬ x.at (lo k) ≤ x.at (hi k) ∧ ¬ x.at (hi k) ≤ x.at (lo k) := by
  have hne : x.at (lo k) ≠ x.at (hi k) := fun h => lo_ne_hi k (x.at_inj.1 h)
  constructor
  · intro h
    exact ⟨fun h' => h (lt_of_le_of_ne h' hne), fun h' => x.not_gt k (lt_of_le_of_ne h' hne.symm)⟩
  · exact fun h h' => h.1 h'.le

/-- The degree is the number of jumps. -/
lemma deg_eq (x : LinExt α) : (exSys α).deg x = jumps x := by
  classical
  have e1 : (exSys α).deg x = ((univ.filter fun k => Free x k).card : ℝ) := by
    unfold LocalSys.deg LocalSys.av
    rw [card_filter]; push_cast
    refine sum_congr rfl fun k _ => ?_
    change (if mv k x = x then (0 : ℝ) else 1) = _
    by_cases h : Free x k
    · rw [if_pos h, if_neg (mv_ne_iff.2 h)]
    · rw [if_neg h, if_pos (mv_not_free h)]
  rw [e1]
  have e2 : {i : ℕ | ∃ h : i + 1 < n, ¬ x.1 ⟨i, by omega⟩ ≤ x.1 ⟨i + 1, h⟩ ∧ ¬ x.1 ⟨i + 1, h⟩ ≤ x.1 ⟨i, by omega⟩} =
      ((univ.filter fun k => Free x k).image fun k : Fin (n - 1) => (k : ℕ) : Finset ℕ) := by
    ext i
    simp only [Set.mem_setOf_eq, coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨⟨i, by omega⟩, free_iff.2 h', rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, free_iff.1 hk⟩
  unfold jumps
  rw [e2, Set.ncard_coe_finset, card_image_of_injective _ Fin.val_injective]

lemma swapAt_iff {x y : LinExt α} : (∃ i, SwapAt x y i) ↔ Mv (exSys α) x y := by
  constructor
  · rintro ⟨i, h, hy⟩
    set k : Fin (n - 1) := ⟨i, by omega⟩ with hk
    have hyx : ∀ p, y.at p = x.at (Equiv.swap (lo k) (hi k) p) := fun p => by
      change y.1 p = _; rw [hy]; rfl
    have hf : Free x k := by
      intro hc
      have h1 : y.at (hi k) < y.at (lo k) := by
        rw [hyx, hyx, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hc
      exact y.not_gt k h1
    have e : mv k x = y := LinExt.ext' fun p => by rw [mv_free hf, hyx]
    exact ⟨k, e, by rw [← e]; exact mv_ne_iff.2 hf⟩
  · rintro ⟨k, rfl, h⟩
    exact ⟨k, by omega, mv_val (mv_ne_iff.1 h)⟩

lemma Mv.symm {x y : LinExt α} (h : Mv (exSys α) x y) : Mv (exSys α) y x := by
  obtain ⟨k, rfl, h⟩ := h
  exact ⟨k, mv_mv k x, h.symm⟩

lemma adj_iff {x y : LinExt α} : (extGraph α).Adj x y ↔ Mv (exSys α) x y := by
  unfold extGraph
  rw [SimpleGraph.fromRel_adj, swapAt_iff, swapAt_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    obtain ⟨k, -, h'⟩ := id h
    exact ⟨h'.symm, Or.inl h⟩

/-! ## Parity -/

lemma chi_change (e e' : α ≃ Fin n) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x : LinExt α, chi e' x = ε * chi e x := by
  refine ⟨((Equiv.Perm.sign (e.symm.trans e') : ℤˣ) : ℤ), ?_, fun x => ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (e.symm.trans e')) with h | h <;> rw [h] <;> simp
  · unfold chi
    have : (x.1.trans e' : Equiv.Perm (Fin n)) = (e.symm.trans e' : Equiv.Perm (Fin n)) * (x.1.trans e) := by
      ext p; simp
    rw [this, Equiv.Perm.sign_mul]; push_cast; ring

lemma gap_cast : ((parityGap α : ℕ) : ℝ) = |∑ x : LinExt α, chi (Fintype.equivFin α) x| := by
  unfold parityGap chi
  rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl

/-- The parity gap does not depend on the labelling. -/
theorem parityGap_eq (e : α ≃ Fin n) : ((parityGap α : ℕ) : ℝ) = |∑ x : LinExt α, chi e x| := by
  obtain ⟨ε, hε, h⟩ := chi_change e (Fintype.equivFin α)
  rw [gap_cast, sum_congr rfl fun x _ => h x, ← mul_sum, abs_mul]
  rcases hε with h | h <;> rw [h] <;> simp

end Ruskey
