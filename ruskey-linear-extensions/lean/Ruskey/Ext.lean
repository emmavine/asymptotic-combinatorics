module

public import Ruskey.Poisson
public import Ruskey.Statement

/-!
# Linear extensions as a local system, and contraction of the lazy walk

`exSys α` is the system of the exchanges of consecutive entries. `contracts` is the path coupling argument of Bubley and
Dyer, with uniform choice of the position and the metric in which the exchange at position `k` costs
`(k + 1) (n - 1 - k)`.
-/

@[expose] public section

namespace Ruskey

open Finset

variable {α : Type} [Fintype α] [PartialOrder α]

local notation "n" => Fintype.card α

/-- Entry at position `k`. -/
def LinExt.at (x : LinExt α) (k : Fin n) : α := x.1 k

lemma LinExt.lt_of_lt (x : LinExt α) {i j : Fin n} (h : x.at i < x.at j) : i < j := x.2 i j h

lemma LinExt.at_inj (x : LinExt α) {i j : Fin n} : x.at i = x.at j ↔ i = j := x.1.injective.eq_iff

lemma LinExt.ext' {x y : LinExt α} (h : ∀ k, x.at k = y.at k) : x = y := Subtype.ext (Equiv.ext h)

/-- Position `k` and position `k + 1`, for an index of exchange. -/
def lo (k : Fin (n - 1)) : Fin n := ⟨k, by omega⟩
def hi (k : Fin (n - 1)) : Fin n := ⟨k + 1, by omega⟩

omit [PartialOrder α] in
lemma swap_spec (i j p : Fin n) :
    ((p : ℕ) = i ∧ ((Equiv.swap i j p : Fin n) : ℕ) = j) ∨ ((p : ℕ) = j ∧ ((Equiv.swap i j p : Fin n) : ℕ) = i) ∨
      ((p : ℕ) ≠ i ∧ (p : ℕ) ≠ j ∧ ((Equiv.swap i j p : Fin n) : ℕ) = p) := by
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, rfl⟩)

omit [PartialOrder α] in
lemma lo_val (k : Fin (n - 1)) : ((lo k : Fin n) : ℕ) = k := rfl
omit [PartialOrder α] in
lemma hi_val (k : Fin (n - 1)) : ((hi k : Fin n) : ℕ) = k + 1 := rfl

/-- The entries at positions `k` and `k + 1` are incomparable. -/
def Free (x : LinExt α) (k : Fin (n - 1)) : Prop :=
  ¬ x.at (lo k) < x.at (hi k)

lemma LinExt.not_gt (x : LinExt α) (k : Fin (n - 1)) : ¬ x.at (hi k) < x.at (lo k) := fun h => by
  have := x.lt_of_lt h
  simp only [lo, hi, Fin.lt_def] at this
  omega

/-- Exchange of the entries at positions `k` and `k + 1`. -/
def LinExt.exch (x : LinExt α) (k : Fin (n - 1)) (h : Free x k) : LinExt α :=
  ⟨(Equiv.swap (lo k) (hi k)).trans x.1, fun i j hij => by
    have h1 : Equiv.swap (lo k) (hi k) i < Equiv.swap (lo k) (hi k) j := x.2 _ _ hij
    have h3 : ¬ (Equiv.swap (lo k) (hi k) i = lo k ∧ Equiv.swap (lo k) (hi k) j = hi k) := by
      rintro ⟨e1, e2⟩
      apply h
      have : x.1 (Equiv.swap (lo k) (hi k) i) < x.1 (Equiv.swap (lo k) (hi k) j) := hij
      rwa [e1, e2] at this
    clear hij h
    have s1 := swap_spec (lo k) (hi k) i
    have s2 := swap_spec (lo k) (hi k) j
    rw [Fin.lt_def] at h1 ⊢
    rw [Fin.ext_iff, Fin.ext_iff] at h3
    simp only [lo_val, hi_val] at h1 h3 s1 s2
    omega⟩

lemma LinExt.exch_at (x : LinExt α) (k : Fin (n - 1)) (h : Free x k) (p : Fin n) :
    (x.exch k h).at p = x.at (Equiv.swap (lo k) (hi k) p) := rfl

open Classical in
/-- Exchange if possible. -/
noncomputable def mv (k : Fin (n - 1)) (x : LinExt α) : LinExt α := if h : Free x k then x.exch k h else x

lemma mv_free {k : Fin (n - 1)} {x : LinExt α} (h : Free x k) (p : Fin n) :
    (mv k x).at p = x.at (Equiv.swap (lo k) (hi k) p) := by
  unfold mv; rw [dif_pos h]; rfl

lemma mv_not_free {k : Fin (n - 1)} {x : LinExt α} (h : ¬ Free x k) : mv k x = x := by
  unfold mv; rw [dif_neg h]

omit [PartialOrder α] in
lemma lo_ne_hi (k : Fin (n - 1)) : lo k ≠ hi k := by
  simp [lo, hi, Fin.ext_iff]

lemma mv_ne_iff {k : Fin (n - 1)} {x : LinExt α} : mv k x ≠ x ↔ Free x k := by
  constructor
  · intro h
    by_contra hc
    exact h (mv_not_free hc)
  · intro h e
    have := mv_free h (lo k)
    rw [e, Equiv.swap_apply_left, x.at_inj] at this
    exact lo_ne_hi k this

lemma free_mv {k : Fin (n - 1)} {x : LinExt α} (h : Free x k) : Free (mv k x) k := by
  unfold Free
  rw [mv_free h, mv_free h, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact x.not_gt k

lemma mv_mv (k : Fin (n - 1)) (x : LinExt α) : mv k (mv k x) = x := by
  by_cases h : Free x k
  · refine LinExt.ext' fun p => ?_
    rw [mv_free (free_mv h), mv_free h, Equiv.swap_apply_self]
  · rw [mv_not_free h, mv_not_free h]

lemma mv_at_of_ne {k : Fin (n - 1)} (x : LinExt α) {p : Fin n} (h1 : p ≠ lo k) (h2 : p ≠ hi k) :
    (mv k x).at p = x.at p := by
  by_cases h : Free x k
  · rw [mv_free h, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [mv_not_free h]

lemma free_mv_far {k l : Fin (n - 1)} (hkl : Far 2 k l) (x : LinExt α) : Free (mv l x) k ↔ Free x k := by
  unfold Free
  rw [mv_at_of_ne x, mv_at_of_ne x] <;>
  · unfold Far at hkl
    simp only [ne_eq, Fin.ext_iff, lo, hi]
    omega

lemma mv_comm {k l : Fin (n - 1)} (hkl : Far 2 k l) (x : LinExt α) : mv k (mv l x) = mv l (mv k x) := by
  by_cases hk : Free x k
  · by_cases hl : Free x l
    · refine LinExt.ext' fun p => ?_
      rw [mv_free ((free_mv_far hkl x).2 hk), mv_free ((free_mv_far hkl.symm x).2 hl), mv_free hl, mv_free hk]
      congr 1
      unfold Far at hkl
      refine Fin.ext ?_
      have t0 := swap_spec (lo k) (hi k) p
      have u0 := swap_spec (lo l) (hi l) (Equiv.swap (lo k) (hi k) p)
      have t1 := swap_spec (lo l) (hi l) p
      have u1 := swap_spec (lo k) (hi k) (Equiv.swap (lo l) (hi l) p)
      simp only [lo_val, hi_val, Fin.lt_def] at *
      omega
    · rw [mv_not_free hl, mv_not_free fun h => hl ((free_mv_far hkl.symm x).1 h)]
  · rw [mv_not_free hk, mv_not_free fun h => hk ((free_mv_far hkl x).1 h)]

variable (α) in
/-- The local system of the exchanges. -/
noncomputable def exSys : LocalSys (n - 1) (LinExt α) where
  s := mv
  invol := mv_mv
  comm _ _ x h := mv_comm h x

/-! ## Transposition pairs -/

/-- `y` is `x` with the entries at positions `a < b` exchanged. -/
def Tr (x y : LinExt α) (a b : Fin n) : Prop := a < b ∧ ∀ p, y.at p = x.at (Equiv.swap a b p)

lemma Tr.symm {x y : LinExt α} {a b : Fin n} (h : Tr x y a b) : Tr y x a b :=
  ⟨h.1, fun p => by rw [h.2, Equiv.swap_apply_self]⟩

lemma tr_mv {k : Fin (n - 1)} {x : LinExt α} (h : Free x k) : Tr x (mv k x) (lo k) (hi k) :=
  ⟨by simp [lo, hi, Fin.lt_def], mv_free h⟩

/-- Entries between the two exchanged ones are incomparable to both. -/
lemma Tr.incomp {x y : LinExt α} {a b : Fin n} (h : Tr x y a b) {c : Fin n} (h1 : a < c) (h2 : c ≤ b) :
    ¬ x.at a < x.at c := fun hc => by
  have e1 : x.at a = y.at b := by rw [h.2, Equiv.swap_apply_right]
  rcases h2.eq_or_lt with rfl | h2
  · have e2 : x.at c = y.at a := by rw [h.2, Equiv.swap_apply_left]
    rw [e1, e2] at hc
    exact absurd (y.lt_of_lt hc) (not_lt.2 h1.le)
  · have e2 : x.at c = y.at c := by rw [h.2, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne]
    rw [e1, e2] at hc
    exact absurd (y.lt_of_lt hc) (not_lt.2 h2.le)

lemma Tr.incomp' {x y : LinExt α} {a b : Fin n} (h : Tr x y a b) {c : Fin n} (h1 : a ≤ c) (h2 : c < b) :
    ¬ x.at c < x.at b := fun hc => by
  have e1 : x.at b = y.at a := by rw [h.2, Equiv.swap_apply_left]
  rcases h1.eq_or_lt with rfl | h1
  · have e2 : x.at a = y.at b := by rw [h.2, Equiv.swap_apply_right]
    rw [e1, e2] at hc
    exact absurd (y.lt_of_lt hc) (not_lt.2 h2.le)
  · have e2 : x.at c = y.at c := by rw [h.2, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne]
    rw [e1, e2] at hc
    exact absurd (y.lt_of_lt hc) (not_lt.2 h1.le)

/-- Exchange far from the two positions. -/
lemma Tr.mv_far {x y : LinExt α} {a b : Fin n} (h : Tr x y a b) {k : Fin (n - 1)}
    (h1 : (k : ℕ) + 1 ≠ a) (h2 : (k : ℕ) ≠ a) (h3 : (k : ℕ) + 1 ≠ b) (h4 : (k : ℕ) ≠ b) :
    Tr (mv k x) (mv k y) a b := by
  have hf : Free y k ↔ Free x k := by
    unfold Free
    rw [h.2, h.2, Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne] <;>
      simp only [ne_eq, Fin.ext_iff, lo, hi] <;> omega
  by_cases hx : Free x k
  · refine ⟨h.1, fun p => ?_⟩
    rw [mv_free (hf.2 hx), mv_free hx, h.2]
    congr 1
    refine Fin.ext ?_
    have t0 := swap_spec (lo k) (hi k) p
    have u0 := swap_spec a b (Equiv.swap (lo k) (hi k) p)
    have t1 := swap_spec a b p
    have u1 := swap_spec (lo k) (hi k) (Equiv.swap a b p)
    simp only [lo_val, hi_val, Fin.lt_def] at *
    omega
  · rw [mv_not_free hx, mv_not_free fun hc => hx (hf.1 hc)]
    exact h

/-- Exchange of two adjacent positions which are the transposed ones. -/
lemma Tr.mv_adj {x y : LinExt α} {a b : Fin n} (h : Tr x y a b) {k : Fin (n - 1)}
    (h1 : (k : ℕ) = a) (h2 : (k : ℕ) + 1 = b) : mv k x = y ∧ mv k y = x := by
  have ea : a = lo k := Fin.ext h1.symm
  have eb : b = hi k := Fin.ext h2.symm
  subst ea eb
  have hx : Free x k := h.incomp h.1 le_rfl
  have hy : Free y k := h.symm.incomp h.1 le_rfl
  exact ⟨LinExt.ext' fun p => by rw [mv_free hx, h.2], LinExt.ext' fun p => by rw [mv_free hy, h.symm.2]⟩

/-- Exchange at the left end, inwards. -/
lemma Tr.mv_left_in {x y : LinExt α} {a b : Fin n} (h : Tr x y a b) {k : Fin (n - 1)}
    (h1 : (k : ℕ) = a) (h2 : (k : ℕ) + 1 < b) : Tr (mv k x) (mv k y) (hi k) b := by
  have ea : a = lo k := Fin.ext h1.symm
  subst ea
  have hlt : lo k < hi k := by simp [lo, hi, Fin.lt_def]
  have hb : hi k < b := by simpa [hi, Fin.lt_def] using h2
  have hx : Free x k := h.incomp hlt hb.le
  have hy : Free y k := h.symm.incomp hlt hb.le
  refine ⟨hb, fun p => ?_⟩
  rw [mv_free hx, mv_free hy, h.2]
  congr 1
  refine Fin.ext ?_
  have t0 := swap_spec (lo k) (hi k) p
  have u0 := swap_spec (lo k) b (Equiv.swap (lo k) (hi k) p)
  have t1 := swap_spec (hi k) b p
  have u1 := swap_spec (lo k) (hi k) (Equiv.swap (hi k) b p)
  simp only [lo_val, hi_val, Fin.lt_def] at *
  omega

/-- Exchange at the right end, inwards. -/
lemma Tr.mv_right_in {x y : LinExt α} {a b : Fin n} (h : Tr x y a b) {k : Fin (n - 1)}
    (h1 : (k : ℕ) + 1 = b) (h2 : (a : ℕ) < k) : Tr (mv k x) (mv k y) a (lo k) := by
  have eb : b = hi k := Fin.ext h1.symm
  subst eb
  have hlt : lo k < hi k := by simp [lo, hi, Fin.lt_def]
  have ha : a < lo k := by simpa [lo, Fin.lt_def] using h2
  have hx : Free x k := h.incomp' ha.le hlt
  have hy : Free y k := h.symm.incomp' ha.le hlt
  refine ⟨ha, fun p => ?_⟩
  rw [mv_free hx, mv_free hy, h.2]
  congr 1
  refine Fin.ext ?_
  have t0 := swap_spec (lo k) (hi k) p
  have u0 := swap_spec a (hi k) (Equiv.swap (lo k) (hi k) p)
  have t1 := swap_spec a (lo k) p
  have u1 := swap_spec (lo k) (hi k) (Equiv.swap a (lo k) p)
  simp only [lo_val, hi_val, Fin.lt_def] at *
  omega

/-- Exchange at the left end, outwards, possible in both. -/
lemma Tr.mv_left_out {x y : LinExt α} {a b : Fin n} (h : Tr x y a b) {k : Fin (n - 1)}
    (h1 : (k : ℕ) + 1 = a) (hx : Free x k) (hy : Free y k) : Tr (mv k x) (mv k y) (lo k) b := by
  have ea : a = hi k := Fin.ext h1.symm
  subst ea
  have hb := h.1
  refine ⟨by simp only [Fin.lt_def, lo, hi] at *; omega, fun p => ?_⟩
  rw [mv_free hx, mv_free hy, h.2]
  congr 1
  refine Fin.ext ?_
  have t0 := swap_spec (lo k) (hi k) p
  have u0 := swap_spec (hi k) b (Equiv.swap (lo k) (hi k) p)
  have t1 := swap_spec (lo k) b p
  have u1 := swap_spec (lo k) (hi k) (Equiv.swap (lo k) b p)
  simp only [lo_val, hi_val, Fin.lt_def] at *
  omega

/-- Exchange at the right end, outwards, possible in both. -/
lemma Tr.mv_right_out {x y : LinExt α} {a b : Fin n} (h : Tr x y a b) {k : Fin (n - 1)}
    (h1 : (k : ℕ) = b) (hx : Free x k) (hy : Free y k) : Tr (mv k x) (mv k y) a (hi k) := by
  have eb : b = lo k := Fin.ext h1.symm
  subst eb
  have hb := h.1
  refine ⟨by simp only [Fin.lt_def, lo, hi] at *; omega, fun p => ?_⟩
  rw [mv_free hx, mv_free hy, h.2]
  congr 1
  refine Fin.ext ?_
  have t0 := swap_spec (lo k) (hi k) p
  have u0 := swap_spec a (lo k) (Equiv.swap (lo k) (hi k) p)
  have t1 := swap_spec a (hi k) p
  have u1 := swap_spec (lo k) (hi k) (Equiv.swap a (hi k) p)
  simp only [lo_val, hi_val, Fin.lt_def] at *
  omega

/-! ## Connectedness -/

lemma conn (f : LinExt α → ℝ) (hf : ∀ i x, f (mv i x) = f x) (x y : LinExt α) : f x = f y := by
  classical
  -- in the class of `x`, take the element closest to `y`
  set rk : α → ℕ := fun c => (y.1.symm c : ℕ) with hrk
  set Φ : LinExt α → ℤ := fun z => ∑ p : Fin n, (p : ℤ) * rk (z.at p) with hΦ
  obtain ⟨z, hz, hmax⟩ := exists_max_image (univ.filter fun z => f z = f x) Φ ⟨x, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hz hmax
  have hstep : ∀ k : Fin (n - 1), rk (z.at (lo k)) < rk (z.at (hi k)) := by
    intro k
    by_contra hc
    push Not at hc
    have hne : rk (z.at (hi k)) ≠ rk (z.at (lo k)) := by
      intro e
      have h1 : z.at (hi k) = z.at (lo k) := y.1.symm.injective (Fin.ext e)
      exact lo_ne_hi k (z.at_inj.1 h1).symm
    have hlt : rk (z.at (hi k)) < rk (z.at (lo k)) := lt_of_le_of_ne hc hne
    have hfree : Free z k := by
      intro hc'
      have h2 : y.at (y.1.symm (z.at (lo k))) < y.at (y.1.symm (z.at (hi k))) := by
        change y.1 _ < y.1 _
        simpa using hc'
      have h3 := y.lt_of_lt h2
      simp only [hrk] at hlt
      rw [Fin.lt_def] at h3
      omega
    have h4 := hmax (mv k z) (by rw [hf]; exact hz)
    have h5 : Φ (mv k z) = ∑ p : Fin n, ((Equiv.swap (lo k) (hi k) p : Fin n) : ℤ) * rk (z.at p) := by
      simp only [hΦ]
      rw [← Equiv.sum_comp (Equiv.swap (lo k) (hi k))]
      refine sum_congr rfl fun p _ => ?_
      rw [mv_free hfree, Equiv.swap_apply_self]
    have h6 : Φ (mv k z) - Φ z = rk (z.at (lo k)) - rk (z.at (hi k)) := by
      rw [h5]
      simp only [hΦ]
      rw [← sum_sub_distrib]
      rw [Fintype.sum_eq_add (lo k) (hi k) (lo_ne_hi k)]
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        simp only [lo, hi]; push_cast; ring
      · rintro p ⟨h7, h8⟩
        rw [Equiv.swap_apply_of_ne_of_ne h7 h8]; ring
    omega
  have hmono : StrictMono fun p : Fin n => (y.1.symm (z.at p)) := by
    intro p q hpq
    have : ∀ d : ℕ, ∀ p q : Fin n, (q : ℕ) = p + d + 1 → rk (z.at p) < rk (z.at q) := by
      intro d
      induction d with
      | zero =>
        intro p q h
        have := hstep ⟨p, by omega⟩
        have e : q = hi ⟨p, by omega⟩ := Fin.ext h
        rw [e]; exact this
      | succ d ih =>
        intro p q h
        have h1 := ih p ⟨p + d + 1, by omega⟩ rfl
        have h2 := hstep ⟨p + d + 1, by omega⟩
        refine h1.trans ?_
        have e : q = hi ⟨p + d + 1, by omega⟩ := Fin.ext h
        exact lt_of_lt_of_eq h2 (congrArg (fun q => rk (z.at q)) e.symm)
    exact this (q - p - 1) p q (by rw [Fin.lt_def] at hpq; omega)
  have hid : (fun p : Fin n => (y.1.symm (z.at p))) = id := by
    refine (StrictMono.range_inj hmono strictMono_id).1 ?_
    rw [Set.range_id]
    exact (z.1.trans y.1.symm).surjective.range_eq
  have hzy : z = y := by
    refine LinExt.ext' fun p => ?_
    have := congrFun hid p
    simp only [id] at this
    change z.at p = y.1 p
    exact (Equiv.symm_apply_eq _).1 this
  rw [← hz, hzy]

/-! ## Contraction -/

/-- Cost of the exchange at position `k`. -/
noncomputable def cost (N k : ℕ) : ℝ := (k + 1) * ((N : ℝ) - 1 - k)

/-- Cost of the transposition of the positions `a < b`. -/
noncomputable def dist (N a b : ℕ) : ℝ := ∑ k ∈ Ico a b, cost N k

lemma cost_ge {N k : ℕ} (h : k + 1 < N) : 1 ≤ cost N k := by
  have h1 : ((k : ℝ) + 1) + 1 ≤ N := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold cost
  nlinarith

lemma cost_le {N k : ℕ} (h : k + 1 < N) : cost N k ≤ (N : ℝ) ^ 2 := by
  have h1 : ((k : ℝ) + 1) + 1 ≤ N := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold cost
  nlinarith

lemma dist_left {N a b : ℕ} (h : a < b) : dist N a b = cost N a + dist N (a + 1) b := by
  unfold dist; rw [← sum_Ioo_add_eq_sum_Ico h, add_comm]; rfl

lemma dist_right {N a b : ℕ} (h : a ≤ b) : dist N a (b + 1) = dist N a b + cost N b := sum_Ico_succ_top h _

lemma dist_ge {N a b : ℕ} (h : a < b) (hb : b < N) : 1 ≤ dist N a b := by
  rw [dist_left h]
  have h1 := cost_ge (N := N) (k := a) (by omega)
  have : 0 ≤ dist N (a + 1) b := sum_nonneg fun k hk => by
    rw [mem_Ico] at hk; linarith [cost_ge (N := N) (k := k) (by omega)]
  linarith

lemma dist_le {N a b : ℕ} (h : a ≤ b) (hb : b < N) : dist N a b ≤ ((b : ℝ) - a) * (N : ℝ) ^ 2 := by
  unfold dist
  refine (sum_le_card_nsmul _ _ ((N : ℝ) ^ 2) fun k hk => ?_).trans_eq ?_
  · rw [mem_Ico] at hk; exact cost_le (by omega)
  · rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h]

/-- The pairs of extensions which differ by a transposition. -/
def Pairs (x y : LinExt α) (d : ℝ) : Prop := ∃ a b : Fin n, Tr x y a b ∧ d = dist n a b

/-- Bound for the contribution of the move `k`. -/
noncomputable def bdk (N a b k : ℕ) : ℝ :=
  2 * dist N a b - (if k = a then cost N a else 0) - (if k + 1 = b then cost N (b - 1) else 0) +
    (if k + 1 = a then cost N (a - 1) else 0) + (if k = b then cost N b else 0)

lemma move_bound {f : LinExt α → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : LocalSys.Lip Pairs f L) {x y : LinExt α}
    {a b : Fin n} (h : Tr x y a b) (k : Fin (n - 1)) :
    |(f x + f (mv k x)) - (f y + f (mv k y))| ≤ L * bdk n a b k := by
  have hab : (a : ℕ) < b := h.1
  have h0 : |f x - f y| ≤ L * dist n a b := hf x y _ ⟨a, b, h, rfl⟩
  have tri : ∀ B, |f (mv k x) - f (mv k y)| ≤ L * B →
      |(f x + f (mv k x)) - (f y + f (mv k y))| ≤ L * (dist n a b + B) := fun B hB => by
    have e : (f x + f (mv k x)) - (f y + f (mv k y)) = (f x - f y) + (f (mv k x) - f (mv k y)) := by ring
    rw [e, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h0 hB)
  have one : ∀ z : LinExt α, Free z k → |f z - f (mv k z)| ≤ L * cost n k := fun z hz => by
    have := hf z (mv k z) _ ⟨_, _, tr_mv hz, rfl⟩
    simpa [dist, lo_val, hi_val] using this
  have hk : (k : ℕ) + 1 < n := by omega
  have hc0 : 0 ≤ L * cost n k := mul_nonneg hL (by linarith [cost_ge hk])
  by_cases h1 : (k : ℕ) = a
  · by_cases h2 : (k : ℕ) + 1 = b
    · obtain ⟨e1, e2⟩ := h.mv_adj h1 h2
      have e3 : bdk n a b k = 0 := by
        have e4 : (b : ℕ) = a + 1 := by omega
        unfold bdk
        rw [if_pos h1, if_pos h2, if_neg (by omega), if_neg (by omega), e4]
        simp [dist]; ring
      rw [e1, e2, e3]
      have : f x + f y - (f y + f x) = 0 := by ring
      rw [this]; simp
    · have ht := h.mv_left_in h1 (by omega)
      have := tri _ (hf _ _ _ ⟨_, _, ht, rfl⟩)
      refine this.trans_eq ?_
      unfold bdk
      rw [if_pos h1, if_neg h2, if_neg (by omega), if_neg (by omega), hi_val, h1]
      rw [dist_left hab]; ring
  by_cases h2 : (k : ℕ) + 1 = b
  · have ht := h.mv_right_in h2 (by omega)
    have := tri _ (hf _ _ _ ⟨_, _, ht, rfl⟩)
    refine this.trans_eq ?_
    unfold bdk
    rw [if_neg h1, if_pos h2, if_neg (by omega), if_neg (by omega), lo_val]
    have e : (b : ℕ) = k + 1 := h2.symm
    rw [e, Nat.add_sub_cancel, dist_right (by omega)]; ring
  have out : (∀ hx : Free x k, ∀ hy : Free y k, |f (mv k x) - f (mv k y)| ≤ L * (dist n a b + cost n k)) →
      |(f x + f (mv k x)) - (f y + f (mv k y))| ≤ L * (dist n a b + (dist n a b + cost n k)) := by
    intro hh
    refine tri _ ?_
    by_cases hx : Free x k
    · by_cases hy : Free y k
      · exact hh hx hy
      · rw [mv_not_free hy, mul_add, add_comm]
        have e : f (mv k x) - f y = -(f x - f (mv k x)) + (f x - f y) := by ring
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact one x hx) h0)
    · by_cases hy : Free y k
      · rw [mv_not_free hx, mul_add]
        have e : f x - f (mv k y) = (f x - f y) + (f y - f (mv k y)) := by ring
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add h0 (one y hy))
      · rw [mv_not_free hx, mv_not_free hy, mul_add]; linarith
  by_cases h3 : (k : ℕ) + 1 = a
  · refine (out fun hx hy => ?_).trans_eq ?_
    · refine (hf _ _ _ ⟨_, _, h.mv_left_out h3 hx hy, rfl⟩).trans_eq ?_
      rw [lo_val, dist_left (by omega : (k : ℕ) < b), h3]; ring
    · unfold bdk
      rw [if_neg h1, if_neg h2, if_pos h3, if_neg (by omega)]
      rw [← h3, Nat.add_sub_cancel]; ring
  by_cases h4 : (k : ℕ) = b
  · refine (out fun hx hy => ?_).trans_eq ?_
    · refine (hf _ _ _ ⟨_, _, h.mv_right_out h4 hx hy, rfl⟩).trans_eq ?_
      rw [hi_val, dist_right (by omega : (a : ℕ) ≤ k), h4]
    · unfold bdk
      rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, ← h4]; ring
  · have := tri _ (hf _ _ _ ⟨_, _, h.mv_far h3 h1 h2 h4, rfl⟩)
    refine this.trans_eq ?_
    unfold bdk
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring

lemma sum_ite_fin (M c : ℕ) (v : ℝ) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ k, P k ↔ k = c) :
    ∑ k : Fin M, (if P k then v else 0) = if c < M then v else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if P k then v else 0) M]
  simp only [hP, sum_ite_eq', mem_range]

lemma sum_bdk {N a b : ℕ} (hab : a < b) (hb : b < N) :
    ∑ k : Fin (N - 1), bdk N a b k = 2 * ((N : ℝ) - 1) * dist N a b - 2 * ((b : ℝ) - a) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  unfold bdk
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  rw [sum_ite_fin (N - 1) a _ (fun k => k = a) (fun k => Iff.rfl),
    sum_ite_fin (N - 1) c _ (fun k => k + 1 = c + 1) (fun k => by omega),
    sum_ite_fin (N - 1) (c + 1) _ (fun k => k = c + 1) (fun k => Iff.rfl)]
  have e1 : ∑ k : Fin (N - 1), (if (k : ℕ) + 1 = a then cost N (a - 1) else 0) = a * ((N : ℝ) - a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [sum_ite_fin (N - 1) a' _ (fun k => k + 1 = a' + 1) (fun k => by omega), if_pos (by omega)]
      simp only [cost, Nat.add_sub_cancel]; push_cast; ring
  have e2 : (if c + 1 < N - 1 then cost N (c + 1) else 0) = cost N (c + 1) := by
    split_ifs with h
    · rfl
    · have : N = c + 2 := by omega
      subst this
      simp only [cost]; push_cast; ring
  rw [e1, e2, if_pos (by omega), if_pos (by omega), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ N)]
  simp only [cost, Nat.add_sub_cancel]; push_cast; ring

/-- **Contraction** of the lazy walk on linear extensions, with rate `n ^ (-3)`. -/
theorem contracts (hn : 2 ≤ n) : (exSys α).Contracts Pairs (1 / (n : ℝ) ^ 3) ((n : ℝ) ^ 2) where
  pos := by positivity
  le_one := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_le_one_of_le₀ (one_le_pow₀ this) (by positivity)
  m_pos := by omega
  M_nonneg := by positivity
  one_le := by
    rintro x y d ⟨a, b, h, rfl⟩
    exact dist_ge h.1 b.2
  contract := by
    rintro f L hL hf x y d ⟨a, b, h, rfl⟩
    have hab : (a : ℕ) < b := h.1
    have hm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have e : (exSys α).P f x - (exSys α).P f y =
        (∑ k, ((f x + f (mv k x)) - (f y + f (mv k y)))) / (2 * ((n : ℝ) - 1)) := by
      unfold LocalSys.P
      rw [sum_sub_distrib, sub_div, hm]; rfl
    have h1 : |∑ k, ((f x + f (mv k x)) - (f y + f (mv k y)))| ≤
        L * (2 * ((n : ℝ) - 1) * dist n a b - 2 * ((b : ℝ) - a)) := by
      rw [← sum_bdk hab b.2, mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => move_bound hL hf h k)
    rw [e, abs_div, abs_of_pos (by linarith : 0 < 2 * ((n : ℝ) - 1)), div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have h2 := dist_le hab.le b.2
    have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 (by exact_mod_cast hab)
    -- `(n - 1) * dist ≤ n ^ 3 * (b - a)`
    have h3 : 1 / (n : ℝ) ^ 3 * (((n : ℝ) - 1) * dist n a b) ≤ (b : ℝ) - a := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ (n : ℝ) - 1)
      refine h4.trans ?_
      have : 0 ≤ ((b : ℝ) - a) * (n : ℝ) ^ 2 := by positivity
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h3 hL
    nlinarith
  move := by
    intro i x hx
    refine ⟨_, ⟨_, _, tr_mv (mv_ne_iff.1 hx), rfl⟩, ?_⟩
    have : dist n (lo i : Fin n) (hi i : Fin n) = cost n i := by simp [dist, lo_val, hi_val]
    rw [this]
    exact cost_le (by omega)
  conn := conn

end Ruskey
