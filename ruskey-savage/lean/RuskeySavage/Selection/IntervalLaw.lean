module

public import RuskeySavage.Selection.Marginal

@[expose] public section

/-!
# The law of the intervals (the interval theorem)

Positions `Fin N` are grouped in consecutive blocks (`blk` is monotone); `Pi` is a probability on
configurations, of which only the marginals of the single blocks are used. Some pairs of letters are
forbidden between a position read leftwards (`isE`) in a lower block and a position read rightwards (`isO`)
in a higher block, the relation `Γ` reading only the strict interior. `Qn n a` is the law of the positions
`[a, a + n)`, built by increasing length.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Combined.Draw

open Finset

variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- The data of the interval law. -/
structure IData (N : ℕ) (A : Type*) where
  blk : Fin N → ℕ
  Pi : (Fin N → A) → ℝ
  isE : Fin N → Prop
  isO : Fin N → Prop
  G : Fin N → Fin N → (Fin N → A) → Finset (A × A)

namespace IData

variable (D : IData N A)

/-- First position after the block of `i`. -/
def bEnd (i : Fin N) : ℕ := (univ.filter fun k => D.blk k ≤ D.blk i).card

/-- First position of the block of `j`. -/
def bStart (j : Fin N) : ℕ := (univ.filter fun k => D.blk k < D.blk j).card

/-- The positions of the block of `i`. -/
def blockOf (i : Fin N) : Finset (Fin N) := univ.filter fun k => D.blk k = D.blk i

/-- Every block of `ω` has positive mass. -/
def Possible (ω : Fin N → A) : Prop := ∀ i, 0 < marg (D.blockOf i) D.Pi ω

/-- Local probability of the letter at `i`, knowing the positions to its right in its block. -/
noncomputable def pR (i : Fin N) (ω : Fin N → A) : ℝ :=
  marg (ivl i.val (D.bEnd i)) D.Pi ω / marg (ivl (i.val + 1) (D.bEnd i)) D.Pi ω

/-- Local probability of the letter at `j`, knowing the positions to its left in its block. -/
noncomputable def pL (j : Fin N) (ω : Fin N → A) : ℝ :=
  marg (ivl (D.bStart j) (j.val + 1)) D.Pi ω / marg (ivl (D.bStart j) j.val) D.Pi ω

/-- Total mass of the forbidden partners of the letter at `i` among the positions before `b`. -/
noncomputable def SR (i : Fin N) (b : ℕ) (ω : Fin N → A) : ℝ :=
  ∑ j ∈ ivl (i.val + 1) b, ∑ g, if (ω i, g) ∈ D.G i j ω then D.pL j (Function.update ω j g) else 0

/-- Total mass of the forbidden partners of the letter at `j` among the positions from `a` on. -/
noncomputable def SL (a : ℕ) (j : Fin N) (ω : Fin N → A) : ℝ :=
  ∑ i ∈ ivl a j.val, ∑ h, if (h, ω j) ∈ D.G i j ω then D.pR i (Function.update ω i h) else 0

/-- The hypotheses of the interval theorem, with `ε = 1/1000`. -/
structure Good : Prop where
  mono : Monotone D.blk
  Pi_nonneg : ∀ ω, 0 ≤ D.Pi ω
  Pi_sum : ∑ ω, D.Pi ω = 1
  G_dep : ∀ i j, Dep (ivl (i.val + 1) j.val) (D.G i j)
  G_mem : ∀ i j ω h g, (h, g) ∈ D.G i j ω → h ≠ 0 ∧ g ≠ 0 ∧ D.isE i ∧ D.isO j ∧ D.blk i < D.blk j
  sumR : ∀ i, D.isE i → ∀ ω, D.Possible ω →
    ∑ h ∈ univ.erase 0, D.pR i (Function.update ω i h) ≤ 1 / 1000
  sumL : ∀ j, D.isO j → ∀ ω, D.Possible ω →
    ∑ g ∈ univ.erase 0, D.pL j (Function.update ω j g) ≤ 1 / 1000
  dangerR : ∀ ω, D.Possible ω → ∀ i h, h ≠ 0 →
    ∑ j, ∑ g, (if (h, g) ∈ D.G i j ω then D.pL j (Function.update ω j g) else 0) ≤ 1 / 1000
  dangerL : ∀ ω, D.Possible ω → ∀ j g, g ≠ 0 →
    ∑ i, ∑ h, (if (h, g) ∈ D.G i j ω then D.pR i (Function.update ω i h) else 0) ≤ 1 / 1000

/-- `[a, b)` lies in one block. -/
def OneBlock (a b : ℕ) : Prop := ∀ i j : Fin N, i ∈ ivl a b → j ∈ ivl a b → D.blk i = D.blk j

end IData

/-! ## The coupling of the two ends -/

/-- Indicator of an equality. -/
def ind (x y : A) : ℝ := if x = y then 1 else 0

/-- The coupling of `α` and `β` that cancels the pairs of `G` and keeps the marginals. -/
def kap (α β : A → ℝ) (G : Finset (A × A)) (h g : A) : ℝ :=
  α h * β g - ∑ p ∈ G, α p.1 * β p.2 * (ind h p.1 - ind h 0) * (ind g p.2 - ind g 0)

lemma sum_ind (y : A) : ∑ x, ind x y = 1 := by simp [ind]

lemma sum_ind_sub (y : A) : ∑ x, (ind x y - ind x 0) = 0 := by
  rw [sum_sub_distrib, sum_ind, sum_ind, sub_self]

lemma sum_kap_left {α β : A → ℝ} (hα : ∑ h, α h = 1) (G : Finset (A × A)) (g : A) :
    ∑ h, kap α β G h g = β g := by
  unfold kap
  rw [sum_sub_distrib, ← sum_mul, hα, one_mul, sum_comm]
  refine sub_eq_self.2 (sum_eq_zero fun p _ => ?_)
  rw [← sum_mul, ← mul_sum, sum_ind_sub, mul_zero, zero_mul]

lemma sum_kap_right {α β : A → ℝ} (hβ : ∑ g, β g = 1) (G : Finset (A × A)) (h : A) :
    ∑ g, kap α β G h g = α h := by
  unfold kap
  rw [sum_sub_distrib, ← mul_sum, hβ, mul_one, sum_comm]
  refine sub_eq_self.2 (sum_eq_zero fun p _ => ?_)
  rw [← mul_sum, sum_ind_sub, mul_zero]

lemma kap_empty (α β : A → ℝ) (h g : A) : kap α β ∅ h g = α h * β g := by simp [kap]

section KapCases

variable {α β : A → ℝ} {G : Finset (A × A)} (hG : ∀ p ∈ G, p.1 ≠ 0 ∧ p.2 ≠ 0)
include hG

lemma kap_nz {h g : A} (hh : h ≠ 0) (hg : g ≠ 0) :
    kap α β G h g = if (h, g) ∈ G then 0 else α h * β g := by
  have : ∑ p ∈ G, α p.1 * β p.2 * (ind h p.1 - ind h 0) * (ind g p.2 - ind g 0) =
      if (h, g) ∈ G then α h * β g else 0 := by
    rw [← sum_ite_eq G (h, g) (fun p => α p.1 * β p.2)]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨x, y⟩ := p
    by_cases h1 : h = x <;> by_cases h2 : g = y
    · subst h1 h2; simp [ind, hh, hg]
    all_goals simp [ind, hh, hg, h1, h2, Prod.ext_iff]
  unfold kap; rw [this]; split_ifs <;> ring

lemma kap_nz_z {h : A} (hh : h ≠ 0) :
    kap α β G h 0 = α h * β 0 + ∑ g, if (h, g) ∈ G then α h * β g else 0 := by
  have : ∑ p ∈ G, α p.1 * β p.2 * (ind h p.1 - ind h 0) * (ind 0 p.2 - ind (0 : A) 0) =
      -∑ g, if (h, g) ∈ G then α h * β g else 0 := by
    have e : ∑ g, (if (h, g) ∈ G then α h * β g else 0) =
        ∑ p ∈ G, if p.1 = h then α p.1 * β p.2 else 0 := by
      rw [← sum_filter, ← sum_filter]
      refine sum_bij (fun g _ => (h, g)) ?_ ?_ ?_ ?_
      · intro g hg; simp at hg ⊢; exact hg
      · intro a _ b _ e; exact (Prod.ext_iff.1 e).2
      · rintro ⟨x, y⟩ hp
        rw [mem_filter] at hp
        obtain ⟨hp, rfl⟩ := hp
        exact ⟨y, by simpa using hp, rfl⟩
      · intro g _; rfl
    rw [e, ← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h2 : (0 : A) ≠ p.2 := (hG p hp).2.symm
    by_cases h1 : h = p.1
    · subst h1; simp [ind, hh, h2]
    · simp [ind, hh, h1, Ne.symm h1, h2]
  unfold kap; linear_combination (-1 : ℝ) * this

lemma kap_z_nz {g : A} (hg : g ≠ 0) :
    kap α β G 0 g = α 0 * β g + ∑ h, if (h, g) ∈ G then α h * β g else 0 := by
  have : ∑ p ∈ G, α p.1 * β p.2 * (ind 0 p.1 - ind (0 : A) 0) * (ind g p.2 - ind g 0) =
      -∑ h, if (h, g) ∈ G then α h * β g else 0 := by
    have e : ∑ h, (if (h, g) ∈ G then α h * β g else 0) =
        ∑ p ∈ G, if p.2 = g then α p.1 * β p.2 else 0 := by
      rw [← sum_filter, ← sum_filter]
      refine sum_bij (fun h _ => (h, g)) ?_ ?_ ?_ ?_
      · intro h hh; simp at hh ⊢; exact hh
      · intro a _ b _ e; exact (Prod.ext_iff.1 e).1
      · rintro ⟨x, y⟩ hp
        rw [mem_filter] at hp
        obtain ⟨hp, rfl⟩ := hp
        exact ⟨x, by simpa using hp, rfl⟩
      · intro h _; rfl
    rw [e, ← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h1 : (0 : A) ≠ p.1 := (hG p hp).1.symm
    by_cases h2 : g = p.2
    · subst h2; simp [ind, hg, h1]
    · simp [ind, hg, h2, Ne.symm h2, h1]
  unfold kap; linear_combination (-1 : ℝ) * this

lemma kap_z_z : kap α β G 0 0 = α 0 * β 0 - ∑ p ∈ G, α p.1 * β p.2 := by
  unfold kap
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have h1 : (0 : A) ≠ p.1 := (hG p hp).1.symm
  have h2 : (0 : A) ≠ p.2 := (hG p hp).2.symm
  simp [ind, h1, h2]

lemma kap_nonneg (hα0 : ∀ h, 0 ≤ α h) (hβ0 : ∀ g, 0 ≤ β g) (hα : ∑ h, α h = 1)
    (hβ : ∑ g, β g = 1)
    (small : G.Nonempty → (∑ h ∈ univ.erase 0, α h ≤ 1 / 500) ∧ ∑ g ∈ univ.erase 0, β g ≤ 1 / 500)
    (h g : A) : 0 ≤ kap α β G h g := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · rw [kap_empty]; exact mul_nonneg (hα0 _) (hβ0 _)
  obtain ⟨sα, sβ⟩ := small hne
  by_cases hh : h = 0 <;> by_cases hg : g = 0
  · subst hh hg
    rw [kap_z_z hG]
    have eα := add_sum_erase univ α (mem_univ (0 : A))
    have eβ := add_sum_erase univ β (mem_univ (0 : A))
    have h1 : ∑ p ∈ G, α p.1 * β p.2 ≤
        (∑ h ∈ univ.erase 0, α h) * ∑ g ∈ univ.erase 0, β g := by
      rw [sum_mul_sum, ← sum_product']
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        (fun p _ _ => mul_nonneg (hα0 _) (hβ0 _))
      rw [mem_product]
      exact ⟨mem_erase.2 ⟨(hG p hp).1, mem_univ _⟩, mem_erase.2 ⟨(hG p hp).2, mem_univ _⟩⟩
    have h2 : (∑ h ∈ univ.erase 0, α h) * ∑ g ∈ univ.erase 0, β g ≤ 1 / 500 * (1 / 500) :=
      mul_le_mul sα sβ (sum_nonneg fun g _ => hβ0 g) (by norm_num)
    have h3 : (499 / 500 : ℝ) * (499 / 500) ≤ α 0 * β 0 :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (hα0 _)
    linarith
  · subst hh
    rw [kap_z_nz hG hg]
    refine add_nonneg (mul_nonneg (hα0 _) (hβ0 _)) (sum_nonneg fun h _ => ?_)
    split_ifs
    exacts [mul_nonneg (hα0 _) (hβ0 _), le_rfl]
  · subst hg
    rw [kap_nz_z hG hh]
    refine add_nonneg (mul_nonneg (hα0 _) (hβ0 _)) (sum_nonneg fun g _ => ?_)
    split_ifs
    exacts [mul_nonneg (hα0 _) (hβ0 _), le_rfl]
  · rw [kap_nz hG hh hg]
    split_ifs
    exacts [le_rfl, mul_nonneg (hα0 _) (hβ0 _)]

end KapCases

/-! ## The law of an interval -/

namespace IData

variable (D : IData N A)

open Classical in
/-- Law of the positions `[a, a + n)`, evaluated at `ω`. -/
noncomputable def Qn : ℕ → ℕ → (Fin N → A) → ℝ
  | 0, a, ω => marg (ivl a a) D.Pi ω
  | 1, a, ω => marg (ivl a (a + 1)) D.Pi ω
  | n + 2, a, ω =>
    if D.OneBlock a (a + (n + 2)) then marg (ivl a (a + (n + 2))) D.Pi ω
    else if h : a + (n + 2) ≤ N then
      let i : Fin N := ⟨a, by omega⟩
      let j : Fin N := ⟨a + (n + 1), by omega⟩
      let m := Qn n (a + 1) ω
      m * kap (fun x => Qn (n + 1) a (Function.update ω i x) / m)
        (fun y => Qn (n + 1) (a + 1) (Function.update ω j y) / m) (D.G i j ω) (ω i) (ω j)
    else 0

lemma Qn_block {n a : ℕ} (h : D.OneBlock a (a + n)) (ω : Fin N → A) :
    D.Qn n a ω = marg (ivl a (a + n)) D.Pi ω := by
  match n with
  | 0 => rw [Qn, Nat.add_zero]
  | 1 => rw [Qn]
  | n + 2 => rw [Qn, if_pos h]

/-- Unfolding of the coupling case. -/
lemma Qn_couple {n a : ℕ} (hb : ¬ D.OneBlock a (a + (n + 2))) (h : a + (n + 2) ≤ N)
    {i j : Fin N} (hi : i.val = a) (hj : j.val = a + (n + 1)) (ω : Fin N → A) :
    D.Qn (n + 2) a ω = D.Qn n (a + 1) ω *
      kap (fun x => D.Qn (n + 1) a (Function.update ω i x) / D.Qn n (a + 1) ω)
        (fun y => D.Qn (n + 1) (a + 1) (Function.update ω j y) / D.Qn n (a + 1) ω)
        (D.G i j ω) (ω i) (ω j) := by
  have ei : (⟨a, by omega⟩ : Fin N) = i := Fin.ext hi.symm
  have ej : (⟨a + (n + 1), by omega⟩ : Fin N) = j := Fin.ext hj.symm
  rw [Qn, if_neg hb, dif_pos h]
  simp only [ei, ej]

variable {D}

lemma lt_bEnd (hm : Monotone D.blk) {i k : Fin N} : k.val < D.bEnd i ↔ D.blk k ≤ D.blk i := by
  unfold bEnd
  constructor
  · intro h
    by_contra hc
    have : (univ.filter fun l => D.blk l ≤ D.blk i) ⊆ Iio k := by
      intro l hl
      rw [mem_Iio]
      by_contra hlk
      exact hc ((hm (not_lt.1 hlk)).trans (mem_filter.1 hl).2)
    have := card_le_card this
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have : Iic k ⊆ univ.filter fun l => D.blk l ≤ D.blk i := fun l hl =>
      mem_filter.2 ⟨mem_univ _, (hm (mem_Iic.1 hl)).trans h⟩
    have := card_le_card this
    rw [Fin.card_Iic] at this
    omega

lemma bStart_le (hm : Monotone D.blk) {j k : Fin N} : D.bStart j ≤ k.val ↔ D.blk j ≤ D.blk k := by
  unfold bStart
  constructor
  · intro h
    by_contra hc
    have : Iic k ⊆ univ.filter fun l => D.blk l < D.blk j := fun l hl =>
      mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt (hm (mem_Iic.1 hl)) (not_le.1 hc)⟩
    have := card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro h
    have : (univ.filter fun l => D.blk l < D.blk j) ⊆ Iio k := by
      intro l hl
      rw [mem_Iio]
      by_contra hlk
      exact absurd ((hm (not_lt.1 hlk)).trans_lt (mem_filter.1 hl).2) (not_lt.2 h)
    have := card_le_card this
    rwa [Fin.card_Iio] at this

lemma bEnd_le_card (i : Fin N) : D.bEnd i ≤ N := by
  unfold bEnd
  exact (card_le_univ _).trans_eq (Fintype.card_fin N)

lemma self_lt_bEnd (hm : Monotone D.blk) (i : Fin N) : i.val < D.bEnd i := (lt_bEnd hm).2 le_rfl

lemma bStart_le_self (hm : Monotone D.blk) (j : Fin N) : D.bStart j ≤ j.val :=
  (bStart_le hm).2 le_rfl

/-! ### Dependence of the local probabilities -/

lemma pR_dep {i : Fin N} : Dep (ivl i.val (D.bEnd i)) (D.pR i) := by
  intro ω ω' e
  unfold pR
  rw [marg_dep _ _ ω ω' e, marg_dep _ _ ω ω' fun k hk => e k (by
    rw [mem_ivl] at hk ⊢; omega)]

lemma pL_dep {j : Fin N} (hm : Monotone D.blk) : Dep (ivl (D.bStart j) (j.val + 1)) (D.pL j) := by
  intro ω ω' e
  have := bStart_le_self hm j
  unfold pL
  rw [marg_dep _ _ ω ω' e, marg_dep _ _ ω ω' fun k hk => e k (by
    rw [mem_ivl] at hk ⊢; omega)]

lemma pR_nonneg (h : D.Good) (i : Fin N) (ω : Fin N → A) : 0 ≤ D.pR i ω :=
  div_nonneg (marg_nonneg _ h.Pi_nonneg _) (marg_nonneg _ h.Pi_nonneg _)

lemma pL_nonneg (h : D.Good) (j : Fin N) (ω : Fin N → A) : 0 ≤ D.pL j ω :=
  div_nonneg (marg_nonneg _ h.Pi_nonneg _) (marg_nonneg _ h.Pi_nonneg _)

lemma SR_nonneg (h : D.Good) (i : Fin N) (b : ℕ) (ω : Fin N → A) : 0 ≤ D.SR i b ω :=
  sum_nonneg fun j _ => sum_nonneg fun g _ => by
    split_ifs
    exacts [pL_nonneg h _ _, le_rfl]

lemma SL_nonneg (h : D.Good) (a : ℕ) (j : Fin N) (ω : Fin N → A) : 0 ≤ D.SL a j ω :=
  sum_nonneg fun i _ => sum_nonneg fun g _ => by
    split_ifs
    exacts [pR_nonneg h _ _, le_rfl]

lemma SR_dep (h : D.Good) {i : Fin N} {b : ℕ} : Dep (ivl i.val b) (D.SR i b) := by
  intro ω ω' e
  unfold SR
  refine sum_congr rfl fun j hj => sum_congr rfl fun g _ => ?_
  rw [mem_ivl] at hj
  have hi : ω i = ω' i := e i (by rw [mem_ivl]; omega)
  have hG : D.G i j ω = D.G i j ω' := h.G_dep i j ω ω' fun k hk => e k (by
    rw [mem_ivl] at hk ⊢; omega)
  rw [hi, hG]
  split_ifs with hm
  · have hb := (h.G_mem _ _ _ _ _ hm).2.2.2.2
    refine pL_dep h.mono _ _ fun k hk => ?_
    rw [mem_ivl] at hk
    by_cases hkj : k = j
    · subst hkj; simp
    rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
    have h1 : D.blk j ≤ D.blk k := (bStart_le h.mono).1 hk.1
    have h2 : i.val < k.val := by
      by_contra hc
      exact absurd (h1.trans (h.mono (not_lt.1 hc))) (not_le.2 hb)
    exact e k (by rw [mem_ivl]; omega)
  · rfl

lemma SL_dep (h : D.Good) {a : ℕ} {j : Fin N} : Dep (ivl a (j.val + 1)) (D.SL a j) := by
  intro ω ω' e
  unfold SL
  refine sum_congr rfl fun i hi => sum_congr rfl fun g _ => ?_
  rw [mem_ivl] at hi
  have hj : ω j = ω' j := e j (by rw [mem_ivl]; omega)
  have hG : D.G i j ω = D.G i j ω' := h.G_dep i j ω ω' fun k hk => e k (by
    rw [mem_ivl] at hk ⊢; omega)
  rw [hj, hG]
  split_ifs with hm
  · have hb := (h.G_mem _ _ _ _ _ hm).2.2.2.2
    refine pR_dep _ _ fun k hk => ?_
    rw [mem_ivl] at hk
    by_cases hki : k = i
    · subst hki; simp
    rw [Function.update_of_ne hki, Function.update_of_ne hki]
    have h1 : D.blk k ≤ D.blk i := (lt_bEnd h.mono).1 hk.2
    have h2 : k.val < j.val := by
      by_contra hc
      exact absurd ((h.mono (not_lt.1 hc)).trans h1) (not_le.2 hb)
    exact e k (by rw [mem_ivl]; omega)
  · rfl

lemma SR_le (h : D.Good) {ω : Fin N → A} (hω : D.Possible ω) (i : Fin N) (b : ℕ) (hi : ω i ≠ 0) :
    D.SR i b ω ≤ 1 / 1000 := by
  refine le_trans ?_ (h.dangerR ω hω i (ω i) hi)
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sum_nonneg fun g _ => ?_
  split_ifs
  exacts [pL_nonneg h _ _, le_rfl]

lemma SL_le (h : D.Good) {ω : Fin N → A} (hω : D.Possible ω) (a : ℕ) (j : Fin N) (hj : ω j ≠ 0) :
    D.SL a j ω ≤ 1 / 1000 := by
  refine le_trans ?_ (h.dangerL ω hω j (ω j) hj)
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sum_nonneg fun g _ => ?_
  split_ifs
  exacts [pR_nonneg h _ _, le_rfl]

/-! ### The induction -/

/-- What is proved by induction on the length `n`. -/
structure Facts (D : IData N A) (n : ℕ) : Prop where
  nonneg : ∀ a, a + n ≤ N → ∀ ω, 0 ≤ D.Qn n a ω
  dep : ∀ a, a + n ≤ N → Dep (ivl a (a + n)) (D.Qn n a)
  margL : ∀ m, n = m + 1 → ∀ a, a + n ≤ N → ∀ i : Fin N, i.val = a → ∀ ω,
    ∑ x, D.Qn n a (Function.update ω i x) = D.Qn m (a + 1) ω
  margR : ∀ m, n = m + 1 → ∀ a, a + n ≤ N → ∀ j : Fin N, j.val = a + m → ∀ ω,
    ∑ y, D.Qn n a (Function.update ω j y) = D.Qn m a ω
  ext : ∀ a, a + n ≤ N → ∀ ω, 0 < D.Qn n a ω →
    ∃ ω', D.Possible ω' ∧ ∀ k ∈ ivl (N := N) a (a + n), ω' k = ω k
  boundR : ∀ i : Fin N, D.isE i → ∀ ω : Fin N → A, ω i ≠ 0 → i.val + n ≤ N →
    D.bEnd i ≤ i.val + n →
    D.Qn n i.val ω ≤ D.pR i ω * Real.exp (3 * D.SR i (i.val + n) ω) * D.Qn (n - 1) (i.val + 1) ω
  boundL : ∀ j : Fin N, D.isO j → ∀ ω : Fin N → A, ω j ≠ 0 → ∀ a, a + n = j.val + 1 →
    a ≤ D.bStart j →
    D.Qn n a ω ≤ D.pL j ω * Real.exp (3 * D.SL a j ω) * D.Qn (n - 1) a ω

lemma exp_small {s : ℝ} (h : s ≤ 1 / 1000) : Real.exp (3 * s) ≤ 2 := by
  have h1 : Real.exp (3 * s) ≤ Real.exp (3 / 1000) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (3 / 1000 : ℝ) ≤ 1 / (1 - 3 / 1000) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  exact h1.trans (h2.trans (by norm_num))

/-- `α_h ≤ 2 p_h` from the invariant at length `n`, right-hand bound. -/
lemma twoR (h : D.Good) {n : ℕ} (f : Facts D n) {i : Fin N} (hE : D.isE i) {ω : Fin N → A}
    (hi : ω i ≠ 0) (hN : i.val + n ≤ N) (hb : D.bEnd i ≤ i.val + n) :
    D.Qn n i.val ω ≤ 2 * D.pR i ω * D.Qn (n - 1) (i.val + 1) ω := by
  have hn : 0 < n := by have := self_lt_bEnd h.mono i; omega
  have h0 : 0 ≤ D.Qn (n - 1) (i.val + 1) ω := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hm : i.val + 1 + m ≤ N := by omega
    rw [show m.succ - 1 = m from rfl]
    have := f.margL m rfl i.val hN i rfl ω
    rw [← this]
    exact sum_nonneg fun x _ => f.nonneg _ hN _
  rcases (f.nonneg _ hN ω).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg (mul_nonneg (by norm_num) (pR_nonneg h _ _)) h0
  obtain ⟨ω', hω', e⟩ := f.ext _ hN ω hz
  have hS : D.SR i (i.val + n) ω ≤ 1 / 1000 := by
    rw [← SR_dep h ω' ω e]
    refine SR_le h hω' i _ ?_
    rwa [e i (by rw [mem_ivl]; omega)]
  refine (f.boundR i hE ω hi hN hb).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ h0
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (exp_small hS) (pR_nonneg h _ _)

/-- `β_g ≤ 2 p_g` from the invariant at length `n`, left-hand bound. -/
lemma twoL (h : D.Good) {n : ℕ} (f : Facts D n) {j : Fin N} (hO : D.isO j) {ω : Fin N → A}
    (hj : ω j ≠ 0) {a : ℕ} (hn : a + n = j.val + 1) (hb : a ≤ D.bStart j) :
    D.Qn n a ω ≤ 2 * D.pL j ω * D.Qn (n - 1) a ω := by
  have hn0 : 0 < n := by have := bStart_le_self h.mono j; omega
  have hN : a + n ≤ N := by have := j.isLt; omega
  have h0 : 0 ≤ D.Qn (n - 1) a ω := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    rw [show m.succ - 1 = m from rfl]
    have := f.margR m rfl a hN j (by omega) ω
    rw [← this]
    exact sum_nonneg fun x _ => f.nonneg _ hN _
  rcases (f.nonneg _ hN ω).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg (mul_nonneg (by norm_num) (pL_nonneg h _ _)) h0
  obtain ⟨ω', hω', e⟩ := f.ext _ hN ω hz
  have hS : D.SL a j ω ≤ 1 / 1000 := by
    rw [hn] at e
    rw [← SL_dep h ω' ω e]
    refine SL_le h hω' a j ?_
    rwa [e j (by rw [mem_ivl]; omega)]
  refine (f.boundL j hO ω hj a hn hb).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ h0
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (exp_small hS) (pL_nonneg h _ _)

/-- A single-block interval satisfies everything. -/
lemma ext_block (h : D.Good) {n a : ℕ} (hb : D.OneBlock a (a + n)) {ω : Fin N → A}
    (hp : 0 < D.Qn n a ω) :
    ∃ ω', D.Possible ω' ∧ ∀ k ∈ ivl (N := N) a (a + n), ω' k = ω k := by
  rw [D.Qn_block hb] at hp
  obtain ⟨σ, hσ, e⟩ := exists_of_marg_pos hp
  exact ⟨σ, fun i => hσ.trans_le (self_le_marg _ h.Pi_nonneg _), e⟩

lemma marg_block_L (D : IData N A) {m a : ℕ} {i : Fin N} (hi : i.val = a) (ω : Fin N → A) :
    ∑ x, marg (ivl a (a + (m + 1))) D.Pi (Function.update ω i x) =
      marg (ivl (a + 1) (a + 1 + m)) D.Pi ω := by
  have hni : i ∉ ivl (N := N) (a + 1) (a + 1 + m) := by rw [mem_ivl]; omega
  rw [← sum_marg_update hni, ivl_insert_left i hi (by omega),
    show a + 1 + m = a + (m + 1) by omega]

lemma marg_block_R (D : IData N A) {m a : ℕ} {j : Fin N} (hj : j.val = a + m) (ω : Fin N → A) :
    ∑ x, marg (ivl a (a + (m + 1))) D.Pi (Function.update ω j x) =
      marg (ivl a (a + m)) D.Pi ω := by
  have hni : j ∉ ivl (N := N) a (a + m) := by rw [mem_ivl]; omega
  rw [← sum_marg_update hni, ivl_insert_right j hj (by omega),
    show a + m + 1 = a + (m + 1) by omega]

lemma oneBlock_sub {D : IData N A} {a b a' b' : ℕ} (h : D.OneBlock a b) (ha : a ≤ a')
    (hb : b' ≤ b) : D.OneBlock a' b' := fun i j hi hj => by
  rw [mem_ivl] at hi hj
  exact h i j (by rw [mem_ivl]; omega) (by rw [mem_ivl]; omega)

lemma facts (h : D.Good) : ∀ n, Facts D n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    -- the bounds for single-block intervals
    have bR_block : ∀ i : Fin N, ∀ ω : Fin N → A, D.OneBlock i.val (i.val + n) →
        i.val + n ≤ N → D.bEnd i ≤ i.val + n →
        D.Qn n i.val ω ≤ D.pR i ω * Real.exp (3 * D.SR i (i.val + n) ω) *
          D.Qn (n - 1) (i.val + 1) ω := by
      intro i ω hb hN hbe
      have hlt := self_lt_bEnd h.mono i
      have hn : 0 < n := by omega
      have he : i.val + n = D.bEnd i := by
        refine le_antisymm ?_ hbe
        have hk : i.val + n - 1 < N := by omega
        have := hb ⟨i.val + n - 1, hk⟩ i (by rw [mem_ivl]; simp; omega)
          (by rw [mem_ivl]; omega)
        have := (lt_bEnd h.mono (i := i) (k := ⟨i.val + n - 1, hk⟩)).2 this.le
        simp at this; omega
      have e1 : i.val + 1 + (n - 1) = i.val + n := by omega
      rw [D.Qn_block hb, D.Qn_block (e1 ▸ oneBlock_sub hb (by omega) le_rfl), e1, he]
      have hexp : 1 ≤ Real.exp (3 * D.SR i (D.bEnd i) ω) :=
        Real.one_le_exp (mul_nonneg (by norm_num) (SR_nonneg h _ _ _))
      have key : marg (ivl i.val (D.bEnd i)) D.Pi ω =
          D.pR i ω * marg (ivl (i.val + 1) (D.bEnd i)) D.Pi ω := by
        unfold pR
        rcases eq_or_ne (marg (ivl (i.val + 1) (D.bEnd i)) D.Pi ω) 0 with hz | hz
        · rw [hz, mul_zero]
          refine le_antisymm ?_ (marg_nonneg _ h.Pi_nonneg _)
          rw [← hz]
          exact marg_anti (fun k hk => by rw [mem_ivl] at hk ⊢; omega) h.Pi_nonneg _
        · rw [div_mul_cancel₀ _ hz]
      rw [key]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pR_nonneg h _ _) hexp)
        (marg_nonneg _ h.Pi_nonneg _)
    have bL_block : ∀ j : Fin N, ∀ ω : Fin N → A, ∀ a, D.OneBlock a (a + n) →
        a + n = j.val + 1 → a ≤ D.bStart j →
        D.Qn n a ω ≤ D.pL j ω * Real.exp (3 * D.SL a j ω) * D.Qn (n - 1) a ω := by
      intro j ω a hb hn hbs
      have hle := bStart_le_self h.mono j
      have hn0 : 0 < n := by omega
      have hN : a < N := by have := j.isLt; omega
      have he : a = D.bStart j := by
        refine le_antisymm hbs ?_
        have := hb ⟨a, hN⟩ j (by rw [mem_ivl]; simp; omega) (by rw [mem_ivl]; omega)
        exact (bStart_le h.mono (j := j) (k := ⟨a, hN⟩)).2 this.ge
      have e1 : a + (n - 1) = j.val := by omega
      rw [D.Qn_block hb, D.Qn_block (oneBlock_sub hb le_rfl (by omega : a + (n - 1) ≤ a + n)),
        e1, hn, he]
      have hexp : 1 ≤ Real.exp (3 * D.SL (D.bStart j) j ω) :=
        Real.one_le_exp (mul_nonneg (by norm_num) (SL_nonneg h _ _ _))
      have key : marg (ivl (D.bStart j) (j.val + 1)) D.Pi ω =
          D.pL j ω * marg (ivl (D.bStart j) j.val) D.Pi ω := by
        unfold pL
        rcases eq_or_ne (marg (ivl (D.bStart j) j.val) D.Pi ω) 0 with hz | hz
        · rw [hz, mul_zero]
          refine le_antisymm ?_ (marg_nonneg _ h.Pi_nonneg _)
          rw [← hz]
          exact marg_anti (fun k hk => by rw [mem_ivl] at hk ⊢; omega) h.Pi_nonneg _
        · rw [div_mul_cancel₀ _ hz]
      rw [key]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pL_nonneg h _ _) hexp)
        (marg_nonneg _ h.Pi_nonneg _)
    -- everything for a single-block interval, except the two bounds
    have nonneg_b : ∀ a, D.OneBlock a (a + n) → ∀ ω, 0 ≤ D.Qn n a ω := fun a hb ω => by
      rw [D.Qn_block hb]; exact marg_nonneg _ h.Pi_nonneg _
    have dep_b : ∀ a, D.OneBlock a (a + n) → Dep (ivl a (a + n)) (D.Qn n a) := fun a hb ω ω' e => by
      rw [D.Qn_block hb, D.Qn_block hb]; exact marg_dep _ _ _ _ e
    have margL_b : ∀ m, n = m + 1 → ∀ a, D.OneBlock a (a + n) → ∀ i : Fin N, i.val = a → ∀ ω,
        ∑ x, D.Qn n a (Function.update ω i x) = D.Qn m (a + 1) ω := by
      intro m hm a hb i hi ω
      subst hm
      rw [D.Qn_block (oneBlock_sub hb (Nat.le_succ a) (by omega : a + 1 + m ≤ a + (m + 1)))]
      simp_rw [D.Qn_block hb]
      exact D.marg_block_L hi ω
    have margR_b : ∀ m, n = m + 1 → ∀ a, D.OneBlock a (a + n) → ∀ j : Fin N, j.val = a + m → ∀ ω,
        ∑ y, D.Qn n a (Function.update ω j y) = D.Qn m a ω := by
      intro m hm a hb j hj ω
      subst hm
      rw [D.Qn_block (oneBlock_sub hb le_rfl (by omega : a + m ≤ a + (m + 1)))]
      simp_rw [D.Qn_block hb]
      exact D.marg_block_R hj ω
    match n, IH, bR_block, bL_block, nonneg_b, dep_b, margL_b, margR_b with
    | 0, IH, bR_block, bL_block, nonneg_b, dep_b, margL_b, margR_b =>
      have hb : ∀ a, D.OneBlock a (a + 0) := fun a i j hi => by
        rw [mem_ivl] at hi; omega
      refine ⟨fun a _ => nonneg_b a (hb a), fun a _ => dep_b a (hb a),
        fun m hm => by omega, fun m hm => by omega, fun a _ ω => D.ext_block h (hb a), ?_, ?_⟩
      · intro i _ ω _ hN hbe
        have := self_lt_bEnd h.mono i; omega
      · intro j _ ω _ a hn hbs
        have := bStart_le_self h.mono j; omega
    | 1, IH, bR_block, bL_block, nonneg_b, dep_b, margL_b, margR_b =>
      have hb : ∀ a, D.OneBlock a (a + 1) := fun a i j hi hj => by
        rw [mem_ivl] at hi hj
        rw [show i = j from Fin.ext (by omega)]
      exact ⟨fun a _ => nonneg_b a (hb a), fun a _ => dep_b a (hb a),
        fun m hm a _ => margL_b m hm a (hb a), fun m hm a _ => margR_b m hm a (hb a),
        fun a _ ω => D.ext_block h (hb a),
        fun i _ ω _ hN hbe => bR_block i ω (hb _) hN hbe,
        fun j _ ω _ a hn hbs => bL_block j ω a (hb a) hn hbs⟩
    | n + 2, IH, bR_block, bL_block, nonneg_b, dep_b, margL_b, margR_b =>
      have f0 := IH n (by omega)
      have f1 := IH (n + 1) (by omega)
      -- the coupling case
      have C : ∀ a, a + (n + 2) ≤ N → ¬ D.OneBlock a (a + (n + 2)) → ∀ i j : Fin N, i.val = a →
          j.val = a + (n + 1) → D.blk i < D.blk j ∧
          (∀ ω, 0 ≤ D.Qn n (a + 1) ω) ∧
          (∀ ω, ∑ x, D.Qn (n + 1) a (Function.update ω i x) = D.Qn n (a + 1) ω) ∧
          (∀ ω, ∑ y, D.Qn (n + 1) (a + 1) (Function.update ω j y) = D.Qn n (a + 1) ω) := by
        intro a hN hb i j hi hj
        refine ⟨?_, f0.nonneg _ (by omega), fun ω => f1.margL n rfl a (by omega) i hi ω,
          fun ω => f1.margR n rfl (a + 1) (by omega) j (by omega) ω⟩
        refine lt_of_le_of_ne (h.mono (by rw [Fin.le_def]; omega)) fun e => hb ?_
        have key : ∀ k : Fin N, k ∈ ivl a (a + (n + 2)) → D.blk k = D.blk i := by
          intro k hk
          rw [mem_ivl] at hk
          refine le_antisymm ?_ (h.mono (by rw [Fin.le_def]; omega))
          rw [e]
          exact h.mono (by rw [Fin.le_def]; omega)
        intro k l hk hl
        rw [key k hk, key l hl]
      -- the two conditional laws
      have W : ∀ a, a + (n + 2) ≤ N → ¬ D.OneBlock a (a + (n + 2)) → ∀ i j : Fin N, i.val = a →
          j.val = a + (n + 1) → ∀ ω, 0 < D.Qn n (a + 1) ω →
          (∀ x, 0 ≤ D.Qn (n + 1) a (Function.update ω i x) / D.Qn n (a + 1) ω) ∧
          (∀ y, 0 ≤ D.Qn (n + 1) (a + 1) (Function.update ω j y) / D.Qn n (a + 1) ω) ∧
          (∑ x, D.Qn (n + 1) a (Function.update ω i x) / D.Qn n (a + 1) ω = 1) ∧
          (∑ y, D.Qn (n + 1) (a + 1) (Function.update ω j y) / D.Qn n (a + 1) ω = 1) ∧
          ((D.G i j ω).Nonempty →
            (∀ x, x ≠ 0 → D.Qn (n + 1) a (Function.update ω i x) / D.Qn n (a + 1) ω ≤
              2 * D.pR i (Function.update ω i x)) ∧
            (∀ y, y ≠ 0 → D.Qn (n + 1) (a + 1) (Function.update ω j y) / D.Qn n (a + 1) ω ≤
              2 * D.pL j (Function.update ω j y)) ∧
            (∑ x ∈ univ.erase 0, D.Qn (n + 1) a (Function.update ω i x) / D.Qn n (a + 1) ω
              ≤ 1 / 500) ∧
            (∑ y ∈ univ.erase 0, D.Qn (n + 1) (a + 1) (Function.update ω j y) / D.Qn n (a + 1) ω
              ≤ 1 / 500)) := by
        intro a hN hb i j hi hj ω hm
        obtain ⟨hlt, -, sα, sβ⟩ := C a hN hb i j hi hj
        refine ⟨fun x => div_nonneg (f1.nonneg _ (by omega) _) hm.le,
          fun y => div_nonneg (f1.nonneg _ (by omega) _) hm.le,
          by rw [← sum_div, sα, div_self hm.ne'], by rw [← sum_div, sβ, div_self hm.ne'],
          fun hne => ?_⟩
        obtain ⟨⟨h0, g0⟩, hp⟩ := hne
        obtain ⟨-, -, hE, hO, -⟩ := h.G_mem _ _ _ _ _ hp
        have hbe : D.bEnd i ≤ a + (n + 1) := by
          rw [← hj]
          by_contra hc
          exact absurd ((lt_bEnd h.mono).1 (not_le.1 hc)) (not_le.2 hlt)
        have hbs : a + 1 ≤ D.bStart j := by
          rw [← hi]
          by_contra hc
          exact absurd ((bStart_le h.mono).1 (by omega : D.bStart j ≤ i.val)) (not_le.2 hlt)
        have αb : ∀ x, x ≠ 0 → D.Qn (n + 1) a (Function.update ω i x) / D.Qn n (a + 1) ω ≤
            2 * D.pR i (Function.update ω i x) := by
          intro x hx
          have := twoR h f1 hE (ω := Function.update ω i x) (by simpa using hx) (by omega)
            (by omega)
          rw [hi, show n + 1 - 1 = n from rfl,
            (f0.dep (a + 1) (by omega)).update (i := i) (by rw [mem_ivl]; omega)] at this
          rwa [div_le_iff₀ hm]
        have βb : ∀ y, y ≠ 0 → D.Qn (n + 1) (a + 1) (Function.update ω j y) / D.Qn n (a + 1) ω ≤
            2 * D.pL j (Function.update ω j y) := by
          intro y hy
          have := twoL h f1 hO (ω := Function.update ω j y) (by simpa using hy)
            (a := a + 1) (by omega) hbs
          rw [show n + 1 - 1 = n from rfl,
            (f0.dep (a + 1) (by omega)).update (i := j) (by rw [mem_ivl]; omega)] at this
          rwa [div_le_iff₀ hm]
        obtain ⟨ω', hω', e⟩ := f0.ext (a + 1) (by omega) ω hm
        have eR : ∀ x, D.pR i (Function.update ω' i x) = D.pR i (Function.update ω i x) := by
          intro x
          refine pR_dep _ _ fun k hk => ?_
          rw [mem_ivl] at hk
          by_cases hki : k = i
          · subst hki; simp
          rw [Function.update_of_ne hki, Function.update_of_ne hki]
          have : k.val ≠ i.val := fun e => hki (Fin.ext e)
          exact e k (by rw [mem_ivl]; omega)
        have eL : ∀ y, D.pL j (Function.update ω' j y) = D.pL j (Function.update ω j y) := by
          intro y
          refine pL_dep h.mono _ _ fun k hk => ?_
          rw [mem_ivl] at hk
          by_cases hkj : k = j
          · subst hkj; simp
          rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
          have : k.val ≠ j.val := fun e => hkj (Fin.ext e)
          exact e k (by rw [mem_ivl]; omega)
        refine ⟨αb, βb, ?_, ?_⟩
        · refine (sum_le_sum fun x hx => αb x (mem_erase.1 hx).1).trans ?_
          rw [← mul_sum]
          have := h.sumR i hE ω' hω'
          simp_rw [eR] at this
          linarith
        · refine (sum_le_sum fun y hy => βb y (mem_erase.1 hy).1).trans ?_
          rw [← mul_sum]
          have := h.sumL j hO ω' hω'
          simp_rw [eL] at this
          linarith
      have nonneg : ∀ a, a + (n + 2) ≤ N → ∀ ω, 0 ≤ D.Qn (n + 2) a ω := by
        intro a hN ω
        by_cases hb : D.OneBlock a (a + (n + 2))
        · exact nonneg_b a hb ω
        have hiN : a < N := by omega
        have hjN : a + (n + 1) < N := by omega
        rw [D.Qn_couple hb hN (i := ⟨a, hiN⟩) (j := ⟨a + (n + 1), hjN⟩) rfl rfl]
        rcases (f0.nonneg (a + 1) (by omega) ω).eq_or_lt with hm | hm
        · rw [← hm, zero_mul]
        obtain ⟨α0, β0, αs, βs, sm⟩ := W a hN hb ⟨a, hiN⟩ ⟨a + (n + 1), hjN⟩ rfl rfl ω hm
        refine mul_nonneg hm.le (kap_nonneg (fun p hp => ?_) α0 β0 αs βs
          (fun hne => ⟨(sm hne).2.2.1, (sm hne).2.2.2⟩) _ _)
        have := h.G_mem _ _ _ p.1 p.2 hp
        exact ⟨this.1, this.2.1⟩
      -- marginals in the coupling case
      have mL : ∀ a, a + (n + 2) ≤ N → ¬ D.OneBlock a (a + (n + 2)) → ∀ i : Fin N, i.val = a →
          ∀ ω, ∑ x, D.Qn (n + 2) a (Function.update ω i x) = D.Qn (n + 1) (a + 1) ω := by
        intro a hN hb i hi ω
        have hjN : a + (n + 1) < N := by omega
        set j : Fin N := ⟨a + (n + 1), hjN⟩ with hj
        have hjv : j.val = a + (n + 1) := rfl
        obtain ⟨hlt, -, -, -⟩ := C a hN hb i j hi hjv
        have hij : i ≠ j := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
        have e1 : ∀ x, D.Qn n (a + 1) (Function.update ω i x) = D.Qn n (a + 1) ω := fun x =>
          (f0.dep (a + 1) (by omega)).update (i := i) (by rw [mem_ivl]; omega) _ _
        have e2 : ∀ x y, D.Qn (n + 1) (a + 1) (Function.update (Function.update ω i x) j y) =
            D.Qn (n + 1) (a + 1) (Function.update ω j y) := fun x y => by
          rw [Function.update_comm hij,
            (f1.dep (a + 1) (by omega)).update (i := i) (by rw [mem_ivl]; omega)]
        have e3 : ∀ x, D.G i j (Function.update ω i x) = D.G i j ω := fun x =>
          (h.G_dep i j).update (by rw [mem_ivl]; omega) _ _
        have term : ∀ x, D.Qn (n + 2) a (Function.update ω i x) = D.Qn n (a + 1) ω *
            kap (fun x => D.Qn (n + 1) a (Function.update ω i x) / D.Qn n (a + 1) ω)
              (fun y => D.Qn (n + 1) (a + 1) (Function.update ω j y) / D.Qn n (a + 1) ω)
              (D.G i j ω) x (ω j) := fun x => by
          rw [D.Qn_couple hb hN hi hjv]
          simp only [e1, e2, e3, Function.update_idem, Function.update_self,
            Function.update_of_ne hij.symm]
        simp_rw [term]
        rw [← mul_sum]
        rcases (f0.nonneg (a + 1) (by omega) ω).eq_or_lt with hm | hm
        · rw [← hm, zero_mul]
          have s := f1.margR n rfl (a + 1) (by omega) j (by omega) ω
          rw [← hm] at s
          have := (sum_eq_zero_iff_of_nonneg fun y _ => f1.nonneg (a + 1) (by omega) _).1 s
            (ω j) (mem_univ _)
          rw [Function.update_eq_self] at this
          exact this.symm
        obtain ⟨-, -, αs, -, -⟩ := W a hN hb i j hi hjv ω hm
        rw [sum_kap_left αs, Function.update_eq_self, mul_div_cancel₀ _ hm.ne']
      have mR : ∀ a, a + (n + 2) ≤ N → ¬ D.OneBlock a (a + (n + 2)) → ∀ j : Fin N,
          j.val = a + (n + 1) → ∀ ω, ∑ y, D.Qn (n + 2) a (Function.update ω j y) =
            D.Qn (n + 1) a ω := by
        intro a hN hb j hj ω
        have hiN : a < N := by omega
        set i : Fin N := ⟨a, hiN⟩ with hi
        have hiv : i.val = a := rfl
        obtain ⟨hlt, -, -, -⟩ := C a hN hb i j hiv hj
        have hij : i ≠ j := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
        have e1 : ∀ y, D.Qn n (a + 1) (Function.update ω j y) = D.Qn n (a + 1) ω := fun y =>
          (f0.dep (a + 1) (by omega)).update (i := j) (by rw [mem_ivl]; omega) _ _
        have e2 : ∀ x y, D.Qn (n + 1) a (Function.update (Function.update ω j y) i x) =
            D.Qn (n + 1) a (Function.update ω i x) := fun x y => by
          rw [Function.update_comm hij.symm,
            (f1.dep a (by omega)).update (i := j) (by rw [mem_ivl]; omega)]
        have e3 : ∀ y, D.G i j (Function.update ω j y) = D.G i j ω := fun y =>
          (h.G_dep i j).update (by rw [mem_ivl]; omega) _ _
        have term : ∀ y, D.Qn (n + 2) a (Function.update ω j y) = D.Qn n (a + 1) ω *
            kap (fun x => D.Qn (n + 1) a (Function.update ω i x) / D.Qn n (a + 1) ω)
              (fun y => D.Qn (n + 1) (a + 1) (Function.update ω j y) / D.Qn n (a + 1) ω)
              (D.G i j ω) (ω i) y := fun y => by
          rw [D.Qn_couple hb hN hiv hj]
          simp only [e1, e2, e3, Function.update_idem, Function.update_self,
            Function.update_of_ne hij]
        simp_rw [term]
        rw [← mul_sum]
        rcases (f0.nonneg (a + 1) (by omega) ω).eq_or_lt with hm | hm
        · rw [← hm, zero_mul]
          have s := f1.margL n rfl a (by omega) i hiv ω
          rw [← hm] at s
          have := (sum_eq_zero_iff_of_nonneg fun x _ => f1.nonneg a (by omega) _).1 s
            (ω i) (mem_univ _)
          rw [Function.update_eq_self] at this
          exact this.symm
        obtain ⟨-, -, -, βs, -⟩ := W a hN hb i j hiv hj ω hm
        rw [sum_kap_right βs, Function.update_eq_self, mul_div_cancel₀ _ hm.ne']
      have margL : ∀ m, n + 2 = m + 1 → ∀ a, a + (n + 2) ≤ N → ∀ i : Fin N, i.val = a → ∀ ω,
          ∑ x, D.Qn (n + 2) a (Function.update ω i x) = D.Qn m (a + 1) ω := by
        intro m hm a hN i hi ω
        obtain rfl : m = n + 1 := by omega
        by_cases hb : D.OneBlock a (a + (n + 2))
        · exact margL_b (n + 1) rfl a hb i hi ω
        · exact mL a hN hb i hi ω
      have margR : ∀ m, n + 2 = m + 1 → ∀ a, a + (n + 2) ≤ N → ∀ j : Fin N, j.val = a + m → ∀ ω,
          ∑ y, D.Qn (n + 2) a (Function.update ω j y) = D.Qn m a ω := by
        intro m hm a hN j hj ω
        obtain rfl : m = n + 1 := by omega
        by_cases hb : D.OneBlock a (a + (n + 2))
        · exact margR_b (n + 1) rfl a hb j hj ω
        · exact mR a hN hb j hj ω
      refine ⟨nonneg, ?_, margL, margR, ?_, ?_, ?_⟩
      · -- dependence
        intro a hN
        by_cases hb : D.OneBlock a (a + (n + 2))
        · exact dep_b a hb
        intro ω ω' e
        have hiN : a < N := by omega
        have hjN : a + (n + 1) < N := by omega
        set i : Fin N := ⟨a, hiN⟩ with hi
        set j : Fin N := ⟨a + (n + 1), hjN⟩ with hj
        have e0 : D.Qn n (a + 1) ω = D.Qn n (a + 1) ω' :=
          f0.dep (a + 1) (by omega) _ _ fun k hk => e k (by rw [mem_ivl] at hk ⊢; omega)
        have e1 : ∀ x, D.Qn (n + 1) a (Function.update ω i x) =
            D.Qn (n + 1) a (Function.update ω' i x) := fun x => by
          refine f1.dep a (by omega) _ _ fun k hk => ?_
          rw [mem_ivl] at hk
          by_cases hki : k = i
          · subst hki; simp
          rw [Function.update_of_ne hki, Function.update_of_ne hki]
          exact e k (by rw [mem_ivl]; omega)
        have e2 : ∀ y, D.Qn (n + 1) (a + 1) (Function.update ω j y) =
            D.Qn (n + 1) (a + 1) (Function.update ω' j y) := fun y => by
          refine f1.dep (a + 1) (by omega) _ _ fun k hk => ?_
          rw [mem_ivl] at hk
          by_cases hkj : k = j
          · subst hkj; simp
          rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
          exact e k (by rw [mem_ivl]; omega)
        have e3 : D.G i j ω = D.G i j ω' := h.G_dep i j _ _ fun k hk => e k (by
          rw [mem_ivl] at hk ⊢
          have : i.val = a := rfl
          have : j.val = a + (n + 1) := rfl
          omega)
        have e4 : ω i = ω' i := e i (by
          rw [mem_ivl]; have : i.val = a := rfl; omega)
        have e5 : ω j = ω' j := e j (by
          rw [mem_ivl]; have : j.val = a + (n + 1) := rfl; omega)
        rw [D.Qn_couple hb hN (i := i) (j := j) rfl rfl,
          D.Qn_couple hb hN (i := i) (j := j) rfl rfl]
        simp only [e0, e1, e2, e3, e4, e5]
      · -- extension to a possible configuration
        intro a hN ω hp
        by_cases hb : D.OneBlock a (a + (n + 2))
        · exact D.ext_block h hb hp
        have hiN : a < N := by omega
        have hjN : a + (n + 1) < N := by omega
        set i : Fin N := ⟨a, hiN⟩ with hi
        set j : Fin N := ⟨a + (n + 1), hjN⟩ with hj
        have hiv : i.val = a := rfl
        have hjv : j.val = a + (n + 1) := rfl
        obtain ⟨hlt, -, -, -⟩ := C a hN hb i j hiv hjv
        have p1 : 0 < D.Qn (n + 1) a ω := by
          rw [← mR a hN hb j hjv ω]
          refine hp.trans_le ?_
          have := single_le_sum (f := fun y => D.Qn (n + 2) a (Function.update ω j y))
            (fun y _ => nonneg a hN _) (mem_univ (ω j))
          simpa using this
        have p2 : 0 < D.Qn (n + 1) (a + 1) ω := by
          rw [← mL a hN hb i hiv ω]
          refine hp.trans_le ?_
          have := single_le_sum (f := fun x => D.Qn (n + 2) a (Function.update ω i x))
            (fun x _ => nonneg a hN _) (mem_univ (ω i))
          simpa using this
        obtain ⟨ω1, h1, e1⟩ := f1.ext a (by omega) ω p1
        obtain ⟨ω2, h2, e2⟩ := f1.ext (a + 1) (by omega) ω p2
        refine ⟨fun k => if D.blk k = D.blk j then ω2 k else ω1 k, fun k => ?_, fun k hk => ?_⟩
        · by_cases hk : D.blk k = D.blk j
          · rw [marg_dep _ _ _ ω2 fun l hl => ?_]
            · exact h2 k
            · simp only [blockOf, mem_filter, mem_univ, true_and] at hl
              rw [if_pos (hl.trans hk)]
          · rw [marg_dep _ _ _ ω1 fun l hl => ?_]
            · exact h1 k
            · simp only [blockOf, mem_filter, mem_univ, true_and] at hl
              rw [if_neg (fun e => hk (hl.symm.trans e))]
        · dsimp only
          rw [mem_ivl] at hk
          by_cases hkj : D.blk k = D.blk j
          · rw [if_pos hkj]
            have : k.val ≠ a := fun e => by
              have : k = i := Fin.ext e
              rw [this] at hkj
              exact hlt.ne hkj
            exact e2 k (by rw [mem_ivl]; omega)
          · rw [if_neg hkj]
            have : k.val ≠ a + (n + 1) := fun e => hkj (by rw [show k = j from Fin.ext e])
            exact e1 k (by rw [mem_ivl]; omega)
      · -- right bound
        intro i hE ω hω hN hbe
        by_cases hb : D.OneBlock i.val (i.val + (n + 2))
        · exact bR_block i ω hb hN hbe
        have hjN : i.val + (n + 1) < N := by omega
        set j : Fin N := ⟨i.val + (n + 1), hjN⟩ with hj
        have hjv : j.val = i.val + (n + 1) := rfl
        obtain ⟨hlt, m0, -, -⟩ := C _ hN hb i j rfl hjv
        rw [show n + 2 - 1 = n + 1 from rfl]
        have hrhs : 0 ≤ D.pR i ω * Real.exp (3 * D.SR i (i.val + (n + 2)) ω) *
            D.Qn (n + 1) (i.val + 1) ω :=
          mul_nonneg (mul_nonneg (pR_nonneg h _ _) (Real.exp_pos _).le)
            (f1.nonneg _ (by omega) _)
        rcases (m0 ω).eq_or_lt with hm | hm
        · rw [D.Qn_couple hb hN rfl hjv, ← hm, zero_mul]; exact hrhs
        obtain ⟨α0, β0, αs, βs, sm⟩ := W _ hN hb i j rfl hjv ω hm
        have hbe1 : D.bEnd i ≤ i.val + (n + 1) := by
          rw [← hjv]
          by_contra hc
          exact absurd ((lt_bEnd h.mono).1 (not_le.1 hc)) (not_le.2 hlt)
        have prev := f1.boundR i hE ω hω (by omega) hbe1
        rw [show n + 1 - 1 = n from rfl] at prev
        set m := D.Qn n (i.val + 1) ω with hmdef
        set α := fun x => D.Qn (n + 1) i.val (Function.update ω i x) / m with hα
        set β := fun y => D.Qn (n + 1) (i.val + 1) (Function.update ω j y) / m with hβ
        have eα : m * α (ω i) = D.Qn (n + 1) i.val ω := by
          simp only [hα, Function.update_eq_self]; rw [mul_div_cancel₀ _ hm.ne']
        have eβ : m * β (ω j) = D.Qn (n + 1) (i.val + 1) ω := by
          simp only [hβ, Function.update_eq_self]; rw [mul_div_cancel₀ _ hm.ne']
        have hαle : α (ω i) ≤ D.pR i ω * Real.exp (3 * D.SR i (i.val + (n + 1)) ω) := by
          rw [← eα] at prev
          exact le_of_mul_le_mul_left (by rw [mul_comm m, mul_comm m]; rwa [mul_comm m] at prev) hm
        set T := ∑ g, if (ω i, g) ∈ D.G i j ω then D.pL j (Function.update ω j g) else 0 with hT
        have hsplit : D.SR i (i.val + (n + 2)) ω = D.SR i (i.val + (n + 1)) ω + T := by
          have hnot : j ∉ ivl (N := N) (i.val + 1) (i.val + (n + 1)) := by rw [mem_ivl]; omega
          unfold SR
          rw [show i.val + (n + 2) = i.val + (n + 1) + 1 from rfl,
            ← ivl_insert_right j hjv (by omega), sum_insert hnot, add_comm]
        have hT0 : 0 ≤ T := sum_nonneg fun g _ => by
          split_ifs
          exacts [pL_nonneg h _ _, le_rfl]
        have hG : ∀ p ∈ D.G i j ω, p.1 ≠ 0 ∧ p.2 ≠ 0 := fun p hp =>
          ⟨(h.G_mem _ _ _ p.1 p.2 hp).1, (h.G_mem _ _ _ p.1 p.2 hp).2.1⟩
        have hkap : kap α β (D.G i j ω) (ω i) (ω j) ≤ α (ω i) * β (ω j) * Real.exp (3 * T) := by
          have h1 : α (ω i) * β (ω j) ≤ α (ω i) * β (ω j) * Real.exp (3 * T) :=
            le_mul_of_one_le_right (mul_nonneg (α0 _) (β0 _)) (Real.one_le_exp (by linarith))
          by_cases hg : ω j = 0
          swap
          · rw [kap_nz hG hω hg]
            split_ifs
            exacts [mul_nonneg (mul_nonneg (α0 _) (β0 _)) (Real.exp_pos _).le, h1]
          rcases (D.G i j ω).eq_empty_or_nonempty with he | hne
          · rw [he, kap_empty]; exact h1
          obtain ⟨-, βb, -, sβ⟩ := sm hne
          rw [hg] at h1 ⊢
          rw [kap_nz_z hG hω]
          have hβ00 : 499 / 500 ≤ β 0 := by
            have := add_sum_erase univ β (mem_univ (0 : A))
            linarith
          have hsum : ∑ g, (if (ω i, g) ∈ D.G i j ω then α (ω i) * β g else 0) ≤
              α (ω i) * (2 * T) := by
            rw [hT, mul_sum, mul_sum]
            refine sum_le_sum fun g _ => ?_
            split_ifs with hp
            · exact mul_le_mul_of_nonneg_left (βb g (hG _ hp).2) (α0 _)
            · simp
          have h2 : β 0 + 2 * T ≤ β 0 * Real.exp (3 * T) := by
            have h3 : 1 + 3 * T ≤ Real.exp (3 * T) := by
              have := Real.add_one_le_exp (3 * T); linarith
            have h4 : 2 * T ≤ β 0 * (3 * T) := by
              have := mul_le_mul_of_nonneg_right hβ00 (by linarith : (0 : ℝ) ≤ 3 * T)
              linarith
            calc β 0 + 2 * T ≤ β 0 * (1 + 3 * T) := by rw [mul_add, mul_one]; linarith
              _ ≤ β 0 * Real.exp (3 * T) := mul_le_mul_of_nonneg_left h3 (β0 _)
          calc α (ω i) * β 0 + ∑ g, (if (ω i, g) ∈ D.G i j ω then α (ω i) * β g else 0)
              ≤ α (ω i) * (β 0 + 2 * T) := by rw [mul_add]; linarith
            _ ≤ α (ω i) * (β 0 * Real.exp (3 * T)) := mul_le_mul_of_nonneg_left h2 (α0 _)
            _ = _ := by ring
        rw [D.Qn_couple hb hN rfl hjv, ← hmdef, ← hα, ← hβ, ← eβ, hsplit, mul_add,
          Real.exp_add]
        have h5 : kap α β (D.G i j ω) (ω i) (ω j) ≤
            D.pR i ω * Real.exp (3 * D.SR i (i.val + (n + 1)) ω) * β (ω j) * Real.exp (3 * T) :=
          hkap.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hαle (β0 _)) (Real.exp_pos _).le)
        calc m * kap α β (D.G i j ω) (ω i) (ω j)
            ≤ m * (D.pR i ω * Real.exp (3 * D.SR i (i.val + (n + 1)) ω) * β (ω j) *
                Real.exp (3 * T)) := mul_le_mul_of_nonneg_left h5 hm.le
          _ = _ := by ring
      · -- left bound
        intro j hO ω hω a hn hbs
        by_cases hb : D.OneBlock a (a + (n + 2))
        · exact bL_block j ω a hb hn hbs
        have hiN : a < N := by have := j.isLt; omega
        have hN : a + (n + 2) ≤ N := by have := j.isLt; omega
        set i : Fin N := ⟨a, hiN⟩ with hi
        have hiv : i.val = a := rfl
        have hjv : j.val = a + (n + 1) := by omega
        obtain ⟨hlt, m0, -, -⟩ := C a hN hb i j hiv hjv
        rw [show n + 2 - 1 = n + 1 from rfl]
        have hrhs : 0 ≤ D.pL j ω * Real.exp (3 * D.SL a j ω) * D.Qn (n + 1) a ω :=
          mul_nonneg (mul_nonneg (pL_nonneg h _ _) (Real.exp_pos _).le)
            (f1.nonneg _ (by omega) _)
        rcases (m0 ω).eq_or_lt with hm | hm
        · rw [D.Qn_couple hb hN hiv hjv, ← hm, zero_mul]; exact hrhs
        obtain ⟨α0, β0, αs, βs, sm⟩ := W a hN hb i j hiv hjv ω hm
        have hbs1 : a + 1 ≤ D.bStart j := by
          rw [← hiv]
          by_contra hc
          exact absurd ((bStart_le h.mono).1 (by omega : D.bStart j ≤ i.val)) (not_le.2 hlt)
        have prev := f1.boundL j hO ω hω (a + 1) (by omega) hbs1
        rw [show n + 1 - 1 = n from rfl] at prev
        set m := D.Qn n (a + 1) ω with hmdef
        set α := fun x => D.Qn (n + 1) a (Function.update ω i x) / m with hα
        set β := fun y => D.Qn (n + 1) (a + 1) (Function.update ω j y) / m with hβ
        have eα : m * α (ω i) = D.Qn (n + 1) a ω := by
          simp only [hα, Function.update_eq_self]; rw [mul_div_cancel₀ _ hm.ne']
        have eβ : m * β (ω j) = D.Qn (n + 1) (a + 1) ω := by
          simp only [hβ, Function.update_eq_self]; rw [mul_div_cancel₀ _ hm.ne']
        have hβle : β (ω j) ≤ D.pL j ω * Real.exp (3 * D.SL (a + 1) j ω) := by
          rw [← eβ] at prev
          exact le_of_mul_le_mul_left (by rw [mul_comm m, mul_comm m]; rwa [mul_comm m] at prev) hm
        set T := ∑ x, if (x, ω j) ∈ D.G i j ω then D.pR i (Function.update ω i x) else 0 with hT
        have hsplit : D.SL a j ω = D.SL (a + 1) j ω + T := by
          have hnot : i ∉ ivl (N := N) (a + 1) j.val := by rw [mem_ivl]; omega
          unfold SL
          rw [← ivl_insert_left i hiv (by omega : a < j.val), sum_insert hnot, add_comm]
        have hT0 : 0 ≤ T := sum_nonneg fun g _ => by
          split_ifs
          exacts [pR_nonneg h _ _, le_rfl]
        have hG : ∀ p ∈ D.G i j ω, p.1 ≠ 0 ∧ p.2 ≠ 0 := fun p hp =>
          ⟨(h.G_mem _ _ _ p.1 p.2 hp).1, (h.G_mem _ _ _ p.1 p.2 hp).2.1⟩
        have hkap : kap α β (D.G i j ω) (ω i) (ω j) ≤ α (ω i) * β (ω j) * Real.exp (3 * T) := by
          have h1 : α (ω i) * β (ω j) ≤ α (ω i) * β (ω j) * Real.exp (3 * T) :=
            le_mul_of_one_le_right (mul_nonneg (α0 _) (β0 _)) (Real.one_le_exp (by linarith))
          by_cases hg : ω i = 0
          swap
          · rw [show kap α β (D.G i j ω) (ω i) (ω j) ≤ α (ω i) * β (ω j) * Real.exp (3 * T) ↔
              kap α β (D.G i j ω) (ω i) (ω j) ≤ α (ω i) * β (ω j) * Real.exp (3 * T) from Iff.rfl]
            rw [kap_nz hG hg hω]
            split_ifs
            exacts [mul_nonneg (mul_nonneg (α0 _) (β0 _)) (Real.exp_pos _).le, h1]
          rcases (D.G i j ω).eq_empty_or_nonempty with he | hne
          · rw [he, kap_empty]; exact h1
          obtain ⟨αb, -, sα, -⟩ := sm hne
          rw [hg] at h1 ⊢
          rw [kap_z_nz hG hω]
          have hα00 : 499 / 500 ≤ α 0 := by
            have := add_sum_erase univ α (mem_univ (0 : A))
            linarith
          have hsum : ∑ x, (if (x, ω j) ∈ D.G i j ω then α x * β (ω j) else 0) ≤
              (2 * T) * β (ω j) := by
            rw [hT, mul_sum, sum_mul]
            refine sum_le_sum fun x _ => ?_
            split_ifs with hp
            · exact mul_le_mul_of_nonneg_right (αb x (hG _ hp).1) (β0 _)
            · simp
          have h2 : α 0 + 2 * T ≤ α 0 * Real.exp (3 * T) := by
            have h3 : 1 + 3 * T ≤ Real.exp (3 * T) := by
              have := Real.add_one_le_exp (3 * T); linarith
            have h4 : 2 * T ≤ α 0 * (3 * T) := by
              have := mul_le_mul_of_nonneg_right hα00 (by linarith : (0 : ℝ) ≤ 3 * T)
              linarith
            calc α 0 + 2 * T ≤ α 0 * (1 + 3 * T) := by rw [mul_add, mul_one]; linarith
              _ ≤ α 0 * Real.exp (3 * T) := mul_le_mul_of_nonneg_left h3 (α0 _)
          calc α 0 * β (ω j) + ∑ x, (if (x, ω j) ∈ D.G i j ω then α x * β (ω j) else 0)
              ≤ (α 0 + 2 * T) * β (ω j) := by rw [add_mul]; linarith
            _ ≤ (α 0 * Real.exp (3 * T)) * β (ω j) := mul_le_mul_of_nonneg_right h2 (β0 _)
            _ = _ := by ring
        rw [D.Qn_couple hb hN hiv hjv, ← hmdef, ← hα, ← hβ, ← eα, hsplit, mul_add,
          Real.exp_add]
        have h5 : kap α β (D.G i j ω) (ω i) (ω j) ≤
            α (ω i) * (D.pL j ω * Real.exp (3 * D.SL (a + 1) j ω)) * Real.exp (3 * T) :=
          hkap.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hβle (α0 _)) (Real.exp_pos _).le)
        calc m * kap α β (D.G i j ω) (ω i) (ω j)
            ≤ m * (α (ω i) * (D.pL j ω * Real.exp (3 * D.SL (a + 1) j ω)) * Real.exp (3 * T)) :=
              mul_le_mul_of_nonneg_left h5 hm.le
          _ = _ := by ring

end IData

end Combined.Draw
