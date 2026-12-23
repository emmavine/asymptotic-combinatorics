module

public import RuskeySavage.Selection.TreeReading

@[expose] public section

/-!
# The fictitious leaves of the special ends

A vertex `v` with `s v > 0` (a special end of degree `s v`) receives a leaf `inr v`, by an edge of weight `1`,
so that it becomes regular with `q = s v`: its double is then announced. The leaf is a child of `v`, or its
parent when `v` is a root. The edges to the leaves are always taken, and the other edges keep their law
(`aug_sum`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace SForest

variable (F : SForest V)

/-- The law of the selected edges of a reading, as a sum over the sets of vertices with their parent edge. -/
lemma ex_sel {up down : List V} (O : F.Orders up down) (h : Finset (Sym2 V) → ℝ) :
    Dist.ex (F.runAll (trials up down) init) (fun r => h ((sel r.1).image F.pe)) =
      ∑ T ∈ F.nonroot.powerset, (∏ u, F.kern u (decide (u ∈ T)) T) * h (T.image F.pe) := by
  rw [F.reading_law O fun T _ => h (T.image F.pe)]
  have : ∀ P C, F.hw P C * h ((F.takenSet P C).image F.pe) = ∑ T ∈ F.nonroot.powerset,
      F.hw P C * (if F.takenSet P C = T then 1 else 0) * h (T.image F.pe) := by
    intro P C
    have sub : F.takenSet P C ∈ F.nonroot.powerset := by
      refine mem_powerset.2 fun j hj => F.mem_nonroot.2 fun r => ?_
      rw [takenSet, mem_filter, F.taken_root P C r] at hj
      exact Bool.noConfusion hj.2
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [sum_ite_eq F.nonroot.powerset, if_pos sub]
  simp only [this]
  rw [sum_congr rfl fun P _ => sum_comm, sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [← F.takenSet_law (S := T) fun j hj => F.mem_nonroot.1 (mem_powerset.1 hT hj), sum_mul]
  exact sum_congr rfl fun P _ => by rw [sum_mul]

end SForest

open SForest

/-- What the special ends satisfy. -/
structure Special (F : SForest V) (s : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ s v
  q0 : ∀ v, 0 < s v → F.q v = 0
  small : ∀ v, s v ≤ 1 / 36
  deg : ∀ v, 0 < s v → F.w v + F.mass v = s v
  par : ∀ v, 0 < s v → F.par v ≠ none → F.w v = s v

variable (F : SForest V) (s : V → ℝ) (hs : Special F s)

namespace Aug

def par : V ⊕ V → Option (V ⊕ V)
  | .inl v => if 0 < s v ∧ F.par v = none then some (.inr v) else (F.par v).map .inl
  | .inr v => if 0 < s v ∧ F.par v ≠ none then some (.inl v) else none

def depth : V ⊕ V → ℕ
  | .inl v => F.depth v + 1
  | .inr v => if F.par v = none then F.depth v else F.depth v + 2

def w : V ⊕ V → ℝ
  | .inl v => if 0 < s v ∧ F.par v = none then 1 else F.w v
  | .inr v => if 0 < s v ∧ F.par v ≠ none then 1 else 0

def q : V ⊕ V → ℝ
  | .inl v => if 0 < s v then s v else F.q v
  | .inr _ => 0

def isP : V ⊕ V → Bool
  | .inl v => F.isP v
  | .inr v => !F.isP v

lemma par_inl_eq {j v : V} : par F s (.inl j) = some (.inl v) ↔ F.par j = some v := by
  change (if 0 < s j ∧ F.par j = none then some (Sum.inr j) else (F.par j).map Sum.inl) = some (Sum.inl v) ↔ _
  split_ifs with c
  · simp [c.2]
  · cases F.par j <;> simp

lemma par_inl_inr {j v : V} : par F s (.inl j) = some (.inr v) ↔ j = v ∧ 0 < s v ∧ F.par v = none := by
  change (if 0 < s j ∧ F.par j = none then some (Sum.inr j) else (F.par j).map Sum.inl) = some (Sum.inr v) ↔ _
  split_ifs with c
  · simp only [Option.some.injEq, Sum.inr.injEq]
    constructor
    · rintro rfl; exact ⟨rfl, c.1, c.2⟩
    · exact fun h => h.1
  · constructor
    · intro h; cases hp : F.par j <;> simp [hp] at h
    · rintro ⟨rfl, h⟩; exact absurd h c

lemma par_inr {j : V} {u : V ⊕ V} : par F s (.inr j) = some u ↔ u = .inl j ∧ 0 < s j ∧ F.par j ≠ none := by
  change (if 0 < s j ∧ F.par j ≠ none then some (Sum.inl j) else none) = some u ↔ _
  split_ifs with c
  · simp only [Option.some.injEq, eq_comm (a := Sum.inl j)]
    exact ⟨fun h => ⟨h, c⟩, fun h => h.1⟩
  · simp only [false_iff, reduceCtorEq]
    exact fun h => c h.2

def kidsL (v : V) : Finset (V ⊕ V) :=
  (F.ch v).image .inl ∪ (if 0 < s v ∧ F.par v ≠ none then {Sum.inr v} else ∅)

def kidsR (v : V) : Finset (V ⊕ V) := if 0 < s v ∧ F.par v = none then {Sum.inl v} else ∅

lemma filter_inl (v : V) : univ.filter (fun j => par F s j = some (.inl v)) = kidsL F s v := by
  ext j
  rw [mem_filter]
  unfold kidsL
  rw [mem_union, mem_image]
  rcases j with j | j
  · rw [par_inl_eq]
    have : (Sum.inl j : V ⊕ V) ∉ (if 0 < s v ∧ F.par v ≠ none then ({Sum.inr v} : Finset (V ⊕ V)) else ∅) := by
      split_ifs <;> simp
    simp [F.mem_ch, this]
  · rw [par_inr]
    simp only [mem_univ, true_and, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, false_or]
    constructor
    · rintro ⟨rfl, h⟩
      rw [if_pos h]; exact mem_singleton_self _
    · intro h
      split_ifs at h with c
      · rw [mem_singleton, Sum.inr.injEq] at h
        subst h
        exact ⟨rfl, c⟩
      · exact absurd h (notMem_empty _)

lemma filter_inr (v : V) : univ.filter (fun j => par F s j = some (.inr v)) = kidsR F s v := by
  ext j
  rw [mem_filter]
  unfold kidsR
  rcases j with j | j
  · rw [par_inl_inr]
    constructor
    · rintro ⟨-, rfl, h⟩
      rw [if_pos h]; exact mem_singleton_self _
    · intro h
      split_ifs at h with c
      · rw [mem_singleton, Sum.inl.injEq] at h
        exact ⟨mem_univ _, h, c⟩
      · exact absurd h (notMem_empty _)
  · rw [par_inr]
    constructor
    · rintro ⟨-, h, -⟩
      exact absurd h (by simp)
    · intro h
      split_ifs at h
      · simp at h
      · exact absurd h (notMem_empty _)

lemma w_child {v j : V} (h : F.par j = some v) : w F s (.inl j) = F.w j :=
  if_neg fun c => by rw [h] at c; exact Option.some_ne_none _ c.2

lemma sum_kidsL (v : V) : ∑ j ∈ kidsL F s v, w F s j =
    F.mass v + if 0 < s v ∧ F.par v ≠ none then 1 else 0 := by
  unfold kidsL
  rw [sum_union, sum_image fun a _ b _ e => Sum.inl_injective e]
  · congr 1
    · exact sum_congr rfl fun j hj => w_child F s (F.mem_ch.1 hj)
    · split_ifs with c
      · rw [sum_singleton]; exact if_pos c
      · exact sum_empty
  · rw [disjoint_left]
    intro a h1 h2
    obtain ⟨j, -, rfl⟩ := mem_image.1 h1
    split_ifs at h2
    · simp at h2
    · exact notMem_empty _ h2

lemma sum_kidsR (v : V) : ∑ j ∈ kidsR F s v, w F s j = if 0 < s v ∧ F.par v = none then 1 else 0 := by
  unfold kidsR
  split_ifs with c
  · rw [sum_singleton]; exact if_pos c
  · exact sum_empty

end Aug

open Aug

/-- The forest with its fictitious leaves. -/
def aug (F : SForest V) (s : V → ℝ) (hs : Special F s) : SForest (V ⊕ V) where
  par := Aug.par F s
  depth := Aug.depth F
  depth_par j u h := by
    rcases j with j | j
    · rcases u with u | u
      · have p := (par_inl_eq F s).1 h
        change F.depth j + 1 = F.depth u + 1 + 1
        rw [F.depth_par j u p]
      · obtain ⟨rfl, -, r⟩ := (par_inl_inr F s).1 h
        change F.depth j + 1 = (if F.par j = none then F.depth j else F.depth j + 2) + 1
        rw [if_pos r]
    · obtain ⟨rfl, -, r⟩ := (par_inr F s).1 h
      change (if F.par j = none then F.depth j else F.depth j + 2) = F.depth j + 1 + 1
      rw [if_neg r]
  isP := Aug.isP F
  isP_par j u h := by
    rcases j with j | j
    · rcases u with u | u
      · exact F.isP_par j u ((par_inl_eq F s).1 h)
      · obtain ⟨rfl, -, -⟩ := (par_inl_inr F s).1 h
        change F.isP j = !(!F.isP j)
        rw [Bool.not_not]
    · obtain ⟨rfl, -, -⟩ := (par_inr F s).1 h
      rfl
  w := Aug.w F s
  q := Aug.q F s
  w_nonneg j := by
    rcases j with j | j <;> simp only [Aug.w] <;> split_ifs <;> first | exact F.w_nonneg _ | norm_num
  w_le j := by
    rcases j with j | j <;> simp only [Aug.w] <;> split_ifs <;> first | exact F.w_le _ | norm_num
  q_nonneg j := by
    rcases j with j | j
    · simp only [Aug.q]
      split_ifs
      exacts [hs.nonneg _, F.q_nonneg _]
    · exact le_rfl
  root j h := by
    rcases j with j | j
    · change (if 0 < s j ∧ F.par j = none then some (Sum.inr j) else (F.par j).map Sum.inl) = none at h
      split_ifs at h with c
      have r : F.par j = none := by
        cases hp : F.par j with
        | none => rfl
        | some u => rw [hp] at h; simp at h
      have ns : ¬ 0 < s j := fun a => c ⟨a, r⟩
      exact ⟨(if_neg c).trans (F.root j r).1, (if_neg ns).trans (F.root j r).2⟩
    · change (if 0 < s j ∧ F.par j ≠ none then some (Sum.inl j) else none) = none at h
      split_ifs at h with c
      exact ⟨if_neg c, rfl⟩
  ord j h := by
    rcases j with v | v
    · have ns : ¬ 0 < s v := by
        intro a
        change (if 0 < s v then s v else F.q v) = 0 at h
        rw [if_pos a] at h
        exact a.ne' h
      change (if 0 < s v then s v else F.q v) = 0 at h
      rw [if_neg ns] at h
      rw [filter_inl, sum_kidsL, if_neg fun c => ns c.1, add_zero]
      change (if 0 < s v ∧ F.par v = none then (1 : ℝ) else F.w v) + F.mass v ≤ 1
      rw [if_neg fun c => ns c.1]
      exact F.ord v h
    · rw [filter_inr, sum_kidsR]
      change (if 0 < s v ∧ F.par v ≠ none then (1 : ℝ) else 0) + _ ≤ 1
      by_cases a : 0 < s v
      · by_cases r : F.par v = none
        · simp [a, r]
        · simp [a, r]
      · simp [a]
  reg j h := by
    rcases j with v | v
    · rw [filter_inl, sum_kidsL]
      change (if 0 < s v ∧ F.par v = none then (1 : ℝ) else F.w v) +
        (F.mass v + if 0 < s v ∧ F.par v ≠ none then 1 else 0) = 1 + if 0 < s v then s v else F.q v
      by_cases a : 0 < s v
      · have d := hs.deg v a
        by_cases r : F.par v = none
        · have w0 := (F.root v r).1
          rw [if_pos ⟨a, r⟩, if_neg fun c => c.2 r, if_pos a, add_zero]
          linarith
        · rw [if_neg fun c => r c.2, if_pos ⟨a, r⟩, if_pos a]
          linarith
      · change 0 < (if 0 < s v then s v else F.q v) at h
        rw [if_neg a] at h
        rw [if_neg fun c => a c.1, if_neg fun c => a c.1, if_neg a, add_zero]
        exact F.reg v h
    · exact absurd h (lt_irrefl 0)
  q_le j := by
    rcases j with v | v
    · change (if 0 < s v then s v else F.q v) ≤ (if 0 < s v ∧ F.par v = none then (1 : ℝ) else F.w v)
      by_cases a : 0 < s v
      · rw [if_pos a]
        by_cases r : F.par v = none
        · rw [if_pos ⟨a, r⟩]
          exact (hs.small v).trans (by norm_num)
        · rw [if_neg fun c => r c.2, hs.par v a r]
      · rw [if_neg a, if_neg fun c => a c.1]
        exact F.q_le v
    · change (0 : ℝ) ≤ if 0 < s v ∧ F.par v ≠ none then (1 : ℝ) else 0
      split_ifs <;> norm_num
  q_small j h := by
    rcases j with v | v
    · change (if 0 < s v then s v else F.q v) ≤ 1 / 36
      split_ifs
      exacts [hs.small v, F.q_small v h]
    · change (0 : ℝ) ≤ 1 / 36
      norm_num

/-! ## The law of the edges to the leaves -/

/-- The vertices of `aug` whose parent edge is an edge to a leaf. -/
def Phi : Finset (V ⊕ V) :=
  (univ.filter fun v => 0 < s v ∧ F.par v ≠ none).image .inr ∪
    (univ.filter fun v => 0 < s v ∧ F.par v = none).image .inl

lemma mem_Phi_inr (v : V) : (.inr v : V ⊕ V) ∈ Phi F s ↔ 0 < s v ∧ F.par v ≠ none := by
  simp [Phi]

lemma mem_Phi_inl (v : V) : (.inl v : V ⊕ V) ∈ Phi F s ↔ 0 < s v ∧ F.par v = none := by
  simp [Phi]

lemma aug_nonroot : (aug F s hs).nonroot = F.nonroot.image .inl ∪ Phi F s := by
  ext j
  rw [(aug F s hs).mem_nonroot, mem_union]
  rcases j with v | v
  · change (if 0 < s v ∧ F.par v = none then some (Sum.inr v) else (F.par v).map Sum.inl) ≠ none ↔ _
    rw [mem_Phi_inl]
    have : (Sum.inl v : V ⊕ V) ∈ F.nonroot.image .inl ↔ F.par v ≠ none := by
      simp [F.mem_nonroot]
    rw [this]
    by_cases a : 0 < s v <;> cases h : F.par v <;> simp [a, h]
  · change (if 0 < s v ∧ F.par v ≠ none then some (Sum.inl v) else none) ≠ none ↔ _
    rw [mem_Phi_inr]
    have : (Sum.inr v : V ⊕ V) ∉ F.nonroot.image .inl := by simp
    simp only [this, false_or]
    split_ifs with c <;> simp [c]

/-- The part of a set of `aug` that lives in `F`. -/
def base (T' : Finset (V ⊕ V)) : Finset V := F.nonroot.filter fun v => .inl v ∈ T'

lemma sum_option_sum (f : Option (V ⊕ V) → ℝ) :
    ∑ x, f x = f none + ((∑ v, f (some (.inl v))) + ∑ v, f (some (.inr v))) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]

/-- The decision of an ordinary vertex. -/
lemma kern_ord {v : V} (h : ¬ 0 < F.q v) (a : Bool) (T : Finset V) :
    F.kern v a T = ∑ x, F.muPick v x *
      (if ∀ j ∈ F.ch v, (if a then false else decide (x = some j)) = decide (j ∈ T) then 1 else 0) := by
  unfold kern
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have : ∀ c : Bool, (∀ j ∈ F.ch v, F.outv v a x c j = decide (j ∈ T)) ↔
      (∀ j ∈ F.ch v, (if a then false else decide (x = some j)) = decide (j ∈ T)) := fun c =>
    forall₂_congr fun j _ => by rw [outv, if_neg h]
  simp only [this]
  by_cases c : ∀ j ∈ F.ch v, (if a = true then false else decide (x = some j)) = decide (j ∈ T)
  · simp only [if_pos c]
    rw [← mul_sum, F.muCoin_sum]
  · simp only [if_neg c, sum_const_zero, mul_zero]

/-- The decision of a regular vertex whose parent edge is taken. -/
lemma kern_reg_true {v : V} (h : 0 < F.q v) (T : Finset V) :
    F.kern v true T =
      F.q v / F.w v * (∑ x, F.muPick v x * (if ∀ j ∈ F.ch v, decide (x = some j) = decide (j ∈ T) then 1 else 0)) +
      (1 - F.q v / F.w v) * (if ∀ j ∈ F.ch v, false = decide (j ∈ T) then 1 else 0) := by
  unfold kern
  rw [Fintype.sum_prod_type]
  have : ∀ x : Option V, ∑ c : Bool, (if ∀ j ∈ F.ch v, F.outv v true x c j = decide (j ∈ T)
        then F.muPick v x * F.muCoin v c else 0) =
      F.q v / F.w v * (F.muPick v x * (if ∀ j ∈ F.ch v, decide (x = some j) = decide (j ∈ T) then 1 else 0)) +
      (1 - F.q v / F.w v) * (if ∀ j ∈ F.ch v, false = decide (j ∈ T) then 1 else 0) * F.muPick v x := by
    intro x
    rw [Fintype.sum_bool]
    have t : (∀ j ∈ F.ch v, F.outv v true x true j = decide (j ∈ T)) ↔
        (∀ j ∈ F.ch v, decide (x = some j) = decide (j ∈ T)) :=
      forall₂_congr fun j _ => by rw [outv, if_pos h]; simp
    have f : (∀ j ∈ F.ch v, F.outv v true x false j = decide (j ∈ T)) ↔
        (∀ j ∈ F.ch v, false = decide (j ∈ T)) :=
      forall₂_congr fun j _ => by rw [outv, if_pos h]; simp
    simp only [t, f, muCoin, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> ring
  simp only [this]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, F.muPick_sum, mul_one]

lemma aug_kern_inr (T' : Finset (V ⊕ V)) (sub : T' ⊆ (aug F s hs).nonroot) (v : V) :
    (aug F s hs).kern (.inr v) (decide (.inr v ∈ T')) T' =
      if 0 < s v ∧ F.par v = none then (if .inl v ∈ T' then 1 else 0) else 1 := by
  set G := aug F s hs with hG
  have ch : G.ch (.inr v) = kidsR F s v := filter_inr F s v
  have q : ¬ 0 < G.q (.inr v) := lt_irrefl 0
  rw [kern_ord G q]
  by_cases c : 0 < s v ∧ F.par v = none
  swap
  · rw [if_neg c]
    have e : G.ch (.inr v) = ∅ := by rw [ch]; exact if_neg c
    rw [e]
    simp [G.muPick_sum]
  rw [if_pos c]
  have e : G.ch (.inr v) = {.inl v} := by rw [ch]; exact if_pos c
  have nr : (.inr v : V ⊕ V) ∉ T' := by
    intro m
    have m' := sub m
    rw [aug_nonroot, mem_union, mem_Phi_inr] at m'
    rcases m' with m' | m'
    · simp at m'
    · exact m'.2 c.2
  have w1 : G.w (.inr v) = 0 := if_neg fun k => k.2 c.2
  have wk : G.w (.inl v) = 1 := if_pos c
  have mass : G.mass (.inr v) = 1 := by unfold mass; rw [e, sum_singleton, wk]
  have mu1 : G.muPick (.inr v) (some (.inl v)) = 1 := by
    have p : G.par (.inl v) = some (.inr v) := (par_inl_inr F s).2 ⟨rfl, c⟩
    simp only [muPick, if_pos p, if_neg q, wk, w1, sub_zero, div_one]
  have mu0 : ∀ x, x ≠ some (.inl v) → G.muPick (.inr v) x = 0 := by
    intro x hx
    have := G.muPick_sum (.inr v)
    rw [← add_sum_erase univ _ (mem_univ (some (Sum.inl v))), mu1] at this
    have z : ∑ y ∈ univ.erase (some (Sum.inl v)), G.muPick (.inr v) y = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg fun y _ => G.muPick_nonneg _ y).1 z x
      (mem_erase.2 ⟨hx, mem_univ _⟩)
  rw [Fintype.sum_eq_single (some (.inl v)) fun x hx => by rw [mu0 x hx, zero_mul], mu1, one_mul, e]
  simp [nr]

/-- Sum over the picks of a vertex `inl v` whose leaf is not below it. -/
lemma ch_aug_inl (v : V) : (aug F s hs).ch (.inl v) = kidsL F s v := filter_inl F s v

lemma cond_image (v : V) (T' : Finset (V ⊕ V)) (f : V ⊕ V → Bool) :
    (∀ j ∈ (F.ch v).image (Sum.inl : V → V ⊕ V), f j = decide (j ∈ T')) ↔
      (∀ j ∈ F.ch v, f (.inl j) = decide (j ∈ base F T')) := by
  rw [forall_mem_image]
  refine forall₂_congr fun j hj => ?_
  have : j ∈ base F T' ↔ (.inl j : V ⊕ V) ∈ T' := by
    rw [base, mem_filter, F.mem_nonroot, F.mem_ch.1 hj]
    simp
  simp only [this]

lemma aug_kern_inl (T' : Finset (V ⊕ V)) (sub : T' ⊆ (aug F s hs).nonroot) (v : V)
    (root : 0 < s v → F.par v = none → (.inl v : V ⊕ V) ∈ T') :
    (aug F s hs).kern (.inl v) (decide (.inl v ∈ T')) T' =
      (if 0 < s v ∧ F.par v ≠ none then (if .inr v ∈ T' then 1 else 0) else 1) *
        F.kern v (decide (v ∈ base F T')) (base F T') := by
  set G := aug F s hs with hG
  set T := base F T' with hT
  have memT : F.par v ≠ none → (v ∈ T ↔ (.inl v : V ⊕ V) ∈ T') := by
    intro p
    rw [hT, base, mem_filter, F.mem_nonroot]
    exact ⟨fun h => h.2, fun h => ⟨p, h⟩⟩
  have rootT : F.par v = none → v ∉ T := by
    intro p h
    rw [hT, base, mem_filter, F.mem_nonroot] at h
    exact h.1 p
  have pinl : ∀ j, G.par (.inl j) = some (.inl v) ↔ F.par j = some v := fun j => par_inl_eq F s
  have ch : G.ch (.inl v) = kidsL F s v := ch_aug_inl F s hs v
  by_cases a : 0 < s v
  swap
  · -- not special: the same vertex as in `F`
    have e : G.ch (.inl v) = (F.ch v).image .inl := by
      rw [ch]; unfold kidsL; rw [if_neg fun c => a c.1, union_empty]
    have q : G.q (.inl v) = F.q v := if_neg a
    have w : G.w (.inl v) = F.w v := if_neg fun c => a c.1
    have mass : G.mass (.inl v) = F.mass v := by
      unfold mass
      rw [e, sum_image fun x _ y _ h => Sum.inl_injective h]
      exact sum_congr rfl fun j hj => w_child F s (F.mem_ch.1 hj)
    have abool : decide ((.inl v : V ⊕ V) ∈ T') = decide (v ∈ T) := by
      by_cases p : F.par v = none
      · have n1 : (.inl v : V ⊕ V) ∉ T' := by
          intro m
          have m' := sub m
          rw [aug_nonroot, mem_union, mem_Phi_inl] at m'
          rcases m' with m' | m'
          · obtain ⟨u, hu, h⟩ := mem_image.1 m'
            rw [Sum.inl.injEq] at h
            exact F.mem_nonroot.1 hu (h ▸ p)
          · exact a m'.1
        simp [n1, rootT p]
      · simp only [memT p]
    have mu : ∀ j, G.muPick (.inl v) (some (.inl j)) = F.muPick v (some j) := by
      intro j
      simp only [muPick, pinl, q, mass, w]
      split_ifs with p1 p2
      · have : G.w (.inl j) = F.w j := w_child F s p1
        rw [this]
      · have : G.w (.inl j) = F.w j := w_child F s p1
        rw [this]
      · rfl
    have mur : ∀ u, G.muPick (.inl v) (some (.inr u)) = 0 := by
      intro u
      refine if_neg fun c => ?_
      obtain ⟨h, p, -⟩ := (par_inr F s).1 c
      rw [Sum.inl.injEq] at h
      exact a (h ▸ p)
    have mun : G.muPick (.inl v) none = F.muPick v none := by simp only [muPick, q, mass, w]
    have mc : ∀ b, G.muCoin (.inl v) b = F.muCoin v b := fun b => by simp only [muCoin, q, w]
    rw [if_neg fun c => a c.1, one_mul, abool]
    unfold kern
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_option_sum, Fintype.sum_option]
    have out : ∀ (x : Option (V ⊕ V)) (y : Option V), (∀ j, decide (x = some (.inl j)) = decide (y = some j)) →
        ∀ c, (∀ j ∈ G.ch (.inl v), G.outv (.inl v) (decide (v ∈ T)) x c j = decide (j ∈ T')) ↔
          (∀ j ∈ F.ch v, F.outv v (decide (v ∈ T)) y c j = decide (j ∈ T)) := by
      intro x y h c
      rw [e, cond_image F v T', ← hT]
      refine forall₂_congr fun j _ => ?_
      simp only [outv, q, h]
    have o0 := out none none (fun j => by simp)
    have o1 := fun j : V => out (some (.inl j)) (some j) (fun k => by simp)
    simp only [o0, o1, mu, mur, mun, mc, zero_mul, ite_self, sum_const_zero, add_zero]
  · have Fq : ¬ 0 < F.q v := by rw [hs.q0 v a]; exact lt_irrefl 0
    have q : G.q (.inl v) = s v := if_pos a
    have qpos : 0 < G.q (.inl v) := by rw [q]; exact a
    have d := hs.deg v a
    by_cases p : F.par v = none
    swap
    · -- special, with a parent: the leaf is taken, and nothing else
      rw [if_pos ⟨a, p⟩]
      have wv := hs.par v a p
      have mass0 : F.mass v = 0 := by linarith
      have wj : ∀ j ∈ F.ch v, F.w j = 0 := by
        intro j hj
        exact (sum_eq_zero_iff_of_nonneg fun i _ => F.w_nonneg i).1 mass0 j hj
      have e : G.ch (.inl v) = (F.ch v).image .inl ∪ {.inr v} := by
        rw [ch]; unfold kidsL; rw [if_pos ⟨a, p⟩]
      have w : G.w (.inl v) = s v := (if_neg fun c => p c.2).trans wv
      have wl : G.w (.inr v) = 1 := if_pos ⟨a, p⟩
      have mass : G.mass (.inl v) = 1 := by
        have : G.mass (.inl v) = ∑ j ∈ kidsL F s v, Aug.w F s j := by unfold mass; rw [ch]; rfl
        rw [this, sum_kidsL, if_pos ⟨a, p⟩, mass0, zero_add]
      have mu1 : G.muPick (.inl v) (some (.inr v)) = 1 := by
        have pl : G.par (.inr v) = some (.inl v) := (par_inr F s).2 ⟨rfl, a, p⟩
        simp only [muPick, if_pos pl, if_pos qpos, wl, mass, div_one]
      have mu0 : ∀ x, x ≠ some (.inr v) → G.muPick (.inl v) x = 0 := by
        intro x hx
        have := G.muPick_sum (.inl v)
        rw [← add_sum_erase univ _ (mem_univ (some (Sum.inr v))), mu1] at this
        have z : ∑ y ∈ univ.erase (some (Sum.inr v)), G.muPick (.inl v) y = 0 := by linarith
        exact (sum_eq_zero_iff_of_nonneg fun y _ => G.muPick_nonneg _ y).1 z x
          (mem_erase.2 ⟨hx, mem_univ _⟩)
      have coin : G.q (.inl v) / G.w (.inl v) = 1 := by rw [q, w, div_self a.ne']
      -- the only decision of the leaf side
      have only : ∀ b : Bool, G.kern (.inl v) b T' =
          if ∀ j ∈ G.ch (.inl v), decide ((some (.inr v) : Option (V ⊕ V)) = some j) = decide (j ∈ T')
            then 1 else 0 := by
        intro b
        unfold kern
        rw [Fintype.sum_prod_type, Fintype.sum_eq_single (some (.inr v)) fun x hx =>
          sum_eq_zero fun c _ => by rw [mu0 x hx, zero_mul, ite_self]]
        rw [Fintype.sum_bool]
        have mt : G.muCoin (.inl v) true = 1 := by
          change G.q (.inl v) / G.w (.inl v) = 1
          exact coin
        have mf : G.muCoin (.inl v) false = 0 := by
          change 1 - G.q (.inl v) / G.w (.inl v) = 0
          rw [coin, sub_self]
        have o : ∀ j, G.outv (.inl v) b (some (.inr v)) true j =
            decide ((some (.inr v) : Option (V ⊕ V)) = some j) := by
          intro j
          unfold outv
          rw [if_pos qpos]
          cases b <;> simp
        simp only [mt, mf, mu1, mul_one, mul_zero, ite_self, add_zero, o]
      have Fk : ∀ b : Bool, F.kern v b T = if ∀ j ∈ F.ch v, false = decide (j ∈ T) then 1 else 0 := by
        intro b
        rw [kern_ord F Fq]
        have : ∀ x, F.muPick v x * (if ∀ j ∈ F.ch v, (if b then false else decide (x = some j)) =
              decide (j ∈ T) then (1 : ℝ) else 0) =
            F.muPick v x * (if ∀ j ∈ F.ch v, false = decide (j ∈ T) then 1 else 0) := by
          intro x
          rcases x with _ | u
          · congr 1
            refine if_congr (forall₂_congr fun j _ => ?_) rfl rfl
            simp
          by_cases c : F.par u = some v
          · have : F.muPick v (some u) = 0 := by
              simp only [muPick, if_pos c, wj u (F.mem_ch.2 c), zero_div]
            rw [this, zero_mul, zero_mul]
          · have : F.muPick v (some u) = 0 := if_neg c
            rw [this, zero_mul, zero_mul]
        simp only [this, ← sum_mul, F.muPick_sum, one_mul]
      rw [only, Fk]
      have iff : (∀ j ∈ G.ch (.inl v), decide ((some (.inr v) : Option (V ⊕ V)) = some j) = decide (j ∈ T')) ↔
          ((.inr v : V ⊕ V) ∈ T' ∧ ∀ j ∈ F.ch v, false = decide (j ∈ T)) := by
        rw [e, forall_mem_union, cond_image F v T', ← hT, and_comm]
        refine and_congr ?_ (forall₂_congr fun j _ => by simp)
        simp
      simp only [iff, ite_and]
      split_ifs <;> simp
    · -- special root: its leaf is its parent
      have inT : (.inl v : V ⊕ V) ∈ T' := root a p
      rw [if_neg fun c => c.2 p, one_mul]
      have af : decide (v ∈ T) = false := by simp [rootT p]
      rw [show decide ((.inl v : V ⊕ V) ∈ T') = true by simp [inT], af, kern_reg_true G qpos, kern_ord F Fq]
      have w0 := (F.root v p).1
      have massF : F.mass v = s v := by linarith
      have e : G.ch (.inl v) = (F.ch v).image .inl := by
        rw [ch]; unfold kidsL; rw [if_neg fun c => c.2 p, union_empty]
      have w : G.w (.inl v) = 1 := if_pos ⟨a, p⟩
      have mass : G.mass (.inl v) = s v := by
        have : G.mass (.inl v) = ∑ j ∈ kidsL F s v, Aug.w F s j := by unfold mass; rw [ch]; rfl
        rw [this, sum_kidsL, if_neg fun c => c.2 p, add_zero, massF]
      have mu : ∀ j, G.muPick (.inl v) (some (.inl j)) = F.muPick v (some j) / s v := by
        intro j
        simp only [muPick, pinl, if_pos qpos, if_neg Fq, mass, w0, sub_zero, div_one]
        split_ifs with c
        · have : G.w (.inl j) = F.w j := w_child F s c
          rw [this]
        · rw [zero_div]
      have mur : ∀ u, G.muPick (.inl v) (some (.inr u)) = 0 := by
        intro u
        refine if_neg fun c => ?_
        obtain ⟨h, -, c'⟩ := (par_inr F s).1 c
        rw [Sum.inl.injEq] at h
        exact c' (h ▸ p)
      have mun : G.muPick (.inl v) none = 0 := if_pos qpos
      have munF : F.muPick v none = 1 - s v := by
        simp only [muPick, if_neg Fq, massF, w0, sub_zero, div_one]
      rw [sum_option_sum, Fintype.sum_option, q, w, div_one]
      have c1 : ∀ u : V, (∀ j ∈ G.ch (.inl v), decide ((some (.inl u) : Option (V ⊕ V)) = some j) =
            decide (j ∈ T')) ↔ (∀ j ∈ F.ch v, decide (some u = some j) = decide (j ∈ T)) := by
        intro u
        rw [e, cond_image F v T', ← hT]
        refine forall₂_congr fun j _ => ?_
        simp
      have c0 : (∀ j ∈ G.ch (.inl v), false = decide (j ∈ T')) ↔ (∀ j ∈ F.ch v, false = decide (j ∈ T)) := by
        rw [e, cond_image F v T', ← hT]
      have cn : (∀ j ∈ F.ch v, (if false = true then false else decide ((none : Option V) = some j)) =
            decide (j ∈ T)) ↔ (∀ j ∈ F.ch v, false = decide (j ∈ T)) :=
        forall₂_congr fun j _ => by simp
      have cs : ∀ u : V, (∀ j ∈ F.ch v, (if false = true then false else decide (some u = some j)) =
            decide (j ∈ T)) ↔ (∀ j ∈ F.ch v, decide (some u = some j) = decide (j ∈ T)) :=
        fun u => forall₂_congr fun j _ => by simp
      simp only [c1, c0, cn, cs, mu, mur, mun, munF, zero_mul, sum_const_zero, add_zero, zero_add]
      have : ∀ u : V, F.muPick v (some u) / s v *
            (if ∀ j ∈ F.ch v, decide (some u = some j) = decide (j ∈ T) then (1 : ℝ) else 0) =
          (F.muPick v (some u) *
            (if ∀ j ∈ F.ch v, decide (some u = some j) = decide (j ∈ T) then (1 : ℝ) else 0)) / s v :=
        fun u => by ring
      simp only [this, ← sum_div]
      rw [mul_div_cancel₀ _ a.ne', add_comm]

/-- The product of the local laws of `aug`. -/
lemma aug_prod (T' : Finset (V ⊕ V)) (sub : T' ⊆ (aug F s hs).nonroot) :
    ∏ u, (aug F s hs).kern u (decide (u ∈ T')) T' =
      if Phi F s ⊆ T' then ∏ v, F.kern v (decide (v ∈ base F T')) (base F T') else 0 := by
  rw [Fintype.prod_sum_type, ← prod_mul_distrib]
  split_ifs with c
  · refine prod_congr rfl fun v _ => ?_
    have root : 0 < s v → F.par v = none → (.inl v : V ⊕ V) ∈ T' := fun a p =>
      c ((mem_Phi_inl F s v).2 ⟨a, p⟩)
    rw [aug_kern_inl F s hs T' sub v root, aug_kern_inr F s hs T' sub v]
    have e1 : (if 0 < s v ∧ F.par v ≠ none then (if (.inr v : V ⊕ V) ∈ T' then (1 : ℝ) else 0) else 1) = 1 := by
      split_ifs with h1 h2
      · rfl
      · exact absurd (c ((mem_Phi_inr F s v).2 h1)) h2
      · rfl
    have e2 : (if 0 < s v ∧ F.par v = none then (if (.inl v : V ⊕ V) ∈ T' then (1 : ℝ) else 0) else 1) = 1 := by
      split_ifs with h1 h2
      · rfl
      · exact absurd (root h1.1 h1.2) h2
      · rfl
    rw [e1, e2, one_mul, mul_one]
  · obtain ⟨u, hu, hn⟩ := not_subset.1 c
    rcases u with v | v
    · rw [mem_Phi_inl] at hu
      refine prod_eq_zero (mem_univ v) (mul_eq_zero_of_right _ ?_)
      rw [aug_kern_inr F s hs T' sub v, if_pos hu, if_neg hn]
    · rw [mem_Phi_inr] at hu
      have root : 0 < s v → F.par v = none → (.inl v : V ⊕ V) ∈ T' := fun _ p => absurd p hu.2
      refine prod_eq_zero (mem_univ v) (mul_eq_zero_of_left ?_ _)
      rw [aug_kern_inl F s hs T' sub v root, if_pos hu, if_neg hn, zero_mul]

/-- **The edges to the leaves are always taken, and the others keep the law of `F`.** -/
theorem aug_sum (h : Finset (V ⊕ V) → ℝ) :
    ∑ T' ∈ (aug F s hs).nonroot.powerset, (∏ u, (aug F s hs).kern u (decide (u ∈ T')) T') * h T' =
      ∑ T ∈ F.nonroot.powerset, (∏ v, F.kern v (decide (v ∈ T)) T) * h (T.image .inl ∪ Phi F s) := by
  classical
  set A := (aug F s hs).nonroot.powerset with hA
  have zero : ∑ T' ∈ A, (∏ u, (aug F s hs).kern u (decide (u ∈ T')) T') * h T' =
      ∑ T' ∈ A.filter (fun T' => Phi F s ⊆ T'),
        (∏ v, F.kern v (decide (v ∈ base F T')) (base F T')) * h T' := by
    rw [sum_filter]
    refine sum_congr rfl fun T' hT' => ?_
    rw [aug_prod F s hs T' (mem_powerset.1 hT')]
    split_ifs <;> simp
  rw [zero]
  have disj : ∀ v ∈ F.nonroot, (.inl v : V ⊕ V) ∉ Phi F s := fun v hv m =>
    F.mem_nonroot.1 hv ((mem_Phi_inl F s v).1 m).2
  have back : ∀ T ∈ F.nonroot.powerset, base F (T.image .inl ∪ Phi F s) = T := by
    intro T hT
    ext v
    rw [base, mem_filter, mem_union]
    constructor
    · rintro ⟨n, m | m⟩
      · obtain ⟨u, hu, e⟩ := mem_image.1 m
        rwa [Sum.inl_injective e] at hu
      · exact absurd m (disj v n)
    · intro m
      exact ⟨mem_powerset.1 hT m, Or.inl (mem_image_of_mem _ m)⟩
  refine sum_bij' (fun T' _ => base F T') (fun T _ => T.image .inl ∪ Phi F s) ?_ ?_ ?_ ?_ ?_
  · intro T' _
    exact mem_powerset.2 (filter_subset _ _)
  · intro T hT
    rw [mem_filter, hA, mem_powerset, aug_nonroot]
    exact ⟨union_subset_union (image_subset_image (mem_powerset.1 hT)) Subset.rfl, subset_union_right⟩
  · intro T' hT'
    rw [mem_filter, hA, mem_powerset, aug_nonroot] at hT'
    ext u
    rw [mem_union, mem_image]
    constructor
    · rintro (⟨v, hv, rfl⟩ | m)
      · exact (mem_filter.1 hv).2
      · exact hT'.2 m
    · intro m
      rcases mem_union.1 (hT'.1 m) with k | k
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 k
        exact Or.inl ⟨v, mem_filter.2 ⟨hv, m⟩, rfl⟩
      · exact Or.inr k
  · intro T hT
    exact back T hT
  · intro T' hT'
    have e : (base F T').image .inl ∪ Phi F s = T' := by
      rw [mem_filter, hA, mem_powerset, aug_nonroot] at hT'
      ext u
      rw [mem_union, mem_image]
      constructor
      · rintro (⟨v, hv, rfl⟩ | m)
        · exact (mem_filter.1 hv).2
        · exact hT'.2 m
      · intro m
        rcases mem_union.1 (hT'.1 m) with k | k
        · obtain ⟨v, hv, rfl⟩ := mem_image.1 k
          exact Or.inl ⟨v, mem_filter.2 ⟨hv, m⟩, rfl⟩
        · exact Or.inr k
    rw [e]

end

end Combined.Draw
