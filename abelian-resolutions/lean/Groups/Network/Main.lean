module

public import Groups.Steps
public import Groups.Dense.Round

/-!
# `Networks`

`Weak V β`: a symmetric graph on `V` with base points `β : K → V`, through which every `Z : K → {-1, 0, 1}` with sum zero is a flow
which sends and receives at most one unit at each vertex. From `2^k` to `2^(k+1)` base points: exchange inside the pairs so that both
halves have sum zero, then send the values to copies of the two halves. At the end the terminals are joined to the base points.
-/

@[expose] public section

namespace Groups.Network

open Finset

/-- One half of a table with sum zero. -/
lemma exists_halves {K : Type} [Fintype K] [DecidableEq K] (Z : Bool × K → ℤ) (h1 : ∀ p, Z p = -1 ∨ Z p = 0 ∨ Z p = 1)
    (h0 : ∑ p, Z p = 0) : ∃ W : Bool × K → ℤ, (∀ p, W p = -1 ∨ W p = 0 ∨ W p = 1) ∧
      (∀ y, W (true, y) + W (false, y) = Z (true, y) + Z (false, y)) ∧
      (∀ y, Z (true, y) - W (true, y) = -1 ∨ Z (true, y) - W (true, y) = 0 ∨ Z (true, y) - W (true, y) = 1) ∧
      ∀ b, ∑ y, W (b, y) = 0 := by
  have h2 : ∑ y, (Z (true, y) + Z (false, y)) = 0 := by
    rw [sum_add_distrib, ← h0, Fintype.sum_prod_type, Fintype.sum_bool]
  obtain ⟨A, a1, a2, -⟩ := Lists.exists_half (fun (b : Bool) (y : K) => if b then Z (true, y) + Z (false, y) else -(Z (true, y) + Z (false, y)))
    (by rintro (_ | _)
        · simp only [Bool.false_eq_true, if_false]; rw [sum_neg_distrib, h2]; rfl
        · simp only [if_true]; exact h2)
    (fun y => by rw [Fintype.sum_bool]; simp)
  have a3 : ∀ y, _ := fun y => a1 true y
  simp only [if_true] at a3
  refine ⟨fun p => if p.1 then A true p.2 else Z (true, p.2) + Z (false, p.2) - A true p.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, y⟩ <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      have b1 := h1 (true, y) <;> have b2 := h1 (false, y) <;> have b3 := a3 y <;> omega
  · intro y; simp only [Bool.false_eq_true, if_false, if_true]; ring
  · intro y
    simp only [if_true]
    have b1 := h1 (true, y); have b2 := h1 (false, y); have b3 := a3 y
    omega
  · rintro (_ | _) <;> simp only [Bool.false_eq_true, if_false, if_true]
    · rw [sum_sub_distrib, h2, a2]; rfl
    · exact a2 true

/-- The positive part of a value in `{-1, 0, 1}`. -/
def ps (z : ℤ) : ℤ := if z = 1 then 1 else 0

lemma ps_val (z : ℤ) : ps z = 0 ∨ ps z = 1 := by unfold ps; split_ifs <;> simp
lemma ps_one {z : ℤ} (h : ps z = 1) : z = 1 := by unfold ps at h; by_contra h'; rw [if_neg h'] at h; norm_num at h
lemma ps_sub {z : ℤ} (h : z = -1 ∨ z = 0 ∨ z = 1) : ps z - ps (-z) = z ∧ ps z + ps (-z) ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> simp [ps]

/-- The value at a vertex. -/
def exv {K V : Type} [Fintype K] [DecidableEq V] (β : K → V) (Z : K → ℤ) (v : V) : ℤ := ∑ y, if β y = v then Z y else 0

section Ext

variable {K V : Type} [Fintype K] [DecidableEq V] {β : K → V} (hβ : Function.Injective β)

include hβ in
lemma exv_base (Z : K → ℤ) (y : K) : exv β Z (β y) = Z y := by
  classical
  unfold exv
  rw [sum_eq_single y (fun z _ hz => if_neg fun h => hz (hβ h)) (fun h => absurd (mem_univ _) h), if_pos rfl]

lemma exv_out (Z : K → ℤ) {v : V} (h : ∀ y, β y ≠ v) : exv β Z v = 0 := sum_eq_zero fun y _ => if_neg (h y)

include hβ in
lemma exv_ps (Z : K → ℤ) (v : V) : ∑ y, (if β y = v then ps (Z y) else 0) = ps (exv β Z v) := by
  by_cases h : ∃ y, β y = v
  · obtain ⟨y, rfl⟩ := h
    rw [exv_base hβ]
    exact exv_base hβ (fun y => ps (Z y)) y
  · have h : ∀ y, β y ≠ v := fun y e => h ⟨y, e⟩
    rw [exv_out Z h]
    exact exv_out (fun y => ps (Z y)) h

include hβ in
lemma exv_val {Z : K → ℤ} (h : ∀ y, Z y = -1 ∨ Z y = 0 ∨ Z y = 1) (v : V) :
    exv β Z v = -1 ∨ exv β Z v = 0 ∨ exv β Z v = 1 := by
  by_cases h' : ∃ y, β y = v
  · obtain ⟨y, rfl⟩ := h'
    rw [exv_base hβ]; exact h y
  · exact Or.inr (Or.inl (exv_out Z fun y e => h' ⟨y, e⟩))

lemma exv_neg (Z : K → ℤ) (v : V) : exv β (fun y => -Z y) v = -exv β Z v := by
  unfold exv
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun y _ => by split_ifs <;> simp

end Ext

/-- A flow with values `0`, `1` along the arcs `a`, with the given balance, at most one unit in and out at each vertex. -/
structure Flow {V : Type} [Fintype V] (a : V → V → Prop) (d : V → ℤ) (g : V → V → ℤ) : Prop where
  val : ∀ v w, g v w = 0 ∨ (g v w = 1 ∧ a v w)
  out1 : ∀ v, ∑ w, g v w ≤ 1
  in1 : ∀ v, ∑ w, g w v ≤ 1
  bal : ∀ v, ∑ w, g v w - ∑ w, g w v = d v

/-- The weak networks. -/
structure Weak {K V : Type} [Fintype K] [Fintype V] [DecidableEq V] (β : K → V) (a : V → V → Prop) [DecidableRel a] : Prop where
  inj : Function.Injective β
  symm : ∀ v w, a v w → a w v
  irr : ∀ v, ¬a v v
  deg : ∀ v, (univ.filter fun w => a v w).card ≤ 3
  degb : ∀ y, (univ.filter fun w => a (β y) w).card ≤ 2
  flow : ∀ Z : K → ℤ, (∀ y, Z y = -1 ∨ Z y = 0 ∨ Z y = 1) → ∑ y, Z y = 0 → ∃ g, Flow a (exv β Z) g

section Step

variable {K V : Type} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V] (β : K → V) (a : V → V → Prop) [DecidableRel a]

/-- The base points and the copies of the two halves. -/
abbrev Vs (K V : Type) := (Bool × K) ⊕ (Bool × V)

/-- The arcs. -/
def as : Vs K V → Vs K V → Prop
  | .inl p, .inl q => p.1 ≠ q.1 ∧ p.2 = q.2
  | .inl p, .inr q => p.1 = q.1 ∧ β p.2 = q.2
  | .inr p, .inl q => p.1 = q.1 ∧ β q.2 = p.2
  | .inr p, .inr q => p.1 = q.1 ∧ a p.2 q.2

instance : DecidableRel (as β a) := fun v w => by
  rcases v with v | v <;> rcases w with w | w <;> unfold as <;> infer_instance

/-- The flow. -/
def gs (X W : Bool × K → ℤ) (g : Bool → V → V → ℤ) : Vs K V → Vs K V → ℤ
  | .inl p, .inl q => if p.1 ≠ q.1 ∧ p.2 = q.2 then ps (X p) else 0
  | .inl p, .inr q => if p.1 = q.1 ∧ β p.2 = q.2 then ps (W p) else 0
  | .inr p, .inl q => if p.1 = q.1 ∧ β q.2 = p.2 then ps (-W q) else 0
  | .inr p, .inr q => if p.1 = q.1 then g p.1 p.2 q.2 else 0

variable {β a}

lemma sum_and {T : Type} [Fintype T] (b : Bool) (F : Bool × T → ℤ) (p : T → Prop) [DecidablePred p] :
    ∑ q : Bool × T, (if b = q.1 ∧ p q.2 then F q else 0) = ∑ t, if p t then F (b, t) else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> simp

lemma sum_and' {T : Type} [Fintype T] [DecidableEq T] (p : Bool × T) (F : Bool × T → ℤ) :
    ∑ q : Bool × T, (if p.1 ≠ q.1 ∧ p.2 = q.2 then F q else 0) = F (!p.1, p.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  obtain ⟨b, t⟩ := p
  cases b <;> simp

lemma sum_and'' {T : Type} [Fintype T] [DecidableEq T] (p : Bool × T) (F : Bool × T → ℤ) :
    ∑ q : Bool × T, (if q.1 ≠ p.1 ∧ q.2 = p.2 then F q else 0) = F (!p.1, p.2) := by
  rw [← sum_and' p F]
  exact sum_congr rfl fun q _ => by simp only [ne_comm (a := q.1), eq_comm (a := q.2)]

lemma cardZ {T : Type} [Fintype T] (p : T → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℤ) = ∑ x, if p x then 1 else 0 := (sum_boole _ _).symm

variable (β a) in
lemma deg_inl (p : Bool × K) : (univ.filter fun w => as β a (.inl p) w).card ≤ 2 := by
  have h : ((univ.filter fun w => as β a (.inl p) w).card : ℤ) = 2 := by
    rw [cardZ, Fintype.sum_sum_type]
    have h1 : ∑ q, (if as β a (.inl p) (.inl q) then (1 : ℤ) else 0) = 1 := sum_and' p fun _ => 1
    have h2 : ∑ q, (if as β a (.inl p) (.inr q) then (1 : ℤ) else 0) = 1 := by
      refine (sum_and p.1 (fun _ => 1) fun v => β p.2 = v).trans ?_
      rw [sum_ite_eq, if_pos (mem_univ _)]
    rw [h1, h2]; norm_num
  omega

lemma deg_inr (p : Bool × V) : ((univ.filter fun w => as β a (.inr p) w).card : ℤ) =
    exv β (fun _ => 1) p.2 + (univ.filter fun w => a p.2 w).card := by
  rw [cardZ, Fintype.sum_sum_type]
  congr 1
  · exact sum_and p.1 (fun _ => (1 : ℤ)) fun y => β y = p.2
  · rw [cardZ]
    exact sum_and p.1 (fun _ => (1 : ℤ)) fun v => a p.2 v

theorem Weak.step (N : Weak β a) : Weak (Sum.inl : Bool × K → Vs K V) (as β a) := by
  have hβ := N.inj
  refine ⟨Sum.inl_injective, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | v) (w | w) h
    exacts [⟨h.1.symm, h.2.symm⟩, ⟨h.1.symm, h.2⟩, ⟨h.1.symm, h.2⟩, ⟨h.1.symm, N.symm _ _ h.2⟩]
  · rintro (v | v) h
    exacts [h.1 rfl, N.irr _ h.2]
  · rintro (p | p)
    · exact (deg_inl β a p).trans (by norm_num)
    · have h2 : ((univ.filter fun w => a p.2 w).card : ℤ) ≤ 3 := Int.ofNat_le.2 (N.deg p.2)
      refine Int.ofNat_le.1 ((deg_inr p).le.trans ?_)
      by_cases h : ∃ y, β y = p.2
      · obtain ⟨y, hy⟩ := h
        have h3 : ((univ.filter fun w => a (β y) w).card : ℤ) ≤ 2 := Int.ofNat_le.2 (N.degb y)
        rw [← hy, exv_base hβ]
        push_cast
        linarith
      · rw [exv_out _ fun y e => h ⟨y, e⟩, zero_add]
        exact h2
  · exact fun p => deg_inl β a p
  · intro Z hZ h0
    obtain ⟨W, w1, w2, w3, w4⟩ := exists_halves Z hZ h0
    choose g hg using fun b => N.flow (fun y => W (b, y)) (fun y => w1 _) (w4 b)
    set X : Bool × K → ℤ := fun p => Z p - W p with hX
    have X1 : ∀ p, X p = -1 ∨ X p = 0 ∨ X p = 1 := by
      rintro ⟨_ | _, y⟩
      · have := w2 y; have := w3 y
        simp only [hX]; omega
      · exact w3 y
    have X2 : ∀ p : Bool × K, X (!p.1, p.2) = -X p := by
      rintro ⟨_ | _, y⟩ <;> have := w2 y <;> simp only [hX, Bool.not_true, Bool.not_false] <;> omega
    -- the four kinds of sums
    have o1 : ∀ p, ∑ w, gs β X W g (.inl p) w = ps (X p) + ps (W p) := by
      intro p
      rw [Fintype.sum_sum_type]
      congr 1
      · exact sum_and' p fun _ => ps (X p)
      · refine (sum_and p.1 (fun _ => ps (W p)) fun v => β p.2 = v).trans ?_
        rw [sum_ite_eq, if_pos (mem_univ _)]
    have i1 : ∀ p, ∑ w, gs β X W g w (.inl p) = ps (-X p) + ps (-W p) := by
      intro p
      rw [Fintype.sum_sum_type]
      congr 1
      · rw [← X2]; exact sum_and'' p fun q => ps (X q)
      · have := sum_and p.1 (fun _ => ps (-W p)) fun v => β p.2 = v
        rw [sum_ite_eq, if_pos (mem_univ _)] at this
        rw [← this]
        exact sum_congr rfl fun q _ => by simp only [gs, eq_comm (a := q.1)]
    have o2 : ∀ p, ∑ w, gs β X W g (.inr p) w = ps (-exv β (fun y => W (p.1, y)) p.2) + ∑ w, g p.1 p.2 w := by
      intro p
      rw [Fintype.sum_sum_type]
      congr 1
      · refine (sum_and p.1 (fun q => ps (-W q)) fun y => β y = p.2).trans ?_
        rw [← exv_neg, ← exv_ps hβ]
      · have := sum_and p.1 (fun q => g p.1 p.2 q.2) fun _ => True
        simp only [and_true, if_true] at this
        exact this
    have i2 : ∀ p, ∑ w, gs β X W g w (.inr p) = ps (exv β (fun y => W (p.1, y)) p.2) + ∑ w, g p.1 w p.2 := by
      intro p
      rw [Fintype.sum_sum_type]
      congr 1
      · rw [← exv_ps hβ, ← sum_and p.1 (fun q => ps (W q)) fun y => β y = p.2]
        exact sum_congr rfl fun q _ => by simp only [gs, eq_comm (a := q.1)]
      · have := sum_and p.1 (fun q => g p.1 q.2 p.2) fun _ => True
        simp only [and_true, if_true] at this
        rw [← this]
        refine sum_congr rfl fun q _ => ?_
        simp only [gs]
        by_cases h : q.1 = p.1
        · rw [if_pos h, if_pos h.symm, h]
        · rw [if_neg h, if_neg (Ne.symm h)]
    have E1 := fun p : Bool × V => exv_val hβ (Z := fun y => W (p.1, y)) (fun y => w1 _) p.2
    have g0 : ∀ b v w, 0 ≤ g b v w := fun b v w => by rcases (hg b).val v w with h | h <;> omega
    refine ⟨gs β X W g, ?_, ?_, ?_, ?_⟩
    · have it : ∀ (c : Prop) [Decidable c] (z : ℤ), (if c then ps z else 0) = 0 ∨ ((if c then ps z else 0) = 1 ∧ c) := by
        intro c _ z
        split_ifs with h
        · exact (ps_val z).imp id fun h' => ⟨h', h⟩
        · exact Or.inl rfl
      rintro (v | v) (w | w)
      · exact it _ _
      · exact it _ _
      · exact it _ _
      · simp only [gs, as]
        split_ifs with h
        · exact ((hg v.1).val v.2 w.2).imp id fun h' => ⟨h'.1, h, h'.2⟩
        · exact Or.inl rfl
    · rintro (p | p)
      · rw [o1]
        have := hZ p; have := w1 p; have h3 : X p = Z p - W p := rfl
        have := X1 p
        unfold ps; split_ifs <;> omega
      · rw [o2]
        have h1 := (hg p.1).out1 p.2; have h2 := (hg p.1).in1 p.2; have h3 := (hg p.1).bal p.2
        have h4 : 0 ≤ ∑ w, g p.1 p.2 w := sum_nonneg fun w _ => g0 _ _ _
        have h5 : 0 ≤ ∑ w, g p.1 w p.2 := sum_nonneg fun w _ => g0 _ _ _
        unfold ps; split_ifs <;> omega
    · rintro (p | p)
      · rw [i1]
        have := hZ p; have := w1 p; have h3 : X p = Z p - W p := rfl
        have := X1 p
        unfold ps; split_ifs <;> omega
      · rw [i2]
        have h1 := (hg p.1).out1 p.2; have h2 := (hg p.1).in1 p.2; have h3 := (hg p.1).bal p.2
        have h4 : 0 ≤ ∑ w, g p.1 p.2 w := sum_nonneg fun w _ => g0 _ _ _
        have h5 : 0 ≤ ∑ w, g p.1 w p.2 := sum_nonneg fun w _ => g0 _ _ _
        unfold ps; split_ifs <;> omega
    · rintro (p | p)
      · rw [o1, i1, exv_base Sum.inl_injective]
        have h1 := (ps_sub (X1 p)).1; have h2 := (ps_sub (w1 p)).1
        have h3 : X p = Z p - W p := rfl
        omega
      · rw [o2, i2, exv_out Z fun y => Sum.inl_ne_inr]
        have h1 := (ps_sub (E1 p)).1; have h3 := (hg p.1).bal p.2
        omega

end Step

/-- **Weak networks** with `2^k` base points. -/
theorem exists_weak (k : ℕ) : ∃ (K V : Type) (_ : Fintype K) (_ : Fintype V) (_ : DecidableEq K) (_ : DecidableEq V) (β : K → V)
    (a : V → V → Prop) (_ : DecidableRel a), Weak β a ∧ Fintype.card K = 2 ^ k ∧ Fintype.card V = 2 ^ k * (k + 1) := by
  induction k with
  | zero =>
    refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, id, fun _ _ => False, inferInstance,
      ⟨Function.injective_id, fun _ _ h => h, fun _ h => h, fun v => by simp, fun v => by simp, fun Z _ h0 => ?_⟩, rfl, rfl⟩
    refine ⟨fun _ _ => 0, fun _ _ => Or.inl rfl, fun _ => by simp, fun _ => by simp, fun v => ?_⟩
    have h1 : exv id Z v = Z v := exv_base Function.injective_id Z v
    rw [Fintype.sum_unique] at h0
    rw [h1, sum_const_zero, sub_self]
    exact h0.symm
  | succ k ih =>
    obtain ⟨K, V, _, _, _, _, β, a, _, N, h1, h2⟩ := ih
    refine ⟨Bool × K, Vs K V, inferInstance, inferInstance, inferInstance, inferInstance, Sum.inl, as β a, inferInstance, N.step,
      ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_bool, h1, pow_succ]; ring
    · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, h1, h2, pow_succ]; ring

section Terminals

variable {T K V : Type} [Fintype T] [Fintype K] [Fintype V] [DecidableEq T] [DecidableEq V] {β : K → V} {a : V → V → Prop}
  [DecidableRel a] (γ : T → V)

/-- The arcs with the terminals. -/
def at' (a : V → V → Prop) (γ : T → V) : T ⊕ V → T ⊕ V → Prop
  | .inl _, .inl _ => False
  | .inl t, .inr v => γ t = v
  | .inr v, .inl t => γ t = v
  | .inr v, .inr w => a v w

instance : DecidableRel (at' a γ) := fun v w => by
  rcases v with v | v <;> rcases w with w | w <;> unfold at' <;> infer_instance

/-- The flow with the terminals. -/
def gt (f : T → ℤ) (g : V → V → ℤ) : T ⊕ V → T ⊕ V → ℤ
  | .inl _, .inl _ => 0
  | .inl t, .inr v => if γ t = v then ps (f t) else 0
  | .inr v, .inl t => if γ t = v then ps (-f t) else 0
  | .inr v, .inr w => g v w

variable {γ}

lemma deg_terminal (hγ : Function.Injective γ) (h3 : ∀ v, (univ.filter fun w => a v w).card ≤ 3) (v : T ⊕ V) :
    (univ.filter fun w => at' a γ v w).card ≤ 4 := by
  have h : ((univ.filter fun w => at' a γ v w).card : ℤ) ≤ 4 := by
    rw [cardZ, Fintype.sum_sum_type]
    rcases v with t | v
    · have h1 : ∑ q : T, (if at' a γ (.inl t) (.inl q) then (1 : ℤ) else 0) = 0 := sum_eq_zero fun q _ => if_neg id
      have h2 : ∑ q, (if at' a γ (.inl t) (.inr q) then (1 : ℤ) else 0) = 1 := by
        change ∑ q, (if γ t = q then (1 : ℤ) else 0) = 1
        rw [sum_ite_eq, if_pos (mem_univ _)]
      rw [h1, h2]; norm_num
    · have h1 : ∑ q : T, (if at' a γ (.inr v) (.inl q) then (1 : ℤ) else 0) ≤ 1 := by
        change exv γ (fun _ => 1) v ≤ 1
        rcases exv_val hγ (Z := fun _ => 1) (fun _ => Or.inr (Or.inr rfl)) v with h | h | h <;> rw [h] <;> norm_num
      have h2 : ∑ q, (if at' a γ (.inr v) (.inr q) then (1 : ℤ) else 0) = (univ.filter fun w => a v w).card := (cardZ _).symm
      have h4 := h3 v
      rw [h2]; omega
  exact_mod_cast h

/-- The flow of a function on the terminals. -/
theorem flow_terminal (hγ : Function.Injective γ) (hs : ∀ v w, a v w → a w v) {f : T → ℤ}
    (hf : ∀ t, f t = -1 ∨ f t = 0 ∨ f t = 1) {g : V → V → ℤ} (hg : Flow a (exv γ f) g) :
    (∀ v w, gt γ f g v w = 0 ∨ (gt γ f g v w = 1 ∧ at' a γ v w)) ∧
      (∀ t, ∑ w, gt γ f g (.inl t) w = ps (f t) ∧ ∑ w, gt γ f g w (.inl t) = ps (-f t)) ∧
      ∀ v, ∑ w, gt γ f g (.inr v) w = ∑ w, gt γ f g w (.inr v) ∧ ∑ w, gt γ f g (.inr v) w ≤ 1 := by
  refine ⟨?_, fun t => ⟨?_, ?_⟩, fun v => ?_⟩
  · have it : ∀ (c : Prop) [Decidable c] (z : ℤ), (if c then ps z else 0) = 0 ∨ ((if c then ps z else 0) = 1 ∧ c) := by
      intro c _ z
      split_ifs with h
      · exact (ps_val z).imp id fun h' => ⟨h', h⟩
      · exact Or.inl rfl
    rintro (v | v) (w | w)
    exacts [Or.inl rfl, it _ _, it _ _, hg.val v w]
  · rw [Fintype.sum_sum_type]
    simp only [gt, sum_const_zero, zero_add, sum_ite_eq, mem_univ, if_true]
  · rw [Fintype.sum_sum_type]
    simp only [gt, sum_const_zero, zero_add, sum_ite_eq, mem_univ, if_true]
  · have o : ∑ w, gt γ f g (.inr v) w = ps (-exv γ f v) + ∑ w, g v w := by
      rw [Fintype.sum_sum_type, ← exv_neg, ← exv_ps hγ]; rfl
    have i : ∑ w, gt γ f g w (.inr v) = ps (exv γ f v) + ∑ w, g w v := by
      rw [Fintype.sum_sum_type, ← exv_ps hγ]; rfl
    have E := exv_val hγ hf v
    have h1 := hg.out1 v; have h2 := hg.in1 v; have h3 := hg.bal v
    have h4 : 0 ≤ ∑ w, g v w := sum_nonneg fun w _ => by rcases hg.val v w with h | h <;> omega
    have h5 : 0 ≤ ∑ w, g w v := sum_nonneg fun w _ => by rcases hg.val w v with h | h <;> omega
    rw [o, i]
    unfold ps
    constructor <;> split_ifs <;> omega

end Terminals

/-- Powers of two: `|T| ≤ 2^k` and `2^k (k + 1) ≤ 10 |T| log (2 |T|)`. -/
lemma exists_level (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, n ≤ 2 ^ k ∧ (2 ^ k : ℝ) ≤ 2 * n ∧ (k : ℝ) ≤ 2 * Real.log (2 * n) := by
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    rcases Nat.lt_or_ge 1 n with h | h
    · have := (Nat.pow_pred_clog_lt_self 2 h).le
      have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
      calc 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n).pred * 2 := by rw [← pow_succ]; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
        _ ≤ n * 2 := Nat.mul_le_mul_right _ this
        _ = 2 * n := by ring
    · have : n = 1 := by omega
      subst this; simp
  have h3 : (2 ^ Nat.clog 2 n : ℝ) ≤ 2 * n := by exact_mod_cast h2
  refine ⟨Nat.clog 2 n, Nat.le_pow_clog (by norm_num) n, h3, ?_⟩
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 := Real.log_two_gt_d9
  have h6 : (0 : ℝ) ≤ Nat.clog 2 n := Nat.cast_nonneg _
  nlinarith

theorem networks : Networks := by
  classical
  refine ⟨10, fun T _ _ => ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card T) with hT | hT
  · have : IsEmpty T := Fintype.card_eq_zero_iff.1 hT
    refine ⟨Empty, inferInstance, inferInstance, ∅, by simp, by simp [hT], by simp, fun f _ _ => ⟨∅, empty_subset _, ?_, ?_⟩⟩
    · exact fun t => isEmptyElim t
    · exact fun v => v.elim
  obtain ⟨k, k1, k2, k3⟩ := exists_level _ hT
  obtain ⟨K, V, _, _, _, _, β, a, _, N, h1, h2⟩ := exists_weak k
  obtain ⟨σ⟩ : Nonempty (T ↪ K) := Function.Embedding.nonempty_of_card_le (by rw [h1]; exact k1)
  set γ : T → V := fun t => β (σ t) with hγd
  have hγ : Function.Injective γ := N.inj.comp σ.injective
  have n0 : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
  have symm' : ∀ v w, at' a γ v w → at' a γ w v := by
    rintro (v | v) (w | w) h
    exacts [h, h, h, N.symm _ _ h]
  refine ⟨V, inferInstance, inferInstance, univ.filter fun e => at' a γ e.1 e.2, ?_, ?_, fun v => ?_, fun f hf h0 => ?_⟩
  · rintro ⟨v | v, w | w⟩ he h <;> have he := (mem_filter.1 he).2
    · exact he
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · have := Sum.inr_injective h
      subst this
      exact N.irr _ he
  · rw [h2]
    push_cast
    have h3 : (1 : ℝ) / 2 ≤ Real.log (2 * Fintype.card T) := by
      have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 * Fintype.card T by linarith)
      linarith [Real.log_two_gt_d9]
    calc (2 : ℝ) ^ k * (k + 1) ≤ 2 * Fintype.card T * (4 * Real.log (2 * Fintype.card T)) :=
          mul_le_mul k2 (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by
        have : 0 ≤ (Fintype.card T : ℝ) * Real.log (2 * Fintype.card T) := by positivity
        linarith
  · have d1 := deg_terminal (a := a) hγ N.deg v
    have h3 : ((univ.filter fun e : (T ⊕ V) × (T ⊕ V) => at' a γ e.1 e.2).filter fun e => e.1 = v ∨ e.2 = v) ⊆
        ((univ.filter fun w => at' a γ v w).image fun w => (v, w)) ∪ ((univ.filter fun w => at' a γ v w).image fun w => (w, v)) := by
      rintro ⟨x, y⟩ he
      obtain ⟨he, h4⟩ := mem_filter.1 he
      have h6 : at' a γ x y := (mem_filter.1 he).2
      clear he
      dsimp only at h4
      rcases h4 with rfl | rfl
      · exact mem_union_left _ (mem_image.2 ⟨y, mem_filter.2 ⟨mem_univ _, h6⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, symm' _ _ h6⟩, rfl⟩)
    have h4 := (card_le_card h3).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
    have h5 : ((univ.filter fun e : (T ⊕ V) × (T ⊕ V) => at' a γ e.1 e.2).filter fun e => e.1 = v ∨ e.2 = v).card ≤ 10 := by
      omega
    exact_mod_cast h5
  · -- extend `f` by zero to the base points
    have e0 : ∀ v, exv β (exv σ f) v = exv γ f v := by
      intro v
      by_cases h : ∃ y, β y = v
      · obtain ⟨y, rfl⟩ := h
        rw [exv_base N.inj]
        unfold exv
        exact sum_congr rfl fun t _ => by simp only [hγd, N.inj.eq_iff]
      · rw [exv_out _ fun y e => h ⟨y, e⟩, exv_out _ fun t e => h ⟨σ t, e⟩]
    obtain ⟨g, hg⟩ := N.flow (exv σ f) (exv_val σ.injective hf) (by
      unfold exv
      refine (sum_comm.trans (sum_congr rfl fun t _ => ?_)).trans h0
      rw [sum_ite_eq, if_pos (mem_univ _)])
    rw [show exv β (exv σ f) = exv γ f from funext e0] at hg
    obtain ⟨g1, g2, g3⟩ := flow_terminal hγ N.symm hf hg
    set G := gt γ f g with hG
    have co : ∀ v, (((univ.filter fun e : (T ⊕ V) × (T ⊕ V) => G e.1 e.2 = 1).filter fun e => e.1 = v).card : ℤ) = ∑ w, G v w := by
      intro v
      rw [filter_filter, cardZ, Fintype.sum_prod_type, sum_eq_single v]
      · refine sum_congr rfl fun w _ => ?_
        rcases g1 v w with h | h
        · rw [h]; simp [h]
        · rw [h.1]; simp [h.1]
      · exact fun w _ hw => sum_eq_zero fun x _ => if_neg fun h => hw h.2
      · exact fun h => absurd (mem_univ _) h
    have ci : ∀ v, (((univ.filter fun e : (T ⊕ V) × (T ⊕ V) => G e.1 e.2 = 1).filter fun e => e.2 = v).card : ℤ) = ∑ w, G w v := by
      intro v
      rw [filter_filter, cardZ, Fintype.sum_prod_type_right, sum_eq_single v]
      · refine sum_congr rfl fun w _ => ?_
        rcases g1 w v with h | h
        · rw [h]; simp [h]
        · rw [h.1]; simp [h.1]
      · exact fun w _ hw => sum_eq_zero fun x _ => if_neg fun h => hw h.2
      · exact fun h => absurd (mem_univ _) h
    refine ⟨univ.filter fun e => G e.1 e.2 = 1, fun e he => ?_, fun t => ⟨?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
    · have h3 := (mem_filter.1 he).2
      rcases g1 e.1 e.2 with h | h
      · rw [h] at h3; norm_num at h3
      · exact mem_filter.2 ⟨mem_univ _, h.2⟩
    · have := co (.inl t)
      rw [(g2 t).1] at this
      unfold ps at this
      split_ifs at this ⊢ <;> exact_mod_cast this
    · have := ci (.inl t)
      rw [(g2 t).2] at this
      unfold ps at this
      by_cases h : f t = -1
      · rw [if_pos h]; rw [if_pos (by rw [h]; rfl)] at this; exact_mod_cast this
      · rw [if_neg h]; rw [if_neg (by omega)] at this; exact_mod_cast this
    · have := co (.inr v); have h3 := ci (.inr v)
      rw [(g3 v).1, ← h3] at this
      exact_mod_cast this
    · have := co (.inr v)
      have h3 := (g3 v).2
      rw [← this] at h3
      exact_mod_cast h3

end Groups.Network
