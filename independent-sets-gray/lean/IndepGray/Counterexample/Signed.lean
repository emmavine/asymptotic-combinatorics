module

public import IndepGray.Counterexample.Model
public import IndepGray.Parity

/-!
# Signed sums

Independent sets of `H ω` are encoded by configurations: the choice of at most one vertex in each
group, and a subset of the auxiliary graph.  `signed_sum` : the configurations with an A group
occupied on neither side cancel out, through its private vertex; the other ones are all on the
left or all on the right, with opposite signed sums `4 ^ (6 (n + 1))` and `- 4 ^ (6 (n + 1))`.
-/

@[expose] public section

namespace IndepGray

open Finset

/-- Occupied on the left. -/
def lA : Option VA → Bool | some (.l _) => true | _ => false
/-- Occupied on the right. -/
def rA : Option VA → Bool | some (.r _) => true | _ => false
/-- Occupied on the left. -/
def lB : Option VB → Bool | some (.l _) => true | _ => false
/-- Occupied on the right. -/
def rB : Option VB → Bool | some (.r _) => true | _ => false

theorem lA_iff {o : Option VA} : lA o = true ↔ ∃ k, o = some (.l k) := by
  rcases o with _ | (k | k | _) <;> simp [lA]
theorem rA_iff {o : Option VA} : rA o = true ↔ ∃ k, o = some (.r k) := by
  rcases o with _ | (k | k | _) <;> simp [rA]
theorem lB_iff {o : Option VB} : lB o = true ↔ ∃ k, o = some (.l k) := by
  rcases o with _ | (k | k) <;> simp [lB]
theorem rB_iff {o : Option VB} : rB o = true ↔ ∃ k, o = some (.r k) := by
  rcases o with _ | (k | k) <;> simp [rB]

/-- The sign of a choice. -/
def eps {α : Type*} (o : Option α) : ℤ := if o.isSome then -1 else 1

/-- Configurations. -/
abbrev Conf (n : ℕ) := (A n → Option VA) × (B n → Option VB) × Finset (Fin 5)

variable {n : ℕ}

/-- Membership in the set encoded by a configuration. -/
def memb (c : Conf n) : Vtx n → Bool
  | .a i v => decide (c.1 i = some v)
  | .b j v => decide (c.2.1 j = some v)
  | .g d => decide (d ∈ c.2.2)

/-- The set encoded by a configuration. -/
def toSet (c : Conf n) : Finset (Vtx n) := univ.filter fun v => memb c v = true

@[simp] theorem mem_a {c : Conf n} {i v} : Vtx.a i v ∈ toSet c ↔ c.1 i = some v := by
  rw [toSet, mem_filter]; simp [memb]
@[simp] theorem mem_b {c : Conf n} {j v} : Vtx.b j v ∈ toSet c ↔ c.2.1 j = some v := by
  rw [toSet, mem_filter]; simp [memb]
@[simp] theorem mem_g {c : Conf n} {d} : Vtx.g d ∈ toSet c ↔ d ∈ c.2.2 := by
  rw [toSet, mem_filter]; simp [memb]

/-- The configuration encodes an independent set. -/
def Good (ω : Om n) (c : Conf n) : Prop := (H ω).IsIndepSet (toSet c : Set (Vtx n))

theorem good_iff {ω : Om n} {c : Conf n} :
    Good ω c ↔ ∀ v ∈ toSet c, ∀ w ∈ toSet c, v ≠ w → ¬ Rel ω v w := by
  constructor
  · intro h v hv w hw hne hr
    exact h hv hw hne ((H_adj ω v w).2 ⟨hne, Or.inl hr⟩)
  · intro h v hv w hw hne hadj
    rcases ((H_adj ω v w).1 hadj).2 with hr | hr
    · exact h v hv w hw hne hr
    · exact h w hw v hv hne.symm hr

/-! ### Sign and height -/

/-- The sign of a configuration. -/
def sgnC (c : Conf n) : ℤ := (∏ i, eps (c.1 i)) * ((∏ j, eps (c.2.1 j)) * (-1) ^ c.2.2.card)

theorem prod_eps {α : Type*} [Fintype α] [DecidableEq α] (o : Option α) :
    (∏ v, if o = some v then (-1 : ℤ) else 1) = eps o := by
  rcases o with _ | x
  · simp [eps]
  · simp only [Option.some.injEq, prod_ite_eq, mem_univ, eps]; simp

theorem sgn_toSet (c : Conf n) : (-1 : ℤ) ^ (toSet c).card = sgnC c := by
  have h : (-1 : ℤ) ^ (toSet c).card = ∏ v, if v ∈ toSet c then (-1 : ℤ) else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [h, prod_vtx, sgnC]
  congr 1
  · exact prod_congr rfl fun i _ => by simp only [mem_a]; exact prod_eps _
  congr 1
  · exact prod_congr rfl fun i _ => by simp only [mem_b]; exact prod_eps _
  · simp only [mem_g]; rw [prod_ite_mem, univ_inter, prod_const]

/-- `+1` for left vertices, `-1` for right vertices. -/
def ht : Vtx n → ℤ
  | .a _ (.l _) => 1
  | .a _ (.r _) => -1
  | .a _ .p => 0
  | .b _ (.l _) => 1
  | .b _ (.r _) => -1
  | .g _ => 0

theorem abs_ht (v : Vtx n) : |ht v| ≤ 1 := by
  rcases v with ⟨i, k | k | _⟩ | ⟨j, k | k⟩ | c <;> simp [ht]

/-- Number of left groups minus number of right groups. -/
def height (S : Finset (Vtx n)) : ℤ := ∑ v ∈ S, ht v

/-- The four counts. -/
def cX (c : Conf n) : ℕ := (univ.filter fun i => lA (c.1 i) = true).card
def cY (c : Conf n) : ℕ := (univ.filter fun i => rA (c.1 i) = true).card
def cP (c : Conf n) : ℕ := (univ.filter fun j => lB (c.2.1 j) = true).card
def cQ (c : Conf n) : ℕ := (univ.filter fun j => rB (c.2.1 j) = true).card

theorem height_toSet (c : Conf n) :
    height (toSet c) = (cX c + cP c : ℤ) - (cY c + cQ c) := by
  have h : height (toSet c) = ∑ v, if v ∈ toSet c then ht v else 0 := by
    rw [height, sum_ite_mem, univ_inter]
  have eA : ∀ i, (∑ v, if c.1 i = some v then ht (Vtx.a i v : Vtx n) else 0) =
      (if lA (c.1 i) = true then 1 else 0) - (if rA (c.1 i) = true then 1 else 0) := by
    intro i
    rcases c.1 i with _ | x
    · simp [lA, rA]
    · simp only [Option.some.injEq, sum_ite_eq, mem_univ, ite_true]
      rcases x with k | k | _ <;> simp [lA, rA, ht]
  have eB : ∀ j, (∑ v, if c.2.1 j = some v then ht (Vtx.b j v : Vtx n) else 0) =
      (if lB (c.2.1 j) = true then 1 else 0) - (if rB (c.2.1 j) = true then 1 else 0) := by
    intro j
    rcases c.2.1 j with _ | x
    · simp [lB, rB]
    · simp only [Option.some.injEq, sum_ite_eq, mem_univ, ite_true]
      rcases x with k | k <;> simp [lB, rB, ht]
  rw [h, sum_vtx]
  simp only [mem_a, mem_b, mem_g, eA, eB, sum_sub_distrib, sum_boole]
  simp only [ht, ite_self, sum_const_zero, cX, cY, cP, cQ]
  ring

/-! ### Independent sets and configurations -/

theorem toSet_injective : Function.Injective (toSet (n := n)) := by
  intro c c' h
  have h1 : ∀ v, v ∈ toSet c ↔ v ∈ toSet c' := fun v => by rw [h]
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) ?_)
  · ext v; have := h1 (.a i v); simpa using this
  · ext v; have := h1 (.b j v); simpa using this
  · ext d; have := h1 (.g d); simpa using this

theorem exists_conf (ω : Om n) (S : Finset (Vtx n)) (hS : (H ω).IsIndepSet (S : Set (Vtx n))) :
    ∃ c, toSet c = S := by
  classical
  have ua : ∀ i v v', Vtx.a i v ∈ S → Vtx.a i v' ∈ S → v = v' := by
    intro i v v' h h'
    by_contra hne
    exact hS h h' (by simpa using hne) ((H_adj ω _ _).2 ⟨by simpa using hne, Or.inl
      (Or.inl ⟨rfl, hne⟩)⟩)
  have ub : ∀ j v v', Vtx.b j v ∈ S → Vtx.b j v' ∈ S → v = v' := by
    intro i v v' h h'
    by_contra hne
    exact hS h h' (by simpa using hne) ((H_adj ω _ _).2 ⟨by simpa using hne, Or.inl
      (Or.inl ⟨rfl, hne⟩)⟩)
  refine ⟨(fun i => if h : ∃ v, Vtx.a i v ∈ S then some h.choose else none,
    fun j => if h : ∃ v, Vtx.b j v ∈ S then some h.choose else none,
    univ.filter fun d => Vtx.g d ∈ S), ?_⟩
  ext v
  rcases v with ⟨i, v⟩ | ⟨j, v⟩ | d
  · rw [mem_a]
    by_cases h : ∃ v, Vtx.a i v ∈ S
    · simp only [h, dite_eq_left, Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, fun h' => ua i _ _ h.choose_spec h'⟩
    · simp only [h, dite_eq_right, not_false_iff, reduceCtorEq, false_iff]
      exact fun h' => h ⟨v, h'⟩
  · rw [mem_b]
    by_cases h : ∃ v, Vtx.b j v ∈ S
    · simp only [h, dite_eq_left, Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, fun h' => ub j _ _ h.choose_spec h'⟩
    · simp only [h, dite_eq_right, not_false_iff, reduceCtorEq, false_iff]
      exact fun h' => h ⟨v, h'⟩
  · simp

open Classical in
theorem sum_indep {M : Type*} [AddCommMonoid M] (ω : Om n) [Fintype (IndepSet (H ω))]
    (φ : Finset (Vtx n) → M) :
    ∑ S : IndepSet (H ω), φ S.1 = ∑ c ∈ univ.filter (Good ω), φ (toSet c) := by
  symm
  refine sum_bij (fun c hc => (⟨toSet c, (mem_filter.1 hc).2⟩ : IndepSet (H ω)))
    (fun _ _ => mem_univ _) (fun c _ c' _ h => toSet_injective (congrArg Subtype.val h))
    (fun S _ => ?_) (fun _ _ => rfl)
  obtain ⟨c, hc⟩ := exists_conf ω S.1 S.2
  refine ⟨c, mem_filter.2 ⟨mem_univ _, ?_⟩, Subtype.ext hc⟩
  change (H ω).IsIndepSet _
  rw [hc]; exact S.2

/-! ### Cancellation through private vertices -/

/-- Occupied on one side. -/
def occ (o : Option VA) : Bool := lA o || rA o

/-- Toggle the private vertex. -/
def tog : Option VA → Option VA | none => some .p | some .p => none | o => o

theorem tog_tog (o : Option VA) : tog (tog o) = o := by revert o; decide
theorem lA_tog (o : Option VA) : lA (tog o) = lA o := by revert o; decide
theorem rA_tog (o : Option VA) : rA (tog o) = rA o := by revert o; decide
theorem occ_tog (o : Option VA) : occ (tog o) = occ o := by revert o; decide
theorem eps_tog (o : Option VA) (h : occ o = false) : eps (tog o) = - eps o := by
  revert o; decide
theorem tog_mem (o : Option VA) (h : occ o = false) (v : VA) (hv : tog o = some v) : v = .p := by
  revert v; revert o; decide

/-- Some index where a boolean function is false. -/
noncomputable def pk (o : A n → Bool) : A n := open Classical in
  if h : ∃ i, o i = false then h.choose else 0

theorem pk_spec {o : A n → Bool} (h : ∃ i, o i = false) : o (pk o) = false := by
  rw [pk, dite_eq_left h]; exact h.choose_spec

/-- Toggle the private vertex of a free A group. -/
noncomputable def flip (c : Conf n) : Conf n :=
  (Function.update c.1 (pk fun i => occ (c.1 i)) (tog (c.1 (pk fun i => occ (c.1 i)))), c.2)

theorem flip_apply (c : Conf n) (β : Option VA → Bool) (hβ : ∀ o, β (tog o) = β o) (i : A n) :
    β ((flip c).1 i) = β (c.1 i) := by
  simp only [flip, Function.update_apply]
  split_ifs with h
  · subst h; exact hβ _
  · rfl

theorem flip_pk (c : Conf n) : (pk fun i => occ ((flip c).1 i)) = pk fun i => occ (c.1 i) := by
  congr 1; funext i; exact flip_apply c occ occ_tog i

theorem flip_flip (c : Conf n) : flip (flip c) = c := by
  have h := flip_pk c
  refine Prod.ext ?_ rfl
  change Function.update (flip c).1 (pk fun i => occ ((flip c).1 i))
    (tog ((flip c).1 (pk fun i => occ ((flip c).1 i)))) = c.1
  rw [h]
  simp only [flip, Function.update_self, tog_tog, Function.update_idem, Function.update_eq_self]

theorem sgnC_flip (c : Conf n) (h : ∃ i, occ (c.1 i) = false) : sgnC (flip c) = - sgnC c := by
  have hp := pk_spec (o := fun i => occ (c.1 i)) h
  set i₀ := pk fun i => occ (c.1 i) with hi₀
  have e : (∏ i, eps ((flip c).1 i)) = - ∏ i, eps (c.1 i) := by
    rw [← mul_prod_erase univ _ (mem_univ i₀), ← mul_prod_erase univ (fun i => eps (c.1 i))
      (mem_univ i₀)]
    have e1 : (flip c).1 i₀ = tog (c.1 i₀) := by simp only [flip, ← hi₀, Function.update_self]
    have e2 : ∏ i ∈ univ.erase i₀, eps ((flip c).1 i) = ∏ i ∈ univ.erase i₀, eps (c.1 i) :=
      prod_congr rfl fun i hi => by
        simp only [flip, ← hi₀, Function.update_of_ne (ne_of_mem_erase hi)]
    rw [e1, e2, eps_tog _ hp]; ring
  change (∏ i, eps ((flip c).1 i)) * _ = - (_ * _)
  rw [e, neg_mul]; rfl

theorem height_flip (c : Conf n) : height (toSet (flip c)) = height (toSet c) := by
  have h1 : cX (flip c) = cX c := by
    unfold cX; simp only [flip_apply c lA lA_tog]
  have h2 : cY (flip c) = cY c := by
    unfold cY; simp only [flip_apply c rA rA_tog]
  rw [height_toSet, height_toSet, h1, h2]; rfl

theorem good_flip (ω : Om n) (c : Conf n) (h : ∃ i, occ (c.1 i) = false) (hc : Good ω c) :
    Good ω (flip c) := by
  have hp := pk_spec (o := fun i => occ (c.1 i)) h
  set i₀ := pk fun i => occ (c.1 i) with hi₀
  rw [good_iff] at hc ⊢
  have same : ∀ v ∈ toSet (flip c), v ∈ toSet c ∨ v = .a i₀ .p := by
    intro v hv
    rcases v with ⟨i, v⟩ | ⟨j, v⟩ | d
    · rw [mem_a] at hv ⊢
      by_cases hi : i = i₀
      · right
        subst hi
        simp only [flip, ← hi₀, Function.update_self] at hv
        rw [tog_mem _ hp v hv]
      · left
        simpa only [flip, ← hi₀, Function.update_of_ne hi] using hv
    · left; simpa [flip] using hv
    · left; simpa [flip] using hv
  have only : ∀ v, Vtx.a i₀ v ∈ toSet (flip c) → v = .p := by
    intro v hv
    rw [mem_a] at hv
    simp only [flip, ← hi₀, Function.update_self] at hv
    exact tog_mem _ hp v hv
  intro v hv w hw hne hr
  rcases same v hv with hv' | rfl
  · rcases same w hw with hw' | rfl
    · exact hc v hv' w hw' hne hr
    · rcases v with ⟨i, v⟩ | ⟨j, v⟩ | d
      · rcases hr with ⟨rfl, hr⟩ | ⟨k, k', rfl, h2, -⟩
        · exact hr (only v hv)
        · cases h2
      · obtain ⟨k, k', -, h2, -⟩ := hr; cases h2
      · exact hr
  · rcases w with ⟨i, w⟩ | ⟨j, w⟩ | d
    · rcases hr with ⟨rfl, hr⟩ | ⟨k, k', h2, -⟩
      · exact hr (only w hw).symm
      · cases h2
    · obtain ⟨k, k', h2, -⟩ := hr; cases h2
    · obtain ⟨-, -, k, h2⟩ := hr; cases h2

open Classical in
theorem cancel (ω : Om n) (φ : ℤ → ℤ) :
    ∑ c ∈ (univ.filter (Good ω)).filter (fun c => ∃ i, occ (c.1 i) = false),
      φ (height (toSet c)) * sgnC c = 0 := by
  refine sum_involution (fun c _ => flip c) ?_ ?_ ?_ ?_
  · intro c hc
    rw [height_flip, sgnC_flip c (mem_filter.1 hc).2]; ring
  · intro c hc hne he
    have h := sgnC_flip c (mem_filter.1 hc).2
    rw [he] at h
    have : sgnC c = 0 := by linarith
    exact hne (by rw [this, mul_zero])
  · intro c hc
    rw [mem_filter, mem_filter] at hc ⊢
    refine ⟨⟨mem_univ _, good_flip ω c hc.2 hc.1.2⟩, ?_⟩
    obtain ⟨i, hi⟩ := hc.2
    exact ⟨i, by rw [flip_apply c occ occ_tog i, hi]⟩
  · intro c hc; exact flip_flip c

/-! ### The two extreme families -/

/-- Independent subsets of the auxiliary graph. -/
def gadOK (K : Finset (Fin 5)) : Bool := decide (∀ c ∈ K, ∀ d ∈ K, gad c d = false)

/-- A box of configurations. -/
def box (SA : Finset (Option VA)) (SB : Finset (Option VB)) (SK : Finset (Finset (Fin 5))) :
    Finset (Conf n) :=
  Fintype.piFinset (fun _ => SA) ×ˢ (Fintype.piFinset (fun _ => SB) ×ˢ SK)

theorem mem_box {SA SB SK} {c : Conf n} : c ∈ box SA SB SK ↔
    (∀ i, c.1 i ∈ SA) ∧ (∀ j, c.2.1 j ∈ SB) ∧ c.2.2 ∈ SK := by
  simp [box, Fintype.mem_piFinset]

theorem sum_box (SA : Finset (Option VA)) (SB : Finset (Option VB))
    (SK : Finset (Finset (Fin 5))) :
    ∑ c ∈ (box SA SB SK : Finset (Conf n)), sgnC c = (∑ o ∈ SA, eps o) ^ (n + 1) *
      ((∑ o ∈ SB, eps o) ^ (5 * (n + 1)) * ∑ K ∈ SK, (-1) ^ K.card) := by
  have h1 : (∑ o ∈ SA, eps o) ^ (n + 1) =
      ∑ f ∈ Fintype.piFinset (fun _ : A n => SA), ∏ i, eps (f i) := by
    rw [← prod_univ_sum]; simp
  have h2 : (∑ o ∈ SB, eps o) ^ (5 * (n + 1)) =
      ∑ f ∈ Fintype.piFinset (fun _ : B n => SB), ∏ i, eps (f i) := by
    rw [← prod_univ_sum]; simp [mul_comm]
  have h3 : (∑ f ∈ Fintype.piFinset (fun _ : B n => SB), ∏ i, eps (f i)) *
      ∑ K ∈ SK, (-1 : ℤ) ^ K.card =
      ∑ x ∈ Fintype.piFinset (fun _ : B n => SB) ×ˢ SK,
        (∏ i, eps (x.1 i)) * (-1 : ℤ) ^ x.2.card := by
    rw [sum_mul_sum, ← sum_product']
  rw [h1, h2, h3, sum_mul_sum, ← sum_product']
  rfl

/-- All A groups on the left. -/
def leftBox : Finset (Conf n) :=
  box (univ.filter fun o => lA o = true) (univ.filter fun o => rB o = false)
    (univ.filter fun K => gadOK K = true)

/-- All A groups on the right. -/
def rightBox : Finset (Conf n) :=
  box (univ.filter fun o => rA o = true) (univ.filter fun o => lB o = false)
    (univ.filter fun K => gadOK K = true ∧ 0 ∉ K)

theorem sum_leftBox : ∑ c ∈ (leftBox : Finset (Conf n)), sgnC c = 4 ^ (6 * (n + 1)) := by
  rw [leftBox, sum_box]
  have h1 : (∑ o ∈ univ.filter (fun o => lA o = true), eps o) = -4 := by decide
  have h2 : (∑ o ∈ univ.filter (fun o => rB o = false), eps o) = -4 := by decide
  have h3 : (∑ K ∈ univ.filter (fun K => gadOK K = true), (-1 : ℤ) ^ K.card) = 1 := by
    decide +kernel
  rw [h1, h2, h3, mul_one, ← pow_add, show n + 1 + 5 * (n + 1) = 6 * (n + 1) by ring,
    Even.neg_pow ⟨3 * (n + 1), by ring⟩]

theorem sum_rightBox : ∑ c ∈ (rightBox : Finset (Conf n)), sgnC c = - 4 ^ (6 * (n + 1)) := by
  rw [rightBox, sum_box]
  have h1 : (∑ o ∈ univ.filter (fun o => rA o = true), eps o) = -4 := by decide
  have h2 : (∑ o ∈ univ.filter (fun o => lB o = false), eps o) = -4 := by decide
  have h3 : (∑ K ∈ univ.filter (fun K => gadOK K = true ∧ 0 ∉ K), (-1 : ℤ) ^ K.card) = -1 := by
    decide +kernel
  rw [h1, h2, h3, ← mul_assoc, ← pow_add, show n + 1 + 5 * (n + 1) = 6 * (n + 1) by ring,
    Even.neg_pow ⟨3 * (n + 1), by ring⟩]
  ring

/-- The occupied side propagates along the cycle of the A groups. -/
theorem all_left {ω : Om n} {c : Conf n} (hc : Good ω c) (ho : ∀ i, occ (c.1 i) = true)
    {i : A n} (hi : lA (c.1 i) = true) (j : A n) : lA (c.1 j) = true := by
  have step : ∀ i, lA (c.1 i) = true → lA (c.1 (i + 1)) = true := by
    intro i hi
    have h := ho (i + 1)
    rw [occ, Bool.or_eq_true] at h
    refine h.resolve_right fun hr => ?_
    obtain ⟨k, hk⟩ := lA_iff.1 hi
    obtain ⟨k', hk'⟩ := rA_iff.1 hr
    exact good_iff.1 hc _ (mem_a.2 hk) _ (mem_a.2 hk') (by simp)
      (Or.inr ⟨k, k', rfl, rfl, Or.inl rfl⟩)
  have e : ∀ k : ℕ, Fin.ofNat (n + 1) (k + 1) = Fin.ofNat (n + 1) k + 1 := fun k =>
    Fin.ext (by simp [Fin.val_add, Fin.ofNat])
  have all : ∀ k : ℕ, lA (c.1 (i + Fin.ofNat (n + 1) k)) = true := by
    intro k
    induction k with
    | zero => rw [show Fin.ofNat (n + 1) 0 = 0 from rfl, add_zero]; exact hi
    | succ k ih => rw [e, ← add_assoc]; exact step _ ih
  have := all (j - i).val
  rwa [show Fin.ofNat (n + 1) (j - i).val = j - i from
    Fin.ext (Nat.mod_eq_of_lt (j - i).isLt), add_sub_cancel] at this

theorem mem_leftBox {ω : Om n} {c : Conf n} :
    c ∈ leftBox ↔ Good ω c ∧ ∀ i, lA (c.1 i) = true := by
  simp only [leftBox, mem_box, mem_filter, mem_univ, true_and, gadOK, decide_eq_true_eq]
  constructor
  · rintro ⟨hA, hB, hK⟩
    refine ⟨good_iff.2 fun v hv w hw hne hr => ?_, hA⟩
    have nr : ∀ i k, c.1 i ≠ some (.r k) := fun i k h => by
      have := hA i; rw [h] at this; simp [lA] at this
    have nrB : ∀ i k, c.2.1 i ≠ some (.r k) := fun i k h => by
      have := hB i; rw [h] at this; simp [rB] at this
    rcases v with ⟨i, v⟩ | ⟨j, v⟩ | d <;> rcases w with ⟨i', w⟩ | ⟨j', w⟩ | d' <;>
      simp only [mem_a, mem_b, mem_g] at hv hw
    · rcases hr with ⟨rfl, h⟩ | ⟨k, k', rfl, rfl, -⟩
      · rw [hv] at hw; exact h (Option.some.inj hw)
      · exact nr _ _ hw
    · obtain ⟨k, k', rfl, rfl, -⟩ := hr; exact nrB _ _ hw
    · obtain ⟨-, -, k, rfl⟩ := hr; exact nr _ _ hv
    · obtain ⟨k, k', rfl, rfl, -⟩ := hr; exact nr _ _ hw
    · rcases hr with ⟨rfl, h⟩ | ⟨k, k', rfl, rfl, -⟩
      · rw [hv] at hw; exact h (Option.some.inj hw)
      · exact nrB _ _ hw
    · exact hr
    · exact hr
    · exact hr
    · have := hK d hv d' hw; rw [show gad d d' = true from hr] at this; cases this
  · rintro ⟨hc, hA⟩
    rw [good_iff] at hc
    refine ⟨hA, fun j => ?_, fun d hd d' hd' => ?_⟩
    · by_contra h
      obtain ⟨k', hk'⟩ := rB_iff.1 (by simpa using h)
      obtain ⟨k, hk⟩ := lA_iff.1 (hA ((ω.1 5).symm j).1)
      exact hc _ (mem_a.2 hk) _ (mem_b.2 hk') (by simp)
        ⟨k, k', rfl, rfl, ((ω.1 5).symm j).2, by simp⟩
    · by_contra h
      have hg : gad d d' = true := by simpa using h
      have hne : ∀ c d : Fin 5, gad c d = true → c ≠ d := by decide
      exact hc _ (mem_g.2 hd) _ (mem_g.2 hd') (fun e => hne d d' hg (Vtx.g.inj e)) hg

theorem mem_rightBox {ω : Om n} {c : Conf n} :
    c ∈ rightBox ↔ Good ω c ∧ ∀ i, rA (c.1 i) = true := by
  simp only [rightBox, mem_box, mem_filter, mem_univ, true_and, gadOK, decide_eq_true_eq]
  constructor
  · rintro ⟨hA, hB, hK, h0⟩
    refine ⟨good_iff.2 fun v hv w hw hne hr => ?_, hA⟩
    have nl : ∀ i k, c.1 i ≠ some (.l k) := fun i k h => by
      have := hA i; rw [h] at this; simp [rA] at this
    have nlB : ∀ i k, c.2.1 i ≠ some (.l k) := fun i k h => by
      have := hB i; rw [h] at this; simp [lB] at this
    rcases v with ⟨i, v⟩ | ⟨j, v⟩ | d <;> rcases w with ⟨i', w⟩ | ⟨j', w⟩ | d' <;>
      simp only [mem_a, mem_b, mem_g] at hv hw
    · rcases hr with ⟨rfl, h⟩ | ⟨k, k', rfl, rfl, -⟩
      · rw [hv] at hw; exact h (Option.some.inj hw)
      · exact nl _ _ hv
    · obtain ⟨k, k', rfl, rfl, -⟩ := hr; exact nl _ _ hv
    · obtain ⟨-, rfl, -⟩ := hr; exact h0 hw
    · obtain ⟨k, k', rfl, rfl, -⟩ := hr; exact nlB _ _ hv
    · rcases hr with ⟨rfl, h⟩ | ⟨k, k', rfl, rfl, -⟩
      · rw [hv] at hw; exact h (Option.some.inj hw)
      · exact nlB _ _ hv
    · exact hr
    · exact hr
    · exact hr
    · have := hK d hv d' hw; rw [show gad d d' = true from hr] at this; cases this
  · rintro ⟨hc, hA⟩
    rw [good_iff] at hc
    refine ⟨hA, fun j => ?_, fun d hd d' hd' => ?_, fun h0 => ?_⟩
    · by_contra h
      obtain ⟨k, hk⟩ := lB_iff.1 (by simpa using h)
      obtain ⟨k', hk'⟩ := rA_iff.1 (hA ((ω.1 6).symm j).1)
      exact hc _ (mem_b.2 hk) _ (mem_a.2 hk') (by simp)
        ⟨k, k', rfl, rfl, ((ω.1 6).symm j).2, by simp⟩
    · by_contra h
      have hg : gad d d' = true := by simpa using h
      have hne : ∀ c d : Fin 5, gad c d = true → c ≠ d := by decide
      exact hc _ (mem_g.2 hd) _ (mem_g.2 hd') (fun e => hne d d' hg (Vtx.g.inj e)) hg
    · obtain ⟨k, hk⟩ := rA_iff.1 (hA 0)
      exact hc _ (mem_a.2 hk) _ (mem_g.2 h0) (by simp) ⟨rfl, rfl, k, rfl⟩

theorem height_left {ω : Om n} {c : Conf n} (hc : c ∈ leftBox) : 0 < height (toSet c) := by
  have h := (mem_leftBox (ω := ω)).1 hc
  have hB : ∀ j, rB (c.2.1 j) = false := by
    simp only [leftBox, mem_box, mem_filter, mem_univ, true_and] at hc; exact hc.2.1
  have e1 : cX c = n + 1 := by unfold cX; simp [h.2]
  have e2 : cY c = 0 := by
    unfold cY; rw [card_eq_zero, filter_eq_empty_iff]; intro i _ hi
    obtain ⟨k, hk⟩ := lA_iff.1 (h.2 i)
    rw [hk] at hi; simp [rA] at hi
  have e3 : cQ c = 0 := by unfold cQ; simp [hB]
  rw [height_toSet, e1, e2, e3]; push_cast; omega

theorem height_right {ω : Om n} {c : Conf n} (hc : c ∈ rightBox) : height (toSet c) < 0 := by
  have h := (mem_rightBox (ω := ω)).1 hc
  have hB : ∀ j, lB (c.2.1 j) = false := by
    simp only [rightBox, mem_box, mem_filter, mem_univ, true_and] at hc; exact hc.2.1
  have e1 : cY c = n + 1 := by unfold cY; simp [h.2]
  have e2 : cX c = 0 := by
    unfold cX; rw [card_eq_zero, filter_eq_empty_iff]; intro i _ hi
    obtain ⟨k, hk⟩ := rA_iff.1 (h.2 i)
    rw [hk] at hi; simp [lA] at hi
  have e3 : cP c = 0 := by unfold cP; simp [hB]
  rw [height_toSet, e1, e2, e3]; push_cast; omega

theorem occ_split {ω : Om n} {c : Conf n} (hc : Good ω c) (ho : ∀ i, occ (c.1 i) = true) :
    c ∈ leftBox ∨ c ∈ rightBox := by
  have h0 := ho 0
  rw [occ, Bool.or_eq_true] at h0
  rcases h0 with h | h
  · exact Or.inl ((mem_leftBox (ω := ω)).2 ⟨hc, all_left hc ho h⟩)
  · refine Or.inr ((mem_rightBox (ω := ω)).2 ⟨hc, fun i => ?_⟩)
    have hi := ho i
    rw [occ, Bool.or_eq_true] at hi
    refine hi.resolve_left fun hl => ?_
    obtain ⟨k, hk⟩ := lA_iff.1 (all_left hc ho hl 0)
    rw [hk] at h; simp [rA] at h

open Classical in
/-- **The signed sums.** -/
theorem signed_sum (ω : Om n) (φ : ℤ → ℤ) (α β : ℤ) (hα : ∀ x, 0 < x → φ x = α)
    (hβ : ∀ x, x < 0 → φ x = β) :
    ∑ c ∈ univ.filter (Good ω), φ (height (toSet c)) * sgnC c = 4 ^ (6 * (n + 1)) * (α - β) := by
  rw [← sum_filter_add_sum_filter_not (univ.filter (Good ω))
    (fun c => ∃ i, occ (c.1 i) = false), cancel, zero_add]
  have e : (univ.filter (Good ω)).filter (fun c => ¬ ∃ i, occ (c.1 i) = false) =
      leftBox ∪ rightBox := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_union, not_exists, Bool.not_eq_false]
    constructor
    · rintro ⟨hc, ho⟩; exact occ_split hc ho
    · rintro (h | h)
      · have := (mem_leftBox (ω := ω)).1 h
        exact ⟨this.1, fun i => by rw [occ, this.2 i, Bool.true_or]⟩
      · have := (mem_rightBox (ω := ω)).1 h
        exact ⟨this.1, fun i => by rw [occ, this.2 i, Bool.or_true]⟩
  have hd : Disjoint (leftBox : Finset (Conf n)) rightBox := by
    rw [disjoint_left]; intro c h h'
    have h1 := height_left (ω := ω) h
    have h2 := height_right (ω := ω) h'
    omega
  rw [e, sum_union hd]
  rw [sum_congr rfl fun c hc => by rw [hα _ (height_left (ω := ω) hc)], ← mul_sum, sum_leftBox]
  rw [sum_congr rfl fun c hc => by rw [hβ _ (height_right (ω := ω) hc)], ← mul_sum, sum_rightBox]
  ring

end IndepGray
