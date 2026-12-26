module

public import Spectrum.Steps

/-!
# The theorem of Asratian and Mirumian for regular bipartite multigraphs: `AsratianMirumian`

Every colour class is a map from the rows to the columns; in a factorization all of them are bijective. No alternating path is used:
every recolouring is obtained from Hall's theorem applied to the union of two classes.
-/

@[expose] public section

namespace Spectrum.AM

open Finset Equiv
open scoped Classical

variable {n h : ℕ}

/-- The number of rows which `a` sends to the column `y`. -/
def cnt (a : Fin n → Fin n) (y : Fin n) : ℕ := (univ.filter fun x => a x = y).card

theorem cnt_perm (p : Perm (Fin n)) (y : Fin n) : cnt p y = 1 := by
  unfold cnt
  rw [card_eq_one]
  refine ⟨p.symm y, ?_⟩
  ext x
  rw [mem_filter, mem_singleton]
  exact ⟨fun c => by rw [← c.2, symm_apply_apply], fun c => ⟨mem_univ _, by rw [c, apply_symm_apply]⟩⟩

theorem inj_of_cnt {a : Fin n → Fin n} (c : ∀ y, cnt a y = 1) : Function.Injective a := by
  intro x x' e
  obtain ⟨z, hz⟩ := card_eq_one.1 (c (a x))
  have m : x ∈ univ.filter fun w => a w = a x := mem_filter.2 ⟨mem_univ _, rfl⟩
  have m' : x' ∈ univ.filter fun w => a w = a x := mem_filter.2 ⟨mem_univ _, e.symm⟩
  rw [hz, mem_singleton] at m m'
  rw [m, m']

/-- The union of two classes contains a perfect matching if all columns but one have degree at most `2`, and that one at most `3`. -/
theorem matching (a b : Fin n → Fin n) (y0 : Fin n) (d : ∀ y, y ≠ y0 → cnt a y + cnt b y ≤ 2)
    (d0 : cnt a y0 + cnt b y0 ≤ 3) : ∃ p : Perm (Fin n), ∀ x, p x = a x ∨ p x = b x := by
  have hall : ∀ X : Finset (Fin n), X.card ≤ (X.biUnion fun x => {a x, b x}).card := by
    intro X
    set N := X.biUnion fun x => ({a x, b x} : Finset (Fin n)) with hN
    have half : ∀ f : Fin n → Fin n, (∀ x ∈ X, f x ∈ N) → X.card ≤ ∑ y ∈ N, cnt f y := by
      intro f hf
      rw [card_eq_sum_card_fiberwise (f := f) (t := N) (fun x hx => mem_coe.2 (hf x (mem_coe.1 hx)))]
      exact sum_le_sum fun y _ => card_le_card (filter_subset_filter _ (subset_univ X))
    have ha := half a fun x hx => mem_biUnion.2 ⟨x, hx, mem_insert_self _ _⟩
    have hb := half b fun x hx => mem_biUnion.2 ⟨x, hx, mem_insert_of_mem (mem_singleton_self _)⟩
    have up : ∑ y ∈ N, (cnt a y + cnt b y) ≤ ∑ y ∈ N, (2 + if y = y0 then 1 else 0) := by
      refine sum_le_sum fun y _ => ?_
      split_ifs with e
      · rw [e]; omega
      · have := d y e; omega
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq' N y0] at up
    have : (if y0 ∈ N then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), fun x => ?_⟩
  change f x = a x ∨ f x = b x
  have := mem x
  simpa only [mem_insert, mem_singleton] using this

/-- The other edge of the union. -/
def rest (a b : Fin n → Fin n) (p : Perm (Fin n)) : Fin n → Fin n := fun x => if p x = a x then b x else a x

theorem pair_rest {a b : Fin n → Fin n} {p : Perm (Fin n)} (hp : ∀ x, p x = a x ∨ p x = b x) (x y : Fin n) :
    ((if p x = y then 1 else 0) + if rest a b p x = y then 1 else 0 : ℕ) =
      (if a x = y then 1 else 0) + if b x = y then 1 else 0 := by
  unfold rest
  by_cases c : p x = a x
  · rw [if_pos c, c]
  · rw [if_neg c, (hp x).resolve_left c, add_comm]

theorem cnt_rest {a b : Fin n → Fin n} {p : Perm (Fin n)} (hp : ∀ x, p x = a x ∨ p x = b x) (y : Fin n) :
    1 + cnt (rest a b p) y = cnt a y + cnt b y := by
  rw [← cnt_perm p y]
  unfold cnt
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => pair_rest hp x y

/-! ## States -/

/-- The number of colours of the edge `xy`. -/
def num (g : Fin h → Fin n → Fin n) (x y : Fin n) : ℕ := (univ.filter fun c => g c x = y).card

/-- Replace two classes. -/
def set2 (g : Fin h → Fin n → Fin n) (r s : Fin h) (a b : Fin n → Fin n) : Fin h → Fin n → Fin n :=
  Function.update (Function.update g r a) s b

theorem set2_fst {g : Fin h → Fin n → Fin n} {r s : Fin h} (rs : r ≠ s) (a b) : set2 g r s a b r = a := by
  unfold set2; rw [Function.update_of_ne rs, Function.update_self]

theorem set2_snd (g : Fin h → Fin n → Fin n) (r s : Fin h) (a b) : set2 g r s a b s = b := by
  unfold set2; rw [Function.update_self]

theorem set2_other (g : Fin h → Fin n → Fin n) {r s c : Fin h} (cr : c ≠ r) (cs : c ≠ s) (a b) :
    set2 g r s a b c = g c := by
  unfold set2; rw [Function.update_of_ne cs, Function.update_of_ne cr]

theorem num_set2 (g : Fin h → Fin n → Fin n) {r s : Fin h} (rs : r ≠ s) (a b : Fin n → Fin n)
    (e : ∀ x y, ((if a x = y then 1 else 0) + if b x = y then 1 else 0 : ℕ) =
      (if g r x = y then 1 else 0) + if g s x = y then 1 else 0) (x y : Fin n) : num (set2 g r s a b) x y = num g x y := by
  unfold num
  simp only [card_filter]
  have split : ∀ F : Fin h → ℕ, ∑ c, F c = F r + F s + ∑ c ∈ (univ.erase r).erase s, F c := by
    intro F
    rw [← add_sum_erase univ F (mem_univ r), ← add_sum_erase (univ.erase r) F (mem_erase.2 ⟨rs.symm, mem_univ _⟩),
      add_assoc]
  rw [split, split, set2_fst rs, set2_snd, e]
  refine congrArg _ (sum_congr rfl fun c hc => ?_)
  obtain ⟨cs, hc⟩ := mem_erase.1 hc
  rw [set2_other g (mem_erase.1 hc).1 cs]

/-- All classes are perfect matchings. -/
def Proper (g : Fin h → Fin n → Fin n) : Prop := ∀ c, Function.Injective (g c)

noncomputable def perms {g : Fin h → Fin n → Fin n} (p : Proper g) : Fin h → Perm (Fin n) := fun c =>
  Equiv.ofBijective (g c) (Finite.injective_iff_bijective.1 (p c))

/-- `F'` is obtained from `F` by replacing at most three of the classes of `U`. -/
def Reach (F F' : Fin h → Perm (Fin n)) : Prop := Relation.ReflTransGen Step F F'

theorem step_of {F F' : Fin h → Perm (Fin n)} (m : ∀ x y, mult F x y = mult F' x y) (r s t : Fin h)
    (o : ∀ c, c ≠ r → c ≠ s → c ≠ t → F c = F' c) : Step F F' := by
  refine ⟨m, {r, s, t}, card_le_three, fun c hc => ?_⟩
  simp only [mem_insert, mem_singleton, not_or] at hc
  exact o c hc.1 hc.2.1 hc.2.2

/-- The union of the classes `s` and `t` has degree `2` everywhere: it splits into two matchings. -/
theorem correct (g : Fin h → Fin n → Fin n) {s t : Fin h} (st : s ≠ t) (d : ∀ y, cnt (g s) y + cnt (g t) y = 2)
    (o : ∀ c, c ≠ s → c ≠ t → Function.Injective (g c)) :
    ∃ g', Proper g' ∧ (∀ x y, num g' x y = num g x y) ∧ ∀ c, c ≠ s → c ≠ t → g' c = g c := by
  rcases Nat.eq_zero_or_pos n with n0 | n0
  · subst n0
    exact ⟨g, fun c x => x.elim0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have y0 : Fin n := ⟨0, n0⟩
  obtain ⟨p, hp⟩ := matching (g s) (g t) y0 (fun y _ => (d y).le) (by rw [d]; norm_num)
  have q : ∀ y, cnt (rest (g s) (g t) p) y = 1 := fun y => by
    have a := cnt_rest hp y
    rw [d] at a; omega
  refine ⟨set2 g s t p (rest (g s) (g t) p), fun c => ?_, num_set2 g st _ _ (pair_rest hp),
    fun c cs ct => set2_other g cs ct _ _⟩
  by_cases cs : c = s
  · rw [cs, set2_fst st]; exact p.injective
  by_cases ct : c = t
  · rw [ct, set2_snd]; exact inj_of_cnt q
  rw [set2_other g cs ct]; exact o c cs ct

/-! ## One cycle of `T Δ P` -/

section Cycle

variable (g0 : Fin h → Fin n → Fin n) (P0 : Proper g0) (t : Fin h) (π : Perm (Fin n)) (U : Finset (Fin h))

/-- The columns along the cycle. -/
noncomputable def col (y0 : Fin n) (j : ℕ) : Fin n := (fun y => π ((perms P0 t).symm y))^[j] y0

/-- The rows along the cycle. -/
noncomputable def row (y0 : Fin n) (j : ℕ) : Fin n := (perms P0 t).symm (col g0 P0 t π y0 j)

theorem t_row (y0 : Fin n) (j : ℕ) : g0 t (row g0 P0 t π y0 j) = col g0 P0 t π y0 j :=
  (perms P0 t).apply_symm_apply _

theorem pi_row (y0 : Fin n) (j : ℕ) : π (row g0 P0 t π y0 j) = col g0 P0 t π y0 (j + 1) := by
  unfold col row
  rw [Function.iterate_succ_apply']
  rfl

/-- The class `t` after `j` steps. -/
noncomputable def tau (y0 : Fin n) (j : ℕ) : Fin n → Fin n := fun x =>
  if x ∈ (range j).image (row g0 P0 t π y0) then π x else g0 t x

end Cycle

/-- The state after `j` steps on a cycle: the class `t` is `T j`, the classes `s` and `t` have the defects, and a factorization
which differs from the state only on `s` and `t` is reachable. -/
def Inv (F : Fin h → Perm (Fin n)) (U : Finset (Fin h)) (t : Fin h) (g0 : Fin h → Fin n → Fin n) (T : ℕ → Fin n → Fin n) (y : ℕ → Fin n) (j : ℕ) : Prop :=
  ∃ g : Fin h → Fin n → Fin n, ∃ s ∈ U, s ≠ t ∧ g t = T j ∧
    (∀ a b, num g a b = num g0 a b) ∧ (∀ c ∉ U, g c = g0 c) ∧ (∀ c, c ≠ s → c ≠ t → Function.Injective (g c)) ∧
    (∀ z, cnt (g s) z + (if y j = z then 1 else 0) = 1 + if y 0 = z then 1 else 0) ∧
    (∀ z, cnt (g t) z + (if y 0 = z then 1 else 0) = 1 + if y j = z then 1 else 0) ∧
    ∃ g', Proper g' ∧ (∀ a b, num g' a b = num g0 a b) ∧ (∀ c, c ≠ s → c ≠ t → g' c = g c) ∧
      ∃ F', Reach F F' ∧ ∀ c, (F' c : Fin n → Fin n) = g' c

/-- The colour of an edge of `π`. -/
theorem find_colour (F : Fin h → Perm (Fin n)) (U : Finset (Fin h)) (π : Perm (Fin n)) (in_U : ∀ x, ∃ c ∈ U, F c x = π x)
    (g g0 : Fin h → Fin n → Fin n) (hg0 : g0 = fun c => ⇑(F c)) (nm : ∀ a b, num g a b = num g0 a b)
    (out : ∀ c ∉ U, g c = g0 c) (u : Fin n) : ∃ r ∈ U, g r u = π u := by
  have in_U' : ∀ x, ∃ c ∈ U, g0 c x = π x := fun x => by rw [hg0]; exact in_U x
  clear in_U
  obtain ⟨c, cU, e⟩ := in_U' u
  by_contra no
  push Not at no
  have sub : (univ.filter fun d => g d u = π u) ⊆ (univ.filter fun d => g0 d u = π u).erase c := by
    intro d hd
    have gd := (mem_filter.1 hd).2
    have dU : d ∉ U := fun q => no d q gd
    refine mem_erase.2 ⟨fun q => dU (q ▸ cU), mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [← out d dU]; exact gd
  have le := card_le_card sub
  have mc : c ∈ univ.filter fun d => g0 d u = π u := mem_filter.2 ⟨mem_univ _, e⟩
  rw [card_erase_of_mem mc] at le
  have pos := card_pos.2 ⟨c, mc⟩
  have := nm u (π u)
  unfold num at this
  omega

/-- Two states which differ on `r`, `s`, `t` only give factorizations which are one step apart. -/
theorem reach_step (F F1 : Fin h → Perm (Fin n)) (t : Fin h) (g0 g' g'' : Fin h → Fin n → Fin n) (R1 : Reach F F1)
    (e1 : ∀ c, (F1 c : Fin n → Fin n) = g' c) (p2 : Proper g'') (n1 : ∀ a b, num g' a b = num g0 a b)
    (n2 : ∀ a b, num g'' a b = num g0 a b) (r s : Fin h) (o : ∀ c, c ≠ r → c ≠ s → c ≠ t → g' c = g'' c) :
    ∃ F2, Reach F F2 ∧ ∀ c, (F2 c : Fin n → Fin n) = g'' c := by
  refine ⟨perms p2, R1.tail (step_of (fun a b => ?_) r s t fun c cr cs ct => ?_), fun c => rfl⟩
  · have a1 : mult F1 a b = num g' a b := by
      unfold mult num
      exact congrArg card (filter_congr fun c _ => by rw [e1])
    have a2 : mult (perms p2) a b = num g'' a b := rfl
    rw [a1, a2, n1, n2]
  · refine Equiv.ext fun u => ?_
    change F1 c u = g'' c u
    rw [e1, o c cr cs ct]

/-- One step on the cycle, and the last one. -/
theorem next_step (F : Fin h → Perm (Fin n)) (U : Finset (Fin h)) {t : Fin h} (tU : t ∈ U) (π : Perm (Fin n))
    (in_U : ∀ x, ∃ c ∈ U, F c x = π x) (g0 : Fin h → Fin n → Fin n) (hg0 : g0 = fun c => ⇑(F c))
    (T : ℕ → Fin n → Fin n) (x y : ℕ → Fin n) (m : ℕ) (πx : ∀ j, π (x j) = y (j + 1))
    (colinj : ∀ i j, i < m → j < m → y i = y j → i = j) (colm : y m = y 0)
    (Tsucc : ∀ j, j < m → T (j + 1) = Function.update (T j) (x j) (y (j + 1)) ∧ T j (x j) = y j)
    (cntT : ∀ j, j < m → ∀ z, cnt (T (j + 1)) z + (if y j = z then 1 else 0) =
      cnt (T j) z + if y (j + 1) = z then 1 else 0)
    (j : ℕ) (j0 : 0 < j) (jm : j < m) (I : Inv F U t g0 T y j) :
    (j + 1 < m → Inv F U t g0 T y (j + 1)) ∧
      (j + 1 = m → ∃ g'' : Fin h → Fin n → Fin n, Proper g'' ∧ g'' t = T m ∧ (∀ a b, num g'' a b = num g0 a b) ∧
        (∀ c ∉ U, g'' c = g0 c) ∧ ∃ F', Reach F F' ∧ ∀ c, (F' c : Fin n → Fin n) = g'' c) := by
  have m0 : 0 < m := by omega
  unfold Inv
  obtain ⟨g, s, sU, st, gt, nm, out, others, cs, ct, g', p', n', o', F1, R1, e1⟩ := I
  have find := fun (g : Fin h → Fin n → Fin n) (nm : ∀ a b, num g a b = num g0 a b) (out : ∀ c ∉ U, g c = g0 c) =>
    find_colour F U π in_U g g0 hg0 nm out
  have reachStep := fun (F1 : Fin h → Perm (Fin n)) (g' g'' : Fin h → Fin n → Fin n) => reach_step F F1 t g0 g' g''
  obtain ⟨u1, u2⟩ := Tsucc j jm
  obtain ⟨r, rU, rv⟩ := find g nm out (x j)
  have rt : r ≠ t := by
    intro e
    rw [e, gt, u2, πx] at rv
    have v : y j = y (j + 1) := rv
    rcases Nat.lt_or_ge (j + 1) m with q | q
    · exact absurd (colinj j (j + 1) jm q v) (by omega)
    · rw [show j + 1 = m by omega, colm] at v
      exact absurd (colinj j 0 jm m0 v) (by omega)
  -- shift the colours of the two edges at `x j`
  set a := Function.update (g r) (x j) (y j) with ha
  set g1 := set2 g r t a (T (j + 1)) with hg1
  have nm1 : ∀ p q, num g1 p q = num g0 p q := by
    intro p q
    rw [← nm]
    refine num_set2 g rt _ _ (fun p q => ?_) p q
    rw [u1, gt]
    by_cases e : p = x j
    · rw [e, ha, Function.update_self, Function.update_self, rv, u2, πx, add_comm]
    · rw [ha, Function.update_of_ne e, Function.update_of_ne e]
  have g1t : g1 t = T (j + 1) := set2_snd _ _ _ _ _
  have g1r : g1 r = a := set2_fst rt _ _
  have ca : ∀ z, cnt a z + (if y (j + 1) = z then 1 else 0) = cnt (g r) z + if y j = z then 1 else 0 := by
    intro z
    unfold cnt
    simp only [card_filter]
    rw [← add_sum_erase univ (fun w => if a w = z then 1 else 0) (mem_univ (x j)),
      ← add_sum_erase univ (fun w => if g r w = z then 1 else 0) (mem_univ (x j))]
    have o : ∑ w ∈ univ.erase (x j), (if a w = z then 1 else 0) = ∑ w ∈ univ.erase (x j), (if g r w = z then 1 else 0) :=
      sum_congr rfl fun w hw => by rw [ha, Function.update_of_ne (mem_erase.1 hw).1]
    have v : a (x j) = y j := Function.update_self _ _ _
    rw [o, v, rv, πx]
    omega
  have ct1 : ∀ z, cnt (g1 t) z + (if y 0 = z then 1 else 0) = 1 + if y (j + 1) = z then 1 else 0 := by
    intro z
    have p := cntT j jm z
    have q := ct z
    rw [gt] at q
    rw [g1t]
    omega
  have outg1 : ∀ c ∉ U, g1 c = g0 c := fun c hc =>
    (set2_other g (fun e => hc (by rw [e]; exact rU)) (fun e => hc (by rw [e]; exact tU)) _ _).trans (out c hc)
  by_cases rs : r = s
  · -- the same colour: the invariant holds again
    have cs1 : ∀ z, cnt (g1 s) z + (if y (j + 1) = z then 1 else 0) = 1 + if y 0 = z then 1 else 0 := by
      intro z
      have p := ca z
      have q := cs z
      rw [← rs] at q
      rw [← rs, g1r]
      omega
    have others1 : ∀ c, c ≠ s → c ≠ t → Function.Injective (g1 c) := fun c c1 c2 => by
      rw [hg1, set2_other g (rs.symm ▸ c1) c2]; exact others c c1 c2
    constructor
    · intro jm1
      obtain ⟨g2, p2, n2, o2⟩ := correct g1 st (fun z => by
        have p := cs1 z
        have q := ct1 z
        omega) others1
      obtain ⟨F2, R2, e2⟩ := reachStep F1 g' g2 R1 e1 p2 n' (fun a b => (n2 a b).trans (nm1 a b)) s r
        (fun c c1 _ c2 => by rw [o' c c1 c2, o2 c c1 c2, hg1, set2_other g (rs.symm ▸ c1) c2])
      exact ⟨g1, s, sU, st, g1t, nm1, outg1, others1, cs1, ct1, g2, p2, fun a b => (n2 a b).trans (nm1 a b), o2,
        F2, R2, e2⟩
    · intro jm1
      have ym : y (j + 1) = y 0 := by rw [jm1, colm]
      have pr : Proper g1 := by
        intro c
        by_cases c1 : c = s
        · rw [c1]
          refine inj_of_cnt fun z => ?_
          have p := cs1 z
          rw [ym] at p
          omega
        by_cases c2 : c = t
        · rw [c2]
          refine inj_of_cnt fun z => ?_
          have p := ct1 z
          rw [ym] at p
          omega
        exact others1 c c1 c2
      obtain ⟨F2, R2, e2⟩ := reachStep F1 g' g1 R1 e1 pr n' nm1 s r
        (fun c c1 _ c2 => by rw [o' c c1 c2, hg1, set2_other g (rs.symm ▸ c1) c2])
      exact ⟨g1, pr, by rw [g1t, jm1], nm1, outg1, F2, R2, e2⟩
  · -- another colour
    have sr : s ≠ r := Ne.symm rs
    have g1s : g1 s = g s := set2_other g sr st _ _
    have sum : ∀ z, cnt a z + cnt (g s) z + (if y (j + 1) = z then 1 else 0) = 2 + if y 0 = z then 1 else 0 := by
      intro z
      have p := ca z
      have q := cs z
      have w : cnt (g r) z = 1 := by
        obtain ⟨_, _⟩ := (⟨trivial, trivial⟩ : True ∧ True)
        have inj := others r rs rt
        exact cnt_perm (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)) z
      omega
    obtain ⟨p, hp⟩ := matching a (g s) (y 0) (fun z ne => by
        have q := sum z
        rw [if_neg (Ne.symm ne)] at q
        split_ifs at q <;> omega) (by
        have q := sum (y 0)
        rw [if_pos rfl] at q
        split_ifs at q <;> omega)
    set b := rest a (g s) p with hb
    set g2 := set2 g1 r s p b with hg2
    have nm2 : ∀ u v, num g2 u v = num g0 u v := by
      intro u v
      rw [← nm1]
      refine num_set2 g1 rs _ _ (fun u v => ?_) u v
      rw [g1r, g1s]
      exact pair_rest hp u v
    have g2t : g2 t = T (j + 1) := (set2_other g1 rt.symm st.symm _ _).trans g1t
    have g2s : g2 s = b := set2_snd _ _ _ _ _
    have g2r : g2 r = p := set2_fst rs _ _
    have cs2 : ∀ z, cnt (g2 s) z + (if y (j + 1) = z then 1 else 0) = 1 + if y 0 = z then 1 else 0 := by
      intro z
      have q := sum z
      have w := cnt_rest hp z
      rw [← hb] at w
      rw [g2s]
      omega
    have ct2 : ∀ z, cnt (g2 t) z + (if y 0 = z then 1 else 0) = 1 + if y (j + 1) = z then 1 else 0 := by
      intro z
      rw [g2t, ← g1t]; exact ct1 z
    have others2 : ∀ c, c ≠ s → c ≠ t → Function.Injective (g2 c) := fun c c1 c2 => by
      by_cases c3 : c = r
      · rw [c3, g2r]; exact p.injective
      rw [hg2, set2_other g1 c3 c1, hg1, set2_other g c3 c2]; exact others c c1 c2
    have out2 : ∀ c ∉ U, g2 c = g0 c := fun c hc =>
      (set2_other g1 (fun e => hc (by rw [e]; exact rU)) (fun e => hc (by rw [e]; exact sU)) _ _).trans (outg1 c hc)
    have keep : ∀ c, c ≠ r → c ≠ s → c ≠ t → g2 c = g c := fun c c1 c2 c3 => by
      rw [hg2, set2_other g1 c1 c2, hg1, set2_other g c1 c3]
    constructor
    · intro jm1
      obtain ⟨g3, p3, n3, o3⟩ := correct g2 st (fun z => by
        have u := cs2 z
        have v := ct2 z
        omega) others2
      obtain ⟨F2, R2, e2⟩ := reachStep F1 g' g3 R1 e1 p3 n' (fun a b => (n3 a b).trans (nm2 a b)) r s
        (fun c c1 c2 c3 => by rw [o' c c2 c3, o3 c c2 c3, keep c c1 c2 c3])
      exact ⟨g2, s, sU, st, g2t, nm2, out2, others2, cs2, ct2, g3, p3, fun a b => (n3 a b).trans (nm2 a b), o3,
        F2, R2, e2⟩
    · intro jm1
      have ym : y (j + 1) = y 0 := by rw [jm1, colm]
      have pr : Proper g2 := by
        intro c
        by_cases c1 : c = s
        · rw [c1]
          refine inj_of_cnt fun z => ?_
          have u := cs2 z
          rw [ym] at u
          omega
        by_cases c2 : c = t
        · rw [c2]
          refine inj_of_cnt fun z => ?_
          have u := ct2 z
          rw [ym] at u
          omega
        exact others2 c c1 c2
      obtain ⟨F2, R2, e2⟩ := reachStep F1 g' g2 R1 e1 pr n' nm2 r s
        (fun c c1 c2 c3 => by rw [o' c c2 c3, keep c c1 c2 c3])
      exact ⟨g2, pr, by rw [g2t, jm1], nm2, out2, F2, R2, e2⟩

/-- **One cycle.** The class `t` of a factorization is changed on a cycle of `T Δ π` into `π`. -/
theorem one_cycle (F : Fin h → Perm (Fin n)) (U : Finset (Fin h)) {t : Fin h} (tU : t ∈ U) (π : Perm (Fin n))
    (in_U : ∀ x, ∃ c ∈ U, F c x = π x) (x0 : Fin n) (bad : F t x0 ≠ π x0) :
    ∃ F', Reach F F' ∧ (∀ x y, mult F' x y = mult F x y) ∧ (∀ c ∉ U, F' c = F c) ∧
      (univ.filter fun x => F t x = π x) ⊂ univ.filter fun x => F' t x = π x := by
  set g0 : Fin h → Fin n → Fin n := fun c => F c with hg0
  have P0 : Proper g0 := fun c => (F c).injective
  have pF : perms P0 = F := funext fun c => Equiv.ext fun x => rfl
  set τ := F t with hτ
  set σ : Perm (Fin n) := τ.symm.trans π with hσ
  set y0 := τ x0 with hy0
  set m := Function.minimalPeriod σ y0 with hm
  have m0 : 0 < m := by
    refine Function.minimalPeriod_pos_of_mem_periodicPts (Function.mk_mem_periodicPts (n := orderOf σ) (orderOf_pos σ) ?_)
    change σ^[orderOf σ] y0 = y0
    rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
  have per : σ^[m] y0 = y0 := Function.iterate_minimalPeriod
  have m1 : m ≠ 1 := by
    intro e
    rw [e, Function.iterate_one] at per
    change π (τ.symm y0) = y0 at per
    rw [hy0, symm_apply_apply] at per
    exact bad per.symm
  have colv : ∀ j, col g0 P0 t π y0 j = σ^[j] y0 := fun j => by unfold col; rw [pF]; rfl
  have colinj : ∀ i j, i < m → j < m → col g0 P0 t π y0 i = col g0 P0 t π y0 j → i = j := by
    intro i j hi hj e
    rw [colv, colv] at e
    exact Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := y0) hi hj e
  have colm : col g0 P0 t π y0 m = col g0 P0 t π y0 0 := by
    rw [colv, colv, per]; rfl
  set x := row g0 P0 t π y0 with hx
  set y := col g0 P0 t π y0 with hy
  have gx : ∀ j, g0 t (x j) = y j := t_row g0 P0 t π y0
  have πx : ∀ j, π (x j) = y (j + 1) := pi_row g0 P0 t π y0
  have xinj : ∀ i j, i < m → j < m → x i = x j → i = j := by
    intro i j hi hj e
    exact colinj i j hi hj (by rw [← gx, ← gx, e])
  set T := tau g0 P0 t π y0 with hT
  have T0 : T 0 = g0 t := by
    funext u; simp [hT, tau]
  have Tsucc : ∀ j, j < m → T (j + 1) = Function.update (T j) (x j) (y (j + 1)) ∧ T j (x j) = y j := by
    intro j jm
    have nm : x j ∉ (range j).image x := by
      intro c
      obtain ⟨i, hi, e⟩ := mem_image.1 c
      have ij := mem_range.1 hi
      have := xinj i j (by omega) jm e
      omega
    constructor
    · funext u
      by_cases e : u = x j
      · rw [e, Function.update_self]
        simp only [hT, tau, ← hx]
        rw [if_pos (mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_self j))), πx]
      · rw [Function.update_of_ne e]
        simp only [hT, tau, ← hx]
        have : (u ∈ (range (j + 1)).image x) = (u ∈ (range j).image x) := by
          rw [range_add_one, image_insert, mem_insert]
          exact propext (or_iff_right e)
        simp only [this]
    · simp only [hT, tau, ← hx]
      rw [if_neg nm, gx]
  -- the columns which `T j` covers
  have cntT : ∀ j, j < m → ∀ z, cnt (T (j + 1)) z + (if y j = z then 1 else 0) =
      cnt (T j) z + if y (j + 1) = z then 1 else 0 := by
    intro j jm z
    obtain ⟨u, v⟩ := Tsucc j jm
    unfold cnt
    simp only [card_filter]
    rw [← add_sum_erase univ (fun w => if T (j + 1) w = z then 1 else 0) (mem_univ (x j)),
      ← add_sum_erase univ (fun w => if T j w = z then 1 else 0) (mem_univ (x j))]
    have o : ∑ w ∈ univ.erase (x j), (if T (j + 1) w = z then 1 else 0) =
        ∑ w ∈ univ.erase (x j), (if T j w = z then 1 else 0) :=
      sum_congr rfl fun w hw => by rw [u, Function.update_of_ne (mem_erase.1 hw).1]
    rw [o, v, u, Function.update_self]
    omega
  have find := fun (g : Fin h → Fin n → Fin n) (nm : ∀ a b, num g a b = num g0 a b) (out : ∀ c ∉ U, g c = g0 c) =>
    find_colour F U π in_U g g0 hg0 nm out
  have reachStep := fun (F1 : Fin h → Perm (Fin n)) (g' g'' : Fin h → Fin n → Fin n) => reach_step F F1 t g0 g' g''
  -- the first step
  have first : Inv F U t g0 T y 1 := by
    unfold Inv
    obtain ⟨u1, u2⟩ := Tsucc 0 m0
    have m2 : 1 < m := by omega
    obtain ⟨s, sU, sv⟩ := find g0 (fun _ _ => rfl) (fun _ _ => rfl) (x 0)
    have st : s ≠ t := by
      intro e
      rw [e, gx, πx] at sv
      exact absurd (colinj 0 1 m0 m2 sv) (by omega)
    set g := set2 g0 s t (Function.update (g0 s) (x 0) (y 0)) (T 1) with hg
    have nm : ∀ a b, num g a b = num g0 a b := by
      refine num_set2 g0 st _ _ fun a b => ?_
      rw [u1, T0]
      by_cases e : a = x 0
      · rw [e, Function.update_self, Function.update_self, sv, gx, πx, add_comm]
      · rw [Function.update_of_ne e, Function.update_of_ne e]
    have gt : g t = T 1 := set2_snd _ _ _ _ _
    have gs : g s = Function.update (g0 s) (x 0) (y 0) := set2_fst st _ _
    have cs : ∀ z, cnt (g s) z + (if y 1 = z then 1 else 0) = 1 + if y 0 = z then 1 else 0 := by
      intro z
      have base : cnt (g0 s) z = 1 := cnt_perm (F s) z
      have key : cnt (g s) z + (if g0 s (x 0) = z then 1 else 0) = cnt (g0 s) z + if y 0 = z then 1 else 0 := by
        rw [gs]
        unfold cnt
        simp only [card_filter]
        rw [← add_sum_erase univ (fun w => if Function.update (g0 s) (x 0) (y 0) w = z then 1 else 0) (mem_univ (x 0)),
          ← add_sum_erase univ (fun w => if g0 s w = z then 1 else 0) (mem_univ (x 0))]
        have o : ∑ w ∈ univ.erase (x 0), (if Function.update (g0 s) (x 0) (y 0) w = z then 1 else 0) =
            ∑ w ∈ univ.erase (x 0), (if g0 s w = z then 1 else 0) :=
          sum_congr rfl fun w hw => by rw [Function.update_of_ne (mem_erase.1 hw).1]
        rw [o, Function.update_self]
        omega
      rw [sv, πx, base] at key
      exact key
    have ct : ∀ z, cnt (g t) z + (if y 0 = z then 1 else 0) = 1 + if y 1 = z then 1 else 0 := by
      intro z
      have a := cntT 0 m0 z
      rw [T0] at a
      have base : cnt (g0 t) z = 1 := cnt_perm (F t) z
      rw [base, ← gt] at a
      exact a
    have others : ∀ c, c ≠ s → c ≠ t → Function.Injective (g c) := fun c cs' ct' => by
      rw [hg, set2_other g0 cs' ct']; exact P0 c
    obtain ⟨g', p', n', o'⟩ := correct g st (fun z => by
      have a := cs z
      have b := ct z
      omega) others
    have out : ∀ c ∉ U, g c = g0 c := fun c hc =>
      set2_other g0 (fun e => hc (by rw [e]; exact sU)) (fun e => hc (by rw [e]; exact tU)) _ _
    obtain ⟨F', R, e⟩ := reachStep F g0 g' Relation.ReflTransGen.refl (fun _ => rfl) p' (fun _ _ => rfl)
      (fun a b => (n' a b).trans (nm a b)) s s (fun c cs' _ ct' => by
        rw [o' c cs' ct', hg, set2_other g0 cs' ct'])
    exact ⟨g, s, sU, st, gt, nm, out, others, cs, ct, g', p', fun a b => (n' a b).trans (nm a b), o', F', R, e⟩
  have m2 : 1 < m := by omega
  have all : ∀ j, 0 < j → j < m → Inv F U t g0 T y j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro _ jm
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e]; exact first
      · exact (next_step F U tU π in_U g0 hg0 T x y m πx colinj colm Tsucc cntT j e (by omega) (ih e (by omega))).1 jm
  obtain ⟨g'', pr, gt, nm, out, F', R, e⟩ := (next_step F U tU π in_U g0 hg0 T x y m πx colinj colm Tsucc cntT (m - 1)
    (by omega) (by omega) (all (m - 1) (by omega) (by omega))).2 (by omega)
  have F't : ∀ u, F' t u = T m u := fun u => by rw [e, gt]
  refine ⟨F', R, fun a b => ?_, fun c hc => ?_, ?_⟩
  · have : mult F' a b = num g'' a b := by
      unfold mult num
      exact congrArg card (filter_congr fun c _ => by rw [e])
    rw [this, nm]
    rfl
  · exact Equiv.ext fun u => by rw [e, out c hc]
  · have Tm : ∀ u, F t u = π u → T m u = π u := by
      intro u hu
      simp only [hT, tau]
      split_ifs
      exacts [rfl, hu]
    refine ⟨fun u hu => mem_filter.2 ⟨mem_univ _, ?_⟩, fun c => ?_⟩
    · rw [F't]; exact Tm u (mem_filter.1 hu).2
    have x0e : x 0 = x0 := by
      change (perms P0 t).symm y0 = x0
      rw [pF]; exact symm_apply_apply _ _
    have mem : x0 ∈ univ.filter fun u => F' t u = π u := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [F't]
      simp only [hT, tau, ← hx]
      rw [if_pos (mem_image.2 ⟨0, mem_range.2 m0, x0e⟩)]
    exact bad (mem_filter.1 (c mem)).2

/-- The class `t` can be made equal to a matching `π` of the union of the classes of `U`. -/
theorem make (U : Finset (Fin h)) {t : Fin h} (tU : t ∈ U) (π : Perm (Fin n)) (k : ℕ) :
    ∀ F : Fin h → Perm (Fin n), (∀ x, ∃ c ∈ U, F c x = π x) → n - (univ.filter fun x => F t x = π x).card ≤ k →
      ∃ F', Reach F F' ∧ (∀ x y, mult F' x y = mult F x y) ∧ (∀ c ∉ U, F' c = F c) ∧ F' t = π := by
  induction k with
  | zero =>
    intro F _ le
    have c : (univ.filter fun x => F t x = π x) = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) (by rw [Fintype.card_fin]; omega))
    refine ⟨F, Relation.ReflTransGen.refl, fun _ _ => rfl, fun _ _ => rfl, Equiv.ext fun x => ?_⟩
    exact (mem_filter.1 (c.symm ▸ mem_univ x : x ∈ univ.filter fun x => F t x = π x)).2
  | succ k ih =>
    intro F inU le
    by_cases all : ∀ x, F t x = π x
    · exact ⟨F, Relation.ReflTransGen.refl, fun _ _ => rfl, fun _ _ => rfl, Equiv.ext all⟩
    push Not at all
    obtain ⟨x0, bad⟩ := all
    obtain ⟨F1, R1, m1, o1, s1⟩ := one_cycle F U tU π inU x0 bad
    have inU1 : ∀ x, ∃ c ∈ U, F1 c x = π x := by
      intro x
      obtain ⟨c, cU, e⟩ := inU x
      by_contra no
      push Not at no
      have sub : (univ.filter fun d => F1 d x = π x) ⊆ (univ.filter fun d => F d x = π x).erase c := by
        intro d hd
        have gd := (mem_filter.1 hd).2
        have dU : d ∉ U := fun q => no d q gd
        refine mem_erase.2 ⟨fun q => dU (q ▸ cU), mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        rw [← o1 d dU]; exact gd
      have l := card_le_card sub
      have mc : c ∈ univ.filter fun d => F d x = π x := mem_filter.2 ⟨mem_univ _, e⟩
      rw [card_erase_of_mem mc] at l
      have pos := card_pos.2 ⟨c, mc⟩
      have := m1 x (π x)
      unfold mult at this
      omega
    have lt : (univ.filter fun x => F t x = π x).card < (univ.filter fun x => F1 t x = π x).card := by
      convert card_lt_card s1
    have le1 := card_le_univ (univ.filter fun x => F1 t x = π x)
    rw [Fintype.card_fin] at le1
    obtain ⟨F2, R2, m2, o2, e2⟩ := ih F1 inU1 (by omega)
    exact ⟨F2, R1.trans R2, fun x y => (m2 x y).trans (m1 x y), fun c hc => (o2 c hc).trans (o1 c hc), e2⟩

/-- **Asratian–Mirumian.** -/
theorem asratianMirumian : AsratianMirumian := by
  intro n h F G same
  have main : ∀ (k : ℕ) (U : Finset (Fin h)), U.card = k → ∀ F : Fin h → Perm (Fin n),
      (∀ c ∉ U, F c = G c) → (∀ x y, mult F x y = mult G x y) → Reach F G := by
    intro k
    induction k with
    | zero =>
      intro U cU F o _
      rw [card_eq_zero] at cU
      have : F = G := funext fun c => o c (by rw [cU]; exact notMem_empty _)
      rw [this]; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro U cU F o m
      obtain ⟨t, tU⟩ := card_pos.1 (show 0 < U.card by omega)
      have inU : ∀ x, ∃ c ∈ U, F c x = G t x := by
        intro x
        by_contra no
        push Not at no
        have sub : (univ.filter fun d => F d x = G t x) ⊆ (univ.filter fun d => G d x = G t x).erase t := by
          intro d hd
          have gd := (mem_filter.1 hd).2
          have dU : d ∉ U := fun q => no d q gd
          refine mem_erase.2 ⟨fun q => dU (q ▸ tU), mem_filter.2 ⟨mem_univ _, ?_⟩⟩
          rw [← o d dU]; exact gd
        have l := card_le_card sub
        have mc : t ∈ univ.filter fun d => G d x = G t x := mem_filter.2 ⟨mem_univ _, rfl⟩
        rw [card_erase_of_mem mc] at l
        have pos := card_pos.2 ⟨t, mc⟩
        have := m x (G t x)
        unfold mult at this
        omega
      obtain ⟨F1, R1, m1, o1, e1⟩ := make U tU (G t) n F inU (Nat.sub_le _ _)
      refine R1.trans (ih (U.erase t) (by rw [card_erase_of_mem tU]; omega) F1 (fun c hc => ?_)
        fun x y => (m1 x y).trans (m x y))
      by_cases ct : c = t
      · rw [ct, e1]
      have cU' : c ∉ U := fun q => hc (mem_erase.2 ⟨ct, q⟩)
      rw [o1 c cU', o c cU']
  exact main _ univ rfl F (fun c hc => absurd (mem_univ c) hc) same

end Spectrum.AM
