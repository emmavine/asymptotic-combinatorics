module

public import Spectrum.Small.Count

/-!
# Lemma `count`, the triples with a favourable symbol
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

/-- `d` is favourable for `(t, a, x)`: the cycle of `(t, d)` from `x` meets `P x` before `P² x`. -/
def Before (F : Fin n → Perm (Fin n)) (t a d x : Fin n) : Prop :=
  ∃ i j : ℕ, 0 < i ∧ i < j ∧ j < n ∧ (Pm F t d)^[i] x = Pm F t a x ∧ (Pm F t d)^[j] x = Pm F t a (Pm F t a x)

structure Good (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)) (H : Finset (Fin n)) (t a x d : Fin n) : Prop where
  tH : t ∈ H
  aH : a ∈ H
  ta : t ≠ a
  cH : csym J F t a x ∈ H
  dH : d ∈ H
  dt : d ≠ t
  da : d ≠ a
  db : d ≠ bsym J F t a x
  before : Before F t a d x

/-- The sum of the numbers `w` is large. -/
theorem sum_wt (Sq : Square J F) {H : Finset (Fin n)} {μ K : ℕ} (A : Almost F H μ) (K1 : (K + 1) ^ 3 < n)
    (odd : n % 2 = 1) (x0 : Fin n) (σ : Fin n → Fin n → ℕ) (σi : ∀ t ∈ H, Function.Injective (σ t)) :
    K * (H.card * (H.card - 3)) ≤ 8 * ∑ t ∈ H, ∑ a ∈ H.erase t, wt (σ t) (Pm F t a) := by
  have n0 : 0 < n := by omega
  set h := H.card with hh
  set w : Fin n → Fin n → ℕ := fun t a => wt (σ t) (Pm F t a) with hw
  have invP : ∀ t a, Pm F a t = (Pm F t a)⁻¹ := fun t a => by simp [Pm, mul_inv_rev]
  have nf2 : ∀ t ∈ H, ∀ a ∈ H, t ≠ a → ∀ x, Pm F t a (Pm F t a x) ≠ x := by
    intro t tH a aH ta x e
    have O2 := orbit_sq (orbit (A.ham t tH a aH ta) x) odd
    have h1 : (Pm F t a ^ 2 : Perm (Fin n))^[1] x = (Pm F t a ^ 2 : Perm (Fin n))^[0] x := by
      simp only [Function.iterate_one, Function.iterate_zero, id_eq]
      rw [sq, Perm.mul_apply, e]
    have := O2.inj 1 0 (by omega) n0 h1
    omega
  have cls : ∀ t ∈ H, ∀ a ∈ H, t ≠ a → ∃ κ : Fin n → ℕ, (∀ u, κ u ≤ w t a + w a t) ∧
      ∀ u v, κ u = κ v → u ≠ v → (σ t u < σ t v ↔ σ a v < σ a u) := by
    intro t tH a aH ta
    obtain ⟨κ, b, o⟩ := classes (σi t tH) (σi a aH) (x0 := x0)
      (orbit_sq (orbit (A.ham t tH a aH ta) x0) odd) (nf2 t tH a aH ta)
    refine ⟨κ, fun u => (b u).trans (le_of_eq ?_), o⟩
    simp only [hw, invP t a]
  set good : Fin n → Fin n → Prop := fun t a => K < w t a + w a t with hgood
  have tri : ∀ t ∈ H, ∀ a ∈ H, ∀ g ∈ H, t ≠ a → t ≠ g → a ≠ g → good t a ∨ good t g ∨ good a g := by
    intro t tH a aH g gH ta tg ag
    by_contra no
    simp only [hgood, not_or, not_lt] at no
    obtain ⟨n1, n2', n3⟩ := no
    obtain ⟨κ1, b1, o1⟩ := cls t tH a aH ta
    obtain ⟨κ2, b2, o2⟩ := cls a aH g gH ag
    obtain ⟨κ3, b3, o3⟩ := cls g gH t tH tg.symm
    have c := three_orders (σi t tH) (σi a aH) (σi g gH) (m1 := K) (m2 := K) (m3 := K)
      (fun u => (b1 u).trans n1) (fun u => (b2 u).trans n3) (fun u => (b3 u).trans (by omega)) o1 o2 o3
    have e : (K + 1) * (K + 1) * (K + 1) = (K + 1) ^ 3 := by ring
    omega
  have many := many_good H good tri
  rw [← hh] at many
  -- the sum of the `w`
  have sumw : K * (h * (h - 3)) ≤ 8 * ∑ t ∈ H, ∑ a ∈ H.erase t, w t a := by
    have le : ∀ t, K * ((H.erase t).filter fun a => good t a).card ≤
        ∑ a ∈ H.erase t, (if good t a then w t a + w a t else 0) := by
      intro t
      rw [← sum_filter, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun a ha => (mem_filter.1 ha).2.le
    have sw : ∑ t ∈ H, ∑ a ∈ H.erase t, w a t = ∑ t ∈ H, ∑ a ∈ H.erase t, w t a := by
      refine sum_comm' fun t a => ?_
      simp only [mem_erase]
      constructor
      · rintro ⟨t1, a1, a2⟩; exact ⟨⟨a1.symm, t1⟩, a2⟩
      · rintro ⟨⟨t1, t2⟩, a2⟩; exact ⟨t2, t1.symm, a2⟩
    have s : K * ∑ t ∈ H, ((H.erase t).filter fun a => good t a).card ≤
        2 * ∑ t ∈ H, ∑ a ∈ H.erase t, w t a := by
      rw [mul_sum, two_mul]
      conv_rhs => arg 2; rw [← sw]
      rw [← sum_add_distrib]
      refine sum_le_sum fun t _ => (le t).trans ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun a _ => by split_ifs <;> omega
    have m := Nat.mul_le_mul_left K many
    have e : K * (4 * ∑ t ∈ H, ((H.erase t).filter fun a => good t a).card) =
        4 * (K * ∑ t ∈ H, ((H.erase t).filter fun a => good t a).card) := by ring
    omega
  exact sumw

/-- The favourable pairs `(a, x)` for one `t` and one `d`. -/
noncomputable def Fv (F : Fin n → Perm (Fin n)) (H : Finset (Fin n)) (t d : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun w => w.1 ∈ H.erase t ∧ Before F t w.1 d w.2

theorem fav_count (Sq : Square J F) {H : Finset (Fin n)} {μ : ℕ} (A : Almost F H μ) (n0 : 0 < n) (nh : n ≤ H.card + μ)
    (h1 : 1 ≤ H.card) {t d : Fin n} (tH : t ∈ H) (dm : d ∈ H.erase t) (σ : Fin n → ℕ) (x0 : Fin n)
    (σlt : ∀ u, σ u < n) (σv : ∀ u, (Pm F t d)^[σ u] x0 = u) (σi : Function.Injective σ)
    (nf2 : ∀ a ∈ H, t ≠ a → ∀ x, Pm F t a (Pm F t a x) ≠ x) :
    (∑ a ∈ H.erase t, (wt σ (Pm F t a) : ℤ)) - μ * n ≤ (Fv F H t d).card := by
  set h := H.card with hh
  obtain ⟨dt, dH⟩ := mem_erase.1 dm
  set Q := Pm F t d with hQ
  have O : Orbit Q x0 := orbit (A.ham t tH _ dH dt.symm) x0
  set ℓ : Fin n → Fin n → ℕ := fun u v => (σ v + n - σ u) % n with hℓ
  have ℓv : ∀ u v, ℓ u v = if σ u ≤ σ v then σ v - σ u else σ v + n - σ u := by
    intro u v
    have a := σlt u
    have b := σlt v
    simp only [hℓ]
    split_ifs with c
    · rw [show σ v + n - σ u = (σ v - σ u) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have ℓit : ∀ u v, Q^[ℓ u v] u = v := by
    intro u v
    conv_lhs => arg 3; rw [← σv u]
    rw [← Function.iterate_add_apply]
    have e : (ℓ u v + σ u) % n = σ v := by
      simp only [hℓ]
      rw [Nat.mod_add_mod, show σ v + n - σ u + σ u = σ v + n by have := σlt u; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (σlt v)]
    rw [← Function.IsPeriodicPt.iterate_mod_apply O.per, e, σv]
  have each : ∀ a ∈ H.erase t, (n : ℤ) * n + n * wt σ (Pm F t a) - 2 * ∑ x, (ℓ x (Pm F t a x) : ℤ) ≤
      n * (univ.filter fun x => Before F t a (d) x).card := by
    intro a ha
    obtain ⟨at', aH⟩ := mem_erase.1 ha
    set P := Pm F t a with hP
    have key : ∀ x, (n : ℤ) - ((ℓ x (P x) : ℤ) + ℓ (P x) (P (P x)) - ℓ x (P (P x))) ≤
        n * (if Before F t a (d) x then 1 else 0) := by
      intro x
      have p1 : P x ≠ x := no_fix Sq at'.symm x
      have p2 : P (P x) ≠ x := nf2 a aH at'.symm x
      have p3 : P (P x) ≠ P x := no_fix Sq at'.symm (P x)
      have s0 := σlt x
      have s1 := σlt (P x)
      have s2 := σlt (P (P x))
      have d1 : σ (P x) ≠ σ x := fun e => p1 (σi e)
      have d2 : σ (P (P x)) ≠ σ x := fun e => p2 (σi e)
      have d3 : σ (P (P x)) ≠ σ (P x) := fun e => p3 (σi e)
      by_cases B : ℓ x (P x) < ℓ x (P (P x))
      · have bf : Before F t a (d) x := by
          refine ⟨ℓ x (P x), ℓ x (P (P x)), ?_, B, Nat.mod_lt _ n0, ℓit _ _, ℓit _ _⟩
          rw [ℓv]; split_ifs <;> omega
        rw [if_pos bf, mul_one]
        have : ℓ x (P (P x)) ≤ ℓ x (P x) + ℓ (P x) (P (P x)) := by
          simp only [ℓv] at B ⊢
          split_ifs at B ⊢ <;> omega
        omega
      · have e : ℓ x (P x) + ℓ (P x) (P (P x)) = ℓ x (P (P x)) + n := by
          simp only [ℓv] at B ⊢
          split_ifs at B ⊢ <;> omega
        have e' : (ℓ x (P x) : ℤ) + ℓ (P x) (P (P x)) - ℓ x (P (P x)) = n := by
          have : ((ℓ x (P x) : ℤ) + ℓ (P x) (P (P x))) = ℓ x (P (P x)) + n := by exact_mod_cast e
          omega
        rw [e', sub_self]
        split_ifs <;> simp
    have s := sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin n))) => key x
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, sum_boole] at s
    have r1 : ∑ x, (ℓ (P x) (P (P x)) : ℤ) = ∑ x, (ℓ x (P x) : ℤ) := Equiv.sum_comp P fun x => (ℓ x (P x) : ℤ)
    have r2 : ∑ x, (ℓ x (P (P x)) : ℤ) = n * wt σ (Pm F t a) := by
      have pt : ∀ x, (ℓ x (P (P x)) : ℤ) = ((σ (P (P x)) : ℤ) - σ x) +
          (n : ℤ) * (if σ (P (P x)) < σ x then 1 else 0) := by
        intro x
        have a := σlt x
        have b := σlt (P (P x))
        rw [ℓv]
        split_ifs <;> omega
      rw [sum_congr rfl fun x _ => pt x, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole]
      have z : ∑ x, (σ (P (P x)) : ℤ) = ∑ x, (σ x : ℤ) :=
        Equiv.sum_comp (P * P) fun x => (σ x : ℤ)
      rw [z, sub_self, zero_add]
      rfl
    rw [r1, r2] at s
    linarith
  have total : 2 * ∑ a ∈ H.erase t, ∑ x, (ℓ x (Pm F t a x) : ℤ) ≤ (n : ℤ) * n * (n - 1) := by
    rw [sum_comm]
    have one : ∀ x, 2 * ∑ a ∈ H.erase t, (ℓ x (Pm F t a x) : ℤ) ≤ (n : ℤ) * (n - 1) := by
      intro x
      have inj : Set.InjOn (fun a => Pm F t a x) (H.erase t) := by
        intro a _ a' _ e
        have h1 : F a x = F a' x := by rw [← Pm_spec F t a x, ← Pm_spec F t a' x]; exact congrArg (F t) e
        have s1 := Sq.cell a x
        rw [h1, Sq.cell] at s1
        exact s1.symm
      have le : ∑ a ∈ H.erase t, ℓ x (Pm F t a x) ≤ ∑ u, ℓ x u := by
        rw [← sum_image (f := fun u => ℓ x u) inj]
        exact sum_le_sum_of_subset (subset_univ _)
      have all : ∑ u, ℓ x u = ∑ k ∈ range n, k := by
        refine sum_bij (fun u _ => ℓ x u) (fun u _ => mem_range.2 (Nat.mod_lt _ n0)) (fun a _ b _ e => ?_)
          (fun k hk => ?_) fun _ _ => rfl
        · rw [← ℓit x a, ← ℓit x b, e]
        · have su : Set.SurjOn (fun u => ℓ x u) (univ : Finset (Fin n)) (range n) := by
            refine surjOn_of_injOn_of_card_le _ (fun _ _ => mem_range.2 (Nat.mod_lt _ n0)) (fun a _ b _ e => ?_)
              (by simp)
            change ℓ x a = ℓ x b at e
            rw [← ℓit x a, ← ℓit x b, e]
          obtain ⟨u, _, e⟩ := su (mem_coe.2 hk)
          exact ⟨u, mem_univ _, e⟩
      have g := sum_range_id_mul_two n
      have le' : (∑ a ∈ H.erase t, ℓ x (Pm F t a x)) * 2 ≤ n * (n - 1) := by
        rw [← g, ← all]
        exact Nat.mul_le_mul_right _ le
      have c : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have le'' : ((∑ a ∈ H.erase t, ℓ x (Pm F t a x) : ℕ) : ℤ) * 2 ≤ (n : ℤ) * ((n - 1 : ℕ) : ℤ) := by
        exact_mod_cast le'
      rw [c, Nat.cast_sum] at le''
      linarith
    rw [mul_sum]
    refine (sum_le_sum fun x _ => one x).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have s := sum_le_sum each
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum,
    card_erase_of_mem tH, ← hh] at s
  have cF : (Fv F H t d).card = ∑ a ∈ H.erase t, (univ.filter fun x => Before F t a (d) x).card := by
    have e : (Fv F H t d).card = ∑ a, (univ.filter fun x => a ∈ H.erase t ∧ Before F t a (d) x).card := by
      simp only [Fv, card_filter]
      rw [Fintype.sum_prod_type]
    rw [e]
    symm
    rw [← sum_subset (subset_univ (H.erase t))]
    · refine sum_congr rfl fun a ha => congrArg card (filter_congr fun x _ => ⟨fun b => ⟨ha, b⟩, And.right⟩)
    · intro a _ ha
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun x _ c => ha c.1
  have c1 : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
  rw [c1, ← Nat.cast_sum (H.erase t) (fun a => (univ.filter fun x => Before F t a (d) x).card), ← cF] at s
  have n0' : (0 : ℤ) < n := by exact_mod_cast n0
  have nh' : (n : ℤ) ≤ h + μ := by exact_mod_cast nh
  refine le_of_mul_le_mul_left ?_ n0'
  have p := mul_le_mul_of_nonneg_left nh' (mul_nonneg n0'.le n0'.le)
  nlinarith

/-- The numerical part. -/
theorem quad_numbers (n μ h Sw Sf W : ℤ) (μ0 : 0 ≤ μ) (nZ : 100 * μ + 101 ≤ n) (hn : h ≤ n) (nh : n ≤ h + μ)
    (Fz : Sw - μ * n * h ≤ Sf) (sumw : (100 * μ + 100) * (h * (h - 3)) ≤ 8 * Sw)
    (chain : (h - 1) * Sf ≤ n * W + (4 * μ + 2 - 3 * μ) * n ^ 3) (W0 : W ≤ 3 * μ * n ^ 2) : False := by
  have n0 : 0 < n := by omega
  have hZ : 9 * n ≤ 10 * h - 30 := by omega
  have chainZ : (h - 1) * Sf ≤ (4 * μ + 2) * n ^ 3 := by
    have m := mul_le_mul_of_nonneg_left W0 n0.le
    have e : n * (3 * μ * n ^ 2) + (4 * μ + 2 - 3 * μ) * n ^ 3 = (4 * μ + 2) * n ^ 3 := by ring
    linarith
  have prod : 8 * n ^ 2 ≤ 10 * (h * (h - 3)) := by
    have a : 9 * n ≤ 10 * (h - 3) := by omega
    have b : 9 * n ≤ 10 * h := by omega
    have m := mul_le_mul a b (by omega) (by omega)
    have e : (9 * n) * (9 * n) = 81 * n ^ 2 := by ring
    have e' : (10 * (h - 3)) * (10 * h) = 100 * (h * (h - 3)) := by ring
    have s := sq_nonneg n
    omega
  have L : (9 * μ + 10) * n ^ 2 ≤ Sf := by
    have s1 : (100 * μ + 100) * (8 * n ^ 2) ≤ 80 * Sw := by
      have m := mul_le_mul_of_nonneg_left prod (show 0 ≤ 100 * μ + 100 by omega)
      have e : (100 * μ + 100) * (10 * (h * (h - 3))) = 10 * ((100 * μ + 100) * (h * (h - 3))) := by ring
      omega
    have s2 : μ * n * h ≤ μ * n * n := mul_le_mul_of_nonneg_left hn (mul_nonneg μ0 n0.le)
    have e1 : (100 * μ + 100) * (8 * n ^ 2) = 800 * (μ * n ^ 2) + 800 * n ^ 2 := by ring
    have e2 : μ * n * n = μ * n ^ 2 := by ring
    have e3 : (9 * μ + 10) * n ^ 2 = 9 * (μ * n ^ 2) + 10 * n ^ 2 := by ring
    omega
  have h9 : 8 * n ≤ 9 * (h - 1) := by omega
  have m := mul_le_mul h9 L (mul_nonneg (by omega) (sq_nonneg n)) (by omega)
  have c := mul_le_mul_of_nonneg_left chainZ (show (0 : ℤ) ≤ 9 by norm_num)
  have n3 : 0 < n ^ 3 := pow_pos n0 3
  have key : 8 * (9 * μ + 10) * n ^ 3 ≤ 9 * (4 * μ + 2) * n ^ 3 := by
    have e1 : 8 * (9 * μ + 10) * n ^ 3 = 8 * n * ((9 * μ + 10) * n ^ 2) := by ring
    have e2 : 9 * (h - 1) * Sf = 9 * ((h - 1) * Sf) := by ring
    have e3 : 9 * (4 * μ + 2) * n ^ 3 = 9 * ((4 * μ + 2) * n ^ 3) := by ring
    omega
  have := le_of_mul_le_mul_right key n3
  omega

theorem quad (Sq : Square J F) (H : Finset (Fin n)) {μ : ℕ} (A : Almost F H μ)
    (big : (100 * μ + 101) ^ 3 < n) : ∃ W : Finset (Fin n × Fin n × Fin n), 3 * μ * n ^ 2 < W.card ∧
      ∀ q ∈ W, ∃ d, Good J F H q.1 q.2.1 q.2.2 d := by
  set K := 100 * μ + 100 with hK
  have K1 : (K + 1) ^ 3 < n := by simpa [hK] using big
  have nbig : 100 * μ + 101 ≤ (100 * μ + 101) ^ 3 := Nat.le_self_pow (by norm_num) _
  have n4 : 4 ≤ n := by omega
  have n0 : 0 < n := by omega
  have n2 : 2 ≤ n := by omega
  set h := H.card with hh
  have hn : h ≤ n := by
    have := card_le_univ H
    rwa [Fintype.card_fin] at this
  have nh : n ≤ h + μ := by
    have := card_add_card_compl H
    rw [Fintype.card_fin, ← hh] at this
    have := A.few
    omega
  -- `n` is odd
  have odd : n % 2 = 1 := by
    obtain ⟨S, sub, c3⟩ := exists_subset_card_eq (show 3 ≤ H.card by omega)
    obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := card_eq_three.1 c3
    have uH := sub (mem_insert_self _ _)
    have vH := sub (mem_insert_of_mem (mem_insert_self _ _))
    have wH := sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    exact odd_n Sq n2 uv uw vw (A.ham u uH v vH uv) (A.ham u uH w wH uw) (A.ham v vH w wH vw)
  set x0 : Fin n := ⟨0, n0⟩ with hx0
  have ne : ∀ t ∈ H, (H.erase t).Nonempty := by
    intro t tH
    exact card_pos.1 (by rw [card_erase_of_mem tH]; omega)
  have choice : ∀ t, ∃ d, t ∈ H → d ∈ H.erase t ∧ ∀ d' ∈ H.erase t, (Fv F H t d).card ≤ (Fv F H t d').card := by
    intro t
    by_cases tH : t ∈ H
    · obtain ⟨d, hd, mn⟩ := exists_min_image (H.erase t) (fun d => (Fv F H t d).card) (ne t tH)
      exact ⟨d, fun _ => ⟨hd, mn⟩⟩
    · exact ⟨x0, fun c => absurd c tH⟩
  choose D hD using choice
  -- the numberings
  have num : ∀ t, ∃ σ : Fin n → ℕ, t ∈ H → (∀ u, σ u < n) ∧ ∀ u, (Pm F t (D t))^[σ u] x0 = u := by
    intro t
    by_cases tH : t ∈ H
    · obtain ⟨dt, dH⟩ := mem_erase.1 (hD t tH).1
      have O : Orbit (Pm F t (D t)) x0 := orbit (A.ham t tH _ dH dt.symm) x0
      choose σ h1 h2 using O.surj
      exact ⟨σ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun c => absurd c tH⟩
  choose σ hσ using num
  have σi : ∀ t ∈ H, Function.Injective (σ t) := by
    intro t tH u v e
    rw [← (hσ t tH).2 u, ← (hσ t tH).2 v, e]
  set w : Fin n → Fin n → ℕ := fun t a => wt (σ t) (Pm F t a) with hw
  have nf2 : ∀ t ∈ H, ∀ a ∈ H, t ≠ a → ∀ x, Pm F t a (Pm F t a x) ≠ x := by
    intro t tH a aH ta x e
    have O2 := orbit_sq (orbit (A.ham t tH a aH ta) x) odd
    have h1 : (Pm F t a ^ 2 : Perm (Fin n))^[1] x = (Pm F t a ^ 2 : Perm (Fin n))^[0] x := by
      simp only [Function.iterate_one, Function.iterate_zero, id_eq]
      rw [sq, Perm.mul_apply, e]
    have := O2.inj 1 0 (by omega) n0 h1
    omega
  have sumw : K * (h * (h - 3)) ≤ 8 * ∑ t ∈ H, ∑ a ∈ H.erase t, w t a := by
    rw [hh]; exact sum_wt Sq A K1 odd x0 σ σi
  have fav : ∀ t ∈ H, (∑ a ∈ H.erase t, (w t a : ℤ)) - μ * n ≤ (Fv F H t (D t)).card := by
    intro t tH
    exact fav_count Sq A n0 nh (hh ▸ (by omega)) tH (hD t tH).1 (σ t) x0 (hσ t tH).1 (hσ t tH).2 (σi t tH) (nf2 t tH)
  -- the quadruples
  set Qd : Finset (Fin n × Fin n × Fin n × Fin n) := univ.filter fun q =>
    q.1 ∈ H ∧ q.2.1 ∈ H.erase q.1 ∧ q.2.2.1 ∈ H.erase q.1 ∧ Before F q.1 q.2.2.1 q.2.1 q.2.2.2 with hQd
  have cQd : (h - 1) * ∑ t ∈ H, (Fv F H t (D t)).card ≤ Qd.card := by
    have e : Qd.card = ∑ t ∈ H, ∑ d ∈ H.erase t, (Fv F H t d).card := by
      have m : Qd = H.biUnion fun t => (H.erase t).biUnion fun d => (Fv F H t d).image fun w => (t, d, w) := by
        ext ⟨t, d, a, x⟩
        simp only [hQd, Fv, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, Prod.mk.injEq, Prod.exists]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨t, h1, d, h2, a, x, ⟨h3, h4⟩, rfl, rfl, rfl, rfl⟩
        · rintro ⟨t', h1, d', h2, a', x', ⟨h3, h4⟩, rfl, rfl, rfl, rfl⟩
          exact ⟨h1, h2, h3, h4⟩
      rw [m, card_biUnion]
      · refine sum_congr rfl fun t _ => ?_
        rw [card_biUnion]
        · exact sum_congr rfl fun d _ => card_image_of_injective _ fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).2
        · intro d _ d' _ ne
          refine disjoint_left.2 fun q hq hq' => ne ?_
          obtain ⟨_, -, rfl⟩ := mem_image.1 hq
          obtain ⟨_, -, e⟩ := mem_image.1 hq'
          exact (Prod.mk.inj (Prod.mk.inj e).2).1.symm
      · intro t _ t' _ ne
        refine disjoint_left.2 fun q hq hq' => ne ?_
        obtain ⟨d, -, hq⟩ := mem_biUnion.1 hq
        obtain ⟨d', -, hq'⟩ := mem_biUnion.1 hq'
        obtain ⟨_, -, rfl⟩ := mem_image.1 hq
        obtain ⟨_, -, e⟩ := mem_image.1 hq'
        exact (Prod.mk.inj e).1.symm
    rw [e, mul_sum]
    refine sum_le_sum fun t tH => ?_
    have mn := (hD t tH).2
    have s := sum_le_sum mn
    rwa [sum_const, smul_eq_mul, card_erase_of_mem tH, ← hh] at s
  -- remove the bad quadruples
  set Gd : Finset (Fin n × Fin n × Fin n × Fin n) := univ.filter fun q => Good J F H q.1 q.2.2.1 q.2.2.2 q.2.1 with hGd
  have cover : Qd ⊆ Gd ∪ ((univ.filter fun q => q.2.1 = q.2.2.1) ∪
      ((univ.filter fun q => q.2.1 = bsym J F q.1 q.2.2.1 q.2.2.2) ∪
        univ.filter fun q => csym J F q.1 q.2.2.1 q.2.2.2 ∉ H)) := by
    rintro ⟨t, d, a, x⟩ hq
    obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.1 hq).2
    obtain ⟨dt, dH⟩ := mem_erase.1 h2
    obtain ⟨at', aH⟩ := mem_erase.1 h3
    simp only [mem_union, hGd, mem_filter, mem_univ, true_and]
    by_cases c1 : d = a
    · exact Or.inr (Or.inl c1)
    by_cases c2 : d = bsym J F t a x
    · exact Or.inr (Or.inr (Or.inl c2))
    by_cases c3 : csym J F t a x ∈ H
    · exact Or.inl ⟨h1, aH, at'.symm, c3, dH, dt, c1, c2, h4⟩
    · exact Or.inr (Or.inr (Or.inr c3))
  have b1 : (univ.filter fun q : Fin n × Fin n × Fin n × Fin n => q.2.1 = q.2.2.1).card ≤ n ^ 3 := by
    have c := card_le_card_of_injOn (s := univ.filter fun q : Fin n × Fin n × Fin n × Fin n => q.2.1 = q.2.2.1)
      (t := (univ : Finset (Fin n × Fin n × Fin n))) (fun q => (q.1, q.2.2.1, q.2.2.2)) (fun _ _ => mem_univ _)
      (fun q hq q' hq' e => by
        have a := (mem_filter.1 (mem_coe.1 hq)).2
        have b := (mem_filter.1 (mem_coe.1 hq')).2
        obtain ⟨t, d, u, x⟩ := q
        obtain ⟨t', d', u', x'⟩ := q'
        simp only [Prod.mk.injEq] at e a b ⊢
        exact ⟨e.1, by rw [a, b, e.2.1], e.2.1, e.2.2⟩)
    refine c.trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  have b2 : (univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
      q.2.1 = bsym J F q.1 q.2.2.1 q.2.2.2).card ≤ n ^ 3 := by
    have c := card_le_card_of_injOn (s := univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
        q.2.1 = bsym J F q.1 q.2.2.1 q.2.2.2)
      (t := (univ : Finset (Fin n × Fin n × Fin n))) (fun q => (q.1, q.2.2.1, q.2.2.2)) (fun _ _ => mem_univ _)
      (fun q hq q' hq' e => by
        have a := (mem_filter.1 (mem_coe.1 hq)).2
        have b := (mem_filter.1 (mem_coe.1 hq')).2
        obtain ⟨t, d, u, x⟩ := q
        obtain ⟨t', d', u', x'⟩ := q'
        simp only [Prod.mk.injEq] at e a b ⊢
        exact ⟨e.1, by rw [a, b, e.1, e.2.1, e.2.2], e.2.1, e.2.2⟩)
    refine c.trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  have b3 : (univ.filter fun q : Fin n × Fin n × Fin n × Fin n => csym J F q.1 q.2.2.1 q.2.2.2 ∉ H).card ≤
      μ * n ^ 3 := by
    have e : (univ.filter fun q : Fin n × Fin n × Fin n × Fin n => csym J F q.1 q.2.2.1 q.2.2.2 ∉ H).card =
        ∑ d : Fin n, (univ.filter fun w : Fin n × Fin n × Fin n => csym J F w.1 w.2.1 w.2.2 ∉ H).card := by
      simp only [card_filter]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      rw [sum_comm]
    rw [e, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have c := card_filter_prod3 (fun t a x => csym J F t a x ∉ H) μ fun a x => (csym_count Sq H a x).trans A.few
    refine (Nat.mul_le_mul_left n c).trans_eq (by ring)
  have cGd : Qd.card ≤ Gd.card + (n ^ 3 + (n ^ 3 + μ * n ^ 3)) :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add b1 ((card_union_le _ _).trans (Nat.add_le_add b2 b3)))) _))
  set W := Gd.image fun q => (q.1, q.2.2.1, q.2.2.2) with hW
  have cW : Gd.card ≤ n * W.card := by
    refine card_le_mul_card_image Gd n fun v _ => ?_
    have c := card_le_card_of_injOn (s := Gd.filter fun q => (q.1, q.2.2.1, q.2.2.2) = v)
      (t := (univ : Finset (Fin n))) (fun q => q.2.1) (fun _ _ => mem_univ _) (fun q hq q' hq' e => by
        have a := (mem_filter.1 (mem_coe.1 hq)).2
        have b := (mem_filter.1 (mem_coe.1 hq')).2
        rw [← b] at a
        obtain ⟨t, d, u, x⟩ := q
        obtain ⟨t', d', u', x'⟩ := q'
        simp only [Prod.mk.injEq] at e a ⊢
        exact ⟨a.1, e, a.2.1, a.2.2⟩)
    simpa using c
  refine ⟨W, ?_, fun q hq => ?_⟩
  swap
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact ⟨p.2.1, (mem_filter.1 hp).2⟩
  -- the numbers
  have F' : (∑ t ∈ H, ∑ a ∈ H.erase t, (w t a : ℤ)) - μ * n * h ≤ ((∑ t ∈ H, (Fv F H t (D t)).card : ℕ) : ℤ) := by
    have s := sum_le_sum fav
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hh] at s
    push_cast
    linarith
  set Sw := ∑ t ∈ H, ∑ a ∈ H.erase t, w t a with hSw
  set Sf := ∑ t ∈ H, (Fv F H t (D t)).card with hSf
  have Fz' : (Sw : ℤ) - μ * n * h ≤ (Sf : ℤ) := by
    have : ((Sw : ℕ) : ℤ) = ∑ t ∈ H, ∑ a ∈ H.erase t, (w t a : ℤ) := by rw [hSw]; push_cast; rfl
    rw [this]; exact F'
  by_contra few
  have few' : W.card ≤ 3 * μ * n ^ 2 := not_lt.1 few
  have chain : (h - 1) * Sf ≤ n * W.card + (n ^ 3 + (n ^ 3 + μ * n ^ 3)) :=
    cQd.trans (cGd.trans (Nat.add_le_add_right cW _))
  have hh3 : 3 ≤ h := by omega
  refine quad_numbers n μ h Sw Sf W.card (Nat.cast_nonneg _) (by exact_mod_cast le_trans nbig big.le)
    (by exact_mod_cast hn) (by exact_mod_cast nh) Fz' ?_ ?_ (by exact_mod_cast few')
  · have c : ((h - 3 : ℕ) : ℤ) = (h : ℤ) - 3 := by omega
    have q : ((K * (h * (h - 3)) : ℕ) : ℤ) ≤ ((8 * Sw : ℕ) : ℤ) := by exact_mod_cast sumw
    have k : (K : ℤ) = 100 * μ + 100 := by exact_mod_cast hK
    rw [Nat.cast_mul, Nat.cast_mul, c, k] at q
    exact_mod_cast q
  · have c : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
    have q : (((h - 1) * Sf : ℕ) : ℤ) ≤ ((n * W.card + (n ^ 3 + (n ^ 3 + μ * n ^ 3)) : ℕ) : ℤ) := by
      exact_mod_cast chain
    rw [Nat.cast_mul, c] at q
    have e : ((n * W.card + (n ^ 3 + (n ^ 3 + μ * n ^ 3)) : ℕ) : ℤ) =
        (n : ℤ) * W.card + (4 * μ + 2 - 3 * μ) * (n : ℤ) ^ 3 := by push_cast; ring
    rw [e] at q
    exact q

end Spectrum
