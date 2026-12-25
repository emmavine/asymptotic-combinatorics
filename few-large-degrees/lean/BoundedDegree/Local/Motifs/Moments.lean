module

public import BoundedDegree.Local.Motifs.Law

@[expose] public section

/-!
# Switching identity and the moment estimates (Lemmas II.2, II.4, II.5)
-/

namespace BoundedDegree.Local

open Finset BoundedDegree
open scoped Classical

noncomputable section

variable {N k : ℕ}

namespace Law

variable (W : Law N k)

/-- The relative change of the weight under a switching. -/
def dlt (x y x' y' : Fin N) (A : SimpleGraph (Fin N)) : ℝ := |W.w (sw A x y x' y') / W.w A - 1|

/-- The switching estimate (article (18)). -/
def Sw (R : ℕ) (C2 Er : ℝ) : Prop :=
  ∀ x y x' y' : Fin N, x ≠ y → x ≠ x' → x ≠ y' → y ≠ x' → y ≠ y' → x' ≠ y' →
    ∀ E0 : Finset (Sym2 (Fin N)), ND E0 → s(x, y) ∈ E0 → s(x', y') ∈ E0 → E0.card ≤ R →
      W.Ex (fun A => (if Swable A x y x' y' then (1 : ℝ) else 0) * (∏ e ∈ E0, ind A e) * W.dlt x y x' y' A)
        ≤ C2 * W.p ^ E0.card * Er

lemma leaf_of (S E0 : Finset (Sym2 (Fin N))) (v : Fin N) (e : Sym2 (Fin N)) (he : e ∈ S) (hv : v ∈ e)
    (h1 : ∀ f ∈ S, v ∈ f → f = e) (h2 : ∀ f ∈ E0, v ∉ f) : Leaf (S ∪ E0) := by
  refine ⟨v, card_eq_one.2 ⟨e, ?_⟩⟩
  ext f
  rw [mem_filter, mem_union, mem_singleton]
  constructor
  · rintro ⟨h | h, hf⟩
    exacts [h1 f h hf, absurd hf (h2 f h)]
  · rintro rfl
    exact ⟨Or.inl he, hv⟩

lemma ind_mk (A : SimpleGraph (Fin N)) (a b : Fin N) : ind A s(a, b) = if A.Adj a b then 1 else 0 := by
  unfold ind; exact if_congr Iff.rfl rfl rfl

/-- **Lemma II.2.** -/
lemma switch_identity {R : ℕ} {C2 Er β : ℝ} (hS : W.Sw R C2 Er) (hC : 0 ≤ C2) (hEr : 0 ≤ Er)
    {E : Finset (Sym2 (Fin N))} (hE : ND E) {x y x' y' : Fin N} (hxy : s(x, y) ∈ E)
    (hx' : x' ∉ Vs E) (hy' : y' ∉ Vs E) (hxy' : x' ≠ y') (hR : E.card + 1 ≤ R)
    (hβ : ∀ F, ND F → Leaf F → E.card ≤ F.card → F.card ≤ E.card + 2 → |W.M F| ≤ β) :
    |W.M E| ≤ W.p / (1 - W.p) * |W.M (insert s(x, y') (insert s(y', x') (insert s(x', y) (E.erase s(x, y)))))|
      + 8 * β + 2 ^ E.card * C2 * Er := by
  have hp := W.p_pos
  have hp2 := W.p_le
  have n12 : x ≠ y := fun h => hE _ hxy (Sym2.mk_isDiag_iff.2 h)
  have xV : x ∈ Vs E := mem_Vs.2 ⟨_, hxy, Sym2.mem_mk_left _ _⟩
  have yV : y ∈ Vs E := mem_Vs.2 ⟨_, hxy, Sym2.mem_mk_right _ _⟩
  have xx' : x ≠ x' := fun h => hx' (h ▸ xV)
  have xy'' : x ≠ y' := fun h => hy' (h ▸ xV)
  have yx' : y ≠ x' := fun h => hx' (h ▸ yV)
  have yy' : y ≠ y' := fun h => hy' (h ▸ yV)
  set E0 := E.erase s(x, y) with hE0
  have c0 : E0.card + 1 = E.card := card_erase_add_one hxy
  have nd0 : ND E0 := fun e he => hE e (mem_of_mem_erase he)
  have x'0 : ∀ f ∈ E0, x' ∉ f := fun f hf h => hx' (mem_Vs.2 ⟨f, mem_of_mem_erase hf, h⟩)
  have y'0 : ∀ f ∈ E0, y' ∉ f := fun f hf h => hy' (mem_Vs.2 ⟨f, mem_of_mem_erase hf, h⟩)
  set e1 := s(x, y) with he1
  set e2 := s(x', y') with he2
  set e3 := s(x, y') with he3
  set e4 := s(x', y) with he4
  have he2' : s(y', x') = e2 := Sym2.eq_swap
  have m1 : e1 ∉ E0 := notMem_erase _ _
  have m2 : e2 ∉ E0 := fun h => x'0 _ h (Sym2.mem_mk_left _ _)
  have m3 : e3 ∉ E0 := fun h => y'0 _ h (Sym2.mem_mk_right _ _)
  have m4 : e4 ∉ E0 := fun h => x'0 _ h (Sym2.mem_mk_left _ _)
  have d12 : e1 ≠ e2 := by
    rw [he1, he2, Ne, Sym2.eq_iff, not_or]
    exact ⟨fun h => xx' h.1, fun h => xy'' h.1⟩
  have d13 : e1 ≠ e3 := fun h => yy' (Sym2.congr_right.1 h)
  have d14 : e1 ≠ e4 := by
    rw [he1, he4, Ne, Sym2.eq_iff, not_or]
    exact ⟨fun h => xx' h.1, fun h => n12 h.1⟩
  have d23 : e2 ≠ e3 := by
    rw [he2, he3, Ne, Sym2.eq_iff, not_or]
    exact ⟨fun h => xx' h.1.symm, fun h => hxy' h.1⟩
  have d24 : e2 ≠ e4 := fun h => yy' (Sym2.congr_right.1 h).symm
  have d34 : e3 ≠ e4 := by
    rw [he3, he4, Ne, Sym2.eq_iff, not_or]
    exact ⟨fun h => xx' h.1, fun h => n12 h.1⟩
  have nd1 : ¬e1.IsDiag := fun c => n12 (Sym2.mk_isDiag_iff.1 c)
  have nd2 : ¬e2.IsDiag := fun c => hxy' (Sym2.mk_isDiag_iff.1 c)
  have nd3 : ¬e3.IsDiag := fun c => xy'' (Sym2.mk_isDiag_iff.1 c)
  have nd4 : ¬e4.IsDiag := fun c => yx' (Sym2.mk_isDiag_iff.1 c).symm
  -- the two configurations
  set c1 : SimpleGraph (Fin N) → ℝ := fun A => ind A e1 * ind A e2 * (1 - ind A e3) * (1 - ind A e4) with hc1
  set c2 : SimpleGraph (Fin N) → ℝ := fun A => ind A e3 * ind A e4 * (1 - ind A e1) * (1 - ind A e2) with hc2
  have conf1 : ∀ A, c1 A = if Swable A x y x' y' then 1 else 0 := by
    intro A
    have : Swable A x y x' y' ↔ A.Adj x y ∧ A.Adj x' y' ∧ ¬A.Adj x y' ∧ ¬A.Adj x' y :=
      ⟨fun h => ⟨h.a1, h.a2, h.n1, h.n2⟩, fun h => ⟨xx', xy'', yx', yy', h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
    simp only [hc1, he1, he2, he3, he4, ind_mk, this]
    by_cases a : A.Adj x y <;> by_cases b : A.Adj x' y' <;> by_cases c : A.Adj x y' <;>
      by_cases d : A.Adj x' y <;> simp [a, b, c, d]
  have conf2 : ∀ A, c2 A = if Swable A x y' x' y then 1 else 0 := by
    intro A
    have : Swable A x y' x' y ↔ A.Adj x y' ∧ A.Adj x' y ∧ ¬A.Adj x y ∧ ¬A.Adj x' y' :=
      ⟨fun h => ⟨h.a1, h.a2, h.n1, h.n2⟩, fun h => ⟨xx', n12, hxy'.symm, yy'.symm, h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
    simp only [hc2, he1, he2, he3, he4, ind_mk, this]
    by_cases a : A.Adj x y <;> by_cases b : A.Adj x' y' <;> by_cases c : A.Adj x y' <;>
      by_cases d : A.Adj x' y <;> simp [a, b, c, d]
  have f0inv : ∀ A, W.Yp (sw A x y x' y') E0 = W.Yp A E0 := by
    intro A
    refine prod_congr rfl fun e he => ?_
    unfold Y
    congr 1
    have q1 : e ≠ e1 := fun c => m1 (c ▸ he)
    have q2 : e ≠ e2 := fun c => m2 (c ▸ he)
    have q3 : e ≠ e3 := fun c => m3 (c ▸ he)
    have q4 : e ≠ e4 := fun c => m4 (c ▸ he)
    clear_value e1 e2 e3 e4
    induction e using Sym2.ind with
    | _ a b =>
      rw [ind_mk, ind_mk]
      refine if_congr ?_ rfl rfl
      rw [sw_adj, ← he1, ← he2, ← he3, ← he4]
      simp only [ne_eq, q1, q2, q3, q4, not_false_eq_true, and_true, or_false]
      exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
  have exch : ∑ A ∈ regs N k, W.w A * (W.Yp A E0 * c2 A)
      = ∑ A ∈ regs N k, W.w (sw A x y x' y') * (W.Yp A E0 * c1 A) := by
    simp only [conf1, conf2, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, ← sum_filter]
    refine sum_bij' (fun B _ => sw B x y' x' y) (fun A _ => sw A x y x' y') ?_ ?_ ?_ ?_ ?_
    · intro B hB
      rw [mem_filter, mem_regs] at hB ⊢
      exact ⟨sw_isRegular hB.2 hB.1, hB.2.back⟩
    · intro A hA
      rw [mem_filter, mem_regs] at hA ⊢
      exact ⟨sw_isRegular hA.2 hA.1, hA.2.back⟩
    · intro B hB
      exact sw_sw (mem_filter.1 hB).2
    · intro A hA
      exact sw_sw (mem_filter.1 hA).2
    · intro B hB
      have h := (mem_filter.1 hB).2
      have e := sw_sw h
      simp only [e]
      rw [← f0inv (sw B x y' x' y), e]
  -- the error term
  have err : |W.Ex (fun A => W.Yp A E0 * (c1 A - c2 A))| ≤ 2 ^ E0.card * C2 * W.p ^ (E0.card + 2) * Er := by
    have e : W.Ex (fun A => W.Yp A E0 * (c1 A - c2 A))
        = W.Ex (fun A => W.Yp A E0 * c1 A * (1 - W.w (sw A x y x' y') / W.w A)) := by
      unfold Ex
      congr 1
      have l : ∀ A, W.w A * (W.Yp A E0 * (c1 A - c2 A))
          = W.w A * (W.Yp A E0 * c1 A) - W.w A * (W.Yp A E0 * c2 A) := fun A => by ring
      have r : ∀ A, W.w A * (W.Yp A E0 * c1 A * (1 - W.w (sw A x y x' y') / W.w A))
          = W.w A * (W.Yp A E0 * c1 A) - W.w (sw A x y x' y') * (W.Yp A E0 * c1 A) := fun A => by
        have := (W.pos A).ne'
        field_simp
      simp only [l, r, sum_sub_distrib, exch]
    rw [e]
    have pt : ∀ A ∈ regs N k, |W.Yp A E0 * c1 A * (1 - W.w (sw A x y x' y') / W.w A)|
        ≤ ∑ T ∈ E0.powerset, W.p ^ (E0.card - T.card) * ((if Swable A x y x' y' then (1 : ℝ) else 0)
          * (∏ e ∈ insert e1 (insert e2 T), ind A e) * W.dlt x y x' y' A) := by
      intro A _
      rw [abs_mul, abs_mul, abs_sub_comm, conf1]
      change |W.Yp A E0| * _ * W.dlt x y x' y' A ≤ _
      by_cases c : Swable A x y x' y'
      swap
      · simp [c]
      simp only [if_pos c, abs_one, mul_one, one_mul]
      have d0 : 0 ≤ W.dlt x y x' y' A := abs_nonneg _
      refine (mul_le_mul_of_nonneg_right (W.abs_Yp_le A E0) d0).trans (le_of_eq ?_)
      rw [sum_mul]
      refine sum_congr rfl fun T hT => ?_
      have hT' := mem_powerset.1 hT
      have a1 : ind A e1 = 1 := by rw [he1, ind_mk, if_pos c.a1]
      have a2 : ind A e2 = 1 := by rw [he2, ind_mk, if_pos c.a2]
      have t1 : e1 ∉ insert e2 T := by
        rw [mem_insert, not_or]; exact ⟨d12, fun h => m1 (hT' h)⟩
      have t2 : e2 ∉ T := fun h => m2 (hT' h)
      rw [prod_insert t1, prod_insert t2, a1, a2, one_mul, one_mul]
      ring
    refine (W.abs_Ex_le _).trans ((W.Ex_mono pt).trans ?_)
    rw [W.Ex_sum]
    have each : ∀ T ∈ E0.powerset, W.Ex (fun A => W.p ^ (E0.card - T.card) *
        ((if Swable A x y x' y' then (1 : ℝ) else 0) * (∏ e ∈ insert e1 (insert e2 T), ind A e)
          * W.dlt x y x' y' A)) ≤ C2 * W.p ^ (E0.card + 2) * Er := by
      intro T hT
      have hT' := mem_powerset.1 hT
      have t1 : e1 ∉ insert e2 T := by
        rw [mem_insert, not_or]; exact ⟨d12, fun h => m1 (hT' h)⟩
      have t2 : e2 ∉ T := fun h => m2 (hT' h)
      have cT : (insert e1 (insert e2 T)).card = T.card + 2 := by
        rw [card_insert_of_notMem t1, card_insert_of_notMem t2]
      have tle := card_le_card hT'
      have sw := hS x y x' y' n12 xx' xy'' yx' yy' hxy' (insert e1 (insert e2 T)) (by
          intro e he
          rcases mem_insert.1 he with rfl | he
          · exact nd1
          rcases mem_insert.1 he with rfl | he
          · exact nd2
          exact nd0 e (hT' he)) (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
          (by rw [cT]; omega)
      rw [W.Ex_const_mul]
      refine (mul_le_mul_of_nonneg_left sw (pow_nonneg hp.le _)).trans (le_of_eq ?_)
      rw [cT, show E0.card + 2 = (E0.card - T.card) + (T.card + 2) by omega, pow_add _ (E0.card - T.card)]
      ring
    refine (sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_)
    rw [card_powerset, nsmul_eq_mul]
    push_cast
    ring
  -- expansion in the four variables
  set I1 := insert e1 E0 with hI1
  set I2 := insert e2 E0 with hI2
  set I3 := insert e3 E0 with hI3
  set I4 := insert e4 E0 with hI4
  set I12 := insert e1 (insert e2 E0) with hI12
  set I34 := insert e3 (insert e4 E0) with hI34
  set I134 := insert e1 (insert e3 (insert e4 E0)) with hI134
  set I234 := insert e3 (insert e2 (insert e4 E0)) with hI234
  set I123 := insert e1 (insert e2 (insert e3 E0)) with hI123
  set I124 := insert e1 (insert e2 (insert e4 E0)) with hI124
  have nm : ∀ {a : Sym2 (Fin N)} {S : Finset (Sym2 (Fin N))}, a ∉ E0 → (∀ b ∈ S, a ≠ b) → a ∉ S ∪ E0 := by
    intro a S h h' c
    rcases mem_union.1 c with c | c
    exacts [h' a c rfl, h c]
  have u1 : I1 = {e1} ∪ E0 := by rw [hI1, insert_eq]
  have u2 : I2 = {e2} ∪ E0 := by rw [hI2, insert_eq]
  have u3 : I3 = {e3} ∪ E0 := by rw [hI3, insert_eq]
  have u4 : I4 = {e4} ∪ E0 := by rw [hI4, insert_eq]
  have u12 : I12 = {e1, e2} ∪ E0 := by rw [hI12]; simp [insert_union, singleton_union]
  have u34 : I34 = {e3, e4} ∪ E0 := by rw [hI34]; simp [insert_union, singleton_union]
  have u134 : I134 = {e1, e3, e4} ∪ E0 := by rw [hI134]; simp [insert_union, singleton_union]
  have u234 : I234 = {e3, e2, e4} ∪ E0 := by rw [hI234]; simp [insert_union, singleton_union]
  have u123 : I123 = {e1, e2, e3} ∪ E0 := by rw [hI123]; simp [insert_union, singleton_union]
  have u124 : I124 = {e1, e2, e4} ∪ E0 := by rw [hI124]; simp [insert_union, singleton_union]
  have q1 : e1 ∉ E0 := m1
  have n3 : e3 ∉ insert e4 E0 := by rw [mem_insert, not_or]; exact ⟨d34, m3⟩
  have n2_4 : e2 ∉ insert e4 E0 := by rw [mem_insert, not_or]; exact ⟨d24, m2⟩
  have n3_24 : e3 ∉ insert e2 (insert e4 E0) := by
    rw [mem_insert, mem_insert, not_or, not_or]; exact ⟨d23.symm, d34, m3⟩
  have n2_3 : e2 ∉ insert e3 E0 := by rw [mem_insert, not_or]; exact ⟨d23, m2⟩
  have n1_2 : e1 ∉ insert e2 E0 := by rw [mem_insert, not_or]; exact ⟨d12, m1⟩
  have n1_34 : e1 ∉ insert e3 (insert e4 E0) := by
    rw [mem_insert, mem_insert, not_or, not_or]; exact ⟨d13, d14, m1⟩
  have n1_23 : e1 ∉ insert e2 (insert e3 E0) := by
    rw [mem_insert, mem_insert, not_or, not_or]; exact ⟨d12, d13, m1⟩
  have n1_24 : e1 ∉ insert e2 (insert e4 E0) := by
    rw [mem_insert, mem_insert, not_or, not_or]; exact ⟨d12, d14, m1⟩
  set h := E.card with hh
  have cI : ∀ S : Finset (Sym2 (Fin N)), ∀ n, S.card = n → W.Ex (fun A => W.Yp A S) = W.p ^ n * W.M S :=
    fun S n hn => by rw [W.Ex_Yp, hn]
  have k1 : I1.card = h := by rw [hI1, card_insert_of_notMem m1]; omega
  have k2 : I2.card = h := by rw [hI2, card_insert_of_notMem m2]; omega
  have k3 : I3.card = h := by rw [hI3, card_insert_of_notMem m3]; omega
  have k4 : I4.card = h := by rw [hI4, card_insert_of_notMem m4]; omega
  have k12 : I12.card = h + 1 := by rw [hI12, card_insert_of_notMem n1_2, card_insert_of_notMem m2]; omega
  have k34 : I34.card = h + 1 := by rw [hI34, card_insert_of_notMem n3, card_insert_of_notMem m4]; omega
  have k134 : I134.card = h + 2 := by
    rw [hI134, card_insert_of_notMem n1_34, card_insert_of_notMem n3, card_insert_of_notMem m4]; omega
  have k234 : I234.card = h + 2 := by
    rw [hI234, card_insert_of_notMem n3_24, card_insert_of_notMem n2_4, card_insert_of_notMem m4]; omega
  have k123 : I123.card = h + 2 := by
    rw [hI123, card_insert_of_notMem n1_23, card_insert_of_notMem n2_3, card_insert_of_notMem m3]; omega
  have k124 : I124.card = h + 2 := by
    rw [hI124, card_insert_of_notMem n1_24, card_insert_of_notMem n2_4, card_insert_of_notMem m4]; omega
  set p := W.p with hpW
  have expand : W.Ex (fun A => W.Yp A E0 * (c1 A - c2 A))
      = p * (1 - p) * (p ^ h * W.M I1 + p ^ h * W.M I2 - p ^ h * W.M I3 - p ^ h * W.M I4)
        + (1 - 2 * p) * (p ^ (h + 1) * W.M I12 - p ^ (h + 1) * W.M I34)
        + (p ^ (h + 2) * W.M I134 + p ^ (h + 2) * W.M I234 - p ^ (h + 2) * W.M I123
          - p ^ (h + 2) * W.M I124) := by
    rw [← cI I1 h k1, ← cI I2 h k2, ← cI I3 h k3, ← cI I4 h k4, ← cI I12 _ k12, ← cI I34 _ k34,
      ← cI I134 _ k134, ← cI I234 _ k234, ← cI I123 _ k123, ← cI I124 _ k124]
    simp only [← W.Ex_add, ← W.Ex_sub, ← W.Ex_const_mul]
    refine W.Ex_congr fun A _ => ?_
    simp only [hI1, hI2, hI3, hI4, hI12, hI34, hI134, hI234, hI123, hI124, W.Yp_insert m1, W.Yp_insert m2,
      W.Yp_insert m3, W.Yp_insert m4, W.Yp_insert n1_2, W.Yp_insert n3, W.Yp_insert n1_34,
      W.Yp_insert n3_24, W.Yp_insert n2_4, W.Yp_insert n1_23, W.Yp_insert n2_3, W.Yp_insert n1_24]
    have yi : ∀ e, ind A e = W.Y A e + p := fun e => by rw [Y, ← hpW]; ring
    simp only [hc1, hc2, yi]
    ring
  -- leaf graphs
  have nds : ∀ S : Finset (Sym2 (Fin N)), (∀ e ∈ S, ¬e.IsDiag) → ND (S ∪ E0) := by
    intro S hS e he
    rcases mem_union.1 he with he | he
    exacts [hS e he, nd0 e he]
  have nx' : ∀ a b : Fin N, x' ≠ a → x' ≠ b → x' ∉ s(a, b) := fun a b h1 h2 => by
    rw [Sym2.mem_iff, not_or]; exact ⟨h1, h2⟩
  have ny' : ∀ a b : Fin N, y' ≠ a → y' ≠ b → y' ∉ s(a, b) := fun a b h1 h2 => by
    rw [Sym2.mem_iff, not_or]; exact ⟨h1, h2⟩
  have x1 : x' ∉ e1 := nx' _ _ xx'.symm yx'.symm
  have x3 : x' ∉ e3 := nx' _ _ xx'.symm hxy'
  have y1 : y' ∉ e1 := ny' _ _ xy''.symm yy'.symm
  have y4 : y' ∉ e4 := ny' _ _ hxy'.symm yy'.symm
  have x'2 : x' ∈ e2 := Sym2.mem_mk_left _ _
  have x'4 : x' ∈ e4 := Sym2.mem_mk_left _ _
  have y'2 : y' ∈ e2 := Sym2.mem_mk_right _ _
  have y'3 : y' ∈ e3 := Sym2.mem_mk_right _ _
  have leaf : ∀ (I S : Finset (Sym2 (Fin N))) (v : Fin N) (e : Sym2 (Fin N)) (n : ℕ), I = S ∪ E0 →
      I.card = n → h ≤ n → n ≤ h + 2 → (∀ f ∈ S, ¬f.IsDiag) → e ∈ S → v ∈ e → (∀ f ∈ S, v ∈ f → f = e) →
      (∀ f ∈ E0, v ∉ f) → |W.M I| ≤ β := by
    intro I S v e n hI hn h1 h2 hnd he hv hu h0
    refine hβ I (hI ▸ nds S hnd) (hI ▸ leaf_of S E0 v e he hv hu h0) (hn ▸ h1) (hn ▸ h2)
  have L2 : |W.M I2| ≤ β := leaf I2 {e2} x' e2 h u2 k2 le_rfl (by omega) (by simpa using nd2) (by simp) x'2
    (by simp) x'0
  have L3 : |W.M I3| ≤ β := leaf I3 {e3} y' e3 h u3 k3 le_rfl (by omega) (by simpa using nd3) (by simp) y'3
    (by simp) y'0
  have L4 : |W.M I4| ≤ β := leaf I4 {e4} x' e4 h u4 k4 le_rfl (by omega) (by simpa using nd4) (by simp) x'4
    (by simp) x'0
  have L12 : |W.M I12| ≤ β := leaf I12 {e1, e2} x' e2 _ u12 k12 (by omega) (by omega)
    (by simp [nd1, nd2]) (by simp) x'2 (by simp [x1]) x'0
  have L34 : |W.M I34| ≤ β := leaf I34 {e3, e4} y' e3 _ u34 k34 (by omega) (by omega)
    (by simp [nd3, nd4]) (by simp) y'3 (by simp [y4]) y'0
  have L134 : |W.M I134| ≤ β := leaf I134 {e1, e3, e4} y' e3 _ u134 k134 (by omega) le_rfl
    (by simp [nd1, nd3, nd4]) (by simp) y'3 (by simp [y1, y4]) y'0
  have L123 : |W.M I123| ≤ β := leaf I123 {e1, e2, e3} x' e2 _ u123 k123 (by omega) le_rfl
    (by simp [nd1, nd2, nd3]) (by simp) x'2 (by simp [x1, x3]) x'0
  have L124 : |W.M I124| ≤ β := leaf I124 {e1, e2, e4} y' e2 _ u124 k124 (by omega) le_rfl
    (by simp [nd1, nd2, nd4]) (by simp) y'2 (by simp [y1, y4]) y'0
  have eI1 : I1 = E := insert_erase hxy
  have eH : insert e3 (insert s(y', x') (insert e4 E0)) = I234 := by rw [he2']
  rw [eH, ← eI1]
  set q := 1 - p with hq
  have q0 : (1 : ℝ) / 2 ≤ q := by rw [hq]; linarith
  have qpos : 0 < q := lt_of_lt_of_le (by norm_num) q0
  set err' := W.Ex (fun A => W.Yp A E0 * (c1 A - c2 A)) with herr
  have main : W.M I1 = err' / (p ^ (h + 1) * q) - W.M I2 + W.M I3 + W.M I4
      - (1 - 2 * p) / q * (W.M I12 - W.M I34)
      - p / q * (W.M I134 + W.M I234 - W.M I123 - W.M I124) := by
    have pn := (pow_pos hp (h + 1)).ne'
    have qn := qpos.ne'
    rw [expand, pow_succ p (h + 1), pow_succ p h]
    field_simp
    ring
  have eb : |err' / (p ^ (h + 1) * q)| ≤ 2 ^ h * C2 * Er := by
    have pos : 0 < p ^ (h + 1) * q := mul_pos (pow_pos hp _) qpos
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
    refine err.trans ?_
    have e2h : (2 : ℝ) ^ h = 2 ^ E0.card * 2 := by rw [← pow_succ, c0]
    have e3h : E0.card + 2 = h + 1 := by omega
    rw [e3h, e2h]
    have X : 0 ≤ (2 : ℝ) ^ E0.card * C2 * p ^ (h + 1) * Er := by
      have := pow_nonneg hp.le (h + 1)
      positivity
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * q by linarith) X
    linarith only [this]
  have a1 : |(1 - 2 * p) / q| ≤ 1 := by
    rw [abs_div, abs_of_pos qpos, div_le_one qpos, abs_of_nonneg (by linarith), hq]; linarith
  have a2 : p / q ≤ 1 := by rw [div_le_one qpos]; linarith
  have a20 : 0 ≤ p / q := div_nonneg hp.le qpos.le
  have t12 : |(1 - 2 * p) / q * (W.M I12 - W.M I34)| ≤ 2 * β := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) a1).trans ((abs_sub _ _).trans ?_)
    linarith
  have t3 : |p / q * (W.M I134 + W.M I234 - W.M I123 - W.M I124)| ≤ p / q * |W.M I234| + 3 * β := by
    rw [abs_mul, abs_of_nonneg a20]
    have s : |W.M I134 + W.M I234 - W.M I123 - W.M I124| ≤ |W.M I234| + 3 * β := by
      rw [abs_le]
      have := abs_le.1 L134
      have := abs_le.1 L123
      have := abs_le.1 L124
      have h5 := le_abs_self (W.M I234)
      have h6 := neg_abs_le (W.M I234)
      constructor <;> linarith
    refine (mul_le_mul_of_nonneg_left s a20).trans ?_
    have b0 : 0 ≤ β := (abs_nonneg _).trans L2
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by linarith) a2)
  rw [main, abs_le]
  have := abs_le.1 eb
  have := abs_le.1 L2
  have := abs_le.1 L3
  have := abs_le.1 L4
  have := abs_le.1 t12
  have := abs_le.1 t3
  constructor <;> linarith

/-! ## Paths -/

/-- The pairs of consecutive entries. -/
def pathE : List (Fin N) → Finset (Sym2 (Fin N))
  | a :: b :: l => insert s(a, b) (pathE (b :: l))
  | _ => ∅

lemma pathE_cons (a b : Fin N) (l : List (Fin N)) : pathE (a :: b :: l) = insert s(a, b) (pathE (b :: l)) := rfl

lemma pathE_one (a : Fin N) : pathE [a] = ∅ := rfl

lemma mem_of_pathE {e : Sym2 (Fin N)} {v : Fin N} (hv : v ∈ e) :
    ∀ l : List (Fin N), e ∈ pathE l → v ∈ l := by
  intro l
  induction l with
  | nil => simp [pathE]
  | cons a l ih =>
    cases l with
    | nil => simp [pathE]
    | cons b l =>
      rw [pathE_cons, mem_insert]
      rintro (rfl | h)
      · rcases Sym2.mem_iff.1 hv with h | h <;> simp [h]
      · exact List.mem_cons_of_mem _ (ih h)

lemma pathE_spec : ∀ l : List (Fin N), l.Nodup → ND (pathE l) ∧ (pathE l).card = l.length - 1 := by
  intro l
  induction l with
  | nil => intro _; exact ⟨by simp [ND, pathE], rfl⟩
  | cons a l ih =>
    intro h
    cases l with
    | nil => exact ⟨by simp [ND, pathE], rfl⟩
    | cons b l =>
      rw [List.nodup_cons] at h
      obtain ⟨n, c⟩ := ih h.2
      have nm : s(a, b) ∉ pathE (b :: l) := fun c' => h.1 (mem_of_pathE (Sym2.mem_mk_left _ _) _ c')
      have ab : a ≠ b := fun e => h.1 (by simp [e])
      constructor
      · intro e he
        rw [pathE_cons, mem_insert] at he
        rcases he with rfl | he
        exacts [fun c => ab (Sym2.mk_isDiag_iff.1 c), n e he]
      · rw [pathE_cons, card_insert_of_notMem nm, c]
        simp

lemma pathE_inner (y : Fin N) : ∀ (L : List (Fin N)) (a : Fin N) (e : Sym2 (Fin N)),
    e ∈ pathE (a :: (L ++ [y])) → (L = [] ∧ e = s(a, y)) ∨ ∃ v ∈ L, v ∈ e := by
  intro L
  induction L with
  | nil =>
    intro a e he
    rw [List.nil_append, pathE_cons, pathE_one] at he
    exact Or.inl ⟨rfl, by simpa using he⟩
  | cons b L ih =>
    intro a e he
    rw [List.cons_append, pathE_cons, mem_insert] at he
    refine Or.inr ?_
    rcases he with rfl | he
    · exact ⟨b, List.mem_cons_self, Sym2.mem_mk_right _ _⟩
    rcases ih b e he with ⟨_, rfl⟩ | ⟨v, hv, hve⟩
    · exact ⟨b, List.mem_cons_self, Sym2.mem_mk_left _ _⟩
    · exact ⟨v, List.mem_cons_of_mem _ hv, hve⟩

/-- A list of fresh interior vertices for the pair `xy` of the graph `insert xy E0`. -/
structure Valid (E0 : Finset (Sym2 (Fin N))) (x y : Fin N) (L : List (Fin N)) : Prop where
  nd : ND E0
  n0 : s(x, y) ∉ E0
  xy : x ≠ y
  nodup : L.Nodup
  fresh : ∀ v ∈ L, v ∉ Vs (insert s(x, y) E0)

def EL (E0 : Finset (Sym2 (Fin N))) (x y : Fin N) (L : List (Fin N)) : Finset (Sym2 (Fin N)) :=
  E0 ∪ pathE (x :: (L ++ [y]))

variable {E0 : Finset (Sym2 (Fin N))} {x y : Fin N} {L : List (Fin N)}

lemma Valid.full (h : Valid E0 x y L) : (x :: (L ++ [y])).Nodup := by
  have xV : x ∈ Vs (insert s(x, y) E0) := mem_Vs.2 ⟨_, mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
  have yV : y ∈ Vs (insert s(x, y) E0) := mem_Vs.2 ⟨_, mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
  rw [List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
  refine ⟨⟨fun c => h.fresh _ c xV, h.xy⟩, List.nodup_append.2 ⟨h.nodup, List.nodup_singleton _, ?_⟩⟩
  intro a ha b hb e
  rw [List.mem_singleton] at hb
  exact h.fresh _ ha (e ▸ hb ▸ yV)

lemma Valid.disj (h : Valid E0 x y L) : Disjoint E0 (pathE (x :: (L ++ [y]))) := by
  rw [disjoint_left]
  intro e he hp
  rcases pathE_inner y L x e hp with ⟨_, rfl⟩ | ⟨v, hv, hve⟩
  · exact h.n0 he
  · exact h.fresh v hv (mem_Vs.2 ⟨e, mem_insert_of_mem he, hve⟩)

lemma Valid.spec (h : Valid E0 x y L) : ND (EL E0 x y L) ∧ (EL E0 x y L).card = E0.card + L.length + 1 := by
  obtain ⟨n, c⟩ := pathE_spec _ h.full
  constructor
  · intro e he
    rcases mem_union.1 he with he | he
    exacts [h.nd e he, n e he]
  · rw [EL, card_union_of_disjoint h.disj, c]
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

lemma EL_nil : EL E0 x y [] = insert s(x, y) E0 := by
  rw [EL, List.nil_append, pathE_cons, pathE_one, union_comm, insert_union, empty_union]

/-- The bound obtained by iterating Lemma II.2. -/
lemma iter {R n : ℕ} {C2 Er β : ℝ} (hS : W.Sw R C2 Er) (hC : 0 ≤ C2) (hEr : 0 ≤ Er) (hβ0 : 0 ≤ β)
    (hR : E0.card + 1 + 2 * n ≤ R) (hN : 2 * R + 2 * n + 4 ≤ N)
    (hβ : ∀ F, ND F → Leaf F → E0.card + 1 ≤ F.card → F.card ≤ E0.card + 1 + 2 * n → |W.M F| ≤ β) :
    ∀ m L, Valid E0 x y L → L.length + 2 * m = 2 * n → ∃ L', Valid E0 x y L' ∧ L'.length = 2 * n ∧
      |W.M (EL E0 x y L)| ≤ (W.p / (1 - W.p)) ^ m * |W.M (EL E0 x y L')| + m * (8 * β + 2 ^ R * C2 * Er) := by
  have hp := W.p_pos
  have hp2 := W.p_le
  have r0 : 0 ≤ W.p / (1 - W.p) := div_nonneg hp.le (by linarith)
  have r1 : W.p / (1 - W.p) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  set K := 8 * β + 2 ^ R * C2 * Er with hK
  have K0 : 0 ≤ K := by positivity
  intro m
  induction m with
  | zero =>
    intro L hL hl
    exact ⟨L, hL, by omega, by simp⟩
  | succ m ih =>
    intro L hL hl
    obtain ⟨nd, card⟩ := hL.spec
    obtain ⟨z, rest, hz⟩ : ∃ z rest, L ++ [y] = z :: rest := by
      cases L with
      | nil => exact ⟨y, [], rfl⟩
      | cons a l => exact ⟨a, l ++ [y], rfl⟩
    have full := hL.full
    rw [hz] at full
    have xz : x ≠ z := fun e => (List.nodup_cons.1 full).1 (by simp [e])
    set E1 := E0 ∪ pathE (z :: rest) with hE1
    have nxz : s(x, z) ∉ E1 := by
      rw [hE1, mem_union, not_or]
      constructor
      · intro c
        exact disjoint_left.1 hL.disj c (by rw [hz, pathE_cons]; exact mem_insert_self _ _)
      · exact fun c => (List.nodup_cons.1 full).1 (mem_of_pathE (Sym2.mem_mk_left _ _) _ c)
    have eEL : EL E0 x y L = insert s(x, z) E1 := by
      rw [EL, hz, pathE_cons, hE1, union_insert]
    -- two fresh vertices
    set used := Vs (insert s(x, y) E0) ∪ L.toFinset with hused
    have cu : used.card + 2 ≤ N := by
      have c1 := card_Vs_le (insert s(x, y) E0)
      rw [card_insert_of_notMem hL.n0] at c1
      have c2 := L.toFinset_card_le
      have := card_union_le (Vs (insert s(x, y) E0)) L.toFinset
      rw [← hused] at this
      omega
    have : 1 < (usedᶜ).card := by
      rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨x', hx', y', hy', ne⟩ := one_lt_card.1 this
    rw [mem_compl, hused, mem_union, not_or, List.mem_toFinset] at hx' hy'
    have vsub : ∀ v ∈ Vs (EL E0 x y L), v ∈ used := by
      intro v hv
      obtain ⟨e, he, hve⟩ := mem_Vs.1 hv
      rw [hused, mem_union, List.mem_toFinset]
      rcases mem_union.1 he with he | he
      · exact Or.inl (mem_Vs.2 ⟨e, mem_insert_of_mem he, hve⟩)
      have := mem_of_pathE hve _ he
      rw [List.mem_cons, List.mem_append, List.mem_singleton] at this
      rcases this with h | h | h
      · exact Or.inl (mem_Vs.2 ⟨_, mem_insert_self _ _, h ▸ Sym2.mem_mk_left _ _⟩)
      · exact Or.inr h
      · exact Or.inl (mem_Vs.2 ⟨_, mem_insert_self _ _, h ▸ Sym2.mem_mk_right _ _⟩)
    have fx : x' ∉ Vs (EL E0 x y L) := fun c => by
      have := vsub _ c
      rw [hused, mem_union, List.mem_toFinset] at this
      exact this.elim hx'.1 hx'.2
    have fy : y' ∉ Vs (EL E0 x y L) := fun c => by
      have := vsub _ c
      rw [hused, mem_union, List.mem_toFinset] at this
      exact this.elim hy'.1 hy'.2
    have step := W.switch_identity hS hC hEr nd (x := x) (y := z) (x' := x') (y' := y')
      (by rw [eEL]; exact mem_insert_self _ _) fx fy ne (by omega)
      (fun F hF hl' a b => hβ F hF hl' (by omega) (by omega))
    have eE : (EL E0 x y L).erase s(x, z) = E1 := by rw [eEL, erase_insert nxz]
    have eH : insert s(x, y') (insert s(y', x') (insert s(x', z) E1)) = EL E0 x y (y' :: x' :: L) := by
      rw [EL, List.cons_append, List.cons_append, pathE_cons, pathE_cons, hz, pathE_cons, hE1]
      simp only [union_insert]
    rw [eE, eH] at step
    have val' : Valid E0 x y (y' :: x' :: L) := by
      refine ⟨hL.nd, hL.n0, hL.xy, ?_, ?_⟩
      · rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨ne.symm, hy'.2⟩, hx'.2, hL.nodup⟩
      · intro v hv
        rw [List.mem_cons, List.mem_cons] at hv
        rcases hv with rfl | rfl | hv
        exacts [hy'.1, hx'.1, hL.fresh v hv]
    obtain ⟨L', v', l', b'⟩ := ih (y' :: x' :: L) val' (by simp only [List.length_cons]; omega)
    refine ⟨L', v', l', ?_⟩
    have e2 : (2 : ℝ) ^ (EL E0 x y L).card * C2 * Er ≤ 2 ^ R * C2 * Er :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (by omega)) hC) hEr
    have s1 : |W.M (EL E0 x y L)| ≤ W.p / (1 - W.p) * |W.M (EL E0 x y (y' :: x' :: L))| + K := by
      rw [hK]; linarith only [step, e2]
    have s2 := mul_le_mul_of_nonneg_left b' r0
    have s3 : W.p / (1 - W.p) * ((m : ℝ) * K) ≤ m * K := mul_le_of_le_one_left (by positivity) r1
    rw [pow_succ']
    push_cast
    linarith only [s1, s2, s3]

/-- The bound of the last term of the iteration. -/
def Tail (n R : ℕ) (T : ℝ) : Prop :=
  ∀ (E0 : Finset (Sym2 (Fin N))) (x y : Fin N) (L : List (Fin N)), Valid E0 x y L → L.length = 2 * n →
    E0.card + 1 + 2 * n ≤ R → (W.p / (1 - W.p)) ^ n * |W.M (EL E0 x y L)| ≤ T

lemma core {R n : ℕ} {C2 Er β T : ℝ} (hS : W.Sw R C2 Er) (hC : 0 ≤ C2) (hEr : 0 ≤ Er) (hβ0 : 0 ≤ β)
    (hT : W.Tail n R T) (hN : 2 * R + 2 * n + 4 ≤ N) {E : Finset (Sym2 (Fin N))} (hE : ND E)
    (h1 : 1 ≤ E.card) (hR : E.card + 2 * n ≤ R)
    (hβ : ∀ F, ND F → Leaf F → E.card ≤ F.card → F.card ≤ E.card + 2 * n → |W.M F| ≤ β) :
    |W.M E| ≤ n * (8 * β + 2 ^ R * C2 * Er) + T := by
  obtain ⟨e, he⟩ := card_pos.1 (show 0 < E.card by omega)
  induction e using Sym2.ind with
  | _ x y =>
    have xy : x ≠ y := fun c => hE _ he (Sym2.mk_isDiag_iff.2 c)
    set E0 := E.erase s(x, y) with hE0
    have c0 : E0.card + 1 = E.card := card_erase_add_one he
    have ee : insert s(x, y) E0 = E := insert_erase he
    have val : Valid E0 x y [] := ⟨fun e h => hE e (mem_of_mem_erase h), notMem_erase _ _, xy,
      List.nodup_nil, by simp⟩
    obtain ⟨L', v', l', b⟩ := W.iter hS hC hEr hβ0 (E0 := E0) (x := x) (y := y) (n := n) (by omega) hN
      (fun F a b c d => hβ F a b (by omega) (by omega)) n [] val (by simp)
    rw [EL_nil, ee] at b
    have := hT E0 x y L' v' l' (by omega)
    linarith only [b, this]

lemma two_leaf {F : Finset (Sym2 (Fin N))} (hF : ND F) (h : F.card = 2) : Leaf F := by
  obtain ⟨a, b, ab, rfl⟩ := card_eq_two.1 h
  have : ∃ v ∈ a, v ∉ b := by
    by_contra c
    push Not at c
    refine ab ?_
    have na := hF a (by simp)
    induction a using Sym2.ind with
    | _ u v =>
      have uv : u ≠ v := fun e => na (Sym2.mk_isDiag_iff.2 e)
      exact ((Sym2.mem_and_mem_iff uv).1 ⟨c u (Sym2.mem_mk_left _ _), c v (Sym2.mem_mk_right _ _)⟩).symm
  obtain ⟨v, va, vb⟩ := this
  refine ⟨v, card_eq_one.2 ⟨a, ?_⟩⟩
  ext f
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hf | hf, hv⟩
    · exact hf
    · rw [hf] at hv
      exact absurd hv vb
  · rintro rfl
    exact ⟨Or.inl rfl, va⟩

/-- **Lemma II.4**: the constant. -/
def C4 (R n : ℕ) (C2 CT : ℝ) : ℝ :=
  96 * n * R * (8 * n * (24 * R * 9 ^ R) + n * 2 ^ R * C2 + CT + 24 * R * 9 ^ R) + n * 2 ^ R * C2 + CT

lemma C4_nonneg (R n : ℕ) {C2 CT : ℝ} (h1 : 0 ≤ C2) (h2 : 0 ≤ CT) : 0 ≤ C4 R n C2 CT := by
  unfold C4; positivity

/-- **Lemma II.4.** -/
theorem moment_bound {R n Lm : ℕ} {C2 Er CT : ℝ} (hI : W.Incl R) (hS : W.Sw R C2 Er) (hC : 0 ≤ C2)
    (hEr : 0 ≤ Er) (hCT : 0 ≤ CT) (hT : W.Tail n R (CT / (k : ℝ) ^ 2)) (hR : Lm + 4 * n ≤ R)
    (hN : 4 * R + 2 * n + 4 ≤ N) {E : Finset (Sym2 (Fin N))} (hE : ND E) (h3 : 3 ≤ E.card) (hL : E.card ≤ Lm) :
    |W.M E| ≤ C4 R n C2 CT * (1 / (k : ℝ) ^ 2 + Er) := by
  have hp := W.p_pos
  have hp2 := W.p_le
  have k0 : (0 : ℝ) < k := by exact_mod_cast W.hk
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast W.hk
  have N0 : (0 : ℝ) < N := by linarith [W.N8]
  have pN : (k : ℝ) ≤ W.p * N := by
    rw [p, div_mul_eq_mul_div, le_div_iff₀ W.N1_pos, W.cast_N1]
    have := mul_le_mul_of_nonneg_left (show (N : ℝ) - 1 ≤ N by linarith) k0.le
    linarith
  set x : ℝ := 1 / (k : ℝ) + Er with hx
  have x0 : 0 ≤ x := by positivity
  set A1 : ℝ := 24 * R * 9 ^ R with hA1
  have A10 : 0 ≤ A1 := by positivity
  -- the leaf bound from `(4h/N)(B + 2B/p)`
  have leafgen : ∀ (h : ℕ) (B : ℝ), h ≤ R → 0 ≤ B → 4 * (h : ℝ) / N * (B + (B + B) / W.p) ≤ 12 * R * B / k := by
    intro h B hh hB
    have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    have hR' : (h : ℝ) ≤ R := by exact_mod_cast hh
    have s : B + (B + B) / W.p ≤ 3 * B / W.p := by
      have : B ≤ B / W.p := by
        rw [le_div_iff₀ hp]
        exact mul_le_of_le_one_right hB (by linarith)
      rw [show 3 * B / W.p = B / W.p + (B + B) / W.p by ring]
      linarith
    refine (mul_le_mul_of_nonneg_left s (by positivity)).trans ?_
    have e : 4 * (h : ℝ) / N * (3 * B / W.p) = 12 * h * B / (W.p * N) := by
      field_simp; ring
    rw [e]
    refine div_le_div₀ (by positivity) ?_ k0 pN
    have := mul_le_mul_of_nonneg_right hR' hB
    linarith only [this]
  have leaf1 : ∀ F, ND F → Leaf F → F.card ≤ R → |W.M F| ≤ A1 / k := by
    intro F hF hl hFR
    have pos : 0 < F.card := by
      obtain ⟨w, hw⟩ := hl
      have := card_filter_le F (fun e => w ∈ e)
      omega
    by_cases c1 : F.card = 1
    · obtain ⟨e, rfl⟩ := card_eq_one.1 c1
      rw [W.one_edge e (hF e (mem_singleton_self _)), abs_zero]
      positivity
    set h := F.card with hh
    have h9 : (9 : ℝ) ^ h ≤ 9 ^ R := pow_le_pow_right₀ (by norm_num) hFR
    have bnd : ∀ G : Finset (Sym2 (Fin N)), ND G → G.card ≤ h → |W.M G| ≤ 9 ^ R := fun G hG hc =>
      (W.abs_M_le hI hG (hc.trans hFR)).trans (pow_le_pow_right₀ (by norm_num) (hc.trans hFR))
    have := W.leaf_bound hF hl (B1 := 9 ^ R) (B2 := 9 ^ R) (B3 := 9 ^ R) (by omega) (by positivity)
      (by positivity) (by positivity) (fun G a b => bnd G a (by omega)) (fun G a b => bnd G a (by omega))
      (fun G a b => bnd G a (by omega))
    refine this.trans ((leafgen h (9 ^ R) hFR (by positivity)).trans ?_)
    refine div_le_div_of_nonneg_right ?_ k0.le
    rw [hA1]
    have : (0 : ℝ) ≤ R * 9 ^ R := by positivity
    linarith only [this]
  set A2 : ℝ := 8 * n * A1 + n * 2 ^ R * C2 + CT + A1 with hA2
  have nA : (0 : ℝ) ≤ 8 * n * A1 := by positivity
  have nB : (0 : ℝ) ≤ n * 2 ^ R * C2 := by positivity
  have A20 : 0 ≤ A2 := by rw [hA2]; linarith only [nA, nB, hCT, A10]
  have k2 : CT / (k : ℝ) ^ 2 ≤ CT / k :=
    div_le_div_of_nonneg_left hCT k0 (by rw [sq]; exact le_mul_of_one_le_left k0.le k1)
  have A1x : A1 / k ≤ A2 * x := by
    have h1 : A1 / k ≤ A2 / k := div_le_div_of_nonneg_right (by rw [hA2]; linarith only [nA, nB, hCT]) k0.le
    refine h1.trans ?_
    rw [hx, mul_add, mul_one_div]
    exact le_add_of_nonneg_right (mul_nonneg A20 hEr)
  -- Step 1
  have step1 : ∀ F, ND F → 2 ≤ F.card → F.card + 2 * n ≤ R → |W.M F| ≤ A2 * x := by
    intro F hF h2 hFR
    by_cases c : F.card = 2
    · exact (leaf1 F hF (two_leaf hF c) (by omega)).trans A1x
    have := W.core hS hC hEr (β := A1 / k) (div_nonneg A10 k0.le) hT (by omega) hF (by omega) hFR
      (fun G a b _ d => leaf1 G a b (by omega))
    refine this.trans ?_
    have e1 : (n : ℝ) * (8 * (A1 / k) + 2 ^ R * C2 * Er) = 8 * n * A1 / k + n * 2 ^ R * C2 * Er := by ring
    have t1 : n * 2 ^ R * C2 * Er ≤ A2 * Er :=
      mul_le_mul_of_nonneg_right (by rw [hA2]; linarith only [nA, hCT, A10]) hEr
    have t2 : 8 * n * A1 / (k : ℝ) + CT / k ≤ A2 / k := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by rw [hA2]; linarith only [nB, A10]) k0.le
    have e2 : A2 * x = A2 / k + A2 * Er := by rw [hx]; ring
    rw [e1, e2]
    linarith only [t1, t2, k2]
  -- Step 2
  set β3 : ℝ := 12 * R * (A2 * x) / k with hβ3
  have β30 : 0 ≤ β3 := by positivity
  have step2 : ∀ F, ND F → Leaf F → 3 ≤ F.card → F.card + 2 * n ≤ R → |W.M F| ≤ β3 := by
    intro F hF hl h3' hFR
    have B : ∀ G : Finset (Sym2 (Fin N)), ND G → 1 ≤ G.card → G.card ≤ F.card → |W.M G| ≤ A2 * x := by
      intro G hG g1 g2
      by_cases c : G.card = 1
      · obtain ⟨e, rfl⟩ := card_eq_one.1 c
        rw [W.one_edge e (hG e (mem_singleton_self _)), abs_zero]
        exact mul_nonneg A20 x0
      exact step1 G hG (by omega) (by omega)
    have := W.leaf_bound hF hl (B1 := A2 * x) (B2 := A2 * x) (B3 := A2 * x) (by omega) (mul_nonneg A20 x0)
      (mul_nonneg A20 x0) (mul_nonneg A20 x0) (fun G a b => B G a (by omega) (by omega))
      (fun G a b => B G a (by omega) (by omega)) (fun G a b => B G a (by omega) (by omega))
    exact this.trans (leafgen _ _ (by omega) (mul_nonneg A20 x0))
  -- Step 3
  have := W.core hS hC hEr β30 hT (by omega) hE (by omega) (by omega)
    (fun F a b c d => step2 F a b (by omega) (by omega))
  refine this.trans ?_
  set z : ℝ := 1 / (k : ℝ) ^ 2 + Er with hz
  have z0 : 0 ≤ z := by positivity
  have β3z : β3 ≤ 12 * R * A2 * z := by
    have e : β3 = 12 * R * A2 * (1 / (k : ℝ) ^ 2 + Er / k) := by
      rw [hβ3, hx]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : Er / k ≤ Er := div_le_self hEr k1
    rw [hz]; linarith
  have t1 : (n : ℝ) * (8 * β3) ≤ 96 * n * R * A2 * z := by
    have := mul_le_mul_of_nonneg_left β3z (show (0 : ℝ) ≤ 8 * n by positivity)
    linarith only [this]
  have t2 : (n : ℝ) * (2 ^ R * C2 * Er) ≤ n * 2 ^ R * C2 * z := by
    have : Er ≤ z := by rw [hz]; exact le_add_of_nonneg_left (by positivity)
    have := mul_le_mul_of_nonneg_left this nB
    linarith only [this]
  have t3 : CT / (k : ℝ) ^ 2 ≤ CT * z := by
    rw [hz, mul_add, mul_one_div]; exact le_add_of_nonneg_right (mul_nonneg hCT hEr)
  have e : C4 R n C2 CT * z = 96 * n * R * A2 * z + n * 2 ^ R * C2 * z + CT * z := by
    rw [C4, hA2, hA1]; ring
  rw [e, mul_add]
  linarith only [t1, t2, t3]

/-! ## Lemma II.5 -/

/-- The indicator of a pair in `G`, where `G = A` or its complement. -/
def indG (f : Bool) (A : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) : ℝ := if f then 1 - ind A e else ind A e

/-- The number of unordered pairs of distinct edges sharing a vertex. -/
def iotaE (E : Finset (Sym2 (Fin N))) : ℕ := ((E.powersetCard 2).filter fun P => ∃ v, ∀ e ∈ P, v ∈ e).card

lemma M_adj {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    W.M {s(a, b), s(a, c)} = -((1 - W.p) / (W.p * (N - 2))) := by
  have ne : s(a, b) ≠ s(a, c) := fun h => hbc (Sym2.congr_right.1 h)
  have hp := W.p_pos
  have N2 : (N : ℝ) - 2 ≠ 0 := by linarith [W.N8]
  have cov := W.cov_adj hab hac hbc
  unfold M Yp
  rw [card_pair ne]
  simp only [prod_pair ne]
  have : W.Ex (fun A => W.Y A s(a, b) * W.Y A s(a, c)) = -(W.p * (1 - W.p)) / (N - 2) := by
    rw [eq_div_iff N2, cov]
  rw [this]
  field_simp

lemma M_disj {a b c d : Fin N} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    W.M {s(a, b), s(c, d)} = 2 * (1 - W.p) / (W.p * ((N - 2) * (N - 3))) := by
  have ne : s(a, b) ≠ s(c, d) := by
    rw [Ne, Sym2.eq_iff, not_or]
    exact ⟨fun h => h2 h.1, fun h => h3 h.1⟩
  have hp := W.p_pos
  have N2 : (N : ℝ) - 2 ≠ 0 := by linarith [W.N8]
  have N3 : (N : ℝ) - 3 ≠ 0 := by linarith [W.N8]
  have cov := W.cov_disj h1 h2 h3 h4 h5 h6
  unfold M Yp
  rw [card_pair ne]
  simp only [prod_pair ne]
  have : W.Ex (fun A => W.Y A s(a, b) * W.Y A s(c, d)) = 2 * (W.p * (1 - W.p)) / ((N - 2) * (N - 3)) := by
    rw [eq_div_iff (mul_ne_zero N2 N3), cov]
  rw [this]
  field_simp

/-- **Lemma II.5.** -/
theorem incl_formula {Lm j : ℕ} {f : Bool} (hj : j = if f then N - 1 - k else k) {C4' Eb : ℝ} (hC4 : 0 ≤ C4')
    (hEb : 0 ≤ Eb) (hjN : 1 / ((j : ℝ) * N) ≤ Eb)
    (hM : ∀ T : Finset (Sym2 (Fin N)), ND T → 3 ≤ T.card → T.card ≤ Lm → |W.M T| ≤ C4' * (1 / (k : ℝ) ^ 2 + Eb * 0 + Er))
    (hr : ((k : ℝ) / j) ^ 3 * (1 / (k : ℝ) ^ 2 + Er) ≤ Eb) (hEr : 0 ≤ Er)
    {E : Finset (Sym2 (Fin N))} (hE : ND E) (hL : E.card ≤ Lm) :
    |W.Ex (fun A => ∏ e ∈ E, indG f A e)
        - ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ E.card * (1 - iotaE E * (1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)))|
      ≤ ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ E.card * (2 ^ Lm * (20 + C4') * Eb) := by
  have hp := W.p_pos
  have hp2 := W.p_le
  have N8 := W.N8
  have k0 : (0 : ℝ) < k := by exact_mod_cast W.hk
  have hkN := W.hk2
  have hN8 := W.hN
  have hk1 := W.hk
  have jk : k ≤ j := by rw [hj]; cases f <;> simp <;> omega
  have jN : j ≤ N - 1 := by rw [hj]; cases f <;> simp <;> omega
  have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set D : ℝ := ((N - 1 : ℕ) : ℝ) with hD
  have D1 : D = N - 1 := W.cast_N1
  have D0 : 0 < D := W.N1_pos
  set pi : ℝ := (j : ℝ) / D with hpi
  have pi0 : 0 < pi := div_pos j0 D0
  set p := W.p with hpW
  have pk : p = (k : ℝ) / D := rfl
  have pipi : pi = if f then 1 - p else p := by
    rw [hpi, pk, hj]
    cases f
    · simp
    · simp only [if_true]
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq D0.ne', hD]
      exact_mod_cast (by omega : N - 1 - k + k = N - 1)
  set sg : ℝ := if f then -1 else 1 with hsg
  set r : ℝ := sg * p / pi with hr'
  have rabs : |r| = (k : ℝ) / j := by
    have : |sg| = 1 := by rw [hsg]; split_ifs <;> simp
    rw [hr', abs_div, abs_mul, this, one_mul, abs_of_pos hp, abs_of_pos pi0, pk, hpi]
    field_simp
  have r1 : |r| ≤ 1 := by
    rw [rabs, div_le_one j0]; exact_mod_cast jk
  -- expansion
  have expand : W.Ex (fun A => ∏ e ∈ E, indG f A e) = pi ^ E.card * ∑ T ∈ E.powerset, r ^ T.card * W.M T := by
    have pt : ∀ A, ∏ e ∈ E, indG f A e = ∑ T ∈ E.powerset, sg ^ T.card * pi ^ (E.card - T.card) * W.Yp A T := by
      intro A
      have e1 : ∀ e, indG f A e = sg * W.Y A e + pi := by
        intro e
        rw [pipi, hsg, indG, Y, ← hpW]
        cases f <;> simp
      simp only [e1]
      rw [prod_add]
      refine sum_congr rfl fun T hT => ?_
      rw [prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset (mem_powerset.1 hT), Yp]
      ring
    simp only [pt]
    rw [W.Ex_sum, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have tle := card_le_card (mem_powerset.1 hT)
    have key : pi ^ E.card * r ^ T.card = sg ^ T.card * pi ^ (E.card - T.card) * p ^ T.card := by
      have e1 : pi ^ E.card = pi ^ (E.card - T.card) * pi ^ T.card := by
        rw [← pow_add, Nat.sub_add_cancel tle]
      have e2 : pi ^ T.card * r ^ T.card = sg ^ T.card * p ^ T.card := by
        rw [← mul_pow, ← mul_pow, hr', mul_div_cancel₀ _ pi0.ne']
      rw [e1, mul_assoc, e2]; ring
    rw [W.Ex_const_mul, W.Ex_Yp, ← hpW]
    linear_combination (-(W.M T)) * key
  set a : ℝ := -((1 / (j : ℝ) - 1 / D)) with ha
  -- the value of each term
  set main : Finset (Sym2 (Fin N)) → ℝ := fun T =>
    if T = ∅ then 1 else if T.card = 2 ∧ (∃ v, ∀ e ∈ T, v ∈ e) then a else 0 with hmain
  have term : ∀ T ∈ E.powerset, |r ^ T.card * W.M T - main T| ≤ (20 + C4') * Eb := by
    intro T hT
    have hTE := mem_powerset.1 hT
    have ndT : ND T := fun e he => hE e (hTE he)
    have Cb : (0 : ℝ) ≤ (20 + C4') * Eb := by positivity
    have big : 20 * Eb ≤ (20 + C4') * Eb := mul_le_mul_of_nonneg_right (by linarith) hEb
    rcases Nat.lt_or_ge T.card 3 with h | h
    swap
    · have m0 : main T = 0 := by
        rw [hmain]
        have ne : T ≠ ∅ := by
          intro c; rw [c, card_empty] at h; omega
        simp only [if_neg ne]
        exact if_neg (fun c => by omega)
      rw [m0, sub_zero, abs_mul, abs_pow]
      have h1 := hM T ndT h ((card_le_card hTE).trans hL)
      rw [mul_zero, add_zero] at h1
      have h2 : |r| ^ T.card ≤ ((k : ℝ) / j) ^ 3 := by
        rw [← rabs]; exact pow_le_pow_of_le_one (abs_nonneg _) r1 h
      refine (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans ?_
      have := mul_le_mul_of_nonneg_left hr hC4
      have e : ((k : ℝ) / j) ^ 3 * (C4' * (1 / (k : ℝ) ^ 2 + Er))
          = C4' * (((k : ℝ) / j) ^ 3 * (1 / (k : ℝ) ^ 2 + Er)) := by ring
      rw [e]
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hEb)
    have cases3 : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    rcases cases3 with c | c | c
    · rw [card_eq_zero] at c
      subst c
      simp only [hmain, if_true, card_empty, pow_zero, one_mul, W.M_empty, sub_self, abs_zero]
      exact Cb
    · obtain ⟨e, rfl⟩ := card_eq_one.1 c
      have : main {e} = 0 := by
        simp only [hmain, if_neg (singleton_ne_empty e), card_singleton]
        exact if_neg (fun c => by omega)
      rw [this, W.one_edge e (ndT e (mem_singleton_self _)), mul_zero, sub_zero, abs_zero]
      exact Cb
    obtain ⟨e1, e2, ne, rfl⟩ := card_eq_two.1 c
    have ne0 : ({e1, e2} : Finset (Sym2 (Fin N))) ≠ ∅ := insert_ne_empty _ _
    have r2 : r ^ 2 = p ^ 2 / pi ^ 2 := by
      have : sg ^ 2 = 1 := by rw [hsg]; split_ifs <;> norm_num
      rw [hr', div_pow, mul_pow, this, one_mul]
    by_cases adj : ∃ v, ∀ e ∈ ({e1, e2} : Finset (Sym2 (Fin N))), v ∈ e
    · have m0 : main {e1, e2} = a := by
        simp only [hmain, if_neg ne0]
        exact if_pos ⟨c, adj⟩
      obtain ⟨v, hv⟩ := adj
      obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.1 (hv e1 (by simp))
      obtain ⟨d, hd⟩ := Sym2.mem_iff_exists.1 (hv e2 (by simp))
      have vb : v ≠ b := fun h => ndT e1 (by simp) (hb ▸ Sym2.mk_isDiag_iff.2 h)
      have vd : v ≠ d := fun h => ndT e2 (by simp) (hd ▸ Sym2.mk_isDiag_iff.2 h)
      have bd : b ≠ d := fun h => ne (by rw [hb, hd, h])
      rw [m0, c, hb, hd, W.M_adj vb vd bd, ← hpW, r2]
      have N2 : (0 : ℝ) < N - 2 := by linarith
      have val : p ^ 2 / pi ^ 2 * -((1 - p) / (p * (N - 2))) = -((D - j) / (j * (N - 2))) := by
        have jD : (j : ℝ) = if f then D - k else k := by
          rw [hj]
          cases f
          · simp
          · simp only [if_true]
            rw [hD, Nat.cast_sub (by omega : k ≤ N - 1)]
        have Dk : (0 : ℝ) < D - k := by
          have : (2 : ℝ) * k ≤ D := by rw [hD]; exact_mod_cast hkN
          linarith
        have p1 : 1 - p = (D - k) / D := by rw [pk]; field_simp
        rw [p1, pk, hpi, jD]
        cases f
        · simp only [Bool.false_eq_true, if_false]; field_simp
        · simp only [if_true]; field_simp; ring
      rw [val]
      have e : -((D - (j : ℝ)) / (j * (N - 2))) - a = -((D - j) / (j * D * (D - 1))) := by
        have D2 : (N : ℝ) - 2 = D - 1 := by rw [D1]; ring
        have D10 : D - 1 ≠ 0 := by rw [← D2]; exact N2.ne'
        rw [ha, D2]; field_simp; ring
      rw [e, abs_neg]
      have jD' : (j : ℝ) ≤ D := by rw [hD]; exact_mod_cast jN
      have D7 : (0 : ℝ) < D - 1 := by rw [D1]; linarith
      rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      have h1 : (D - j) / (j * D * (D - 1)) ≤ 1 / (j * (D - 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have := mul_le_mul_of_nonneg_right (show D - j ≤ D by linarith [j0]) (mul_nonneg j0.le D7.le)
        linarith only [this]
      have h2 : 1 / ((j : ℝ) * (D - 1)) ≤ 2 * (1 / (j * N)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have : (N : ℝ) ≤ 2 * (D - 1) := by rw [D1]; linarith
        have := mul_le_mul_of_nonneg_left this j0.le
        linarith only [this]
      linarith only [h1, h2, hjN, big, hEb]
    · have m0 : main {e1, e2} = 0 := by
        simp only [hmain, if_neg ne0]
        exact if_neg (fun h => adj h.2)
      rw [m0, sub_zero, c]
      induction e1 using Sym2.ind with
      | _ u v =>
        induction e2 using Sym2.ind with
        | _ w t =>
          have uv : u ≠ v := fun h => ndT s(u, v) (by simp) (Sym2.mk_isDiag_iff.2 h)
          have wt : w ≠ t := fun h => ndT s(w, t) (by simp) (Sym2.mk_isDiag_iff.2 h)
          have no : ∀ z, z ∈ s(u, v) → z ∉ s(w, t) := fun z h1 h2 => adj ⟨z, fun e he => by
            rw [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl
            exacts [h1, h2]⟩
          have nu := no u (Sym2.mem_mk_left _ _)
          have nv := no v (Sym2.mem_mk_right _ _)
          rw [Sym2.mem_iff, not_or] at nu nv
          rw [W.M_disj uv nu.1 nu.2 nv.1 nv.2 wt, ← hpW, r2]
          have N2 : (0 : ℝ) < N - 2 := by linarith
          have N3 : (0 : ℝ) < N - 3 := by linarith
          have q0 : 0 ≤ 1 - p := by linarith
          have N23 : (0 : ℝ) < (N - 2) * (N - 3) := mul_pos N2 N3
          rw [abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg (by linarith) (by positivity)))]
          have key : p ^ 2 / pi ^ 2 * (2 * (1 - p) / (p * ((N - 2) * (N - 3))))
              ≤ 16 * (1 / ((j : ℝ) * N)) := by
            have N5 : (5 : ℝ) ≤ N - 3 := by linarith
            have prod : (N : ℝ) * (N - 1) ≤ 8 * ((N - 2) * (N - 3)) := by
              nlinarith only [N8]
            have D2 : p ^ 2 / pi ^ 2 * (2 * (1 - p) / (p * ((N - 2) * (N - 3))))
                = (2 * (1 - p) * p / pi ^ 2) / ((N - 2) * (N - 3)) := by
              field_simp
            have bnd : 2 * (1 - p) * p / pi ^ 2 ≤ 2 * D / j := by
              rw [pipi]
              cases f
              · simp only [Bool.false_eq_true, if_false]
                have jk' : j = k := by simpa using hj
                have pj : p = (j : ℝ) / D := by rw [pk, jk']
                have e : 2 * (1 - p) * p / p ^ 2 = 2 * (1 - p) * (D / j) := by
                  have pn := hp.ne'
                  rw [pj] at pn ⊢
                  field_simp
                rw [e, mul_div_assoc 2 D]
                refine mul_le_mul_of_nonneg_right ?_ (div_nonneg D0.le j0.le)
                linarith
              · simp only [if_true]
                have q1 : (1 : ℝ) / 2 ≤ 1 - p := by linarith
                have e : 2 * (1 - p) * p / (1 - p) ^ 2 = 2 * (p / (1 - p)) := by
                  have : 1 - p ≠ 0 := by linarith
                  field_simp
                rw [e, mul_div_assoc]
                refine mul_le_mul_of_nonneg_left ?_ zero_le_two
                have a1 : p / (1 - p) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                have a2 : (1 : ℝ) ≤ D / j := by
                  rw [le_div_iff₀ j0, one_mul, hD]; exact_mod_cast jN
                exact a1.trans a2
            rw [D2, div_le_iff₀ N23]
            refine bnd.trans ?_
            have e : 16 * (1 / ((j : ℝ) * N)) * ((N - 2) * (N - 3)) = 16 * ((N - 2) * (N - 3)) / N / j := by
              field_simp
            rw [e]
            refine div_le_div_of_nonneg_right ?_ j0.le
            rw [le_div_iff₀ (by linarith), D1]
            nlinarith only [prod]
          linarith only [key, hjN, big, hEb]
  -- the main terms
  have summain : ∑ T ∈ E.powerset, main T = 1 + iotaE E * a := by
    have e : ∀ T, main T = (if T = ∅ then 1 else 0)
        + (if T.card = 2 ∧ (∃ v, ∀ e ∈ T, v ∈ e) then a else 0) := by
      intro T
      rw [hmain]
      by_cases c : T = ∅
      · simp [c]
      · simp [c]
    simp only [e]
    rw [sum_add_distrib, sum_ite_eq' E.powerset ∅, if_pos (empty_mem_powerset E), ← sum_filter, sum_const,
      nsmul_eq_mul]
    congr 3
    unfold iotaE
    congr 1
    ext T
    simp only [mem_filter, mem_powerset, mem_powersetCard, and_assoc]
  have diff : |∑ T ∈ E.powerset, r ^ T.card * W.M T - (1 + iotaE E * a)| ≤ 2 ^ Lm * (20 + C4') * Eb := by
    rw [← summain, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ term).trans ?_)
    rw [card_powerset, nsmul_eq_mul]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hL) (by positivity)
  have e : (1 : ℝ) - iotaE E * (1 / (j : ℝ) - 1 / D) = 1 + iotaE E * a := by rw [ha]; ring
  rw [expand, e, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg pi0.le _)]
  exact mul_le_mul_of_nonneg_left diff (pow_nonneg pi0.le _)

end Law

end

end BoundedDegree.Local
