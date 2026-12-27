module

public import Intercalates.Cov.Square

@[expose] public section

/-!
# The fourth moment of a sum of configurations of `c ≤ 2` edges
(lemma 11 (c))
-/

namespace Intercalates.Fourth

open Finset Equiv
open Intercalates Intercalates.Cov

variable {n : ℕ}

/-- The two vertices of an edge. -/
def vs (e : Fin n × Fin n) : Finset (Fin n ⊕ Fin n) := {Sum.inl e.1, Sum.inr e.2}

/-- The vertices of a list of edges. -/
def vl (l : List (Fin n × Fin n)) : Finset (Fin n ⊕ Fin n) := l.toFinset.biUnion vs

theorem vl_append (a b : List (Fin n × Fin n)) : vl (a ++ b) = vl a ∪ vl b := by
  unfold vl; rw [List.toFinset_append, union_biUnion]

theorem mem_vl {l : List (Fin n × Fin n)} {e : Fin n × Fin n} (he : e ∈ l) : vs e ⊆ vl l :=
  subset_biUnion_of_mem vs (List.mem_toFinset.2 he)

theorem vl_card_le (l : List (Fin n × Fin n)) : (vl l).card ≤ 2 * l.length := by
  unfold vl
  refine (card_biUnion_le_card_mul _ _ 2 fun e _ => (card_le_two : (vs e).card ≤ 2)).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (List.toFinset_card_le l)

theorem apart_iff {e f : Fin n × Fin n} : Apart e f ↔ Disjoint (vs e) (vs f) := by
  unfold Apart vs
  simp [disjoint_insert_left, eq_comm]

theorem apart_symm {e f : Fin n × Fin n} (h : Apart e f) : Apart f e := ⟨h.1.symm, h.2.symm⟩

theorem nodup_of_apart {X : List (Fin n × Fin n)} (h : X.Pairwise Apart) : X.Nodup :=
  h.imp fun q r => q.1 (by rw [r])

/-- An edge of a configuration which is far from all the other ones is isolated. -/
theorem isolated_of_far {X O L : List (Fin n × Fin n)} (hX : X.Pairwise Apart) {e : Fin n × Fin n} (he : e ∈ X)
    (far : Disjoint (vs e) (vl O)) (perm : L.Perm (X ++ O)) :
    (∀ f ∈ L.toFinset, f ≠ e → Apart e f) ∧ L.count e = 1 := by
  have eO : e ∉ O := by
    intro c
    have : Sum.inl e.1 ∈ vs e := mem_insert_self _ _
    exact disjoint_left.1 far this (mem_vl c this)
  refine ⟨fun f hf ne => ?_, ?_⟩
  · have f' : f ∈ X ++ O := perm.mem_iff.1 (List.mem_toFinset.1 hf)
    rcases List.mem_append.1 f' with f' | f'
    · have : Std.Symm (Apart : Fin n × Fin n → Fin n × Fin n → Prop) := ⟨fun _ _ h => apart_symm h⟩
      exact hX.forall he f' ne.symm
    · exact apart_iff.2 (far.mono_right (mem_vl f'))
  · rw [perm.count_eq, List.count_append, List.count_eq_one_of_mem (nodup_of_apart hX) he,
      List.count_eq_zero_of_not_mem eO]

/-- Three far configurations and a fourth one: some edge is isolated. -/
theorem exists_far {X Y Z W : List (Fin n × Fin n)} {c : ℕ} (c0 : 0 < c) (lX : X.length = c) (lY : Y.length = c)
    (lZ : Z.length = c) (lW : W.length = c) (mX : X.Pairwise Apart) (mY : Y.Pairwise Apart)
    (mZ : Z.Pairwise Apart) (XY : Disjoint (vl X) (vl Y)) (XZ : Disjoint (vl X) (vl Z))
    (YZ : Disjoint (vl Y) (vl Z)) : ∃ e ∈ X ++ Y ++ Z, Disjoint (vs e) (vl W) := by
  by_contra no
  push Not at no
  set T := X ++ Y ++ Z with hT
  have pw : T.Pairwise fun a b => Disjoint (vs a) (vs b) := by
    have conv : ∀ {l : List (Fin n × Fin n)}, l.Pairwise Apart → l.Pairwise fun a b => Disjoint (vs a) (vs b) :=
      fun h => h.imp fun q => apart_iff.1 q
    rw [hT, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨conv mX, conv mY, fun a ha b hb => XY.mono (mem_vl ha) (mem_vl hb)⟩, conv mZ, fun a ha b hb => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact XZ.mono (mem_vl ha) (mem_vl hb)
    · exact YZ.mono (mem_vl ha) (mem_vl hb)
  have nd : T.Nodup := pw.imp fun {a b} h q => by
    subst q
    have : Sum.inl a.1 ∈ vs a := mem_insert_self _ _
    exact disjoint_left.1 h this this
  have len : T.toFinset.card = 3 * c := by
    rw [List.toFinset_card_of_nodup nd, hT]; simp only [List.length_append, lX, lY, lZ]; ring
  have sub : T.toFinset.biUnion (fun a => vs a ∩ vl W) ⊆ vl W := by
    intro v hv
    obtain ⟨a, _, q⟩ := mem_biUnion.1 hv
    exact (mem_inter.1 q).2
  have dj : (↑T.toFinset : Set (Fin n × Fin n)).PairwiseDisjoint fun a => vs a ∩ vl W := by
    intro a ha b hb ne
    have sym : Std.Symm fun a b : Fin n × Fin n => Disjoint (vs a) (vs b) := ⟨fun _ _ h => h.symm⟩
    have d := pw.forall (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) ne
    exact d.mono inter_subset_left inter_subset_left
  have this : T.toFinset.card ≤ (vl W).card := by
    have le := card_le_card sub
    rw [card_biUnion dj] at le
    refine le_trans ?_ le
    have one : ∀ a ∈ T.toFinset, 1 ≤ (vs a ∩ vl W).card := by
      intro a ha
      obtain ⟨v, v1, v2⟩ := not_disjoint_iff.1 (no a (List.mem_toFinset.1 ha))
      exact card_pos.2 ⟨v, mem_inter.2 ⟨v1, v2⟩⟩
    refine le_trans ?_ (sum_le_sum one)
    rw [sum_const, smul_eq_mul, mul_one]
  have w := vl_card_le W
  rw [lW] at w
  omega

/-- The weight according to the number of fresh configurations. -/
noncomputable def gw (n : ℕ) (R : ℝ) (d : ℕ) : ℝ := if d ≤ 2 then 1 else if d = 3 then 1 / n else R / (n : ℝ) ^ 2

theorem gw_nonneg {R : ℝ} (R0 : 0 ≤ R) (d : ℕ) : 0 ≤ gw n R d := by
  unfold gw; split_ifs <;> positivity

/-- `1` if `a` is far from the configurations already chosen. -/
def fr (P a : List (Fin n × Fin n)) : ℕ := if Disjoint (vl a) (vl P) then 1 else 0

/-- One configuration more. -/
theorem step {ι : Type*} (S : Finset ι) (ed : ι → List (Fin n × Fin n)) (c : ℕ) (n0 : (0 : ℝ) < n) {K : ℝ}
    (len : ∀ a ∈ S, (ed a).length = c ∧ (ed a).Pairwise Apart) (card : (S.card : ℝ) ≤ (n : ℝ) ^ (c + 1))
    (P : List (Fin n × Fin n))
    (meet : (∑ a ∈ S.filter (fun a => ¬Disjoint (vl (ed a)) (vl P)),
      (1 / (n : ℝ)) ^ ((ed a).toFinset \ P.toFinset).card) ≤ K)
    (G : ℕ → ℝ) (G0 : ∀ d, 0 ≤ G d) (d : ℕ) :
    ∑ a ∈ S, G (d + fr P (ed a)) * (1 / (n : ℝ)) ^ (P ++ ed a).toFinset.card ≤
      ((n : ℝ) * G (d + 1) + K * G d) * (1 / (n : ℝ)) ^ P.toFinset.card := by
  set x := 1 / (n : ℝ) with hx
  have x0 : 0 ≤ x := div_nonneg zero_le_one n0.le
  have split : ∀ a, x ^ (P ++ ed a).toFinset.card = x ^ ((ed a).toFinset \ P.toFinset).card * x ^ P.toFinset.card := by
    intro a
    rw [← pow_add, card_sdiff_add_card, List.toFinset_append, union_comm]
  have le : ∑ a ∈ S, G (d + fr P (ed a)) * x ^ ((ed a).toFinset \ P.toFinset).card ≤ (n : ℝ) * G (d + 1) + K * G d := by
    rw [← sum_filter_add_sum_filter_not S (fun a => Disjoint (vl (ed a)) (vl P))]
    refine add_le_add ?_ ?_
    · have each : ∀ a ∈ S.filter (fun a => Disjoint (vl (ed a)) (vl P)),
          G (d + fr P (ed a)) * x ^ ((ed a).toFinset \ P.toFinset).card = G (d + 1) * x ^ c := by
        intro a ha
        obtain ⟨m, dj⟩ := mem_filter.1 ha
        have e : (ed a).toFinset \ P.toFinset = (ed a).toFinset := by
          refine sdiff_eq_self_of_disjoint (disjoint_left.2 fun e h1 h2 => ?_)
          have v : Sum.inl e.1 ∈ vs e := mem_insert_self _ _
          exact disjoint_left.1 dj (mem_vl (List.mem_toFinset.1 h1) v) (mem_vl (List.mem_toFinset.1 h2) v)
        rw [fr, if_pos dj, e, List.toFinset_card_of_nodup (nodup_of_apart (len a m).2), (len a m).1]
      rw [sum_congr rfl each, sum_const, nsmul_eq_mul]
      have h1 : ((S.filter fun a => Disjoint (vl (ed a)) (vl P)).card : ℝ) ≤ (n : ℝ) ^ (c + 1) :=
        le_trans (by exact_mod_cast card_filter_le _ _) card
      refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg (G0 _) (pow_nonneg x0 _))).trans (le_of_eq ?_)
      have e : (n : ℝ) ^ c * x ^ c = 1 := by
        rw [← mul_pow, hx, mul_one_div_cancel n0.ne', one_pow]
      rw [pow_succ]
      linear_combination ((n : ℝ) * G (d + 1)) * e
    · have each : ∀ a ∈ S.filter (fun a => ¬Disjoint (vl (ed a)) (vl P)),
          G (d + fr P (ed a)) * x ^ ((ed a).toFinset \ P.toFinset).card =
            G d * x ^ ((ed a).toFinset \ P.toFinset).card := by
        intro a ha
        rw [fr, if_neg (mem_filter.1 ha).2, add_zero]
      rw [sum_congr rfl each, ← mul_sum, mul_comm K]
      exact mul_le_mul_of_nonneg_left meet (G0 _)
  simp only [split, ← mul_assoc]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right le (pow_nonneg x0 _)

/-- The bound for four configurations. -/
theorem abs_ex_four {h : List (Perm (Fin n))} {j Cm R : ℝ} (Cm0 : 0 ≤ Cm) (R0 : 0 ≤ R) (lem : Lists h j Cm R)
    (n0 : (0 : ℝ) < n) {a1 a2 a3 a4 : List (Fin n × Fin n)} {c : ℕ} (c0 : 0 < c) (c2 : c ≤ 2)
    (H : ∀ a ∈ [a1, a2, a3, a4], a.length = c ∧ a.Pairwise Apart ∧ ∀ e ∈ a, e ∈ edges (hostG h)) :
    |ex (hostG h) (fun σ => ((a1 ++ a2 ++ a3 ++ a4).map fun e => me j e σ).prod)| ≤
      Cm * (gw n R (1 + fr a1 a2 + fr (a1 ++ a2) a3 + fr (a1 ++ a2 ++ a3) a4) *
        (1 / (n : ℝ)) ^ (a1 ++ a2 ++ a3 ++ a4).toFinset.card) := by
  obtain ⟨l1, m1, e1⟩ := H a1 (by simp)
  obtain ⟨l2, m2, e2⟩ := H a2 (by simp)
  obtain ⟨l3, m3, e3⟩ := H a3 (by simp)
  obtain ⟨l4, m4, e4⟩ := H a4 (by simp)
  set L := a1 ++ a2 ++ a3 ++ a4 with hL
  have mem : ∀ e ∈ L, e ∈ edges (hostG h) := by
    intro e he
    simp only [hL, List.mem_append] at he
    rcases he with ((he | he) | he) | he
    exacts [e1 e he, e2 e he, e3 e he, e4 e he]
  have len : L.length ≤ 8 := by
    simp only [hL, List.length_append, l1, l2, l3, l4]; omega
  have use := lem L mem len
  set k := L.toFinset.card with hk
  have pw : ∀ m : ℕ, Cm / (n : ℝ) ^ (k + m) = Cm * (1 / (n : ℝ) ^ m * (1 / (n : ℝ)) ^ k) := by
    intro m; rw [pow_add, div_pow, one_pow]; field_simp
  set d := 1 + fr a1 a2 + fr (a1 ++ a2) a3 + fr (a1 ++ a2 ++ a3) a4 with hd
  have f1 : ∀ P a : List (Fin n × Fin n), fr P a ≤ 1 := fun P a => by unfold fr; split_ifs <;> omega
  by_cases d2 : d ≤ 2
  · have r := (use ∅ ⟨empty_subset _, by simp⟩ (by simp)).1
    rw [gw, if_pos d2]
    have := pw 0
    rw [add_zero, pow_zero, div_one] at this
    rwa [this] at r
  have of : ∀ P a : List (Fin n × Fin n), fr P a = 1 → Disjoint (vl P) (vl a) := by
    intro P a q
    unfold fr at q
    split_ifs at q with z
    exact z.symm
  have d12 : ∀ a b c' : List (Fin n × Fin n), Disjoint (vl (a ++ b)) (vl c') →
      Disjoint (vl a) (vl c') ∧ Disjoint (vl b) (vl c') := by
    intro a b c' q
    rw [vl_append, disjoint_union_left] at q
    exact q
  by_cases d3 : d = 3
  · rw [gw, if_neg d2, if_pos d3]
    -- three far configurations, and the fourth one
    have go : ∀ X Y Z W : List (Fin n × Fin n), X.length = c → Y.length = c → Z.length = c → W.length = c →
        X.Pairwise Apart → Y.Pairwise Apart → Z.Pairwise Apart → Disjoint (vl X) (vl Y) → Disjoint (vl X) (vl Z) →
        Disjoint (vl Y) (vl Z) → L.Perm (X ++ Y ++ Z ++ W) →
        |ex (hostG h) (fun σ => (L.map fun e => me j e σ).prod)| ≤ Cm * (1 / (n : ℝ) * (1 / (n : ℝ)) ^ k) := by
      intro X Y Z W lX lY lZ lW mX mY mZ XY XZ YZ perm
      obtain ⟨e, he, far⟩ := exists_far c0 lX lY lZ lW mX mY mZ XY XZ YZ
      have iso : (∀ f ∈ L.toFinset, f ≠ e → Apart e f) ∧ L.count e = 1 := by
        have mk : ∀ (A B C : List (Fin n × Fin n)), A.Pairwise Apart → e ∈ A → Disjoint (vl A) (vl B) →
            Disjoint (vl A) (vl C) → L.Perm (A ++ (B ++ C ++ W)) →
            (∀ f ∈ L.toFinset, f ≠ e → Apart e f) ∧ L.count e = 1 := by
          intro A B C mA eA AB AC p
          refine isolated_of_far mA eA ?_ p
          rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨AB.mono_left (mem_vl eA), AC.mono_left (mem_vl eA)⟩, far⟩
        rcases List.mem_append.1 he with he | he
        rcases List.mem_append.1 he with he | he
        · exact mk X Y Z mX he XY XZ (by simpa only [List.append_assoc] using perm)
        · refine mk Y X Z mY he XY.symm YZ (perm.trans ?_)
          have q : (X ++ Y).Perm (Y ++ X) := List.perm_append_comm
          simpa only [List.append_assoc] using (q.append_right (Z ++ W))
        · refine mk Z X Y mZ he XZ.symm YZ.symm (perm.trans ?_)
          have q : (X ++ Y ++ Z).Perm (Z ++ (X ++ Y)) := List.perm_append_comm
          simpa only [List.append_assoc] using (q.append_right W)
      have eL : e ∈ L.toFinset := List.mem_toFinset.2 (List.count_pos_iff.1 (by omega))
      have r := (use {e} ⟨singleton_subset_iff.2 eL, fun i hi f hf ne => by
        rw [mem_singleton] at hi; subst hi; exact iso.1 f hf ne⟩ (fun x hx => by
        rw [mem_singleton] at hx; rw [hx]; exact iso.2)).2.1 (singleton_nonempty _)
      have q := pw 1
      rw [pow_one] at q
      rwa [q] at r
    have h2 := f1 a1 a2
    have h3 := f1 (a1 ++ a2) a3
    have h4 := f1 (a1 ++ a2 ++ a3) a4
    rcases Nat.eq_zero_or_pos (fr a1 a2) with z2 | z2
    · have q3 := of _ _ (show fr (a1 ++ a2) a3 = 1 by omega)
      have q4 := of _ _ (show fr (a1 ++ a2 ++ a3) a4 = 1 by omega)
      have r3 := (d12 _ _ _ q3).1
      have r4 := d12 _ _ _ q4
      have r5 := (d12 _ _ _ r4.1).1
      refine go a1 a3 a4 a2 l1 l3 l4 l2 m1 m3 m4 r3 r5 r4.2 ?_
      have q : (a2 ++ (a3 ++ a4)).Perm (a3 ++ a4 ++ a2) := List.perm_append_comm
      rw [hL]; simpa only [List.append_assoc] using (q.append_left a1)
    have q2 := of _ _ (show fr a1 a2 = 1 by omega)
    rcases Nat.eq_zero_or_pos (fr (a1 ++ a2) a3) with z3 | z3
    · have q4 := of _ _ (show fr (a1 ++ a2 ++ a3) a4 = 1 by omega)
      have r4 := d12 _ _ _ (d12 _ _ _ q4).1
      refine go a1 a2 a4 a3 l1 l2 l4 l3 m1 m2 m4 q2 r4.1 r4.2 ?_
      have q : (a3 ++ a4).Perm (a4 ++ a3) := List.perm_append_comm
      rw [hL]; simpa only [List.append_assoc] using (q.append_left (a1 ++ a2))
    have q3 := of _ _ (show fr (a1 ++ a2) a3 = 1 by omega)
    have r3 := d12 _ _ _ q3
    exact go a1 a2 a3 a4 l1 l2 l3 l4 m1 m2 m3 q2 r3.1 r3.2 (List.Perm.refl _)
  -- four far configurations
  have h2 := f1 a1 a2
  have h3 := f1 (a1 ++ a2) a3
  have h4 := f1 (a1 ++ a2 ++ a3) a4
  have q2 := of _ _ (show fr a1 a2 = 1 by omega)
  have q3 := d12 _ _ _ (of _ _ (show fr (a1 ++ a2) a3 = 1 by omega))
  have q4 := of _ _ (show fr (a1 ++ a2 ++ a3) a4 = 1 by omega)
  have q4' := d12 _ _ _ (d12 _ _ _ q4).1
  have far : Disjoint (vl a1) (vl (a2 ++ a3 ++ a4)) := by
    rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨q2, q3.1⟩, q4'.1⟩
  have iso : ∀ e ∈ a1, (∀ f ∈ L.toFinset, f ≠ e → Apart e f) ∧ L.count e = 1 := fun e he =>
    isolated_of_far m1 he (far.mono_left (mem_vl he)) (by rw [hL]; simp [List.append_assoc])
  have iso' : ∀ (X O : List (Fin n × Fin n)), X.Pairwise Apart → Disjoint (vl X) (vl O) → L.Perm (X ++ O) →
      ∀ e ∈ X, (∀ f ∈ L.toFinset, f ≠ e → Apart e f) ∧ L.count e = 1 := fun X O mX dj p e he =>
    isolated_of_far mX he (dj.mono_left (mem_vl he)) p
  have i2 := iso' a2 (a1 ++ a3 ++ a4) m2 (by
    rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]; exact ⟨⟨q2.symm, q3.2⟩, q4'.2⟩) (by
    have q : (a1 ++ a2).Perm (a2 ++ a1) := List.perm_append_comm
    rw [hL]; simpa only [List.append_assoc] using (q.append_right (a3 ++ a4)))
  set I := a1.toFinset ∪ a2.toFinset with hI
  have Iiso : ∀ e ∈ I, (∀ f ∈ L.toFinset, f ≠ e → Apart e f) ∧ L.count e = 1 := by
    intro e he
    rcases mem_union.1 he with he | he
    · exact iso e (List.mem_toFinset.1 he)
    · exact i2 e (List.mem_toFinset.1 he)
  -- at least three isolated edges: two of `a1`, `a2` when `c = 2`, and one of `a3` when `c = 1`
  have i3 : ∀ e ∈ a3, (∀ f ∈ L.toFinset, f ≠ e → Apart e f) ∧ L.count e = 1 := by
    refine iso' a3 (a1 ++ a2 ++ a4) m3 ?_ (by
      have q : (a3 ++ a4).Perm (a4 ++ a3) := List.perm_append_comm
      have q' : (a1 ++ a2 ++ a3).Perm (a3 ++ (a1 ++ a2)) := List.perm_append_comm
      rw [hL]; simpa only [List.append_assoc] using (q'.append_right a4))
    rw [vl_append, vl_append, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨q3.1.symm, q3.2.symm⟩, (d12 _ _ _ q4).2⟩
  set J := I ∪ a3.toFinset with hJ
  have Jiso : ∀ e ∈ J, (∀ f ∈ L.toFinset, f ≠ e → Apart e f) ∧ L.count e = 1 := by
    intro e he
    rcases mem_union.1 he with he | he
    · exact Iiso e he
    · exact i3 e (List.mem_toFinset.1 he)
  have card : 3 ≤ J.card := by
    have c12 : Disjoint a1.toFinset a2.toFinset := disjoint_left.2 fun e x y => by
      have v : Sum.inl e.1 ∈ vs e := mem_insert_self _ _
      exact disjoint_left.1 q2 (mem_vl (List.mem_toFinset.1 x) v) (mem_vl (List.mem_toFinset.1 y) v)
    have c3 : Disjoint I a3.toFinset := disjoint_left.2 fun e x y => by
      have v : Sum.inl e.1 ∈ vs e := mem_insert_self _ _
      rcases mem_union.1 x with x | x
      · exact disjoint_left.1 q3.1 (mem_vl (List.mem_toFinset.1 x) v) (mem_vl (List.mem_toFinset.1 y) v)
      · exact disjoint_left.1 q3.2 (mem_vl (List.mem_toFinset.1 x) v) (mem_vl (List.mem_toFinset.1 y) v)
    rw [hJ, card_union_of_disjoint c3, hI, card_union_of_disjoint c12,
      List.toFinset_card_of_nodup (nodup_of_apart m1), List.toFinset_card_of_nodup (nodup_of_apart m2),
      List.toFinset_card_of_nodup (nodup_of_apart m3), l1, l2, l3]
    omega
  have JL : J ⊆ L.toFinset := fun e he => List.mem_toFinset.2 (List.count_pos_iff.1 (by have := (Jiso e he).2; omega))
  have r := (use J ⟨JL, fun i hi f hf ne => (Jiso i hi).1 f hf ne⟩ (fun x hx => (Jiso x hx).2)).2.2 card
  rw [gw, if_neg d2, if_neg d3]
  refine r.trans (le_of_eq ?_)
  rw [pow_add, div_pow, one_pow]; field_simp

set_option maxHeartbeats 800000 in
/-- **The fourth moment.** -/
theorem ex_sum_four {ι : Type*} (S : Finset ι) (ed : ι → List (Fin n × Fin n)) (w : ι → ℝ) (c : ℕ) (c0 : 0 < c)
    (c2 : c ≤ 2) {h : List (Perm (Fin n))} {j Cm R : ℝ} (Cm0 : 0 ≤ Cm) (R1 : 1 ≤ R) (lem : Lists h j Cm R)
    (n0 : (0 : ℝ) < n) (w1 : ∀ a ∈ S, |w a| ≤ 1)
    (H : ∀ a ∈ S, (ed a).length = c ∧ (ed a).Pairwise Apart ∧ ∀ e ∈ ed a, e ∈ edges (hostG h))
    (card : (S.card : ℝ) ≤ (n : ℝ) ^ (c + 1)) {K : ℝ} (K0 : 0 ≤ K)
    (meet : ∀ P : List (Fin n × Fin n), P.length ≤ 6 → (∑ a ∈ S.filter (fun a => ¬Disjoint (vl (ed a)) (vl P)),
      (1 / (n : ℝ)) ^ ((ed a).toFinset \ P.toFinset).card) ≤ K) :
    ex (hostG h) (fun σ => (∑ a ∈ S, w a * ((ed a).map fun e => me j e σ).prod) ^ 4) ≤
      Cm * (K + 1) ^ 4 * ((n : ℝ) ^ 2 * R) := by
  have R0 : 0 ≤ R := by linarith
  set x := 1 / (n : ℝ) with hx
  have x0 : 0 ≤ x := div_nonneg zero_le_one n0.le
  have len : ∀ a ∈ S, (ed a).length = c ∧ (ed a).Pairwise Apart := fun a ha => ⟨(H a ha).1, (H a ha).2.1⟩
  -- expansion
  have expand : ex (hostG h) (fun σ => (∑ a ∈ S, w a * ((ed a).map fun e => me j e σ).prod) ^ 4) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c' ∈ S, ∑ d ∈ S, w a * w b * w c' * w d *
        ex (hostG h) (fun σ => ((ed a ++ ed b ++ ed c' ++ ed d).map fun e => me j e σ).prod) := by
    have e : (fun σ => (∑ a ∈ S, w a * ((ed a).map fun e => me j e σ).prod) ^ 4) =
        fun σ => ∑ a ∈ S, ∑ b ∈ S, ∑ c' ∈ S, ∑ d ∈ S, w a * w b * w c' * w d *
          ((ed a ++ ed b ++ ed c' ++ ed d).map fun e => me j e σ).prod := by
      funext σ
      set u : ι → ℝ := fun a => w a * ((ed a).map fun e => me j e σ).prod with hu
      have e4 : (∑ a ∈ S, u a) ^ 4 = ∑ a ∈ S, ∑ b ∈ S, ∑ c' ∈ S, ∑ d ∈ S, u a * u b * u c' * u d := by
        simp only [← mul_sum, ← sum_mul]; ring
      rw [e4]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c' _ => sum_congr rfl fun d _ => ?_
      simp only [hu, List.map_append, List.prod_append]; ring
    rw [e, ex_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [ex_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [ex_sum]
    refine sum_congr rfl fun c' _ => ?_
    rw [ex_sum]
    exact sum_congr rfl fun d _ => ex_const_mul _ _
  -- each term
  have term : ∀ a ∈ S, ∀ b ∈ S, ∀ c' ∈ S, ∀ d ∈ S, w a * w b * w c' * w d *
      ex (hostG h) (fun σ => ((ed a ++ ed b ++ ed c' ++ ed d).map fun e => me j e σ).prod) ≤
      Cm * (gw n R (1 + fr (ed a) (ed b) + fr (ed a ++ ed b) (ed c') + fr (ed a ++ ed b ++ ed c') (ed d)) *
        x ^ (ed a ++ ed b ++ ed c' ++ ed d).toFinset.card) := by
    intro a ha b hb c' hc d hd
    have r := abs_ex_four (h := h) Cm0 R0 lem n0 (a1 := ed a) (a2 := ed b) (a3 := ed c') (a4 := ed d) c0 c2 (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [H a ha, H b hb, H c' hc, H d hd])
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) r
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (w1 a ha) (abs_nonneg _) (w1 b hb)) (abs_nonneg _) (w1 c' hc))
      (abs_nonneg _) (w1 d hd)
  rw [expand]
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c' hc => sum_le_sum fun d hd =>
    term a ha b hb c' hc d hd).trans ?_
  simp only [← mul_sum]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ Cm0
  -- four summations, the last one first
  set T : (ℕ → ℝ) → ℕ → ℝ := fun G d => (n : ℝ) * G (d + 1) + K * G d with hT
  have T0 : ∀ G : ℕ → ℝ, (∀ d, 0 ≤ G d) → ∀ d, 0 ≤ T G d := fun G G0 d =>
    add_nonneg (mul_nonneg n0.le (G0 _)) (mul_nonneg K0 (G0 _))
  have G0 := gw_nonneg (n := n) R0
  have one : ∀ (P : List (Fin n × Fin n)), P.length ≤ 6 → ∀ G : ℕ → ℝ, (∀ d, 0 ≤ G d) → ∀ d,
      ∑ a ∈ S, G (d + fr P (ed a)) * x ^ (P ++ ed a).toFinset.card ≤ T G d * x ^ P.toFinset.card :=
    fun P hP G G0 d => step S ed c n0 len card P (meet P hP) G G0 d
  have lc : ∀ a ∈ S, (ed a).length ≤ 2 := fun a ha => by rw [(H a ha).1]; exact c2
  have s4 : ∀ a ∈ S, ∀ b ∈ S, ∀ c' ∈ S,
      ∑ d ∈ S, gw n R (1 + fr (ed a) (ed b) + fr (ed a ++ ed b) (ed c') + fr (ed a ++ ed b ++ ed c') (ed d)) *
        x ^ (ed a ++ ed b ++ ed c' ++ ed d).toFinset.card ≤
      T (gw n R) (1 + fr (ed a) (ed b) + fr (ed a ++ ed b) (ed c')) *
        x ^ (ed a ++ ed b ++ ed c').toFinset.card := by
    intro a ha b hb c' hc
    exact one _ (by
      simp only [List.length_append]; have := lc a ha; have := lc b hb; have := lc c' hc; omega) _ G0 _
  have s3 : ∀ a ∈ S, ∀ b ∈ S,
      ∑ c' ∈ S, T (gw n R) (1 + fr (ed a) (ed b) + fr (ed a ++ ed b) (ed c')) *
        x ^ (ed a ++ ed b ++ ed c').toFinset.card ≤
      T (T (gw n R)) (1 + fr (ed a) (ed b)) * x ^ (ed a ++ ed b).toFinset.card := by
    intro a ha b hb
    exact one _ (by simp only [List.length_append]; have := lc a ha; have := lc b hb; omega) _ (T0 _ G0) _
  have s2 : ∀ a ∈ S, ∑ b ∈ S, T (T (gw n R)) (1 + fr (ed a) (ed b)) * x ^ (ed a ++ ed b).toFinset.card ≤
      T (T (T (gw n R))) 1 * x ^ (ed a).toFinset.card := by
    intro a ha
    exact one _ (by have := lc a ha; omega) _ (T0 _ (T0 _ G0)) _
  have s1 : ∑ a ∈ S, T (T (T (gw n R))) 1 * x ^ (ed a).toFinset.card ≤ T (T (T (T (gw n R)))) 0 := by
    have r := one [] (by simp) _ (T0 _ (T0 _ (T0 _ G0))) 0
    have f : ∀ a : ι, fr [] (ed a) = 1 := fun a => by simp [fr, vl]
    simpa only [f, zero_add, List.nil_append, List.toFinset_nil, card_empty, pow_zero, mul_one] using r
  refine (sum_le_sum fun a ha => (sum_le_sum fun b hb => (sum_le_sum fun c' hc => s4 a ha b hb c' hc).trans
    (s3 a ha b hb)).trans (s2 a ha)).trans (s1.trans ?_)
  have g0' : gw n R 0 = 1 := by simp [gw]
  have g1 : gw n R 1 = 1 := by simp [gw]
  have g2 : gw n R 2 = 1 := by simp [gw]
  have g3 : gw n R 3 = 1 / n := by simp [gw]
  have g4 : gw n R 4 = R / (n : ℝ) ^ 2 := by simp [gw]
  have val : T (T (T (T (gw n R)))) 0 = (n : ℝ) ^ 4 * (R / (n : ℝ) ^ 2) + 4 * K * (n : ℝ) ^ 3 * (1 / n) +
      6 * K ^ 2 * (n : ℝ) ^ 2 + 4 * K ^ 3 * n + K ^ 4 := by
    simp only [hT, Nat.zero_add, Nat.reduceAdd, g0', g1, g2, g3, g4]
    ring
  rw [val]
  have n1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast n0
    exact_mod_cast this
  have a1 : (n : ℝ) ^ 4 * (R / (n : ℝ) ^ 2) = (n : ℝ) ^ 2 * R := by field_simp
  have a2 : 4 * K * (n : ℝ) ^ 3 * (1 / n) = 4 * K * (n : ℝ) ^ 2 := by field_simp
  rw [a1, a2]
  set N := (n : ℝ) ^ 2 * R with hN
  have nn : (n : ℝ) ^ 2 ≤ N := le_mul_of_one_le_right (sq_nonneg _) R1
  have nl : (n : ℝ) ≤ N := (le_self_pow₀ n1 (by norm_num : (2 : ℕ) ≠ 0)).trans nn
  have l1 : (1 : ℝ) ≤ N := n1.trans nl
  have t2 := mul_le_mul_of_nonneg_left nn (show 0 ≤ 4 * K by linarith)
  have t3 := mul_le_mul_of_nonneg_left nn (show 0 ≤ 6 * K ^ 2 by positivity)
  have t4 := mul_le_mul_of_nonneg_left nl (show 0 ≤ 4 * K ^ 3 by positivity)
  have t5 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ K ^ 4 by positivity)
  have e : (K + 1) ^ 4 * N = N + 4 * K * N + 6 * K ^ 2 * N + 4 * K ^ 3 * N + K ^ 4 * N := by ring
  rw [e]
  linarith only [t2, t3, t4, t5]

end Intercalates.Fourth
