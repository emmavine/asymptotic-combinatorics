module

public import Intercalates.Process

@[expose] public section

/-!
# Transposition, the stopped Azuma inequality, and the codegrees of the columns

`tr h` is the history in which columns and symbols are exchanged. The law of the process is invariant, so that the
codegrees of the symbols need no separate proof.
-/

namespace Intercalates.Regular

open Finset Equiv Filter
open Schedules (Kern pathSum azumaBound pathSum_append)

variable {n : ℕ}

/-! ## Transposition -/

/-- Columns and symbols exchanged. -/
def tr (h : List (Perm (Fin n))) : List (Perm (Fin n)) := h.map Equiv.symm

theorem tr_append (h l : List (Perm (Fin n))) : tr (h ++ l) = tr h ++ tr l := List.map_append

theorem tr_take (h : List (Perm (Fin n))) (t : ℕ) : tr (h.take t) = (tr h).take t := List.map_take

theorem tr_length (h : List (Perm (Fin n))) : (tr h).length = h.length := List.length_map _

theorem hostG_tr (h : List (Perm (Fin n))) (c s : Fin n) : hostG (tr h) s c ↔ hostG h c s := by
  unfold hostG tr
  constructor
  · intro H σ hσ e
    exact H σ.symm (List.mem_map_of_mem hσ) (by rw [← e, symm_apply_apply])
  · intro H τ hτ e
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hτ
    exact H σ hσ (by rw [← e, apply_symm_apply])

theorem fS_eq (h : List (Perm (Fin n))) (s : Fin n) : fS (hostG h) s = fC (hostG (tr h)) s := by
  ext c; rw [mem_fS, mem_fC, hostG_tr]

theorem symm_mem_next {h : List (Perm (Fin n))} {a : Perm (Fin n)} : a.symm ∈ nextSet (tr h) ↔ a ∈ nextSet h := by
  unfold nextSet
  rw [mem_matchings, mem_matchings]
  constructor
  · intro H c
    have := H (a c)
    rwa [symm_apply_apply, hostG_tr] at this
  · intro H s
    rw [hostG_tr]
    have := H (a.symm s)
    rwa [apply_symm_apply] at this

theorem card_next_tr (h : List (Perm (Fin n))) : (nextSet (tr h)).card = (nextSet h).card := by
  refine card_bij' (fun a _ => a.symm) (fun a _ => a.symm) (fun a ha => ?_) (fun a ha => symm_mem_next.2 ha)
    (fun a _ => a.symm_symm) (fun a _ => a.symm_symm)
  exact symm_mem_next.1 (by rwa [symm_symm])

theorem p_tr (h : List (Perm (Fin n))) (a : Perm (Fin n)) : (qKern n).p (tr h) a.symm = (qKern n).p h a := by
  change (if (nextSet (tr h)).Nonempty then (if a.symm ∈ nextSet (tr h) then ((nextSet (tr h)).card : ℝ)⁻¹ else 0)
    else (if a.symm = 1 then 1 else 0)) =
    (if (nextSet h).Nonempty then (if a ∈ nextSet h then ((nextSet h).card : ℝ)⁻¹ else 0) else (if a = 1 then 1 else 0))
  have e1 : (nextSet (tr h)).Nonempty ↔ (nextSet h).Nonempty := by rw [← card_pos, ← card_pos, card_next_tr]
  have e2 : a.symm = 1 ↔ a = 1 := ⟨fun q => by rw [← a.symm_symm, q]; rfl, fun q => by rw [q]; rfl⟩
  simp only [e1, e2, symm_mem_next, card_next_tr]

theorem E_tr {F : Type*} [AddCommMonoid F] [Module ℝ F] (f : List (Perm (Fin n)) → F) :
    ∀ (k : ℕ) (h : List (Perm (Fin n))), (qKern n).E k (fun l => f (tr l)) h = (qKern n).E k f (tr h) := by
  intro k
  induction k with
  | zero => intro h; rfl
  | succ k ih =>
    intro h
    change ∑ a, (qKern n).p h a • (qKern n).E k (fun l => f (tr l)) (h ++ [a]) =
      ∑ a, (qKern n).p (tr h) a • (qKern n).E k f (tr h ++ [a])
    rw [← _root_.Equiv.sum_comp (Equiv.inv (Perm (Fin n))) fun a => (qKern n).p (tr h) a • (qKern n).E k f (tr h ++ [a])]
    refine sum_congr rfl fun a _ => ?_
    have e : (Equiv.inv (Perm (Fin n))) a = a.symm := rfl
    rw [e, p_tr, ih, tr_append]
    rfl

theorem pr_tr (k : ℕ) (P : List (Perm (Fin n)) → Prop) : (qKern n).pr k (fun h => P (tr h)) = (qKern n).pr k P := by
  classical
  unfold Kern.pr
  exact E_tr (fun l => if P l then (1 : ℝ) else 0) k []

/-! ## A linear recursion with a small error, stopped at the first bad history -/

theorem stopped_azuma {T : ℕ} (s : 2 * T < n) (Z : List (Perm (Fin n)) → ℝ) (lam : ℕ → ℝ)
    (good : List (Perm (Fin n)) → Prop) (b e x C : ℝ) (hb : 0 < b) (he : 0 ≤ e) (hx : 0 ≤ x)
    (hlam : ∀ t < T, 0 ≤ lam t ∧ lam t ≤ 1 / 2) (hC : ∀ t ≤ T, ∏ r ∈ range t, (1 - lam r)⁻¹ ≤ C)
    (hC1 : ∀ t ≤ T, 1 ≤ ∏ r ∈ range t, (1 - lam r)⁻¹)
    (Z0 : Z [] = 0)
    (step : ∀ h, Rect h → h.length < T → ∀ a ∈ nextSet h, |Z (h ++ [a]) - Z h| ≤ b)
    (drift : ∀ h, Rect h → h.length < T → good h →
      |(qKern n).mean (fun a => Z (h ++ [a])) h - (1 - lam h.length) * Z h| ≤ e)
    (t : ℕ) (ht : t ≤ T) :
    (qKern n).pr t (fun h => (∀ r < t, good (h.take r)) ∧ x + C * t * e < |Z h|) ≤
      2 * Real.exp (-x ^ 2 / (2 * t * (2 * C * b) ^ 2)) := by
  classical
  set P : ℕ → ℝ := fun m => ∏ r ∈ range m, (1 - lam r)⁻¹ with hP
  have C1 : 1 ≤ C := (hC1 0 (Nat.zero_le _)).trans (hC 0 (Nat.zero_le _))
  set OK : List (Perm (Fin n)) → Prop := fun h => Rect h ∧ h.length < T ∧ good h with hOK
  set ξ : List (Perm (Fin n)) → Perm (Fin n) → ℝ := fun h a =>
    if OK h then P (h.length + 1) * (Z (h ++ [a]) - (qKern n).mean (fun a => Z (h ++ [a])) h) else 0 with hξ
  have mean0 : ∀ h, (qKern n).mean (ξ h) h = 0 := by
    intro h
    by_cases q : OK h
    · have e1 : ξ h = fun a => P (h.length + 1) * (Z (h ++ [a]) - (qKern n).mean (fun a => Z (h ++ [a])) h) := by
        funext a; simp only [hξ, if_pos q]
      rw [e1, Kern.mean_mul, Kern.mean_sub, Kern.mean_const, sub_self, mul_zero]
    · have e1 : ξ h = fun _ => 0 := by funext a; simp only [hξ, if_neg q]
      rw [e1, Kern.mean_const]
  have bound : ∀ h a, h.length < t → (qKern n).p h a ≠ 0 → |ξ h a| ≤ 2 * C * b := by
    intro h a _ hp
    by_cases q : OK h
    swap
    · simp only [hξ, if_neg q, abs_zero]; positivity
    obtain ⟨hs, hl, hg⟩ := q
    have ne := nextSet_nonempty hs (by omega)
    have ha := qKern_p_ne_zero ne hp
    simp only [hξ, if_pos (show OK h from ⟨hs, hl, hg⟩)]
    have near : |(qKern n).mean (fun a => Z (h ++ [a])) h - Z h| ≤ b := by
      have up : (qKern n).mean (fun a => Z (h ++ [a])) h ≤ (qKern n).mean (fun _ => Z h + b) h :=
        Kern.mean_mono _ fun a' hp' => by
          have := (abs_le.1 (step h hs hl a' (qKern_p_ne_zero ne hp'))).2; linarith
      have lo : (qKern n).mean (fun _ => Z h - b) h ≤ (qKern n).mean (fun a => Z (h ++ [a])) h :=
        Kern.mean_mono _ fun a' hp' => by
          have := (abs_le.1 (step h hs hl a' (qKern_p_ne_zero ne hp'))).1; linarith
      rw [Kern.mean_const] at up lo
      rw [abs_le]; constructor <;> linarith
    have d : |Z (h ++ [a]) - (qKern n).mean (fun a => Z (h ++ [a])) h| ≤ 2 * b := by
      have := abs_le.1 (step h hs hl a ha)
      have := abs_le.1 near
      rw [abs_le]; constructor <;> linarith
    have P1 := hC1 (h.length + 1) (by omega)
    have P2 := hC (h.length + 1) (by omega)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ P (h.length + 1) from le_trans zero_le_one P1)]
    refine (mul_le_mul P2 d (abs_nonneg _) (by linarith)).trans (le_of_eq (by ring))
  have az := azumaBound (Perm (Fin n)) (qKern n) t ξ (2 * C * b) x (by positivity) hx (fun h _ => mean0 h) bound
  refine le_trans ?_ az
  unfold Kern.pr
  refine E_mono_rect (by omega) fun h hl hs => ?_
  by_cases q : (∀ r < t, good (h.take r)) ∧ x + C * t * e < |Z h|
  swap
  · rw [if_neg q]; split_ifs <;> norm_num
  rw [if_pos q, if_pos]
  obtain ⟨g, big⟩ := q
  have rep : ∀ m ≤ t, |P m * Z (h.take m) - pathSum ξ (h.take m)| ≤ C * m * e := by
    intro m
    induction m with
    | zero =>
      intro _
      have e0 : pathSum ξ [] = 0 := by unfold pathSum; exact Fin.sum_univ_zero _
      simp [e0, Z0]
    | succ m ih =>
      intro hm
      have nl : m < h.length := by omega
      have len : (h.take m).length = m := by rw [List.length_take]; omega
      have snoc : h.take (m + 1) = h.take m ++ [h[m]] := (List.take_concat_get' h m nl).symm
      have ok : OK (h.take m) := ⟨rect_take hs m, by omega, g m (by omega)⟩
      have hn1 := hlam m (by omega)
      have Pn : P (m + 1) * (1 - lam m) = P m := by
        have : (1 - lam m) ≠ 0 := by linarith [hn1.2]
        simp only [hP, prod_range_succ]
        rw [mul_assoc, inv_mul_cancel₀ this, mul_one]
      have dr := drift (h.take m) ok.1 ok.2.1 ok.2.2
      rw [len] at dr
      have xi : ξ (h.take m) h[m] = P (m + 1) * (Z (h.take m ++ [h[m]]) -
          (qKern n).mean (fun a => Z (h.take m ++ [a])) (h.take m)) := by
        simp only [hξ, if_pos ok, len]
      have key : P (m + 1) * Z (h.take (m + 1)) - pathSum ξ (h.take (m + 1)) =
          (P m * Z (h.take m) - pathSum ξ (h.take m)) +
            P (m + 1) * ((qKern n).mean (fun a => Z (h.take m ++ [a])) (h.take m) - (1 - lam m) * Z (h.take m)) := by
        rw [snoc, pathSum_append, xi, ← Pn]; ring
      rw [key]
      refine (abs_add_le _ _).trans ?_
      have P2 := hC (m + 1) (by omega)
      have P1 := hC1 (m + 1) (by omega)
      have : |P (m + 1) * ((qKern n).mean (fun a => Z (h.take m ++ [a])) (h.take m) - (1 - lam m) * Z (h.take m))|
          ≤ C * e := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ P (m + 1) from le_trans zero_le_one P1)]
        exact mul_le_mul P2 dr (abs_nonneg _) (by linarith)
      have := ih (by omega)
      push_cast
      linarith
  have r := rep t le_rfl
  rw [List.take_of_length_le (by omega)] at r
  have P1 := hC1 t ht
  have z : |Z h| ≤ |P t * Z h| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ P t from le_trans zero_le_one P1)]
    exact le_mul_of_one_le_left (abs_nonneg _) P1
  have tri : |P t * Z h| ≤ |P t * Z h - pathSum ξ h| + |pathSum ξ h| := by
    have := abs_add_le (P t * Z h - pathSum ξ h) (pathSum ξ h)
    rwa [sub_add_cancel] at this
  linarith

/-! ## The codegrees of the columns -/

/-- Double codegree of the columns `u, v`. -/
def c2 (h : List (Perm (Fin n))) (u v : Fin n) : ℕ := (fC (hostG h) u ∩ fC (hostG h) v).card

def c3 (h : List (Perm (Fin n))) (u v w : Fin n) : ℕ :=
  (fC (hostG h) u ∩ fC (hostG h) v ∩ fC (hostG h) w).card

theorem next_notMem {h : List (Perm (Fin n))} {a : Perm (Fin n)} (ha : a ∈ nextSet h) (u : Fin n) :
    a u ∉ fC (hostG h) u := fun q => mem_fC.1 q (mem_matchings.1 ha u)

theorem c2_snoc {h : List (Perm (Fin n))} {a : Perm (Fin n)} (ha : a ∈ nextSet h) {u v : Fin n} (huv : u ≠ v) :
    (c2 (h ++ [a]) u v : ℝ) = c2 h u v + (if a u ∈ fC (hostG h) v then 1 else 0) +
      (if a v ∈ fC (hostG h) u then 1 else 0) := by
  unfold c2
  rw [fC_snoc, fC_snoc]
  have nu := next_notMem ha u
  have nv := next_notMem ha v
  have ne : a u ≠ a v := fun q => huv (a.injective q)
  set Fu := fC (hostG h) u
  set Fv := fC (hostG h) v
  have e : insert (a u) Fu ∩ insert (a v) Fv = (Fu ∩ Fv) ∪
      (if a u ∈ Fv then {a u} else ∅) ∪ (if a v ∈ Fu then {a v} else ∅) := by
    ext w
    simp only [mem_inter, mem_insert, mem_union]
    constructor
    · rintro ⟨q1 | q1, q2 | q2⟩
      · exact absurd (q1.symm.trans q2) ne
      · subst q1
        exact Or.inl (Or.inr (by rw [if_pos q2]; exact mem_singleton_self _))
      · subst q2
        exact Or.inr (by rw [if_pos q1]; exact mem_singleton_self _)
      · exact Or.inl (Or.inl ⟨q1, q2⟩)
    · rintro ((⟨q1, q2⟩ | q) | q)
      · exact ⟨Or.inr q1, Or.inr q2⟩
      · split_ifs at q with q'
        · rw [mem_singleton] at q; subst q; exact ⟨Or.inl rfl, Or.inr q'⟩
        · exact absurd q (notMem_empty _)
      · split_ifs at q with q'
        · rw [mem_singleton] at q; subst q; exact ⟨Or.inr q', Or.inl rfl⟩
        · exact absurd q (notMem_empty _)
  have d1 : Disjoint (Fu ∩ Fv) (if a u ∈ Fv then {a u} else ∅) := by
    split_ifs
    · exact disjoint_singleton_right.2 fun q => nu (mem_inter.1 q).1
    · exact disjoint_empty_right _
  have d2 : Disjoint ((Fu ∩ Fv) ∪ (if a u ∈ Fv then {a u} else ∅)) (if a v ∈ Fu then {a v} else ∅) := by
    split_ifs with q1 q2 q2
    all_goals first
      | exact disjoint_empty_right _
      | refine disjoint_singleton_right.2 fun q => ?_
    · rcases mem_union.1 q with q | q
      · exact nv (mem_inter.1 q).2
      · exact ne (mem_singleton.1 q).symm
    · rcases mem_union.1 q with q | q
      · exact nv (mem_inter.1 q).2
      · exact absurd q (notMem_empty _)
  rw [e, card_union_of_disjoint d2, card_union_of_disjoint d1]
  push_cast
  split_ifs <;> simp

theorem c3_snoc {h : List (Perm (Fin n))} {a : Perm (Fin n)} (ha : a ∈ nextSet h)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (c3 (h ++ [a]) u v w : ℝ) = c3 h u v w +
      (if a u ∈ fC (hostG h) v ∩ fC (hostG h) w then 1 else 0) +
      (if a v ∈ fC (hostG h) u ∩ fC (hostG h) w then 1 else 0) +
      (if a w ∈ fC (hostG h) u ∩ fC (hostG h) v then 1 else 0) := by
  unfold c3
  rw [fC_snoc, fC_snoc, fC_snoc]
  have nu := next_notMem ha u
  have nv := next_notMem ha v
  have nw := next_notMem ha w
  have n1 : a u ≠ a v := fun q => huv (a.injective q)
  have n2 : a u ≠ a w := fun q => huw (a.injective q)
  have n3 : a v ≠ a w := fun q => hvw (a.injective q)
  set Fu := fC (hostG h) u
  set Fv := fC (hostG h) v
  set Fw := fC (hostG h) w
  have e : insert (a u) Fu ∩ insert (a v) Fv ∩ insert (a w) Fw =
      (insert (a u) (insert (a v) (insert (a w) (Fu ∩ Fv ∩ Fw)))).filter fun x =>
        (x = a u → a u ∈ Fv ∩ Fw) ∧ (x = a v → a v ∈ Fu ∩ Fw) ∧ (x = a w → a w ∈ Fu ∩ Fv) := by
    ext x
    simp only [mem_inter, mem_insert, mem_filter]
    by_cases x1 : x = a u
    · subst x1
      simp only [true_or, true_and, forall_const, n1, n2, IsEmpty.forall_iff, and_true, false_or, nu]
    by_cases x2 : x = a v
    · subst x2
      simp only [n1.symm, n3, false_or, true_or, true_and, forall_const, IsEmpty.forall_iff, and_true, nv,
        and_false, false_and, or_true, or_false]
    by_cases x3 : x = a w
    · subst x3
      simp only [n2.symm, n3.symm, false_or, true_or, true_and, forall_const, IsEmpty.forall_iff, and_true, nw,
        and_false, false_and, or_true, or_false]
    · simp only [x1, x2, x3, false_or, IsEmpty.forall_iff, and_true]
  have count : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z → ∀ (B : Finset (Fin n)) (p q r : Prop) [Decidable p]
      [Decidable q] [Decidable r], x ∉ B → y ∉ B → z ∉ B →
      (((insert x (insert y (insert z B))).filter fun t => (t = x → p) ∧ (t = y → q) ∧ (t = z → r)).card : ℝ) =
        B.card + (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) := by
    intro x y z xy xz yz B p q r _ _ _ xB yB zB
    have hB : (B.filter fun t => (t = x → p) ∧ (t = y → q) ∧ (t = z → r)) = B :=
      filter_true_of_mem fun t ht => ⟨fun e => absurd (e ▸ ht) xB, fun e => absurd (e ▸ ht) yB,
        fun e => absurd (e ▸ ht) zB⟩
    have nx : x ∉ insert y (insert z B) := by simp [xy, xz, xB]
    have ny : y ∉ insert z B := by simp [yz, yB]
    rw [card_filter, sum_insert nx, sum_insert ny, sum_insert zB, ← card_filter, hB]
    simp only [xy, xz, yz, xy.symm, xz.symm, yz.symm, IsEmpty.forall_iff, forall_const, true_and, and_true]
    push_cast
    ring
  rw [e]
  exact count (a u) (a v) (a w) n1 n2 n3 (Fu ∩ Fv ∩ Fw) _ _ _
    (fun q => nu (mem_inter.1 (mem_inter.1 q).1).1) (fun q => nv (mem_inter.1 (mem_inter.1 q).1).2)
    (fun q => nw (mem_inter.1 q).2)

/-- Probability that the next symbol of `u` lies in a set `S` of at most `t` symbols: `|S \ F(u)| / j`. -/
theorem abs_mean_mem_sub_le {h : List (Perm (Fin n))} (hh : Rect h) {K : ℝ} (hK : 0 ≤ K) (sm : 1000 * h.length ≤ n)
    (n0 : 0 < n) (ep : ∀ e ∈ edges (hostG h), |((n : ℝ) - h.length) * PrS (hostG h) {e} - 1| ≤ K / n)
    (u : Fin n) (S : Finset (Fin n)) (hS : S.card ≤ h.length) :
    |(qKern n).mean (fun a => if a u ∈ S then (1 : ℝ) else 0) h -
      ((S \ fC (hostG h) u).card : ℝ) / ((n : ℝ) - h.length)| ≤ K / n := by
  have hN0 : (0 : ℝ) < n := by exact_mod_cast n0
  have htN : 1000 * (h.length : ℝ) ≤ n := by exact_mod_cast sm
  set j := (n : ℝ) - h.length with hj
  have hj0 : 0 < j := by rw [hj]; linarith
  have ne := nextSet_nonempty hh (by omega)
  set S' := S \ fC (hostG h) u with hS'
  have m : (qKern n).mean (fun a => if a u ∈ S then (1 : ℝ) else 0) h = ∑ s ∈ S', PrS (hostG h) {(u, s)} := by
    have e1 : ∀ a : Perm (Fin n), (if a u ∈ S then (1 : ℝ) else 0) = ∑ s ∈ S, if a u = s then 1 else 0 := fun a => by
      rw [sum_ite_eq]
    rw [mean_ex ne, ex_congr fun a _ => e1 a, ex_sum]
    rw [← sum_inter_add_sum_sdiff S (fC (hostG h) u), ← hS', add_eq_right.2]
    · exact sum_congr rfl fun s _ => (prob_edge (u, s)).symm
    · refine sum_eq_zero fun s hs => ?_
      rw [← prob_edge (u, s)]
      exact PrS_of_notMem (mem_singleton_self _) (mem_fC.1 (mem_inter.1 hs).2)
  have each : ∀ s ∈ S', |PrS (hostG h) {(u, s)} - 1 / j| ≤ K / (n * j) := by
    intro s hs
    have g : hostG h u s := by
      by_contra q; exact (mem_sdiff.1 hs).2 (mem_fC.2 q)
    have c := ep (u, s) (mem_edges.2 g)
    have e : PrS (hostG h) {(u, s)} - 1 / j = (j * PrS (hostG h) {(u, s)} - 1) / j := by
      have := hj0.ne'
      field_simp
    rw [e, abs_div, abs_of_pos hj0, ← div_div]
    exact div_le_div_of_nonneg_right c hj0.le
  have e : ∑ s ∈ S', PrS (hostG h) {(u, s)} - (S'.card : ℝ) / j = ∑ s ∈ S', (PrS (hostG h) {(u, s)} - 1 / j) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one_div]
  rw [m, e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
  rw [nsmul_eq_mul]
  have c : (S'.card : ℝ) ≤ h.length := by exact_mod_cast (card_le_card sdiff_subset).trans hS
  have c' : (S'.card : ℝ) ≤ j := by rw [hj]; linarith
  refine (mul_le_mul_of_nonneg_right c' (by positivity)).trans (le_of_eq ?_)
  field_simp

end Intercalates.Regular
