module

public import Schedules.T2A
public import Schedules.Lemma11J

/-!
# Theorem 2: the estimates valid for every schedule
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N a : ℕ}

theorem reg_det {h : List (Perm (Fin N))} (hh : Sched h) (N0 : 0 < N) (hl : h.length ≤ N) :
    Reg (hostGraph h) N h.length (max (h.length : ℝ) 1) := by
  have host := isHost_of_sched hh
  have NR : (0 : ℝ) < N := by exact_mod_cast N0
  have lN : (h.length : ℝ) ≤ N := by exact_mod_cast hl
  have t0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  have fc : ∀ u : Fin N, (fN (hostGraph h) u).card ≤ h.length := by
    intro u
    have e : fN (hostGraph h) u = (h.map fun σ => σ u).toFinset := by
      ext w
      rw [mem_fN_host hh, List.mem_toFinset, List.mem_map]
    rw [e]
    exact (List.toFinset_card_le _).trans (by rw [List.length_map])
  have key : ∀ (c : ℕ) (y : ℝ), c ≤ h.length → 0 ≤ y → y ≤ h.length → |(c : ℝ) - y| ≤ max (h.length : ℝ) 1 := by
    intro c y c1 y0 y1
    have : (c : ℝ) ≤ h.length := by exact_mod_cast c1
    have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    refine le_trans ?_ (le_max_left _ _)
    rw [abs_le]; constructor <;> linarith
  constructor
  · intro u v _
    refine key _ _ ((card_le_card inter_subset_left).trans (fc u)) (by positivity) ?_
    rw [div_le_iff₀ NR, sq]
    exact mul_le_mul_of_nonneg_left lN t0
  · intro u v w _ _ _
    refine key _ _ ((card_le_card (inter_subset_left.trans inter_subset_left)).trans (fc u)) (by positivity) ?_
    rw [div_le_iff₀ (pow_pos NR 2), show (h.length : ℝ) ^ 3 = h.length * (h.length : ℝ) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0 lN 2) t0

/-! ## The number of matchings containing given edges -/

section Count

variable {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {t : ℕ}

def cntL (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (A : Finset (Fin N)) (l : List (Fin N × Fin N)) : ℕ :=
  ((pm G A).filter fun σ => ∀ e ∈ l, σ e.1 = e.2).card

theorem cntL_cons {A : Finset (Fin N)} {u v : Fin N} (hu : u ∈ A) (hv : v ∈ A) (au : G.Adj u v)
    {l : List (Fin N × Fin N)} (ap : ∀ e ∈ l, e.1 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ u ∧ e.2 ≠ v) :
    cntL G A ((u, v) :: l) = cntL G (A \ {u, v}) l := by
  have uv : u ≠ v := au.ne
  unfold cntL
  refine card_nbij' (fun σ => swap u v * σ) (fun τ => swap u v * τ) (fun σ hσ => ?_) (fun τ hτ => ?_)
    (fun σ _ => swap_mul_self_mul _ _ _) (fun τ _ => swap_mul_self_mul _ _ _)
  · obtain ⟨hp, hs⟩ := mem_filter.1 (mem_coe.1 hσ)
    obtain ⟨inv, out, adj⟩ := mem_pm.1 hp
    have su : σ u = v := hs (u, v) (List.mem_cons_self ..)
    have sv : σ v = u := by rw [← su, inv]
    have val : ∀ x, (swap u v * σ) x = if x = u ∨ x = v then x else σ x := by
      intro x
      rw [Perm.mul_apply]
      split_ifs with q
      · rcases q with q | q <;> subst q
        · rw [su, swap_apply_right]
        · rw [sv, swap_apply_left]
      · push Not at q
        refine swap_apply_of_ne_of_ne (fun e => q.2 ?_) (fun e => q.1 ?_)
        · rw [← inv x, e, su]
        · rw [← inv x, e, sv]
    refine mem_coe.2 (mem_filter.2 ⟨mem_pm.2 ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩, fun e he => ?_⟩)
    · rw [val x]
      split_ifs with q
      · rw [val x, if_pos q]
      · have q' : ¬(σ x = u ∨ σ x = v) := by
          push Not at q ⊢
          exact ⟨fun e => q.2 (by rw [← inv x, e, su]), fun e => q.1 (by rw [← inv x, e, sv])⟩
        rw [val, if_neg q', inv]
    · rw [val x]
      split_ifs with q
      · rfl
      · refine out x fun m => hx (mem_sdiff.2 ⟨m, ?_⟩)
        rw [mem_insert, mem_singleton]; exact q
    · obtain ⟨m, n⟩ := mem_sdiff.1 hx
      rw [mem_insert, mem_singleton] at n
      rw [val x, if_neg n]; exact adj x m
    · obtain ⟨a1, a2, -, -⟩ := ap e he
      change (swap u v * σ) e.1 = e.2
      rw [val, if_neg (by push Not; exact ⟨a1, a2⟩)]
      exact hs e (List.mem_cons_of_mem _ he)
  · obtain ⟨hp, hs⟩ := mem_filter.1 (mem_coe.1 hτ)
    obtain ⟨inv, out, adj⟩ := mem_pm.1 hp
    have tu : τ u = u := out u (by simp)
    have tv : τ v = v := out v (by simp)
    have nin : ∀ x, ¬(x = u ∨ x = v) → ¬(τ x = u ∨ τ x = v) := by
      intro x q c
      refine q ?_
      rcases c with c | c
      · left; rw [← inv x, c, tu]
      · right; rw [← inv x, c, tv]
    have val : ∀ x, (swap u v * τ) x = if x = u then v else if x = v then u else τ x := by
      intro x
      rw [Perm.mul_apply]
      split_ifs with q1 q2
      · rw [q1, tu, swap_apply_left]
      · rw [q2, tv, swap_apply_right]
      · have := nin x (by push Not; exact ⟨q1, q2⟩)
        push Not at this
        exact swap_apply_of_ne_of_ne this.1 this.2
    refine mem_coe.2 (mem_filter.2 ⟨mem_pm.2 ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩, fun e he => ?_⟩)
    · by_cases q1 : x = u
      · rw [q1, val u, if_pos rfl, val v, if_neg uv.symm, if_pos rfl]
      by_cases q2 : x = v
      · rw [q2, val v, if_neg uv.symm, if_pos rfl, val u, if_pos rfl]
      have q : ¬(x = u ∨ x = v) := by push Not; exact ⟨q1, q2⟩
      have q' := nin x q
      push Not at q'
      rw [val x, if_neg q1, if_neg q2, val, if_neg q'.1, if_neg q'.2, inv]
    · have q1 : x ≠ u := fun q => hx (q ▸ hu)
      have q2 : x ≠ v := fun q => hx (q ▸ hv)
      rw [val x, if_neg q1, if_neg q2]
      exact out x fun m => hx (mem_sdiff.1 m).1
    · rw [val x]
      split_ifs with q1 q2
      · rw [q1]; exact au
      · rw [q2]; exact au.symm
      · exact adj x (mem_sdiff.2 ⟨hx, by rw [mem_insert, mem_singleton]; push Not; exact ⟨q1, q2⟩⟩)
    · rcases List.mem_cons.1 he with q | q
      · subst q
        change (swap u v * τ) u = v
        rw [val, if_pos rfl]
      · obtain ⟨a1, a2, -, -⟩ := ap e q
        change (swap u v * τ) e.1 = e.2
        rw [val, if_neg a1, if_neg a2]
        exact hs e q

/-- Each further edge costs a factor `5 / N`. -/
theorem cntL_le (h : IsHost G N t) (hN : 1000 ≤ N) (ht : 1000 * t ≤ N) (l2 : List (Fin N × Fin N)) :
    ∀ (l : List (Fin N × Fin N)) (A : Finset (Fin N)), (∀ e ∈ l ++ l2, e.1 ∈ A ∧ e.2 ∈ A ∧ G.Adj e.1 e.2) →
      (l ++ l2).Pairwise Apart2 → 2 * N + 10 * (l ++ l2).length ≤ 5 * A.card →
      (cntL G A (l ++ l2) : ℝ) ≤ (5 / (N : ℝ)) ^ l2.length * cntL G A l := by
  have miss_le : ∀ (A : Finset (Fin N)) (x : Fin N), (miss G A x).card ≤ t := by
    intro A x
    have s : miss G A x ⊆ miss G univ x := filter_subset_filter _ (subset_univ _)
    have := nbr_card_add_miss (G := G) (mem_univ x)
    have := h.deg x
    rw [card_univ, h.card] at *
    have := card_le_card s
    omega
  have step : ∀ (A : Finset (Fin N)) (u v : Fin N) (L : List (Fin N × Fin N)),
      (∀ e ∈ (u, v) :: L, e.1 ∈ A ∧ e.2 ∈ A ∧ G.Adj e.1 e.2) → ((u, v) :: L).Pairwise Apart2 →
      2 * N + 10 * ((u, v) :: L).length ≤ 5 * A.card →
      cntL G A ((u, v) :: L) = cntL G (A \ {u, v}) L ∧
      (∀ e ∈ L, e.1 ∈ A \ {u, v} ∧ e.2 ∈ A \ {u, v} ∧ G.Adj e.1 e.2) ∧ L.Pairwise Apart2 ∧
      2 * N + 10 * L.length ≤ 5 * (A \ {u, v}).card := by
    intro A u v L mem pw size
    obtain ⟨hu, hv, au⟩ := mem (u, v) (List.mem_cons_self ..)
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 pw
    have ap : ∀ e ∈ L, e.1 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ u ∧ e.2 ≠ v := by
      intro e he
      have q := apart2_iff.1 (p1 e he)
      have dj := disjoint_left.1 q.symm
      have m1 : e.1 ∈ verts e := mem_insert_self _ _
      have m2 : e.2 ∈ verts e := mem_insert_of_mem (mem_singleton_self _)
      have w1 : u ∈ verts (u, v) := mem_insert_self _ _
      have w2 : v ∈ verts (u, v) := mem_insert_of_mem (mem_singleton_self _)
      exact ⟨fun c => dj m1 (c ▸ w1), fun c => dj m1 (c ▸ w2), fun c => dj m2 (c ▸ w1),
        fun c => dj m2 (c ▸ w2)⟩
    refine ⟨cntL_cons hu hv au ap, fun e he => ?_, p2, ?_⟩
    · obtain ⟨m1, m2, m3⟩ := mem e (List.mem_cons_of_mem _ he)
      obtain ⟨a1, a2, a3, a4⟩ := ap e he
      exact ⟨mem_sdiff.2 ⟨m1, by simp [a1, a2]⟩, mem_sdiff.2 ⟨m2, by simp [a3, a4]⟩, m3⟩
    · have c : (A \ {u, v}).card + 2 = A.card := by
        have s : {u, v} ⊆ A := insert_subset hu (singleton_subset_iff.2 hv)
        have := card_sdiff_add_card_eq_card s
        rwa [card_pair au.ne] at this
      simp only [List.length_cons] at size
      omega
  have base : ∀ (L : List (Fin N × Fin N)) (A : Finset (Fin N)), (∀ e ∈ L, e.1 ∈ A ∧ e.2 ∈ A ∧ G.Adj e.1 e.2) →
      L.Pairwise Apart2 → 2 * N + 10 * L.length ≤ 5 * A.card →
      (cntL G A L : ℝ) ≤ (5 / (N : ℝ)) ^ L.length * (pm G A).card := by
    intro L
    induction L with
    | nil =>
      intro A _ _ _
      rw [List.length_nil, pow_zero, one_mul]
      exact_mod_cast card_filter_le _ _
    | cons e L ih =>
      obtain ⟨u, v⟩ := e
      intro A mem pw size
      obtain ⟨e1, m', pw', size'⟩ := step A u v L mem pw size
      obtain ⟨hu, hv, au⟩ := mem (u, v) (List.mem_cons_self ..)
      rw [e1]
      refine (ih _ m' pw' size').trans ?_
      have c : (pm G (A \ {u, v})).card = (pmE G A u v).card := (card_pmE hu hv au).symm
      have p := prE_le (G := G) (A := A) (u := u) (v := v) (N := N) (d := t) hN ht (by omega) hu hv
        (fun x _ => miss_le A x)
      have q : ((pmE G A u v).card : ℝ) ≤ 5 / N * (pm G A).card := by
        unfold prE at p
        rcases Nat.eq_zero_or_pos (pm G A).card with h0 | hp
        · have : (pmE G A u v).card ≤ (pm G A).card := card_le_card (filter_subset _ _)
          have e0 : (pmE G A u v).card = 0 := by omega
          rw [e0, h0]; simp
        rwa [div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < (pm G A).card)] at p
      rw [c, List.length_cons, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left q (by positivity)
  intro l
  induction l with
  | nil =>
    intro A mem pw size
    rw [List.nil_append] at *
    have : cntL G A [] = (pm G A).card := by
      unfold cntL
      rw [filter_true_of_mem fun _ _ => by simp]
    rw [this]
    exact base l2 A mem pw size
  | cons e l ih =>
    obtain ⟨u, v⟩ := e
    intro A mem pw size
    rw [List.cons_append] at mem pw size ⊢
    obtain ⟨e1, m', pw', size'⟩ := step A u v (l ++ l2) mem pw size
    have m2 : ∀ e ∈ (u, v) :: l, e.1 ∈ A ∧ e.2 ∈ A ∧ G.Adj e.1 e.2 := fun e he =>
      mem e (by
        rcases List.mem_cons.1 he with q | q
        · exact q ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ q))
    have pw2 : ((u, v) :: l).Pairwise Apart2 :=
      pw.sublist ((List.sublist_append_left l l2).cons_cons _)
    have size2 : 2 * N + 10 * ((u, v) :: l).length ≤ 5 * A.card := by
      simp only [List.length_cons, List.length_append] at size ⊢
      omega
    rw [e1, (step A u v l m2 pw2 size2).1]
    exact ih _ m' pw' size'

/-- Matchings of the whole vertex set containing all the edges of `W`. -/
def cntW (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (W : Finset (Fin N × Fin N)) : ℕ :=
  ((pm G univ).filter fun σ => ∀ e ∈ W, σ e.1 = e.2).card

theorem cntW_mono {W W' : Finset (Fin N × Fin N)} (s : W ⊆ W') : cntW G W' ≤ cntW G W :=
  card_le_card fun σ hσ => by
    rw [mem_filter] at hσ ⊢
    exact ⟨hσ.1, fun e he => hσ.2 e (s he)⟩

theorem cntW_union_le (h : IsHost G N t) (hN : 1000 ≤ N) (ht : 1000 * t ≤ N) (W W' : Finset (Fin N × Fin N))
    (can : ∀ e ∈ W ∪ W', e.1 < e.2) (size : 10 * (W ∪ W').card ≤ N) :
    (cntW G (W ∪ W') : ℝ) ≤ (5 / (N : ℝ)) ^ (W' \ W).card * cntW G W := by
  rcases Nat.eq_zero_or_pos (cntW G (W ∪ W')) with z | pos
  · rw [z, Nat.cast_zero]; positivity
  obtain ⟨σ, hσ⟩ := card_pos.1 pos
  obtain ⟨hp, hs⟩ := mem_filter.1 hσ
  obtain ⟨inv, -, adj⟩ := mem_pm.1 hp
  set l := W.toList with hl
  set l2 := (W' \ W).toList with hl2
  have memU : ∀ e, e ∈ l ++ l2 ↔ e ∈ W ∪ W' := by
    intro e
    rw [List.mem_append, hl, hl2, mem_toList, mem_toList, mem_union, mem_sdiff]
    tauto
  have nd : (l ++ l2).Nodup := by
    refine List.Nodup.append (nodup_toList _) (nodup_toList _) fun e a b => ?_
    rw [hl, mem_toList] at a
    rw [hl2, mem_toList, mem_sdiff] at b
    exact b.2 a
  have ad : ∀ e ∈ W ∪ W', G.Adj e.1 e.2 := fun e he => by
    rw [← hs e he]; exact adj _ (mem_univ _)
  have pw : (l ++ l2).Pairwise Apart2 := by
    refine nd.imp_of_mem fun {e f} he hf ne => ?_
    rw [memU] at he hf
    have e1 := hs e he
    have f1 := hs f hf
    have le := can e he
    have lf := can f hf
    have e2 : σ e.2 = e.1 := by rw [← e1, inv]
    have f2 : σ f.2 = f.1 := by rw [← f1, inv]
    rw [apart2_iff, disjoint_left]
    intro x xe xf
    rw [verts, mem_insert, mem_singleton] at xe xf
    refine ne ?_
    rcases xe with xe | xe <;> rcases xf with xf | xf
    · have a : e.1 = f.1 := xe.symm.trans xf
      exact Prod.ext a (by rw [← e1, ← f1, a])
    · have a : e.1 = f.2 := xe.symm.trans xf
      have b : e.2 = f.1 := by rw [← e1, a, f2]
      rw [a, b] at le
      exact absurd (le.trans lf) (lt_irrefl _)
    · have a : e.2 = f.1 := xe.symm.trans xf
      have b : e.1 = f.2 := by rw [← e2, a, f1]
      rw [a, b] at le
      exact absurd (le.trans lf) (lt_irrefl _)
    · have a : e.2 = f.2 := xe.symm.trans xf
      exact Prod.ext (by rw [← e2, ← f2, a]) a
  have len : (l ++ l2).length = (W ∪ W').card := by
    rw [List.length_append, hl, hl2, length_toList, length_toList, ← card_union_of_disjoint disjoint_sdiff,
      union_sdiff_self_eq_union]
  have r := cntL_le h hN ht l2 l univ (fun e he => ⟨mem_univ _, mem_univ _, ad e ((memU e).1 he)⟩) pw
    (by rw [len, card_univ, h.card]; omega)
  have a : cntL G univ (l ++ l2) = cntW G (W ∪ W') := by
    unfold cntL cntW
    exact congrArg card (filter_congr fun σ _ => by simp only [memU])
  have b : cntL G univ l = cntW G W := by
    unfold cntL cntW
    exact congrArg card (filter_congr fun σ _ => by simp only [hl, mem_toList])
  rw [a, b, hl2, length_toList] at r
  exact r

end Count

end Schedules
