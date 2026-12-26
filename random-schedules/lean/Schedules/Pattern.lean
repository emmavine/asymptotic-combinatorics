module

public import Schedules.Lemma9B
public import Schedules.Rec

/-!
# Coloured patterns, and the contribution of the bad histories
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N t : ℕ}

/-- A pattern: `r` edges on `n` vertices, the edge `e` having the colour class `chi e`. -/
def patI (N t n m : ℕ) (C : (Fin m → Fin t) → Prop) [DecidablePred C] : Finset ((Fin m → Fin t) × (Fin n → Fin N)) :=
  (univ.filter C) ×ˢ (univ.filter Function.Injective)

def patH {n m r : ℕ} (E : Fin r → Fin n × Fin n) (χ : Fin r → Fin m) (p : (Fin m → Fin t) × (Fin n → Fin N)) :
    Finset (Cons N) :=
  univ.image fun e => ((p.1 (χ e) : ℕ), nrm (p.2 (E e).1) (p.2 (E e).2))

theorem card_patI (n m : ℕ) (C : (Fin m → Fin t) → Prop) [DecidablePred C] :
    (patI N t n m C).card = (univ.filter C).card * N.descFactorial n := by
  unfold patI
  rw [card_product]
  congr 1
  have e : (univ.filter fun v : Fin n → Fin N => Function.Injective v).card =
      Fintype.card {v : Fin n → Fin N // Function.Injective v} := (Fintype.card_subtype _).symm
  rw [e, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin]

theorem motif_pat {n m r : ℕ} {C : (Fin m → Fin t) → Prop} [DecidablePred C] {E : Fin r → Fin n × Fin n}
    {χ : Fin r → Fin m} (n5 : n ≤ 5) (hE : ∀ e, (E e).1 ≠ (E e).2)
    (hd : ∀ e e', e ≠ e' → ¬((E e).1 = (E e').1 ∧ (E e).2 = (E e').2) ∧ ¬((E e).1 = (E e').2 ∧ (E e).2 = (E e').1))
    (hc : ∀ κ, C κ → ∀ e e', e ≠ e' → κ (χ e) = κ (χ e') →
      (E e).1 ≠ (E e').1 ∧ (E e).1 ≠ (E e').2 ∧ (E e).2 ≠ (E e').1 ∧ (E e).2 ≠ (E e').2) :
    Motif t r (patI N t n m C) (patH E χ) := by
  have mem : ∀ p ∈ patI N t n m C, C p.1 ∧ Function.Injective p.2 := by
    intro p hp
    unfold patI at hp
    rw [mem_product, mem_filter, mem_filter] at hp
    exact ⟨hp.1.2, hp.2.2⟩
  have inj : ∀ p ∈ patI N t n m C, ∀ e e', e ≠ e' →
      nrm (p.2 (E e).1) (p.2 (E e).2) ≠ nrm (p.2 (E e').1) (p.2 (E e').2) := by
    intro p hp e e' ne q
    have v := (mem p hp).2
    rcases nrm_eq q with ⟨a, b⟩ | ⟨a, b⟩
    · exact (hd e e' ne).1 ⟨v a, v b⟩
    · exact (hd e e' ne).2 ⟨v a, v b⟩
  refine ⟨fun p hp => ⟨fun c hc' => ?_, fun c hc1 c' hc2 ne => ?_⟩, fun p hp => ?_, fun p hp k => ?_, fun p _ c hc' => ?_⟩
  · obtain ⟨e, -, rfl⟩ := mem_image.1 hc'
    exact nrm_lt (fun q => hE e ((mem p hp).2 q))
  · obtain ⟨e, -, rfl⟩ := mem_image.1 hc1
    obtain ⟨e', -, rfl⟩ := mem_image.1 hc2
    have ee : e ≠ e' := fun q => ne (by rw [q])
    refine ⟨inj p hp e e' ee, fun q => ?_⟩
    have v := (mem p hp).2
    obtain ⟨a, b, c, d⟩ := hc p.1 (mem p hp).1 e e' ee (Fin.ext q)
    exact apart_nrm (fun x => a (v x)) (fun x => b (v x)) (fun x => c (v x)) (fun x => d (v x))
  · unfold patH
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro e e' q
    by_contra ne
    exact inj p hp e e' ne (congrArg Prod.snd q)
  · set F := univ.filter fun e => ((p.1 (χ e) : ℕ)) = k with hF
    have sub : (patH E χ p).filter (fun c => c.1 = k) ⊆ F.image fun e =>
        ((p.1 (χ e) : ℕ), nrm (p.2 (E e).1) (p.2 (E e).2)) := by
      intro c hc'
      obtain ⟨h1, h2⟩ := mem_filter.1 hc'
      obtain ⟨e, -, rfl⟩ := mem_image.1 h1
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h2⟩)
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    have dj : (F : Set (Fin r)).PairwiseDisjoint fun e => ({(E e).1, (E e).2} : Finset (Fin n)) := by
      intro e he e' he' ne
      have q : p.1 (χ e) = p.1 (χ e') := Fin.ext ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm)
      obtain ⟨a, b, c, d⟩ := hc p.1 (mem p hp).1 e e' ne q
      simp only [Function.onFun, disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
      exact ⟨⟨a, b⟩, c, d⟩
    have two : ∑ e ∈ F, ({(E e).1, (E e).2} : Finset (Fin n)).card = 2 * F.card := by
      rw [sum_congr rfl fun e _ => card_pair (hE e), sum_const, smul_eq_mul, mul_comm]
    have := card_le_univ (F.biUnion fun e => ({(E e).1, (E e).2} : Finset (Fin n)))
    rw [card_biUnion dj, two, Fintype.card_fin] at this
    omega
  · obtain ⟨e, -, rfl⟩ := mem_image.1 hc'
    exact (p.1 (χ e)).2

/-- On the schedules of length `t`, a pattern is present iff its edges are used in the prescribed rounds. -/
theorem present_pat {n m r : ℕ} {E : Fin r → Fin n × Fin n} {χ : Fin r → Fin m} {h : List (Perm (Fin N))}
    (hh : Sched h) (hl : h.length = t) (p : (Fin m → Fin t) × (Fin n → Fin N)) :
    (∀ c ∈ patH E χ p, Holds c h) ↔ ∀ e, rnd h (p.1 (χ e)) (p.2 (E e).1) = p.2 (E e).2 := by
  unfold patH
  simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun e => ?_
  exact holds_nrm hh (hl ▸ (p.1 (χ e)).2) _ _

theorem motif_pat_eq {n m r : ℕ} (C : (Fin m → Fin t) → Prop) [DecidablePred C] {E : Fin r → Fin n × Fin n}
    {χ : Fin r → Fin m} {h : List (Perm (Fin N))} (hh : Sched h) (hl : h.length = t)
    (W : (Fin m → Fin t) → (Fin n → Fin N) → Prop) [∀ κ, DecidablePred (W κ)]
    (ok : ∀ (κ : Fin m → Fin t) (v : Fin n → Fin N), (∀ e, rnd h (κ (χ e)) (v (E e).1) = v (E e).2) →
      ((C κ ∧ Function.Injective v) ↔ W κ v)) :
    (motif (patI N t n m C) (patH E χ) h : ℝ) = ∑ κ : Fin m → Fin t, ∑ v : Fin n → Fin N,
      (if W κ v then (1 : ℝ) else 0) * ∏ e, (if rnd h (κ (χ e)) (v (E e).1) = v (E e).2 then (1 : ℝ) else 0) := by
  rw [motif_eq]
  unfold patI
  rw [sum_product, sum_filter]
  refine sum_congr rfl fun κ _ => ?_
  have prod : ∀ v : Fin n → Fin N, ∏ e, (if rnd h (κ (χ e)) (v (E e).1) = v (E e).2 then (1 : ℝ) else 0) =
      if ∀ e, rnd h (κ (χ e)) (v (E e).1) = v (E e).2 then 1 else 0 := by
    intro v
    rw [prod_boole]
    simp
  have k : ∀ v : Fin n → Fin N, (if W κ v then (1 : ℝ) else 0) *
      ∏ e, (if rnd h (κ (χ e)) (v (E e).1) = v (E e).2 then (1 : ℝ) else 0) =
      if C κ then (if Function.Injective v then (if ∀ c ∈ patH E χ (κ, v), Holds c h then 1 else 0) else 0)
        else 0 := by
    intro v
    rw [prod, if_congr (present_pat hh hl (κ, v)) rfl rfl]
    simp only []
    by_cases q : ∀ e, rnd h (κ (χ e)) (v (E e).1) = v (E e).2
    · have o := ok κ v q
      rw [if_pos q, mul_one]
      by_cases a : C κ
      · by_cases b : Function.Injective v
        · rw [if_pos (o.1 ⟨a, b⟩), if_pos a, if_pos b]
        · rw [if_neg (fun w => b (o.2 w).2), if_pos a, if_neg b]
      · rw [if_neg (fun w => a (o.2 w).1), if_neg a]
    · rw [if_neg q]; simp
  simp only [k]
  split_ifs with a
  · rw [sum_filter]
  · rw [sum_const_zero]

/-- The indicator of an edge of the complement is the number of rounds using it. -/
theorem fm_round {h : List (Perm (Fin N))} (hh : Sched h) (hl : h.length = t) (u w : Fin N) :
    fm (hostGraph h) u w = ∑ k : Fin t, if rnd h k u = w then (1 : ℝ) else 0 := by
  have iff : w ∈ fN (hostGraph h) u ↔ ∃ k : Fin t, rnd h k u = w := by
    rw [mem_fN_host hh]
    constructor
    · rintro ⟨σ, hσ, q⟩
      obtain ⟨l, ll, le⟩ := List.getElem_of_mem hσ
      refine ⟨⟨l, hl ▸ ll⟩, ?_⟩
      show rnd h l u = w
      unfold rnd
      rw [List.getD_eq_getElem _ _ ll, le, q]
    · rintro ⟨k, q⟩
      exact ⟨_, rnd_mem (hl ▸ k.2), q⟩
  rw [fm_apply, if_congr iff rfl rfl]
  split_ifs with q
  · obtain ⟨k, hk⟩ := q
    rw [sum_eq_single k, if_pos hk]
    · intro l _ ne
      rw [if_neg]
      intro c
      have : (l : ℕ) ≠ k := fun e => ne (Fin.ext e)
      exact rnd_ne hh (hl ▸ l.2) (hl ▸ k.2) this u (c.trans hk.symm)
    · simp
  · rw [sum_eq_zero]
    intro k _
    rw [if_neg fun c => q ⟨k, c⟩]

/-- `E f ≤ E g + K P(not regular)`. -/
theorem E_good_le (b : Big N) {k : ℕ} (hk : k ≤ N / 1000) (f g : List (Perm (Fin N)) → ℝ) (K : ℝ) (K0 : 0 ≤ K)
    (g0 : ∀ h, 0 ≤ g h) (good : ∀ h, h.length = k → Good N h → f h ≤ g h)
    (bad : ∀ h, h.length = k → Sched h → f h ≤ K) :
    (qKern N).E k f [] ≤ (qKern N).E k g [] + K * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 20)) := by
  classical
  have s := sizes_of b hk
  set T := N / 1000 with hT
  set P : List (Perm (Fin N)) → Prop := fun h => ∃ t ≤ k, ¬Reg (hostGraph (h.take t)) N t (Rn N) with hP
  have le : (qKern N).E k f [] ≤ (qKern N).E k (fun h => g h + K * (if P h then 1 else 0)) [] := by
    refine E_mono_sched' s b.even fun h hl hh => ?_
    by_cases r : Reg (hostGraph h) N h.length (Rn N)
    · refine (good h hl ⟨hh, r⟩).trans (le_add_of_nonneg_right (mul_nonneg K0 (by split_ifs <;> norm_num)))
    · have : P h := ⟨h.length, hl.le, by rwa [List.take_length]⟩
      rw [if_pos this, mul_one]
      exact (bad h hl hh).trans (le_add_of_nonneg_left (g0 h))
  have pr : (qKern N).E k (fun h => if P h then (1 : ℝ) else 0) [] ≤
      (qKern N).pr T (fun h => ∃ t ≤ T, ¬Reg (hostGraph (h.take t)) N t (Rn N)) := by
    have take := pr_take (qKern N) hk P
    have e : (qKern N).E k (fun h => if P h then (1 : ℝ) else 0) [] = (qKern N).pr k P := by
      unfold Kern.pr
      congr 1
      funext h
      split_ifs <;> rfl
    rw [e, ← take]
    unfold Kern.pr
    refine (qKern N).E_mono fun h _ => ?_
    split_ifs with a c
    · exact le_rfl
    · obtain ⟨t, ht, q⟩ := a
      refine absurd ⟨t, ht.trans hk, ?_⟩ c
      rwa [List.take_take, min_eq_left ht] at q
    · norm_num
    · exact le_rfl
  rw [(qKern N).E_add, (qKern N).E_mul] at le
  exact le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pr.trans b.reg) K0))

end Schedules
