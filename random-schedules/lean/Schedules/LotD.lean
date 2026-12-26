module

public import Schedules.Lemma6
public import Schedules.Pattern
public import Schedules.Lemma10
public import Schedules.LotC

/-!
# Lot D: theorem 4, the number of sub-factorizations of order 4
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter
open scoped Topology

variable {N T : ℕ}

/-- Second moment of a motif, the overlapping pairs being bounded on average. -/
theorem E_motif_sq_near {ι : Type*} {r : ℕ} {I : Finset ι} {H : ι → Finset (Cons N)} (s : Sizes N T)
    (hev : Even N) (m : Motif T r I H) (r6 : r ≤ 6) {M : ℝ}
    (near : ∑ i ∈ I, ∑ i' ∈ I, (if Disjoint (H i) (H i') then 0 else prH T (H i ∪ H i')) ≤ M) :
    (qKern N).E T (fun h => ((motif I H h : ℝ) - I.card / (N : ℝ) ^ r) ^ 2) [] ≤
      400000000 / N * (I.card / (N : ℝ) ^ r) ^ 2 + M := by
  classical
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have hN0 : (0 : ℝ) < N := by linarith
  have pw : (0 : ℝ) < (N : ℝ) ^ r := pow_pos hN0 _
  set μ := (I.card : ℝ) / (N : ℝ) ^ r with hμ
  have μ0 : 0 ≤ μ := by positivity
  set δ := (100000000 : ℝ) / N with hδ
  have δ0 : 0 ≤ δ := by positivity
  have first := abs_E_motif_sub_le s hev m r6
  rw [← hμ, ← hδ] at first
  set Φ : List (Perm (Fin N)) → ℝ := fun h => (motif I H h : ℝ) with hΦ
  have expand : (qKern N).E T (fun h => Φ h ^ 2) [] = ∑ i ∈ I, ∑ i' ∈ I, prH T (H i ∪ H i') := by
    have sq' : (fun h => Φ h ^ 2) = fun h => ∑ i ∈ I, ∑ i' ∈ I,
        (if ∀ c ∈ H i ∪ H i', Holds c h then (1 : ℝ) else 0) := by
      funext h
      simp only [hΦ, motif_eq]
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
      have e : (∀ c ∈ H i ∪ H i', Holds c h) ↔ (∀ c ∈ H i, Holds c h) ∧ ∀ c ∈ H i', Holds c h := by
        constructor
        · exact fun u => ⟨fun c hc => u c (mem_union_left _ hc), fun c hc => u c (mem_union_right _ hc)⟩
        · exact fun u c hc => (mem_union.1 hc).elim (u.1 c) (u.2 c)
      by_cases a : ∀ c ∈ H i, Holds c h
      · by_cases b : ∀ c ∈ H i', Holds c h
        · rw [if_pos a, if_pos b, if_pos (e.2 ⟨a, b⟩), one_mul]
        · rw [if_pos a, if_neg b, if_neg fun q => b (e.1 q).2, mul_zero]
      · rw [if_neg a, if_neg fun q => a (e.1 q).1, zero_mul]
    rw [sq', (qKern N).E_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [(qKern N).E_sum]
    refine sum_congr rfl fun i' _ => ?_
    unfold prH Kern.pr
    congr 1
    funext h
    split_ifs <;> rfl
  have second : (qKern N).E T (fun h => Φ h ^ 2) [] ≤ (1 + δ) * μ ^ 2 + M := by
    rw [expand]
    have each : ∀ i ∈ I, ∀ i' ∈ I, prH T (H i ∪ H i') ≤
        (1 + δ) / ((N : ℝ) ^ r) ^ 2 + (if Disjoint (H i) (H i') then 0 else prH T (H i ∪ H i')) := by
      intro i hi i' hi'
      have z : (0 : ℝ) ≤ (1 + δ) / ((N : ℝ) ^ r) ^ 2 := div_nonneg (by linarith) (by positivity)
      split_ifs with d
      swap
      · linarith
      rw [add_zero]
      have rounds : ∀ c ∈ H i ∪ H i', c.1 < T := fun c hc =>
        (mem_union.1 hc).elim (m.rounds i hi c) (m.rounds i' hi' c)
      by_cases co : Compat (H i ∪ H i')
      swap
      · rw [prH_of_not_compat s hev (m.compat i hi) (m.compat i' hi') rounds co]; exact z
      have cu : (H i ∪ H i').card = r + r := by rw [card_union_of_disjoint d, m.card i hi, m.card i' hi']
      have a := (abs_le.1 (abs_prH_sub_le s hev co (by omega) (fun k => by
        rw [filter_union]
        refine (card_union_le _ _).trans ?_
        have := m.per i hi k; have := m.per i' hi' k; omega) rounds)).2
      rw [cu, ← hδ, show ((N : ℝ)) ^ (r + r) = ((N : ℝ) ^ r) ^ 2 by ring] at a
      rw [le_div_iff₀ (by positivity), mul_comm]; linarith
    refine (sum_le_sum fun i hi => sum_le_sum fun i' hi' => each i hi i' hi').trans ?_
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
    refine add_le_add (le_of_eq ?_) near
    rw [hμ]; field_simp
  have e1 : (qKern N).E T (fun h => (Φ h - μ) ^ 2) [] =
      (qKern N).E T (fun h => Φ h ^ 2) [] - 2 * μ * (qKern N).E T Φ [] + μ ^ 2 := by
    have : (fun h => (Φ h - μ) ^ 2) = fun h => (Φ h ^ 2 - 2 * μ * Φ h) + μ ^ 2 := funext fun h => by ring
    rw [this, (qKern N).E_add, (qKern N).E_sub, (qKern N).E_mul, (qKern N).E_const]
  rw [e1]
  have f := abs_le.1 first
  have m1 := mul_le_mul_of_nonneg_left f.1 (show 0 ≤ 2 * μ by positivity)
  have e2 : 400000000 / (N : ℝ) * μ ^ 2 = 4 * (δ * μ ^ 2) := by rw [hδ]; ring
  have z : 0 ≤ δ * μ ^ 2 := mul_nonneg δ0 (sq_nonneg _)
  rw [e2]
  nlinarith

/-! ## The pattern `K_4` -/

def EK : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]

def χK : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

/-- Three distinct colours whose values under `res` form the set `J`. -/
def CK (res : Fin T → ℕ) (J : Finset ℕ) (κ : Fin 3 → Fin T) : Prop := Function.Injective κ ∧ univ.image (res ∘ κ) = J

instance (res : Fin T → ℕ) (J : Finset ℕ) : DecidablePred (CK res J) := fun κ => by unfold CK; infer_instance

theorem motif_K (res : Fin T → ℕ) (J : Finset ℕ) :
    Motif T 6 (patI N T 4 3 (CK res J)) (patH (N := N) (t := T) EK χK) := by
  refine motif_pat (by norm_num) (by decide) (by decide) fun κ c e e' ne q => ?_
  have q' := c.1 q
  have dec : ∀ e e' : Fin 6, e ≠ e' → χK e = χK e' → (EK e).1 ≠ (EK e').1 ∧ (EK e).1 ≠ (EK e').2 ∧
      (EK e).2 ≠ (EK e').1 ∧ (EK e).2 ≠ (EK e').2 := by decide
  exact dec e e' ne q'

/-- Every constraint of a copy is read off its four vertices. -/
theorem mem_patH_K {p : (Fin 3 → Fin T) × (Fin 4 → Fin N)} {c : Cons N} :
    c ∈ patH (t := T) EK χK p ↔ ∃ e, ((p.1 (χK e) : ℕ), nrm (p.2 (EK e).1) (p.2 (EK e).2)) = c := by
  simp [patH]

theorem pair_of_nrm {a b c d : Fin N} (h : nrm a b = nrm c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := nrm_eq h

/-- Two copies sharing a constraint and compatible: either on the same four vertices with the same constraints,
or on two sets meeting in exactly the two ends of the common edge. -/
theorem overlap_K {res : Fin T → ℕ} {J : Finset ℕ} {p p' : (Fin 3 → Fin T) × (Fin 4 → Fin N)}
    (hp : p ∈ patI N T 4 3 (CK res J)) (hp' : p' ∈ patI N T 4 3 (CK res J))
    (co : Compat (patH (t := T) EK χK p ∪ patH (t := T) EK χK p'))
    (nd : ¬Disjoint (patH (t := T) EK χK p) (patH (t := T) EK χK p')) :
    patH (t := T) EK χK p' = patH (t := T) EK χK p ∨
      (patH (t := T) EK χK p ∪ patH (t := T) EK χK p').card = 11 := by
  classical
  set H := patH (t := T) EK χK p with hH
  set H' := patH (t := T) EK χK p' with hH'
  have m := motif_K (N := N) (T := T) res J
  have c6 : H.card = 6 := m.card p hp
  have c6' : H'.card = 6 := m.card p' hp'
  have inj : Function.Injective p.2 := by
    unfold patI at hp; rw [mem_product, mem_filter, mem_filter] at hp; exact hp.2.2
  have inj' : Function.Injective p'.2 := by
    unfold patI at hp'; rw [mem_product, mem_filter, mem_filter] at hp'; exact hp'.2.2
  by_cases one : (H ∩ H').card ≤ 1
  · right
    have pos : 0 < (H ∩ H').card := card_pos.2 (not_disjoint_iff_nonempty_inter.1 nd)
    have := card_union_add_card_inter H H'
    omega
  left
  obtain ⟨c1, h1, c2, h2, ne⟩ := one_lt_card.1 (not_le.1 one)
  obtain ⟨a1, b1⟩ := mem_inter.1 h1
  obtain ⟨a2, b2⟩ := mem_inter.1 h2
  -- the two shared edges span at least three common vertices
  have edgeV : ∀ q : (Fin 3 → Fin T) × (Fin 4 → Fin N), ∀ c ∈ patH (t := T) EK χK q,
      ∃ i j : Fin 4, i ≠ j ∧ c.2 = nrm (q.2 i) (q.2 j) := by
    intro q c hc
    obtain ⟨e, he⟩ := mem_patH_K.1 hc
    have dec : ∀ e, (EK e).1 ≠ (EK e).2 := by decide
    exact ⟨_, _, dec e, by rw [← he]⟩
  have co' := co
  have dist : c1.2 ≠ c2.2 := (co'.2 c1 (mem_union_left _ a1) c2 (mem_union_left _ a2) ne).1
  set V' := univ.image p'.2 with hV'
  set V := univ.image p.2 with hV
  have three : 3 ≤ (V ∩ V').card := by
    have sub : ∀ c, c ∈ H → c ∈ H' → verts c.2 ⊆ V ∩ V' := by
      intro c hc hc' x hx
      refine mem_inter.2 ⟨?_, ?_⟩
      · obtain ⟨i, j, -, e⟩ := edgeV p c hc
        rw [e, verts_nrm, mem_insert, mem_singleton] at hx
        rcases hx with r | r <;> exact mem_image.2 ⟨_, mem_univ _, r.symm⟩
      · obtain ⟨i, j, -, e⟩ := edgeV p' c hc'
        rw [e, verts_nrm, mem_insert, mem_singleton] at hx
        rcases hx with r | r <;> exact mem_image.2 ⟨_, mem_univ _, r.symm⟩
    have card2 : ∀ c, c ∈ H → (verts c.2).card = 2 := by
      intro c hc
      obtain ⟨i, j, ij, e⟩ := edgeV p c hc
      rw [e, verts_nrm, card_pair fun q => ij (inj q)]
    have u := card_le_card (union_subset (sub c1 a1 b1) (sub c2 a2 b2))
    by_contra lt
    have two := card2 c1 a1
    have two' := card2 c2 a2
    have eq1 : verts c1.2 = verts c1.2 ∪ verts c2.2 :=
      eq_of_subset_of_card_le subset_union_left (by omega)
    have eq2 : verts c2.2 ⊆ verts c1.2 := by rw [eq1]; exact subset_union_right
    have eq3 : verts c2.2 = verts c1.2 := eq_of_subset_of_card_le eq2 (by omega)
    obtain ⟨i, j, ij, e⟩ := edgeV p c1 a1
    obtain ⟨k, l, kl, f⟩ := edgeV p c2 a2
    refine dist ?_
    rw [e, f] at eq3 ⊢
    rw [verts_nrm, verts_nrm] at eq3
    have x1 : p.2 k ∈ ({p.2 i, p.2 j} : Finset (Fin N)) := by rw [← eq3]; exact mem_insert_self _ _
    have x2 : p.2 l ∈ ({p.2 i, p.2 j} : Finset (Fin N)) := by
      rw [← eq3]; exact mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert, mem_singleton] at x1 x2
    have sw : ∀ a b : Fin N, nrm a b = nrm b a := by
      intro a b
      unfold nrm
      rcases lt_trichotomy a b with q | q | q
      · rw [if_pos q, if_neg (not_lt.2 q.le)]
      · subst q; rfl
      · rw [if_neg (not_lt.2 q.le), if_pos q]
    have kl' : p.2 k ≠ p.2 l := fun q => kl (inj q)
    rcases x1 with r | r <;> rcases x2 with r' | r' <;> rw [r, r'] at kl' ⊢
    · exact absurd rfl kl'
    · exact sw _ _
    · exact absurd rfl kl'
  -- three common vertices force the same four vertices
  have cardV : V.card = 4 := by rw [hV, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have cardV' : V'.card = 4 := by rw [hV', card_image_of_injective _ inj', card_univ, Fintype.card_fin]
  have sub : V' ⊆ V := by
    by_contra ns
    obtain ⟨w, w1, w2⟩ := not_subset.1 ns
    obtain ⟨jw, -, ejw⟩ := mem_image.1 w1
    -- a common vertex `u`
    have ncard : (V ∩ V').card = 3 := by
      have : (V ∩ V').card ≤ 3 := by
        have s' : V ∩ V' ⊆ V'.erase w := fun x hx => mem_erase.2
          ⟨fun q => w2 (q ▸ (mem_inter.1 hx).1), (mem_inter.1 hx).2⟩
        have := card_le_card s'
        rw [card_erase_of_mem w1, cardV'] at this
        omega
      omega
    obtain ⟨u, hu⟩ : (V ∩ V').Nonempty := card_pos.1 (by omega)
    obtain ⟨uV, uV'⟩ := mem_inter.1 hu
    obtain ⟨iu', -, eu'⟩ := mem_image.1 uV'
    obtain ⟨iu, -, eu⟩ := mem_image.1 uV
    have uw : iu' ≠ jw := fun q => w2 (by rw [← ejw, ← q, eu']; exact uV)
    have edge_of : ∀ i j : Fin 4, i ≠ j → ∃ e, (EK e = (i, j) ∨ EK e = (j, i)) := by decide
    obtain ⟨e', he'⟩ := edge_of iu' jw uw
    set c' : Cons N := ((p'.1 (χK e') : ℕ), nrm (p'.2 (EK e').1) (p'.2 (EK e').2)) with hc'
    have c'H : c' ∈ H' := mem_patH_K.2 ⟨e', rfl⟩
    have c'2 : c'.2 = nrm u w := by
      rcases he' with q | q <;> simp only [hc', q, eu', ejw]
      unfold nrm
      rcases lt_trichotomy u w with r | r | r
      · rw [if_neg (not_lt.2 r.le), if_pos r]
      · subst r; rfl
      · rw [if_pos r, if_neg (not_lt.2 r.le)]
    -- the colour of `c'` is one of the colours of `p`, which already has an edge of that colour at `u`
    have colours : ∀ e : Fin 6, ∃ d : Fin 6, ((p'.1 (χK e') : ℕ) = p.1 (χK d)) ∧
        ∃ j : Fin 4, j ≠ iu ∧ (EK d = (iu, j) ∨ EK d = (j, iu)) := by
      intro _
      have allc : ∀ x ∈ univ.image p'.1, x ∈ univ.image p.1 := by
        -- the triangle of common vertices carries the three colours
        have tri : ∀ mc : Fin 3, ∃ e, χK e = mc ∧ p'.2 (EK e).1 ∈ V ∩ V' ∧ p'.2 (EK e).2 ∈ V ∩ V' := by
          intro mc
          have inV : ∀ j, j ≠ jw → p'.2 j ∈ V ∩ V' := by
            intro j jn
            have mV' : p'.2 j ∈ V' := mem_image_of_mem _ (mem_univ _)
            refine mem_inter.2 ⟨?_, mV'⟩
            by_contra nV
            have s' : V ∩ V' ⊆ (V'.erase w).erase (p'.2 j) := fun x hx => mem_erase.2
              ⟨fun q => nV (q ▸ (mem_inter.1 hx).1), mem_erase.2
                ⟨fun q => w2 (q ▸ (mem_inter.1 hx).1), (mem_inter.1 hx).2⟩⟩
            have := card_le_card s'
            rw [card_erase_of_mem (mem_erase.2 ⟨fun q => jn (inj' (q.trans ejw.symm)), mV'⟩),
              card_erase_of_mem w1, cardV'] at this
            omega
          have dec : ∀ (mc : Fin 3) (jw : Fin 4), ∃ e, χK e = mc ∧ (EK e).1 ≠ jw ∧ (EK e).2 ≠ jw := by decide
          obtain ⟨e, q, r1, r2⟩ := dec mc jw
          exact ⟨e, q, inV _ r1, inV _ r2⟩
        intro x hx
        obtain ⟨mc, -, rfl⟩ := mem_image.1 hx
        obtain ⟨e, q, m1, m2⟩ := tri mc
        -- this edge lies inside `V`, so `p` has a constraint on it, with the same round
        obtain ⟨i1, -, f1⟩ := mem_image.1 (mem_inter.1 m1).1
        obtain ⟨i2, -, f2⟩ := mem_image.1 (mem_inter.1 m2).1
        have dne : ∀ e, (EK e).1 ≠ (EK e).2 := by decide
        have i12 : i1 ≠ i2 := fun q' => dne e (inj' (by rw [← f1, ← f2, q']))
        obtain ⟨d, hd⟩ := edge_of i1 i2 i12
        have dH : ((p.1 (χK d) : ℕ), nrm (p.2 (EK d).1) (p.2 (EK d).2)) ∈ H := mem_patH_K.2 ⟨d, rfl⟩
        have eH : ((p'.1 (χK e) : ℕ), nrm (p'.2 (EK e).1) (p'.2 (EK e).2)) ∈ H' := mem_patH_K.2 ⟨e, rfl⟩
        have same : nrm (p.2 (EK d).1) (p.2 (EK d).2) = nrm (p'.2 (EK e).1) (p'.2 (EK e).2) := by
          rcases hd with q' | q' <;> simp only [q', f1, f2]
          unfold nrm
          rcases lt_trichotomy (p'.2 (EK e).1) (p'.2 (EK e).2) with r | r | r
          · rw [if_neg (not_lt.2 r.le), if_pos r]
          · rw [r]
          · rw [if_pos r, if_neg (not_lt.2 r.le)]
        have rounds : (p.1 (χK d) : ℕ) = p'.1 (χK e) := by
          by_contra nr
          have := (co.2 _ (mem_union_left _ dH) _ (mem_union_right _ eH)
            (fun q' => nr (congrArg Prod.fst q'))).1
          exact this same
        rw [← q]
        exact mem_image.2 ⟨χK d, mem_univ _, Fin.ext rounds⟩
      obtain ⟨mc, -, emc⟩ := mem_image.1 (allc _ (mem_image_of_mem p'.1 (mem_univ (χK e'))))
      have dec : ∀ (mc : Fin 3) (iu : Fin 4), ∃ d, χK d = mc ∧ ∃ j : Fin 4, j ≠ iu ∧
          (EK d = (iu, j) ∨ EK d = (j, iu)) := by decide
      obtain ⟨d, q, rest⟩ := dec mc iu
      exact ⟨d, by rw [q, emc], rest⟩
    obtain ⟨d, rd, j, jn, hd⟩ := colours e'
    have dH : ((p.1 (χK d) : ℕ), nrm (p.2 (EK d).1) (p.2 (EK d).2)) ∈ H := mem_patH_K.2 ⟨d, rfl⟩
    set c : Cons N := ((p.1 (χK d) : ℕ), nrm (p.2 (EK d).1) (p.2 (EK d).2)) with hc
    have c2' : verts c.2 = {u, p.2 j} := by
      rcases hd with q | q <;> simp only [hc, q, verts_nrm, eu]
      exact pair_comm _ _
    have pjV : p.2 j ∈ V := mem_image_of_mem _ (mem_univ _)
    have diff : c ≠ c' := by
      intro q
      have : verts c.2 = {u, w} := by rw [q, c'2, verts_nrm]
      rw [c2'] at this
      have : w ∈ ({u, p.2 j} : Finset (Fin N)) := by rw [this]; exact mem_insert_of_mem (mem_singleton_self _)
      rw [mem_insert, mem_singleton] at this
      rcases this with r | r
      · exact w2 (r ▸ uV)
      · exact w2 (r ▸ pjV)
    have ap := (co.2 c (mem_union_left _ dH) c' (mem_union_right _ c'H) diff).2 rd.symm
    rw [apart2_iff, c2', c'2, verts_nrm] at ap
    exact disjoint_left.1 ap (mem_insert_self _ _) (mem_insert_self _ _)
  have VV : V' = V := eq_of_subset_of_card_le sub (by omega)
  -- each constraint of `p'` is one of `p`
  refine eq_of_subset_of_card_le (fun c' hc' => ?_) (by omega)
  obtain ⟨i, j, ij, e⟩ := edgeV p' c' hc'
  have iV : p'.2 i ∈ V := VV ▸ mem_image_of_mem _ (mem_univ _)
  have jV : p'.2 j ∈ V := VV ▸ mem_image_of_mem _ (mem_univ _)
  obtain ⟨i1, -, f1⟩ := mem_image.1 iV
  obtain ⟨i2, -, f2⟩ := mem_image.1 jV
  have i12 : i1 ≠ i2 := fun q => ij (inj' (by rw [← f1, ← f2, q]))
  have edge_of : ∀ i j : Fin 4, i ≠ j → ∃ e, (EK e = (i, j) ∨ EK e = (j, i)) := by decide
  obtain ⟨d, hd⟩ := edge_of i1 i2 i12
  have dH : ((p.1 (χK d) : ℕ), nrm (p.2 (EK d).1) (p.2 (EK d).2)) ∈ H := mem_patH_K.2 ⟨d, rfl⟩
  set c : Cons N := ((p.1 (χK d) : ℕ), nrm (p.2 (EK d).1) (p.2 (EK d).2)) with hc
  have same : c.2 = c'.2 := by
    rw [e]
    rcases hd with q | q <;> simp only [hc, q, f1, f2]
    unfold nrm
    rcases lt_trichotomy (p'.2 i) (p'.2 j) with r | r | r
    · rw [if_neg (not_lt.2 r.le), if_pos r]
    · rw [r]
    · rw [if_pos r, if_neg (not_lt.2 r.le)]
  have : c = c' := by
    by_contra q
    exact (co.2 c (mem_union_left _ dH) c' (mem_union_right _ hc') q).1 same
  rwa [← this]

end Schedules
