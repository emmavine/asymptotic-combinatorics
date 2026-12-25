module

public import BoundedDegree.Local.Cumulants.Forms

@[expose] public section

/-!
# The merged cumulant `∑_τ (-1)^l κ(τ,s)` (the substituted model), and its small values
-/

namespace BoundedDegree.Local

open Finset Complex BoundedDegree.Cum BoundedDegree

noncomputable section

variable {n v j a N : ℕ}

/-- The pairs of the links. -/
def qof (s : Fin n × Fin 2 → Fin v) : Fin n → Sym2 (Fin v) := fun i => s(s (i, 0), s (i, 1))

/-- The adjacency condition for the links of `T`. -/
def VA (q : Fin n → Sym2 (Fin v)) (T : Finset (Fin n)) : Prop :=
  (∀ i ∈ T, ¬(q i).IsDiag) ∧ ∀ i ∈ T, ∀ k ∈ T, q i = q k → i = k

instance (q : Fin n → Sym2 (Fin v)) (T : Finset (Fin n)) : Decidable (VA q T) := by
  unfold VA; infer_instance

/-- The coefficient of the merged links. -/
def cZ (q : Fin n → Sym2 (Fin v)) (B : Finset (Fin n)) : ℤ :=
  ∑ T ∈ B.powerset, (-1) ^ (B \ T).card * if VA q T then 1 else 0

/-- The degree of a vertex. -/
def dq (q : Fin n → Sym2 (Fin v)) (B : Finset (Fin n)) (u : Fin v) : ℕ :=
  ∑ i ∈ B, if q i = s(u, u) then 2 else if u ∈ q i then 1 else 0

def mq (m : ℕ → ℂ) (q : Fin n → Sym2 (Fin v)) (B : Finset (Fin n)) : ℂ :=
  cZ q B * ∏ u, m (dq q B u)

lemma mq_empty {m : ℕ → ℂ} (h0 : m 0 = 1) (q : Fin n → Sym2 (Fin v)) : mq m q ∅ = 1 := by
  have : VA q ∅ := ⟨fun i hi => absurd hi (notMem_empty i), fun i hi => absurd hi (notMem_empty i)⟩
  simp [mq, cZ, dq, h0, filter_singleton, this]

lemma dg_eq_dq (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) (B : Finset (Fin n)) (u : Fin v) :
    dg (fun i => Sum.inl (lk τ s i)) B u = dq (qof s) B u := by
  unfold dg dq
  refine sum_congr rfl fun i _ => ?_
  have h : vtx (Sum.inl (lk τ s i) : Item (Fin v)) = {s (i, 0), s (i, 1)} := rfl
  rw [h]
  simp only [qof, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, Sym2.eq_iff,
    Sym2.mem_iff]
  by_cases h0 : u = s (i, 0) <;> by_cases h1 : u = s (i, 1) <;> simp [h0, h1, eq_comm] <;> aesop

lemma valid_links (s : Fin n × Fin 2 → Fin v) (T B : Finset (Fin n)) :
    Valid (B.val.map fun i => (Sum.inl (lk (fun i => decide (i ∈ T)) s i) : Item (Fin v)))
      ↔ VA (qof s) (T ∩ B) := by
  have h : (B.val.map fun i => (Sum.inl (lk (fun i => decide (i ∈ T)) s i) : Item (Fin v))).bind apair
      = (T ∩ B).val.map (qof s) := by
    rw [Multiset.bind_map]
    have h2 : ∀ i : Fin n, apair (Sum.inl (lk (fun i => decide (i ∈ T)) s i) : Item (Fin v))
        = if i ∈ T then {qof s i} else 0 := by
      intro i
      by_cases hi : i ∈ T <;> simp [apair, lk, qof, hi]
    simp only [h2]
    have h3 : ∀ U : Multiset (Fin n), (U.bind fun i => if i ∈ T then {qof s i} else 0)
        = (U.filter (· ∈ T)).map (qof s) := by
      intro U
      induction U using Multiset.induction_on with
      | empty => simp
      | cons i U ih =>
        rw [Multiset.cons_bind, ih, Multiset.filter_cons]
        split_ifs <;> simp
    rw [h3]
    congr 1
    rw [← filter_val, filter_mem_eq_inter, inter_comm]
  unfold Valid VA
  rw [h, Multiset.nodup_map_iff_inj_on (T ∩ B).nodup, and_comm]
  refine and_congr ?_ Iff.rfl
  simp only [Multiset.mem_map, mem_val, mem_inter, forall_exists_index, and_imp]
  exact ⟨fun h i a b => h _ i a b rfl, fun h e i a b he => he ▸ h i a b⟩

lemma sign_ncst (τ : Fin n → Bool) :
    ncst τ = (univ \ univ.filter fun i => τ i = true).card := by
  unfold ncst
  congr 1
  ext i
  simp

open scoped Classical in
/-- **The substituted model.** -/
theorem merged {m : ℕ → ℂ} (h0 : m 0 = 1) (s : Fin n × Fin 2 → Fin v) (hn : 0 < n) :
    ∑ τ : Fin n → Bool, (-1 : ℂ) ^ ncst τ * kap m (fun i => Sum.inl (lk τ s i))
      = cum (mq m (qof s)) univ := by
  set it : Finset (Fin n) → Fin n → Item (Fin v) := fun T i =>
    Sum.inl (lk (fun i => decide (i ∈ T)) s i) with hit
  set M : Finset (Fin n) → Finset (Fin n) → ℂ := fun T B => Mf (momS m) (it T) B with hM
  set w : Finset (Fin n) → Finset (Fin n) → ℂ := fun T B => (-1) ^ (B \ T).card with hw
  have hMv : ∀ T B, M T B = if VA (qof s) (T ∩ B) then ∏ u, m (dq (qof s) B u) else 0 := by
    intro T B
    simp only [hM]
    rw [Mf_momS]
    refine if_congr (valid_links s T B) (prod_congr rfl fun u _ => by rw [← dg_eq_dq]) rfl
  have h := cum_sum_types M w (by
      have : VA (qof s) ∅ := ⟨fun i hi => absurd hi (notMem_empty i), fun i hi => absurd hi (notMem_empty i)⟩
      rw [hMv, inter_empty, if_pos this]
      simp [dq, h0])
    (by simp [hw]) (fun T B => by rw [hMv, hMv, inter_assoc, inter_self]) (fun B t T1 T2 hB h1 h2 => by
      simp only [hw]
      rw [← pow_add, ← card_union_of_disjoint]
      · congr 2
        ext i
        have a1 : i ∈ T1 → i ∈ B := fun h => h1 h
        have a2 : i ∈ T2 → i ∈ t \ B := fun h => h2 h
        have a3 : i ∈ B → i ∈ t := fun h => hB h
        simp only [mem_sdiff, mem_union] at a2 ⊢
        tauto
      · exact disjoint_of_subset_left sdiff_subset
          (disjoint_of_subset_right sdiff_subset disjoint_sdiff))
    univ ⟨⟨0, hn⟩, mem_univ _⟩
  have e1 : (fun B => ∑ T ∈ B.powerset, w T B * M T B) = mq m (qof s) := by
    funext B
    unfold mq cZ
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun T hT => ?_
    rw [hMv, inter_eq_left.2 (mem_powerset.1 hT)]
    simp only [hw]
    split_ifs <;> simp
  rw [e1] at h
  rw [← h]
  refine sum_bij' (fun τ _ => univ.filter fun i => τ i = true) (fun T _ => fun i => decide (i ∈ T))
    (fun _ _ => mem_powerset.2 (subset_univ _)) (fun _ _ => mem_univ _) (fun τ _ => by
      funext i; simp) (fun T _ => by ext i; simp) fun τ _ => ?_
  have e2 : it (univ.filter fun i => τ i = true) = fun i => Sum.inl (lk τ s i) := by
    funext i
    simp [hit, lk]
  simp only [hw, hM, e2, ← sign_ncst]
  rfl

/-! ## Vanishing and the two decompositions -/

/-- `B` contains a non-loop link whose pair it carries only once. -/
def Sng (q : Fin n → Sym2 (Fin v)) (B : Finset (Fin n)) : Prop :=
  ∃ k ∈ B, ¬(q k).IsDiag ∧ ∀ k' ∈ B, q k' = q k → k' = k

instance (q : Fin n → Sym2 (Fin v)) (B : Finset (Fin n)) : Decidable (Sng q B) := by
  unfold Sng; infer_instance

lemma cZ_single {q : Fin n → Sym2 (Fin v)} {B : Finset (Fin n)} {k : Fin n} (hk : k ∈ B)
    (hd : ¬(q k).IsDiag) (hu : ∀ k' ∈ B, q k' = q k → k' = k) : cZ q B = 0 := by
  unfold cZ
  have hB : B = insert k (B.erase k) := (insert_erase hk).symm
  rw [hB, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun T hT => ?_
  rw [mem_powerset] at hT
  have hkT : k ∉ T := fun h => notMem_erase k B (hT h)
  have hV : VA q (insert k T) ↔ VA q T := by
    constructor
    · exact fun h => ⟨fun i hi => h.1 i (mem_insert_of_mem hi),
        fun i hi l hl => h.2 i (mem_insert_of_mem hi) l (mem_insert_of_mem hl)⟩
    · intro h
      refine ⟨fun i hi => ?_, fun i hi l hl he => ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        exacts [hd, h.1 i hi]
      · have key : ∀ x ∈ T, q x = q k → False := fun x hx hxk =>
          hkT ((hu x (mem_of_mem_erase (hT hx)) hxk) ▸ hx)
        rcases mem_insert.1 hi with hik | hi <;> rcases mem_insert.1 hl with hlk' | hl
        · rw [hik, hlk']
        · exact (key l hl (he.symm.trans (by rw [hik]))).elim
        · exact (key i hi (he.trans (by rw [hlk']))).elim
        · exact h.2 i hi l hl he
  have hc : (insert k (B.erase k) \ T).card = (insert k (B.erase k) \ insert k T).card + 1 := by
    have e : insert k (B.erase k) \ T = insert k (insert k (B.erase k) \ insert k T) := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [hkT]
      · simp [hik]
    rw [e, card_insert_of_notMem (by simp)]
  rw [if_congr hV rfl rfl, hc, pow_succ]
  ring

lemma cum_sng {m : ℕ → ℂ} {q : Fin n → Sym2 (Fin v)} {B : Finset (Fin n)} (h : Sng q B) :
    cum (mq m q) B = 0 ∧ mq m q B = 0 := by
  obtain ⟨k, hk, hd, hu⟩ := h
  have hz : mq m q B = 0 := by
    rw [mq, cZ_single hk hd hu, Int.cast_zero, zero_mul]
  refine ⟨?_, hz⟩
  by_contra hc
  have := of_cum_ne_zero (mq m q) (fun C => C ⊆ B → k ∉ C) (fun C hC hCB hkC => hC (by
      rw [mq, cZ_single hkC hd fun k' hk' => hu k' (hCB hk'), Int.cast_zero, zero_mul]))
    (fun C D _ hC hD hsub hkm => by
      rcases mem_union.1 hkm with h | h
      · exact hC (subset_union_left.trans hsub) h
      · exact hD (subset_union_right.trans hsub) h) B hc
  exact this subset_rfl hk

lemma cum_one {m : ℕ → ℂ} {q : Fin n → Sym2 (Fin v)} {s : Finset (Fin n)} (hs : s.Nonempty)
    (h : ∀ B ⊆ s, B.Nonempty → B ≠ s → Sng q B ∨ Sng q (s \ B)) : cum (mq m q) s = mq m q s := by
  refine cum_eq_moment _ _ hs fun B hB hne hBs => ?_
  rcases h B hB hne hBs with h1 | h1
  · rw [(cum_sng h1).1, zero_mul]
  · rw [(cum_sng h1).2, mul_zero]

lemma cum_two {m : ℕ → ℂ} (h0 : m 0 = 1) {q : Fin n → Sym2 (Fin v)} {J : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ J) (hJ : J ≠ univ)
    (h1 : ∀ B : Finset (Fin n), i ∈ B → B ≠ J → B ≠ univ → Sng q B ∨ Sng q (univ \ B))
    (h2 : ∀ B ⊆ J, B.Nonempty → B ≠ J → Sng q B ∨ Sng q (J \ B)) :
    cum (mq m q) univ = mq m q univ - mq m q J * mq m q (univ \ J) := by
  have h := cum_rec (mq m q) (mq_empty h0 q) univ i (mem_univ i)
  have hsub : ({J, univ} : Finset (Finset (Fin n))) ⊆ pt univ i := by
    intro B hB
    rw [mem_insert, mem_singleton] at hB
    rw [mem_pt]
    rcases hB with rfl | rfl
    exacts [⟨subset_univ _, hi⟩, ⟨subset_rfl, mem_univ _⟩]
  rw [← sum_subset hsub, sum_pair hJ, sdiff_self, bot_eq_empty, mq_empty h0, mul_one,
    cum_one ⟨i, hi⟩ h2] at h
  · linear_combination -h
  · intro B hB hB'
    rw [mem_insert, mem_singleton, not_or] at hB'
    rcases h1 B (mem_pt.1 hB).2 hB'.1 hB'.2 with h | h
    · rw [(cum_sng h).1, zero_mul]
    · rw [(cum_sng h).2, mul_zero]

/-! ## Connectivity on the pairs -/

/-- The links connect all vertices. -/
def Cq (q : Fin n → Sym2 (Fin v)) : Prop :=
  ∀ P : Finset (Fin v), (∀ i, ∀ x ∈ q i, ∀ y ∈ q i, x ∈ P → y ∈ P) → P.Nonempty → P = univ

instance (q : Fin n → Sym2 (Fin v)) : Decidable (Cq q) := by
  unfold Cq; infer_instance

/-- Every vertex is on a link. -/
def Cov (q : Fin n → Sym2 (Fin v)) : Prop := ∀ u, ∃ i, u ∈ q i

instance (q : Fin n → Sym2 (Fin v)) : Decidable (Cov q) := by
  unfold Cov; infer_instance

lemma cov_qof (s : Fin n × Fin 2 → Fin v) : Cov (qof s) ↔ Function.Surjective s := by
  constructor
  · intro h u
    obtain ⟨i, hi⟩ := h u
    rcases Sym2.mem_iff.1 hi with h | h
    exacts [⟨(i, 0), h.symm⟩, ⟨(i, 1), h.symm⟩]
  · intro h u
    obtain ⟨⟨i, b⟩, hib⟩ := h u
    refine ⟨i, Sym2.mem_iff.2 ?_⟩
    fin_cases b
    exacts [Or.inl hib.symm, Or.inr hib.symm]

/-- A non-zero merged cumulant comes from a connected shape. -/
lemma cq_of_cum {m : ℕ → ℂ} (h0 : m 0 = 1) {s : Fin n × Fin 2 → Fin v} (hs : Function.Surjective s)
    (hn : 0 < n) (h : cum (mq m (qof s)) univ ≠ 0) : Cq (qof s) := by
  rw [← merged h0 s hn] at h
  obtain ⟨τ, _, hτ⟩ := exists_ne_zero_of_sum_ne_zero h
  have hk := right_ne_zero_of_mul hτ
  have hk' : kap m (items τ s (Fin.elim0 : Fin 0 → Fin v)) ≠ 0 := by
    have := kap_equiv h0 (items τ s (Fin.elim0 : Fin 0 → Fin v)) (Equiv.sumEmpty (Fin n) (Fin 0)).symm
    rw [← this]
    exact hk
  intro P hP hne
  obtain ⟨u0, hu0⟩ := hne
  refine eq_univ_of_forall (closed_eq_univ h0 hs hk' (· ∈ P) (fun i => ?_) ⟨u0, hu0⟩)
  exact ⟨fun h => hP i _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _) h,
    fun h => hP i _ (Sym2.mem_mk_right _ _) _ (Sym2.mem_mk_left _ _) h⟩

/-- The number of labellings of a list of pairs. -/
def wq (q : Fin n → Sym2 (Fin v)) : ℕ := ∏ i, if (q i).IsDiag then 1 else 2

lemma card_mk_fiber (e : Sym2 (Fin v)) :
    (univ.filter fun p : Fin v × Fin v => s(p.1, p.2) = e).card = if e.IsDiag then 1 else 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    have : (univ.filter fun p : Fin v × Fin v => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
      ext ⟨p, q⟩
      simp [Sym2.eq_iff]
    rw [this]
    simp only [Sym2.mk_isDiag_iff]
    split_ifs with h
    · subst h; simp
    · rw [card_pair]
      simp [h]

/-- Shapes summed through their pairs. -/
lemma sum_shapes_q (F : (Fin n → Sym2 (Fin v)) → ℂ) :
    ∑ s ∈ shapes n v, F (qof s)
      = ∑ q ∈ univ.filter (fun q : Fin n → Sym2 (Fin v) => Cov q), (wq q : ℂ) * F q := by
  have h1 : ∑ s ∈ shapes n v, F (qof s)
      = ∑ g ∈ univ.filter (fun g : Fin n → Fin v × Fin v => Cov fun i => s((g i).1, (g i).2)),
          F (fun i => s((g i).1, (g i).2)) := by
    refine sum_bij' (fun s _ => fun i => (s (i, 0), s (i, 1)))
      (fun g _ => fun p => if p.2 = 0 then (g p.1).1 else (g p.1).2) ?_ ?_ ?_ ?_ fun s _ => rfl
    · intro s hs
      exact mem_filter.2 ⟨mem_univ _, (cov_qof s).2 (mem_filter.1 hs).2⟩
    · intro g hg
      refine mem_filter.2 ⟨mem_univ _, (cov_qof _).1 ?_⟩
      have e : qof (fun p : Fin n × Fin 2 => if p.2 = 0 then (g p.1).1 else (g p.1).2)
          = fun i => s((g i).1, (g i).2) := funext fun i => by simp [qof]
      rw [e]
      exact (mem_filter.1 hg).2
    · intro s _
      funext p
      obtain ⟨i, b⟩ := p
      fin_cases b <;> rfl
    · intro g _
      funext i
      simp
  rw [h1, ← sum_fiberwise_of_maps_to (g := fun g : Fin n → Fin v × Fin v => fun i => s((g i).1, (g i).2))
    (t := univ.filter fun q : Fin n → Sym2 (Fin v) => Cov q)
    (fun g hg => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2⟩)]
  refine sum_congr rfl fun q hq => ?_
  have hfib : ((univ.filter fun g : Fin n → Fin v × Fin v => Cov fun i => s((g i).1, (g i).2)).filter
        fun g => (fun i => s((g i).1, (g i).2)) = q)
      = Fintype.piFinset fun i => univ.filter fun p : Fin v × Fin v => s(p.1, p.2) = q i := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, h⟩ i
      exact congrFun h i
    · intro h
      have e : (fun i => s((g i).1, (g i).2)) = q := funext h
      exact ⟨e ▸ (mem_filter.1 hq).2, e⟩
  rw [sum_congr rfl (g := fun _ => F q) fun g hg => by rw [(mem_filter.1 hg).2], sum_const, hfib,
    Fintype.card_piFinset, nsmul_eq_mul]
  congr 2
  exact prod_congr rfl fun i _ => card_mk_fiber (q i)

/-- The degrees of all vertices. -/
def degsq (q : Fin n → Sym2 (Fin v)) (B : Finset (Fin n)) : Multiset ℕ := univ.val.map (dq q B)

lemma mq_eq (m : ℕ → ℂ) (q : Fin n → Sym2 (Fin v)) (B : Finset (Fin n)) {c : ℤ} {d : Multiset ℕ}
    (hc : cZ q B = c) (hd : degsq q B = d) : mq m q B = c * (d.map m).prod := by
  rw [mq, hc, ← hd, degsq, Multiset.map_map]
  rfl

/-- The sum of the merged cumulants over the shapes. -/
def Emg (m : ℕ → ℂ) (n v : ℕ) : ℂ := ∑ s ∈ shapes n v, cum (mq m (qof s)) univ

lemma Emg_q (m : ℕ → ℂ) : Emg m n v
    = ∑ q ∈ univ.filter (fun q : Fin n → Sym2 (Fin v) => Cov q), (wq q : ℂ) * cum (mq m q) univ :=
  sum_shapes_q (fun q => cum (mq m q) univ)

/-- A non-zero cumulant needs every non-loop pair twice: `2(v-1) ≤ n`. -/
lemma two_le_of_cum {m : ℕ → ℂ} (h0 : m 0 = 1) {s : Fin n × Fin 2 → Fin v}
    (hs : Function.Surjective s) (hn : 0 < n) (hv : 0 < v) (h : cum (mq m (qof s)) univ ≠ 0) :
    2 * v ≤ n + 2 := by
  have hns : ¬Sng (qof s) univ := fun hc => h (cum_sng hc).1
  have hc := cq_of_cum h0 hs hn h
  have : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  -- the distinct non-loop pairs connect the vertices
  set E : Finset (Sym2 (Fin v)) := (univ.image (qof s)).filter fun e => ¬e.IsDiag with hE
  set H : SimpleGraph (Fin v) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin v))) with hH
  have hHc : H.Connected := by
    refine ⟨fun x y => ?_⟩
    have := hc (univ.filter fun z => H.Reachable x z) (fun i z hz w hw hzP => ?_)
      ⟨x, mem_filter.2 ⟨mem_univ _, .refl x⟩⟩
    · exact (mem_filter.1 (this ▸ mem_univ y)).2
    have hzr := (mem_filter.1 hzP).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases eq_or_ne z w with rfl | hne
    · exact hzr
    have e : qof s i = s(z, w) := (Sym2.mem_and_mem_iff hne).1 ⟨hz, hw⟩
    refine hzr.trans (SimpleGraph.Adj.reachable ?_)
    rw [hH, SimpleGraph.fromEdgeSet_adj, mem_coe, hE, mem_filter, mem_image]
    exact ⟨⟨⟨i, mem_univ _, e⟩, by simpa using hne⟩, hne⟩
  have h1 : v ≤ E.card + 1 := by
    have h2 := hHc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h2
    refine h2.trans (Nat.add_le_add_right ?_ 1)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (finite_toSet _)
    rw [hH, SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  have h3 : ∑ _e ∈ E, 2 ≤ ∑ e ∈ E, (univ.filter fun i => qof s i = e).card := by
    refine sum_le_sum fun e he => ?_
    rw [hE, mem_filter, mem_image] at he
    obtain ⟨⟨i, _, hi⟩, hd⟩ := he
    by_contra hlt
    refine hns ⟨i, mem_univ _, hi ▸ hd, fun k _ hk => ?_⟩
    have hle : (univ.filter fun i => qof s i = e).card ≤ 1 := by omega
    exact card_le_one.1 hle k (mem_filter.2 ⟨mem_univ _, hk.trans hi⟩) i (mem_filter.2 ⟨mem_univ _, hi⟩)
  have h4 : ∑ e ∈ E, (univ.filter fun i => qof s i = e).card ≤ n := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans (by simp)
  rw [sum_const, smul_eq_mul] at h3
  omega

lemma Emg_zero {m : ℕ → ℂ} (h0 : m 0 = 1) (hn : 0 < n) (hv : 0 < v) (h : n + 2 < 2 * v) :
    Emg m n v = 0 := by
  refine sum_eq_zero fun s hs => ?_
  by_contra hc
  have := two_le_of_cum h0 (mem_filter.1 hs).2 hn hv hc
  omega

/-! ## The small values -/

/-- The merged cumulant of a disconnected shape vanishes. -/
lemma cum_of_not_cq {m : ℕ → ℂ} (h0 : m 0 = 1) (hn : 0 < n) {q : Fin n → Sym2 (Fin v)} (hq : Cov q)
    (h : ¬Cq q) : cum (mq m q) univ = 0 := by
  have : ∀ i, ∃ p : Fin v × Fin v, s(p.1, p.2) = q i := by
    intro i
    induction q i using Sym2.ind with
    | _ x y => exact ⟨(x, y), rfl⟩
  choose g hg using this
  set s : Fin n × Fin 2 → Fin v := fun p => if p.2 = 0 then (g p.1).1 else (g p.1).2 with hs
  have e : qof s = q := funext fun i => by simpa [qof, hs] using hg i
  by_contra hc
  rw [← e] at hc h hq
  exact h (cq_of_cum h0 ((cov_qof s).1 hq) hn hc)

/-- Sum over the pairs when the cumulant takes the values `X` on `P1` and `Y` on `P2`. -/
lemma Emg_of {m : ℕ → ℂ} (P1 P2 : (Fin n → Sym2 (Fin v)) → Prop) [DecidablePred P1] [DecidablePred P2]
    (X Y : ℂ) (h : ∀ q, Cov q → cum (mq m q) univ = if P1 q then X else if P2 q then Y else 0)
    {c1 c2 : ℕ} (h1 : ∑ q ∈ univ.filter (fun q => Cov q ∧ P1 q), wq q = c1)
    (h2 : ∑ q ∈ univ.filter (fun q => Cov q ∧ ¬P1 q ∧ P2 q), wq q = c2) :
    Emg m n v = c1 * X + c2 * Y := by
  rw [Emg_q, ← h1, ← h2, Nat.cast_sum, Nat.cast_sum, sum_mul, sum_mul]
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hc : Cov q
  · rw [if_pos hc, h q hc]
    by_cases p1 : P1 q <;> by_cases p2 : P2 q <;> simp [hc, p1, p2]
  · simp [hc]

lemma E11 {m : ℕ → ℂ} : Emg m 1 1 = -m 2 := by
  have h : ∀ q : Fin 1 → Sym2 (Fin 1), (∀ B ⊆ univ, B.Nonempty → B ≠ univ → Sng q B ∨ Sng q (univ \ B))
      ∧ cZ q univ = -1 ∧ degsq q univ = {2} := by decide +kernel
  have key : ∀ q : Fin 1 → Sym2 (Fin 1), Cov q →
      cum (mq m q) univ = if True then -m 2 else if False then 0 else 0 := by
    intro q _
    rw [if_pos trivial, cum_one univ_nonempty (h q).1, mq_eq m q univ (h q).2.1 (h q).2.2]
    simp
  rw [Emg_of (fun _ => True) (fun _ => False) _ 0 key (c1 := 1) (c2 := 0) (by decide +kernel)
    (by decide +kernel)]
  simp

lemma E22 {m : ℕ → ℂ} (h0 : m 0 = 1) : Emg m 2 2 = -(4 * m 2 ^ 2) := by
  have h : ∀ q : Fin 2 → Sym2 (Fin 2), Cov q →
      (q 0 = q 1 ∧ ¬(q 0).IsDiag → (∀ B ⊆ univ, B.Nonempty → B ≠ univ → Sng q B ∨ Sng q (univ \ B))
        ∧ cZ q univ = -1 ∧ degsq q univ = {2, 2})
      ∧ (¬(q 0 = q 1 ∧ ¬(q 0).IsDiag) → Sng q univ ∨ ¬Cq q) := by decide +kernel
  have key : ∀ q : Fin 2 → Sym2 (Fin 2), Cov q →
      cum (mq m q) univ = if q 0 = q 1 ∧ ¬(q 0).IsDiag then -(m 2 ^ 2) else if False then 0 else 0 := by
    intro q hq
    split_ifs with hp hf
    · have := (h q hq).1 hp
      rw [cum_one univ_nonempty this.1, mq_eq m q univ this.2.1 this.2.2]
      simp [pow_two]
    · exact hf.elim
    · rcases (h q hq).2 hp with h1 | h1
      · exact (cum_sng h1).1
      · exact cum_of_not_cq h0 two_pos hq h1
  rw [Emg_of (fun q => q 0 = q 1 ∧ ¬(q 0).IsDiag) (fun _ => False) _ 0 key (c1 := 4) (c2 := 0)
    (by decide +kernel) (by decide +kernel)]
  push_cast; ring

lemma E21 {m : ℕ → ℂ} (h0 : m 0 = 1) : Emg m 2 1 = m 4 - m 2 ^ 2 := by
  have h : ∀ q : Fin 2 → Sym2 (Fin 1),
      (∀ B : Finset (Fin 2), 0 ∈ B → B ≠ {0} → B ≠ univ → Sng q B ∨ Sng q (univ \ B))
      ∧ (∀ B ⊆ ({0} : Finset (Fin 2)), B.Nonempty → B ≠ {0} → Sng q B ∨ Sng q ({0} \ B))
      ∧ cZ q univ = 1 ∧ degsq q univ = {4} ∧ cZ q {0} = -1 ∧ degsq q {0} = {2}
      ∧ cZ q (univ \ {0}) = -1 ∧ degsq q (univ \ {0}) = {2} := by decide +kernel
  have key : ∀ q : Fin 2 → Sym2 (Fin 1), Cov q →
      cum (mq m q) univ = if True then m 4 - m 2 ^ 2 else if False then 0 else 0 := by
    intro q _
    obtain ⟨h1, h2, c1, d1, c2, d2, c3, d3⟩ := h q
    rw [if_pos trivial, cum_two h0 (mem_singleton_self 0) (by decide) h1 h2, mq_eq m q _ c1 d1,
      mq_eq m q _ c2 d2, mq_eq m q _ c3 d3]
    simp [pow_two]
  rw [Emg_of (fun _ => True) (fun _ => False) _ 0 key (c1 := 1) (c2 := 0) (by decide +kernel)
    (by decide +kernel)]
  simp

/-- Three parallel links. -/
def A32 (q : Fin 3 → Sym2 (Fin 2)) : Prop := q 0 = q 1 ∧ q 1 = q 2 ∧ ¬(q 0).IsDiag
/-- A loop and two parallel links. -/
def B32 (q : Fin 3 → Sym2 (Fin 2)) : Prop :=
  ∃ l : Fin 3, (q l).IsDiag ∧ ∀ i k : Fin 3, i ≠ l → k ≠ l → ¬(q i).IsDiag ∧ q i = q k
/-- Two double links. -/
def A43 (q : Fin 4 → Sym2 (Fin 3)) : Prop :=
  (∀ i, ¬(q i).IsDiag) ∧ (∀ i, (univ.filter fun k => q k = q i).card = 2)

instance : DecidablePred A32 := fun q => by unfold A32; infer_instance
instance : DecidablePred B32 := fun q => by unfold B32; infer_instance
instance : DecidablePred A43 := fun q => by unfold A43; infer_instance

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma E32 {m : ℕ → ℂ} (h0 : m 0 = 1) (h1m : m 1 = 0) :
    Emg m 3 2 = 8 * (2 * m 3 ^ 2) + 24 * (m 4 * m 2 - m 2 ^ 3) := by
  have hA : ∀ q : Fin 3 → Sym2 (Fin 2), Cov q → A32 q →
      (∀ B ⊆ univ, B.Nonempty → B ≠ univ → Sng q B ∨ Sng q (univ \ B) ∨ B.card = 2 ∨ B.card = 1)
      ∧ (∀ B ⊆ univ, B.card = 1 → Sng q B)
      ∧ cZ q univ = 2 ∧ degsq q univ = {3, 3} := by
    decide +kernel
  have hB : ∀ q : Fin 3 → Sym2 (Fin 2), Cov q → B32 q → ¬A32 q → ∀ l : Fin 3, (q l).IsDiag →
      ∀ i : Fin 3, i ≠ l →
        (∀ B : Finset (Fin 3), i ∈ B → B ≠ univ.erase l → B ≠ univ → Sng q B ∨ Sng q (univ \ B))
        ∧ (∀ B ⊆ univ.erase l, B.Nonempty → B ≠ univ.erase l → Sng q B ∨ Sng q (univ.erase l \ B))
        ∧ cZ q univ = 1 ∧ degsq q univ = {4, 2} ∧ cZ q (univ.erase l) = -1
        ∧ degsq q (univ.erase l) = {2, 2} ∧ cZ q (univ \ univ.erase l) = -1
        ∧ degsq q (univ \ univ.erase l) = {2, 0} := by
    decide +kernel
  have hC : ∀ q : Fin 3 → Sym2 (Fin 2), Cov q → ¬A32 q → ¬B32 q → Sng q univ ∨ ¬Cq q := by
    decide +kernel
  have key : ∀ q : Fin 3 → Sym2 (Fin 2), Cov q → cum (mq m q) univ
      = if A32 q then 2 * m 3 ^ 2 else if B32 q then m 4 * m 2 - m 2 ^ 3 else 0 := by
    intro q hq
    split_ifs with p1 p2
    · obtain ⟨g1, g2, c1, d1⟩ := hA q hq p1
      have hz : ∀ B ⊆ (univ : Finset (Fin 3)), B.card = 1 → cum (mq m q) B = 0 ∧ mq m q B = 0 :=
        fun B hB hc => cum_sng (g2 B hB hc)
      rw [cum_eq_moment _ _ univ_nonempty, mq_eq m q univ c1 d1]
      · simp [pow_two]
      intro B hB hne hBu
      rcases g1 B hB hne hBu with h | h | h | h
      · rw [(cum_sng h).1, zero_mul]
      · rw [(cum_sng h).2, mul_zero]
      · have : (univ \ B).card = 1 := by
          rw [card_sdiff_of_subset hB, h]; rfl
        rw [(hz _ sdiff_subset this).2, mul_zero]
      · rw [(hz B hB h).1, zero_mul]
    · obtain ⟨l, hl, hrest⟩ := p2
      obtain ⟨i, hil⟩ : ∃ i : Fin 3, i ≠ l := exists_ne l
      obtain ⟨h1, h2, c1, d1, c2, d2, c3, d3⟩ := hB q hq ⟨l, hl, hrest⟩ p1 l hl i hil
      have hJ : univ.erase l ≠ (univ : Finset (Fin 3)) := fun h =>
        notMem_erase l univ (h.symm ▸ mem_univ l)
      rw [cum_two h0 (mem_erase.2 ⟨hil, mem_univ _⟩) hJ h1 h2, mq_eq m q _ c1 d1, mq_eq m q _ c2 d2,
        mq_eq m q _ c3 d3]
      simp [h0]
      ring
    · rcases hC q hq p1 p2 with h1 | h1
      · exact (cum_sng h1).1
      · exact cum_of_not_cq h0 (by norm_num) hq h1
  rw [Emg_of A32 B32 _ _ key (c1 := 8) (c2 := 24) (by decide +kernel)
    (by decide +kernel)]
  push_cast; ring

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma E43 {m : ℕ → ℂ} (h0 : m 0 = 1) : Emg m 4 3 = 288 * (m 4 * m 2 ^ 2 - m 2 ^ 4) := by
  have hA : ∀ q : Fin 4 → Sym2 (Fin 3), Cov q → A43 q →
      (∀ B : Finset (Fin 4), 0 ∈ B → B ≠ univ.filter (fun k => q k = q 0) → B ≠ univ →
          Sng q B ∨ Sng q (univ \ B))
      ∧ (∀ B ⊆ univ.filter (fun k => q k = q 0), B.Nonempty → B ≠ univ.filter (fun k => q k = q 0) →
          Sng q B ∨ Sng q ((univ.filter fun k => q k = q 0) \ B))
      ∧ cZ q univ = 1 ∧ degsq q univ = {4, 2, 2}
      ∧ cZ q (univ.filter fun k => q k = q 0) = -1
      ∧ degsq q (univ.filter fun k => q k = q 0) = {2, 2, 0}
      ∧ cZ q (univ \ univ.filter fun k => q k = q 0) = -1
      ∧ degsq q (univ \ univ.filter fun k => q k = q 0) = {2, 2, 0}
      ∧ univ.filter (fun k => q k = q 0) ≠ univ := by
    decide +kernel
  have hC : ∀ q : Fin 4 → Sym2 (Fin 3), Cov q → ¬A43 q → Sng q univ ∨ ¬Cq q := by
    decide +kernel
  have key : ∀ q : Fin 4 → Sym2 (Fin 3), Cov q → cum (mq m q) univ
      = if A43 q then m 4 * m 2 ^ 2 - m 2 ^ 4 else if False then 0 else 0 := by
    intro q hq
    split_ifs with p1 hf
    · obtain ⟨h1, h2, c1, d1, c2, d2, c3, d3, hJ⟩ := hA q hq p1
      rw [cum_two h0 (J := univ.filter fun k => q k = q 0) (i := 0) (mem_filter.2 ⟨mem_univ _, rfl⟩) hJ h1 h2, mq_eq m q _ c1 d1,
        mq_eq m q _ c2 d2, mq_eq m q _ c3 d3]
      simp [h0]
      ring
    · exact hf.elim
    · rcases hC q hq p1 with h1 | h1
      · exact (cum_sng h1).1
      · exact cum_of_not_cq h0 (by norm_num) hq h1
  rw [Emg_of A43 (fun _ => False) _ 0 key (c1 := 288) (c2 := 0) (by decide +kernel)
    (by decide +kernel)]
  push_cast; ring

end

end BoundedDegree.Local
