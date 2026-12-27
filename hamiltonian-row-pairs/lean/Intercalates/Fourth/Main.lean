module

public import Intercalates.Fourth.Generic

@[expose] public section

/-!
# `StepFourth` (lemma 11 (c))
-/

namespace Intercalates.Fourth

open Finset Equiv Filter
open Intercalates Intercalates.Cov

variable {n : ℕ} {A : Finset ℕ} {h : List (Perm (Fin n))}

theorem eventually_tail12 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 12 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20)) ≤ 1 := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 240
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(h1.comp h2).eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn
  have e : ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 240 = (n : ℝ) ^ 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]; norm_num
  simpa only [Function.comp, e] using hn

theorem vl_cfg (α : ℕ × (Fin n × Fin n)) : vl [e1 h α, e2 h α] ⊆ vset h α := by
  intro u hu
  obtain ⟨x, hx, q⟩ := mem_biUnion.1 hu
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  simp only [vs, mem_insert, mem_singleton] at q
  rcases hx with rfl | rfl <;> rcases q with rfl | rfl <;> simp [e1, e2, vset]

/-- The edges through a vertex. -/
theorem card_edges_vertex (u : Fin n ⊕ Fin n) : ((edges (hostG h)).filter fun e => u ∈ vs e).card ≤ n := by
  rcases u with c | s
  · refine le_trans (card_le_card_of_injOn (t := univ) Prod.snd (fun _ _ => mem_univ _) ?_) (by simp)
    intro a ha b hb q
    simp only [coe_filter, Set.mem_setOf_eq, vs, mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq,
      or_false] at ha hb
    exact Prod.ext (ha.2.symm.trans hb.2) q
  · refine le_trans (card_le_card_of_injOn (t := univ) Prod.fst (fun _ _ => mem_univ _) ?_) (by simp)
    intro a ha b hb q
    simp only [coe_filter, Set.mem_setOf_eq, vs, mem_insert, mem_singleton, Sum.inr.injEq, reduceCtorEq,
      false_or] at ha hb
    exact Prod.ext q (ha.2.symm.trans hb.2)

theorem sum_pow_le {ι : Type*} (S : Finset ι) (new : ι → ℕ) (x : ℝ) (x0 : 0 ≤ x) (c : ℕ) (b : ℕ → ℝ)
    (le : ∀ a ∈ S, new a ≤ c) (cnt : ∀ k ≤ c, ((S.filter fun a => new a = k).card : ℝ) ≤ b k) :
    ∑ a ∈ S, x ^ new a ≤ ∑ k ∈ range (c + 1), b k * x ^ k := by
  rw [← sum_fiberwise_of_maps_to (g := new) (t := range (c + 1))
    (fun a ha => mem_range.2 (Nat.lt_succ_of_le (le a ha)))]
  refine sum_le_sum fun k hk => ?_
  rw [sum_congr rfl (g := fun _ => x ^ k) (fun a ha => by rw [(mem_filter.1 ha).2]), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (cnt k (Nat.le_of_lt_succ (mem_range.1 hk))) (pow_nonneg x0 _)

/-- Single edges which meet few edges. -/
theorem meet_one (n0 : (0 : ℝ) < n) (P : List (Fin n × Fin n)) (lP : P.length ≤ 6) :
    (∑ e ∈ (edges (hostG h)).filter (fun e => ¬Disjoint (vl [e]) (vl P)),
      (1 / (n : ℝ)) ^ ([e].toFinset \ P.toFinset).card) ≤ 54 := by
  have x0 : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one n0.le
  set F := (edges (hostG h)).filter (fun e => ¬Disjoint (vl [e]) (vl P)) with hF
  have vlP : ((vl P).card : ℝ) ≤ 12 := by
    have := vl_card_le P
    exact_mod_cast (show (vl P).card ≤ 12 by omega)
  have r := sum_pow_le F (fun e => ([e].toFinset \ P.toFinset).card) _ x0 1
    (fun k => if k = 0 then 6 else 12 * n) (fun e _ => le_trans (card_le_card sdiff_subset) (by simp)) (by
      intro k hk
      interval_cases k
      · have s : F.filter (fun e => ([e].toFinset \ P.toFinset).card = 0) ⊆ P.toFinset := by
          intro e he
          have q := card_eq_zero.1 (mem_filter.1 he).2
          exact (sdiff_eq_empty_iff_subset.1 q) (by simp)
        rw [if_pos rfl]
        exact_mod_cast (card_le_card s).trans ((List.toFinset_card_le P).trans lP)
      · have s : F.filter (fun e => ([e].toFinset \ P.toFinset).card = 1) ⊆
            (vl P).biUnion fun u => (edges (hostG h)).filter fun e => u ∈ vs e := by
          intro e he
          obtain ⟨u, u1, u2⟩ := not_disjoint_iff.1 (mem_filter.1 (mem_filter.1 he).1).2
          refine mem_biUnion.2 ⟨u, u2, mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 he).1).1, ?_⟩⟩
          simpa [vl] using u1
        rw [if_neg one_ne_zero]
        have h1 := (card_le_card s).trans (card_biUnion_le_card_mul _ _ n fun u _ => card_edges_vertex (h := h) u)
        have h2 : ((F.filter fun e => ([e].toFinset \ P.toFinset).card = 1).card : ℝ) ≤ (vl P).card * n := by
          exact_mod_cast h1
        exact h2.trans (mul_le_mul_of_nonneg_right vlP n0.le))
  refine r.trans ?_
  rw [sum_range_succ, sum_range_one, if_pos rfl, if_neg one_ne_zero, pow_zero, pow_one]
  have : 12 * (n : ℝ) * (1 / n) = 12 := by field_simp
  linarith

/-- Configurations of two edges which meet few edges. -/
theorem meet_two (hh : Rect h) (n0 : (0 : ℝ) < n) (an : aA A h.length ≤ n) (P : List (Fin n × Fin n))
    (lP : P.length ≤ 6) :
    (∑ α ∈ (cfg A h).filter (fun α => ¬Disjoint (vl [e1 h α, e2 h α]) (vl P)),
      (1 / (n : ℝ)) ^ ([e1 h α, e2 h α].toFinset \ P.toFinset).card) ≤ 54 := by
  have x0 : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one n0.le
  set F := (cfg A h).filter (fun α => ¬Disjoint (vl [e1 h α, e2 h α]) (vl P)) with hF
  have a0 : 0 ≤ aA A h.length := aA_nonneg _ _
  have vlP : ((vl P).card : ℝ) ≤ 12 := by
    have := vl_card_le P
    exact_mod_cast (show (vl P).card ≤ 12 by omega)
  have Pc : P.toFinset.card ≤ 6 := (List.toFinset_card_le P).trans lP
  have r := sum_pow_le F (fun α => ([e1 h α, e2 h α].toFinset \ P.toFinset).card) _ x0 2
    (fun k => if k = 0 then 36 else if k = 1 then 6 * n else 12 * (n : ℝ) ^ 2)
    (fun α _ => le_trans (card_le_card sdiff_subset) (le_trans (List.toFinset_card_le _) (by simp))) (by
      intro k hk
      have ne : ∀ α ∈ F, e1 h α ≠ e2 h α := fun α hα x =>
        (apart_e12 (mem_filter.1 hα).1).1 (by rw [x])
      interval_cases k
      · rw [if_pos rfl]
        have inP : ∀ α ∈ F.filter (fun α => ([e1 h α, e2 h α].toFinset \ P.toFinset).card = 0),
            (e1 h α, e2 h α) ∈ P.toFinset ×ˢ P.toFinset := by
          intro α hα
          have q := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (mem_filter.1 hα).2)
          exact mem_product.2 ⟨q (by simp), q (by simp)⟩
        have inj : Set.InjOn (fun α => (e1 h α, e2 h α))
            ↑(F.filter fun α => ([e1 h α, e2 h α].toFinset \ P.toFinset).card = 0) := by
          intro α hα β hβ q
          have mα := (mem_filter.1 (mem_filter.1 hα).1).1
          have mβ := (mem_filter.1 (mem_filter.1 hβ).1).1
          have q1 : e1 h α = e1 h β := congrArg Prod.fst q
          have c : α.2.1 = β.2.1 := by have := congrArg Prod.fst q1; exact this
          have s : row h α.1 α.2.2 = row h β.1 α.2.2 → α.1 = β.1 := by
            intro z
            by_contra ni
            exact row_ne hh (cfg_lt mα) (cfg_lt mβ) ni _ z
          have q2 : e2 h α = e2 h β := congrArg Prod.snd q
          have d : α.2.2 = β.2.2 := by have := congrArg Prod.fst q2; exact this
          have i : α.1 = β.1 := by
            refine s ?_
            have := congrArg Prod.snd q1
            simp only [e1] at this
            rw [this, d]
          exact same_row mα mβ i (Or.inl rfl) (Or.inl q1)
        have h1 := card_le_card_of_injOn _ inP inj
        rw [card_product] at h1
        have h2 := h1.trans (Nat.mul_le_mul Pc Pc)
        exact_mod_cast h2
      · rw [if_neg one_ne_zero, if_pos rfl]
        have s : F.filter (fun α => ([e1 h α, e2 h α].toFinset \ P.toFinset).card = 1) ⊆
            P.toFinset.biUnion fun g => (cfg A h).filter fun α => g = e1 h α ∨ g = e2 h α := by
          intro α hα
          obtain ⟨m, k1⟩ := mem_filter.1 hα
          have two : [e1 h α, e2 h α].toFinset.card = 2 := by
            rw [List.toFinset_card_of_nodup (by simpa using ne α m)]; rfl
          have : ∃ g ∈ [e1 h α, e2 h α].toFinset, g ∈ P.toFinset := by
            by_contra no
            push Not at no
            rw [sdiff_eq_self_of_disjoint (disjoint_left.2 no)] at k1
            omega
          obtain ⟨g, g1, g2⟩ := this
          refine mem_biUnion.2 ⟨g, g2, mem_filter.2 ⟨(mem_filter.1 m).1, ?_⟩⟩
          simpa using g1
        have h1 : ((F.filter fun α => ([e1 h α, e2 h α].toFinset \ P.toFinset).card = 1).card : ℝ) ≤
            ∑ g ∈ P.toFinset, (((cfg A h).filter fun α => g = e1 h α ∨ g = e2 h α).card : ℝ) := by
          exact_mod_cast (card_le_card s).trans card_biUnion_le
        refine h1.trans ((sum_le_sum fun g _ => (card_edge (A := A) (h := h) g).trans an).trans ?_)
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Pc) n0.le
      · rw [if_neg (by norm_num), if_neg (by norm_num)]
        have s : F.filter (fun α => ([e1 h α, e2 h α].toFinset \ P.toFinset).card = 2) ⊆
            (vl P).biUnion fun u => (cfg A h).filter fun α => u ∈ vset h α := by
          intro α hα
          have m := (mem_filter.1 hα).1
          obtain ⟨u, u1, u2⟩ := not_disjoint_iff.1 (mem_filter.1 m).2
          exact mem_biUnion.2 ⟨u, u2, mem_filter.2 ⟨(mem_filter.1 m).1, vl_cfg α u1⟩⟩
        have h1 : ((F.filter fun α => ([e1 h α, e2 h α].toFinset \ P.toFinset).card = 2).card : ℝ) ≤
            ∑ u ∈ vl P, (((cfg A h).filter fun α => u ∈ vset h α).card : ℝ) := by
          exact_mod_cast (card_le_card s).trans card_biUnion_le
        have each : ∀ u ∈ vl P, (((cfg A h).filter fun α => u ∈ vset h α).card : ℝ) ≤ (n : ℝ) ^ 2 := by
          intro u _
          refine (card_vertex (A := A) (h := h) u).trans ?_
          rw [sq]; exact mul_le_mul_of_nonneg_right an n0.le
        refine h1.trans ((sum_le_sum each).trans ?_)
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right vlP (sq_nonneg _))
  refine r.trans ?_
  rw [sum_range_succ, sum_range_succ, sum_range_one, if_pos rfl, if_neg one_ne_zero, if_pos rfl,
    if_neg (by norm_num), if_neg (by norm_num), pow_zero, pow_one]
  have a1 : 6 * (n : ℝ) * (1 / n) = 6 := by field_simp
  have a2 : 12 * (n : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2 = 12 := by field_simp
  linarith

theorem ex_fourth_centred (ne : (matchings (hostG h)).Nonempty) (f : Perm (Fin n) → ℝ) :
    ex (hostG h) (fun σ => (f σ - ex (hostG h) f) ^ 4) ≤ 16 * ex (hostG h) (fun σ => f σ ^ 4) := by
  set m := ex (hostG h) f with hm
  have jensen : ∀ g : Perm (Fin n) → ℝ, ex (hostG h) g ^ 2 ≤ ex (hostG h) (fun σ => g σ ^ 2) := by
    intro g
    have := ex_mul_sq_le (G := hostG h) g (fun _ => 1)
    simpa only [mul_one, one_pow, ex_const ne] using this
  have m4 : m ^ 4 ≤ ex (hostG h) (fun σ => f σ ^ 4) := by
    have h1 := pow_le_pow_left₀ (sq_nonneg _) (jensen f) 2
    have h2 := jensen (fun σ => f σ ^ 2)
    have e : (fun σ => (f σ ^ 2) ^ 2) = fun σ => f σ ^ 4 := by funext σ; ring
    rw [e] at h2
    have e' : (ex (hostG h) f ^ 2) ^ 2 = m ^ 4 := by rw [hm]; ring
    linarith
  have pt : ∀ σ ∈ matchings (hostG h), (f σ - m) ^ 4 ≤ 8 * f σ ^ 4 + 8 * m ^ 4 := by
    intro σ _
    have h1 : (f σ - m) ^ 2 ≤ 2 * f σ ^ 2 + 2 * m ^ 2 := by nlinarith only [sq_nonneg (f σ + m)]
    have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h3 := sq_nonneg (f σ ^ 2 - m ^ 2)
    have e : (f σ - m) ^ 4 = ((f σ - m) ^ 2) ^ 2 := by ring
    rw [e]; nlinarith only [h2, h3]
  refine (ex_mono pt).trans ?_
  rw [ex_add, ex_const_mul, ex_const ne]
  linarith

set_option maxHeartbeats 1600000 in
theorem stepFourth : StepFourth := by
  intro hMom hReg
  obtain ⟨Cm₀, n₁, mom⟩ := hMom
  obtain ⟨n₃, big⟩ := bigOf hReg
  set Cm := max Cm₀ 0 with hCm
  have Cm0 : 0 ≤ Cm := le_max_right _ _
  obtain ⟨n₇, hn₇⟩ := eventually_atTop.1 eventually_tail12
  refine ⟨256 * (Cm * (54 + 1) ^ 4) + 1, max (max n₁ n₃) n₇, fun n hn A t ht => ?_⟩
  have b := big n (by omega)
  have s := sizes_of b ht
  obtain ⟨j0, j1, j2⟩ := s.j
  have nL := s.large
  have n0 : (0 : ℝ) < n := by linarith
  have n1 : (1 : ℝ) ≤ n := by linarith
  have tn := s.small
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  have R0 : 0 ≤ Rn n := by linarith
  set a := aA A t with ha
  have a0 : 0 ≤ a := aA_nonneg _ _
  have at' : a ≤ t := aA_le _ _
  have an : a ≤ n := by have : (0 : ℝ) ≤ t := Nat.cast_nonneg _; linarith
  set j := (n : ℝ) - t with hj
  have good : ∀ h : List (Perm (Fin n)), h.length = t → Good n h →
      ex (hostG h) (fun σ => (YA A h σ - BA A h) ^ 4) ≤ 256 * (Cm * (54 + 1) ^ 4) * ((n : ℝ) ^ 2 * Rn n) := by
    intro h len gd
    have host := isHost_of_rect gd.1
    rw [len] at host
    have tn' : 1000 * t ≤ n := by omega
    have ne' : (matchings (hostG h)).Nonempty := matchings_nonempty host (by have := b.large; omega)
    have lists : Lists h j Cm (Rn n) := by
      intro L hL ll I hI one
      have r := abs_ex_list (C := Cm) (fun H hH c I hI k k1 kI => by
        obtain ⟨r1, r2, r3⟩ := mom n (by omega) (hostG h) t host tn' H hH c I hI k k1 kI
        refine ⟨r1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
          fun x => (r2 x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
          fun x R hR hRn reg => (r3 x R hR hRn reg).trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity))⟩) L hL ll I hI one
      have reg := gd.2
      rw [len] at reg
      exact ⟨r.1, r.2.1, fun h3 => r.2.2 h3 (Rn n) R1 RN reg⟩
    set c := ((cfg A h).card : ℝ) with hc
    set Q := Qa A h j with hQ
    set L := La A h j with hL
    have aal : aA A h.length = a := by rw [len]
    have cle : c ≤ (n : ℝ) ^ 3 := by
      have := card_cfg_le (A := A) (h := h)
      rw [aal] at this
      refine this.trans ?_
      rw [pow_succ (n : ℝ) 2, mul_comm ((n : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_right an (sq_nonneg _)
    set M := Cm * (54 + 1) ^ 4 * ((n : ℝ) ^ 2 * Rn n) with hM
    have EQ4 : ex (hostG h) (fun σ => Q σ ^ 4) ≤ M := by
      have r := ex_sum_four (cfg A h) (fun α => [e1 h α, e2 h α]) (fun _ => 1) 2 (by norm_num) le_rfl
        (h := h) (j := j) Cm0 R1 lists n0 (fun _ _ => by norm_num) (fun α hα => by
          have ap := apart_e12 hα
          refine ⟨rfl, ?_, ?_⟩
          · exact List.pairwise_pair.2 ap
          · intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            exacts [e1_mem hα, e2_mem hα]) (by exact cle) (K := 54) (by norm_num)
        (fun P lP => meet_two gd.1 n0 (by rw [aal]; exact an) P lP)
      have e : (fun σ => Q σ ^ 4) = fun σ => (∑ α ∈ cfg A h, 1 * ([e1 h α, e2 h α].map fun e => me j e σ).prod) ^ 4 := by
        funext σ
        simp [hQ, Qa]
      rw [e]; exact r
    have EL4 : ex (hostG h) (fun σ => L σ ^ 4) ≤ M := by
      have weight : ∀ e ∈ edges (hostG h), |(a - cA A h e) / j| ≤ 1 := by
        intro e _
        have c1 : (cA A h e : ℝ) ≤ a := aal ▸ cA_le (A := A) (h := h) e
        have c2 : (0 : ℝ) ≤ cA A h e := Nat.cast_nonneg _
        rw [abs_of_nonneg (div_nonneg (by linarith) j0.le), div_le_one j0]
        have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
        linarith
      have r := ex_sum_four (edges (hostG h)) (fun e => [e]) (fun e => (a - cA A h e) / j) 1 one_pos (by norm_num)
        (h := h) (j := j) Cm0 R1 lists n0 weight (fun e he =>
          ⟨rfl, List.pairwise_singleton _ _, fun x hx => by rw [List.mem_singleton] at hx; rwa [hx]⟩)
        (by
          have h1 := card_le_univ (edges (hostG h))
          rw [Fintype.card_prod, Fintype.card_fin] at h1
          rw [sq]; exact_mod_cast h1) (K := 54) (by norm_num) (fun P lP => meet_one n0 P lP)
      have e : (fun σ => L σ ^ 4) =
          fun σ => (∑ e ∈ edges (hostG h), (a - cA A h e) / j * ([e].map fun e => me j e σ).prod) ^ 4 := by
        funext σ
        have q : L σ = ∑ e ∈ edges (hostG h), (a - cA A h e) / j * ([e].map fun e => me j e σ).prod := by
          have e1' : L σ = 1 / j * ∑ e ∈ edges (hostG h), (aA A h.length - cA A h e) * me j e σ := by
            rw [hL]; unfold La; rw [sum_cfg_edges (fun e => me j e σ)]
          rw [e1', aal, mul_sum]
          refine sum_congr rfl fun e _ => ?_
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
        rw [q]
      rw [e]; exact r
    have Ydec : ∀ σ ∈ matchings (hostG h), YA A h σ = c / j ^ 2 + L σ + Q σ := fun σ hσ =>
      YA_decomp (A := A) (j := j) hσ
    have Bdec : BA A h = c / j ^ 2 + ex (hostG h) L + ex (hostG h) Q := by
      unfold BA
      rw [ex_congr Ydec, ex_add, ex_add, ex_const ne']
    have pt : ∀ σ ∈ matchings (hostG h), (YA A h σ - BA A h) ^ 4 ≤
        8 * (L σ - ex (hostG h) L) ^ 4 + 8 * (Q σ - ex (hostG h) Q) ^ 4 := by
      intro σ hσ
      have e : YA A h σ - BA A h = (L σ - ex (hostG h) L) + (Q σ - ex (hostG h) Q) := by
        rw [Ydec σ hσ, Bdec]; ring
      rw [e]
      set x := L σ - ex (hostG h) L
      set y := Q σ - ex (hostG h) Q
      have h1 : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith only [sq_nonneg (x - y)]
      have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      have h3 := sq_nonneg (x ^ 2 - y ^ 2)
      have e' : (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
      rw [e']; nlinarith only [h2, h3]
    refine (ex_mono pt).trans ?_
    rw [ex_add, ex_const_mul, ex_const_mul]
    have l := ex_fourth_centred ne' L
    have q := ex_fourth_centred ne' Q
    have e : 256 * (Cm * (54 + 1) ^ 4) * ((n : ℝ) ^ 2 * Rn n) = 256 * M := by rw [hM]; ring
    rw [e]
    linarith only [l, q, EL4, EQ4]
  have bad : ∀ h : List (Perm (Fin n)), h.length = t → Rect h →
      ex (hostG h) (fun σ => (YA A h σ - BA A h) ^ 4) ≤ (n : ℝ) ^ 12 := by
    intro h len hh
    have host := isHost_of_rect hh
    rw [len] at host
    have ne' : (matchings (hostG h)).Nonempty := matchings_nonempty host (by have := b.large; omega)
    have cle : ((cfg A h).card : ℝ) ≤ (n : ℝ) ^ 3 := by
      have := card_cfg_le (A := A) (h := h)
      rw [len] at this
      refine this.trans ?_
      rw [pow_succ (n : ℝ) 2, mul_comm ((n : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_right an (sq_nonneg _)
    have Y : ∀ σ ∈ matchings (hostG h), 0 ≤ YA A h σ ∧ YA A h σ ≤ (n : ℝ) ^ 3 := by
      intro σ hσ
      rw [Y_ind hσ]
      have one : ∀ e : Fin n × Fin n, 0 ≤ me 0 e σ ∧ me 0 e σ ≤ 1 := by
        intro e; unfold me; rw [div_zero, sub_zero]; split_ifs <;> norm_num
      refine ⟨sum_nonneg fun α _ => mul_nonneg (one _).1 (one _).1, le_trans ?_ cle⟩
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun α _ => ?_).trans (le_of_eq (by
        rw [sum_const, nsmul_eq_mul, mul_one]))
      exact mul_le_one₀ (one _).2 (one _).1 (one _).2
    have B0 : 0 ≤ BA A h := by
      unfold BA
      exact div_nonneg (sum_nonneg fun σ hσ => (Y σ hσ).1) (Nat.cast_nonneg _)
    have B1 : BA A h ≤ (n : ℝ) ^ 3 := ex_le_of_le ne' fun σ hσ => (Y σ hσ).2
    refine ex_le_of_le ne' fun σ hσ => ?_
    have d : |YA A h σ - BA A h| ≤ (n : ℝ) ^ 3 := by
      obtain ⟨y0, y1⟩ := Y σ hσ
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have r := pow_le_pow_left₀ (abs_nonneg _) d 4
    have e : |YA A h σ - BA A h| ^ 4 = (YA A h σ - BA A h) ^ 4 := Even.pow_abs ⟨2, rfl⟩ _
    rw [e, ← pow_mul] at r
    exact r
  have main := E_good_le b ht (fun h => ex (hostG h) (fun σ => (YA A h σ - BA A h) ^ 4))
    (fun _ => 256 * (Cm * (54 + 1) ^ 4) * ((n : ℝ) ^ 2 * Rn n)) ((n : ℝ) ^ 12) (by positivity)
    (fun _ => by positivity) good bad
  rw [Schedules.Kern.E_const] at main
  refine main.trans ?_
  have tail := hn₇ n (by omega)
  have big1 : 1 ≤ (n : ℝ) ^ 2 * Rn n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ n1) R1
  rw [add_one_mul]
  linarith only [tail, big1]

end Intercalates.Fourth
