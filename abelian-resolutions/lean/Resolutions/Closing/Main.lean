module

public import Resolutions.Weights.Basic
public import Groups.Closing.First

/-!
# Closing (`StepClosing : Typical → ClosingSets`, proposition 3.2)

Deterministic: two greedy steps.
-/

@[expose] public section

namespace Resolutions.ClosingP

open Finset Filter
open scoped Classical
open Groups (tt pp bb Small)
open Groups.ClosingProof (greedy_choice)

theorem large (a : ℝ) (ha : Small a) (K : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 * K + 2 ≤ n ∧
    (n : ℝ) ^ (2 / 3 : ℝ) ≤ bb a n * n ∧ bb a n ≤ pp a n ∧ 0 < bb a n * n ∧
    500 * (bb a n * n) < tt a n ^ 6 * n ∧ 2000 * (pp a n * n) < tt a n ^ 3 * n := by
  obtain ⟨a0, a1⟩ := ha
  have t0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop a0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have g : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 - 20 * a)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n1, h1⟩ := eventually_atTop.1 ((t0.eventually_lt_const (show (0 : ℝ) < 1 / 2000 by norm_num)).and
    ((g.eventually_ge_atTop 1).and (eventually_ge_atTop (2 * K + 2))))
  refine ⟨n1, fun n hn => ?_⟩
  obtain ⟨small, big, nK⟩ := h1 n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set t := tt a n with ht
  have tp : 0 < t := Real.rpow_pos_of_pos n0 _
  have tl : t < 1 / 2000 := small
  have t1 : t ≤ 1 := by linarith
  have eb : bb a n = t ^ 20 := rfl
  have ep : pp a n = t ^ 4 := rfl
  have step : ∀ (C : ℝ) (i j : ℕ), C * t < 1 → 0 ≤ C → i < j → C * t ^ j < t ^ i := by
    intro C i j h C0 ij
    have a : t ^ j ≤ t ^ (i + 1) := pow_le_pow_of_le_one tp.le t1 ij
    have b := mul_lt_mul_of_pos_left h (pow_pos tp i)
    have c : t ^ i * (C * t) = C * t ^ (i + 1) := by rw [pow_succ]; ring
    rw [c, mul_one] at b
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left a C0) b
  refine ⟨nK, ?_, ?_, by rw [eb]; positivity, ?_, ?_⟩
  · have e : bb a n * n = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 - 20 * a) := by
      have b : bb a n = (n : ℝ) ^ (-a * 20) := by
        rw [eb, ht]; unfold Groups.tt
        rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; norm_num
      have c : (n : ℝ) ^ (-a * 20) * n = (n : ℝ) ^ (-a * 20 + 1) := by
        rw [Real.rpow_add n0, Real.rpow_one]
      rw [b, c, ← Real.rpow_add n0]
      congr 1; ring
    rw [e]
    exact le_mul_of_one_le_right (by positivity) big
  · rw [eb, ep]; exact pow_le_pow_of_le_one tp.le t1 (by norm_num)
  · rw [eb, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (step 500 6 20 (by linarith) (by norm_num) (by norm_num)) n0
  · rw [ep, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (step 2000 3 4 (by linarith) (by norm_num) (by norm_num)) n0

theorem stepClosing : StepClosing := by
  intro typical a ha K
  obtain ⟨n1, typ⟩ := typical a ha K
  obtain ⟨n2, big⟩ := large a ha K
  refine ⟨max n1 n2, fun W _ _ _ ι _ _ V E U hn set => ?_⟩
  obtain ⟨d, pt, R1, valid, sizes, rich⟩ := typ W ι V E U (le_trans (le_max_left _ _) hn) set
  refine ⟨d, valid, sizes, fun Eh Vh rest => ?_⟩
  obtain ⟨nK, err, bp, bpos, room1, room2⟩ := big (Fintype.card W) (le_trans (le_max_right _ _) hn)
  set n := Fintype.card W with hn'
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set B : ℝ := bb a n * n with hB
  set P : ℝ := pp a n * n with hP
  have BP : B ≤ P := mul_le_mul_of_nonneg_right bp n0.le
  -- the excess of the points
  set ex : W → Finset ι := fun v => univ.filter fun i => v ∈ Vh i \ d.R i with hex
  have exn : ∀ v, ((ex v).card : ℝ) ≤ B := fun v => rest.excess_point v
  have exc : ∀ i, ((Vh i \ d.R i).card : ℝ) ≤ B := fun i => rest.excess_class i
  have inE : ∀ e ∈ Eh, e ∈ E := fun e he => rest.blocks.2 he
  have inV : ∀ v i, v ∈ Vh i → v ∈ V ∧ v ∉ U i := fun v i h => mem_sdiff.1 ((rest.points i).2 h)
  have degEh : ∀ v ∈ V, (deg Eh v : ℝ) ≤ 3 * P := by
    intro v hv
    have card : Fintype.card ι ≤ n := by
      have h1 := Wts.card_sub_deg set hv
      have h2 := Wts.card_adj set v
      have h3 := card_le_univ (Wts.adj E v)
      omega
    have split : ((univ.filter fun i => v ∈ Vh i).card : ℝ) ≤
        (univ.filter fun i => v ∈ d.R i).card + (ex v).card := by
      have s : (univ.filter fun i => v ∈ Vh i) ⊆ (univ.filter fun i => v ∈ d.R i) ∪ ex v := by
        intro i hi
        rw [mem_union]
        by_cases q : v ∈ d.R i
        · exact Or.inl (mem_filter.2 ⟨mem_univ _, q⟩)
        · exact Or.inr (mem_filter.2 ⟨mem_univ _, mem_sdiff.2 ⟨(mem_filter.1 hi).2, q⟩⟩)
      exact_mod_cast (card_le_card s).trans (card_union_le _ _)
    have exact' : (deg Eh v : ℝ) + (univ.filter fun i => v ∈ d.T i).card = (univ.filter fun i => v ∈ Vh i).card := by
      exact_mod_cast rest.exact v
    have size := (abs_le.1 (sizes.points v hv)).2
    have pc : pp a n * Fintype.card ι ≤ P :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast card) (by unfold Groups.pp Groups.tt; positivity)
    have := exn v
    have e : (deg Eh v : ℝ) ≤ pp a n * Fintype.card ι + (n : ℝ) ^ (2 / 3 : ℝ) + B := by linarith
    linarith
  -- step 1
  set Q1 : Finset (ι × W) := univ.filter fun r => r.2 ∈ Vh r.1 ∧ r.2 ∉ d.R r.1 with hQ1
  set C1 : ι × W → Finset (Finset W) := fun r => d.E₀.filter fun e => r.2 ∈ e ∧ pt e = r.2 ∧ e.erase r.2 ⊆ R1 r.1
    with hC1
  have perclass : ∀ i, ((Q1.filter fun r => r.1 = i).card : ℝ) ≤ B := by
    intro i
    refine le_trans ?_ (exc i)
    have : (Q1.filter fun r => r.1 = i).card ≤ (Vh i \ d.R i).card := by
      refine card_le_card_of_injOn Prod.snd (fun r hr => ?_) fun r hr r' hr' h => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hr
        obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
        rw [h2] at h3 h4
        exact mem_sdiff.2 ⟨h3, h4⟩
      · exact Prod.ext ((mem_filter.1 hr).2.trans (mem_filter.1 hr').2.symm) h
    exact_mod_cast this
  obtain ⟨f1, mem1, ok1⟩ : ∃ f : ι × W → Finset W, (∀ r ∈ Q1, f r ∈ C1 r) ∧
      ∀ r ∈ Q1, ∀ r' ∈ Q1, r ≠ r' → (f r ≠ f r' ∧ (r.1 = r'.1 → Disjoint (f r) (f r'))) := by
    refine greedy_choice C1 (fun r e r' e' => e ≠ e' ∧ (r.1 = r'.1 → Disjoint e e'))
      (fun r e r' e' h => ⟨h.1.symm, fun q => (h.2 q.symm).symm⟩) Q1 fun r hr Q' sub rQ f fm => ?_
    obtain ⟨-, rV, rR⟩ := mem_filter.1 hr
    obtain ⟨vV, vU⟩ := inV _ _ rV
    set bad1 := (ex r.2).image fun j => f (j, r.2) with hb1
    set bad2 := (Q'.filter fun r' => r'.1 = r.1).biUnion fun r' =>
      (f r').biUnion fun u => (C1 r).filter fun e => u ∈ e ∧ u ≠ r.2 with hb2
    have sub' : ((C1 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → Disjoint e (f r')))) ⊆
        bad1 ∪ bad2 := by
      intro e he
      obtain ⟨eC, r', r'Q, h⟩ := mem_filter.1 he
      obtain ⟨eE, ev, ept, eR⟩ := mem_filter.1 eC
      obtain ⟨-, rV', rR'⟩ := mem_filter.1 (sub r'Q)
      obtain ⟨-, fv, fpt, fR⟩ := mem_filter.1 (fm r' r'Q)
      have ne : r' ≠ r := fun q => rQ (q ▸ r'Q)
      rw [mem_union]
      by_cases same : e = f r'
      · left
        have vv : r.2 = r'.2 := by rw [← ept, same, fpt]
        refine mem_image.2 ⟨r'.1, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [vv]; exact mem_sdiff.2 ⟨rV', rR'⟩
        · rw [vv, same]
      right
      have h' : r.1 = r'.1 ∧ ¬Disjoint e (f r') := by
        by_contra c
        exact h ⟨same, fun q => by_contra fun nd => c ⟨q, nd⟩⟩
      obtain ⟨cl, nd⟩ := h'
      obtain ⟨u, ue, uf⟩ := not_disjoint_iff.1 nd
      have uv : u ≠ r.2 := by
        intro q
        rw [q] at uf
        by_cases w : r.2 = r'.2
        · exact ne (Prod.ext cl.symm w.symm)
        have : r.2 ∈ R1 r'.1 := fR (mem_erase.2 ⟨w, uf⟩)
        rw [← cl] at this
        exact rR (rich.sub _ this)
      exact mem_biUnion.2 ⟨r', mem_filter.2 ⟨r'Q, cl.symm⟩, mem_biUnion.2 ⟨u, uf, mem_filter.2 ⟨eC, ue, uv⟩⟩⟩
    have c1 : (bad1.card : ℝ) ≤ B := (show (_ : ℝ) ≤ ((ex r.2).card : ℝ) by
      exact_mod_cast card_image_le).trans (exn _)
    have c2 : (bad2.card : ℝ) ≤ 3 * B := by
      have one : ∀ r' ∈ Q'.filter (fun r' => r'.1 = r.1),
          ((f r').biUnion fun u => (C1 r).filter fun e => u ∈ e ∧ u ≠ r.2).card ≤ 3 := by
        intro r' hr'
        have r'Q := (mem_filter.1 hr').1
        have fE : f r' ∈ E := inE _ (rest.blocks.1 (mem_filter.1 (fm r' r'Q)).1)
        have c3 := (set.sys.triple _ fE).2.1
        refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 1) fun u _ => ?_).trans ?_)
        swap
        · rw [sum_const, smul_eq_mul, mul_one, c3]
        refine card_le_one.2 fun x hx y hy => ?_
        obtain ⟨xC, ux, uv⟩ := mem_filter.1 hx
        obtain ⟨yC, uy, -⟩ := mem_filter.1 hy
        have xE := inE _ (rest.blocks.1 (mem_filter.1 xC).1)
        have yE := inE _ (rest.blocks.1 (mem_filter.1 yC).1)
        exact Wts.block_eq set xE yE uv ux (mem_filter.1 xC).2.1 uy (mem_filter.1 yC).2.1
      have h := card_biUnion_le.trans (sum_le_sum one)
      rw [sum_const, smul_eq_mul] at h
      have h' : (bad2.card : ℝ) ≤ (Q'.filter fun r' => r'.1 = r.1).card * 3 := by exact_mod_cast h
      have q : ((Q'.filter fun r' => r'.1 = r.1).card : ℝ) ≤ B := by
        refine le_trans ?_ (perclass r.1)
        exact_mod_cast card_le_card (filter_subset_filter _ sub)
      linarith
    have dd := rich.first r.1 r.2 (mem_sdiff.2 ⟨vV, vU⟩)
    have tot : (((C1 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → Disjoint e (f r')))).card : ℝ)
        ≤ 4 * B := by
      have h := (card_le_card sub').trans (card_union_le _ _)
      have h' : (((C1 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → Disjoint e (f r')))).card : ℝ)
          ≤ bad1.card + bad2.card := by exact_mod_cast h
      linarith
    have dd' : tt a n ^ 6 * n / 100 ≤ ((C1 r).card : ℝ) := dd
    have : (((C1 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → Disjoint e (f r')))).card : ℝ)
        < (C1 r).card := by linarith
    exact_mod_cast this
  -- step 2
  set Q2 : Finset (Finset W) := Eh \ Q1.image f1 with hQ2
  set C2 : Finset W → Finset ι := fun e => univ.filter fun i => e ⊆ d.R i \ R1 i with hC2
  have ne2 : Q2.Nonempty → Nonempty ι := by
    rintro ⟨e, he⟩
    have eE := inE e (mem_sdiff.1 he).1
    have c := rich.second e eE
    have p : (0 : ℝ) < tt a n ^ 3 * n / 100 := by
      have : 0 < tt a n := Real.rpow_pos_of_pos n0 _
      positivity
    obtain ⟨i, -⟩ := card_pos.1 (show 0 < (C2 e).card by exact_mod_cast lt_of_lt_of_le p c)
    exact ⟨i⟩
  obtain ⟨f2, mem2, ok2⟩ : ∃ f : {e // e ∈ Q2} → ι, (∀ e, f e ∈ C2 e.1) ∧
      ∀ e e' : {e // e ∈ Q2}, e ≠ e' → f e = f e' → Disjoint e.1 e'.1 := by
    rcases Q2.eq_empty_or_nonempty with q | q
    · exact ⟨fun e => absurd e.2 (by simp [q]), fun e => absurd e.2 (by simp [q]), fun e => absurd e.2 (by simp [q])⟩
    have := ne2 q
    obtain ⟨f, fm, fo⟩ : ∃ f : Finset W → ι, (∀ e ∈ Q2, f e ∈ C2 e) ∧
        ∀ e ∈ Q2, ∀ e' ∈ Q2, e ≠ e' → (f e = f e' → Disjoint e e') := by
      refine greedy_choice C2 (fun e i e' i' => i = i' → Disjoint e e')
        (fun e i e' i' h q => (h q.symm).symm) Q2 fun e he Q' sub _ f _ => ?_
      have eE := inE e (mem_sdiff.1 he).1
      have bad : ((C2 e).filter fun i => ∃ e' ∈ Q', ¬(i = f e' → Disjoint e e')) ⊆
          e.biUnion fun v => (Eh.filter fun t => v ∈ t).image f := by
        intro i hi
        obtain ⟨-, e', e'Q, h⟩ := mem_filter.1 hi
        rw [Classical.not_imp] at h
        obtain ⟨q, nd⟩ := h
        obtain ⟨v, ve, ve'⟩ := not_disjoint_iff.1 nd
        exact mem_biUnion.2 ⟨v, ve, mem_image.2 ⟨e', mem_filter.2 ⟨(mem_sdiff.1 (sub e'Q)).1, ve'⟩, q.symm⟩⟩
      have b : (((C2 e).filter fun i => ∃ e' ∈ Q', ¬(i = f e' → Disjoint e e')).card : ℝ) ≤ 9 * P := by
        have h := (card_le_card bad).trans (card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le))
        have h' : (((C2 e).filter fun i => ∃ e' ∈ Q', ¬(i = f e' → Disjoint e e')).card : ℝ) ≤
            ∑ v ∈ e, (deg Eh v : ℝ) := by
          have : ((∑ v ∈ e, (Eh.filter fun t => v ∈ t).card : ℕ) : ℝ) = ∑ v ∈ e, (deg Eh v : ℝ) := by
            rw [Nat.cast_sum]; rfl
          rw [← this]; exact_mod_cast h
        obtain ⟨esub, c3, -⟩ := set.sys.triple e eE
        refine h'.trans ((sum_le_sum fun v hv => degEh v (esub hv)).trans (le_of_eq ?_))
        rw [sum_const, c3]; simp; ring
      have c := rich.second e eE
      have c' : tt a n ^ 3 * n / 100 ≤ ((C2 e).card : ℝ) := c
      have : (((C2 e).filter fun i => ∃ e' ∈ Q', ¬(i = f e' → Disjoint e e')).card : ℝ) < (C2 e).card := by
        linarith
      have t := (Nat.cast_lt (α := ℝ)).1 this
      convert t
    exact ⟨fun e => f e.1, fun e => fm e.1 e.2, fun e e' ne h =>
      fo e.1 e.2 e'.1 e'.2 (fun q => ne (Subtype.ext q)) h⟩
  -- the classes
  set F1 : ι → Finset (Finset W) := fun i => (Q1.filter fun r => r.1 = i).image f1 with hF1
  set F2 : ι → Finset (Finset W) := fun i => (univ.filter fun e : {e // e ∈ Q2} => f2 e = i).image Subtype.val
    with hF2
  set F : ι → Finset (Finset W) := fun i => F1 i ∪ F2 i with hF
  have d1 : ∀ i e, e ∈ F1 i → ∃ r ∈ Q1, r.1 = i ∧ f1 r = e ∧ r.2 ∈ e ∧ r.2 ∈ Vh i ∧ r.2 ∉ d.R i ∧
      e.erase r.2 ⊆ R1 i ∧ e ∈ Eh := by
    intro i e h
    obtain ⟨r, hr, q⟩ := mem_image.1 h
    obtain ⟨rQ, ri⟩ := mem_filter.1 hr
    obtain ⟨-, rV, rR⟩ := mem_filter.1 rQ
    obtain ⟨eE, ev, -, eR⟩ := mem_filter.1 (mem1 r rQ)
    rw [q] at eE ev eR
    rw [ri] at rV rR eR
    exact ⟨r, rQ, ri, q, ev, rV, rR, eR, rest.blocks.1 eE⟩
  have d2 : ∀ i e, e ∈ F2 i → e ∈ Eh ∧ e ⊆ d.R i \ R1 i ∧ e ∉ Q1.image f1 ∧ ∃ h : e ∈ Q2, f2 ⟨e, h⟩ = i := by
    intro i e h
    obtain ⟨x, hx, q⟩ := mem_image.1 h
    have xi := (mem_filter.1 hx).2
    have m := (mem_filter.1 (mem2 x)).2
    rw [xi] at m
    subst q
    exact ⟨(mem_sdiff.1 x.2).1, m, (mem_sdiff.1 x.2).2, x.2, xi⟩
  have inVh : ∀ i, ∀ e ∈ F i, e ⊆ Vh i := by
    intro i e he v hv
    rcases mem_union.1 he with h | h
    · obtain ⟨r, -, -, -, -, rV, -, eR, -⟩ := d1 i e h
      by_cases q : v = r.2
      · rw [q]; exact rV
      · exact (rest.points i).1 (rich.sub i (eR (mem_erase.2 ⟨q, hv⟩)))
    · exact (rest.points i).1 (mem_sdiff.1 ((d2 i e h).2.1 hv)).1
  have cross : ∀ i e e', e ∈ F1 i → e' ∈ F2 i → Disjoint e e' := by
    intro i e e' h h'
    refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨r, -, -, -, -, -, rR, eR, -⟩ := d1 i e h
    have a := mem_sdiff.1 ((d2 i e' h').2.1 hv')
    by_cases q : v = r.2
    · rw [q] at a; exact rR a.1
    · exact a.2 (eR (mem_erase.2 ⟨q, hv⟩))
  have apart : ∀ i, ∀ e ∈ F i, ∀ e' ∈ F i, ∀ v, v ∈ e → v ∈ e' → e = e' := by
    intro i e he e' he' v hv hv'
    rcases mem_union.1 he with h | h <;> rcases mem_union.1 he' with h' | h'
    · obtain ⟨r, rQ, ri, q, -⟩ := d1 i e h
      obtain ⟨r', rQ', ri', q', -⟩ := d1 i e' h'
      by_cases x : r = r'
      · rw [← q, ← q', x]
      have := (ok1 r rQ r' rQ' x).2 (ri.trans ri'.symm)
      rw [q, q'] at this
      exact absurd hv' (disjoint_left.1 this hv)
    · exact absurd hv' (disjoint_left.1 (cross i e e' h h') hv)
    · exact absurd hv (disjoint_left.1 (cross i e' e h' h) hv')
    · by_contra ne
      obtain ⟨-, -, -, hq, fq⟩ := d2 i e h
      obtain ⟨-, -, -, hq', fq'⟩ := d2 i e' h'
      have := ok2 ⟨e, hq⟩ ⟨e', hq'⟩ (fun x => ne (congrArg Subtype.val x)) (fq.trans fq'.symm)
      exact absurd hv' (disjoint_left.1 this hv)
  have matching : ∀ i, Matching (F i) := by
    intro i v
    unfold Resolutions.deg
    refine card_le_one.2 fun e he e' he' => ?_
    obtain ⟨a1, a2⟩ := mem_filter.1 he
    obtain ⟨b1, b2⟩ := mem_filter.1 he'
    exact apart i e a1 e' b1 v a2 b2
  refine ⟨F, fun e => ⟨fun he => ?_, ?_⟩, fun i j ij => ?_, matching, fun i v hv => ?_, fun i v hv => ?_⟩
  · by_cases q : e ∈ Q1.image f1
    · obtain ⟨r, rQ, x⟩ := mem_image.1 q
      exact ⟨r.1, mem_union_left _ (mem_image.2 ⟨r, mem_filter.2 ⟨rQ, rfl⟩, x⟩)⟩
    have eQ : e ∈ Q2 := mem_sdiff.2 ⟨he, q⟩
    exact ⟨f2 ⟨e, eQ⟩, mem_union_right _ (mem_image.2 ⟨⟨e, eQ⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩)⟩
  · rintro ⟨i, hi⟩
    rcases mem_union.1 hi with h | h
    · obtain ⟨_, _, _, _, _, _, _, _, x⟩ := d1 i e h
      exact x
    · exact (d2 i e h).1
  · refine disjoint_left.2 fun e hi hj => ?_
    rcases mem_union.1 hi with h | h <;> rcases mem_union.1 hj with h' | h'
    · obtain ⟨r, rQ, ri, q, -⟩ := d1 i e h
      obtain ⟨r', rQ', ri', q', -⟩ := d1 j e h'
      have x : r ≠ r' := fun x => ij (ri.symm.trans ((congrArg Prod.fst x).trans ri'))
      exact (ok1 r rQ r' rQ' x).1 (q.trans q'.symm)
    · obtain ⟨r, rQ, -, q, -⟩ := d1 i e h
      exact (d2 j e h').2.2.1 (mem_image.2 ⟨r, rQ, q⟩)
    · obtain ⟨r, rQ, -, q, -⟩ := d1 j e h'
      exact (d2 i e h).2.2.1 (mem_image.2 ⟨r, rQ, q⟩)
    · obtain ⟨-, -, -, hq, fq⟩ := d2 i e h
      obtain ⟨-, -, -, hq', fq'⟩ := d2 j e h'
      exact ij (fq.symm.trans fq')
  · unfold Resolutions.deg
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e he x
    exact hv (inVh i e he x)
  · obtain ⟨vV, vR⟩ := mem_sdiff.1 hv
    refine le_antisymm (matching i v) (card_pos.2 ?_)
    have q : (i, v) ∈ Q1 := mem_filter.2 ⟨mem_univ _, vV, vR⟩
    have m := (mem_filter.1 (mem1 _ q)).2
    exact ⟨f1 (i, v), mem_filter.2 ⟨mem_union_left _ (mem_image.2 ⟨(i, v), mem_filter.2 ⟨q, rfl⟩, rfl⟩), m.1⟩⟩

end Resolutions.ClosingP
