module

public import HyperTours.Prob.EdgeSums

/-!
# Lemma 4.2: the fractional completion
-/

@[expose] public section

open Finset Filter Topology

namespace HyperTours

open Cyc

variable {d : ℕ}

namespace Flow

variable (R : Finset (Sym2 (Cube d)))

/-- The good directions of the edge `(x, i)`. -/
noncomputable def good (x : Cube d) (i : Fin d) : Finset (Fin d) :=
  univ.filter fun j => j ≠ i ∧ flipAt j x ∉ vertsOf R ∧ flipAt j (flipAt i x) ∉ vertsOf R

/-- The share of the reserved edge `(x, i)`. -/
noncomputable def w (x : Cube d) (i : Fin d) : ℝ :=
  if s(x, flipAt i x) ∈ R then (1 - 2 / d) / #(good R x i) else 0

noncomputable def out (x : Cube d) (j : Fin d) : ℝ := ∑ i, if j ∈ good R x i then w R x i else 0

noncomputable def inn (x : Cube d) (k : Fin d) : ℝ :=
  ∑ j, if x ∉ vertsOf R ∧ flipAt k x ∉ vertsOf R ∧ j ≠ k then w R (flipAt j x) k else 0

noncomputable def psiD (x : Cube d) (k : Fin d) : ℝ :=
  if s(x, flipAt k x) ∈ R then 0
  else 2 / d - out R x k - out R (flipAt k x) k + inn R x k

lemma edge_flip (x : Cube d) (i : Fin d) :
    s(flipAt i x, flipAt i (flipAt i x)) = s(x, flipAt i x) := by
  rw [flipAt_flipAt, Sym2.eq_swap]

lemma w_flip (x : Cube d) (i : Fin d) : w R (flipAt i x) i = w R x i := by
  have h : good R (flipAt i x) i = good R x i := by
    unfold good
    refine filter_congr fun j _ => ?_
    rw [flipAt_flipAt]; tauto
  unfold w
  rw [edge_flip, h]

lemma psiD_flip (x : Cube d) (k : Fin d) : psiD R (flipAt k x) k = psiD R x k := by
  have h : inn R (flipAt k x) k = inn R x k := by
    unfold inn
    refine sum_congr rfl fun j _ => ?_
    rw [flipAt_flipAt, flipAt_comm j k, w_flip]
    exact if_congr (by tauto) rfl rfl
  unfold psiD
  rw [edge_flip, flipAt_flipAt, h]
  split_ifs
  · rfl
  · ring

open Classical in
noncomputable def psi (e : Sym2 (Cube d)) : ℝ :=
  if h : ∃ p : Cube d × Fin d, e = s(p.1, flipAt p.2 p.1) then
    psiD R h.choose.1 h.choose.2 else 0

lemma psi_eq (x : Cube d) (k : Fin d) : psi R s(x, flipAt k x) = psiD R x k := by
  have h : ∃ p : Cube d × Fin d, s(x, flipAt k x) = s(p.1, flipAt p.2 p.1) := ⟨(x, k), rfl⟩
  unfold psi
  rw [dif_pos h]
  have hc := h.choose_spec
  generalize h.choose = q at hc
  obtain ⟨y, j⟩ := q
  rcases Sym2.eq_iff.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2 ⊢
    subst h1
    rw [flipAt_inj h2]
  · simp only at h1 h2 ⊢
    have h3 : flipAt j x = flipAt k x := by
      have h4 : flipAt j x = y := by rw [h1, flipAt_flipAt]
      exact h4.trans h2.symm
    have hj : j = k := flipAt_inj h3
    have hy : y = flipAt k x := by rw [h1, hj, flipAt_flipAt]
    rw [hy, hj, psiD_flip]

/-! ## Properties -/

variable {R} {P : Params}

lemma mem_vertsOf_of {x : Cube d} {i : Fin d} (h : s(x, flipAt i x) ∈ R) : x ∈ vertsOf R :=
  mem_filter.2 ⟨mem_univ _, _, h, Sym2.mem_mk_left _ _⟩

lemma exists_dir (hR : Admissible P d R) {x : Cube d} (hx : x ∈ vertsOf R) :
    ∃ i, s(x, flipAt i x) ∈ R ∧ ∀ j, s(x, flipAt j x) ∈ R → j = i := by
  obtain ⟨-, e, he, hxe⟩ := mem_filter.1 hx
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxe
  obtain ⟨i, hi⟩ := (adj_iff_update x y).1 (hR.edges _ he)
  have hy : y = flipAt i x := hi
  rw [hy] at he
  refine ⟨i, he, fun j hj => flipAt_inj (x := x) ?_⟩
  have := card_le_one.1 (hR.matching x) _ (mem_filter.2 ⟨hj, Sym2.mem_mk_left _ _⟩)
    _ (mem_filter.2 ⟨he, Sym2.mem_mk_left _ _⟩)
  exact Sym2.congr_right.1 this

lemma w_eq_zero {x : Cube d} (hx : x ∉ vertsOf R) (i : Fin d) : w R x i = 0 :=
  if_neg fun h => hx (mem_vertsOf_of h)

lemma card_good (hR : Admissible P d R) {x : Cube d} {i : Fin d} (hi : s(x, flipAt i x) ∈ R)
    (hd : 6 * (d:ℝ) ^ P.ν + 3 ≤ d) : 2 * (d:ℝ) / 3 ≤ #(good R x i) := by
  have hbad : ∀ y : Cube d, (#{j | flipAt j y ∈ vertsOf R} : ℝ) ≤ (d:ℝ) ^ P.ν := by
    intro y
    refine le_trans (Nat.cast_le.2 ?_) (hR.near y)
    refine card_le_card_of_injOn (fun j => flipAt j y) (fun j hj => ?_) fun j _ j' _ h => ?_
    · rw [mem_coe, mem_filter] at hj
      rw [mem_coe, mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨(adj_iff_update _ _).2 ⟨j, rfl⟩, hj.2⟩
    · exact flipAt_inj h
  have hsub : (univ : Finset (Fin d)) ⊆ good R x i ∪ ({i} ∪
      (({j | flipAt j x ∈ vertsOf R} : Finset (Fin d))
        ∪ ({j | flipAt j (flipAt i x) ∈ vertsOf R} : Finset (Fin d)))) := by
    intro j _
    simp only [good, mem_union, mem_filter, mem_univ, true_and, mem_singleton]
    tauto
  have h := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
  rw [card_univ, Fintype.card_fin, card_singleton] at h
  have h' : (d:ℝ) ≤ #(good R x i) + (1 + (#{j | flipAt j x ∈ vertsOf R}
      + #{j | flipAt j (flipAt i x) ∈ vertsOf R})) := by exact_mod_cast h
  have h1 := hbad x
  have h2 := hbad (flipAt i x)
  linarith

variable (hR : Admissible P d R) (hd : 6 * (d:ℝ) ^ P.ν + 3 ≤ d)

include hR hd

lemma d_ge : (3:ℝ) ≤ d := by
  have := Real.rpow_nonneg (Nat.cast_nonneg d) P.ν
  linarith

lemma w_bounds (x : Cube d) (i : Fin d) : 0 ≤ w R x i ∧ w R x i ≤ 3 / (2 * d) := by
  have hd3 := d_ge hR hd
  have hd0 : (0:ℝ) < d := by linarith
  unfold w
  split_ifs with h
  · have hg := card_good hR h hd
    have hg0 : (0:ℝ) < #(good R x i) := lt_of_lt_of_le (by positivity) hg
    have h1 : 0 ≤ 1 - 2 / (d:ℝ) := by
      rw [sub_nonneg, div_le_one hd0]; linarith
    refine ⟨div_nonneg h1 hg0.le, ?_⟩
    have h2 : 1 - 2 / (d:ℝ) ≤ 1 := sub_le_self _ (by positivity)
    refine (div_le_div_of_nonneg_right h2 hg0.le).trans ?_
    refine (one_div_le_one_div_of_le (by positivity) hg).trans_eq ?_
    field_simp
  · exact ⟨le_rfl, by positivity⟩

lemma out_eq {x : Cube d} {i0 : Fin d} (hi : s(x, flipAt i0 x) ∈ R)
    (huniq : ∀ j, s(x, flipAt j x) ∈ R → j = i0) (j : Fin d) :
    out R x j = if j ∈ good R x i0 then w R x i0 else 0 := by
  unfold out
  refine sum_eq_single i0 (fun i _ hne => ?_) fun h => absurd (mem_univ _) h
  have : w R x i = 0 := if_neg fun h => hne (huniq _ h)
  rw [this, ite_self]

lemma out_zero {x : Cube d} (hx : x ∉ vertsOf R) (j : Fin d) : out R x j = 0 :=
  sum_eq_zero fun i _ => by rw [w_eq_zero hx, ite_self]

lemma out_bounds (x : Cube d) (j : Fin d) : 0 ≤ out R x j ∧ out R x j ≤ 3 / (2 * d) := by
  by_cases hx : x ∈ vertsOf R
  · obtain ⟨i0, hi, huniq⟩ := exists_dir hR hx
    rw [out_eq hR hd hi huniq]
    have h := w_bounds hR hd x i0
    split_ifs
    exacts [h, ⟨le_rfl, h.1.trans h.2⟩]
  · rw [out_zero hR hd hx]
    exact ⟨le_rfl, by positivity⟩

/-- The sum of the shares given out at a vertex. -/
lemma sum_out (x : Cube d) : ∑ j, out R x j = if x ∈ vertsOf R then 1 - 2 / (d:ℝ) else 0 := by
  have hd3 := d_ge hR hd
  split_ifs with hx
  · obtain ⟨i0, hi, huniq⟩ := exists_dir hR hx
    simp only [out_eq hR hd hi huniq]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    unfold w
    rw [if_pos hi]
    have hg := card_good hR hi hd
    have : (#(good R x i0) : ℝ) ≠ 0 := by
      have : (0:ℝ) < #(good R x i0) := lt_of_lt_of_le (by positivity) hg
      exact this.ne'
    field_simp
  · exact sum_eq_zero fun j _ => out_zero hR hd hx j

lemma inn_nonneg (x : Cube d) (k : Fin d) : 0 ≤ inn R x k :=
  sum_nonneg fun j _ => by
    split_ifs
    exacts [(w_bounds hR hd _ _).1, le_rfl]

lemma inn_le {x : Cube d} {k : Fin d} : inn R x k ≤ P.J * (3 / (2 * d)) := by
  have hpar := hR.par s(x, flipAt k x) ((adj_iff_update _ _).2 ⟨k, rfl⟩)
  set S : Finset (Fin d) := univ.filter fun j => j ≠ k ∧ s(flipAt j x, flipAt k (flipAt j x)) ∈ R
    with hS
  have hSc : #S ≤ P.J := by
    refine le_trans ?_ hpar
    refine card_le_card_of_injOn (fun j => Sym2.map (flipAt j) s(x, flipAt k x))
      (fun j hj => ?_) fun j hj j' hj' h => ?_
    · rw [mem_coe, hS, mem_filter] at hj
      have e : Sym2.map (flipAt j) s(x, flipAt k x) = s(flipAt j x, flipAt k (flipAt j x)) := by
        rw [Sym2.map_mk, flipAt_comm]
      beta_reduce
      rw [mem_coe, mem_inter, e]
      refine ⟨mem_erase.2 ⟨fun h' => ?_, mem_image.2 ⟨j, mem_univ _, e⟩⟩, hj.2.2⟩
      rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact flipAt_ne _ _ h1
      · exact hj.2.1 (flipAt_inj h1)
    · rw [mem_coe, hS, mem_filter] at hj hj'
      simp only [Sym2.map_mk] at h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact flipAt_inj h1
      · have h2 := congrFun h1 k
        rw [flipAt_apply, flipAt_apply, flipAt_apply, if_neg (Ne.symm hj.2.1), if_pos rfl,
          if_neg (Ne.symm hj'.2.1)] at h2
        revert h2; cases x k <;> simp
  have h1 : inn R x k ≤ ∑ j ∈ S, 3 / (2 * (d:ℝ)) := by
    rw [hS, sum_filter]
    unfold inn
    refine sum_le_sum fun j _ => ?_
    have hb := w_bounds hR hd (flipAt j x) k
    by_cases c : j ≠ k ∧ s(flipAt j x, flipAt k (flipAt j x)) ∈ R
    · rw [if_pos c]
      split_ifs
      exacts [hb.2, by positivity]
    · rw [if_neg c]
      split_ifs with c'
      · exact le_of_eq (if_neg fun h => c ⟨c'.2.2, h⟩)
      · exact le_rfl
  refine h1.trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hSc) (by positivity)

lemma psiD_bounds {x : Cube d} {k : Fin d} (h : s(x, flipAt k x) ∉ R) :
    1 / (2 * d) ≤ psiD R x k ∧ psiD R x k ≤ (2 + 2 * P.J) / d := by
  have hd3 := d_ge hR hd
  have hd0 : (0:ℝ) < d := by linarith
  have h1 := out_bounds hR hd x k
  have h2 := out_bounds hR hd (flipAt k x) k
  have h3 := inn_nonneg hR hd x k
  have h4 := inn_le hR hd (x := x) (k := k)
  have hone : out R x k + out R (flipAt k x) k ≤ 3 / (2 * d) := by
    by_cases hx : x ∈ vertsOf R
    · have : out R (flipAt k x) k = 0 := by
        by_cases hy : flipAt k x ∈ vertsOf R
        · obtain ⟨i0, hi, huniq⟩ := exists_dir hR hy
          rw [out_eq hR hd hi huniq, if_neg]
          intro c
          have c2 := (mem_filter.1 c).2.2.1
          rw [flipAt_flipAt] at c2
          exact c2 hx
        · exact out_zero hR hd hy k
      rw [this, add_zero]; exact h1.2
    · rw [out_zero hR hd hx, zero_add]; exact h2.2
  unfold psiD
  rw [if_neg h]
  have e1 : (1:ℝ) / (2 * d) = 2 / d - 3 / (2 * d) := by field_simp; ring
  have e2 : (2 + 2 * (P.J:ℝ)) / d = 2 / d + P.J * (3 / (2 * d)) + P.J / (2 * d) := by
    field_simp; ring
  have e3 : 0 ≤ (P.J:ℝ) / (2 * d) := by positivity
  constructor
  · rw [e1]; linarith [h1.1, h2.1]
  · rw [e2]; linarith [h1.1, h2.1]

lemma sum_psiD (x : Cube d) : ∑ k, psiD R x k = 2 - if x ∈ vertsOf R then 1 else 0 := by
  have hd3 := d_ge hR hd
  have hd0 : (d:ℝ) ≠ 0 := by intro c; rw [c] at hd3; norm_num at hd3
  by_cases hx : x ∈ vertsOf R
  · rw [if_pos hx]
    obtain ⟨i0, hi, huniq⟩ := exists_dir hR hx
    have hterm : ∀ k, psiD R x k = (2 / d - if k = i0 then 2 / (d:ℝ) else 0) - out R x k := by
      intro k
      by_cases hk : k = i0
      · subst hk
        have : out R x k = 0 := by
          rw [out_eq hR hd hi huniq, if_neg]
          intro c; exact (mem_filter.1 c).2.1 rfl
        unfold psiD
        rw [if_pos hi, this, if_pos rfl, sub_self, sub_zero]
      · have h1 : out R (flipAt k x) k = 0 := by
          by_cases hy : flipAt k x ∈ vertsOf R
          · obtain ⟨i1, hi1, huniq1⟩ := exists_dir hR hy
            rw [out_eq hR hd hi1 huniq1, if_neg]
            intro c
            have c2 := (mem_filter.1 c).2.2.1
            rw [flipAt_flipAt] at c2
            exact c2 hx
          · exact out_zero hR hd hy k
        have h2 : inn R x k = 0 := sum_eq_zero fun j _ => if_neg fun c => c.1 hx
        unfold psiD
        rw [if_neg fun c => hk (huniq k c), if_neg hk, h1, h2]; ring
    simp only [hterm]
    rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq' univ i0, if_pos (mem_univ _),
      sum_out hR hd, if_pos hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  · rw [if_neg hx, sub_zero]
    have hterm : ∀ k, psiD R x k = 2 / d - out R (flipAt k x) k + inn R x k := by
      intro k
      unfold psiD
      rw [if_neg fun c => hx (mem_vertsOf_of c), out_zero hR hd hx, sub_zero]
    simp only [hterm]
    have hswap : ∑ k, out R (flipAt k x) k = ∑ k, inn R x k := by
      unfold out inn
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      -- `k` is the direction of the reserved edge, `j` the direction of the square
      by_cases hw : s(flipAt j x, flipAt k (flipAt j x)) ∈ R
      · have hjx := mem_vertsOf_of hw
        have hikx : (k ∈ good R (flipAt j x) k) = False := by
          simp [good]
        have hiff : (j ∈ good R (flipAt j x) k)
            ↔ (x ∉ vertsOf R ∧ flipAt k x ∉ vertsOf R ∧ j ≠ k) := by
          unfold good
          rw [mem_filter, flipAt_flipAt, flipAt_comm k j, flipAt_flipAt]
          constructor
          · rintro ⟨-, a, b, c⟩; exact ⟨b, c, a⟩
          · rintro ⟨b, c, a⟩; exact ⟨mem_univ _, a, b, c⟩
        exact if_congr hiff rfl rfl
      · have : w R (flipAt j x) k = 0 := if_neg hw
        rw [this, ite_self, ite_self]
    rw [sum_add_distrib, sum_sub_distrib, hswap, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp; ring

lemma card_verts_le : #(vertsOf R) ≤ 2 * #R := by
  have h : vertsOf R ⊆ R.biUnion fun e => univ.filter fun v => v ∈ e := by
    intro v hv
    obtain ⟨-, e, he, hve⟩ := mem_filter.1 hv
    exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, hve⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    refine le_trans (card_le_card (t := {a, b}) fun v hv => ?_) card_le_two
    rw [mem_filter, Sym2.mem_iff] at hv
    simpa using hv.2

theorem isFlow : IsFlow P d R (psi R) := by
  have hd3 := d_ge hR hd
  have hd0 : (0:ℝ) < d := by linarith
  refine ⟨fun e he => ?_, fun v => ?_, fun e he heR => ?_, ?_⟩
  · have h := hR.edges e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨i, hi⟩ := (adj_iff_update a b).1 h
      have hb : b = flipAt i a := hi
      rw [hb] at he ⊢
      rw [psi_eq]; exact if_pos he
  · simp only [psi_eq]
    exact sum_psiD hR hd v
  · induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨i, hi⟩ := (adj_iff_update a b).1 he
      have hb : b = flipAt i a := hi
      rw [hb] at heR ⊢
      rw [psi_eq]; exact psiD_bounds hR hd heR
  · -- the total change
    set F : Cube d → Cube d → ℝ := fun x y => |psi R s(x, y) - 2 / d| with hF
    have hsym := sum_all_eq F fun x y => by simp only [hF, Sym2.eq_swap]
    have hRdir : ∀ x : Cube d, (∑ k, if s(x, flipAt k x) ∈ R then 2 / (d:ℝ) else 0)
        = if x ∈ vertsOf R then 2 / (d:ℝ) else 0 := by
      intro x
      split_ifs with hx
      · obtain ⟨i0, hi, huniq⟩ := exists_dir hR hx
        rw [sum_eq_single i0 (fun k _ hk => if_neg fun c => hk (huniq k c))
          fun h => absurd (mem_univ _) h, if_pos hi]
      · exact sum_eq_zero fun k _ => if_neg fun c => hx (mem_vertsOf_of c)
    set A := ∑ x : Cube d, ∑ k, out R x k with hA
    set B := ∑ x : Cube d, ∑ k, out R (flipAt k x) k with hB
    set C := ∑ x : Cube d, ∑ k, inn R x k with hC
    set E := ∑ x : Cube d, ∑ k, (if s(x, flipAt k x) ∈ R then 2 / (d:ℝ) else 0) with hE
    have hBA : B = A := by
      rw [hB, hA, sum_comm]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_flip k fun x => out R x k
    set V : ℝ := ((#(vertsOf R) : ℕ) : ℝ) with hV
    have hsumV : ∀ c : ℝ, ∑ x : Cube d, (if x ∈ vertsOf R then c else 0) = V * c := by
      intro c
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    have hAv : A = V * (1 - 2 / d) := by
      rw [hA, sum_congr rfl fun x _ => sum_out hR hd x, hsumV]
    have hEv : E = V * (2 / d) := by
      rw [hE, sum_congr rfl fun x _ => hRdir x, hsumV]
    -- zero terms on reserved edges
    have hzero : ∀ (x : Cube d) (k : Fin d), s(x, flipAt k x) ∈ R →
        out R x k = 0 ∧ out R (flipAt k x) k = 0 ∧ inn R x k = 0 := by
      intro x k h
      have h1 : ∀ y : Cube d, s(y, flipAt k y) ∈ R → out R y k = 0 := by
        intro y hy
        obtain ⟨i0, hi, huniq⟩ := exists_dir hR (mem_vertsOf_of hy)
        rw [out_eq hR hd hi huniq, if_neg]
        intro c
        exact (mem_filter.1 c).2.1 (huniq k hy)
      refine ⟨h1 x h, h1 _ (by rw [edge_flip]; exact h), ?_⟩
      exact sum_eq_zero fun j _ => if_neg fun c => c.1 (mem_vertsOf_of h)
    have hdiff : ∑ x : Cube d, ∑ k, (psiD R x k - 2 / d) = -V := by
      have h : ∀ x : Cube d, ∑ k, (psiD R x k - 2 / d) = if x ∈ vertsOf R then -1 else 0 := by
        intro x
        rw [sum_sub_distrib, sum_psiD hR hd, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hd0.ne']
        split_ifs <;> ring
      rw [sum_congr rfl fun x _ => h x, hsumV]; ring
    have hdec : ∀ x k, psiD R x k - 2 / d = inn R x k - out R x k - out R (flipAt k x) k
        - (if s(x, flipAt k x) ∈ R then 2 / (d:ℝ) else 0) := by
      intro x k
      unfold psiD
      split_ifs with h
      · obtain ⟨h1, h2, h3⟩ := hzero x k h
        rw [h1, h2, h3]; ring
      · ring
    have hCv : C - A - B - E = -V := by
      rw [← hdiff]
      simp only [hdec, sum_sub_distrib, hA, hB, hC, hE]
    have habs : ∑ x : Cube d, ∑ k, F x (flipAt k x) ≤ C + A + B + E := by
      simp only [hA, hB, hC, hE, ← sum_add_distrib]
      refine sum_le_sum fun x _ => sum_le_sum fun k _ => ?_
      simp only [hF, psi_eq, hdec]
      have h1 := (out_bounds hR hd x k).1
      have h2 := (out_bounds hR hd (flipAt k x) k).1
      have h3 := inn_nonneg hR hd x k
      have h4 : 0 ≤ if s(x, flipAt k x) ∈ R then 2 / (d:ℝ) else 0 := by
        split_ifs; exacts [by positivity, le_rfl]
      rw [abs_le]; constructor <;> linarith
    have hVR : V ≤ 2 * #R := by
      rw [hV]; exact_mod_cast card_verts_le hR hd
    have hV0 : 0 ≤ V := Nat.cast_nonneg _
    have h2d : 0 ≤ 1 - 2 / (d:ℝ) := by
      rw [sub_nonneg, div_le_one hd0]; linarith
    have h2d' : 0 ≤ 2 / (d:ℝ) := by positivity
    have hfin : C + A + B + E ≤ 3 * V := by
      have hC' : C = A + B + E - V := by linarith
      rw [hC', hBA, hAv, hEv]
      have := mul_nonneg hV0 h2d'
      nlinarith
    change esum d F ≤ _
    linarith [habs.trans hfin]

end Flow

end HyperTours
