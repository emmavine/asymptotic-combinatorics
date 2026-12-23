module

public import RuskeySavage.Statements.PreparedForest
public import RuskeySavage.Basic.Asymptotics

@[expose] public section

/-!
# The prepared linear forest, with one region

With a single region, the proposition on paths and their ends gives these data at once. We prove it: we protect the
marked
components, take `A_x = U ∩ N(x)` and spread the weight `Z` evenly between the copies of both ends.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-- The spread weight: `Z_{uv} / (β_u β_v)` between active places. -/
noncomputable def splitW (P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ) : Sym2 (Place n) → ℝ :=
  Sym2.lift ⟨fun p q => if Active P p ∧ Active P q then
      Z s(p.1, q.1) / (wdeg Z p.1 * wdeg Z q.1) else 0, fun p q => by
    simp only [and_comm (a := Active P p), Sym2.eq_swap (a := p.1), mul_comm (wdeg Z p.1)]⟩

lemma splitW_mk (P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ) (p q : Place n) :
    splitW P Z s(p, q) = if Active P p ∧ Active P q then
      Z s(p.1, q.1) / (wdeg Z p.1 * wdeg Z q.1) else 0 := rfl

/-- A component of a graph `H` all of whose edges at `v` and at its partner are in `M`. -/
lemma reach_marked {M H : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {v u : V n}
    (hv : ∀ e ∈ H, v ∈ e → e ∈ M) (hw : ∀ w, s(v, w) ∈ M → ∀ e ∈ H, w ∈ e → e ∈ M)
    (h : Reach H v u) : u = v ∨ s(v, u) ∈ M := by
  refine Components.reach_closed (fun x => x = v ∨ s(v, x) ∈ M) ?_ h (Or.inl rfl)
  rintro a b (rfl | ha) hab
  · exact Or.inr (hv _ hab (Sym2.mem_mk_left _ _))
  · have h1 := hw a ha _ hab (Sym2.mem_mk_left _ _)
    have h2 := eq_of_deg_le_one (hM a) h1 ha (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    rw [Sym2.eq_swap (a := v)] at h2
    exact Or.inl (Sym2.congr_right.1 h2)

section Marked

variable {M F : Finset (Sym2 (V n))}

lemma mem_marked {v : V n} : v ∈ marked M F ↔ deg F v = 0 ∧ ∀ w, s(v, w) ∈ M → deg F w = 0 := by
  classical
  unfold marked; rw [mem_filter]; simp

/-- The partner of a marked position is marked. -/
lemma marked_partner (hM : ∀ v, deg M v ≤ 1) {v w : V n} (hv : v ∈ marked M F)
    (h : s(v, w) ∈ M) : w ∈ marked M F := by
  rw [mem_marked] at hv ⊢
  refine ⟨hv.2 w h, fun u hu => ?_⟩
  have := eq_of_deg_le_one (hM w) hu (by rwa [Sym2.eq_swap] at h) (Sym2.mem_mk_left _ _)
    (Sym2.mem_mk_left _ _)
  rw [Sym2.congr_right.1 this]; exact hv.1

lemma edge_of_marked {v : V n} (hv : v ∈ marked M F) {e : Sym2 (V n)} (he : e ∈ M ∪ F)
    (hve : v ∈ e) : e ∈ M := by
  rcases mem_union.1 he with h | h
  · exact h
  · exact absurd hve (deg_eq_zero_iff.1 (mem_marked.1 hv).1 e h)

/-- The block of a marked position is its pair. -/
lemma block_marked (hM : ∀ v, deg M v ≤ 1) {v u : V n} (hv : v ∈ marked M F)
    (h : Reach (M ∪ F) v u) : u = v ∨ s(v, u) ∈ M :=
  reach_marked hM (fun _ he hve => edge_of_marked hv he hve)
    (fun _ hw _ he hwe => edge_of_marked (marked_partner hM hv hw) he hwe) h

end Marked

lemma fl_comm (i j : Fin n) (v : V n) : fl i (fl j v) = fl j (fl i v) := by
  funext k
  simp only [fl, RuskeySavage.flip, Function.update_apply]
  by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp_all

lemma fl_inj {i j : Fin n} {v : V n} (h : fl i v = fl j v) : i = j := flip_inj_left h

lemma mem_freeHor_none {M : Finset (Sym2 (V n))} {e : Sym2 (V n)} :
    e ∈ freeHor M none ↔ e ∈ freeE M := by
  classical
  unfold freeHor; rw [mem_filter]; simp

namespace PlacesState

variable {a B : ℝ} {M F P : Finset (Sym2 (V n))} {Z : Sym2 (V n) → ℝ}

lemma wdeg_pos (h : PlacesState a B M F P Z) {v : V n} (hv : deg P v ≤ 1) : 1 ≤ wdeg Z v := by
  rw [h.deg_eq v]
  have : (deg P v : ℝ) ≤ 1 := by exact_mod_cast hv
  linarith

lemma wdeg_le (h : PlacesState a B M F P Z) (v : V n) : wdeg Z v ≤ 2 := by
  rw [h.deg_eq v]
  have : (0 : ℝ) ≤ deg P v := Nat.cast_nonneg _
  linarith

lemma active_marked (h : PlacesState a B M F P Z) (hM : ∀ v, deg M v ≤ 1) {v : V n}
    (hv : v ∈ marked M F) : Active P (v, false) := by
  have : deg P v ≤ deg M v := by
    unfold deg
    refine card_le_card fun e he => ?_
    obtain ⟨he, hve⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨h.intact v hv e he hve, hve⟩
  simp only [Active]; simp; exact this.trans (hM v)

/-- A free edge that touches a mark joins two blocks, hence carries weight. -/
lemma splitW_pos (h : PlacesState a B M F P Z) (hn : 1 ≤ n) (hM : ∀ v, deg M v ≤ 1)
    {p q : Place n} (hp : Active P p) (hq : Active P q) (he : s(p.1, q.1) ∈ freeE M)
    (hU : p.1 ∈ marked M F ∨ q.1 ∈ marked M F) : splitW P Z s(p, q) ≠ 0 := by
  have hnr : ¬ Reach (M ∪ F) p.1 q.1 := by
    intro hr
    have he' := mem_freeE.1 he
    have hne : p.1 ≠ q.1 := fun h' => not_isDiag_of_edge he'.1 (by rw [h']; exact Sym2.mk_isDiag_iff.2 rfl)
    rcases hU with hU | hU
    · rcases block_marked hM hU hr with h1 | h1
      · exact hne h1.symm
      · exact he'.2 h1
    · rcases block_marked hM hU hr.symm' with h1 | h1
      · exact hne h1
      · exact he'.2 (by rwa [Sym2.eq_swap])
  have hf := h.floor _ _ he hnr hp.deg_le_one hq.deg_le_one
  have h0 : (0 : ℝ) < (n : ℝ) ^ (-B) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have h1 := h.wdeg_pos hp.deg_le_one
  have h2 := h.wdeg_pos hq.deg_le_one
  rw [splitW_mk, if_pos ⟨hp, hq⟩]
  exact (div_pos (h0.trans_le hf) (mul_pos (by linarith) (by linarith))).ne'

/-- The spread weight has degree one at every place. -/
lemma splitW_deg (h : PlacesState a B M F P Z) {p : Place n} (hp : Active P p) :
    wdeg (splitW P Z) p = 1 := by
  have h1 := h.wdeg_pos hp.deg_le_one
  unfold wdeg
  rw [Fintype.sum_prod_type]
  have : ∀ v : V n, ∑ c : Bool, splitW P Z s(p, (v, c)) = Z s(p.1, v) / wdeg Z p.1 := by
    intro v
    have e1 : ∑ c : Bool, splitW P Z s(p, (v, c)) =
        ((univ.filter fun c : Bool => Active P (v, c)).card : ℝ) *
          (Z s(p.1, v) / (wdeg Z p.1 * wdeg Z v)) := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun c _ => ?_
      rw [splitW_mk]
      simp [hp]
    have e2 : ((univ.filter fun c : Bool => Active P (v, c)).card : ℝ) = wdeg Z v := by
      have := h.forest.2.1 v
      rw [card_active this, h.deg_eq v, Nat.cast_sub this]; norm_num
    rw [e1, e2]
    by_cases hz : wdeg Z v = 0
    · have : Z s(p.1, v) = 0 := le_antisymm
        ((by rw [Sym2.eq_swap]; exact (h.weight.le_wdeg v p.1).trans hz.le)) (h.weight.nonneg _)
      rw [this, hz]; simp
    · field_simp
  rw [sum_congr rfl fun v _ => this v, ← sum_div]
  exact div_self (by change wdeg Z p.1 ≠ 0; linarith)

end PlacesState

/-- **The prepared linear forest with one region**, with explicit exponents. -/
theorem finalData_one_region_exp : ∀ a B c : ℝ, 0 < a → 0 < c → ∃ n₀ : ℕ,
    ∀ n ≥ n₀, ∀ (M F P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ) (K : Finset (V n × Fin n)),
      IsMatchingOf (Q n) M → Marks c M none (marked M F) K → PlacesState a B M F P Z →
      FinalData (a / 2) (B + 1) 1 M none P := by
  classical
  intro a B c ha hc
  obtain ⟨n₀, hn₀⟩ := exists_forall_ge ((eventually_rpow_le hc (show (3 / 5 : ℝ) < 7 / 10 by norm_num)).and
    ((eventually_rpow_le hc (show (-3 : ℝ) < -(1 / 5) by norm_num)).and
    ((eventually_rpow_le hc (show (-1 : ℝ) < -(1 / 10) by norm_num)).and (eventually_ge_atTop 4))))
  refine ⟨n₀, fun n hn M F P Z K hMat hMk hS => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hn₀ n hn
  have hM := hMat.2
  have hn1 : 1 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  set U := marked M F with hU
  have hact : ∀ v ∈ U, Active P (v, false) := fun v hv => hS.active_marked hM hv
  have hcomp : ∀ v ∈ U, ∀ u, Reach P v u → u = v ∨ s(v, u) ∈ M := fun v hv u hr =>
    block_marked hM hv (hS.block _ _ hr)
  set A : V n → Finset (V n) := fun x =>
    univ.filter fun y => y ∈ U ∧ ∃ i, y = fl i x ∧ Detour M none i x with hA
  have hAmem : ∀ x i, fl i x ∈ A x ↔ fl i x ∈ U ∧ Detour M none i x := by
    intro x i
    rw [hA]
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨i, rfl, h⟩⟩
    rintro ⟨i', h, hd⟩
    rw [fl_inj h]; exact hd
  refine ⟨?_, splitW P Z, U, fun _ => false, A, ?_⟩
  · -- (F4)
    rintro j j' hj
    obtain ⟨rfl, rfl⟩ := hj rfl
    have hle : (2 : ℝ) ^ n * (n : ℝ) ^ (-1 : ℝ) ≤ c * 2 ^ n * (n : ℝ) ^ (-(1 / 10) : ℝ) := by
      calc (2 : ℝ) ^ n * (n : ℝ) ^ (-1 : ℝ) ≤ 2 ^ n * (c * (n : ℝ) ^ (-(1 / 10) : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    refine (hle.trans (hMk.one rfl)).trans ?_
    norm_cast
    refine card_le_card_of_surjOn (fun pq : Place n × Place n => s(pq.1.1, pq.2.1)) ?_
    intro e he
    obtain ⟨heM, heU⟩ := mem_filter.1 (mem_coe.1 he)
    -- orient the edge from the even end to the odd end
    obtain ⟨u, v, rfl, hu, hv⟩ : ∃ u v, e = s(u, v) ∧ IsEvenV u ∧ ¬ IsEvenV v := by
      induction e using Sym2.ind with
      | h u v =>
        have hadj : (Q n).Adj u v := hMat.1 _ heM
        have := CubeParity.even_of_adj hadj
        by_cases hu : IsEvenV u
        · exact ⟨u, v, rfl, hu, fun h => this.1 h hu⟩
        · exact ⟨v, u, Sym2.eq_swap, this.2 hu, hu⟩
    have huU := heU u (Sym2.mem_mk_left _ _)
    have hvU := heU v (Sym2.mem_mk_right _ _)
    refine ⟨((u, false), (v, false)), ?_, rfl⟩
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨⟨hact u huU, hact v hvU, ?_, Components.reach_of_pair_mem (hS.sub heM)⟩, ?_, ?_⟩
    · intro h
      have : u = v := congrArg Prod.fst h
      rw [this] at hu; exact hv hu
    · simp [ptype, regBit, hu]
    · simp [ptype, regBit, hv]
  · refine
      { sub := hS.sub, le := hS.le, forest := hS.forest, nonneg := ?_, link := ?_,
        deg_one := fun p hp => hS.splitW_deg hp, max_le := ?_, floor := ?_, prot_active := hact,
        prot_piece := ?_, prot_pair := ?_, A_sub := ?_, A_card := ?_, A_link := ?_, list2 := ?_,
        list3 := ?_, list4 := ?_ }
    · intro e
      induction e using Sym2.ind with
      | h p q =>
        rw [splitW_mk]
        split_ifs
        · exact div_nonneg (hS.weight.nonneg _)
            (mul_nonneg (hS.weight.wdeg_nonneg _) (hS.weight.wdeg_nonneg _))
        · exact le_rfl
    · intro p q hpq
      rw [splitW_mk] at hpq
      split_ifs at hpq with hact'
      · have hz : Z s(p.1, q.1) ≠ 0 := fun h => hpq (by rw [h, zero_div])
        exact ⟨hact'.1, hact'.2, mem_freeHor_none.2 (hS.weight.mem_of_ne hz),
          fun hs => hz (hS.between _ _ (hS.block _ _ hs.2.2.2))⟩
      · exact absurd rfl hpq
    · intro e
      induction e using Sym2.ind with
      | h p q =>
        rw [splitW_mk]
        split_ifs with hact'
        · have e1 := hS.wdeg_pos hact'.1.deg_le_one
          have e2 := hS.wdeg_pos hact'.2.deg_le_one
          rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
          refine (hS.quot _ _).trans (mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (by linarith) (by linarith)))
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        · positivity
    · intro e he
      induction e using Sym2.ind with
      | h p q =>
        rw [splitW_mk] at he ⊢
        split_ifs at he ⊢ with hact'
        · have hz : Z s(p.1, q.1) ≠ 0 := fun h => he (by rw [h, zero_div])
          have hf := hS.floor _ _ (hS.weight.mem_of_ne hz) (fun hr => hz (hS.between _ _ hr))
            hact'.1.deg_le_one hact'.2.deg_le_one
          have e1 := hS.wdeg_pos hact'.1.deg_le_one
          have e2 := hS.wdeg_pos hact'.2.deg_le_one
          have e3 := hS.wdeg_le p.1
          have e4 := hS.wdeg_le q.1
          rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
          have hpow : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ := by
            rw [neg_add, Real.rpow_add hnp, Real.rpow_neg_one]
          have hb : wdeg Z p.1 * wdeg Z q.1 ≤ 4 := by nlinarith
          have h4' : (4 : ℝ) ≤ n := by exact_mod_cast h4
          have hB0 : 0 ≤ (n : ℝ) ^ (-B) := Real.rpow_nonneg hnp.le _
          calc (n : ℝ) ^ (-(B + 1)) * (wdeg Z p.1 * wdeg Z q.1)
              ≤ (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ * n := by
                rw [hpow]
                exact mul_le_mul_of_nonneg_left (hb.trans h4') (by positivity)
            _ = (n : ℝ) ^ (-B) := by field_simp
            _ ≤ _ := hf
        · exact absurd rfl he
    · intro p q hpq hpU
      rcases hcomp _ hpU _ hpq.2.2.2 with h | h
      · rw [h]; exact hpU
      · exact marked_partner hM hpU h
    · intro v hv v' _ hne _ hr
      exact (hcomp v hv v' hr).resolve_left (fun h => hne h.symm)
    · intro x y hy
      obtain ⟨-, h⟩ := mem_filter.1 hy
      exact h
    · intro x
      refine (h1.trans (hMk.l1 x)).trans ?_
      norm_cast
      refine card_le_card_of_injOn (fun i => fl i x) ?_ (fun i _ i' _ h => fl_inj h)
      intro i hi
      obtain ⟨hi, hiU⟩ := mem_filter.1 (mem_coe.1 hi)
      exact mem_coe.2 ((hAmem x i).2 ⟨hiU, (mem_filter.1 hi).2⟩)
    · intro p hp y hy
      obtain ⟨-, hyU, i, rfl, hd⟩ := mem_filter.1 hy
      exact hS.splitW_pos hn1 hM hp (hact _ hyU) hd.2.1 (Or.inr hyU)
    · intro i x hg
      refine (h1.trans (hMk.l2 i x hg)).trans ?_
      norm_cast
      refine card_le_card fun j hj => ?_
      obtain ⟨hj, hj1, hj2⟩ := mem_filter.1 hj
      have hl := (mem_filter.1 hj).2
      refine mem_filter.2 ⟨hj, (hAmem x j).2 ⟨hj1, hl.2.1⟩, ?_, ?_⟩
      · rw [fl_comm]
        exact (hAmem _ j).2 ⟨by rw [fl_comm]; exact hj2, hl.2.2.1⟩
      · exact hS.splitW_pos hn1 hM (hact _ hj1) (hact _ hj2) hl.2.2.2 (Or.inl hj1)
    · intro x i i' hne hi hi'
      obtain ⟨hiU, hid⟩ := (hAmem x i).1 hi
      obtain ⟨hiU', hid'⟩ := (hAmem x i').1 hi'
      refine (h1.trans (hMk.l3 x i i' hne hid hid')).trans ?_
      norm_cast
      refine card_le_card fun j hj => ?_
      obtain ⟨hj, hj1, hj2, hj3⟩ := mem_filter.1 hj
      have hl := (mem_filter.1 hj).2
      obtain ⟨-, -, -, f1, f2, f3, f4⟩ := hl
      exact mem_filter.2 ⟨hj, ⟨hj1, hj2, hj3⟩,
        hS.splitW_pos hn1 hM (hact _ hiU) (hact _ hj1) f1 (Or.inl hiU),
        hS.splitW_pos hn1 hM (hact _ hj1) (hact _ hj2) f2 (Or.inl hj1),
        hS.splitW_pos hn1 hM (hact _ hj2) (hact _ hj3) f3 (Or.inl hj2),
        hS.splitW_pos hn1 hM (hact _ hj3) (hact _ hiU') f4 (Or.inl hj3)⟩
    · intro j i hi
      have hle : (regSize (none : Option (Fin n)) : ℝ) * (n : ℝ) ^ (-3 : ℝ) ≤
          c * regSize (none : Option (Fin n)) * (n : ℝ) ^ (-(1 / 5) : ℝ) := by
        calc _ ≤ (regSize (none : Option (Fin n)) : ℝ) * (c * (n : ℝ) ^ (-(1 / 5) : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
          _ = _ := by ring
      refine (hle.trans (hMk.l4 j i hi)).trans ?_
      norm_cast
      refine card_le_card fun x hx => ?_
      obtain ⟨hx, hx1, hx2⟩ := mem_filter.1 hx
      have hl := (mem_filter.1 hx).2
      exact mem_filter.2 ⟨hx, hx1, hx2,
        hS.splitW_pos hn1 hM (hact _ hx1) (hact _ hx2) hl.2.2 (Or.inl hx1)⟩

/-- Form without explicit exponents. -/
theorem finalData_one_region : ∀ a B c : ℝ, 0 < a → 0 < c → ∃ a' B' C : ℝ, 0 < a' ∧ ∃ n₀ : ℕ,
    ∀ n ≥ n₀, ∀ (M F P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ) (K : Finset (V n × Fin n)),
      IsMatchingOf (Q n) M → Marks c M none (marked M F) K → PlacesState a B M F P Z →
      FinalData a' B' C M none P := fun a B c ha hc =>
  ⟨a / 2, B + 1, 1, by positivity, finalData_one_region_exp a B c ha hc⟩

end Combined
