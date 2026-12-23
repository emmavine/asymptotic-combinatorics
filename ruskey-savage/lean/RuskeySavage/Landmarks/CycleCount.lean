module

public import RuskeySavage.Landmarks.CycleActions

@[expose] public section

/-!
# The landmark theorem: weighted count of the cycle actions
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n k : ℕ}
  (F : Frame ι κ n k) (R r : ℕ)

open Classical in
lemma cyc_first (y : Equiv.Perm ι) (z : ι) (a : ℕ) :
    ∑ x0, ∑ l ∈ words κ r, (if ok F y l x0 ∧ walk F y l x0 = z ∧
      (y : ι → ι)^[a] (walk F y l x0) = x0 then wt F y l else 0) ≤
      W F y r ((y : ι → ι)^[a] z) z := by
  refine le_of_le_of_eq (sum_le_sum (g := fun x0 => if x0 = (y : ι → ι)^[a] z then
    W F y r ((y : ι → ι)^[a] z) z else 0) fun x0 _ => ?_) (by rw [sum_ite_eq' univ]; simp)
  split_ifs with h
  · subst h
    refine sum_le_sum fun l _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.1⟩ h2
    · exact wt_nonneg F _ _
    · exact le_rfl
  · refine le_of_eq (sum_eq_zero fun l _ => if_neg fun h1 => h ?_)
    rw [← h1.2.2, h1.2.1]

variable (η : ℝ) (η0 : 0 ≤ η) (r0 : ℕ) (hr : r = 2 * r0 + 1)
  (disp : ∀ j ≥ r0, ∀ u z : ι, iterP F.P j (dlt z) u ≤ η)

open Classical in
include η0 hr disp in
lemma cyc_second {y : Equiv.Perm ι} (hy : y ∈ F.Om) (i s a : ℕ) (his : i + (1 + s) = r) (c : κ)
    (x : ι) :
    ∑ x0, ∑ p ∈ words κ i, ∑ q ∈ words κ s,
      (if ok F y p x0 ∧ walk F y p x0 = x ∧ ok F y q (y (F.sg c x)) ∧
        (y : ι → ι)^[a] (walk F y q (y (F.sg c x))) = x0 then wt F y p * wt F y q else 0) ≤
      F.C₂ ^ (i + s) * η := by
  set x' := y (F.sg c x) with hx'
  set A : ι → ℝ := fun x0 => W F y i x0 x with hA
  set B : ι → ℝ := fun x0 => ∑ q ∈ words κ s,
    if ok F y q x' ∧ (y : ι → ι)^[a] (walk F y q x') = x0 then wt F y q else 0 with hB
  have e : ∀ x0, ∑ p ∈ words κ i, ∑ q ∈ words κ s,
      (if ok F y p x0 ∧ walk F y p x0 = x ∧ ok F y q x' ∧
        (y : ι → ι)^[a] (walk F y q x') = x0 then wt F y p * wt F y q else 0) = A x0 * B x0 := by
    intro x0
    simp only [hA, hB, W, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [ite_zero_mul_ite_zero]
    exact if_congr (by tauto) rfl rfl
  rw [sum_congr rfl fun x0 _ => e x0]
  have B0 : ∀ x0, 0 ≤ B x0 := fun x0 => sum_nonneg fun q _ => by
    split_ifs
    · exact wt_nonneg F _ _
    · exact le_rfl
  have C0 := F.C₂0
  rcases le_or_gt r0 i with h | h
  · have hAb : ∀ x0, A x0 ≤ F.C₂ ^ i * η := fun x0 =>
      (W_le F hy i x0 x).trans (mul_le_mul_of_nonneg_left (disp i h _ _) (pow_nonneg C0 _))
    have hBs : ∑ x0, B x0 ≤ F.C₂ ^ s := by
      refine le_trans ?_ (ok_sum_le F hy s x')
      simp only [hB]
      rw [sum_comm]
      refine sum_le_sum fun q _ => ?_
      by_cases hq : ok F y q x'
      · simp [hq]
      · simp [hq]
    calc ∑ x0, A x0 * B x0 ≤ ∑ x0, F.C₂ ^ i * η * B x0 :=
          sum_le_sum fun x0 _ => mul_le_mul_of_nonneg_right (hAb x0) (B0 x0)
      _ ≤ F.C₂ ^ i * η * F.C₂ ^ s := by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hBs (mul_nonneg (pow_nonneg C0 _) η0)
      _ = F.C₂ ^ (i + s) * η := by rw [pow_add]; ring
  · have hs : r0 ≤ s := by omega
    have hBb : ∀ x0, B x0 ≤ F.C₂ ^ s * η := by
      intro x0
      refine le_trans ?_ ((W_le F hy s x' ((y.symm : ι → ι)^[a] x0)).trans
        (mul_le_mul_of_nonneg_left (disp s hs _ _) (pow_nonneg C0 _)))
      refine sum_le_sum fun q _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · refine absurd ⟨h1.1, ?_⟩ h2
        have hl : Function.LeftInverse (y.symm : ι → ι) y := y.symm_apply_apply
        rw [← h1.2, hl.iterate a]
      · exact wt_nonneg F _ _
      · exact le_rfl
    have hAs : ∑ x0, A x0 ≤ F.C₂ ^ i := by
      refine le_trans (sum_le_sum fun x0 _ => W_le F hy i x0 x) ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (pow_nonneg C0 _)
        ((sum_iterP_le F i (dlt0 x)).trans_eq (sum_dlt x))
    calc ∑ x0, A x0 * B x0 ≤ ∑ x0, A x0 * (F.C₂ ^ s * η) :=
          sum_le_sum fun x0 _ => mul_le_mul_of_nonneg_left (hBb x0) (W_nn F _ _ _ _)
      _ ≤ F.C₂ ^ i * (F.C₂ ^ s * η) := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hAs (mul_nonneg (pow_nonneg C0 _) η0)
      _ = F.C₂ ^ (i + s) * η := by rw [pow_add]; ring

open Classical in
include η0 hr disp in
lemma cyc_count (L1 : 1 ≤ F.L) {y : Equiv.Perm ι} (hy : y ∈ F.Om) (v : ι)
    (Df : Finset (Dc ι κ R r))
    (hD : ∀ d ∈ Df, ∃ h ∈ F.Om, CycValid F R r h d ∧ v ∈ cycSupp F R r h d ∧
      h * tl F (List.ofFn d.2.2) = y) (rk : r ≤ k) :
    ∑ d ∈ Df, wt F y ((List.ofFn d.2.2).map F.rev) ≤
      (R + 1) * (F.C₂ ^ r * η * (R + 1 + r * (2 * F.N * F.L))) := by
  have C0 := F.C₂0
  set f : ι → ι := ⇑y with hf
  -- the data read in the new state
  set revc : (Fin r → κ) → (Fin r → κ) := fun c i => F.rev (c i) with hrevc
  set φ : Dc ι κ R r → Dc ι κ R r := fun d => (d.1, d.2.1, revc d.2.2) with hφ
  have inj : Function.Injective φ := by
    intro a b h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    refine Prod.ext h1 (Prod.ext h2 (funext fun i => ?_))
    have := congrArg F.rev (congrFun h3 i)
    simpa [hrevc, F.rev_rev] using this
  have ew : ∀ d : Dc ι κ R r, wt F y ((List.ofFn d.2.2).map F.rev) =
      wt F y (List.ofFn (φ d).2.2) := fun d => by rw [List.map_ofFn]; rfl
  set GA : ι → ℕ → ℕ → List κ → Prop := fun x0 l m p =>
    ok F y p x0 ∧ f^[l - r] (walk F y p x0) = x0 ∧ v = f^[m - r] (walk F y p x0) with hGA
  set GB : ι → ℕ → ℕ → List κ → Prop := fun x0 l i p =>
    ok F y p x0 ∧ f^[l - r] (walk F y p x0) = x0 ∧
      ∃ a c b, p = a ++ c :: b ∧ a.length = i ∧ v ∈ F.U c with hGB
  set Sm : ι → ℕ → List κ → ℝ := fun x0 l p =>
    (∑ m ∈ Ico r l, if GA x0 l m p then wt F y p else 0) +
      ∑ i ∈ range r, if GB x0 l i p then wt F y p else 0 with hSm
  have Sm0 : ∀ x0 l p, 0 ≤ Sm x0 l p := fun x0 l p => add_nonneg
    (sum_nonneg fun _ _ => by split_ifs <;> first | exact wt_nonneg F _ _ | exact le_rfl)
    (sum_nonneg fun _ _ => by split_ifs <;> first | exact wt_nonneg F _ _ | exact le_rfl)
  have dom : ∀ d ∈ Df, wt F y (List.ofFn (φ d).2.2) ≤
      Sm (φ d).1 (φ d).2.1 (List.ofFn (φ d).2.2) := by
    intro d hd
    obtain ⟨h, hh, hv, hsupp, hz⟩ := hD d hd
    obtain ⟨x0, l, c⟩ := d
    simp only [hφ]
    set c' := revc c with hc'
    have nd : ((List.ofFn c).map F.lvl).Nodup := by
      have hl : ∀ i : Fin r, F.lvl (c i) = F.lev x0 + ((i : ℕ) : ZMod k) := fun i => by
        rw [← F.rows_lev _ _ (hv.mem i), lev_iter F hh]
      rw [List.map_ofFn, List.nodup_ofFn]
      intro i j e
      simp only [Function.comp_apply, hl, add_left_cancel_iff] at e
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.2 rk), Nat.mod_eq_of_lt (lt_of_lt_of_le j.2 rk)] at this
      exact Fin.ext this
    have em : (List.ofFn c).map F.rev = List.ofFn c' := by rw [List.map_ofFn]; rfl
    have hy' : ∀ u, y (tl F (List.ofFn c') u) = h u := fun u => by
      rw [← hz, Equiv.Perm.mul_apply, ← em, tl_rev_cancel F nd]
    have nd' : ((List.ofFn c').map F.lvl).Nodup := by rw [← em, map_lvl_rev]; exact nd
    have rows' : ∀ i, F.rows (c' i) = F.rows (c i) := fun i => F.rows_rev _
    have step : ∀ i : Fin r, (h : ι → ι)^[(i : ℕ) + 1] x0 =
        y (F.sg (c' i) ((h : ι → ι)^[(i : ℕ)] x0)) := by
      intro i
      rw [Function.iterate_succ_apply', ← hy', tl_level F nd' (c := c' i)
        (List.mem_ofFn.2 ⟨i, rfl⟩)]
      exact F.rows_lev _ _ (by rw [rows']; exact hv.mem i)
    have keep : ∀ m, r ≤ m → m < (l : ℕ) → (h : ι → ι)^[m + 1] x0 = y ((h : ι → ι)^[m] x0) := by
      intro m hm hml
      rw [Function.iterate_succ_apply', ← hy', tl_notmem]
      intro e he hmem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
      rw [rows'] at hmem
      have := hv.avoid i m hml hmem
      omega
    have path : ∀ (t : ℕ) (p : List κ) (i : ℕ), i + t = r → p = (List.ofFn c').drop i →
        ok F y p ((h : ι → ι)^[i] x0) ∧ walk F y p ((h : ι → ι)^[i] x0) = (h : ι → ι)^[r] x0 := by
      intro t
      induction t with
      | zero =>
        intro p i hi hp
        have : p = [] := by rw [hp, List.drop_eq_nil_of_le]; rw [List.length_ofFn]; omega
        subst this
        exact ⟨trivial, by rw [show i = r by omega]; rfl⟩
      | succ t ih =>
        intro p i hi hp
        have hir : i < r := by omega
        rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; omega), List.getElem_ofFn] at hp
        have h2 := ih _ (i + 1) (by omega) rfl
        have h3 := step ⟨i, hir⟩
        simp only at h3
        rw [hp]
        refine ⟨⟨by rw [rows']; exact hv.mem ⟨i, hir⟩, ?_⟩, ?_⟩
        · rw [← h3]; exact h2.1
        · change walk F y _ (y (F.sg _ _)) = _
          rw [← h3]; exact h2.2
    obtain ⟨p1, p2⟩ := path r (List.ofFn c') 0 (by omega) rfl
    simp only [Function.iterate_zero, id_eq] at p1 p2
    have after : ∀ m, r ≤ m → m ≤ (l : ℕ) → (h : ι → ι)^[m] x0 = f^[m - r] ((h : ι → ι)^[r] x0) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro _; simp
      | succ m hm ih =>
        intro hml
        rw [keep m hm (by omega), ih (by omega), Nat.sub_add_comm hm, Function.iterate_succ_apply']
    have back : f^[(l : ℕ) - r] (walk F y (List.ofFn c') x0) = x0 := by
      rw [p2, ← after _ hv.rle le_rfl]; exact hv.per
    rcases mem_union.1 hsupp with hs | hs
    · obtain ⟨m, hm, hmv⟩ := mem_image.1 hs
      rw [mem_range] at hm
      change m < (l : ℕ) at hm
      rcases lt_or_ge m r with hmr | hmr
      · have hmem : v ∈ F.U (c' ⟨m, hmr⟩) := by
          rw [show F.U (c' ⟨m, hmr⟩) = F.U (c ⟨m, hmr⟩) from F.U_rev _, ← hmv]
          exact F.rows_U _ (F.K_adm h _ (hv.live _)) (hv.mem ⟨m, hmr⟩)
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (sum_nonneg fun _ _ => by
          split_ifs <;> first | exact wt_nonneg F _ _ | exact le_rfl))
        have g : GB x0 l m (List.ofFn c') := by
          refine ⟨p1, back, (List.ofFn c').take m, c' ⟨m, hmr⟩, (List.ofFn c').drop (m + 1), ?_,
            by simp; omega, hmem⟩
          have := List.drop_eq_getElem_cons (l := List.ofFn c') (i := m) (by simp [hmr])
          rw [List.getElem_ofFn] at this
          rw [← this, List.take_append_drop]
        refine le_antisymm ?_ ?_
        · refine le_trans (le_of_eq (if_pos g).symm) (single_le_sum (f := fun i =>
            if GB x0 l i (List.ofFn c') then wt F y (List.ofFn c') else 0) (fun _ _ => by
              split_ifs <;> first | exact wt_nonneg F _ _ | exact le_rfl) (mem_range.2 hmr))
        · refine le_of_eq (sum_eq_single_of_mem m (mem_range.2 hmr) fun i _ hi => ?_) |>.trans_eq
            (if_pos g)
          refine if_neg fun hg => ?_
          obtain ⟨_, _, a, e, b, hp, ha, hU⟩ := hg
          have hir : i < r := by
            have := congrArg List.length hp
            simp at this; omega
          have he : e = c' ⟨i, hir⟩ := by
            have h1 : (List.ofFn c')[i]? = some e := by
              rw [hp, List.getElem?_append_right (by omega), ha, Nat.sub_self]; rfl
            rw [List.getElem?_eq_getElem (by simpa using hir), List.getElem_ofFn] at h1
            exact (Option.some.inj h1).symm
          apply hi
          have e1 := F.U_lev _ _ hU
          have e2 := F.U_lev _ _ hmem
          rw [he, show F.lvl (c' ⟨i, hir⟩) = F.lvl (c ⟨i, hir⟩) from F.lvl_rev _,
            ← F.rows_lev _ _ (hv.mem ⟨i, hir⟩), lev_iter F hh] at e1
          rw [show F.lvl (c' ⟨m, hmr⟩) = F.lvl (c ⟨m, hmr⟩) from F.lvl_rev _,
            ← F.rows_lev _ _ (hv.mem ⟨m, hmr⟩), lev_iter F hh] at e2
          have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (add_left_cancel (e1.symm.trans e2))
          rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hir rk),
            Nat.mod_eq_of_lt (lt_of_lt_of_le hmr rk)] at this
      · have g : GA x0 l m (List.ofFn c') := ⟨p1, back, by rw [← hmv, p2]; exact after m hmr hm.le⟩
        refine le_trans (le_of_eq (if_pos g).symm) (le_trans (single_le_sum (f := fun m =>
          if GA x0 l m (List.ofFn c') then wt F y (List.ofFn c') else 0) (fun _ _ => by
            split_ifs <;> first | exact wt_nonneg F _ _ | exact le_rfl) (mem_Ico.2 ⟨hmr, hm⟩))
          (le_add_of_nonneg_right (sum_nonneg fun _ _ => by
            split_ifs <;> first | exact wt_nonneg F _ _ | exact le_rfl)))
    · obtain ⟨i, _, hi⟩ := mem_biUnion.1 hs
      have hmem : v ∈ F.U (c' i) := by rw [show F.U (c' i) = F.U (c i) from F.U_rev _]; exact hi
      have g : GB x0 l i (List.ofFn c') := by
        refine ⟨p1, back, (List.ofFn c').take i, c' i, (List.ofFn c').drop (i + 1), ?_,
          by simp [i.2.le], hmem⟩
        have := List.drop_eq_getElem_cons (l := List.ofFn c') (i := i) (by simp)
        rw [List.getElem_ofFn] at this
        rw [Fin.eta] at this
        rw [← this, List.take_append_drop]
      refine le_trans (le_of_eq (if_pos g).symm) (le_trans (single_le_sum (f := fun i =>
        if GB x0 l i (List.ofFn c') then wt F y (List.ofFn c') else 0) (fun _ _ => by
          split_ifs <;> first | exact wt_nonneg F _ _ | exact le_rfl) (mem_range.2 i.2))
        (le_add_of_nonneg_left (sum_nonneg fun _ _ => by
          split_ifs <;> first | exact wt_nonneg F _ _ | exact le_rfl)))
  -- enlarge to all data and split
  have step1 : ∑ d ∈ Df, wt F y ((List.ofFn d.2.2).map F.rev) ≤
      ∑ l : Fin (R + 1), ∑ x0, ∑ p ∈ words κ r, Sm x0 l p := by
    calc ∑ d ∈ Df, wt F y ((List.ofFn d.2.2).map F.rev)
        ≤ ∑ d ∈ Df, Sm (φ d).1 (φ d).2.1 (List.ofFn (φ d).2.2) :=
          sum_le_sum fun d hd => (ew d).le.trans (dom d hd)
      _ = ∑ t ∈ Df.image φ, Sm t.1 t.2.1 (List.ofFn t.2.2) :=
          (sum_image (f := fun t : Dc ι κ R r => Sm t.1 t.2.1 (List.ofFn t.2.2)) inj.injOn).symm
      _ ≤ ∑ t : Dc ι κ R r, Sm t.1 t.2.1 (List.ofFn t.2.2) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Sm0 _ _ _
      _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]
          rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_congr rfl fun x0 _ => sum_ofFn r (Sm x0 l)
  refine step1.trans ?_
  have perl : ∀ l : Fin (R + 1), ∑ x0, ∑ p ∈ words κ r, Sm x0 l p ≤
      F.C₂ ^ r * η * (R + 1 + r * (2 * F.N * F.L)) := by
    intro l
    have split : ∑ x0, ∑ p ∈ words κ r, Sm x0 l p =
        (∑ m ∈ Ico r (l : ℕ), ∑ x0, ∑ p ∈ words κ r, if GA x0 l m p then wt F y p else 0) +
          ∑ i ∈ range r, ∑ x0, ∑ p ∈ words κ r, if GB x0 l i p then wt F y p else 0 := by
      simp only [hSm, sum_add_distrib]
      congr 1
      · rw [sum_comm (s := Ico r (l : ℕ))]
        exact sum_congr rfl fun x0 _ => sum_comm
      · rw [sum_comm (s := range r)]
        exact sum_congr rfl fun x0 _ => sum_comm
    rw [split]
    have P1 : ∀ m ∈ Ico r (l : ℕ), (∑ x0, ∑ p ∈ words κ r,
        if GA x0 l m p then wt F y p else 0) ≤ F.C₂ ^ r * η := by
      intro m _
      set z := (y.symm : ι → ι)^[m - r] v with hz
      have hl : Function.LeftInverse (y.symm : ι → ι) y := y.symm_apply_apply
      refine le_trans (le_trans (sum_le_sum fun x0 _ => sum_le_sum fun p _ => ?_)
        (cyc_first F r y z (l - r))) ?_
      · split_ifs with h1 h2
        · exact le_rfl
        · refine absurd ⟨h1.1, ?_, h1.2.1⟩ h2
          rw [hz, h1.2.2]
          exact (hl.iterate (m - r) _).symm
        · exact wt_nonneg F _ _
        · exact le_rfl
      · exact (W_le F hy _ _ _).trans
          (mul_le_mul_of_nonneg_left (disp r (by omega) _ _) (pow_nonneg C0 _))
    have P2 : ∀ i ∈ range r, (∑ x0, ∑ p ∈ words κ r,
        if GB x0 l i p then wt F y p else 0) ≤ F.C₂ ^ r * η * (2 * F.N * F.L) := by
      intro i hi
      rw [mem_range] at hi
      obtain ⟨s, hs⟩ : ∃ s, i + (1 + s) = r := ⟨r - 1 - i, by omega⟩
      set Φ : κ → ι → ℝ := fun c x => ∑ x0, ∑ a ∈ words κ i, ∑ b ∈ words κ s,
        if ok F y a x0 ∧ walk F y a x0 = x ∧ ok F y b (y (F.sg c x)) ∧
          f^[l - r] (walk F y b (y (F.sg c x))) = x0 then wt F y a * wt F y b else 0 with hΦ
      have h1 : (∑ x0, ∑ p ∈ words κ r, if GB x0 l i p then wt F y p else 0) ≤
          ∑ c ∈ univ.filter (fun c => v ∈ F.U c), F.K y c * ∑ x ∈ F.rows c, Φ c x := by
        have h2 : ∀ x0, (∑ p ∈ words κ r, if GB x0 l i p then wt F y p else 0) ≤
            ∑ c ∈ univ.filter (fun c => v ∈ F.U c), F.K y c * ∑ x ∈ F.rows c,
              ∑ a ∈ words κ i, ∑ b ∈ words κ s,
                if ok F y a x0 ∧ walk F y a x0 = x ∧ ok F y b (y (F.sg c x)) ∧
                  f^[l - r] (walk F y b (y (F.sg c x))) = x0 then wt F y a * wt F y b else 0 := by
          intro x0
          have e : ∑ p ∈ words κ r, (if GB x0 l i p then wt F y p else 0) =
              ∑ a ∈ words κ i, ∑ c, ∑ b ∈ words κ s,
                if GB x0 l i (a ++ c :: b) then wt F y (a ++ c :: b) else 0 := by
            rw [show words κ r = words κ (i + (s + 1)) by congr 1; omega, words_add]
            exact sum_congr rfl fun a _ => sum_words_succ _ _
          rw [e, sum_comm, sum_filter]
          refine sum_le_sum fun c _ => ?_
          have term : ∀ a ∈ words κ i, ∀ b ∈ words κ s,
              (if GB x0 l i (a ++ c :: b) then wt F y (a ++ c :: b) else 0) ≤
              if v ∈ F.U c then F.K y c * ∑ x ∈ F.rows c,
                (if ok F y a x0 ∧ walk F y a x0 = x ∧ ok F y b (y (F.sg c x)) ∧
                  f^[l - r] (walk F y b (y (F.sg c x))) = x0 then wt F y a * wt F y b else 0)
              else 0 := by
            intro a ha b _
            have nn : 0 ≤ if v ∈ F.U c then F.K y c * ∑ x ∈ F.rows c,
                (if ok F y a x0 ∧ walk F y a x0 = x ∧ ok F y b (y (F.sg c x)) ∧
                  f^[l - r] (walk F y b (y (F.sg c x))) = x0 then wt F y a * wt F y b else 0)
                else 0 := by
              split_ifs
              · refine mul_nonneg (F.K0 _ _) (sum_nonneg fun _ _ => ?_)
                split_ifs
                · exact mul_nonneg (wt_nonneg F _ _) (wt_nonneg F _ _)
                · exact le_rfl
              · exact le_rfl
            by_cases g : GB x0 l i (a ++ c :: b)
            swap
            · rw [if_neg g]; exact nn
            rw [if_pos g]
            obtain ⟨g1, g2, a', c2, b', hp, ha', hU⟩ := g
            obtain ⟨_, hcb⟩ := List.append_inj hp (by rw [ha', mem_words.1 ha])
            obtain ⟨hc, _⟩ := List.cons.inj hcb
            subst hc
            rw [ok_append] at g1
            obtain ⟨oa, om, ob⟩ := g1
            rw [walk_append] at g2
            rw [if_pos hU, wt_append, wt_cons, mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ (F.K0 _ _)
            refine le_trans (le_of_eq (if_pos ⟨oa, rfl, ob, g2⟩).symm)
              (single_le_sum (f := fun x => if ok F y a x0 ∧ walk F y a x0 = x ∧
                ok F y b (y (F.sg c x)) ∧ f^[l - r] (walk F y b (y (F.sg c x))) = x0 then
                  wt F y a * wt F y b else 0) (fun _ _ => by
                split_ifs
                · exact mul_nonneg (wt_nonneg F _ _) (wt_nonneg F _ _)
                · exact le_rfl) om)
          refine (sum_le_sum fun a ha => sum_le_sum fun b hb => term a ha b hb).trans (le_of_eq ?_)
          split_ifs
          · simp only [← mul_sum]
            congr 1
            rw [sum_comm (s := F.rows c)]
            exact sum_congr rfl fun a _ => sum_comm
          · simp
        refine (sum_le_sum fun x0 _ => h2 x0).trans (le_of_eq ?_)
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [← mul_sum, sum_comm]
      refine h1.trans ?_
      have h3 : ∀ c, F.K y c * ∑ x ∈ F.rows c, Φ c x ≤
          F.K y c * ((2 * F.L) * (F.C₂ ^ (i + s) * η)) := by
        intro c
        by_cases hk : F.K y c = 0
        · simp [hk]
        refine mul_le_mul_of_nonneg_left ?_ (F.K0 _ _)
        have hc : (F.rows c).card ≤ 2 * F.L := by
          rcases F.K_adm y c hk with h | ⟨_, h⟩ <;> omega
        refine (sum_le_sum fun x _ => cyc_second F r η η0 r0 hr disp hy i s (l - r) hs c x).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg (pow_nonneg C0 _) η0)
      refine (sum_le_sum fun c _ => h3 c).trans ?_
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (sum_U_le F hy v) (mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg C0 _) η0))).trans (le_of_eq ?_)
      rw [show r = (i + s) + 1 by omega, pow_succ]; ring
    refine (add_le_add (sum_le_sum P1) (sum_le_sum P2)).trans ?_
    rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
    have hc : ((Ico r (l : ℕ)).card : ℝ) ≤ R + 1 := by
      have : (Ico r (l : ℕ)).card ≤ R + 1 := by
        rw [Nat.card_Ico]; have := l.2; omega
      exact_mod_cast this
    have hb : 0 ≤ F.C₂ ^ r * η := mul_nonneg (pow_nonneg C0 _) η0
    have := mul_le_mul_of_nonneg_right hc hb
    calc _ ≤ (R + 1) * (F.C₂ ^ r * η) + r * (F.C₂ ^ r * η * (2 * F.N * F.L)) := by
          exact add_le_add this le_rfl
      _ = _ := by ring
  refine (sum_le_sum fun l _ => perl l).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end

end Combined.Landmarks
