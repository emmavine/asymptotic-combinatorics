module

public import RuskeySavage.Crossing.RemovingChords
public import RuskeySavage.Tools.AdmissibleTests

@[expose] public section

/-!
# The crossing proposition: the last draw, and the rows that it spoils

Each group has a uniform variable with `L` values. The vertical of `base z` is taken (`sel`) when the
variable of its group has the value `idx`. A position is `touched` when its own vertical or the vertical of
its prescribed partner is taken. At least half of the rows of a list stay untouched.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- Independent uniform variables with `L` values. -/
@[reducible] noncomputable def unifP (n L : ℕ) (hL : 0 < L) : FinProd where
  ι := V n
  Ω := fun _ => Fin L
  p := fun _ _ => 1 / L
  p_nonneg := fun _ _ => by positivity
  p_sum := fun _ => by
    have : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self this]

/-- The data of the draw. -/
structure Draw (n L : ℕ) (s : Fin n) where
  M : Finset (Sym2 (V n))
  S : Finset (V n)
  g : V n → V n
  idx : V n → Fin L
  hL : 0 < L
  hM : ∀ v, deg M v ≤ 1
  hS : ∀ x ∈ S, x s = false
  hg : Grouping S isgn g idx

namespace Draw

variable {L : ℕ} {s : Fin n} (d : Draw n L s)

noncomputable abbrev Pr : FinProd := unifP n L d.hL

/-- The value of the variable `i`. -/
def val (ω : d.Pr.Outcome) (i : V n) : Fin L := ω i

/-- The variable read at `z`. -/
def ix (z : V n) : V n := if base s z ∈ d.S then d.g (base s z) else base s z

/-- The vertical at `z` is taken. -/
def sel (ω : d.Pr.Outcome) (z : V n) : Prop := base s z ∈ d.S ∧ d.val ω (d.g (base s z)) = d.idx (base s z)

instance (ω : d.Pr.Outcome) (z : V n) : Decidable (d.sel ω z) := by unfold sel; infer_instance

def touched (ω : d.Pr.Outcome) (z : V n) : Prop := d.sel ω z ∨ ∃ w, s(z, w) ∈ d.M ∧ d.sel ω w

instance (ω : d.Pr.Outcome) (z : V n) : Decidable (d.touched ω z) := by unfold touched; infer_instance

/-- The spoiled rows. -/
def lost (T : Finset (Finset (V n))) (ω : d.Pr.Outcome) : Finset (Finset (V n)) :=
  T.filter fun r => ∃ z ∈ r, d.touched ω z

lemma sel_dep {ω η : d.Pr.Outcome} {z : V n} (h : ω (d.ix z) = η (d.ix z)) : d.sel ω z ↔ d.sel η z := by
  unfold sel val
  refine and_congr_right fun hz => ?_
  unfold ix at h
  rw [if_pos hz] at h
  rw [h]

/-- The variables read by a set of positions. -/
def readsT (T : Finset (Finset (V n))) : Finset (V n) :=
  (T.biUnion id).biUnion fun z => insert (d.ix z) ((univ.filter fun w => s(z, w) ∈ d.M).image d.ix)

lemma lost_dep (T : Finset (Finset (V n))) {ω η : d.Pr.Outcome} (h : ∀ i ∈ d.readsT T, ω i = η i) :
    d.lost T ω = d.lost T η := by
  unfold lost
  refine filter_congr fun r hr => ?_
  refine exists_congr fun z => and_congr_right fun hz => ?_
  have hzT : z ∈ T.biUnion id := mem_biUnion.2 ⟨r, hr, hz⟩
  unfold touched
  refine or_congr (d.sel_dep (h _ (mem_biUnion.2 ⟨z, hzT, mem_insert_self _ _⟩))) ?_
  refine exists_congr fun w => and_congr_right fun hw => ?_
  exact d.sel_dep (h _ (mem_biUnion.2 ⟨z, hzT, mem_insert_of_mem (mem_image_of_mem _
    (mem_filter.2 ⟨mem_univ _, hw⟩))⟩))

lemma partner_card (z : V n) : (univ.filter fun w => s(z, w) ∈ d.M).card ≤ 1 := by
  refine card_le_one.2 fun w hw w' hw' => ?_
  have h1 := (mem_filter.1 hw).2
  have h2 := (mem_filter.1 hw').2
  have h3 := eq_of_deg_le_one (d.hM z) h1 h2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  exact Sym2.congr_right.1 h3

lemma card_readsT_le (T : Finset (Finset (V n))) (hT : ∀ r ∈ T, r.card ≤ 3) :
    (d.readsT T).card ≤ 6 * T.card := by
  have h1 : (T.biUnion id).card ≤ T.card * 3 :=
    card_biUnion_le.trans ((sum_le_sum fun r hr => hT r hr).trans (by rw [sum_const, smul_eq_mul]))
  have h2 : (d.readsT T).card ≤ (T.biUnion id).card * 2 := by
    refine card_biUnion_le.trans ((sum_le_sum fun z _ => ?_).trans (by rw [sum_const, smul_eq_mul]))
    refine (card_insert_le _ _).trans ?_
    have := card_image_le (s := univ.filter fun w => s(z, w) ∈ d.M) (f := d.ix)
    have := d.partner_card z
    omega
  omega

/-! ## Probabilities -/

lemma expect_val (i : V n) (t : Fin L) :
    d.Pr.expect (fun ω => if d.val ω i = t then (1 : ℝ) else 0) = 1 / L := by
  have h := ProductExpectations.expect_coord1 d.Pr (fun _ a => if (a : Fin L) = t then (1 : ℝ) else 0) i
  refine h.trans ?_
  change ∑ a : Fin L, 1 / (L : ℝ) * (if a = t then (1 : ℝ) else 0) = 1 / L
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' univ t, if_pos (mem_univ _)]

lemma expect_le {f g : d.Pr.Outcome → ℝ} (h : ∀ ω, f ω ≤ g ω) : d.Pr.expect f ≤ d.Pr.expect g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (d.Pr.weight_nonneg ω)

lemma expect_add' (f g : d.Pr.Outcome → ℝ) :
    d.Pr.expect (fun ω => f ω + g ω) = d.Pr.expect f + d.Pr.expect g := by
  unfold FinProd.expect; rw [← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring

lemma expect_sum' {β : Type*} (t : Finset β) (f : β → d.Pr.Outcome → ℝ) :
    d.Pr.expect (fun ω => ∑ b ∈ t, f b ω) = ∑ b ∈ t, d.Pr.expect (f b) :=
  Combined.Proofs.expect_sum d.Pr t f

lemma expect_sel (z : V n) : d.Pr.expect (fun ω => if d.sel ω z then (1 : ℝ) else 0) ≤ 1 / L := by
  by_cases hz : base s z ∈ d.S
  · have e : (fun ω => if d.sel ω z then (1 : ℝ) else 0) =
        fun ω => if d.val ω (d.g (base s z)) = d.idx (base s z) then (1 : ℝ) else 0 := by
      funext ω
      exact if_congr ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩ rfl rfl
    rw [e, d.expect_val]
  · have e : (fun ω => if d.sel ω z then (1 : ℝ) else 0) = fun _ => 0 := by
      funext ω; exact if_neg fun h => hz h.1
    rw [e, d.Pr.expect_const]; positivity

lemma expect_touched (z : V n) :
    d.Pr.expect (fun ω => if d.touched ω z then (1 : ℝ) else 0) ≤ 2 / L := by
  set W := univ.filter fun w => s(z, w) ∈ d.M with hW
  have h1 : ∀ ω, (if d.touched ω z then (1 : ℝ) else 0) ≤
      (if d.sel ω z then (1 : ℝ) else 0) + ∑ w ∈ W, (if d.sel ω w then (1 : ℝ) else 0) := by
    intro ω
    have h0 : ∀ w, (0 : ℝ) ≤ if d.sel ω w then 1 else 0 := fun w => by split_ifs <;> norm_num
    by_cases h : d.touched ω z
    · rw [if_pos h]
      rcases h with h | ⟨w, hw, h⟩
      · rw [if_pos h]
        exact le_add_of_nonneg_right (sum_nonneg fun w _ => h0 w)
      · have h2 := single_le_sum (f := fun w => if d.sel ω w then (1 : ℝ) else 0)
          (fun w _ => h0 w) (show w ∈ W from mem_filter.2 ⟨mem_univ _, hw⟩)
        rw [if_pos h] at h2
        exact h2.trans (le_add_of_nonneg_left (h0 z))
    · rw [if_neg h]
      exact add_nonneg (h0 z) (sum_nonneg fun w _ => h0 w)
  refine (d.expect_le h1).trans ?_
  rw [d.expect_add', d.expect_sum']
  have h2 : ∑ w ∈ W, d.Pr.expect (fun ω => if d.sel ω w then (1 : ℝ) else 0) ≤ 1 / L := by
    refine (sum_le_sum fun w _ => d.expect_sel w).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have : (W.card : ℝ) ≤ 1 := by exact_mod_cast d.partner_card z
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (one_mul _)
  have h3 := d.expect_sel z
  have : (1 : ℝ) / L + 1 / L = 2 / L := by ring
  linarith

lemma expect_lost (T : Finset (Finset (V n))) (hT : ∀ r ∈ T, r.card ≤ 3) :
    d.Pr.expect (fun ω => ((d.lost T ω).card : ℝ)) ≤ 6 * T.card / L := by
  have h1 : ∀ ω, ((d.lost T ω).card : ℝ) ≤
      ∑ r ∈ T, ∑ z ∈ r, (if d.touched ω z then (1 : ℝ) else 0) := by
    intro ω
    unfold lost
    rw [card_eq_sum_ones, sum_filter]
    push_cast
    refine sum_le_sum fun r _ => ?_
    have h0 : ∀ z, (0 : ℝ) ≤ if d.touched ω z then 1 else 0 := fun w => by split_ifs <;> norm_num
    split_ifs with h
    all_goals first
      | exact sum_nonneg fun z _ => h0 z
      | (obtain ⟨z, hz, h⟩ := h
         have h2 := single_le_sum (f := fun w => if d.touched ω w then (1 : ℝ) else 0)
           (fun w _ => h0 w) hz
         rwa [if_pos h] at h2)
  refine (d.expect_le h1).trans ?_
  rw [d.expect_sum']
  have h2 : ∀ r ∈ T, d.Pr.expect (fun ω => ∑ z ∈ r, (if d.touched ω z then (1 : ℝ) else 0)) ≤
      6 / L := by
    intro r hr
    rw [d.expect_sum']
    refine (sum_le_sum fun z _ => d.expect_touched z).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have : (r.card : ℝ) ≤ 3 := by exact_mod_cast hT r hr
    have h3 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 / L by positivity)
    have : (3 : ℝ) * (2 / L) = 6 / L := by ring
    linarith
  refine (sum_le_sum h2).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]; ring

/-- One variable changes the number of spoiled rows by at most `16`. -/
lemma lost_diff (T : Finset (Finset (V n))) (hdisj : ∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → Disjoint r r')
    (i : V n) {ω η : d.Pr.Outcome} (h : ∀ j, j ≠ i → ω j = η j) :
    (d.lost T ω).card ≤ (d.lost T η).card + 16 := by
  set G := d.S.filter fun x => d.g x = i ∧ d.idx x = d.val ω i with hG
  set G' := d.S.filter fun x => d.g x = i ∧ d.idx x = d.val η i with hG'
  set Q := (G ∪ G') ∪ (G ∪ G').image (fl s) with hQ
  set A := Q ∪ Q.biUnion (fun w => univ.filter fun z => s(w, z) ∈ d.M) with hA
  have hQc : Q.card ≤ 8 := by
    have h1 := card_union_le G G'
    have h2 : G.card ≤ 2 := d.hg.two i _
    have h3 : G'.card ≤ 2 := d.hg.two i _
    have h4 := card_image_le (s := G ∪ G') (f := fl s)
    have h5 := card_union_le (G ∪ G') ((G ∪ G').image (fl s))
    rw [hQ]; omega
  have hAc : A.card ≤ 16 := by
    have h1 : (Q.biUnion (fun w => univ.filter fun z => s(w, z) ∈ d.M)).card ≤ Q.card * 1 :=
      card_biUnion_le.trans ((sum_le_sum fun w _ => d.partner_card w).trans
        (by rw [sum_const, smul_eq_mul]))
    have h2 := card_union_le Q (Q.biUnion (fun w => univ.filter fun z => s(w, z) ∈ d.M))
    rw [hA]; omega
  -- a position whose status changes is in `Q`
  have hsel : ∀ w, ¬ (d.sel ω w ↔ d.sel η w) → w ∈ Q := by
    intro w hw
    have hb : base s w ∈ d.S := by
      by_contra hb
      exact hw ⟨fun h => absurd h.1 hb, fun h => absurd h.1 hb⟩
    have hgi : d.g (base s w) = i := by
      by_contra hgi
      refine hw (and_congr_right fun _ => ?_)
      unfold val
      rw [h _ hgi]
    have hmem : base s w ∈ G ∪ G' := by
      by_contra hmem
      rw [mem_union, not_or] at hmem
      refine hw ⟨fun h1 => absurd (mem_filter.2 ⟨hb, hgi, ?_⟩) hmem.1,
        fun h1 => absurd (mem_filter.2 ⟨hb, hgi, ?_⟩) hmem.2⟩
      · rw [← h1.2, hgi]
      · rw [← h1.2, hgi]
    rw [hQ]
    rcases base_or s w with e | e
    · rw [e] at hmem; exact mem_union_left _ hmem
    · exact mem_union_right _ (mem_image.2 ⟨_, hmem, by rw [e, fl_fl']⟩)
  have htouch : ∀ z, z ∉ A → (d.touched ω z ↔ d.touched η z) := by
    intro z hz
    have h1 : d.sel ω z ↔ d.sel η z := by
      by_contra h1
      exact hz (mem_union_left _ (hsel z h1))
    unfold touched
    refine or_congr h1 (exists_congr fun w => and_congr_right fun hw => ?_)
    by_contra h2
    refine hz (mem_union_right _ (mem_biUnion.2 ⟨w, hsel w h2, mem_filter.2 ⟨mem_univ _, ?_⟩⟩))
    rwa [Sym2.eq_swap]
  have hsub : d.lost T ω ⊆ d.lost T η ∪ T.filter fun r => ¬ Disjoint r A := by
    intro r hr
    obtain ⟨hrT, z, hz, ht⟩ := mem_filter.1 hr
    by_cases hrA : Disjoint r A
    · refine mem_union_left _ (mem_filter.2 ⟨hrT, z, hz, ?_⟩)
      exact (htouch z (Finset.disjoint_left.1 hrA hz)).1 ht
    · exact mem_union_right _ (mem_filter.2 ⟨hrT, hrA⟩)
  have hcnt : (T.filter fun r => ¬ Disjoint r A).card ≤ A.card := by
    have h1 : ∀ r ∈ T.filter (fun r => ¬ Disjoint r A), 1 ≤ (r ∩ A).card := by
      intro r hr
      have h2 := (mem_filter.1 hr).2
      rw [disjoint_iff_inter_eq_empty] at h2
      exact card_pos.2 (nonempty_iff_ne_empty.2 h2)
    have h2 : ((T.filter fun r => ¬ Disjoint r A).biUnion fun r => r ∩ A).card =
        ∑ r ∈ T.filter (fun r => ¬ Disjoint r A), (r ∩ A).card := by
      refine card_biUnion fun r hr r' hr' hne => ?_
      exact (hdisj r (mem_filter.1 hr).1 r' (mem_filter.1 hr').1 hne).mono inter_subset_left
        inter_subset_left
    have h3 := card_le_card (show ((T.filter fun r => ¬ Disjoint r A).biUnion fun r => r ∩ A) ⊆ A from
      biUnion_subset.2 fun r _ => inter_subset_right)
    have h4 := (sum_le_sum h1).trans (h2 ▸ h3)
    simpa using h4
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- **The bad event of one list**: more than half of the rows are spoiled. -/
def Bad (T : Finset (Finset (V n))) (ω : d.Pr.Outcome) : Prop := T.card < 2 * (d.lost T ω).card

lemma prob_bad (hL24 : 24 ≤ L) (T : Finset (Finset (V n))) (hT3 : ∀ r ∈ T, r.card ≤ 3)
    (hdisj : ∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → Disjoint r r') (hT : 0 < T.card) :
    d.Pr.prob (d.Bad T) ≤ 2 * Real.exp (-((T.card : ℝ) / 12288)) := by
  have hTR : (0 : ℝ) < T.card := by exact_mod_cast hT
  set f : d.Pr.Outcome → ℝ := fun ω => ((d.lost T ω).card : ℝ) with hf
  set c : d.Pr.ι → ℝ := fun i => if i ∈ d.readsT T then (16 : ℝ) else 0 with hc
  have hbd : d.Pr.BoundedDiff f c := by
    intro i ω η h
    simp only [hc]
    split_ifs with hi
    · have h1 := d.lost_diff T hdisj i h
      have h2 := d.lost_diff T hdisj i (ω := η) (η := ω) fun j hj => (h j hj).symm
      have h3 : (f ω) ≤ f η + 16 := by simp only [hf]; exact_mod_cast h1
      have h4 : (f η) ≤ f ω + 16 := by simp only [hf]; exact_mod_cast h2
      rw [abs_le]; constructor <;> linarith
    · have : d.lost T ω = d.lost T η := d.lost_dep T fun j hj => h j fun e => hi (e ▸ hj)
      simp only [hf, this, sub_self, abs_zero, le_refl]
  have hsq : ∑ i, c i ^ 2 ≤ 1536 * (T.card : ℝ) := by
    have e : ∀ i, c i ^ 2 = if i ∈ d.readsT T then (256 : ℝ) else 0 := fun i => by
      simp only [hc]; split_ifs <;> norm_num
    rw [sum_congr rfl fun i _ => e i, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    have : ((d.readsT T).card : ℝ) ≤ 6 * T.card := by exact_mod_cast d.card_readsT_le T hT3
    linarith
  have h1 := Combined.Proofs.prob_le_two_exp d.Pr hbd (V := 1536 * (T.card : ℝ))
    (t := (T.card : ℝ) / 4) (by positivity) hsq (by positivity)
  have hE : d.Pr.expect f ≤ T.card / 4 := by
    refine (d.expect_lost T hT3).trans ?_
    have hLR : (24 : ℝ) ≤ L := by exact_mod_cast hL24
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hLR (show (0 : ℝ) ≤ (T.card : ℝ) / 4 by positivity)
    linarith
  refine (d.Pr.prob_mono fun ω hω => ?_).trans (h1.trans_eq ?_)
  · have h2 : (T.card : ℝ) < 2 * f ω := by simp only [hf]; exact_mod_cast hω
    refine le_trans ?_ (le_abs_self _)
    linarith
  · have e : 2 * ((T.card : ℝ) / 4) ^ 2 / (1536 * T.card) = T.card / 12288 := by
      field_simp; ring
    rw [e]

lemma not_bad_good {T : Finset (Finset (V n))} {ω : d.Pr.Outcome} (h : ¬ d.Bad T ω) :
    T.card ≤ 2 * (T.filter fun r => ∀ z ∈ r, ¬ d.touched ω z).card := by
  have h1 := card_filter_add_card_filter_not (s := T) (fun r => ∃ z ∈ r, d.touched ω z)
  have h2 : T.filter (fun r => ¬ ∃ z ∈ r, d.touched ω z) =
      T.filter fun r => ∀ z ∈ r, ¬ d.touched ω z := filter_congr fun r _ => by push Not; rfl
  rw [h2] at h1
  unfold Bad lost at h
  omega

end Draw

end Combined.Proofs.Cr
