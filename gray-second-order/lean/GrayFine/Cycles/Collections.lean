module

public import GrayFine.Cycles.Counts
public import GrayFine.Cycles.Asymp
public import RS.WalkSpaces

/-!
# Section 8.1: the probability of a collection of cycles

The number of elements of the family in which all the cycles of a collection occur is bounded by Lemma 3.3.
-/

@[expose] public section

open SimpleGraph Finset Filter
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open Gray3.WalkCost (contacts edges edges_insert double_edges contact_bound)
open scoped Classical

noncomputable section

namespace GrayFine.Cycles

variable {d : ℕ}

/-! ### Edges inside a set -/

lemma edges_union (A S : Finset (V d)) :
    edges (Q d) (A ∪ S) ≤ edges (Q d) A + ∑ x ∈ S, contacts (Q d) (A ∪ S) x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hm (x : V d) : contacts (Q d) (A ∪ S) x ≤ contacts (Q d) (A ∪ insert x S) x :=
      card_le_card (filter_subset_filter _ (union_subset_union le_rfl (subset_insert _ _)))
    by_cases hA : x ∈ A
    · have he : A ∪ insert x S = A ∪ S := by
        rw [union_insert, insert_eq_of_mem (mem_union_left _ hA)]
      rw [he, sum_insert hx]
      omega
    · have hn : x ∉ A ∪ S := by simp [hA, hx]
      rw [sum_insert hx]
      have h1 : A ∪ insert x S = insert x (A ∪ S) := union_insert _ _ _
      have h2 : ∑ y ∈ S, contacts (Q d) (A ∪ S) y ≤ ∑ y ∈ S, contacts (Q d) (A ∪ insert x S) y :=
        sum_le_sum fun y _ => card_le_card (filter_subset_filter _ (union_subset_union le_rfl (subset_insert _ _)))
      have h3 := hm x
      rw [h1, edges_insert (Q d) hn] at *
      omega

lemma contacts_eq (S : Finset (V d)) (v : V d) : contacts (Q d) S v = (nbrs S v).card := by
  rw [contacts, nbrs]
  symm
  refine card_bij (fun i _ => bitFlip i v) (fun i hi => ?_) (fun i _ j _ h => RuskeySavage.flip_inj_left h) fun w hw => ?_
  · exact mem_filter.mpr ⟨(mem_filter.mp hi).2, RuskeySavage.adj_flip i v⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨j, rfl⟩ := RuskeySavage.adj_iff_flip.mp h2
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, h1⟩, rfl⟩

lemma contacts_swap (S S' : Finset (V d)) : ∑ x ∈ S, contacts (Q d) S' x = ∑ y ∈ S', contacts (Q d) S y := by
  simp only [contacts, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [(Q d).adj_comm]

lemma inner_le (U : Finset (V d)) : 2 * inner U ≤ d * U.card := by
  rw [inner, double_edges]
  refine (sum_le_card_nsmul _ _ d fun x _ => contact_bound U x).trans_eq ?_
  rw [smul_eq_mul, mul_comm]

/-- The estimate of `e(U ∪ W)`. -/
lemma inner_union {H S : Finset (V d)} {a : ℝ} (hH : ∀ v, ((nbrs H v).card : ℝ) ≤ a) (U : Finset (V d)) :
    (inner (U ∪ (H ∪ S)) : ℝ) ≤ inner U + d * S.card + (U.card + H.card) * a := by
  have h1 := edges_union (U ∪ H) S
  have h2 := edges_union U H
  have h3 : ∑ x ∈ S, contacts (Q d) (U ∪ H ∪ S) x ≤ S.card * d := by
    simpa using sum_le_card_nsmul S _ d fun x _ => contact_bound (U ∪ H ∪ S) x
  have h4 : ((∑ x ∈ H, contacts (Q d) (U ∪ H) x : ℕ) : ℝ) ≤ (U.card + H.card) * a := by
    rw [contacts_swap]
    push_cast
    have h5 : ∀ y ∈ U ∪ H, (contacts (Q d) H y : ℝ) ≤ a := fun y _ => by rw [contacts_eq]; exact hH y
    refine (sum_le_card_nsmul _ _ a h5).trans ?_
    rw [nsmul_eq_mul]
    have ha : 0 ≤ a := (Nat.cast_nonneg _).trans (hH (fun _ => false))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le U H) ha
  rw [← union_assoc]
  have h6 : (inner (U ∪ H ∪ S) : ℝ) ≤ inner (U ∪ H) + S.card * d := by
    unfold inner
    exact_mod_cast h1.trans (Nat.add_le_add_left h3 _)
  have h7 : (inner (U ∪ H) : ℝ) ≤ inner U + (∑ x ∈ H, contacts (Q d) (U ∪ H) x : ℕ) := by exact_mod_cast h2
  linarith

/-! ### The data of one layer -/

/-- The set `J` of the vertices with a jump, and the jumps. -/
abbrev JJ (H : Finset (V d)) (R : SimpleGraph (V d)) : Finset (V d) := H ∪ ends R

/-- A large family of sets of horizontal edges of one layer. -/
structure Fam (C : ℝ) (B H : Finset (V d)) (R π : SimpleGraph (V d)) (𝒳 : Finset (SimpleGraph (V d))) : Prop where
  goodB : GoodB B
  goodH : GoodHoles B H
  adm : Admissible B R
  pair : Pairing H π
  ne : 𝒳.Nonempty
  layer : ∀ X ∈ 𝒳, LayerGraph B H R X
  big : 2 ^ d * (Real.log d - 1) - (H.card + (ends R).card) / 2 * Real.log (d / 2) - T d * Real.log d
        - C * T d ≤ Real.log 𝒳.card

variable {C : ℝ} {B H : Finset (V d)} {R π : SimpleGraph (V d)} {𝒳 : Finset (SimpleGraph (V d))}

lemma Fam.disj (h : Fam C B H R π 𝒳) : Disjoint H (ends R) :=
  disjoint_of_subset_left h.goodH.sub h.adm.disj.symm

lemma Fam.jumps (h : Fam C B H R π 𝒳) : Jumps (JJ H R) (R ⊔ π) := by
  constructor
  · intro v
    by_cases hv : v ∈ ends R
    · have h1 : (R ⊔ π).neighborSet v = R.neighborSet v := by
        ext w
        refine ⟨fun h' => h'.resolve_right fun hp => ?_, Or.inl⟩
        exact Finset.disjoint_left.mp h.disj (h.pair.sub (mem_ends.mpr ⟨w, hp⟩)) hv
      rw [deg, h1]
      exact h.adm.matching v
    · have h1 : (R ⊔ π).neighborSet v = π.neighborSet v := by
        ext w
        exact ⟨fun h' => h'.resolve_left fun hp => hv (mem_ends.mpr ⟨w, hp⟩), Or.inr⟩
      rw [deg, h1]
      exact h.pair.matching v
  · rintro u v (h' | h')
    · exact mem_union_right _ (mem_ends.mpr ⟨v, h'⟩)
    · exact mem_union_left _ (h.pair.sub (mem_ends.mpr ⟨v, h'⟩))

lemma Fam.legal (h : Fam C B H R π 𝒳) : ∀ X ∈ 𝒳, Legal (JJ H R) (R ⊔ π) X := by
  intro X hX
  have hL := h.layer X hX
  refine ⟨hL.le, hL.deg_eq, ?_⟩
  rintro u v hu (h' | h')
  · exact hL.disj _ _ hu h'
  · exact hL.notB _ _ hu ⟨h.goodH.sub (h.pair.sub (mem_ends.mpr ⟨v, h'⟩)),
      h.goodH.sub (h.pair.sub (mem_ends.mpr ⟨u, h'.symm⟩))⟩

lemma Fam.pos (h : Fam C B H R π 𝒳) : (0 : ℝ) < 𝒳.card := by exact_mod_cast card_pos.mpr h.ne

lemma T_pos (hd : 0 < d) : 0 < T d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold T
  positivity

lemma T_mul (hd : 0 < d) (a : ℝ) : 2 ^ d * (d : ℝ) ^ (-(28 / 25) + a : ℝ) = T d * (d : ℝ) ^ a := by
  rw [Real.rpow_add (by exact_mod_cast hd), T, mul_assoc]

/-- Total number of horizontal edges. -/
def tot (D : Finset (SimpleGraph (V d))) : ℕ := ∑ κ ∈ D, len κ

/-- The counts for a collection of cycles that occur together. -/
lemma tot_shake {J : Finset (V d)} {P X : SimpleGraph (V d)} (h : Legal J P X) {D : Finset (SimpleGraph (V d))}
    (hD : D ⊆ cyc P X) :
    2 * tot D + (J ∩ verts D).card = 2 * (verts D).card ∧ (verts D).card ≤ 2 * tot D ∧ tot D ≤ (verts D).card := by
  have hdis : ((D : Finset _) : Set (SimpleGraph (V d))).PairwiseDisjoint ends :=
    fun κ hκ κ' hκ' hne => h.disjoint (hD hκ) (hD hκ') hne
  have h1 : (verts D).card = ∑ κ ∈ D, (ends κ).card := card_biUnion hdis
  have h2 : (J ∩ verts D).card = ∑ κ ∈ D, (J ∩ ends κ).card := by
    rw [verts, inter_biUnion, card_biUnion fun κ hκ κ' hκ' hne => disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right (h.disjoint (hD hκ) (hD hκ') hne))]
  rw [h1, h2, tot, mul_sum, mul_sum, ← sum_add_distrib]
  exact ⟨sum_congr rfl fun κ hκ => h.shake (hD hκ), sum_le_sum fun κ hκ => h.ends_le (hD hκ),
    sum_le_sum fun κ hκ => h.len_le (hD hκ)⟩

/-- **The probability of a collection**, (8.2). -/
theorem hits_bound (hU : HoledUpper) (C : ℝ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (B H : Finset (V d)) (R π : SimpleGraph (V d)) (𝒳 : Finset (SimpleGraph (V d))), Fam C B H R π 𝒳 →
    ∀ D : Finset (SimpleGraph (V d)), ((hits (R ⊔ π) 𝒳 D).card : ℝ) ≤ 𝒳.card *
      Real.exp (T d * Real.log d + C₁ * (T d + (verts D).card * (d : ℝ) ^ (-(898 / 1000) : ℝ) + inner (verts D) / d)
        - tot D * Real.log d) := by
  obtain ⟨C', d₀, hU⟩ := hU
  set K := max C' 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨8 * K + |C|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop d₀, eventually_ge_atTop 2, ev_log 1 (a := -2) (b := -(28 / 25)) 1 (by norm_num),
    ev_log 1 (a := -(1999 / 1000)) (b := -(28 / 25)) 1 (by norm_num),
    ev_const (a := -(1898 / 1000)) (b := -(28 / 25)) 1 (by norm_num),
    ev_log 1 (a := -1) (b := 0) 1 (by norm_num),
    ev_log 1 (a := -1) (b := -(898 / 1000)) 2 (by norm_num),
    ev_const (a := -(899 / 1000)) (b := -(898 / 1000)) 2 (by norm_num)] with d hd₀ hd2 e1 e2 e3 e4 e5 e6
  intro B H R π 𝒳 h D
  have hd : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hT := T_pos hd
  rcases (hits (R ⊔ π) 𝒳 D).eq_empty_or_nonempty with he | ⟨X, hX⟩
  · rw [he, card_empty, Nat.cast_zero]
    exact mul_nonneg h.pos.le (Real.exp_pos _).le
  obtain ⟨hX𝒳, hD⟩ := mem_filter.mp hX
  have hleg := h.legal X hX𝒳
  obtain ⟨s1, s2, s3⟩ := tot_shake hleg hD
  have hhol : (holed (verts D) (JJ H R \ verts D)).Nonempty := ⟨_, hleg.rest hD⟩
  have hup := hU d hd₀ (verts D) (JJ H R \ verts D) disjoint_sdiff_self_right hhol
  have hcard := hits_card h.legal D
  have hpos : (0 : ℝ) < (hits (R ⊔ π) 𝒳 D).card := by exact_mod_cast card_pos.mpr ⟨X, hX⟩
  have hlog : Real.log (hits (R ⊔ π) 𝒳 D).card ≤ Real.log (holed (verts D) (JJ H R \ verts D)).card :=
    Real.log_le_log hpos (by exact_mod_cast hcard)
  -- sizes
  have hS := h.adm.card
  have hH := h.goodH.card
  have hJ : ((JJ H R).card : ℝ) = H.card + (ends R).card := by exact_mod_cast card_union_of_disjoint h.disj
  have hW : ((JJ H R \ verts D).card : ℝ) = H.card + (ends R).card - (JJ H R ∩ verts D).card := by
    have : (JJ H R \ verts D).card + (JJ H R ∩ verts D).card = (JJ H R).card := card_sdiff_add_card_inter _ _
    rw [← hJ, ← this]
    push_cast
    ring
  have hin : (inner (verts D ∪ JJ H R \ verts D) : ℝ) ≤
      inner (verts D) + d * (ends R).card + ((verts D).card + H.card) * (d : ℝ) ^ (101 / 1000 : ℝ) := by
    rw [union_sdiff_self_eq_union]
    refine inner_union (fun v => le_trans ?_ (h.goodB.nbr v)) _
    exact_mod_cast card_le_card (monotone_filter_right _ fun i _ hi => h.goodH.sub hi)
  set L := Real.log d
  set U := ((verts D).card : ℝ)
  set I := ((JJ H R ∩ verts D).card : ℝ)
  set l := (tot D : ℝ)
  set N := ((ends R).card : ℝ)
  set h' := (H.card : ℝ)
  set E := (inner (verts D) : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hd)
  have s1' : 2 * l + I = 2 * U := by simp only [l, I, U]; exact_mod_cast s1
  have s3' : l ≤ U := by simp only [l, U]; exact_mod_cast s3
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hI0 : 0 ≤ I := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hH0 : 0 ≤ h' := Nat.cast_nonneg _
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hl2 : Real.log (d / 2) = L - Real.log 2 := Real.log_div hdr.ne' (by norm_num)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- the errors
  have hrp (a : ℝ) : (d : ℝ) ^ a / d = (d : ℝ) ^ (a - 1) := by rw [Real.rpow_sub hdr, Real.rpow_one]
  have hV : (0 : ℝ) < 2 ^ d := by positivity
  have f1 : 2 ^ d * L / d ^ 2 ≤ T d := by
    have : (d : ℝ) ^ (-2 : ℝ) = 1 / d ^ 2 := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hdr.le, Real.rpow_natCast, one_div]
    rw [this] at e1
    calc 2 ^ d * L / d ^ 2 = 2 ^ d * (1 * (1 / d ^ 2) * L ^ 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 hV.le
  have f2 : h' * L / d ≤ T d := by
    calc h' * L / d ≤ 2 ^ d * (d : ℝ) ^ (-(999 / 1000) : ℝ) * L / d := by gcongr
      _ = 2 ^ d * (1 * ((d : ℝ) ^ (-(999 / 1000) : ℝ) / d) * L ^ 1) := by ring
      _ ≤ 2 ^ d * (d : ℝ) ^ (-(28 / 25) : ℝ) := by
        rw [hrp, show (-(999 / 1000) - 1 : ℝ) = -(1999 / 1000) by norm_num]
        exact mul_le_mul_of_nonneg_left e2 hV.le
  have f3 : h' * (d : ℝ) ^ (101 / 1000 : ℝ) / d ≤ T d := by
    calc h' * (d : ℝ) ^ (101 / 1000 : ℝ) / d
        ≤ 2 ^ d * (d : ℝ) ^ (-(999 / 1000) : ℝ) * (d : ℝ) ^ (101 / 1000 : ℝ) / d := by gcongr
      _ = 2 ^ d * (1 * ((d : ℝ) ^ (-(999 / 1000) : ℝ) * (d : ℝ) ^ (101 / 1000 : ℝ) / d)) := by ring
      _ ≤ 2 ^ d * (d : ℝ) ^ (-(28 / 25) : ℝ) := by
        rw [← Real.rpow_add hdr, hrp, show (-(999 / 1000) + 101 / 1000 - 1 : ℝ) = -(1898 / 1000) by norm_num]
        exact mul_le_mul_of_nonneg_left e3 hV.le
  have f4 : L / d ≤ 1 := by
    rw [Real.rpow_neg_one, Real.rpow_zero] at e4
    calc L / d = 1 * (d : ℝ)⁻¹ * L ^ 1 := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := e4
  have f5 : N * L / d ≤ 5 / 2 * T d := by
    calc N * L / d = N * (L / d) := by ring
      _ ≤ N * 1 := by gcongr
      _ ≤ _ := by linarith
  have f6 : U * (L / d + (d : ℝ) ^ (101 / 1000 : ℝ) / d) ≤ U * (d : ℝ) ^ (-(898 / 1000) : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ hU0
    rw [hrp, show (101 / 1000 - 1 : ℝ) = -(899 / 1000) by norm_num]
    rw [Real.rpow_neg_one] at e5
    have : L / d = (d : ℝ)⁻¹ * L ^ 1 := by rw [div_eq_mul_inv]; ring
    rw [this]
    linarith
  have f7 : ((U + (h' + N - I)) * L + inner (verts D ∪ JJ H R \ verts D)) / d ≤
      7 * T d + U * (d : ℝ) ^ (-(898 / 1000) : ℝ) + E / d := by
    have : ((U + (h' + N - I)) * L + inner (verts D ∪ JJ H R \ verts D)) / d ≤
        ((U + (h' + N)) * L + (E + d * N + (U + h') * (d : ℝ) ^ (101 / 1000 : ℝ))) / d := by
      gcongr
      linarith
    refine this.trans ?_
    have h8 : ((U + (h' + N)) * L + (E + d * N + (U + h') * (d : ℝ) ^ (101 / 1000 : ℝ))) / d =
        U * (L / d + (d : ℝ) ^ (101 / 1000 : ℝ) / d) + h' * L / d + N * L / d + E / d + N +
          h' * (d : ℝ) ^ (101 / 1000 : ℝ) / d := by
      field_simp
      ring
    rw [h8]
    linarith
  -- conclusion
  have hfin : Real.log (hits (R ⊔ π) 𝒳 D).card ≤ Real.log 𝒳.card + (T d * L + (8 * K + |C|) *
      (T d + U * (d : ℝ) ^ (-(898 / 1000) : ℝ) + E / d) - l * L) := by
    have hbig := h.big
    rw [hW] at hup
    rw [hl2] at hup hbig
    have hbr : 0 ≤ 2 ^ d * L / d ^ 2 + ((U + (h' + N - I)) * L + inner (verts D ∪ JJ H R \ verts D)) / d := by
      have : 0 ≤ h' + N - I := by rw [← hW]; exact Nat.cast_nonneg _
      positivity
    have h9 : C' * (2 ^ d * L / d ^ 2 + ((U + (h' + N - I)) * L + inner (verts D ∪ JJ H R \ verts D)) / d) ≤
        K * (T d + (7 * T d + U * (d : ℝ) ^ (-(898 / 1000) : ℝ) + E / d)) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hbr).trans (mul_le_mul_of_nonneg_left (add_le_add f1 f7) hK)
    have hG : 0 ≤ U * (d : ℝ) ^ (-(898 / 1000) : ℝ) + E / d := by positivity
    have h10 : C * T d ≤ |C| * T d := mul_le_mul_of_nonneg_right (le_abs_self C) hT.le
    have h11 : 0 ≤ |C| * (U * (d : ℝ) ^ (-(898 / 1000) : ℝ) + E / d) := by positivity
    have h12 : 0 ≤ K * (U * (d : ℝ) ^ (-(898 / 1000) : ℝ) + E / d) := by positivity
    have h13 : 0 ≤ (U - l) * Real.log 2 := mul_nonneg (by linarith) hlog2
    have h14 : I = 2 * U - 2 * l := by linarith
    rw [h14] at hup
    set Z := U * (d : ℝ) ^ (-(898 / 1000) : ℝ) + E / d with hZ
    have h15 : K * (T d + (7 * T d + U * (d : ℝ) ^ (-(898 / 1000) : ℝ) + E / d)) = K * (8 * T d) + K * Z := by
      rw [hZ]; ring
    have h16 : (8 * K + |C|) * (T d + U * (d : ℝ) ^ (-(898 / 1000) : ℝ) + E / d) =
        K * (8 * T d) + |C| * T d + 8 * (K * Z) + |C| * Z := by rw [hZ]; ring
    rw [h16]
    rw [h14, h15] at h9
    linarith
  have := Real.exp_le_exp.mpr hfin
  rwa [Real.exp_log hpos, Real.exp_add, Real.exp_log h.pos] at this

end GrayFine.Cycles
