module

public import GrayFine.Cycles.Number

/-!
# Section 8.3: long cycles

A collection of long cycles may span many edges of the cube. So we first pass to a sub-collection that spans few edges:
removing a cycle of largest degree again and again gives a sub-collection of the average density.
-/

@[expose] public section

open SimpleGraph Finset Filter
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open Gray3.WalkCost (contacts edges edges_insert double_edges contact_bound)
open scoped Classical

noncomputable section

namespace GrayFine.Cycles

/-! ### Thinning -/

section Thin
variable {ι : Type*} [DecidableEq ι] (e : ι → ι → ℝ)

/-- Total weight of the ordered pairs. -/
def pairSum (C : Finset ι) : ℝ := ∑ a ∈ C, ∑ b ∈ C.erase a, e a b

lemma pairSum_erase (hs : ∀ a b, e a b = e b a) {C : Finset ι} {a : ι} (ha : a ∈ C) :
    pairSum e C = 2 * ∑ b ∈ C.erase a, e a b + pairSum e (C.erase a) := by
  have h : ∀ x ∈ C.erase a, ∑ b ∈ C.erase x, e x b = e a x + ∑ b ∈ (C.erase a).erase x, e x b := by
    intro x hx
    have hax : a ∈ C.erase x := mem_erase.mpr ⟨(ne_of_mem_erase hx).symm, ha⟩
    rw [← add_sum_erase _ _ hax, hs x a, erase_right_comm]
  rw [pairSum, ← add_sum_erase _ _ ha, sum_congr rfl h, sum_add_distrib, pairSum]
  ring

/-- There is a subset of size `k` whose density is at most the average density. -/
theorem thin (h0 : ∀ a b, 0 ≤ e a b) (hs : ∀ a b, e a b = e b a) (n : ℕ) :
    ∀ C : Finset ι, C.card = n → ∀ k ≤ n, ∃ D ⊆ C, D.card = k ∧ (n : ℝ) ^ 2 * pairSum e D ≤ k ^ 2 * pairSum e C := by
  have hE (C : Finset ι) : 0 ≤ pairSum e C := sum_nonneg fun a _ => sum_nonneg fun b _ => h0 a b
  induction n with
  | zero =>
    intro C hC k hk
    obtain rfl : k = 0 := by omega
    exact ⟨C, Subset.rfl, hC, le_rfl⟩
  | succ n ih =>
    intro C hC k hk
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    swap
    · obtain rfl : k = n + 1 := by omega
      exact ⟨C, Subset.rfl, hC, le_rfl⟩
    have hne : C.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, ha, hda⟩ : ∃ a ∈ C, pairSum e C / C.card ≤ ∑ b ∈ C.erase a, e a b := by
      refine exists_le_of_sum_le hne (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by rw [hC]; positivity)]
      rfl
    rw [hC, div_le_iff₀ (by positivity)] at hda
    have hCa : (C.erase a).card = n := by rw [card_erase_of_mem ha, hC]; rfl
    obtain ⟨D, hD, hDk, hDE⟩ := ih (C.erase a) hCa k (by omega)
    refine ⟨D, hD.trans (erase_subset _ _), hDk, ?_⟩
    have h1 := pairSum_erase e hs ha
    have hn1 : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
    rw [hn1] at hda ⊢
    have h2 : ((n : ℝ) + 1) ^ 2 * pairSum e (C.erase a) ≤ n ^ 2 * pairSum e C := by
      have h3 : ((n : ℝ) + 1) * pairSum e (C.erase a) ≤ (n - 1) * pairSum e C := by
        have h4 : pairSum e (C.erase a) = pairSum e C - 2 * ∑ b ∈ C.erase a, e a b := by linarith
        rw [h4]
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ n + 1 by positivity)
      nlinarith [hE C]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : k = 0 := by omega
      rw [card_eq_zero] at hDk
      subst hDk
      simp [pairSum]
    · have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
      have h5 := mul_le_mul_of_nonneg_left hDE (show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 by positivity)
      have h6 := mul_le_mul_of_nonneg_left h2 hk2
      refine le_of_mul_le_mul_left ?_ hn'
      nlinarith

end Thin

/-! ### Edges spanned by a collection -/

variable {d : ℕ} {J : Finset (V d)} {P X : SimpleGraph (V d)}

/-- Number of edges between two cycles. -/
def between (κ κ' : SimpleGraph (V d)) : ℝ := ((∑ x ∈ ends κ, contacts (Q d) (ends κ') x : ℕ) : ℝ)

lemma between_comm (κ κ' : SimpleGraph (V d)) : between κ κ' = between κ' κ := by
  unfold between
  rw [contacts_swap]

lemma contacts_verts (S : Finset (V d)) (hS : ∀ x ∈ S, True) (D : Finset (SimpleGraph (V d)))
    (hD : ((D : Finset _) : Set (SimpleGraph (V d))).PairwiseDisjoint ends) (x : V d) :
    contacts (Q d) (verts D) x = ∑ κ ∈ D, contacts (Q d) (ends κ) x := by
  simp only [contacts, verts]
  rw [filter_biUnion, card_biUnion]
  intro κ hκ κ' hκ' hne
  exact disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right (filter_subset _ _) (hD hκ hκ' hne))

lemma sum_between {D : Finset (SimpleGraph (V d))}
    (hD : ((D : Finset _) : Set (SimpleGraph (V d))).PairwiseDisjoint ends) :
    ∑ κ ∈ D, ∑ κ' ∈ D, between κ κ' = 2 * (inner (verts D) : ℝ) := by
  have h : 2 * inner (verts D) = ∑ κ ∈ D, ∑ κ' ∈ D, ∑ x ∈ ends κ, contacts (Q d) (ends κ') x := by
    rw [inner, double_edges, verts, sum_biUnion hD]
    refine sum_congr rfl fun κ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x _ => contacts_verts univ (fun _ _ => trivial) D hD x
  unfold between
  exact_mod_cast h.symm

/-- Edge isoperimetry. -/
lemma inner_log (S : Finset (V d)) : 2 * (inner S : ℝ) ≤ S.card * Real.logb 2 S.card := by
  have h1 := RuskeySavage.edgeIso_bd d S
  have h2 : RuskeySavage.bd S + 2 * inner S = d * S.card := by
    rw [inner, double_edges, RuskeySavage.bd_eq_sum]
    have h3 (u : V d) : ∑ v, (if u ∈ S ∧ v ∉ S ∧ (Gray3.Q d).Adj u v then 1 else 0) =
        if u ∈ S then d - contacts (Q d) S u else 0 := by
      by_cases hu : u ∈ S
      · simp only [hu, true_and, ite_true]
        rw [sum_boole, Nat.cast_id]
        have h4 : (univ.filter ((Q d).Adj u)).card = d := Gray3.Q_degree d u
        have h5 : contacts (Q d) S u + (univ.filter fun v => v ∉ S ∧ (Gray3.Q d).Adj u v).card = d := by
          refine Eq.trans ?_ h4
          rw [← card_filter_add_card_filter_not (s := univ.filter ((Q d).Adj u)) (fun v => v ∈ S)]
          congr 1
          · rw [contacts]
            congr 1
            ext v
            simp [and_comm]
          · congr 1
            ext v
            simp [and_comm]
        omega
      · simp [hu]
    simp_rw [h3]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_add_distrib]
    rw [sum_congr rfl fun u _ => Nat.sub_add_cancel (contact_bound S u), sum_const, smul_eq_mul, mul_comm]
  have h3 : (RuskeySavage.bd S : ℝ) + 2 * inner S = d * S.card := by exact_mod_cast h2
  linarith

/-- A collection of `n` cycles of size at most `u` contains a thin collection of `k` cycles. -/
theorem exists_thin (h : Legal J P X) {C : Finset (SimpleGraph (V d))} (hC : C ⊆ cyc P X) {u : ℝ} (hu : 1 ≤ u)
    (hCu : ∀ κ ∈ C, ((ends κ).card : ℝ) ≤ u) {k : ℕ} (hk : k ≤ C.card) (hk0 : 0 < k) :
    ∃ D ⊆ C, D.card = k ∧ 2 * (inner (verts D) : ℝ) ≤ k * (u * Real.logb 2 u + k / C.card * (d * u)) := by
  have hdis {D : Finset (SimpleGraph (V d))} (hD : D ⊆ C) :
      ((D : Finset _) : Set (SimpleGraph (V d))).PairwiseDisjoint ends :=
    fun κ hκ κ' hκ' hne => h.disjoint (hC (hD hκ)) (hC (hD hκ')) hne
  obtain ⟨D, hD, hDk, hDE⟩ := thin between (fun _ _ => Nat.cast_nonneg _) between_comm C.card C rfl k hk
  refine ⟨D, hD, hDk, ?_⟩
  have hn : (0 : ℝ) < C.card := by exact_mod_cast hk0.trans_le hk
  have hsplit (D : Finset (SimpleGraph (V d))) :
      ∑ κ ∈ D, ∑ κ' ∈ D, between κ κ' = ∑ κ ∈ D, between κ κ + pairSum between D := by
    rw [pairSum, ← sum_add_distrib]
    exact sum_congr rfl fun κ hκ => (add_sum_erase _ _ hκ).symm
  have h1 : pairSum between C ≤ C.card * (d * u) := by
    have h2 : pairSum between C ≤ ∑ κ ∈ C, ∑ κ' ∈ C, between κ κ' := by
      rw [hsplit]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    refine h2.trans ?_
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun κ hκ => ?_
    unfold between
    rw [← Nat.cast_sum, sum_comm]
    have h3 : ∑ x ∈ ends κ, ∑ κ' ∈ C, contacts (Q d) (ends κ') x ≤ (ends κ).card * d := by
      refine (sum_le_card_nsmul _ _ d fun x _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [← contacts_verts univ (fun _ _ => trivial) C (hdis Subset.rfl) x]
      exact contact_bound _ _
    calc ((∑ x ∈ ends κ, ∑ κ' ∈ C, contacts (Q d) (ends κ') x : ℕ) : ℝ) ≤ (ends κ).card * d := by exact_mod_cast h3
      _ ≤ u * d := by gcongr; exact hCu κ hκ
      _ = d * u := mul_comm _ _
  have h4 : pairSum between D ≤ k * (k / C.card * (d * u)) := by
    have h5 := hDE.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [← le_div_iff₀' (by positivity)] at h5
    refine h5.trans_eq ?_
    field_simp
  have h6 : ∑ κ ∈ D, between κ κ ≤ k * (u * Real.logb 2 u) := by
    rw [← hDk, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun κ hκ => ?_
    have h7 : between κ κ = 2 * (inner (ends κ) : ℝ) := by
      unfold between
      rw [← double_edges]
      push_cast
      rfl
    rw [h7]
    refine (inner_log _).trans ?_
    have h8 := hCu κ (hD hκ)
    have h9 : (1 : ℝ) ≤ (ends κ).card := by exact_mod_cast card_pos.mpr (h.nonempty (hC (hD hκ)))
    exact mul_le_mul h8 (Real.logb_le_logb_of_le (by norm_num) (by linarith) h8)
      (Real.logb_nonneg (by norm_num) h9) (by linarith)
  rw [← sum_between (hdis hD), hsplit]
  linarith

/-! ### Few long cycles -/

/-- The property of the thin collections. -/
def Slim (D : Finset (SimpleGraph (V d))) : Prop :=
  (inner (verts D) : ℝ) ≤ D.card * (d : ℝ) ^ (39 / 20 : ℝ) ∧ ((verts D).card : ℝ) ≤ D.card * (2 * (d : ℝ) ^ (23 / 20 : ℝ))

/-- The size of the thin collections. -/
def slimSize (d : ℕ) : ℕ := ⌈1 / 1000 * T d * (d : ℝ) ^ (-(1 / 4) : ℝ)⌉₊

/-- If there are many long cycles, there is a thin collection. -/
theorem exists_slim (C : ℝ) (γ : ℝ) : ∀ᶠ d : ℕ in atTop,
    ∀ (B H : Finset (V d)) (R π : SimpleGraph (V d)) (𝒳 : Finset (SimpleGraph (V d))), Fam C B H R π 𝒳 →
    ∀ X ∈ 𝒳, 1 / 1000 * T d ≤ (cyc (R ⊔ π) X ∩ cls (JJ H R) (R ⊔ π) (Ilong γ d)).card →
    X ∈ many (R ⊔ π) 𝒳 (cls (JJ H R) (R ⊔ π) (Ilong γ d)) (slimSize d) Slim := by
  filter_upwards [eventually_ge_atTop 2, T_large, ev_large 2000 (b := 3 / 4) (by norm_num),
    ev_log 1 (a := 23 / 20) (b := 39 / 20) (2 * (2 / Real.log 2)) (by norm_num),
    ev_const (a := 19 / 10) (b := 39 / 20) 4 (by norm_num),
    ev_large 2 (b := 1 / 4) (by norm_num)] with d hd eT e1 e2 e3 e4
  intro B H R π 𝒳 hF X hX hn
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hT := T_pos (d := d) hd0
  have hleg := hF.legal X hX
  set Cc := cyc (R ⊔ π) X ∩ cls (JJ H R) (R ⊔ π) (Ilong γ d)
  set k := slimSize d
  set y := 1 / 1000 * T d * (d : ℝ) ^ (-(1 / 4) : ℝ) with hy
  have hq : (d : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 / 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) e4
    rw [Real.rpow_neg hdr.le]
    linarith
  have hy2 : 2 ≤ y := by
    have h1 : (d : ℝ) * (d : ℝ) ^ (-(1 / 4) : ℝ) = (d : ℝ) ^ (3 / 4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hdr]
      norm_num
    calc (2 : ℝ) ≤ 1 / 1000 * (d : ℝ) ^ (3 / 4 : ℝ) := by linarith
      _ = 1 / 1000 * d * (d : ℝ) ^ (-(1 / 4) : ℝ) := by rw [← h1]; ring
      _ ≤ y := by rw [hy]; gcongr
  have hky : (k : ℝ) ≤ 2 * y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    change ((⌈y⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hyk : y ≤ k := Nat.le_ceil y
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hkn' : (k : ℝ) ≤ 2 * (d : ℝ) ^ (-(1 / 4) : ℝ) * Cc.card := by
    calc (k : ℝ) ≤ 2 * y := hky
      _ = 2 * (d : ℝ) ^ (-(1 / 4) : ℝ) * (1 / 1000 * T d) := by rw [hy]; ring
      _ ≤ _ := by gcongr
  have hkn : k ≤ Cc.card := by
    have : (k : ℝ) ≤ Cc.card := by
      refine hkn'.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
    exact_mod_cast this
  set u := 2 * (d : ℝ) ^ (23 / 20 : ℝ) with hu
  have hu1 : 1 ≤ u := by
    have := Real.one_le_rpow hd1 (show (0 : ℝ) ≤ 23 / 20 by norm_num)
    linarith
  have hCu : ∀ κ ∈ Cc, ((ends κ).card : ℝ) ≤ u := by
    intro κ hκ
    obtain ⟨h1, h2⟩ := mem_inter.mp hκ
    obtain ⟨q, hq, hκq⟩ := mem_biUnion.mp h2
    have h3 := (mem_filter.mp hq).2.2.1
    rw [← (mem_filter.mp hκq).2.2.1] at h3
    have h4 : ((ends κ).card : ℝ) ≤ 2 * len κ := by exact_mod_cast hleg.ends_le h1
    linarith
  obtain ⟨D, hD, hDk, hDE⟩ := exists_thin hleg inter_subset_left hu1 hCu hkn hk0
  refine mem_filter.mpr ⟨hX, D, hD.trans inter_subset_right, hDk, ⟨?_, ?_⟩, hD.trans inter_subset_left⟩
  · rw [hDk]
    have hn0 : (0 : ℝ) < Cc.card := by exact_mod_cast hk0.trans_le hkn
    have h1 : (k : ℝ) / Cc.card ≤ 2 * (d : ℝ) ^ (-(1 / 4) : ℝ) := (div_le_iff₀ hn0).mpr hkn'
    have h2 : (k : ℝ) / Cc.card * (d * u) ≤ (d : ℝ) ^ (39 / 20 : ℝ) := by
      calc (k : ℝ) / Cc.card * (d * u) ≤ 2 * (d : ℝ) ^ (-(1 / 4) : ℝ) * (d * u) := by gcongr
        _ = 4 * (d : ℝ) ^ (19 / 10 : ℝ) := by
          have h3 : (d : ℝ) ^ (19 / 10 : ℝ) = (d : ℝ) ^ (-(1 / 4) : ℝ) * ((d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (23 / 20 : ℝ)) := by
            rw [← Real.rpow_add hdr, ← Real.rpow_add hdr]; norm_num
          rw [h3, Real.rpow_one, hu]
          ring
        _ ≤ _ := e3
    have h4 : u * Real.logb 2 u ≤ (d : ℝ) ^ (39 / 20 : ℝ) := by
      have h5 : Real.logb 2 u ≤ 2 / Real.log 2 * Real.log d := by
        rw [Real.logb, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
        have h6 : u ≤ (d : ℝ) ^ (2 : ℝ) := by
          calc u ≤ (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (23 / 20 : ℝ) := by rw [hu]; gcongr
            _ = (d : ℝ) ^ (1 / 4 + 23 / 20 : ℝ) := (Real.rpow_add hdr _ _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
        have := Real.log_le_log (by linarith) h6
        rwa [Real.log_rpow hdr] at this
      calc u * Real.logb 2 u ≤ u * (2 / Real.log 2 * Real.log d) := by gcongr
        _ = 2 * (2 / Real.log 2) * (d : ℝ) ^ (23 / 20 : ℝ) * Real.log d ^ 1 := by rw [hu]; ring
        _ ≤ _ := e2
    have h7 := hDE.trans (mul_le_mul_of_nonneg_left (add_le_add h4 h2) (Nat.cast_nonneg k))
    linarith
  · have hdis : ((D : Finset _) : Set (SimpleGraph (V d))).PairwiseDisjoint ends :=
      fun κ hκ κ' hκ' hne => hleg.disjoint (inter_subset_left (hD hκ)) (inter_subset_left (hD hκ')) hne
    rw [verts, card_biUnion hdis]
    push_cast
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun κ hκ => hCu κ (hD hκ)

/-- **Few long cycles.** -/
theorem few_long (hU : HoledUpper) (C : ℝ) {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ d : ℕ in atTop,
    ∀ (B H : Finset (V d)) (R π : SimpleGraph (V d)) (𝒳 : Finset (SimpleGraph (V d))), Fam C B H R π 𝒳 →
    ((𝒳.filter fun X => 1 / 1000 * T d ≤ (cyc (R ⊔ π) X ∩ cls (JJ H R) (R ⊔ π) (Ilong γ d)).card).card : ℝ) ≤
      𝒳.card * (1 / 8) := by
  obtain ⟨C₁, hC₁, h⟩ := hits_bound hU C
  obtain ⟨c, hc, hw⟩ := long_weight hγ
  filter_upwards [h, eventually_ge_atTop 1, hw, exists_slim C γ, exp_small (ρ := 2) (C₁ := C₁) (by norm_num),
    ev_const (a := 19 / 20) (b := 1) (3 * C₁ * (4 / c)) (by norm_num),
    ev_log 1 (a := 0) (b := 1) (2 * (4 / c)) (by norm_num),
    ev_log 1 (a := 1 / 4) (b := 1) (2000 * (4 / c)) (by norm_num),
    ev_large (Real.exp 1 * 1000) (b := 1 / 2) (by norm_num)] with d h hd hw hs hexp e1 e2 e3 e4
  intro B H R π 𝒳 hF
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT := T_pos (d := d) hd
  set L := Real.log d
  have hL : 0 ≤ L := Real.log_nonneg hd1
  have hdL : (d : ℝ) = Real.exp L := (Real.exp_log hdr).symm
  rw [Real.rpow_one] at e1 e2 e3
  rw [Real.rpow_zero, mul_one, pow_one] at e2
  rw [pow_one] at e3
  have hc4 : 0 < c / 4 := by positivity
  have e1' : 3 * C₁ * (d : ℝ) ^ (19 / 20 : ℝ) ≤ c / 4 * d := by
    have := mul_le_mul_of_nonneg_left e1 hc4.le
    calc 3 * C₁ * (d : ℝ) ^ (19 / 20 : ℝ) = c / 4 * (3 * C₁ * (4 / c) * (d : ℝ) ^ (19 / 20 : ℝ)) := by field_simp
      _ ≤ _ := this
  have e2' : 2 * L ≤ c / 4 * d := by
    have := mul_le_mul_of_nonneg_left e2 hc4.le
    calc 2 * L = c / 4 * (2 * (4 / c) * L) := by field_simp
      _ ≤ _ := this
  have e3' : 2000 * (d : ℝ) ^ (1 / 4 : ℝ) * L ≤ c / 4 * d := by
    have := mul_le_mul_of_nonneg_left e3 hc4.le
    calc 2000 * (d : ℝ) ^ (1 / 4 : ℝ) * L = c / 4 * (2000 * (4 / c) * (d : ℝ) ^ (1 / 4 : ℝ) * L) := by field_simp
      _ ≤ _ := this
  set k := slimSize d
  set y := 1 / 1000 * T d * (d : ℝ) ^ (-(1 / 4) : ℝ) with hy
  have hy0 : 0 < y := by positivity
  have hyk : y ≤ k := Nat.le_ceil y
  have hk0 : (0 : ℝ) < k := by linarith
  let w : SimpleGraph (V d) → ℝ := fun κ => Real.exp (c / 4 * d) * (1 / d) ^ len κ
  have hw0 : ∀ κ, 0 ≤ w κ := fun κ => by positivity
  have hb := union_bound (P := R ⊔ π) (𝒳 := 𝒳) (𝒦 := cls (JJ H R) (R ⊔ π) (Ilong γ d)) (w := w)
    hw0 (M := 𝒳.card * Real.exp (T d * L + C₁ * T d)) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) k Slim ?_
  · have hsub : (𝒳.filter fun X => 1 / 1000 * T d ≤ (cyc (R ⊔ π) X ∩ cls (JJ H R) (R ⊔ π) (Ilong γ d)).card) ⊆
        many (R ⊔ π) 𝒳 (cls (JJ H R) (R ⊔ π) (Ilong γ d)) k Slim := by
      intro X hX
      obtain ⟨h1, h2⟩ := mem_filter.mp hX
      exact hs B H R π 𝒳 hF X h1 h2
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans (hb.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hexp) (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    set x := ∑ κ ∈ cls (JJ H R) (R ⊔ π) (Ilong γ d), w κ
    have hx0 : 0 ≤ x := sum_nonneg fun κ _ => hw0 κ
    have hx : x ≤ 2 ^ d * Real.exp (-(3 * (c / 4 * d))) := by
      have h1 := (cls_sum (JJ H R) (R ⊔ π) (Ilong γ d) (w := fun l => (1 / (d : ℝ)) ^ l) fun l => by positivity).trans
        (hw _ _ hF.jumps)
      calc x = Real.exp (c / 4 * d) * ∑ κ ∈ cls (JJ H R) (R ⊔ π) (Ilong γ d), (1 / (d : ℝ)) ^ len κ := by
            rw [mul_sum]
        _ ≤ Real.exp (c / 4 * d) * (2 ^ d * Real.exp (-(c * d))) := by gcongr
        _ = 2 ^ d * (Real.exp (c / 4 * d) * Real.exp (-(c * d))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    refine (pow_div_factorial hx0 (by exact_mod_cast hk0)).trans ?_
    have h2 : Real.exp 1 * x / k ≤ Real.exp (-(c / 4 * d)) := by
      calc Real.exp 1 * x / k ≤ Real.exp 1 * (2 ^ d * Real.exp (-(3 * (c / 4 * d)))) / y := by gcongr
        _ = Real.exp 1 * 1000 * (d : ℝ) ^ (137 / 100 : ℝ) * Real.exp (-(3 * (c / 4 * d))) := by
          have h3 : (d : ℝ) ^ (137 / 100 : ℝ) = ((d : ℝ) ^ (-(28 / 25) : ℝ) * (d : ℝ) ^ (-(1 / 4) : ℝ))⁻¹ := by
            rw [← Real.rpow_add hdr, ← Real.rpow_neg hdr.le]; norm_num
          rw [h3, hy, T]
          field_simp
        _ ≤ (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (137 / 100 : ℝ) * Real.exp (-(3 * (c / 4 * d))) := by gcongr
        _ ≤ (d : ℝ) ^ (2 : ℝ) * Real.exp (-(3 * (c / 4 * d))) := by
          rw [← Real.rpow_add hdr]
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) (Real.exp_pos _).le
        _ = Real.exp (2 * L + -(3 * (c / 4 * d))) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hdr, mul_comm L]
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    refine (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Real.exp_pos _).le hx0) hk0.le) h2 k).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h4 : 2 * (T d * L) ≤ y * (c / 4 * d) := by
      calc 2 * (T d * L) = y * (2000 * (d : ℝ) ^ (1 / 4 : ℝ) * L) := by
            have h5 : (d : ℝ) ^ (-(1 / 4) : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) = 1 := by
              rw [← Real.rpow_add hdr]; norm_num
            calc 2 * (T d * L) = 2 * (T d * L) * ((d : ℝ) ^ (-(1 / 4) : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) := by rw [h5, mul_one]
              _ = _ := by rw [hy]; ring
        _ ≤ _ := by gcongr
    have h6 : y * (c / 4 * d) ≤ k * (c / 4 * d) := by gcongr
    linarith
  · intro D hD hDk hp
    refine (h B H R π 𝒳 hF D).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hprod : ∏ κ ∈ D, w κ = Real.exp (k * (c / 4 * d) - tot D * L) := by
      simp only [w]
      rw [prod_mul_distrib, prod_const, hDk, prod_pow_eq_pow_sum, ← Real.exp_nat_mul, Real.exp_sub,
        Real.exp_nat_mul L, one_div, inv_pow, div_eq_mul_inv, ← hdL]
      rfl
    rw [hprod, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    obtain ⟨p1, p2⟩ := hp
    rw [hDk] at p1 p2
    have h1 : (inner (verts D) : ℝ) / d ≤ k * (d : ℝ) ^ (19 / 20 : ℝ) := by
      rw [div_le_iff₀ hdr]
      refine p1.trans_eq ?_
      have : (d : ℝ) ^ (39 / 20 : ℝ) = (d : ℝ) ^ (19 / 20 : ℝ) * d := by
        nth_rw 3 [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hdr]
        norm_num
      rw [this]
      ring
    have h2 : ((verts D).card : ℝ) * (d : ℝ) ^ (-(898 / 1000) : ℝ) ≤ k * (2 * (d : ℝ) ^ (19 / 20 : ℝ)) := by
      calc _ ≤ k * (2 * (d : ℝ) ^ (23 / 20 : ℝ)) * (d : ℝ) ^ (-(898 / 1000) : ℝ) := by gcongr
        _ = k * (2 * ((d : ℝ) ^ (23 / 20 : ℝ) * (d : ℝ) ^ (-(898 / 1000) : ℝ))) := by ring
        _ ≤ _ := by
          rw [← Real.rpow_add hdr]
          have := Real.rpow_le_rpow_of_exponent_le hd1 (show (23 / 20 + -(898 / 1000) : ℝ) ≤ 19 / 20 by norm_num)
          gcongr
    have h3 : C₁ * (T d + (verts D).card * (d : ℝ) ^ (-(898 / 1000) : ℝ) + inner (verts D) / d) ≤
        C₁ * T d + k * (3 * C₁ * (d : ℝ) ^ (19 / 20 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (add_le_add h2 h1) hC₁
      linarith
    have h4 : (k : ℝ) * (3 * C₁ * (d : ℝ) ^ (19 / 20 : ℝ)) ≤ k * (c / 4 * d) := by gcongr
    linarith

end GrayFine.Cycles
