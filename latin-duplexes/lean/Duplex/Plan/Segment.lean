module

public import Duplex.Plan.Popular
public import Duplex.Plan.Regions

@[expose] public section

/-!
# Selection on one segment

If a fixed part of the centres has a point common to its three regions, one end of one interval serves
at least a multiple of `#F ^ 3 / n ^ 4` centres.
-/

namespace Duplex.Plan
open Finset ProperPlex ProperPlex.LatinParity Duplex.Dense

noncomputable section

/-- **The second conclusion.** One function `z` of `V` and numbers `m v ≤ 0` such that, for many centres, the values of `z`
at the cells met by the centre are close to zero on the free cells and close to `m v` on the cells of `v`. -/
def Drop {n : ℕ} (L : Square n) (F S D : Finset (Cell n)) (Z : Finset (Letter n)) (G : ℝ) (V : Submodule ℝ (Cell n → ℝ)) : Prop :=
  ∃ z ∈ V, ∃ m : Letter n → ℝ, ∃ F' ⊆ F, (#F : ℝ) ^ 3 ≤ 65536 * (n : ℝ) ^ 4 * #F' ∧
    (n : ℝ) ≤ ∑ e ∈ D ∪ S, |z e| ∧ ∑ e ∈ D ∪ S, |z e| ≤ 2 * n ∧ ∑ e ∈ D, |z e| ≤ 7 * n / G ^ 3 ∧
    (∀ v ∈ Z, m v ≤ 0) ∧ ∑ v ∈ Z, |m v| ≤ 5 * G ^ 2 ∧
    ∀ f ∈ F', ∑ e ∈ free L S Z, common L f e * |z e| +
      ∑ v ∈ Z, ∑ e ∈ single L S Z v, common L f e * |z e - m v| ≤ 87 / G ^ 4

variable {n : ℕ} {L : Square n} {F S D : Finset (Cell n)} {Z : Finset (Letter n)} {G : ℝ} {V : Submodule ℝ (Cell n → ℝ)}
  {b : (Cell n → ℝ) →ₗ[ℝ] ℝ}

namespace Data
variable (h : Data L F S D Z G V b) {p : (Cell n → ℝ) × (Cell n → ℝ)}
include h

/-- From a point of an interval to one of its ends. -/
theorem move_end {f : Cell n} (hgood : ∀ x ∈ latin L f, Good L F S Z G p x) {x y : Letter n} (hxy : x.1 ≠ y.1)
    (hx : Good L F S Z G p x) (hy : Good L F S Z G p y) {a c s : ℝ} (h1 : a ≤ s) (h2 : s ≤ c)
    (ha : a ∈ region L F S Z G b p x ∩ region L F S Z G b p y) (hc : c ∈ region L F S Z G b p x ∩ region L F S Z G b p y)
    (hs : s ∈ region L F S Z G b p x ∩ region L F S Z G b p y) (hf : ∀ u ∈ latin L f, s ∈ region L F S Z G b p u) :
    toll L F S Z (G ^ 20) f (line p a) ≤ 87 / G ^ 4 ∨ toll L F S Z (G ^ 20) f (line p c) ≤ 87 / G ^ 4 ∨ f ∉ F := by
  by_cases hfF : f ∈ F
  swap
  · exact Or.inr (Or.inr hfF)
  have hG := h.G_pos
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := exists_mean h1 h2
  have part {u : Letter n} (hu : Good L F S Z G p u) (ha : a ∈ region L F S Z G b p u) (hc : c ∈ region L F S Z G b p u)
      (hs : α * a + β * c ∈ region L F S Z G b p u) :
      ∑ v ∈ Z with v.1 ≠ u.1, defect L F S Z (G ^ 20) α β (line p a) (line p c) v ≤ 9 / G ^ 4 := by
    have h3 := balance_chord (L := L) (F := F) (S := S) (Z := Z) (R := G ^ 20) α β (line p a) (line p c) u
    rw [← line_mean p hαβ] at h3
    have h4 := loss_nonneg (L := L) (F := F) (S := S) (Z := Z) (R := G ^ 20) u (line p a)
    have h5 := loss_nonneg (L := L) (F := F) (S := S) (Z := Z) (R := G ^ 20) u (line p c)
    have h6 := gain_nonneg (L := L) (F := F) (S := S) (Z := Z) (R := G ^ 20) u (line p (α * a + β * c))
    have h7 := hu _ hs.1 hs.2.1
    have h10 : gain L F S Z (G ^ 20) u (line p a) - loss L F S Z (G ^ 20) u (line p a) ≤ 7 / G ^ 4 := by linarith [ha.2.2.2]
    have h11 : gain L F S Z (G ^ 20) u (line p c) - loss L F S Z (G ^ 20) u (line p c) ≤ 7 / G ^ 4 := by linarith [hc.2.2.2]
    have h8 := add_le_add (mul_le_mul_of_nonneg_left h10 hα) (mul_le_mul_of_nonneg_left h11 hβ)
    rw [← add_mul, hαβ, one_mul] at h8
    have h9 : 9 / G ^ 4 = 7 / G ^ 4 + 2 / G ^ 4 := by ring
    linarith
  have hexc : excess L F S Z (G ^ 20) α β (line p a) (line p c) ≤ 18 / G ^ 4 := by
    have h3 := excess_two h.pos h.cap hα hβ hαβ (line p a) (line p c) hxy
    have h4 := part hx ha.1 hc.1 hs.1
    have h5 := part hy ha.2 hc.2 hs.2
    have h6 : 18 / G ^ 4 = 9 / G ^ 4 + 9 / G ^ 4 := by ring
    linarith
  let N (t : ℝ) : ℝ := ∑ u ∈ latin L f, (gain L F S Z (G ^ 20) u (line p t) - loss L F S Z (G ^ 20) u (line p t))
  have hN : α * N a + β * N c ≤ 75 / G ^ 4 := by
    have h3 : ∀ u ∈ latin L f, α * (gain L F S Z (G ^ 20) u (line p a) - loss L F S Z (G ^ 20) u (line p a)) +
        β * (gain L F S Z (G ^ 20) u (line p c) - loss L F S Z (G ^ 20) u (line p c)) ≤ 25 / G ^ 4 := fun u hu => by
      rw [← balance_chord, ← line_mean p hαβ]
      have h4 := (hf u hu).2.2.2
      have h5 := loss_nonneg (L := L) (F := F) (S := S) (Z := Z) (R := G ^ 20) u (line p (α * a + β * c))
      have h6 := excess_part h.pos h.cap hα hβ hαβ (line p a) (line p c) u
      have h7 : 25 / G ^ 4 = 7 / G ^ 4 + 18 / G ^ 4 := by ring
      linarith
    calc _ = ∑ u ∈ latin L f, (α * (gain L F S Z (G ^ 20) u (line p a) - loss L F S Z (G ^ 20) u (line p a)) +
        β * (gain L F S Z (G ^ 20) u (line p c) - loss L F S Z (G ^ 20) u (line p c))) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ _ := sum_le_card_nsmul _ _ _ h3
      _ = _ := by
          rw [three, nsmul_eq_mul]
          push_cast
          ring
  have final {t : ℝ} (ht : t ∈ region L F S Z G b p x) (hNt : N t ≤ 75 / G ^ 4) :
      toll L F S Z (G ^ 20) f (line p t) ≤ 87 / G ^ 4 := by
    refine (toll_le h.square (h.centre f hfF) _).trans ?_
    have h3 : ∑ u ∈ latin L f, loss L F S Z (G ^ 20) u (line p t) ≤ 6 / G ^ 4 := by
      refine (sum_le_card_nsmul _ _ (2 / G ^ 4) fun u hu => hgood u hu t ht.1 ht.2.1).trans_eq ?_
      rw [three, nsmul_eq_mul]
      push_cast
      ring
    have h4 : ∑ u ∈ latin L f, (gain L F S Z (G ^ 20) u (line p t) + loss L F S Z (G ^ 20) u (line p t)) =
        N t + 2 * ∑ u ∈ latin L f, loss L F S Z (G ^ 20) u (line p t) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by ring
    have h5 : 87 / G ^ 4 = 75 / G ^ 4 + 2 * (6 / G ^ 4) := by ring
    linarith
  rcases le_total (N a) (N c) with h3 | h3
  · refine Or.inl (final ha.1 ?_)
    have := mul_le_mul_of_nonneg_left h3 hβ
    calc N a = α * N a + β * N a := by rw [← add_mul, hαβ, one_mul]
      _ ≤ _ := by linarith
  · refine Or.inr (Or.inl (final hc.1 ?_))
    have := mul_le_mul_of_nonneg_left h3 hα
    calc N c = α * N c + β * N c := by rw [← add_mul, hαβ, one_mul]
      _ ≤ _ := by linarith

/-- The conclusion at one point of a region. -/
theorem drop_of_toll (hF : F.Nonempty) (h1 : p.1 ∈ V) (h2 : p.2 ∈ V) {s : ℝ} (hsize : size (D ∪ S) (line p s) ≤ 2 * n)
    (hsize' : n ≤ size (D ∪ S) (line p s)) {x : Letter n} (hs : s ∈ region L F S Z G b p x) {F' : Finset (Cell n)} (hF' : F' ⊆ F)
    (hcard : (#F : ℝ) ^ 3 ≤ 65536 * (n : ℝ) ^ 4 * #F') (ht : ∀ f ∈ F', toll L F S Z (G ^ 20) f (line p s) ≤ 87 / G ^ 4) :
    Drop L F S D Z G V := by
  have hG := h.G_pos
  have hn := h.card_pos_cell hF
  have hmean := h.mean _ (line_mem h1 h2 s)
  have hlow (v) (hv : v ∈ Z) := lowest_nonpos (h.pos v hv) h.cap (hmean v hv)
  have hdebt := debt_nonneg (L := L) (F := F) (S := S) (Z := Z) (R := G ^ 20) (by positivity) (line p s)
  refine ⟨line p s, line_mem h1 h2 s, fun v => lowest L F S Z (G ^ 20) v (line p s), F', hF', hcard, hsize', hsize, ?_, hlow, ?_, ht⟩
  · rw [← h.measure _ (line_mem h1 h2 s)]
    have h3 : 1 / G * |b (line p s)| ≤ 7 / G ^ 4 := by linarith [hs.2.2.1]
    have h4 : |b (line p s)| ≤ 7 / G ^ 3 := by
      have := mul_le_mul_of_nonneg_left h3 hG.le
      rw [← mul_assoc, mul_one_div_cancel hG.ne', one_mul] at this
      refine this.trans_eq ?_
      field_simp
    refine (mul_le_mul_of_nonneg_right h4 hn.le).trans_eq ?_
    ring
  · rw [sum_congr rfl fun v hv => abs_of_nonpos (hlow v hv), sum_neg_distrib]
    have h3 := hs.2.1
    rw [load] at h3
    linarith

/-- **Selection on one segment.** -/
theorem select (hF : F.Nonempty) (h1 : p.1 ∈ V) (h2 : p.2 ∈ V) (h3 : size (D ∪ S) p.1 ≤ n) (h4 : size (D ∪ S) p.2 ≤ n)
    (h5 : ∀ s, n ≤ size (D ∪ S) (line p s)) {W : Finset (Cell n)} (hW : W ⊆ F) (hcard : #F ≤ 8 * #W)
    (hsmall : ∀ f ∈ W, ∃ s ∈ Set.Icc (-1 : ℝ) 1, centreSum L S f (line p s) ≤
      1 / G ^ 7 * ∑ e ∈ free L S Z, prob L F e * line p s e - debt L F S Z (G ^ 20) (line p s) +
      2 * (1 - 1 / G ^ 7) * ∑ v ∈ Z, lowest L F S Z (G ^ 20) v (line p s) - 1 / G * |b (line p s)|) :
    Drop L F S D Z G V := by
  classical
  have hn := h.card_pos_cell hF
  have hF0 : (0 : ℝ) < #F := by exact_mod_cast hF.card_pos
  have hsize (s) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : size (D ∪ S) (line p s) ≤ 2 * n := by
    refine (size_add _ _ _).trans ?_
    rw [size_smul]
    have := mul_le_mul (abs_le.mpr hs) h4 (size_nonneg _ _) zero_le_one
    linarith
  obtain ⟨X, hX, hX1, hX2⟩ := h.few_exceptions hF h1 h2 h3 h4
  let K (x : Letter n) := region L F S Z G b p x
  -- a label of each centre, whose region begins at a common point
  have hlab : ∀ f ∈ W \ X, ∃ i : Fin 3, ∀ x ∈ latin L f, sInf (K (i, label L i f)) ∈ K x := fun f hf => by
    obtain ⟨hf1, hf2⟩ := mem_sdiff.mp hf
    obtain ⟨s, hs, hs'⟩ := hsmall f hf1
    obtain ⟨hg, hb⟩ := hX2 f (hW hf1) hf2
    have hm := h.mem_region hF h1 h2 (hW hf1) hs (hsize s hs) hg (hb s hs) hs'
    obtain ⟨x, hx, hx'⟩ := exists_left K (fun x => h.region_compact x) (fun x => h.region_connected x)
      (card_pos.mp (by rw [three]; norm_num)) hm
    refine ⟨x.1, ?_⟩
    rwa [show (x.1, label L x.1 f) = x from Prod.ext rfl (mem_label.mp hx)]
  let Wi (i : Fin 3) := {f ∈ W \ X | ∀ x ∈ latin L f, sInf (K (i, label L i f)) ∈ K x}
  obtain ⟨i, hi⟩ : ∃ i, #(W \ X) ≤ 3 * #(Wi i) := by
    by_contra! hc
    have h6 : #(W \ X) ≤ ∑ i, #(Wi i) := by
      refine le_trans (card_le_card fun f hf => ?_) card_biUnion_le
      obtain ⟨i, hi⟩ := hlab f hf
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hf, hi⟩⟩
    rw [Fin.sum_univ_three] at h6
    have := hc 0
    have := hc 1
    have := hc 2
    omega
  have hi32 : (#F : ℝ) ≤ 32 * #(Wi i) := by
    have h6 : #W ≤ #(W \ X) + #X := by
      have := card_sdiff_add_card W X
      have := card_le_card (subset_union_left (s₁ := W) (s₂ := X))
      omega
    have h7 : (#W : ℝ) ≤ #(W \ X) + #X := by exact_mod_cast h6
    have h8 : (#(W \ X) : ℝ) ≤ 3 * #(Wi i) := by exact_mod_cast hi
    have h9 : (#F : ℝ) ≤ 8 * #W := by exact_mod_cast hcard
    linarith
  obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hWi (f) (hf : f ∈ Wi i) : f ∈ F ∧ (∀ x ∈ latin L f, Good L F S Z G p x) ∧
      ∀ x ∈ latin L f, sInf (K (i, label L i f)) ∈ K x := by
    obtain ⟨h6, h7⟩ := mem_filter.mp hf
    obtain ⟨h8, h9⟩ := mem_sdiff.mp h6
    exact ⟨hW h8, (hX2 f (hW h8) h9).1, h7⟩
  obtain ⟨y, z, hyz⟩ := popular h.square hij hik (by exact_mod_cast hn) (Wi i)
    (fun u w => sInf (K (i, u)) ∈ K (j, w) ∧ Good L F S Z G p (j, w))
    (fun u w => sInf (K (i, u)) ∈ K (k, w) ∧ Good L F S Z G p (k, w))
    (fun f hf => ⟨(hWi f hf).2.2 _ (label_mem j f), (hWi f hf).2.1 _ (label_mem j f)⟩)
    (fun f hf => ⟨(hWi f hf).2.2 _ (label_mem k f), (hWi f hf).2.1 _ (label_mem k f)⟩)
  set W2 := {f ∈ Wi i | (sInf (K (i, label L i f)) ∈ K (j, y) ∧ Good L F S Z G p (j, y)) ∧
    sInf (K (i, label L i f)) ∈ K (k, z) ∧ Good L F S Z G p (k, z)}
  have hcube : (#F : ℝ) ^ 3 ≤ 32768 * (n : ℝ) ^ 4 * #W2 := by
    have hyz' : #(Wi i) ^ 3 ≤ n ^ 4 * #W2 := by convert hyz
    have h6 : (#(Wi i) : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 * #W2 := by exact_mod_cast hyz'
    calc (#F : ℝ) ^ 3 ≤ (32 * #(Wi i)) ^ 3 := pow_le_pow_left₀ hF0.le hi32 3
      _ = 32768 * (#(Wi i) : ℝ) ^ 3 := by ring
      _ ≤ 32768 * ((n : ℝ) ^ 4 * #W2) := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ = _ := by ring
  have hne : W2.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty.mp hc, card_empty, Nat.cast_zero, mul_zero] at hcube
    exact absurd hcube (not_le.mpr (by positivity))
  let I := K (j, y) ∩ K (k, z)
  have hI : IsCompact I := (h.region_compact _).inter (h.region_compact _)
  have hmemI (f) (hf : f ∈ W2) : sInf (K (i, label L i f)) ∈ I :=
    ⟨(mem_filter.mp hf).2.1.1, (mem_filter.mp hf).2.2.1⟩
  obtain ⟨f₀, hf₀⟩ := hne
  have hIne : I.Nonempty := ⟨_, hmemI f₀ hf₀⟩
  have hya := (mem_filter.mp hf₀).2.1.2
  have hza := (mem_filter.mp hf₀).2.2.2
  have ha := hI.sInf_mem hIne
  have hc := hI.sSup_mem hIne
  have hends (f) (hf : f ∈ W2) : toll L F S Z (G ^ 20) f (line p (sInf I)) ≤ 87 / G ^ 4 ∨
      toll L F S Z (G ^ 20) f (line p (sSup I)) ≤ 87 / G ^ 4 := by
    have h6 := hWi f (mem_filter.mp hf).1
    rcases h.move_end (b := b) h6.2.1 (x := (j, y)) (y := (k, z)) hjk hya hza (csInf_le hI.bddBelow (hmemI f hf))
      (le_csSup hI.bddAbove (hmemI f hf)) ha hc (hmemI f hf) h6.2.2 with h7 | h7 | h7
    · exact Or.inl h7
    · exact Or.inr h7
    · exact absurd h6.1 h7
  let Wa := {f ∈ W2 | toll L F S Z (G ^ 20) f (line p (sInf I)) ≤ 87 / G ^ 4}
  let Wc := {f ∈ W2 | toll L F S Z (G ^ 20) f (line p (sSup I)) ≤ 87 / G ^ 4}
  have hhalf : #W2 ≤ #Wa + #Wc := by
    refine le_trans (card_le_card fun f hf => ?_) (card_union_le Wa Wc)
    rcases hends f hf with h6 | h6
    · exact mem_union_left _ (mem_filter.mpr ⟨hf, h6⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hf, h6⟩)
  have hsub : W2 ⊆ F := fun f hf => (hWi f (mem_filter.mp hf).1).1
  have hlast {A : Finset (Cell n)} (hA : #W2 ≤ 2 * #A) : (#F : ℝ) ^ 3 ≤ 65536 * (n : ℝ) ^ 4 * #A := by
    have h6 : (#W2 : ℝ) ≤ 2 * #A := by exact_mod_cast hA
    refine hcube.trans ((mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_)
    ring
  rcases le_total (#Wc) (#Wa) with h6 | h6
  · exact h.drop_of_toll hF h1 h2 (hsize _ ha.1.1) (h5 _) ha.1 ((filter_subset _ _).trans hsub) (hlast (A := Wa) (by omega))
      fun f hf => (mem_filter.mp hf).2
  · exact h.drop_of_toll hF h1 h2 (hsize _ hc.1.1) (h5 _) hc.1 ((filter_subset _ _).trans hsub) (hlast (A := Wc) (by omega))
      fun f hf => (mem_filter.mp hf).2

end Data

end

end Duplex.Plan
