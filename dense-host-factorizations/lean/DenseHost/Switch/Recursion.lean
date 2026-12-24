module

public import DenseHost.Switch.Master

@[expose] public section

/-!
# Inclusion probabilities, averaged over the placements (Lemma 8.7)

`S` is a set of edges on `Fin v`, `φ : Fin v ↪ Fin N` a placement, `im φ S` the image. For a weight `ρ` on the `k`-factors
of the host, `2k ≤ g`, we compare `W(im φ S)/((k/g)^|S| W(∅))` with `1 - ι(S)(1/k - 1/g)`, `ι` the number of pairs of adjacent
edges, on average over the placements inside `G` (`inclusion_avg`). The inputs are the presence bound, the weight of the bad
factors and the averages of the defects.
-/

namespace DenseHost.Switch

open Finset OneFactorizations
open scoped Classical

noncomputable section

variable {N v : ℕ}

/-- The image of a set of edges. -/
def im (φ : Fin v ↪ Fin N) (S : Finset (Sym2 (Fin v))) : Finset (Sym2 (Fin N)) := S.image (Sym2.map φ)

/-- The degree in a set of edges. -/
def dS (S : Finset (Sym2 (Fin v))) (a : Fin v) : ℕ := (univ.filter fun b => s(a, b) ∈ S).card

/-- The number of pairs of adjacent edges. -/
def iS (S : Finset (Sym2 (Fin v))) : ℝ := ∑ a, ((dS S a).choose 2 : ℝ)

lemma im_injective (φ : Fin v ↪ Fin N) : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective

lemma card_im (φ : Fin v ↪ Fin N) (S : Finset (Sym2 (Fin v))) : (im φ S).card = S.card :=
  card_image_of_injective _ (im_injective φ)

lemma im_insert (φ : Fin v ↪ Fin N) (S : Finset (Sym2 (Fin v))) (a b : Fin v) :
    im φ (insert s(a, b) S) = insert s(φ a, φ b) (im φ S) := by
  unfold im; rw [image_insert, Sym2.map_mk]

lemma mem_im {φ : Fin v ↪ Fin N} {S : Finset (Sym2 (Fin v))} {a b : Fin v} : s(φ a, φ b) ∈ im φ S ↔ s(a, b) ∈ S := by
  unfold im
  rw [mem_image]
  constructor
  · rintro ⟨e, he, h⟩
    rw [← Sym2.map_mk] at h
    exact im_injective φ h ▸ he
  · intro h; exact ⟨_, h, Sym2.map_mk _ _ _⟩

lemma degE_im (φ : Fin v ↪ Fin N) (S : Finset (Sym2 (Fin v))) (a : Fin v) : degE (im φ S) (φ a) = dS S a := by
  unfold degE dS
  symm
  refine card_bij (fun b _ => φ b) (fun b hb => ?_) (fun b _ c _ h => φ.injective h) (fun w hw => ?_)
  · exact mem_filter.2 ⟨mem_univ _, mem_im.2 (mem_filter.1 hb).2⟩
  · obtain ⟨e, he, h⟩ := mem_image.1 (mem_filter.1 hw).2
    induction e using Sym2.ind with
    | _ c d =>
      rw [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨d, mem_filter.2 ⟨mem_univ _, φ.injective h1 ▸ he⟩, h2⟩
      · refine ⟨c, mem_filter.2 ⟨mem_univ _, ?_⟩, h1⟩
        rw [← φ.injective h2, Sym2.eq_swap]; exact he

lemma dS_insert {S : Finset (Sym2 (Fin v))} {a b : Fin v} (hab : a ≠ b) (h : s(a, b) ∉ S) (c : Fin v) :
    dS (insert s(a, b) S) c = dS S c + (if c = a ∨ c = b then 1 else 0) := by
  unfold dS
  by_cases hc : c = a ∨ c = b
  · rw [if_pos hc]
    -- the new neighbour
    obtain ⟨d, hd1, hd2⟩ : ∃ d, s(c, d) = s(a, b) ∧ ∀ w, s(c, w) = s(a, b) → w = d := by
      rcases hc with rfl | rfl
      · exact ⟨b, rfl, fun w hw => by
          rcases Sym2.eq_iff.1 hw with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1 hab⟩
      · refine ⟨a, Sym2.eq_swap, fun w hw => ?_⟩
        rcases Sym2.eq_iff.1 hw with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1.symm hab
        · exact h2
    have e : (univ.filter fun w => s(c, w) ∈ insert s(a, b) S) = insert d (univ.filter fun w => s(c, w) ∈ S) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl (hd2 w h1)
        · exact Or.inr h1
      · rintro (rfl | h1)
        · exact Or.inl hd1
        · exact Or.inr h1
    rw [e, card_insert_of_notMem]
    intro h1
    exact h (hd1 ▸ (mem_filter.1 h1).2)
  · rw [if_neg hc, add_zero]
    congr 1
    refine filter_congr fun w _ => ?_
    rw [mem_insert, or_iff_right]
    intro h1
    rcases Sym2.eq_iff.1 h1 with ⟨h2, _⟩ | ⟨h2, _⟩
    · exact hc (Or.inl h2)
    · exact hc (Or.inr h2)

lemma iS_insert {S : Finset (Sym2 (Fin v))} {a b : Fin v} (hab : a ≠ b) (h : s(a, b) ∉ S) :
    iS (insert s(a, b) S) = iS S + dS S a + dS S b := by
  unfold iS
  have e : ∀ c, ((dS (insert s(a, b) S) c).choose 2 : ℝ) =
      ((dS S c).choose 2 : ℝ) + ((if c = a then (dS S a : ℝ) else 0) + if c = b then (dS S b : ℝ) else 0) := by
    intro c
    rw [dS_insert hab h]
    by_cases h1 : c = a
    · subst h1
      rw [if_pos (Or.inl rfl), if_pos rfl, if_neg hab, Nat.choose_succ_succ' _ 1]
      push_cast; rw [Nat.choose_one_right]; ring
    · by_cases h2 : c = b
      · subst h2
        rw [if_pos (Or.inr rfl), if_neg h1, if_pos rfl, Nat.choose_succ_succ' _ 1]
        push_cast; rw [Nat.choose_one_right]; ring
      · rw [if_neg (by tauto), if_neg h1, if_neg h2]; simp
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  ring

lemma dS_le (S : Finset (Sym2 (Fin v))) (a : Fin v) : dS S a ≤ S.card := by
  unfold dS
  refine card_le_card_of_injOn (fun b => s(a, b)) (fun b hb => (mem_filter.1 hb).2) ?_
  intro b _ c _ h
  dsimp only at h
  rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

lemma iS_nonneg (S : Finset (Sym2 (Fin v))) : 0 ≤ iS S := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma iS_le (S : Finset (Sym2 (Fin v))) : iS S ≤ v * (S.card : ℝ) ^ 2 := by
  unfold iS
  calc _ ≤ ∑ a : Fin v, (S.card : ℝ) ^ 2 := by
        refine sum_le_sum fun a _ => ?_
        have h1 : (dS S a).choose 2 ≤ S.card ^ 2 :=
          (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (dS_le S a) 2)
        exact_mod_cast h1
    _ = _ := by simp

/-! ## The real inequality of one step -/

/-- The factor `κ = q/(1 - π + πq)`, `π = k/g`, `q = (1 - a/k)(1 - b/k)`, is `1 - (a+b)(1/k - 1/g) + O(1/k²)`. -/
lemma kappa_bound {k g a b : ℝ} (hk : 1 ≤ k) (hkg : 2 * k ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 4 * (a + b) ≤ g) :
    let q := (1 - a / k) * (1 - b / k)
    let den := 1 - k / g + k / g * q
    1 / 4 ≤ den ∧ |q / den - (1 - (a + b) * (1 / k - 1 / g))| ≤ 8 * ((a + b) ^ 2 + (a + b) ^ 3) / k ^ 2 := by
  intro q den
  have hk0 : 0 < k := by linarith
  have hg0 : 0 < g := by linarith
  have hpi : k / g ≤ 1 / 2 := by rw [div_le_div_iff₀ hg0 (by norm_num)]; linarith
  have hpi0 : 0 ≤ k / g := by positivity
  set d := a + b with hd
  have hd0 : 0 ≤ d := by linarith
  have e1 : k / g * q = (k ^ 2 - k * d + a * b) / (g * k) := by
    simp only [q, hd]; field_simp; ring
  have h1 : -(1 / 4) ≤ k / g * q := by
    rw [e1, le_div_iff₀ (by positivity)]
    have : 0 ≤ a * b := mul_nonneg ha hb
    nlinarith [sq_nonneg k, mul_nonneg hk0.le hd0, mul_le_mul_of_nonneg_left hab hk0.le]
  have hden : 1 / 4 ≤ den := by simp only [den]; linarith
  refine ⟨hden, ?_⟩
  have hden0 : 0 < den := by linarith
  have hab2 : a * b ≤ d ^ 2 := by rw [hd]; nlinarith
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have hq : 1 - q = d / k - a * b / k ^ 2 := by simp only [q, hd]; field_simp; ring
  have hqabs : |1 - q| ≤ (d + d ^ 2) / k := by
    rw [hq]
    have h2 : 0 ≤ d / k := by positivity
    have h3 : 0 ≤ a * b / k ^ 2 := by positivity
    have h4 : a * b / k ^ 2 ≤ d ^ 2 / k := by
      rw [div_le_div_iff₀ (by positivity) hk0]
      have : d ^ 2 * k ≤ d ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hab2 hk0.le]
    rw [abs_le, add_div]; constructor <;> [linarith; linarith [show 0 ≤ d ^ 2 / k by positivity]]
  have hγ : 1 / k - 1 / g = (1 - k / g) / k := by field_simp
  have key : q / den - (1 - d * (1 / k - 1 / g)) =
      (-(d * (1 / k - 1 / g) * (k / g) * (1 - q)) + (1 - k / g) * (a * b) / k ^ 2) / den := by
    rw [eq_div_iff hden0.ne', sub_mul, div_mul_cancel₀ _ hden0.ne']
    have h5 : (1 - k / g) * (1 - q) = d * (1 / k - 1 / g) - (1 - k / g) * (a * b) / k ^ 2 := by
      rw [hq, hγ]; field_simp
    simp only [den]
    linear_combination -h5
  rw [key, abs_div, abs_of_pos hden0, div_le_iff₀ hden0]
  have hγ0 : 0 ≤ 1 / k - 1 / g := by
    rw [hγ]; exact div_nonneg (by linarith) hk0.le
  have hγ1 : 1 / k - 1 / g ≤ 1 / k := by linarith [show 0 ≤ 1 / g by positivity]
  have h6 : |d * (1 / k - 1 / g) * (k / g) * (1 - q)| ≤ (d ^ 2 + d ^ 3) / k ^ 2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hd0 hγ0) hpi0)]
    calc _ ≤ d * (1 / k) * 1 * ((d + d ^ 2) / k) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hγ1 hd0) (by linarith) hpi0 (by positivity)) hqabs
            (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have h7 : |(1 - k / g) * (a * b) / k ^ 2| ≤ d ^ 2 / k ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) hab0) (by positivity))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc _ ≤ 1 * (a * b) := mul_le_mul_of_nonneg_right (by linarith) hab0
      _ ≤ _ := by rw [one_mul]; exact hab2
  calc _ ≤ (d ^ 2 + d ^ 3) / k ^ 2 + d ^ 2 / k ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]; exact add_le_add h6 h7
    _ ≤ 8 * (d ^ 2 + d ^ 3) / k ^ 2 * (1 / 4) := by
        rw [← add_div, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [pow_nonneg hd0 3]
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- One step of the recursion for the normalised probabilities. -/
lemma step_real {k g l a b i WE WF W0 R M : ℝ} {s : ℕ} (hk : 1 ≤ k) (hkg : 2 * k ≤ g) (hl : l = g - k) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : 4 * (a + b) ≤ g) (habM : a + b ≤ M) (hi0 : 0 ≤ i) (hiM : i ≤ M) (hW0 : 0 < W0)
    (h : |k / l * ((1 - a / k) * (1 - b / k)) * (WE - WF) - WF| ≤ R) :
    |WF / ((k / g) ^ (s + 1) * W0) - (1 - (i + a + b) * (1 / k - 1 / g))| ≤
      (1 + M + 8 * (M ^ 2 + M ^ 3)) * |WE / ((k / g) ^ s * W0) - (1 - i * (1 / k - 1 / g))| +
        (1 + M) * (M ^ 2 + 8 * (M ^ 2 + M ^ 3)) * (if a + b = 0 then 0 else 1 / k ^ 2) + 4 * (R / ((k / g) ^ (s + 1) * W0)) := by
  have hk0 : 0 < k := by linarith
  have hg0 : 0 < g := by linarith
  have hl0 : 0 < l := by linarith
  have hM0 : 0 ≤ M := hi0.trans hiM
  obtain ⟨hden, hκ⟩ := kappa_bound hk hkg ha hb hab
  set q := (1 - a / k) * (1 - b / k) with hq
  set den := 1 - k / g + k / g * q with hden'
  have hden0 : 0 < den := by linarith
  set κ := q / den with hκ'
  set γ := 1 / k - 1 / g with hγ
  set d := a + b with hd
  have hd0 : 0 ≤ d := by linarith
  have hγ0 : 0 ≤ γ := by
    rw [hγ, sub_nonneg]; exact one_div_le_one_div_of_le hk0 (by linarith)
  have hγ1 : γ ≤ 1 / k := by linarith [show 0 ≤ 1 / g by positivity]
  have hk1 : 1 / k ≤ 1 := by rw [div_le_one hk0]; exact hk
  have hπ : 0 < k / g := by positivity
  set P1 := (k / g) ^ (s + 1) * W0 with hP1
  have hP10 : 0 < P1 := by positivity
  set pE := WE / ((k / g) ^ s * W0) with hpE
  -- the exact recursion up to `R`
  have h1 : |WF / P1 - κ * pE| ≤ 4 * (R / P1) := by
    have e1 : WF / P1 - κ * pE = -((k / l * q * (WE - WF) - WF) * ((l / g) / den)) / P1 := by
      have e2 : κ * pE = κ * (k / g) * WE / P1 := by
        rw [hpE, hP1, pow_succ]; field_simp
      have e3 : (k / l * q * (WE - WF) - WF) * ((l / g) / den) = κ * (k / g) * WE - WF := by
        have e4 : den * g = l + k * q := by rw [hden', hl]; field_simp
        rw [hκ']
        field_simp
        rw [mul_comm] at e4
        linear_combination (WF) * e4
      rw [e2, e3]; ring
    have h2 : 0 ≤ (l / g) / den := by positivity
    have h3 : (l / g) / den ≤ 4 := by
      rw [div_le_iff₀ hden0]
      have : l / g ≤ 1 := by rw [div_le_one hg0]; linarith
      linarith
    rw [e1, neg_div, abs_neg, abs_div, abs_of_pos hP10, abs_mul, abs_of_nonneg h2, show 4 * (R / P1) = R * 4 / P1 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul h h3 h2 ((abs_nonneg _).trans h)) hP10.le
  -- the size of `κ`
  set ind : ℝ := if d = 0 then 0 else 1 / k ^ 2 with hind
  have hind0 : 0 ≤ ind := by rw [hind]; split_ifs <;> positivity
  have hd2 : d ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hd0 habM 2
  have hd3 : d ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hd0 habM 3
  have h4 : |κ - (1 - d * γ)| ≤ 8 * (M ^ 2 + M ^ 3) * ind := by
    refine hκ.trans ?_
    rw [hind]
    split_ifs with h0
    · rw [h0]; simp
    · rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hind1 : ind ≤ 1 := by
    rw [hind]; split_ifs
    · norm_num
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ hk
  have hdγ : 0 ≤ d * γ ∧ d * γ ≤ M := by
    refine ⟨mul_nonneg hd0 hγ0, ?_⟩
    calc d * γ ≤ M * 1 := mul_le_mul habM (hγ1.trans hk1) hγ0 hM0
      _ = M := mul_one _
  have h5 : |κ| ≤ 1 + M + 8 * (M ^ 2 + M ^ 3) := by
    have h6 : |κ| ≤ |κ - (1 - d * γ)| + |1 - d * γ| := by
      have := abs_add_le (κ - (1 - d * γ)) (1 - d * γ); simpa using this
    have h7 : |1 - d * γ| ≤ 1 + M := by rw [abs_le]; constructor <;> linarith [hdγ.1, hdγ.2]
    have h8 : 8 * (M ^ 2 + M ^ 3) * ind ≤ 8 * (M ^ 2 + M ^ 3) := mul_le_of_le_one_right (by positivity) hind1
    linarith
  -- the cross term
  have hiγ : 0 ≤ i * γ ∧ i * γ ≤ M := by
    refine ⟨mul_nonneg hi0 hγ0, ?_⟩
    calc i * γ ≤ M * 1 := mul_le_mul hiM (hγ1.trans hk1) hγ0 hM0
      _ = M := mul_one _
  have h9 : |κ * (1 - i * γ) - (1 - (i + a + b) * γ)| ≤ (1 + M) * (M ^ 2 + 8 * (M ^ 2 + M ^ 3)) * ind := by
    have e5 : κ * (1 - i * γ) - (1 - (i + a + b) * γ) = (κ - (1 - d * γ)) * (1 - i * γ) + d * γ * (i * γ) := by
      rw [hd]; ring
    have h10 : |1 - i * γ| ≤ 1 + M := by rw [abs_le]; constructor <;> linarith [hiγ.1, hiγ.2]
    have h11 : |d * γ * (i * γ)| ≤ M ^ 2 * ind := by
      rw [abs_of_nonneg (mul_nonneg hdγ.1 hiγ.1), hind]
      split_ifs with h0
      · rw [h0]; simp
      · calc d * γ * (i * γ) = (d * i) * γ ^ 2 := by ring
          _ ≤ (M * M) * (1 / k) ^ 2 := mul_le_mul (mul_le_mul habM hiM hi0 hM0) (pow_le_pow_left₀ hγ0 hγ1 2)
              (sq_nonneg _) (by positivity)
          _ = _ := by rw [one_div_pow]; ring
    rw [e5]
    calc _ ≤ 8 * (M ^ 2 + M ^ 3) * ind * (1 + M) + M ^ 2 * ind := by
          refine (abs_add_le _ _).trans (add_le_add ?_ h11)
          rw [abs_mul]
          exact mul_le_mul h4 h10 (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hM0 (sq_nonneg M)) hind0]
  -- conclusion
  have e6 : WF / P1 - (1 - (i + a + b) * γ) =
      (WF / P1 - κ * pE) + κ * (pE - (1 - i * γ)) + (κ * (1 - i * γ) - (1 - (i + a + b) * γ)) := by ring
  rw [e6]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_right h5 (abs_nonneg (pE - (1 - i * γ)))
  linarith

/-! ## The recursion -/

/-- The placements of `S` in `G`. -/
def adm (G : SimpleGraph (Fin N)) (S : Finset (Sym2 (Fin v))) : Finset (Fin v ↪ Fin N) :=
  univ.filter fun φ => ∀ e ∈ im φ S, e ∈ G.edgeSet

lemma card_emb_le : (Fintype.card (Fin v ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ v := by
  have h1 : Fintype.card (Fin v ↪ Fin N) ≤ Fintype.card (Fin v → Fin N) :=
    Fintype.card_le_of_injective _ DFunLike.coe_injective
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
  exact_mod_cast h1

/-- The error of one step, without the defect. -/
def e0c (n m N l k : ℕ) (η : ℝ) : ℝ := N * (η + Kc n m * (tau l k * ((l : ℝ)⁻¹ * (k : ℝ)⁻¹)))

/-- The arithmetic of one step. -/
lemma tail_arith {S1 c Nv K1 K1s K2 K3 Pm cb ind I e b δ s D T0 : ℝ} (hK3 : K3 = K2 + 12 * Pm + 8 * cb + 4)
    (hK1 : 1 ≤ K1) (hK1s : 1 ≤ K1s) (hK2 : 0 ≤ K2) (hPm : 0 ≤ Pm) (hcb : 0 ≤ cb) (hs : 0 ≤ s) (hNv : 0 ≤ Nv) (hI : 0 ≤ I)
    (he : 0 ≤ e) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (h1 : S1 ≤ K3 * s * K1s * Nv * T0) (hT : T0 ≤ I + e + b + δ) (hi : ind ≤ I)
    (hi0 : 0 ≤ ind) (hc : 0 ≤ c) (hcN : c ≤ Nv) (hD : D ≤ δ * Nv) :
    K1 * S1 + c * (K2 * ind) + 4 * D + c * (12 * Pm * e) + c * (8 * cb * b) ≤
      K3 * (s + 1) * (K1s * K1) * Nv * (I + e + b + δ) := by
  set T := I + e + b + δ with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hK30 : 0 ≤ K3 := by rw [hK3]; positivity
  have hK10 : 0 ≤ K1 := by linarith
  have hK1s0 : 0 ≤ K1s := by linarith
  have c1 : K1 * S1 ≤ K3 * s * (K1s * K1) * Nv * T := by
    calc K1 * S1 ≤ K1 * (K3 * s * K1s * Nv * T) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hT (by positivity))) hK10
      _ = _ := by ring
  have c2 : c * (K2 * ind) ≤ Nv * (K2 * I) := mul_le_mul hcN (mul_le_mul_of_nonneg_left hi hK2) (by positivity) hNv
  have c3 : c * (12 * Pm * e) ≤ Nv * (12 * Pm * e) := mul_le_mul_of_nonneg_right hcN (by positivity)
  have c4 : c * (8 * cb * b) ≤ Nv * (8 * cb * b) := mul_le_mul_of_nonneg_right hcN (by positivity)
  have e5 : K3 * T * Nv = (Nv * (K2 * I) + Nv * (12 * Pm * e) + Nv * (8 * cb * b) + 4 * (δ * Nv)) +
      (K2 * (e + b + δ) + 12 * Pm * (I + b + δ) + 8 * cb * (I + e + δ) + 4 * (I + e + b)) * Nv := by
    rw [hK3, hTdef]; ring
  have c5 : 0 ≤ (K2 * (e + b + δ) + 12 * Pm * (I + b + δ) + 8 * cb * (I + e + δ) + 4 * (I + e + b)) * Nv := by positivity
  have c6 : K3 * T * Nv ≤ K3 * (K1s * K1) * Nv * T := by
    have h2 : 0 ≤ K3 * T * Nv := by positivity
    calc K3 * T * Nv ≤ K3 * T * Nv * (K1s * K1) := le_mul_of_one_le_right h2 (one_le_mul_of_one_le_of_one_le hK1s hK1)
      _ = _ := by ring
  have e6 : K3 * (s + 1) * (K1s * K1) * Nv * T = K3 * s * (K1s * K1) * Nv * T + K3 * (K1s * K1) * Nv * T := by ring
  rw [e6]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Inclusion probabilities on average.** The constant depends only on `m`, `v`, `c₀` and the constant `P ≥ 1` of the
presence bound. -/
theorem inclusion_avg (m v : ℕ) {c₀ P : ℝ} (hc : 0 < c₀) (hP : 1 ≤ P) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n N g k l : ℕ) (G : SimpleGraph (Fin N)) (ρ : SimpleGraph (Fin N) → ℝ) (η β δ₀ : ℝ),
      IsRegular G g → 0 < k → 2 * k ≤ g → l = g - k → c₀ * N ≤ g → 8 * m ≤ g → 0 < N → Even n → 4 ≤ n → 0 ≤ η →
      (∀ A, 0 ≤ ρ A) → 0 < wIn G k ρ ∅ → 0 ≤ β → 0 ≤ δ₀ →
      (∀ E : Finset (Sym2 (Fin N)), E.card ≤ m → wIn G k ρ E ≤ (P * (k / g)) ^ E.card * wIn G k ρ ∅) →
      wBad n G k l η ρ ≤ β * wIn G k ρ ∅ →
      (∀ (S : Finset (Sym2 (Fin v))) (a b : Fin v), a ≠ b → s(a, b) ∉ S → S.card + 1 ≤ m →
        ∑ φ ∈ adm G (insert s(a, b) S), defect n G k l ρ (im φ S) (φ a) (φ b) ≤
          δ₀ * ((k : ℝ) / g) ^ (S.card + 1) * (N : ℝ) ^ v * wIn G k ρ ∅) →
      ∀ S : Finset (Sym2 (Fin v)), (∀ e ∈ S, ¬e.IsDiag) → S.card ≤ m →
        ∑ φ ∈ adm G S, |wIn G k ρ (im φ S) / (((k : ℝ) / g) ^ S.card * wIn G k ρ ∅) - (1 - iS S * (1 / k - 1 / g))| ≤
          C * (N : ℝ) ^ v * ((if 2 ≤ S.card then 1 / (k : ℝ) ^ 2 else 0) + e0c n m N l k η +
            β / ((k : ℝ) / g) ^ S.card + δ₀) := by
  -- constants
  set M : ℝ := max (2 * m) (v * (m : ℝ) ^ 2) with hM
  have hM0 : 0 ≤ M := le_max_of_le_left (by positivity)
  set K1 : ℝ := 1 + M + 8 * (M ^ 2 + M ^ 3) with hK1
  have hK11 : 1 ≤ K1 := by rw [hK1]; nlinarith [sq_nonneg M, pow_nonneg hM0 3]
  set K2 : ℝ := (1 + M) * (M ^ 2 + 8 * (M ^ 2 + M ^ 3)) with hK2
  have hK20 : 0 ≤ K2 := by positivity
  set cb : ℝ := 2 / c₀ + 1 with hcb
  have hcb0 : 0 ≤ cb := by positivity
  set K3 : ℝ := K2 + 12 * P ^ m + 8 * cb + 4 with hK3
  have hPm : 1 ≤ P ^ m := one_le_pow₀ hP
  have hK30 : 0 ≤ K3 := by positivity
  refine ⟨K3 * m * K1 ^ m, by positivity, ?_⟩
  intro n N g k l G ρ η β δ₀ hG hk hkg hl hgN hgm hN hn hn4 hη hρ hW0 hβ hδ hpres hbad hdef S hS hSm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkg' : 2 * (k : ℝ) ≤ g := by exact_mod_cast hkg
  have hg0 : (0 : ℝ) < g := by linarith
  have hl' : (l : ℝ) = g - k := by rw [hl, Nat.cast_sub (by omega)]
  have hl0 : (0 : ℝ) < l := by rw [hl']; linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hgm' : 8 * (m : ℝ) ≤ g := by exact_mod_cast hgm
  set W := wIn G k ρ with hW
  have hWn : ∀ E, 0 ≤ W E := fun E => wIn_nonneg hρ E
  set x : ℝ := (k : ℝ) / g with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hg0]; linarith
  set e0 := e0c n m N l k η with he0
  have he00 : 0 ≤ e0 := mul_nonneg hNr.le (add_nonneg hη (mul_nonneg (Kc_nonneg _ _) (mul_nonneg tau_nonneg (by positivity))))
  have hkl : (k : ℝ) / l ≤ 1 := by rw [div_le_one hl0, hl']; linarith
  have hkl0 : 0 ≤ (k : ℝ) / l := by positivity
  -- the statement for `S`, with a constant depending on `|S|`
  have main : ∀ S : Finset (Sym2 (Fin v)), (∀ e ∈ S, ¬e.IsDiag) → S.card ≤ m →
      ∑ φ ∈ adm G S, |W (im φ S) / (x ^ S.card * W ∅) - (1 - iS S * (1 / k - 1 / g))| ≤
        K3 * S.card * K1 ^ S.card * (N : ℝ) ^ v * ((if 2 ≤ S.card then 1 / (k : ℝ) ^ 2 else 0) + e0 + β / x ^ S.card + δ₀) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      have h1 : iS (∅ : Finset (Sym2 (Fin v))) = 0 := by simp [iS, dS]
      have h2 : ∀ φ : Fin v ↪ Fin N, im φ ∅ = ∅ := fun φ => by simp [im]
      simp only [h1, h2, card_empty, pow_zero, one_mul, div_self hW0.ne', zero_mul, sub_zero, sub_self, abs_zero,
        sum_const_zero, Nat.cast_zero, mul_zero, le_refl]
    | insert e S he ih =>
      intro hS hSm
      rw [card_insert_of_notMem he] at hSm
      have ih' := ih (fun e' he' => hS e' (mem_insert_of_mem he')) (by omega)
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          intro h; exact hS _ (mem_insert_self _ _) (Sym2.mk_isDiag_iff.2 h)
        set s := S.card with hs
        rw [card_insert_of_notMem he, iS_insert hab he]
        have hda : (dS S a : ℝ) ≤ m := by exact_mod_cast (dS_le S a).trans (by omega)
        have hdb : (dS S b : ℝ) ≤ m := by exact_mod_cast (dS_le S b).trans (by omega)
        have hiM : iS S ≤ M := by
          refine (iS_le S).trans ((mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans (le_max_right _ _))
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : S.card ≤ m)) 2
        set ind : ℝ := if (dS S a : ℝ) + dS S b = 0 then 0 else 1 / (k : ℝ) ^ 2 with hind
        have hind2 : ind ≤ if 2 ≤ s + 1 then 1 / (k : ℝ) ^ 2 else 0 := by
          rw [hind]
          split_ifs with h1 h2 h2
          · positivity
          · exact le_rfl
          · exact le_rfl
          · exfalso
            have h3 : s = 0 := by omega
            have h4 := dS_le S a
            have h5 := dS_le S b
            rw [← hs, h3] at h4 h5
            apply h1
            rw [Nat.le_zero.1 h4, Nat.le_zero.1 h5]; simp
        -- one placement
        have hone : ∀ φ ∈ adm G (insert s(a, b) S),
            |W (im φ (insert s(a, b) S)) / (x ^ (s + 1) * W ∅) - (1 - (iS S + dS S a + dS S b) * (1 / k - 1 / g))| ≤
              K1 * |W (im φ S) / (x ^ s * W ∅) - (1 - iS S * (1 / k - 1 / g))| + K2 * ind +
                4 * (defect n G k l ρ (im φ S) (φ a) (φ b) / (x ^ (s + 1) * W ∅)) + 12 * P ^ m * e0 + 8 * cb * (β / x ^ (s + 1)) := by
          intro φ hφ
          have hφ' := (mem_filter.1 hφ).2
          rw [im_insert] at hφ' ⊢
          have hxyG : G.Adj (φ a) (φ b) := by
            have := hφ' _ (mem_insert_self _ _); rwa [SimpleGraph.mem_edgeSet] at this
          have hnot : s(φ a, φ b) ∉ im φ S := fun h => he (mem_im.1 h)
          have hEm : (im φ S).card ≤ m := by rw [card_im]; omega
          have hmas := master (n := n) hG hk (by omega) hl hc hgN hN hn hn4 hη ρ hρ hEm hxyG hnot
          rw [degE_im, degE_im] at hmas
          have h1 := step_real (s := s) (M := M) hk1 hkg' hl' (Nat.cast_nonneg (dS S a)) (Nat.cast_nonneg (dS S b))
            (by linarith) ((by linarith : (dS S a : ℝ) + dS S b ≤ 2 * m).trans (le_max_left _ _)) (iS_nonneg S) hiM hW0 hmas
          refine h1.trans ?_
          have hQ : 0 < x ^ (s + 1) * W ∅ := by positivity
          -- the error terms
          have t1 : W (insert s(φ a, φ b) (im φ S)) / (x ^ (s + 1) * W ∅) ≤ P ^ m := by
            rw [div_le_iff₀ hQ]
            have h2 := hpres (insert s(φ a, φ b) (im φ S)) (by rw [card_insert_of_notMem hnot, card_im]; omega)
            rw [card_insert_of_notMem hnot, card_im, mul_pow] at h2
            refine h2.trans ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (by omega)) hQ.le
          have t2 : k / l * W (im φ S) / (x ^ (s + 1) * W ∅) ≤ 2 * P ^ m := by
            have h2 := hpres (im φ S) hEm
            rw [card_im, mul_pow] at h2
            have h3 : (k : ℝ) / l ≤ 2 * x := by
              rw [hx, ← mul_div_assoc, div_le_div_iff₀ hl0 hg0, hl']; nlinarith
            rw [div_le_iff₀ hQ]
            calc k / l * W (im φ S) ≤ 2 * x * (P ^ s * x ^ s * W ∅) := mul_le_mul h3 h2 (hWn _) (by positivity)
              _ = 2 * P ^ s * (x ^ (s + 1) * W ∅) := by rw [pow_succ]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (by omega)) (by norm_num)) hQ.le
          have t3 : wBad n G k l η ρ / (x ^ (s + 1) * W ∅) ≤ β / x ^ (s + 1) := by
            rw [div_le_div_iff₀ hQ (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_right hbad (pow_pos hx0 (s + 1)).le]
          have hwb : 0 ≤ wBad n G k l η ρ := sum_nonneg fun A _ => hρ A
          have e1 : (defect n G k l ρ (im φ S) (φ a) (φ b) +
              N * (η + Kc n m * (tau l k * ((l : ℝ)⁻¹ * (k : ℝ)⁻¹))) * (wIn G k ρ (insert s(φ a, φ b) (im φ S)) + k / l * wIn G k ρ (im φ S)) +
              (2 / c₀ + 1) * (1 + k / l) * wBad n G k l η ρ) / (x ^ (s + 1) * W ∅) =
              defect n G k l ρ (im φ S) (φ a) (φ b) / (x ^ (s + 1) * W ∅) +
              e0 * (W (insert s(φ a, φ b) (im φ S)) / (x ^ (s + 1) * W ∅) + k / l * W (im φ S) / (x ^ (s + 1) * W ∅)) +
              cb * (1 + k / l) * (wBad n G k l η ρ / (x ^ (s + 1) * W ∅)) := by
            rw [he0, e0c, hcb, hW]; ring
          rw [e1]
          have t4 : e0 * (W (insert s(φ a, φ b) (im φ S)) / (x ^ (s + 1) * W ∅) + k / l * W (im φ S) / (x ^ (s + 1) * W ∅)) ≤
              e0 * (3 * P ^ m) := mul_le_mul_of_nonneg_left (by linarith) he00
          have t5 : cb * (1 + k / l) * (wBad n G k l η ρ / (x ^ (s + 1) * W ∅)) ≤ cb * 2 * (β / x ^ (s + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hcb0) t3 (div_nonneg hwb hQ.le) (by positivity)
          have e2 : (if (dS S a : ℝ) + dS S b = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) = ind := rfl
          rw [e2]
          linarith
        -- sum over the placements
        have hsub : adm G (insert s(a, b) S) ⊆ adm G S := by
          intro φ hφ
          refine mem_filter.2 ⟨mem_univ _, fun e he => (mem_filter.1 hφ).2 e ?_⟩
          rw [im_insert]; exact mem_insert_of_mem he
        have hcard : ((adm G (insert s(a, b) S)).card : ℝ) ≤ (N : ℝ) ^ v := by
          refine le_trans ?_ (card_emb_le (N := N) (v := v))
          exact_mod_cast card_le_univ _
        have hsum := sum_le_sum hone
        refine hsum.trans ?_
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        have b1 : ∑ φ ∈ adm G (insert s(a, b) S), |W (im φ S) / (x ^ s * W ∅) - (1 - iS S * (1 / k - 1 / g))| ≤
            K3 * s * K1 ^ s * (N : ℝ) ^ v * ((if 2 ≤ s then 1 / (k : ℝ) ^ 2 else 0) + e0 + β / x ^ s + δ₀) :=
          (sum_le_sum_of_subset_of_nonneg hsub fun φ _ _ => abs_nonneg _).trans ih'
        have b2 : ∑ φ ∈ adm G (insert s(a, b) S), defect n G k l ρ (im φ S) (φ a) (φ b) / (x ^ (s + 1) * W ∅) ≤ δ₀ * (N : ℝ) ^ v := by
          have hQ : 0 < x ^ (s + 1) * W ∅ := by positivity
          rw [← sum_div, div_le_iff₀ hQ]
          refine (hdef S a b hab he hSm).trans_eq ?_
          ring
        -- the total error at level `s + 1`
        set I' : ℝ := if 2 ≤ s + 1 then 1 / (k : ℝ) ^ 2 else 0 with hI'
        have hI0 : 0 ≤ I' := by rw [hI']; split_ifs <;> positivity
        set T : ℝ := I' + e0 + β / x ^ (s + 1) + δ₀ with hT
        have hβx : 0 ≤ β / x ^ (s + 1) := by positivity
        have hT0 : 0 ≤ T := by positivity
        have hle : (if 2 ≤ s then 1 / (k : ℝ) ^ 2 else 0) + e0 + β / x ^ s + δ₀ ≤ T := by
          have h1 : (if 2 ≤ s then 1 / (k : ℝ) ^ 2 else 0) ≤ I' := by
            rw [hI']
            split_ifs with h1 h2 h2
            · exact le_rfl
            · omega
            · positivity
            · exact le_rfl
          have h2 : β / x ^ s ≤ β / x ^ (s + 1) :=
            div_le_div_of_nonneg_left hβ (by positivity) (pow_le_pow_of_le_one hx0.le hx1 (Nat.le_succ s))
          linarith
        have hfin := tail_arith (s := (s : ℝ)) (K1s := K1 ^ s) (Nv := (N : ℝ) ^ v) hK3 hK11 (one_le_pow₀ hK11) hK20
          (by positivity : 0 ≤ P ^ m) hcb0 (Nat.cast_nonneg s) (by positivity) hI0 he00 hβx hδ b1 hle hind2
          (by rw [hind]; split_ifs <;> positivity) (Nat.cast_nonneg _) hcard b2
        rw [pow_succ K1 s]
        push_cast
        exact hfin
  refine (main S hS hSm).trans ?_
  have hx' : 0 ≤ (if 2 ≤ S.card then 1 / (k : ℝ) ^ 2 else 0) + e0 + β / x ^ S.card + δ₀ := by
    have : 0 ≤ (if 2 ≤ S.card then 1 / (k : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
    positivity
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hx'
  have h1 : (S.card : ℝ) ≤ m := by exact_mod_cast hSm
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hK30) (pow_le_pow_right₀ hK11 hSm) (by positivity) (by positivity)

end

end DenseHost.Switch
