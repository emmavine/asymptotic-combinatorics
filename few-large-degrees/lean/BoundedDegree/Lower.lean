module

public import BoundedDegree.Hypotheses

@[expose] public section

/-!
# Section 3, lower bound

The article couples the random removal process with uniform regular graphs. Here the coupling is replaced by a
sub-probability `p` on the partial lists, whose image by "complement of the union" stays below the uniform law on
regular graphs (`State`). The mass lost at each step is bounded by an `L¹` distance.
-/

namespace BoundedDegree

open Finset
open scoped Classical

noncomputable section

variable {N r : ℕ}

/-- The graph left by the colours of `J`. -/
def rem (J : Finset (Fin r)) (F : Fin r → SimpleGraph (Fin N)) : SimpleGraph (Fin N) := (unionG J F)ᶜ

/-! ## Elementary facts -/

lemma avg_nonneg {α : Type*} {s : Finset α} {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ avg s f :=
  div_nonneg (sum_nonneg hf) (Nat.cast_nonneg _)

lemma abs_avg_sub_one_le {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    |avg s f - 1| ≤ avg s (fun x => |f x - 1|) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have e : avg s f - 1 = (∑ x ∈ s, (f x - 1)) / s.card := by
    unfold avg
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    field_simp
  rw [e, abs_div, abs_of_pos hc]
  unfold avg
  gcongr
  exact abs_sum_le_sum_abs _ _

/-- Renormalising a variable close to `1`. -/
lemma avg_abs_div_le {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) {η : ℝ}
    (h : avg s (fun x => |f x - 1|) ≤ η) (hη : η ≤ 1 / 2) :
    0 < avg s f ∧ avg s (fun x => |f x / avg s f - 1|) ≤ 4 * η := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hm := (abs_avg_sub_one_le hs f).trans h
  have hm1 := (abs_le.1 hm).1
  have hmpos : 0 < avg s f := by linarith
  refine ⟨hmpos, ?_⟩
  set m := avg s f with hmdef
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hm
  have hle : ∀ x ∈ s, |f x / m - 1| ≤ (|f x - 1| + η) / m := by
    intro x _
    rw [div_sub_one hmpos.ne', abs_div, abs_of_pos hmpos]
    gcongr
    calc |f x - m| = |(f x - 1) + (1 - m)| := by ring_nf
      _ ≤ |f x - 1| + |1 - m| := abs_add_le _ _
      _ ≤ |f x - 1| + η := by rw [abs_sub_comm 1 m]; linarith
  calc avg s (fun x => |f x / m - 1|) ≤ avg s (fun x => (|f x - 1| + η) / m) := by
        unfold avg; gcongr with x hx; exact hle x hx
    _ = (avg s (fun x => |f x - 1|) + η) / m := by
        unfold avg
        rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul]
        field_simp
    _ ≤ 4 * η := by
        rw [div_le_iff₀ hmpos]
        nlinarith

lemma W_ne (N s : ℕ) : W N s ≠ 0 := (W_pos N s).ne'

lemma Bf_pos (N j a : ℕ) : 0 < Bf N j a := by
  unfold Bf
  have := cc_pos
  have := W_pos N j
  have := W_pos N a
  have := W_pos N (j - a)
  positivity

lemma phiJ_pos (N : ℕ) (d : Fin r → ℕ) (J : Finset (Fin r)) : 0 < phiJ N d J := by
  unfold phiJ
  have := cc_pos
  have := W_pos N (sdeg d J)
  have : 0 < ∏ i ∈ J, W N (d i) := prod_pos fun i _ => W_pos N (d i)
  positivity

lemma fJ_nonneg (d : Fin r → ℕ) (J : Finset (Fin r)) (H : SimpleGraph (Fin N)) : 0 ≤ fJ d J H :=
  div_nonneg (Nat.cast_nonneg _) (phiJ_pos N d J).le

lemma Tn_eq_mul_fJ (d : Fin r → ℕ) (J : Finset (Fin r)) (H : SimpleGraph (Fin N)) :
    (Tn d J H : ℝ) = phiJ N d J * fJ d J H := by
  unfold fJ; rw [mul_div_cancel₀ _ (phiJ_pos N d J).ne']

lemma Xv_nonneg (j a : ℕ) (G : SimpleGraph (Fin N)) : 0 ≤ Xv j a G :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Bf_pos N j a).le (Real.exp_pos _).le)

lemma Zf_eq_mul_Xv (j a : ℕ) (G : SimpleGraph (Fin N)) :
    (Zf G a : ℝ) = Bf N j a * Real.exp (uu a / N) * Xv j a G := by
  unfold Xv
  rw [mul_div_cancel₀ _ (mul_pos (Bf_pos N j a) (Real.exp_pos _)).ne']

/-- `T_J` vanishes outside the `s_J`-regular graphs. -/
lemma Tn_eq_zero {d : Fin r → ℕ} {J : Finset (Fin r)} {H : SimpleGraph (Fin N)} (hH : H ∉ regs N (sdeg d J)) :
    Tn d J H = 0 := by
  unfold Tn
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro F hF
  rw [decs, mem_filter] at hF
  exact hH (hF.2 ▸ unionG_mem_regs hF.1)

lemma card_lists_eq_sum_Tn (d : Fin r → ℕ) (J : Finset (Fin r)) :
    (lists N d J).card = ∑ H ∈ regs N (sdeg d J), Tn d J H := by
  exact card_eq_sum_card_fiberwise fun F hF => unionG_mem_regs hF

lemma card_regs_compl {j : ℕ} (hj : j ≤ N - 1) : (regs N j).card = (regs N (N - 1 - j)).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones]
  exact sum_regs_compl hj (fun _ => 1)

/-! ## The sequential process -/

/-- The complement-of-union of a partial list is regular. -/
lemma rem_mem_regs {d : Fin r → ℕ} {J : Finset (Fin r)} {F : Fin r → SimpleGraph (Fin N)}
    (hF : F ∈ lists N d J) : rem J F ∈ regs N (N - 1 - sdeg d J) :=
  mem_regs.2 (mem_regs.1 (unionG_mem_regs hF)).compl

/-- A sub-probability on the partial lists of the colours of `J`: `p` is a mass, `Pi` the inverse of the
unrestricted probability, `A` the accumulated error. -/
structure State (N : ℕ) (d : Fin r → ℕ) (J : Finset (Fin r)) (Cst mass err : ℝ) where
  p : (Fin r → SimpleGraph (Fin N)) → ℝ
  Pi : (Fin r → SimpleGraph (Fin N)) → ℝ
  A : (Fin r → SimpleGraph (Fin N)) → ℝ
  p_nonneg : ∀ F, 0 ≤ p F
  Pi_nonneg : ∀ F, 0 ≤ Pi F
  A_nonneg : ∀ F, 0 ≤ A F
  p_mul : ∀ F ∈ lists N d J, p F * Pi F ≤ 1
  Pi_ge : ∀ F ∈ lists N d J, Cst * (1 - A F) ≤ Pi F
  marg : ∀ G : SimpleGraph (Fin N), ∑ F ∈ (lists N d J).filter (fun F => rem J F = G), p F
    ≤ if G ∈ regs N (N - 1 - sdeg d J) then ((regs N (N - 1 - sdeg d J)).card : ℝ)⁻¹ else 0
  mass_ge : mass ≤ ∑ F ∈ lists N d J, p F
  err_le : ∑ F ∈ lists N d J, p F * A F ≤ err

/-- A sum of `p · g (rem)` is at most the mean of `g` over the regular graphs. -/
lemma State.sum_le_avg {d : Fin r → ℕ} {J : Finset (Fin r)} {Cst mass err : ℝ} (S : State N d J Cst mass err)
    (g : SimpleGraph (Fin N) → ℝ) (hg : ∀ G, 0 ≤ g G) :
    ∑ F ∈ lists N d J, S.p F * g (rem J F) ≤ avg (regs N (N - 1 - sdeg d J)) g := by
  set j := N - 1 - sdeg d J
  have hmaps : ∀ F ∈ lists N d J, rem J F ∈ regs N j := fun F hF => rem_mem_regs hF
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold avg
  rw [sum_div]
  refine sum_le_sum fun G hG => ?_
  have h := S.marg G
  rw [if_pos hG] at h
  calc ∑ F ∈ (lists N d J).filter (fun F => rem J F = G), S.p F * g (rem J F)
      = (∑ F ∈ (lists N d J).filter (fun F => rem J F = G), S.p F) * g G := by
        rw [sum_mul]
        refine sum_congr rfl fun F hF => ?_
        rw [(mem_filter.1 hF).2]
    _ ≤ ((regs N j).card : ℝ)⁻¹ * g G := mul_le_mul_of_nonneg_right h (hg G)
    _ = g G / (regs N j).card := by rw [inv_mul_eq_div]

/-- The image of the uniform law on `j`-regular graphs by the removal of a uniform `a`-factor. -/
def kern (N j a : ℕ) (G' : SimpleGraph (Fin N)) : ℝ :=
  ∑ G ∈ regs N j, ∑ H ∈ factorsOf G a, if G \ H = G' then ((regs N j).card : ℝ)⁻¹ / (Zf G a) else 0

lemma kern_eq {j a : ℕ} (ha : a ≤ j) (G' : SimpleGraph (Fin N)) :
    kern N j a G' = if G' ∈ regs N (j - a) then
      ∑ F ∈ factorsOf G'ᶜ a, ((regs N j).card : ℝ)⁻¹ / (Zf (G' ⊔ F) a) else 0 := by
  unfold kern
  rw [sum_regs_factors ha]
  have h : ∀ G'' ∈ regs N (j - a), (∑ F ∈ factorsOf G''ᶜ a,
        if (G'' ⊔ F) \ F = G' then ((regs N j).card : ℝ)⁻¹ / (Zf (G'' ⊔ F) a) else 0)
      = if G'' = G' then ∑ F ∈ factorsOf G'ᶜ a, ((regs N j).card : ℝ)⁻¹ / (Zf (G' ⊔ F) a) else 0 := by
    intro G'' _
    have hsd : ∀ F ∈ factorsOf G''ᶜ a, (G'' ⊔ F) \ F = G'' := by
      intro F hF
      have hd : Disjoint G'' F := (le_compl_iff_disjoint_right.1 (mem_factorsOf.1 hF).1).symm
      rw [sup_sdiff_right_self, sdiff_eq_left.2 hd]
    rw [sum_congr rfl fun F hF => by rw [hsd F hF]]
    split_ifs with h
    · rw [h]
    · exact sum_const_zero
  rw [sum_congr rfl h, sum_ite_eq']

/-- The `L¹` distance between the image and the uniform law on `(j-a)`-regular graphs. -/
lemma kern_dist {j a : ℕ} {η₁ η₂ : ℝ} (ha : a ≤ j) (hj : j ≤ N - 1)
    (h1 : (regs N j).Nonempty) (h2 : (regs N (j - a)).Nonempty)
    (hX1 : avg (regs N j) (fun G => |Xv j a G - 1|) ≤ η₁) (hη1 : η₁ ≤ 1 / 2)
    (hX2 : avg (regs N (N - 1 - (j - a))) (fun G => |Xv (N - 1 - (j - a)) a G - 1|) ≤ η₂)
    (hη2 : η₂ ≤ 1 / 2) :
    ∑ G' ∈ regs N (j - a), |kern N j a G' - ((regs N (j - a)).card : ℝ)⁻¹| ≤ 4 * η₁ + 4 * η₂ := by
  set j₂ := N - 1 - (j - a) with hj₂
  have hcard : (regs N (j - a) : Finset (SimpleGraph (Fin N))).card = (regs N j₂ : Finset (SimpleGraph (Fin N))).card := card_regs_compl (by omega)
  have h3 : (regs N j₂).Nonempty := by rw [← card_pos, ← hcard]; exact h2.card_pos
  set n1 : ℝ := ((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ) with hn1
  set n2 : ℝ := ((regs N (j - a) : Finset (SimpleGraph (Fin N))).card : ℝ) with hn2
  have hn1pos : 0 < n1 := by rw [hn1]; exact_mod_cast h1.card_pos
  have hn2pos : 0 < n2 := by rw [hn2]; exact_mod_cast h2.card_pos
  obtain ⟨hm1pos, hm1⟩ := avg_abs_div_le h1 _ hX1 hη1
  obtain ⟨hm2pos, hm2⟩ := avg_abs_div_le h3 _ hX2 hη2
  set m1 := avg (regs N j) (Xv j a) with hm1def
  set m2 := avg (regs N j₂) (Xv j₂ a) with hm2def
  set k1 := Bf N j a * Real.exp (uu a / N) with hk1
  set k2 := Bf N j₂ a * Real.exp (uu a / N) with hk2
  have hk1pos : 0 < k1 := mul_pos (Bf_pos _ _ _) (Real.exp_pos _)
  have hk2pos : 0 < k2 := mul_pos (Bf_pos _ _ _) (Real.exp_pos _)
  set M1 := k1 * m1 with hM1
  set M2 := k2 * m2 with hM2
  have hM1pos : 0 < M1 := mul_pos hk1pos hm1pos
  have hM2pos : 0 < M2 := mul_pos hk2pos hm2pos
  have hZ1 : ∀ G : SimpleGraph (Fin N), (Zf G a : ℝ) / M1 = Xv j a G / m1 := by
    intro G
    rw [Zf_eq_mul_Xv j a G, ← hk1, hM1, mul_div_mul_left _ _ hk1pos.ne']
  have hZ2 : ∀ G : SimpleGraph (Fin N), (Zf G a : ℝ) / M2 = Xv j₂ a G / m2 := by
    intro G
    rw [Zf_eq_mul_Xv j₂ a G, ← hk2, hM2, mul_div_mul_left _ _ hk2pos.ne']
  have hsum1 : ∑ G ∈ regs N j, (Zf G a : ℝ) = n1 * M1 := by
    have : ∑ G ∈ regs N j, Xv j a G = n1 * m1 := by
      rw [hm1def]; unfold avg; rw [← hn1, mul_div_cancel₀ _ hn1pos.ne']
    rw [sum_congr rfl fun G _ => Zf_eq_mul_Xv j a G, ← hk1, ← mul_sum, this, hM1]; ring
  have hsum2 : ∑ G ∈ regs N j₂, (Zf G a : ℝ) = n2 * M2 := by
    have hn2' : ((regs N j₂).card : ℝ) = n2 := by rw [hn2, hcard]
    have : ∑ G ∈ regs N j₂, Xv j₂ a G = n2 * m2 := by
      rw [hm2def]; unfold avg; rw [hn2', mul_div_cancel₀ _ hn2pos.ne']
    rw [sum_congr rfl fun G _ => Zf_eq_mul_Xv j₂ a G, ← hk2, ← mul_sum, this, hM2]; ring
  -- the two ways of counting
  have hcount : n1 * M1 = n2 * M2 := by
    rw [← hsum1, ← hsum2]
    have h := sum_regs_factors (N := N) ha (fun _ _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    unfold Zf
    rw [h]
    exact sum_regs_compl (N := N) (j := j - a) (by omega) (fun G => ((factorsOf G a).card : ℝ))
  -- the intermediate measure
  set mt : SimpleGraph (Fin N) → ℝ := fun G' => (Zf G'ᶜ a : ℝ) / (n1 * M1) with hmt
  have hA : ∑ G' ∈ regs N (j - a), |kern N j a G' - mt G'| ≤ 4 * η₁ := by
    have hstep : ∀ G' ∈ regs N (j - a), |kern N j a G' - mt G'|
        ≤ ∑ F ∈ factorsOf G'ᶜ a, |n1⁻¹ / (Zf (G' ⊔ F) a) - n1⁻¹ / M1| := by
      intro G' hG'
      rw [kern_eq ha, if_pos hG']
      have : mt G' = ∑ F ∈ factorsOf G'ᶜ a, n1⁻¹ / M1 := by
        rw [sum_const, nsmul_eq_mul, hmt]
        unfold Zf
        field_simp
      rw [this, ← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    refine (sum_le_sum hstep).trans ?_
    have h := sum_regs_factors (N := N) ha (fun G _ => |n1⁻¹ / (Zf G a : ℝ) - n1⁻¹ / M1|)
    rw [← h]
    have hG : ∀ G ∈ regs N j, ∑ _F ∈ factorsOf G a, |n1⁻¹ / (Zf G a : ℝ) - n1⁻¹ / M1|
        ≤ |Xv j a G / m1 - 1| / n1 := by
      intro G _
      rw [sum_const, nsmul_eq_mul, ← hZ1]
      change (Zf G a : ℝ) * _ ≤ _
      rcases Nat.eq_zero_or_pos (Zf G a) with hz | hz
      · rw [hz]; simp only [Nat.cast_zero, zero_mul]; positivity
      · have hz' : (0 : ℝ) < Zf G a := by exact_mod_cast hz
        have e : n1⁻¹ / (Zf G a : ℝ) - n1⁻¹ / M1 = (1 - (Zf G a : ℝ) / M1) / (n1 * Zf G a) := by
          field_simp
        rw [e, abs_div, abs_of_pos (mul_pos hn1pos hz'), abs_sub_comm]
        apply le_of_eq
        field_simp
    refine (sum_le_sum hG).trans ?_
    rw [← sum_div]
    exact hm1
  have hB : ∑ G' ∈ regs N (j - a), |mt G' - n2⁻¹| ≤ 4 * η₂ := by
    have e : ∀ G' ∈ regs N (j - a), |mt G' - n2⁻¹| = |Xv j₂ a G'ᶜ / m2 - 1| / n2 := by
      intro G' _
      rw [← hZ2, hmt]
      simp only
      rw [hcount]
      have e' : (Zf G'ᶜ a : ℝ) / (n2 * M2) - n2⁻¹ = ((Zf G'ᶜ a : ℝ) / M2 - 1) / n2 := by
        field_simp
      rw [e', abs_div, abs_of_pos hn2pos]
    rw [sum_congr rfl e, ← sum_div,
      sum_regs_compl (N := N) (j := j - a) (by omega) (fun G => |Xv j₂ a G / m2 - 1|), ← hj₂]
    have : n2 = ((regs N j₂).card : ℝ) := by rw [hn2, hcard]
    rw [this]
    exact hm2
  calc ∑ G' ∈ regs N (j - a), |kern N j a G' - n2⁻¹|
      ≤ ∑ G' ∈ regs N (j - a), (|kern N j a G' - mt G'| + |mt G' - n2⁻¹|) :=
        sum_le_sum fun G' _ => abs_sub_le _ _ _
    _ ≤ 4 * η₁ + 4 * η₂ := by rw [sum_add_distrib]; exact add_le_add hA hB

/-- One step of the process. -/
lemma State.step {d : Fin r → ℕ} {J : Finset (Fin r)} {Cst mass err : ℝ} (S : State N d J Cst mass err)
    (hC : 0 ≤ Cst) (i : Fin r) (hi : i ∉ J) {η₁ η₂ : ℝ} {j : ℕ} (hj : j = N - 1 - sdeg d J)
    (hdj : d i ≤ j)
    (h1 : (regs N j).Nonempty) (h2 : (regs N (j - d i)).Nonempty)
    (hX1 : avg (regs N j) (fun G => |Xv j (d i) G - 1|) ≤ η₁) (hη1 : η₁ ≤ 1 / 2)
    (hX2 : avg (regs N (N - 1 - (j - d i))) (fun G => |Xv (N - 1 - (j - d i)) (d i) G - 1|) ≤ η₂)
    (hη2 : η₂ ≤ 1 / 2) :
    Nonempty (State N d (insert i J) (Cst * (Bf N j (d i) * Real.exp (uu (d i) / N)))
      (mass - (5 * η₁ + 4 * η₂)) (err + η₁)) := by
  have hj' : N - 1 - sdeg d (insert i J) = j - d i := by
    have : sdeg d (insert i J) = d i + sdeg d J := sum_insert hi
    omega
  set a := d i with ha
  set Z : (Fin r → SimpleGraph (Fin N)) → ℝ := fun F => (Zf (rem J F) a : ℝ) with hZdef
  set mp : SimpleGraph (Fin N) → ℝ := fun G' => ∑ F ∈ lists N d J, ∑ H ∈ factorsOf (rem J F) a,
    if rem J F \ H = G' then S.p F / Z F else 0 with hmp
  set mu : SimpleGraph (Fin N) → ℝ := fun G' =>
    if G' ∈ regs N (j - a) then ((regs N (j - a)).card : ℝ)⁻¹ else 0 with hmu
  set κ : SimpleGraph (Fin N) → ℝ := fun G' => min (mp G') (mu G') / mp G' with hκ
  set p' : (Fin r → SimpleGraph (Fin N)) → ℝ := fun F' =>
    S.p (restr J F') / Z (restr J F') * κ (rem (insert i J) F') with hp'
  have hmp0 : ∀ G', 0 ≤ mp G' := fun G' => sum_nonneg fun F _ => sum_nonneg fun H _ => by
    split_ifs
    · exact div_nonneg (S.p_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hmu0 : ∀ G', 0 ≤ mu G' := fun G' => by
    simp only [hmu]; split_ifs
    · exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact le_rfl
  have hκ0 : ∀ G', 0 ≤ κ G' := fun G' => div_nonneg (le_min (hmp0 _) (hmu0 _)) (hmp0 _)
  have hκ1 : ∀ G', κ G' ≤ 1 := fun G' => div_le_one_of_le₀ (min_le_left _ _) (hmp0 _)
  have hκmp : ∀ G', mp G' * κ G' = min (mp G') (mu G') := by
    intro G'
    rcases eq_or_lt_of_le (hmp0 G') with h | h
    · simp only [hκ, ← h, zero_mul, min_eq_left (hmu0 G')]
    · simp only [hκ]; rw [mul_div_cancel₀ _ h.ne']
  -- the new lists are the old ones plus one factor
  have hnew : ∀ F ∈ lists N d J, ∀ H ∈ factorsOf (rem J F) a,
      restr J (Function.update F i H) = F ∧ rem (insert i J) (Function.update F i H) = rem J F \ H := by
    intro F hF H _
    have hup : ∀ k ∈ J, Function.update F i H k = F k := fun k hk =>
      Function.update_of_ne (fun h => hi (by rw [← h]; exact hk)) _ _
    constructor
    · funext k
      by_cases hk : k ∈ J
      · simp [restr, hk, hup k hk]
      · simp [restr, hk, (mem_lists.1 hF).2.1 k hk]
    · unfold rem
      rw [unionG_insert, Function.update_self, unionG_congr hup, compl_sup, sdiff_eq, inf_comm]
  have hsum : ∀ g : (Fin r → SimpleGraph (Fin N)) → ℝ,
      ∑ F' ∈ lists N d (insert i J), g F'
        = ∑ F ∈ lists N d J, ∑ H ∈ factorsOf (rem J F) a, g (Function.update F i H) := fun g =>
    sum_lists_insert d J i hi g
  -- the marginal of the new mass
  have hmarg : ∀ G', ∑ F' ∈ (lists N d (insert i J)).filter (fun F' => rem (insert i J) F' = G'), p' F'
      = min (mp G') (mu G') := by
    intro G'
    rw [sum_filter, hsum, ← hκmp]
    simp only [hmp]
    rw [sum_mul]
    refine sum_congr rfl fun F hF => ?_
    rw [sum_mul]
    refine sum_congr rfl fun H hH => ?_
    obtain ⟨e1, e2⟩ := hnew F hF H hH
    simp only [hp', e1, e2]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  -- the mass of the states of degree `j`
  have hmp_le : ∀ G', mp G' ≤ kern N j a G' := by
    intro G'
    have hmaps : ∀ F ∈ lists N d J, rem J F ∈ regs N j := fun F hF => hj ▸ rem_mem_regs hF
    simp only [hmp, kern]
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun G hG => ?_
    have h := S.marg G
    rw [← hj, if_pos hG] at h
    have e : ∑ F ∈ (lists N d J).filter (fun F => rem J F = G), (∑ H ∈ factorsOf (rem J F) a,
          if rem J F \ H = G' then S.p F / Z F else 0)
        = (∑ F ∈ (lists N d J).filter (fun F => rem J F = G), S.p F)
            * ∑ H ∈ factorsOf G a, if G \ H = G' then (Zf G a : ℝ)⁻¹ else 0 := by
      rw [sum_mul]
      refine sum_congr rfl fun F hF => ?_
      have hr := (mem_filter.1 hF).2
      rw [mul_sum, hr]
      refine sum_congr rfl fun H _ => ?_
      split_ifs
      · simp only [hZdef, hr, div_eq_mul_inv]
      · rw [mul_zero]
    have e' : ∑ H ∈ factorsOf G a, (if G \ H = G' then ((regs N j).card : ℝ)⁻¹ / (Zf G a) else 0)
        = ((regs N j).card : ℝ)⁻¹ * ∑ H ∈ factorsOf G a, if G \ H = G' then (Zf G a : ℝ)⁻¹ else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun H _ => ?_
      split_ifs
      · rw [div_eq_mul_inv]
      · rw [mul_zero]
    rw [e, e']
    refine mul_le_mul_of_nonneg_right h (sum_nonneg fun H _ => ?_)
    split_ifs
    · exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact le_rfl
  have hmp_supp : ∀ G', G' ∉ regs N (j - a) → mp G' = 0 := by
    intro G' hG'
    refine le_antisymm ((hmp_le G').trans_eq ?_) (hmp0 _)
    rw [kern_eq hdj, if_neg hG']
  -- total mass of the pre-killed measure
  have htot : ∑ G', mp G' = ∑ F ∈ lists N d J, ∑ H ∈ factorsOf (rem J F) a, S.p F / Z F := by
    simp only [hmp]
    rw [sum_comm]
    refine sum_congr rfl fun F _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [sum_ite_eq, if_pos (mem_univ _)]
  have htot' : mass - η₁ ≤ ∑ G', mp G' := by
    have hloss : ∑ F ∈ lists N d J, S.p F * (if Zf (rem J F) a = 0 then 1 else 0) ≤ η₁ := by
      have h := S.sum_le_avg (fun G => if Zf G a = 0 then 1 else 0) (fun G => by split_ifs <;> norm_num)
      rw [← hj] at h
      refine h.trans (le_trans ?_ hX1)
      unfold avg
      refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
      split_ifs with hz
      · simp [Xv, hz]
      · exact abs_nonneg _
    have e : ∀ F ∈ lists N d J, ∑ H ∈ factorsOf (rem J F) a, S.p F / Z F
        = S.p F - S.p F * (if Zf (rem J F) a = 0 then 1 else 0) := by
      intro F _
      rw [sum_const, nsmul_eq_mul]
      change (Zf (rem J F) a : ℝ) * (S.p F / Z F) = _
      simp only [hZdef]
      split_ifs with hz
      · rw [hz]; simp
      · rw [mul_zero, sub_zero, mul_div_cancel₀]
        exact_mod_cast hz
    rw [htot, sum_congr rfl e, sum_sub_distrib]
    linarith [S.mass_ge]
  have hmass : mass - (5 * η₁ + 4 * η₂) ≤ ∑ F' ∈ lists N d (insert i J), p' F' := by
    have e1 : ∑ F' ∈ lists N d (insert i J), p' F' = ∑ G', min (mp G') (mu G') := by
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := rem (insert i J)) (fun _ _ => mem_univ _)]
      exact sum_congr rfl fun G' _ => hmarg G'
    have e2 : ∑ G', (mp G' - min (mp G') (mu G')) ≤ 4 * η₁ + 4 * η₂ := by
      have h := kern_dist (N := N) hdj (hj ▸ Nat.sub_le _ _) h1 h2 hX1 hη1 hX2 hη2
      refine le_trans ?_ h
      rw [← sum_subset (subset_univ (regs N (j - a)))]
      · refine sum_le_sum fun G' hG' => ?_
        have hm : mu G' = ((regs N (j - a)).card : ℝ)⁻¹ := by simp only [hmu, if_pos hG']
        rw [← hm]
        rcases le_total (mp G') (mu G') with h | h
        · rw [min_eq_left h, sub_self]; exact abs_nonneg _
        · rw [min_eq_right h]
          exact (sub_le_sub_right (hmp_le G') _).trans (le_abs_self _)
      · intro G' _ hG'
        rw [hmp_supp G' hG', min_eq_left (hmu0 G'), sub_self]
    rw [sum_sub_distrib] at e2
    rw [e1]
    linarith
  refine ⟨{
    p := p'
    Pi := fun F' => S.Pi (restr J F') * Z (restr J F')
    A := fun F' => S.A (restr J F') + |Xv j a (rem J (restr J F')) - 1|
    p_nonneg := fun F' => mul_nonneg (div_nonneg (S.p_nonneg _) (Nat.cast_nonneg _)) (hκ0 _)
    Pi_nonneg := fun F' => mul_nonneg (S.Pi_nonneg _) (Nat.cast_nonneg _)
    A_nonneg := fun F' => add_nonneg (S.A_nonneg _) (abs_nonneg _)
    p_mul := ?_
    Pi_ge := ?_
    marg := ?_
    mass_ge := hmass
    err_le := ?_ }⟩
  · intro F' hF'
    have hF : restr J F' ∈ lists N d J := restr_mem_lists hF' (subset_insert _ _)
    have h := S.p_mul _ hF
    rcases eq_or_ne (Z (restr J F')) 0 with hz | hz
    · simp [hp', hz]
    · have e : p' F' * (S.Pi (restr J F') * Z (restr J F'))
          = S.p (restr J F') * S.Pi (restr J F') * κ (rem (insert i J) F') := by
        simp only [hp']; field_simp
      rw [e]
      exact (mul_le_of_le_one_right (mul_nonneg (S.p_nonneg _) (S.Pi_nonneg _)) (hκ1 _)).trans h
  · intro F' hF'
    have hF : restr J F' ∈ lists N d J := restr_mem_lists hF' (subset_insert _ _)
    set F := restr J F'
    have hPi := S.Pi_ge _ hF
    have hA := S.A_nonneg F
    set x := Xv j a (rem J F) with hx
    have hZ : Z F = Bf N j a * Real.exp (uu a / N) * x := Zf_eq_mul_Xv j a _
    have hk : 0 ≤ Bf N j a * Real.exp (uu a / N) := (mul_pos (Bf_pos _ _ _) (Real.exp_pos _)).le
    have hx0 : 0 ≤ x := Xv_nonneg _ _ _
    have hx1 : 1 - |x - 1| ≤ x := by
      have := neg_abs_le (x - 1); linarith
    have key : Cst * (1 - (S.A F + |x - 1|)) ≤ S.Pi F * x := by
      have hax : 0 ≤ |x - 1| := abs_nonneg _
      rcases le_or_gt (S.A F + |x - 1|) 1 with h | h
      · have h1A : 0 ≤ 1 - S.A F := by linarith
        have h1x : 0 ≤ 1 - |x - 1| := by linarith
        calc Cst * (1 - (S.A F + |x - 1|)) ≤ (Cst * (1 - S.A F)) * (1 - |x - 1|) := by
              nlinarith [mul_nonneg hC (mul_nonneg hA hax)]
          _ ≤ S.Pi F * x := mul_le_mul hPi hx1 h1x (S.Pi_nonneg _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hC (by linarith)).trans
          (mul_nonneg (S.Pi_nonneg _) hx0)
    calc Cst * (Bf N j a * Real.exp (uu a / N)) * (1 - (S.A F + |x - 1|))
        = (Bf N j a * Real.exp (uu a / N)) * (Cst * (1 - (S.A F + |x - 1|))) := by ring
      _ ≤ (Bf N j a * Real.exp (uu a / N)) * (S.Pi F * x) := mul_le_mul_of_nonneg_left key hk
      _ = S.Pi F * Z F := by rw [hZ]; ring
  · intro G'
    rw [hmarg, hj']
    exact min_le_right _ _
  · have h := S.sum_le_avg (fun G => |Xv j a G - 1|) (fun G => abs_nonneg _)
    rw [← hj] at h
    have h' : ∑ F ∈ lists N d J, S.p F * |Xv j a (rem J F) - 1| ≤ η₁ := h.trans hX1
    have hle : ∑ F' ∈ lists N d (insert i J), p' F' * (S.A (restr J F') + |Xv j a (rem J (restr J F')) - 1|)
        ≤ ∑ F ∈ lists N d J, (S.p F * S.A F + S.p F * |Xv j a (rem J F) - 1|) := by
      rw [hsum]
      refine sum_le_sum fun F hF => ?_
      have hy : 0 ≤ S.A F + |Xv j a (rem J F) - 1| := add_nonneg (S.A_nonneg _) (abs_nonneg _)
      calc ∑ H ∈ factorsOf (rem J F) a, p' (Function.update F i H)
              * (S.A (restr J (Function.update F i H))
                + |Xv j a (rem J (restr J (Function.update F i H))) - 1|)
          ≤ ∑ H ∈ factorsOf (rem J F) a, S.p F / Z F * (S.A F + |Xv j a (rem J F) - 1|) := by
            refine sum_le_sum fun H hH => ?_
            obtain ⟨e1, e2⟩ := hnew F hF H hH
            simp only [hp', e1, e2]
            refine mul_le_mul_of_nonneg_right ?_ hy
            exact mul_le_of_le_one_right (div_nonneg (S.p_nonneg _) (Nat.cast_nonneg _)) (hκ1 _)
        _ ≤ S.p F * S.A F + S.p F * |Xv j a (rem J F) - 1| := by
            rw [sum_const, nsmul_eq_mul, ← mul_add]
            change (Zf (rem J F) a : ℝ) * (S.p F / Z F * _) ≤ _
            simp only [hZdef]
            rcases eq_or_ne (Zf (rem J F) a : ℝ) 0 with hz | hz
            · rw [hz, zero_mul]; exact mul_nonneg (S.p_nonneg _) hy
            · apply le_of_eq; field_simp
    rw [sum_add_distrib] at hle
    linarith [S.err_le]

/-! ## The start and the end -/

/-- The first state: a uniform list of factors of the colours of `E`. -/
lemma State.base {d : Fin r → ℕ} {E : Finset (Fin r)} (hreg : (regs N (sdeg d E)).Nonempty)
    (hs : sdeg d E ≤ N - 1) {η₀ : ℝ}
    (hf : avg (regs N (sdeg d E)) (fun H => |fJ d E H - 1|) ≤ η₀) (hη : η₀ ≤ 1 / 2) :
    (lists N d E).Nonempty ∧
      Nonempty (State N d E ((lists N d E).card : ℝ) (1 - 4 * η₀) 0) := by
  set s := sdeg d E with hsdef
  set n : ℝ := ((lists N d E).card : ℝ) with hn
  set nb : ℝ := ((regs N s).card : ℝ) with hnb
  have hnbpos : 0 < nb := by rw [hnb]; exact_mod_cast hreg.card_pos
  obtain ⟨hmpos, hm⟩ := avg_abs_div_le hreg _ hf hη
  set m := avg (regs N s) (fJ d E) with hmdef
  have hphi := phiJ_pos N d E
  have hnval : n = nb * (phiJ N d E * m) := by
    have h : ∑ H ∈ regs N s, fJ d E H = nb * m := by
      rw [hmdef]; unfold avg; rw [← hnb, mul_div_cancel₀ _ hnbpos.ne']
    have h2 : n = ∑ H ∈ regs N s, (Tn d E H : ℝ) := by
      rw [hn, card_lists_eq_sum_Tn]; push_cast; rfl
    rw [h2, sum_congr rfl fun H _ => Tn_eq_mul_fJ d E H, ← mul_sum, h]; ring
  have hnpos : 0 < n := by rw [hnval]; positivity
  have hne : (lists N d E).Nonempty := by
    rw [← card_pos]; rw [hn] at hnpos; exact_mod_cast hnpos
  refine ⟨hne, ?_⟩
  have hdeg : N - 1 - s ≤ N - 1 := Nat.sub_le _ _
  have hcard : ((regs N (N - 1 - s)).card : ℝ) = nb := by
    rw [hnb, card_regs_compl hs]
  set mp : SimpleGraph (Fin N) → ℝ := fun G => (((lists N d E).filter fun F => rem E F = G).card : ℝ) / n with hmp
  set mu : SimpleGraph (Fin N) → ℝ := fun G => if G ∈ regs N (N - 1 - s) then nb⁻¹ else 0 with hmu
  set κ : SimpleGraph (Fin N) → ℝ := fun G => min (mp G) (mu G) / mp G with hκ
  have hmp0 : ∀ G, 0 ≤ mp G := fun G => div_nonneg (Nat.cast_nonneg _) hnpos.le
  have hmu0 : ∀ G, 0 ≤ mu G := fun G => by
    simp only [hmu]; split_ifs
    · exact inv_nonneg.2 hnbpos.le
    · exact le_rfl
  have hκ0 : ∀ G, 0 ≤ κ G := fun G => div_nonneg (le_min (hmp0 _) (hmu0 _)) (hmp0 _)
  have hκ1 : ∀ G, κ G ≤ 1 := fun G => div_le_one_of_le₀ (min_le_left _ _) (hmp0 _)
  have hκmp : ∀ G, mp G * κ G = min (mp G) (mu G) := by
    intro G
    rcases eq_or_lt_of_le (hmp0 G) with h | h
    · simp only [hκ, ← h, zero_mul, min_eq_left (hmu0 G)]
    · simp only [hκ]; rw [mul_div_cancel₀ _ h.ne']
  have hmarg : ∀ G, ∑ F ∈ (lists N d E).filter (fun F => rem E F = G), κ (rem E F) / n
      = min (mp G) (mu G) := by
    intro G
    rw [← hκmp, sum_congr rfl fun F hF => by rw [(mem_filter.1 hF).2], sum_const, nsmul_eq_mul]
    simp only [hmp]
    ring
  have hrem : ∀ H ∈ regs N s, mp Hᶜ = (Tn d E H : ℝ) / n := by
    intro H _
    have : (lists N d E).filter (fun F => rem E F = Hᶜ) = decs d E H := by
      unfold decs rem
      exact filter_congr fun F _ => compl_inj_iff
    simp only [hmp, this]; rfl
  have hdist : ∑ G ∈ regs N (N - 1 - s), |mp G - nb⁻¹| ≤ 4 * η₀ := by
    rw [← sum_regs_compl (N := N) (j := s) hs (fun G => |mp G - nb⁻¹|)]
    have e : ∀ H ∈ regs N s, |mp Hᶜ - nb⁻¹| = |fJ d E H / m - 1| / nb := by
      intro H hH
      rw [hrem H hH, Tn_eq_mul_fJ, hnval]
      have e' : phiJ N d E * fJ d E H / (nb * (phiJ N d E * m)) - nb⁻¹ = (fJ d E H / m - 1) / nb := by
        field_simp
      rw [e', abs_div, abs_of_pos hnbpos]
    rw [sum_congr rfl e, ← sum_div]
    exact hm
  have hsupp : ∀ G, G ∉ regs N (N - 1 - s) → mp G = 0 := by
    intro G hG
    have : (lists N d E).filter (fun F => rem E F = G) = ∅ :=
      filter_eq_empty_iff.2 fun F hF h => hG (h ▸ rem_mem_regs hF)
    simp [hmp, this]
  have htot : ∑ G, mp G = 1 := by
    simp only [hmp]
    rw [← sum_div, ← Nat.cast_sum,
      ← card_eq_sum_card_fiberwise (s := lists N d E) (f := rem E) (t := univ) (fun _ _ => mem_univ _), ← hn,
      div_self hnpos.ne']
  refine ⟨{
    p := fun F => κ (rem E F) / n
    Pi := fun _ => n
    A := fun _ => 0
    p_nonneg := fun F => div_nonneg (hκ0 _) hnpos.le
    Pi_nonneg := fun _ => hnpos.le
    A_nonneg := fun _ => le_rfl
    p_mul := fun F _ => by rw [div_mul_cancel₀ _ hnpos.ne']; exact hκ1 _
    Pi_ge := fun F _ => by rw [sub_zero, mul_one]
    marg := fun G => by
      rw [hmarg, ← hsdef, hcard]
      exact min_le_right _ _
    mass_ge := ?_
    err_le := by simp }⟩
  have e1 : ∑ F ∈ lists N d E, κ (rem E F) / n = ∑ G, min (mp G) (mu G) := by
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := rem E) (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun G _ => hmarg G
  have e2 : ∑ G, (mp G - min (mp G) (mu G)) ≤ 4 * η₀ := by
    refine le_trans ?_ hdist
    rw [← sum_subset (subset_univ (regs N (N - 1 - s)))]
    · refine sum_le_sum fun G hG => ?_
      have hm' : mu G = nb⁻¹ := by simp only [hmu, if_pos hG]
      rw [← hm']
      rcases le_total (mp G) (mu G) with h | h
      · rw [min_eq_left h, sub_self]; exact abs_nonneg _
      · rw [min_eq_right h]; exact le_abs_self _
    · intro G _ hG
      rw [hsupp G hG, min_eq_left (hmu0 G), sub_self]
  rw [sum_sub_distrib, htot] at e2
  rw [e1]
  linarith

/-- The last step: every state of the colours outside `E` gives a lower bound for `R(d)`. -/
lemma State.final {d : Fin r → ℕ} {E : Finset (Fin r)} {Cst mass err η : ℝ}
    (S : State N d (univ \ E) Cst mass err) (hC : 0 ≤ Cst)
    (hdeg : N - 1 - sdeg d (univ \ E) = sdeg d E)
    (hf : avg (regs N (sdeg d E)) (fun H => |fJ d E H - 1|) ≤ η) :
    Cst * phiJ N d E * (mass - err - η) ≤ numFact N d := by
  set J := univ \ E with hJ
  have hsplit : numFact N d = ∑ F ∈ lists N d J, Tn d E (rem J F) := by
    have h := Tn_union (N := N) d J E sdiff_disjoint ⊤
    rw [hJ, sdiff_union_of_subset (subset_univ E), ← hJ, ← numFact_eq_Tn] at h
    rw [h, filter_true_of_mem fun F _ => le_top]
    simp only [rem, top_sdiff]
  have hlow : ∑ F ∈ lists N d J, S.p F * (Cst * phiJ N d E * (1 - S.A F - |fJ d E (rem J F) - 1|))
      ≤ (numFact N d : ℝ) := by
    rw [hsplit, Nat.cast_sum]
    refine sum_le_sum fun F hF => ?_
    set f := fJ d E (rem J F) with hfdef
    have hf0 : 0 ≤ f := fJ_nonneg _ _ _
    have hA := S.A_nonneg F
    have key : Cst * (1 - S.A F - |f - 1|) ≤ S.Pi F * f := by
      have hax : 0 ≤ |f - 1| := abs_nonneg _
      have hx1 : 1 - |f - 1| ≤ f := by
        have := neg_abs_le (f - 1); linarith
      rcases le_or_gt (S.A F + |f - 1|) 1 with h | h
      · have h1A : 0 ≤ 1 - S.A F := by linarith
        have h1x : 0 ≤ 1 - |f - 1| := by linarith
        calc Cst * (1 - S.A F - |f - 1|) ≤ (Cst * (1 - S.A F)) * (1 - |f - 1|) := by
              nlinarith [mul_nonneg hC (mul_nonneg hA hax)]
          _ ≤ S.Pi F * f := mul_le_mul (S.Pi_ge F hF) hx1 h1x (S.Pi_nonneg _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hC (by linarith)).trans
          (mul_nonneg (S.Pi_nonneg _) hf0)
    have hT : (Tn d E (rem J F) : ℝ) = phiJ N d E * f := Tn_eq_mul_fJ _ _ _
    calc S.p F * (Cst * phiJ N d E * (1 - S.A F - |f - 1|))
        = S.p F * (phiJ N d E * (Cst * (1 - S.A F - |f - 1|))) := by ring
      _ ≤ S.p F * (phiJ N d E * (S.Pi F * f)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (phiJ_pos _ _ _).le) (S.p_nonneg _)
      _ = (S.p F * S.Pi F) * (phiJ N d E * f) := by ring
      _ ≤ 1 * (phiJ N d E * f) :=
          mul_le_mul_of_nonneg_right (S.p_mul F hF) (mul_nonneg (phiJ_pos _ _ _).le hf0)
      _ = (Tn d E (rem J F) : ℝ) := by rw [one_mul, hT]
  refine le_trans ?_ hlow
  have e : ∑ F ∈ lists N d J, S.p F * (Cst * phiJ N d E * (1 - S.A F - |fJ d E (rem J F) - 1|))
      = Cst * phiJ N d E * ((∑ F ∈ lists N d J, S.p F) - (∑ F ∈ lists N d J, S.p F * S.A F)
          - ∑ F ∈ lists N d J, S.p F * |fJ d E (rem J F) - 1|) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun F _ => by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (phiJ_pos _ _ _).le)
  have h := S.sum_le_avg (fun H => |fJ d E H - 1|) (fun _ => abs_nonneg _)
  rw [hdeg] at h
  have := h.trans hf
  linarith [S.mass_ge, S.err_le]

/-! ## The telescoping and the lower bound -/

/-- `ψ(J) = c^|J| / (W(N-1-s_J) ∏_J W(d_i))`: `B(j_J, d_i) = ψ(J ∪ i)/ψ(J)`. -/
def psi (N : ℕ) (d : Fin r → ℕ) (J : Finset (Fin r)) : ℝ :=
  cc ^ J.card / (W N (N - 1 - sdeg d J) * ∏ i ∈ J, W N (d i))

lemma psi_pos (N : ℕ) (d : Fin r → ℕ) (J : Finset (Fin r)) : 0 < psi N d J := by
  unfold psi
  have := cc_pos
  have := W_pos N (N - 1 - sdeg d J)
  have : 0 < ∏ i ∈ J, W N (d i) := prod_pos fun i _ => W_pos N (d i)
  positivity

lemma psi_step (d : Fin r → ℕ) (J : Finset (Fin r)) (i : Fin r) (hi : i ∉ J) :
    psi N d J * Bf N (N - 1 - sdeg d J) (d i) = psi N d (insert i J) := by
  have h : sdeg d (insert i J) = d i + sdeg d J := sum_insert hi
  have h' : N - 1 - sdeg d J - d i = N - 1 - sdeg d (insert i J) := by omega
  unfold psi Bf
  rw [h', card_insert_of_notMem hi, prod_insert hi]
  have := W_ne N (N - 1 - sdeg d J)
  have := W_ne N (d i)
  have := W_ne N (N - 1 - sdeg d (insert i J))
  have : ∏ i ∈ J, W N (d i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => W_ne N (d i)
  field_simp
  ring

/-- `B(N-1, β) Φ_{E₁} (ψ([r]∖E₂)/ψ(E₁)) Φ_{E₂} = Φ(d)`. -/
lemma telescope_blocks (d : Fin r → ℕ) (E1 E2 : Finset (Fin r)) (hdis : Disjoint E1 E2)
    (h1 : E1.Nonempty) (h2 : E2.Nonempty) (hs : sdeg d E2 = sdeg d E1) (hsum : ∑ i, d i = N - 1) :
    Bf N (N - 1) (sdeg d E1) * phiJ N d E1 * (psi N d (univ \ E2) / psi N d E1) * phiJ N d E2
      = Phi N d := by
  have hJs : sdeg d (univ \ E2) + sdeg d E2 = N - 1 := by
    rw [← hsum]; exact sum_sdiff (subset_univ E2)
  have e1 : N - 1 - sdeg d (univ \ E2) = sdeg d E1 := by omega
  have hsub : E1 ⊆ univ \ E2 := fun i hi =>
    mem_sdiff.2 ⟨mem_univ _, fun h => disjoint_left.1 hdis hi h⟩
  have hprod : (∏ i ∈ (univ \ E2) \ E1, W N (d i)) * (∏ i ∈ E1, W N (d i)) * (∏ i ∈ E2, W N (d i))
      = ∏ i, W N (d i) := by
    rw [prod_sdiff hsub, prod_sdiff (subset_univ E2)]
  have hprod' : ∏ i ∈ univ \ E2, W N (d i) = (∏ i ∈ (univ \ E2) \ E1, W N (d i)) * ∏ i ∈ E1, W N (d i) :=
    (prod_sdiff hsub).symm
  have hcard : (univ \ E2).card + E2.card = r := by
    have := card_sdiff_add_card_eq_card (subset_univ E2)
    simpa using this
  have hcard1 : E1.card ≤ (univ \ E2).card := card_le_card hsub
  have hk1 : 1 ≤ E1.card := h1.card_pos
  have hk2 : 1 ≤ E2.card := h2.card_pos
  unfold Phi Bf phiJ psi
  rw [hs, e1, hprod', ← hprod]
  have := W_ne N (sdeg d E1)
  have := W_ne N (N - 1 - sdeg d E1)
  have : ∏ i ∈ (univ \ E2) \ E1, W N (d i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => W_ne N (d i)
  have : ∏ i ∈ E1, W N (d i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => W_ne N (d i)
  have : ∏ i ∈ E2, W N (d i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => W_ne N (d i)
  have hcc := cc_pos.ne'
  have hexp : cc * cc ^ (E1.card - 1) * cc ^ (univ \ E2).card * cc ^ (E2.card - 1)
      = cc ^ (r - 1) * cc ^ E1.card := by
    rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  field_simp
  linear_combination (W N (N - 1)) * hexp

/-- The error term of the article, summed over the degrees: `∑_{b ≤ k ≤ N} k^(-(1+ω))`. -/
def hterm (N : ℕ) (ω : ℝ) (k : ℕ) : ℝ := if bN N ≤ k then (k : ℝ) ^ (-(1 + ω)) else 0

def tailSum (N : ℕ) (ω : ℝ) : ℝ := ∑ k ∈ range (N + 1), hterm N ω k

lemma hterm_nonneg (N : ℕ) (ω : ℝ) (k : ℕ) : 0 ≤ hterm N ω k := by
  unfold hterm
  split_ifs
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact le_rfl

lemma sum_hterm_le_tail {N : ℕ} {ω : ℝ} {s : Finset ℕ} (hs : s ⊆ range (N + 1)) :
    ∑ k ∈ s, hterm N ω k ≤ tailSum N ω :=
  sum_le_sum_of_subset_of_nonneg hs fun k _ _ => hterm_nonneg N ω k

/-- The data of one instance: the list `d`, two disjoint blocks of total degree `β`, and the two estimates used at
every degree. -/
structure Inst (N Δ r : ℕ) (d : Fin r → ℕ) (C ω : ℝ) where
  E1 : Finset (Fin r)
  E2 : Finset (Fin r)
  β : ℕ
  pos : ∀ i, 0 < d i
  le : ∀ i, d i ≤ Δ
  sum : ∑ i, d i = N - 1
  even : ∀ i, Even (N * d i)
  dis : Disjoint E1 E2
  ne1 : E1.Nonempty
  ne2 : E2.Nonempty
  s1 : sdeg d E1 = β
  s2 : sdeg d E2 = β
  b_le : bN N ≤ β
  β_pos : 1 ≤ β
  two_β : 2 * β ≤ N - 1
  regs_ne : ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) → (regs N s).Nonempty
  est : ∀ j a, bN N ≤ j → j ≤ N - 1 → 1 ≤ a → a ≤ Δ → Even (N * j) → Even (N * a) →
    avg (regs N j) (fun G => |Xv j a G - 1|) ≤ C * (j : ℝ) ^ (-(1 + ω))
  C_nonneg : 0 ≤ C
  small : ∀ j, bN N ≤ j → C * (j : ℝ) ^ (-(1 + ω)) ≤ 1 / 2

variable {Δ : ℕ} {d : Fin r → ℕ} {C ω : ℝ}

lemma even_sdeg (I : Inst N Δ r d C ω) (J : Finset (Fin r)) : Even (N * sdeg d J) := by
  unfold sdeg
  rw [mul_sum]
  exact Finset.even_sum _ fun i _ => I.even i

lemma even_sub_sdeg (I : Inst N Δ r d C ω) (J : Finset (Fin r)) : Even (N * (N - 1 - sdeg d J)) := by
  have h := even_sdeg I (univ : Finset (Fin r))
  rw [show sdeg d univ = N - 1 from I.sum] at h
  rw [Nat.mul_sub]
  by_cases hle : N * sdeg d J ≤ N * (N - 1)
  · exact (Nat.even_sub hle).2 (iff_of_true h (even_sdeg I J))
  · rw [Nat.sub_eq_zero_of_le (by omega)]; exact Even.zero

/-- **Lower bound** (Proposition 3.7). -/
theorem lower_bound (I : Inst N Δ r d C ω) {η₀ ηr : ℝ}
    (hf1 : avg (regs N I.β) (fun H => |fJ d I.E1 H - 1|) ≤ η₀)
    (hf2 : avg (regs N I.β) (fun H => |fJ d I.E2 H - 1|) ≤ η₀) (hη0 : η₀ ≤ 1 / 2)
    (hr : (1 - ηr) * Bf N (N - 1) I.β ≤ ((regs N I.β).card : ℝ)) (hηr : ηr ≤ 1) :
    (1 - ηr) * (1 - η₀) * mainTerm N d * (1 - 5 * η₀ - 10 * C * tailSum N ω) ≤ (numFact N d : ℝ) := by
  have h2β := I.two_β
  have hβ := I.β_pos
  have hβreg : (regs N I.β).Nonempty := by
    refine I.regs_ne I.β hβ (by omega) ?_
    rw [← I.s1]; exact even_sdeg I _
  have hf1' := hf1
  rw [← I.s1] at hf1'
  obtain ⟨hne, ⟨S0⟩⟩ := State.base (N := N) (d := d) (E := I.E1) (by rw [I.s1]; exact hβreg)
    (by rw [I.s1]; omega) hf1' hη0
  set n0 : ℝ := ((lists N d I.E1).card : ℝ) with hn0
  have hn0pos : 0 < n0 := by rw [hn0]; exact_mod_cast hne.card_pos
  set Cf : Finset (Fin r) → ℝ := fun J =>
    n0 * (psi N d J / psi N d I.E1) * Real.exp ((∑ i ∈ J, uu (d i) - ∑ i ∈ I.E1, uu (d i)) / N) with hCf
  have hCfpos : ∀ J, 0 < Cf J := fun J =>
    mul_pos (mul_pos hn0pos (div_pos (psi_pos _ _ _) (psi_pos _ _ _))) (Real.exp_pos _)
  set T1 : Finset (Fin r) → ℝ := fun J => ∑ k ∈ Ioc (N - 1 - sdeg d J) (N - 1), hterm N ω k with hT1
  set T2 : Finset (Fin r) → ℝ := fun J => ∑ k ∈ Icc 1 (sdeg d J), hterm N ω k with hT2
  -- the chain
  have hchain : ∀ S : Finset (Fin r), Disjoint S I.E1 → Disjoint S I.E2 →
      Nonempty (State N d (I.E1 ∪ S) (Cf (I.E1 ∪ S))
        (1 - 4 * η₀ - 5 * C * T1 (I.E1 ∪ S) - 4 * C * T2 (I.E1 ∪ S)) (C * T1 (I.E1 ∪ S))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      rw [union_empty]
      have hC0 : Cf I.E1 = n0 := by
        simp only [hCf, sub_self, zero_div, Real.exp_zero, mul_one, div_self (psi_pos N d I.E1).ne']
      have hT10 : 0 ≤ T1 I.E1 := sum_nonneg fun k _ => hterm_nonneg _ _ _
      have hT20 : 0 ≤ T2 I.E1 := sum_nonneg fun k _ => hterm_nonneg _ _ _
      have hCT1 := mul_nonneg I.C_nonneg hT10
      have hCT2 := mul_nonneg I.C_nonneg hT20
      exact ⟨{ S0 with
        Pi_ge := fun F hF => by rw [hC0]; exact S0.Pi_ge F hF
        mass_ge := le_trans (by linarith) S0.mass_ge
        err_le := S0.err_le.trans hCT1 }⟩
    | insert i S hiS ih =>
      intro h1 h2
      rw [disjoint_insert_left] at h1 h2
      obtain ⟨St⟩ := ih h1.2 h2.2
      set J := I.E1 ∪ S with hJ
      have hiJ : i ∉ J := by rw [hJ, mem_union, not_or]; exact ⟨h1.1, hiS⟩
      have hJ' : I.E1 ∪ insert i S = insert i J := by rw [hJ, union_insert]
      rw [hJ']
      have hs' : sdeg d (insert i J) = d i + sdeg d J := sum_insert hiJ
      -- the degrees at this step
      have hdisJ : Disjoint (insert i J) I.E2 := by
        rw [disjoint_insert_left, hJ, disjoint_union_left]
        exact ⟨h2.1, I.dis, h2.2⟩
      have hroom : sdeg d (insert i J) + I.β ≤ N - 1 := by
        rw [← I.s2, ← I.sum, sdeg, sdeg, ← sum_union hdisJ]
        exact sum_le_sum_of_subset (subset_univ _)
      have hlow : I.β ≤ sdeg d J := by
        rw [← I.s1]; exact sum_le_sum_of_subset (by rw [hJ]; exact subset_union_left)
      have hdi := I.pos i
      set j := N - 1 - sdeg d J with hjdef
      have hbj : bN N ≤ j := le_trans I.b_le (by omega)
      have hjN : j ≤ N - 1 := Nat.sub_le _ _
      have hdj : d i ≤ j := by omega
      have hjd : j - d i = N - 1 - sdeg d (insert i J) := by omega
      set j₂ := N - 1 - (j - d i) with hj₂
      have hj₂s : j₂ = sdeg d (insert i J) := by omega
      have hbj₂ : bN N ≤ j₂ := le_trans I.b_le (by omega)
      have hevj : Even (N * j) := even_sub_sdeg I J
      have hevj₂ : Even (N * j₂) := hj₂s ▸ even_sdeg I _
      have hX1 := I.est j (d i) hbj hjN hdi (I.le i) hevj (I.even i)
      have hX2 := I.est j₂ (d i) hbj₂ (Nat.sub_le _ _) hdi (I.le i) hevj₂ (I.even i)
      have hr1 : (regs N j).Nonempty := I.regs_ne j (by omega) (by omega) hevj
      have hr2 : (regs N (j - d i)).Nonempty :=
        I.regs_ne _ (by omega) (by omega) (hjd ▸ even_sub_sdeg I _)
      obtain ⟨S'⟩ := State.step St (hCfpos J).le i hiJ hjdef hdj hr1 hr2 hX1 (I.small j hbj) hX2
        (I.small j₂ hbj₂)
      -- the constants
      have hT1' : T1 J + (j : ℝ) ^ (-(1 + ω)) ≤ T1 (insert i J) := by
        have e : (j : ℝ) ^ (-(1 + ω)) = hterm N ω j := by rw [hterm, if_pos hbj]
        have hnm : j ∉ Ioc j (N - 1) := by simp
        rw [e]
        simp only [hT1, ← hjdef, ← hjd]
        rw [add_comm, ← sum_insert hnm]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hterm_nonneg _ _ _)
        intro k hk
        rcases mem_insert.1 hk with rfl | hk
        · exact mem_Ioc.2 ⟨by omega, hjN⟩
        · rw [mem_Ioc] at hk ⊢; omega
      have hT2' : T2 J + (j₂ : ℝ) ^ (-(1 + ω)) ≤ T2 (insert i J) := by
        have e : (j₂ : ℝ) ^ (-(1 + ω)) = hterm N ω j₂ := by rw [hterm, if_pos hbj₂]
        have hnm : j₂ ∉ Icc 1 (sdeg d J) := by rw [mem_Icc]; omega
        rw [e]
        simp only [hT2]
        rw [add_comm, ← sum_insert hnm]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hterm_nonneg _ _ _)
        intro k hk
        rcases mem_insert.1 hk with rfl | hk
        · rw [mem_Icc]; omega
        · rw [mem_Icc] at hk ⊢; omega
      have hC' : Cf J * (Bf N j (d i) * Real.exp (uu (d i) / N)) = Cf (insert i J) := by
        have hexp : Real.exp ((∑ i ∈ J, uu (d i) - ∑ i ∈ I.E1, uu (d i)) / N) * Real.exp (uu (d i) / N)
            = Real.exp ((∑ k ∈ insert i J, uu (d k) - ∑ i ∈ I.E1, uu (d i)) / N) := by
          rw [← Real.exp_add]; congr 1; rw [sum_insert hiJ]; ring
        simp only [hCf]
        rw [← hexp, ← psi_step (N := N) d J i hiJ, ← hjdef]
        ring
      have hmul1 := mul_le_mul_of_nonneg_left hT1' I.C_nonneg
      have hmul2 := mul_le_mul_of_nonneg_left hT2' I.C_nonneg
      rw [mul_add] at hmul1 hmul2
      exact ⟨{ S' with
        Pi_ge := fun F hF => by rw [← hC']; exact S'.Pi_ge F hF
        mass_ge := le_trans (by linarith) S'.mass_ge
        err_le := S'.err_le.trans hmul1 }⟩
  -- the end of the chain
  have hE1sub : I.E1 ⊆ univ \ I.E2 := fun i hi =>
    mem_sdiff.2 ⟨mem_univ _, fun h => disjoint_left.1 I.dis hi h⟩
  have hS := hchain ((univ \ I.E2) \ I.E1) sdiff_disjoint
    (disjoint_left.2 fun i hi => (mem_sdiff.1 (mem_sdiff.1 hi).1).2)
  rw [union_sdiff_of_subset hE1sub] at hS
  obtain ⟨St⟩ := hS
  have hJs : sdeg d (univ \ I.E2) + sdeg d I.E2 = N - 1 := by
    rw [← I.sum]; exact sum_sdiff (subset_univ _)
  have hdeg : N - 1 - sdeg d (univ \ I.E2) = sdeg d I.E2 := by omega
  have hfin := State.final St (hCfpos _).le hdeg (η := η₀) (by rw [I.s2]; exact hf2)
  have hT1le : T1 (univ \ I.E2) ≤ tailSum N ω := sum_hterm_le_tail fun k hk => by
    rw [mem_Ioc] at hk; rw [mem_range]; omega
  have hT2le : T2 (univ \ I.E2) ≤ tailSum N ω := sum_hterm_le_tail fun k hk => by
    rw [mem_Icc] at hk; rw [mem_range]; omega
  -- the first count
  have hn0low : (1 - ηr) * (1 - η₀) * (Bf N (N - 1) I.β * phiJ N d I.E1) ≤ n0 := by
    have hnb : (0 : ℝ) < (regs N I.β).card := by exact_mod_cast hβreg.card_pos
    have hm := (abs_le.1 ((abs_avg_sub_one_le hβreg (fJ d I.E1)).trans hf1)).1
    have hsum : n0 = ((regs N I.β).card : ℝ) * (phiJ N d I.E1 * avg (regs N I.β) (fJ d I.E1)) := by
      have h2 : n0 = ∑ H ∈ regs N I.β, (Tn d I.E1 H : ℝ) := by
        rw [hn0, card_lists_eq_sum_Tn, I.s1]; push_cast; rfl
      rw [h2, sum_congr rfl fun H _ => Tn_eq_mul_fJ d I.E1 H, ← mul_sum]
      unfold avg
      field_simp
    have hphi := phiJ_pos N d I.E1
    have hB := Bf_pos N (N - 1) I.β
    have hmge : 1 - η₀ ≤ avg (regs N I.β) (fJ d I.E1) := by linarith
    rw [hsum]
    calc (1 - ηr) * (1 - η₀) * (Bf N (N - 1) I.β * phiJ N d I.E1)
        = ((1 - ηr) * Bf N (N - 1) I.β) * (phiJ N d I.E1 * (1 - η₀)) := by ring
      _ ≤ ((regs N I.β).card : ℝ) * (phiJ N d I.E1 * avg (regs N I.β) (fJ d I.E1)) := by
          refine mul_le_mul hr (mul_le_mul_of_nonneg_left hmge hphi.le) ?_ hnb.le
          exact mul_nonneg hphi.le (by linarith)
  have htel := telescope_blocks (N := N) d I.E1 I.E2 I.dis I.ne1 I.ne2 (I.s2.trans I.s1.symm) I.sum
  rw [I.s1] at htel
  have hu : ∀ i, uu (d i) ≤ 0 := by
    intro i
    have h1 : (1 : ℝ) ≤ d i := by exact_mod_cast I.pos i
    unfold uu
    have : 1 / (12 * (d i : ℝ)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hmain : (1 - ηr) * (1 - η₀) * mainTerm N d ≤ Cf (univ \ I.E2) * phiJ N d I.E2 := by
    have hexp : Real.exp ((∑ i, uu (d i)) / N)
        ≤ Real.exp ((∑ i ∈ univ \ I.E2, uu (d i) - ∑ i ∈ I.E1, uu (d i)) / N) := by
      apply Real.exp_le_exp.2
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h := sum_sdiff (f := fun i => uu (d i)) (subset_univ I.E2)
      have h1 : ∑ i ∈ I.E1, uu (d i) ≤ 0 := sum_nonpos fun i _ => hu i
      have h2 : ∑ i ∈ I.E2, uu (d i) ≤ 0 := sum_nonpos fun i _ => hu i
      linarith
    have h0 : 0 ≤ (1 - ηr) * (1 - η₀) := mul_nonneg (by linarith) (by linarith)
    have hq : 0 ≤ psi N d (univ \ I.E2) / psi N d I.E1 * phiJ N d I.E2 :=
      mul_nonneg (div_nonneg (psi_pos _ _ _).le (psi_pos _ _ _).le) (phiJ_pos _ _ _).le
    unfold mainTerm
    rw [← htel]
    calc (1 - ηr) * (1 - η₀) * (Bf N (N - 1) I.β * phiJ N d I.E1 * (psi N d (univ \ I.E2) / psi N d I.E1)
            * phiJ N d I.E2 * Real.exp ((∑ i, uu (d i)) / N))
        = ((1 - ηr) * (1 - η₀) * (Bf N (N - 1) I.β * phiJ N d I.E1))
            * (psi N d (univ \ I.E2) / psi N d I.E1 * phiJ N d I.E2) * Real.exp ((∑ i, uu (d i)) / N) := by
          ring
      _ ≤ n0 * (psi N d (univ \ I.E2) / psi N d I.E1 * phiJ N d I.E2)
            * Real.exp ((∑ i ∈ univ \ I.E2, uu (d i) - ∑ i ∈ I.E1, uu (d i)) / N) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn0low hq) hexp (Real.exp_pos _).le
            (mul_nonneg hn0pos.le hq)
      _ = Cf (univ \ I.E2) * phiJ N d I.E2 := by simp only [hCf]; ring
  rcases le_or_gt (1 - 5 * η₀ - 10 * C * tailSum N ω) 0 with h | h
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos ?_ h) (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mainTerm_pos _ _).le
  · refine le_trans ?_ hfin
    refine mul_le_mul hmain ?_ h.le (mul_nonneg (hCfpos _).le (phiJ_pos _ _ _).le)
    have h1 := mul_le_mul_of_nonneg_left hT1le I.C_nonneg
    have h2 := mul_le_mul_of_nonneg_left hT2le I.C_nonneg
    linarith

end

end BoundedDegree
