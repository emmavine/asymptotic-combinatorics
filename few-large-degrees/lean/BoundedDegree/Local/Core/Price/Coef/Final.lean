module

public import BoundedDegree.Local.Core.Price.Coef.Main

@[expose] public section

/-!
# The bounds on the coefficients and `CoefCore`
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary BoundedDegree.Local.Polymers BoundedDegree.Local.Core.Price Filter
open scoped Real Classical Topology

noncomputable section

variable {N L Δ j a n : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}

def deg (g : Fin n × Fin 2 → Fin N) (w : Fin N) : ℕ :=
  ∑ k, ((if w = g (k, 0) then 1 else 0) + (if w = g (k, 1) then 1 else 0))

lemma deg_sum (g : Fin n × Fin 2 → Fin N) : ∑ w, deg g w = 2 * n := by
  unfold deg
  rw [sum_comm]
  simp [sum_add_distrib, mul_two, two_mul]

lemma deg_pos (g : Fin n × Fin 2 → Fin N) (w : Fin N) (h : w ∈ univ.image g) : 1 ≤ deg g w := by
  obtain ⟨⟨k, c⟩, -, rfl⟩ := mem_image.1 h
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k))
  fin_cases c
  · simp
  · simp

lemma image_le (g : Fin n × Fin 2 → Fin N) (u : Fin N) (hu : u ∈ univ.image g)
    (h : ∀ w ∈ univ.image g, w ≠ u → 2 ≤ deg g w) : (univ.image g).card ≤ n := by
  have h1 : ∑ w ∈ univ.image g, deg g w ≤ 2 * n :=
    (sum_le_sum_of_subset (subset_univ _)).trans_eq (deg_sum g)
  rw [← add_sum_erase _ _ hu] at h1
  have h2 := card_nsmul_le_sum ((univ.image g).erase u) (deg g) 2 fun w hw =>
    h w (mem_of_mem_erase hw) (ne_of_mem_erase hw)
  rw [card_erase_of_mem hu, smul_eq_mul] at h2
  have h3 := deg_pos g u hu
  have h4 : 0 < (univ.image g).card := card_pos.2 ⟨u, hu⟩
  have e : ∑ x ∈ (univ.image g).erase u, deg g x = ((univ.image g).erase u).sum (deg g) := rfl
  rw [e] at h1
  omega

lemma ex_one (τ : Fin n → TT L) (g : Fin n × Fin 2 → Fin N) (k : Fin n) (w : Fin N)
    (h : ta (τ k) = 1 ∧ tb (τ k) = 1) :
    ex (Sum.inl (itm τ g k)) w
      = (if w = g (k, 0) then 1 else 0) + (if w = g (k, 1) then 1 else 0) := by
  simp [ex, itm, h.1, h.2]

lemma all_one (τ : Fin n → TT L) (h : ∀ i, 1 ≤ tk (τ i)) (hq : ∑ i, tk (τ i) = n) (i : Fin n) :
    tk (τ i) = 1 := by
  by_contra hc
  have h1 : ∑ _i : Fin n, 1 < ∑ i, tk (τ i) :=
    sum_lt_sum (fun i _ => h i) ⟨i, mem_univ _, by have := h i; omega⟩
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hq] at h1
  exact lt_irrefl _ h1

lemma prod_erase_succAbove {M : Type*} [CommMonoid M] (i0 : Fin (n + 1)) (F : Fin (n + 1) → M) :
    ∏ i ∈ univ.erase i0, F i = ∏ k, F (i0.succAbove k) := by
  have : univ.erase i0 = univ.map i0.succAboveEmb := by
    rw [← compl_singleton, ← Fin.image_succAbove_univ, map_eq_image]
    rfl
  rw [this, prod_map]
  rfl

lemma sum_erase_succAbove {M : Type*} [AddCommMonoid M] (i0 : Fin (n + 1)) (F : Fin (n + 1) → M) :
    ∑ i ∈ univ.erase i0, F i = ∑ k, F (i0.succAbove k) := by
  have : univ.erase i0 = univ.map i0.succAboveEmb := by
    rw [← compl_singleton, ← Fin.image_succAbove_univ, map_eq_image]
    rfl
  rw [this, sum_map]
  rfl

variable (b : Base Δ G S j a) {x : ℝ} (x1 : |x| ≤ 1)
  (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2)

include b x1 hx in
lemma cf_zero {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d) (i : It N L) (h : bs G S j i = 0) :
    cf G S j (mV S j a x d) i = 0 := by
  have := cf_le b x1 hx hd i
  unfold bt at this
  rw [h, zero_mul, mul_zero] at this
  exact norm_le_zero_iff.1 this

include b x1 hx in
lemma good_of {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d) (τ : Fin n → TT L)
    (g : Fin n × Fin 2 → Fin N) (h : ¬Good G S j τ g) :
    ∏ i, cf G S j (mV S j a x d) (itm τ g i) = 0 := by
  unfold Good at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact prod_eq_zero (mem_univ i) (cf_zero b x1 hx hd _ hi)

include b x1 hx in
lemma norm_prod_cf {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d) (τ : Fin n → TT L)
    (g : Fin n × Fin 2 → Fin N) (hn : n ≤ L + 2) (h : ∀ i, 1 ≤ tk (τ i))
    {q : ℕ} (hq : ∑ i, tk (τ i) = q) :
    ∏ i, ‖cf G S j (mV S j a x d) (itm τ g i)‖
      ≤ Cc L Δ ^ (L + 2) * (lw G j (fun i => (τ i).1) g * (1 / (j : ℝ)) ^ (q - n)) := by
  have C1 := Cc_one L Δ
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => cf_le b x1 hx hd _).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  exact mul_le_mul (pow_le_pow_right₀ C1 hn) (prod_bt_le τ g h hq)
    (prod_nonneg fun _ _ => bt_nn _) (pow_nonneg (le_trans zero_le_one C1) _)

lemma ex_links_le (τ : Fin n → TT L) (g : Fin n × Fin 2 → Fin N) :
    ∑ i, ∑ w, ex (Sum.inl (itm τ g i)) w ≤ 2 * L * n := by
  refine (sum_le_sum fun i _ => ex_sum_le _).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-! ## Terms with one mark -/

include b x1 hx in
lemma mark_term {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d) (τ : Fin n → TT L)
    (g : Fin n × Fin 2 → Fin N) (i0 : Fin (n + 1)) (u : Fin N) (hn : n ≤ L + 1) (q : ℕ) :
    let f : Fin (n + 1) → Al N L := i0.insertNth (Sum.inr u) fun k => Sum.inl (itm τ g k)
    ‖if ∑ k, tk (τ k) = q then (∏ k, cf G S j (mV S j a x d) (itm τ g k))
        * cum (Cum.Mf (sys G S j a b x1 hx hd L).Mm f) univ else 0‖
      ≤ Cc L Δ ^ (L + 2) * cB (AQ L Δ) (L + 2)
        * ((if Cd j g (if q = n then n else n + 1) u then lw G j (fun i => (τ i).1) g else 0)
          * (1 / (j : ℝ)) ^ (q - n)) := by
  intro f
  have C0 : 0 ≤ Cc L Δ := le_trans zero_le_one (Cc_one L Δ)
  have B0 : 0 ≤ cB (AQ L Δ) (L + 2) :=
    le_trans zero_le_one (one_le_cB (le_trans zero_le_one (AQ_one L Δ)) _)
  have rhs : 0 ≤ Cc L Δ ^ (L + 2) * cB (AQ L Δ) (L + 2)
      * ((if Cd j g (if q = n then n else n + 1) u then lw G j (fun i => (τ i).1) g else 0)
        * (1 / (j : ℝ)) ^ (q - n)) := by
    refine mul_nonneg (mul_nonneg (pow_nonneg C0 _) B0) (mul_nonneg ?_ (by positivity))
    split_ifs
    exacts [lw_nonneg _ _ _ _, le_rfl, lw_nonneg _ _ _ _, le_rfl]
  by_cases hq : ∑ k, tk (τ k) = q
  swap
  · rw [if_neg hq, norm_zero]; exact rhs
  rw [if_pos hq]
  by_cases hg : Good G S j τ g
  swap
  · rw [good_of b x1 hx hd τ g hg, zero_mul, norm_zero]; exact rhs
  by_cases hk : cum (Cum.Mf (sys G S j a b x1 hx hd L).Mm f) univ = 0
  · rw [hk, mul_zero, norm_zero]; exact rhs
  have f0 : f i0 = Sum.inr u := Fin.insertNth_apply_same _ _ _
  have fs : ∀ k, f (i0.succAbove k) = Sum.inl (itm τ g k) :=
    fun k => Fin.insertNth_apply_succAbove _ _ _ _
  have tk1 : ∀ k, 1 ≤ tk (τ k) := fun k => (okk_tk (good_okk hg k)).1
  have dg : ∀ w, ∑ i, ex (f i) w = (if w = u then 1 else 0) + ∑ k, ex (Sum.inl (itm τ g k)) w := by
    intro w
    rw [Fin.sum_univ_succAbove _ i0, f0]
    simp only [fs]
    rfl
  have nd : ∀ w, ∑ i, ex (f i) w ≠ 1 := fun w => (sys G S j a b x1 hx hd L).cum_deg f hk w
  have hu : u ∈ univ.image g := by
    by_contra hc
    refine nd u ?_
    rw [dg, if_pos rfl, sum_eq_zero fun k _ => ?_, add_zero]
    refine ex_link_zero τ g k u (fun h => hc ?_) (fun h => hc ?_)
    exacts [mem_image.2 ⟨(k, 0), mem_univ _, h.symm⟩, mem_image.2 ⟨(k, 1), mem_univ _, h.symm⟩]
  have npos : 0 < n := by
    obtain ⟨p, -, -⟩ := mem_image.1 hu
    exact Fin.pos p.1
  have conn : ConnG g := by
    refine conn_of_cum b x1 hx hd f g i0.succAbove i0.succAbove_right_injective
      (fun i w h0 h1 => by rw [fs]; exact ex_link_zero τ g i w h0 h1) (fun k => ?_) hk
    rcases eq_or_ne k i0 with rfl | h
    · right
      intro w w' hw hw'
      rw [f0] at hw hw'
      have e : ∀ y, ex (Sum.inr u : Al N L) y ≠ 0 → y = u := by
        intro y hy
        by_contra h
        exact hy (by simp [ex, h])
      rw [e w hw, e w' hw']
    · exact Or.inl (Fin.exists_succAbove_eq h)
  have hC : Cd j g (if q = n then n else n + 1) u := by
    refine ⟨conn, ?_, hu⟩
    split_ifs with h
    swap
    · exact card_image_links g conn npos
    have one := all_one τ tk1 (hq.trans h)
    have dd : ∀ w, ∑ k, ex (Sum.inl (itm τ g k)) w = deg g w := fun w =>
      sum_congr rfl fun k _ => ex_one τ g k w ((okk_tk (good_okk hg k)).2 (one k))
    refine image_le g u hu fun w hw hwu => ?_
    have h1 := deg_pos g w hw
    have h2 := nd w
    rw [dg, if_neg hwu, zero_add, dd] at h2
    omega
  rw [if_pos hC, norm_mul, norm_prod]
  have e1 : ∑ i, ∑ w, ex (f i) w ≤ Qd L := by
    rw [Fin.sum_univ_succAbove _ i0, f0]
    simp only [fs]
    have h1 : ∑ w, ex (Sum.inr u : Al N L) w = 1 := by simp [ex]
    have h2 := ex_links_le τ g
    have h3 : 2 * L * n ≤ 2 * L * (L + 1) := Nat.mul_le_mul_left _ hn
    have h4 : 1 + 2 * L * (L + 1) ≤ Qd L := by
      unfold Qd
      nlinarith
    omega
  refine (mul_le_mul (norm_prod_cf b x1 hx hd τ g (by omega) tk1 hq)
    (norm_cum_f b x1 hx hd f (by omega) e1) (norm_nonneg _) ?_).trans_eq (by ring)
  exact mul_nonneg (pow_nonneg C0 _) (mul_nonneg (lw_nonneg _ _ _ _) (by positivity))

/-! ## Differences of free terms -/

include b x1 hx in
lemma free_term {l : Fin N → ℕ} (hl : Adm S a l) (τ : Fin n → TT L)
    (g : Fin n × Fin 2 → Fin N) (hn : n ≤ L + 1) (q : ℕ) (q0 : 0 < q) :
    let f : Fin n → Al N L := fun k => Sum.inl (itm τ g k)
    ‖(if ∑ k, tk (τ k) = q then
          (∏ k, cf G S j (mV S j a x (dB G S j a l)) (itm τ g k))
            * cum (Cum.Mf (sys G S j a b x1 hx (fB hl) L).Mm f) univ else 0)
        - (if ∑ k, tk (τ k) = q then
          (∏ k, cf G S j (mV S j a x (d0 S j a)) (itm τ g k))
            * cum (Cum.Mf (sys G S j a b x1 hx f0 L).Mm f) univ else 0)‖
      ≤ K0 L Δ * ((∑ w, dlt G S a j l w
          * (if Cd j g (if q = n then n else n + 1) w then lw G j (fun i => (τ i).1) g else 0))
        * (1 / (j : ℝ)) ^ (q - n)) := by
  intro f
  have C1 := Cc_one L Δ
  have C0 : 0 ≤ Cc L Δ := le_trans zero_le_one C1
  have A0' : 0 ≤ AQ L Δ := le_trans zero_le_one (AQ_one L Δ)
  have dn : ∀ w, 0 ≤ dlt G S a j l w := fun w => dlt_nn (G := G) (j := j) hl w
  have rhs : 0 ≤ K0 L Δ * ((∑ w, dlt G S a j l w
      * (if Cd j g (if q = n then n else n + 1) w then lw G j (fun i => (τ i).1) g else 0))
        * (1 / (j : ℝ)) ^ (q - n)) := by
    refine mul_nonneg (K0_nn L Δ) (mul_nonneg (sum_nonneg fun w _ => mul_nonneg (dn w) ?_)
      (by positivity))
    split_ifs
    exacts [lw_nonneg _ _ _ _, le_rfl, lw_nonneg _ _ _ _, le_rfl]
  by_cases hq : ∑ k, tk (τ k) = q
  swap
  · rw [if_neg hq, if_neg hq, sub_zero, norm_zero]; exact rhs
  rw [if_pos hq, if_pos hq]
  by_cases hg : Good G S j τ g
  swap
  · rw [good_of b x1 hx (fB hl) τ g hg, good_of b x1 hx f0 τ g hg, zero_mul, zero_mul, sub_zero,
      norm_zero]
    exact rhs
  -- the cumulants vanish together
  have same : cum (Cum.Mf (sys G S j a b x1 hx (fB hl) L).Mm f) univ ≠ 0
      ∨ cum (Cum.Mf (sys G S j a b x1 hx f0 L).Mm f) univ ≠ 0 →
        Cd j g (if q = n then n else n + 1) = fun w => w ∈ univ.image g := by
    intro hk
    have tk1 : ∀ k, 1 ≤ tk (τ k) := fun k => (okk_tk (good_okk hg k)).1
    have key : ∀ (d : Fin N → ℝ → ℂ) (hd : Fam G S j a d),
        cum (Cum.Mf (sys G S j a b x1 hx hd L).Mm f) univ ≠ 0 →
          ConnG g ∧ (univ.image g).card ≤ (if q = n then n else n + 1) := by
      intro d hd hk
      have npos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · exact absurd (cum_empty _) hk
        · exact h
      have conn : ConnG g := conn_of_cum b x1 hx hd f g id Function.injective_id
        (fun i w h0 h1 => ex_link_zero τ g i w h0 h1) (fun k => Or.inl ⟨k, rfl⟩) hk
      refine ⟨conn, ?_⟩
      split_ifs with h
      swap
      · exact card_image_links g conn npos
      have one := all_one τ tk1 (hq.trans h)
      have dd : ∀ w, ∑ k, ex (f k) w = deg g w := fun w =>
        sum_congr rfl fun k _ => ex_one τ g k w ((okk_tk (good_okk hg k)).2 (one k))
      refine image_le g (g (⟨0, npos⟩, 0)) (mem_image_of_mem _ (mem_univ _)) fun w hw _ => ?_
      have h1 := deg_pos g w hw
      have h2 : ∑ i, ex (f i) w ≠ 1 := (sys G S j a b x1 hx hd L).cum_deg f hk w
      rw [dd] at h2
      omega
    have h : ConnG g ∧ (univ.image g).card ≤ (if q = n then n else n + 1) := by
      rcases hk with h | h
      exacts [key _ (fB hl) h, key _ f0 h]
    funext w
    exact propext ⟨fun hc => hc.2.2, fun hw => ⟨h.1, h.2, hw⟩⟩
  by_cases hz : cum (Cum.Mf (sys G S j a b x1 hx (fB hl) L).Mm f) univ = 0
      ∧ cum (Cum.Mf (sys G S j a b x1 hx f0 L).Mm f) univ = 0
  · rw [hz.1, hz.2, mul_zero, mul_zero, sub_zero, norm_zero]; exact rhs
  rw [not_and_or] at hz
  rw [same hz]
  dsimp only
  have tk1 : ∀ k, 1 ≤ tk (τ k) := fun k => (okk_tk (good_okk hg k)).1
  set Sd : ℝ := ∑ w ∈ univ.image g, dlt G S a j l w with hSd
  have Sd0 : 0 ≤ Sd := sum_nonneg fun w _ => dn w
  set W : ℝ := lw G j (fun i => (τ i).1) g * (1 / (j : ℝ)) ^ (q - n) with hW
  have W0 : 0 ≤ W := mul_nonneg (lw_nonneg _ _ _ _) (by positivity)
  have eR : (∑ w, dlt G S a j l w
      * (if w ∈ univ.image g then lw G j (fun i => (τ i).1) g else 0)) * (1 / (j : ℝ)) ^ (q - n)
        = Sd * W := by
    simp only [mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter, ← sum_mul, ← hSd, hW, mul_assoc]
  refine le_of_le_of_eq (b := K0 L Δ * (Sd * W)) ?_ (by rw [← eR]; congr 3; funext w; split_ifs <;> rfl)
  set PB := ∏ k, cf G S j (mV S j a x (dB G S j a l)) (itm τ g k) with hPB
  set P0 := ∏ k, cf G S j (mV S j a x (d0 S j a)) (itm τ g k) with hP0
  set KB := cum (Cum.Mf (sys G S j a b x1 hx (fB hl) L).Mm f) univ with hKB
  set KK := cum (Cum.Mf (sys G S j a b x1 hx f0 L).Mm f) univ with hKK
  have e1 : ∑ i, ∑ w, ex (f i) w ≤ Qd L := by
    have h2 := ex_links_le τ g
    have h3 : 2 * L * n ≤ 2 * L * (L + 1) := Nat.mul_le_mul_left _ hn
    have h4 : 2 * L * (L + 1) ≤ Qd L := by
      unfold Qd
      nlinarith
    exact h2.trans (h3.trans h4)
  have nKB : ‖KB‖ ≤ cB (AQ L Δ) (L + 2) := norm_cum_f b x1 hx (fB hl) f (by omega) e1
  -- the weights
  have nP0 : ‖P0‖ ≤ Cc L Δ ^ (L + 2) * W := by
    rw [hP0, norm_prod]
    exact norm_prod_cf b x1 hx f0 τ g (by omega) tk1 hq
  have dP : ‖PB - P0‖ ≤ (Cc L Δ ^ (L + 2) * W) * (2 * (L + 2) * Sd) := by
    have h := norm_prod_sub_le univ
      (fun k => cf G S j (mV S j a x (dB G S j a l)) (itm τ g k))
      (fun k => cf G S j (mV S j a x (d0 S j a)) (itm τ g k))
      (fun k => Cc L Δ * bt G S j (itm τ g k))
      (fun k => dlt G S a j l (g (k, 0)) + dlt G S a j l (g (k, 1)))
      (fun k _ => cf_le b x1 hx (fB hl) _) (fun k _ => cf_le b x1 hx f0 _)
      (fun k _ => add_nonneg (dn _) (dn _)) (fun k _ => cf_diff b x1 hx hl _)
    refine h.trans (mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => add_nonneg (dn _) (dn _))
      (mul_nonneg (pow_nonneg C0 _) W0))
    · rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      exact mul_le_mul (pow_le_pow_right₀ C1 (by omega)) (prod_bt_le τ g tk1 hq)
        (prod_nonneg fun _ _ => bt_nn _) (pow_nonneg C0 _)
    · have h1 : ∀ k c, dlt G S a j l (g (k, c)) ≤ Sd := fun k c =>
        single_le_sum (fun w _ => dn w) (mem_image_of_mem g (mem_univ (k, c)))
      refine (sum_le_sum fun k _ => add_le_add (h1 k 0) (h1 k 1)).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← two_mul]
      have : (n : ℝ) ≤ L + 2 := by exact_mod_cast (show n ≤ L + 2 by omega)
      have := mul_le_mul_of_nonneg_right this (mul_nonneg zero_le_two Sd0)
      linarith only [this]
  -- the cumulants
  have dK : ‖KB - KK‖ ≤ CD L Δ * (AQ L Δ * D2 L Δ * Sd) := by
    have hD : 0 ≤ AQ L Δ * D2 L Δ * Sd := mul_nonneg (mul_nonneg A0' (D2_nn L Δ)) Sd0
    have md : ∀ B : Finset (Fin n), ‖Cum.Mf (sys G S j a b x1 hx (fB hl) L).Mm f B
        - Cum.Mf (sys G S j a b x1 hx f0 L).Mm f B‖ ≤ AQ L Δ * D2 L Δ * Sd := by
      intro B
      rw [Mf_eq b x1 hx (fB hl), Mf_eq b x1 hx f0]
      set qw : Fin N → ℕ := fun w => ∑ i ∈ B, ex (f i) w with hqw
      have qQ : ∀ w, qw w ≤ Qd L := by
        intro w
        refine le_trans ?_ e1
        refine le_trans ?_ (sum_le_sum_of_subset (subset_univ B))
        exact sum_le_sum fun i _ => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
      have h := norm_prod_sub_le univ
        (fun w => (sys G S j a b x1 hx (fB hl) L).mu w (qw w))
        (fun w => (sys G S j a b x1 hx f0 L).mu w (qw w))
        (fun w => Ab Δ ^ qw w) (fun w => if qw w = 0 then 0 else D2 L Δ * dlt G S a j l w)
        (fun w _ => norm_mu b x1 hx (fB hl) _ _) (fun w _ => norm_mu b x1 hx f0 _ _)
        (fun w _ => by
          split_ifs
          exacts [le_rfl, mul_nonneg (D2_nn L Δ) (dn w)])
        (fun w _ => by
          split_ifs with h0
          · rw [h0, Sys.mu_zero, Sys.mu_zero, sub_self, norm_zero, mul_zero]
          · refine (mu_diff b x1 hx hl w _ (qQ w)).trans ?_
            exact le_mul_of_one_le_left (mul_nonneg (D2_nn L Δ) (dn w)) (one_le_pow₀ (Ab_one Δ)))
      refine h.trans ?_
      rw [mul_assoc]
      refine mul_le_mul (prod_Ab b x1 hx f0 f B e1) ?_ (sum_nonneg fun w _ => ?_) A0'
      swap
      · split_ifs
        exacts [le_rfl, mul_nonneg (D2_nn L Δ) (dn w)]
      rw [hSd, mul_sum]
      refine le_trans (sum_le_sum fun w _ => ?_)
        (le_of_eq (show ∑ w, (if w ∈ univ.image g then D2 L Δ * dlt G S a j l w else 0)
          = ∑ w ∈ univ.image g, D2 L Δ * dlt G S a j l w by rw [sum_ite_mem, univ_inter]))
      split_ifs with h0 h1 h1
      · exact mul_nonneg (D2_nn L Δ) (dn w)
      · exact le_rfl
      · exact le_rfl
      · refine absurd ?_ h1
        obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h0
        rcases ex_link_ne τ g i w hi with h | h
        exacts [mem_image.2 ⟨(i, 0), mem_univ _, h.symm⟩, mem_image.2 ⟨(i, 1), mem_univ _, h.symm⟩]
    have h := norm_cum_sub_le (Cum.Mf (sys G S j a b x1 hx (fB hl) L).Mm f)
      (Cum.Mf (sys G S j a b x1 hx f0 L).Mm f) A0' hD n univ (by simp)
      (fun B _ => norm_Mf b x1 hx (fB hl) f B e1) (fun B _ => norm_Mf b x1 hx f0 f B e1)
      (fun B _ => md B)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hD)
    unfold CD
    exact single_le_sum (f := fun m => cD (AQ L Δ) m) (fun _ _ => cD_nonneg A0' _)
      (mem_range.2 (by omega))
  have split : PB * KB - P0 * KK = (PB - P0) * KB + P0 * (KB - KK) := by ring
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have B0 : 0 ≤ cB (AQ L Δ) (L + 2) := le_trans zero_le_one (one_le_cB A0' _)
  refine (add_le_add (mul_le_mul dP nKB (norm_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg C0 _) W0) (mul_nonneg (by positivity) Sd0)))
    (mul_le_mul nP0 dK (norm_nonneg _) (mul_nonneg (pow_nonneg C0 _) W0))).trans_eq ?_
  unfold K0
  ring

end

end BoundedDegree.Local.Core.Coef
