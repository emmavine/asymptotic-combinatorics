module

public import DenseHost.Inclusion.Count
public import DenseHost.Inclusion.Rooted

@[expose] public section

/-!
# The defects of the switching identity (Lemmas 8.2, 8.4, 8.5)

The weight is `ρ A = exp (s V(H))`, `H = A` or `G \ A`, `V = ∑ c_F T_F`.
-/

namespace DenseHost.Motifs

open Finset Matrix OneFactorizations OneFactorizations.Sequential DenseHost.Switch
open scoped Classical

noncomputable section

variable {N n g j k L : ℕ}

/-- The factor studied: `A`, or its complement in the host. -/
def hm (G : SimpleGraph (Fin N)) (f : Bool) (A : SimpleGraph (Fin N)) : SimpleGraph (Fin N) := if f then G \ A else A

/-- The signed sum of the normalised counts. -/
def Vs (cf : Motif L → ℝ) (j : ℕ) (H : SimpleGraph (Fin N)) : ℝ := ∑ F : Motif L, cf F * Tm F.1.2 j H

/-- The weight. -/
def rho (G : SimpleGraph (Fin N)) (f : Bool) (cf : Motif L → ℝ) (j : ℕ) (s : ℝ) (A : SimpleGraph (Fin N)) : ℝ :=
  Real.exp (s * Vs cf j (hm G f A))

lemma rho_pos (G : SimpleGraph (Fin N)) (f : Bool) (cf : Motif L → ℝ) (j : ℕ) (s : ℝ) (A : SimpleGraph (Fin N)) :
    0 < rho G f cf j s A := Real.exp_pos _

/-- The constant of the variations. -/
def C1 (L n : ℕ) : ℝ := Fintype.card (Motif L) * (2 * Ce L n ^ 2 * 2 ^ L)

lemma C1_nonneg (L n : ℕ) : 0 ≤ C1 L n := by
  unfold C1; have := Ce_nonneg L n; positivity

lemma Ce_mono {v L : ℕ} (h : v ≤ L) (n : ℕ) : Ce v n ≤ Ce L n := by
  have h' : (v : ℝ) ≤ L := by exact_mod_cast h
  unfold Ce; gcongr

lemma Ce_one_le (v n : ℕ) : 1 ≤ Ce v n := by
  have h1 : 0 ≤ ((n : ℝ) + 2) ^ 2 * (v : ℝ) ^ 4 := by positivity
  have h2 : 0 ≤ ((n : ℝ) + 2) * (v : ℝ) ^ 2 := by positivity
  unfold Ce; linarith

lemma motif_le (F : Motif L) : F.1.1.val ≤ L := Nat.lt_succ_iff.1 F.1.1.isLt
lemma motif_three (F : Motif L) : 3 ≤ F.1.1.val := three_le F.2.2.1
lemma motif_edges (F : Motif L) : F.1.1.val ≤ F.1.2.edgeFinset.card := v_le_edges F.2.1 F.2.2.1
lemma motif_edges_le (F : Motif L) : F.1.2.edgeFinset.card ≤ L := by
  refine le_trans (le_of_eq ?_) F.2.2.2
  congr 1

/-! ## The cycle -/

lemma card_cycG_nbrs (c : Fin (n + 2) → Fin N) (v : Fin N) : (univ.filter ((cycG c).Adj v)).card ≤ n + 2 := by
  have : univ.filter ((cycG c).Adj v) ⊆ univ.image (fun i => if c i = v then c (i + 1) else c i) := by
    intro w hw
    obtain ⟨hne, i, hi⟩ := (cycG_adj_iff c _ _).1 (mem_filter.1 hw).2
    refine mem_image.2 ⟨i, mem_univ _, ?_⟩
    rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, h2]
    · rw [if_neg (fun h => hne (h.symm.trans h1)), h1]
  refine (card_le_card this).trans (card_image_le.trans ?_)
  simp

/-- What a cycle of the host must satisfy. -/
structure Good (G : SimpleGraph (Fin N)) (c : Fin (n + 2) → Fin N) : Prop where
  inj : Function.Injective (es c)
  adj : ∀ i, G.Adj (c i) (c (i + 1))

lemma Good.ne {G : SimpleGraph (Fin N)} {c : Fin (n + 2) → Fin N} (h : Good G c) (i : Fin (n + 2)) : c i ≠ c (i + 1) :=
  (h.adj i).ne

lemma cycG_le {G : SimpleGraph (Fin N)} {c : Fin (n + 2) → Fin N} (h : Good G c) : cycG c ≤ G := by
  intro u v huv
  obtain ⟨-, i, hi⟩ := (cycG_adj_iff c _ _).1 huv
  rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact h.adj i
  · rw [← h1, ← h2]; exact (h.adj i).symm

lemma hm_toggle {G A : SimpleGraph (Fin N)} {f : Bool} {c : Fin (n + 2) → Fin N} (h : Good G c) :
    hm G f (toggle A c) = toggle (hm G f A) c := by
  cases f
  · rfl
  · ext u v
    have h1 : (cycG c).Adj u v → G.Adj u v := fun h' => cycG_le h h'
    simp only [hm, if_true, SimpleGraph.sdiff_adj, toggle_adj]
    tauto

/-- The hypotheses on a factor. -/
structure Ctx (G : SimpleGraph (Fin N)) (g j k : ℕ) (f : Bool) : Prop where
  regular : IsRegular G g
  kj : if f then k = g - j else k = j
  le : 2 * k ≤ g
  jlt : j < g

lemma Ctx.reg {G A : SimpleGraph (Fin N)} {f : Bool} (h : Ctx G g j k f) (hA : A ∈ factors G k) :
    IsRegular (hm G f A) j := by
  have hk := h.kj
  have hj := h.jlt
  cases f
  · simp only [Bool.false_eq_true, if_false] at hk
    subst hk
    exact isRegular_iff.2 (mem_factors.1 hA).1
  · simp only [if_true] at hk
    have e : g - k = j := by omega
    rw [← e]
    exact regular_sdiff h.regular hA

lemma deg_sup {H : SimpleGraph (Fin N)} (hH : IsRegular H j) (c : Fin (n + 2) → Fin N) (hj : n + 2 ≤ j) (u : Fin N) :
    (univ.filter ((H ⊔ cycG c).Adj u)).card ≤ 2 * j := by
  have e : univ.filter ((H ⊔ cycG c).Adj u) = univ.filter (H.Adj u) ∪ univ.filter ((cycG c).Adj u) := by
    ext w; simp
  rw [e]
  refine (card_union_le _ _).trans ?_
  have h1 := card_cycG_nbrs c u
  have h2 := hH u
  omega

lemma pow_div_le {a e v r : ℕ} {x : ℝ} (hx : 1 ≤ x) (h : a + r ≤ e) : x ^ a / x ^ e ≤ (x ^ r)⁻¹ := by
  have hx0 : 0 < x := by linarith
  rw [div_le_iff₀ (pow_pos hx0 e), inv_mul_eq_div, le_div_iff₀ (pow_pos hx0 r), ← pow_add]
  exact pow_le_pow_right₀ hx h

/-- **The variation of `V` is `O(j^-2)`.** -/
theorem Vs_crude {H : SimpleGraph (Fin N)} (hH : IsRegular H j) {c : Fin (n + 2) → Fin N} (hinj : Function.Injective (es c))
    (hne : ∀ i, c i ≠ c (i + 1)) (hj : n + 2 ≤ j) {cf : Motif L → ℝ} (hcf : ∀ F, |cf F| ≤ 1) :
    |Vs cf j (toggle H c) - Vs cf j H| ≤ C1 L n * ((j : ℝ) ^ 2)⁻¹ := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  unfold Vs C1
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have key : ∀ F ∈ (univ : Finset (Motif L)), |cf F * Tm F.1.2 j (toggle H c) - cf F * Tm F.1.2 j H| ≤
      2 * Ce L n ^ 2 * 2 ^ L * ((j : ℝ) ^ 2)⁻¹ := by
    intro F _
    set v := F.1.1.val with hv
    set h := F.1.2.edgeFinset.card with hh
    have hvh : v ≤ h := motif_edges F
    have hv3 : 3 ≤ v := motif_three F
    have hvL : v ≤ L := motif_le F
    have h1 := abs_inj_toggle_crude F.2.1 hv3 hinj hne (Δ := 2 * j) (by omega) (deg_sup hH c hj)
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hcf F)).trans ?_
    unfold Tm
    rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) ^ h by positivity)]
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    push_cast
    rw [mul_pow, ← mul_assoc, mul_div_assoc]
    have h2 : (j : ℝ) ^ (v - 2) / (j : ℝ) ^ h ≤ ((j : ℝ) ^ 2)⁻¹ := pow_div_le (v := 0) hj1 (by omega)
    refine mul_le_mul ?_ h2 (by positivity) (by have := Ce_nonneg L n; positivity)
    have h3 : Ce v n ^ 2 ≤ Ce L n ^ 2 := pow_le_pow_left₀ (Ce_nonneg _ _) (Ce_mono hvL n) 2
    have h4 : (2 : ℝ) ^ (v - 2) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4 (by positivity)
      (by have := Ce_nonneg L n; positivity)
  refine (sum_le_sum key).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The motifs with as many edges as vertices. -/
def uni (L : ℕ) : Finset (Motif L) := univ.filter fun F => F.1.2.edgeFinset.card = F.1.1.val

/-- **The variation of `V` up to `O(j^-3)`**: only the unicyclic motifs matter. -/
theorem Vs_fine {H : SimpleGraph (Fin N)} (hH : IsRegular H j) {c : Fin (n + 2) → Fin N} (hinj : Function.Injective (es c))
    (hne : ∀ i, c i ≠ c (i + 1)) (hj : n + 2 ≤ j) {cf : Motif L → ℝ} (hcf : ∀ F, |cf F| ≤ 1) :
    |Vs cf j (toggle H c) - Vs cf j H| ≤
      C1 L n * ((j : ℝ) ^ 3)⁻¹ + ∑ F ∈ uni L, ((j : ℝ) ^ F.1.1.val)⁻¹ * |mainVar F.1.2 H c| := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  unfold Vs C1 uni
  rw [← sum_sub_distrib, sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have key : ∀ F ∈ (univ : Finset (Motif L)), |cf F * Tm F.1.2 j (toggle H c) - cf F * Tm F.1.2 j H| ≤
      2 * Ce L n ^ 2 * 2 ^ L * ((j : ℝ) ^ 3)⁻¹ +
        (if F.1.2.edgeFinset.card = F.1.1.val then ((j : ℝ) ^ F.1.1.val)⁻¹ * |mainVar F.1.2 H c| else 0) := by
    intro F _
    set v := F.1.1.val with hv
    set h := F.1.2.edgeFinset.card with hh
    have hvh : v ≤ h := motif_edges F
    have hv3 : 3 ≤ v := motif_three F
    have hvL : v ≤ L := motif_le F
    have hC := Ce_nonneg L n
    have h3 : Ce v n ^ 2 ≤ Ce L n ^ 2 := pow_le_pow_left₀ (Ce_nonneg _ _) (Ce_mono hvL n) 2
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hcf F)).trans ?_
    unfold Tm
    rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) ^ h by positivity)]
    split_ifs with he
    · have h1 := abs_inj_toggle_sub F.2.1 hv3 hinj hne (Δ := 2 * j) (by omega) (deg_sup hH c hj)
      have h2 : |inj F.1.2 (toggle H c) - inj F.1.2 H| ≤ |mainVar F.1.2 H c| + Ce L n ^ 2 * 2 ^ L * (j : ℝ) ^ (v - 3) := by
        have h4 := abs_add_le (inj F.1.2 (toggle H c) - inj F.1.2 H - mainVar F.1.2 H c) (mainVar F.1.2 H c)
        rw [sub_add_cancel] at h4
        have h5 : Ce v n ^ 2 * ((2 * j : ℕ) : ℝ) ^ (v - 3) ≤ Ce L n ^ 2 * 2 ^ L * (j : ℝ) ^ (v - 3) := by
          push_cast
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h3 (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            (by positivity)) (by positivity)
        linarith
      rw [he]
      refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
      rw [add_div, add_comm]
      refine add_le_add ?_ (le_of_eq (by rw [div_eq_inv_mul]))
      rw [mul_div_assoc]
      have h6 : (j : ℝ) ^ (v - 3) / (j : ℝ) ^ v ≤ ((j : ℝ) ^ 3)⁻¹ := pow_div_le (v := 0) hj1 (by omega)
      refine mul_le_mul ?_ h6 (by positivity) (by positivity)
      have : 0 ≤ Ce L n ^ 2 * 2 ^ L := by positivity
      linarith
    · rw [add_zero]
      have h1 := abs_inj_toggle_crude F.2.1 hv3 hinj hne (Δ := 2 * j) (by omega) (deg_sup hH c hj)
      refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
      push_cast
      rw [mul_pow, ← mul_assoc, mul_div_assoc]
      have h2 : (j : ℝ) ^ (v - 2) / (j : ℝ) ^ h ≤ ((j : ℝ) ^ 3)⁻¹ := pow_div_le (v := 0) hj1 (by omega)
      refine mul_le_mul ?_ h2 (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by positivity)
  refine (sum_le_sum key).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring

/-! ## The signs of the steps -/

lemma sum_alt (hn : Even n) : ∑ i : Fin (n + 2), (if Odd i.val then (1 : ℝ) else -1) = 0 := by
  obtain ⟨t, ht⟩ := hn
  have e : ∀ m, ∑ i ∈ range (2 * m), (if Odd i then (1 : ℝ) else -1) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        if_neg (by rw [Nat.not_odd_iff_even]; exact even_two_mul m), if_pos (odd_two_mul_add_one m)]
      ring
  rw [Fin.sum_univ_eq_sum_range (fun i => if Odd i then (1 : ℝ) else -1), show n + 2 = 2 * (t + 1) by omega]
  exact e _

lemma sum_eps (hn : Even n) {G A : SimpleGraph (Fin N)} {f : Bool} {c : Fin (n + 2) → Fin N} (h : Good G c)
    (halt : AltB true A c) : ∑ i, eps (hm G f A) c i = 0 := by
  have h0 := sum_alt (n := n) hn
  have h1 : ∀ i : Fin (n + 2), A.Adj (c i) (c (i + 1)) ↔ Odd i.val := fun i => by
    rw [halt i]; simp
  cases f
  · have e : ∀ i, eps (hm G false A) c i = -(if Odd i.val then (1 : ℝ) else -1) := by
      intro i
      unfold eps hm
      simp only [Bool.false_eq_true, if_false, h1 i]
      split_ifs <;> ring
    simp only [e, sum_neg_distrib, h0, neg_zero]
  · have e : ∀ i, eps (hm G true A) c i = (if Odd i.val then (1 : ℝ) else -1) := by
      intro i
      unfold eps hm
      simp only [if_true, SimpleGraph.sdiff_adj, h1 i, h.adj i, true_and]
      split_ifs <;> rfl
    simp only [e, h0]

/-- The deviation of the rooted counts from their mean. -/
def Dm {v : ℕ} (M : SimpleGraph (Fin v)) (H : SimpleGraph (Fin N)) (p : ℝ) (u w : Fin N) : ℝ :=
  if u = w then 0 else ∑ d ∈ darts M, |((rt M d.1 d.2 H u w).card : ℝ) - (N : ℝ) ^ (v - 2) * p ^ (v - 1)|

lemma Dm_nonneg {v : ℕ} (M : SimpleGraph (Fin v)) (H : SimpleGraph (Fin N)) (p : ℝ) (u w : Fin N) : 0 ≤ Dm M H p u w := by
  unfold Dm; split_ifs
  · exact le_rfl
  · exact sum_nonneg fun _ _ => abs_nonneg _

/-- The main term with the constants removed. -/
lemma mainVar_le_Dm {v : ℕ} (M : SimpleGraph (Fin v)) (H : SimpleGraph (Fin N)) (p : ℝ) {c : Fin (n + 2) → Fin N}
    (hne : ∀ i, c i ≠ c (i + 1)) (heps : ∑ i, eps H c i = 0) :
    |mainVar M H c| ≤ ∑ i, Dm M H p (c i) (c (i + 1)) := by
  set K : ℝ := (N : ℝ) ^ (v - 2) * p ^ (v - 1) with hK
  have e : mainVar M H c = ∑ i, eps H c i * ∑ d ∈ darts M, (((rt M d.1 d.2 H (c i) (c (i + 1))).card : ℝ) - K) := by
    have e1 : ∑ i, eps H c i * (((darts M).card : ℝ) * K) = 0 := by rw [← sum_mul, heps, zero_mul]
    unfold mainVar
    rw [← sub_zero (∑ i, eps H c i * _), ← e1, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_eps, one_mul]
  unfold Dm
  rw [if_neg (hne i), ← hK]
  exact abs_sum_le_sum_abs _ _

/-! ## Walks -/

lemma Valid.good {G A : SimpleGraph (Fin N)} {E : Finset (Sym2 (Fin N))} {x y : Fin N} {z : Fin n → Fin N} {b : Bool}
    (h : Valid b G A E x y z) : Good G (cyc x z y) := ⟨h.2.2.1, h.1⟩

/-- The steps of the alternating walks. -/
def Xw (G A : SimpleGraph (Fin N)) (i : ℕ) : Matrix (Fin N) (Fin N) ℝ := if Even i then adj (G \ A) else adj A

lemma dprod_eq (l k : ℕ) : ∀ m i, dprod l k i m = ∏ r ∈ range m, (if Even (i + r) then (l : ℝ) else k) := by
  intro m
  induction m with
  | zero => intro i; simp [dprod]
  | succ m ih =>
    intro i
    rw [dprod, ih, prod_range_succ', add_zero, mul_comm]
    congr 1
    refine prod_congr rfl fun r _ => ?_
    rw [show i + 1 + r = i + (r + 1) by omega]

lemma walk_weight_nonneg (G A : SimpleGraph (Fin N)) (x y : Fin N) (z : Fin n → Fin N) : 0 ≤ pe (Xw G A) n 0 x z y := by
  unfold Xw
  rw [pe_indicator]; split_ifs <;> norm_num

lemma valid_le_walk {G A : SimpleGraph (Fin N)} {E : Finset (Sym2 (Fin N))} {x y : Fin N} {z : Fin n → Fin N}
    (h : Valid true G A E x y z) : pe (Xw G A) n 0 x z y = 1 := by
  unfold Xw
  rw [pe_indicator, if_pos]
  intro r
  have h1 := h.2.1 r.castSucc
  rw [Fin.coeSucc_eq_succ] at h1
  simp only [Fin.val_castSucc, iff_true] at h1
  have h2 := h.1 r.castSucc
  rw [Fin.coeSucc_eq_succ] at h2
  constructor
  · intro he
    exact ⟨h2, fun c => (Nat.not_odd_iff_even.2 he) (h1.1 c)⟩
  · intro he
    exact h1.2 (Nat.not_even_iff_odd.1 he)

lemma card_valid_le {G A : SimpleGraph (Fin N)} {l : ℕ} (hB : IsRegular (G \ A) l) (hA : IsRegular A k) (hl : 0 < l)
    (hk : 0 < k) (hn : 1 ≤ n) (E : Finset (Sym2 (Fin N))) (x y : Fin N) :
    ((univ.filter fun z : Fin n → Fin N => Valid true G A E x y z).card : ℝ) ≤ dprod l k 0 (n + 1) * tau l k := by
  have h1 : ((univ.filter fun z : Fin n → Fin N => Valid true G A E x y z).card : ℝ) ≤
      ∑ z : Fin n → Fin N, pe (Xw G A) n 0 x z y := by
    rw [← sum_boole]
    refine sum_le_sum fun z _ => ?_
    split_ifs with h
    · rw [valid_le_walk h]
    · exact walk_weight_nonneg _ _ _ _ _
  refine h1.trans ?_
  rw [sum_pe]
  unfold Xw
  rw [mprod_scale _ _ hl hk]
  exact mul_le_mul_of_nonneg_left (mprod_le_tau hB hA hl hk (by omega) x y) (dprod_pos hl hk _ _).le

/-- A function of one step of the cycle, summed over the walks. -/
lemma walk_step_le {G A : SimpleGraph (Fin N)} {l : ℕ} (hB : IsRegular (G \ A) l) (hA : IsRegular A k) (hkl : k ≤ l)
    (hk : 0 < k) (hn : 1 ≤ n) {D : Fin N → Fin N → ℝ} (hD : ∀ u w, 0 ≤ D u w) (i : Fin (n + 2)) :
    ∑ x, ∑ y, ∑ z : Fin n → Fin N, pe (Xw G A) n 0 x z y * D (cyc x z y i) (cyc x z y (i + 1)) ≤
      dprod l k 0 (n + 1) / k * ∑ u, ∑ w, D u w := by
  have hl : 0 < l := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hD0 := dprod_pos hl hk (n + 1) 0
  have hS : 0 ≤ ∑ u, ∑ w, D u w := sum_nonneg fun u _ => sum_nonneg fun w _ => hD u w
  induction i using Fin.lastCases with
  | cast r =>
    have hrow : ∀ i u, ∑ w, Xw G A i u w = (if Even i then (l : ℝ) else k) := by
      intro i u
      unfold Xw
      split_ifs
      · exact sum_adj hB u
      · exact sum_adj hA u
    have hcol : ∀ i w, ∑ u, Xw G A i u w = (if Even i then (l : ℝ) else k) := by
      intro i w
      have e : ∀ u, Xw G A i u w = Xw G A i w u := by
        intro u
        unfold Xw
        split_ifs <;> exact adj_symm _ _ _
      rw [sum_congr rfl fun u _ => e u]
      exact hrow i w
    have h := walk_sum (Xw G A) (fun i => if Even i then (l : ℝ) else k) hrow hcol D n 0 r
    simp only [zero_add] at h
    simp only [Fin.coeSucc_eq_succ]
    have e0 : ∏ j ∈ range (n + 1), (if Even j then (l : ℝ) else k) = dprod l k 0 (n + 1) := by
      rw [dprod_eq]; simp only [zero_add]
    rw [e0] at h
    have h1 : ∑ u, ∑ w, Xw G A r u w * D u w ≤ ∑ u, ∑ w, D u w := by
      refine sum_le_sum fun u _ => sum_le_sum fun w _ => mul_le_of_le_one_left (hD u w) ?_
      unfold Xw
      split_ifs <;> (unfold adj; rw [Matrix.of_apply]; split_ifs <;> norm_num)
    have h2 : (k : ℝ) ≤ (if Even (r : ℕ) then (l : ℝ) else k) := by split_ifs <;> linarith
    have h3 : 0 ≤ ∑ x, ∑ y, ∑ z : Fin n → Fin N, pe (Xw G A) n 0 x z y * D (cyc x z y r.castSucc) (cyc x z y r.succ) :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => mul_nonneg (walk_weight_nonneg _ _ _ _ _) (hD _ _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hk', mul_comm]
    refine (mul_le_mul_of_nonneg_right h2 h3).trans ?_
    rw [h]
    exact mul_le_mul_of_nonneg_left h1 hD0.le
  | last =>
    have e : ∀ x y : Fin N, ∑ z : Fin n → Fin N, pe (Xw G A) n 0 x z y *
        D (cyc x z y (Fin.last (n + 1))) (cyc x z y (Fin.last (n + 1) + 1)) =
        (∑ z : Fin n → Fin N, pe (Xw G A) n 0 x z y) * D y x := by
      intro x y
      rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [cyc_last, Fin.last_add_one, cyc_zero]
    simp only [e]
    have h1 : ∀ x y : Fin N, ∑ z : Fin n → Fin N, pe (Xw G A) n 0 x z y ≤ dprod l k 0 (n + 1) / k := by
      intro x y
      rw [sum_pe]
      unfold Xw
      rw [mprod_scale _ _ hl hk, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ((mprod_le_tau hB hA hl hk (by omega) x y).trans ?_) hD0.le
      unfold tau
      refine inv_anti₀ hk' ?_
      exact_mod_cast le_max_right l k
    rw [sum_comm (f := fun u w => D u w), mul_sum]
    simp only [mul_sum]
    refine sum_le_sum fun x _ => ?_
    refine sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_right (h1 x y) (hD _ _)

end

end DenseHost.Motifs
