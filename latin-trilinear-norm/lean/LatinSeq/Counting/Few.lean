module

public import LatinSeq.Counting.Bijections
public import LatinSeq.Steps

@[expose] public section

/-!
# Few rows, and incidences

* `reg_avoid`, `avoid`: the number of perfect matchings of an `(n - i)`-regular graph, `i` small (`Avoid`);
* `zbar_step`, `Pz_mul_card`: `N_j z_j = N_{j-1} z_{n-j+1}` (`N_j` the number of `j`-regular graphs), hence
  `N_k P_k = ∏_{i<k} z_{n-i}`;
* `facts_lower`, `facts_upper`: the number of `k × n` Latin rectangles is `(n!)^k exp (-k(k-1)/2 ± k er)`;
* `qW_lower`, `qW_upper`: the sequential law of the first `k` rows is almost uniform;
* `Xk = N_k P_k`, and `facts_div_Xk`: `E_{μ_k} f_k = 1 ± o(1)`.
-/

namespace LatinSeq.Counting

open Finset Equiv LatinSeq
open scoped Classical

noncomputable section

variable {n k K i j : ℕ}

lemma factorial_pos' (n : ℕ) : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos

/-- The error in the exponent of one row. -/
def er (n K : ℕ) : ℝ := 9 * (K * (K + 1)) / n

lemma er_nonneg (n K : ℕ) : 0 ≤ er n K := by unfold er; positivity

/-! ## Graphs of large degree -/

lemma reg_avoid_aux (hK : 8 * (i + 1) ≤ n) {G : Bip n} (hG : G ∈ regs n (n - i)) :
    Real.exp (-(i : ℝ) - er n i) * n.factorial ≤ (Z G : ℝ) ∧
      (Z G : ℝ) ≤ Real.exp (-(i : ℝ) + er n i) * n.factorial := by
  set E : Finset (Fin n × Fin n) := univ.filter fun e => ¬ G e.1 e.2 with hE
  have hc := compl_mem_regs hG
  rw [show n - (n - i) = i by omega, mem_regs] at hc
  have hX : ∀ x, (univ.filter fun y => (x, y) ∈ E).card = i := by
    intro x
    rw [← hc.1 x]
    congr 1
    ext y; simp [hE]
  have hY : ∀ y, (univ.filter fun x => (x, y) ∈ E).card = i := by
    intro y
    rw [← hc.2 y]
    congr 1
    ext x; simp [hE]
  have hcard : E.card = n * i := by
    have : E.card = ∑ x, (univ.filter fun y => (x, y) ∈ E).card := by
      have h0 : E = (univ ×ˢ univ).filter fun e => e ∈ E := by ext e; simp
      conv_lhs => rw [h0]
      rw [card_filter, sum_product]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    rw [this, sum_congr rfl fun x _ => hX x, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hZ : Z G = (avE E).card := by
    unfold Z
    congr 1
    ext σ
    simp [mem_avE, hE]
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a := avoid_estimate E (fun x => by convert (hX x).le) (fun y => by convert (hY y).le) (by rw [Fintype.card_fin]; exact hK)
  rw [Fintype.card_fin, hcard, ← hZ, Fintype.card_equiv (Equiv.refl _), Fintype.card_fin] at a
  have e1 : (((n * i : ℕ) : ℝ) / n) = i := by push_cast; field_simp
  have e2 : ((n * i : ℕ) : ℝ) * (9 * ((i : ℝ) + 1) / (n : ℝ) ^ 2) = er n i := by
    unfold er; push_cast; field_simp
  rwa [e1, e2] at a

/-- The named result `Avoid`. -/
theorem avoid : Avoid := by
  refine ⟨9, by norm_num, fun n i h G hG => ?_⟩
  exact reg_avoid_aux h hG

lemma er_mono {K K' : ℕ} (h : K ≤ K') : er n K ≤ er n K' := by
  unfold er
  have : (K : ℝ) ≤ K' := by exact_mod_cast h
  gcongr

lemma reg_avoid (hi : i ≤ K) (hK : 8 * (K + 1) ≤ n) {G : Bip n} (hG : G ∈ regs n (n - i)) :
    Real.exp (-(i : ℝ) - er n K) * n.factorial ≤ (Z G : ℝ) ∧
      (Z G : ℝ) ≤ Real.exp (-(i : ℝ) + er n K) * n.factorial := by
  obtain ⟨h1, h2⟩ := reg_avoid_aux (by omega : 8 * (i + 1) ≤ n) hG
  have h := er_mono (n := n) hi
  have h0 := (factorial_pos' n).le
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) h0).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) h0)⟩

lemma regs_card_pos (hj : j ≤ n) : (0 : ℝ) < (regs n j).card := by
  exact_mod_cast (regs_nonempty hj).card_pos

lemma Emu_bounds {g : Bip n → ℝ} {a b : ℝ} (hj : j ≤ n) (h : ∀ G ∈ regs n j, a ≤ g G ∧ g G ≤ b) :
    a ≤ Emu n j g ∧ Emu n j g ≤ b := by
  have hc := regs_card_pos hj
  unfold Emu
  rw [le_div_iff₀ hc, div_le_iff₀ hc, mul_comm a, mul_comm b, ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const,
    ← sum_const]
  exact ⟨sum_le_sum fun G hG => (h G hG).1, sum_le_sum fun G hG => (h G hG).2⟩

lemma zbar_bounds (hi : i ≤ K) (hK : 8 * (K + 1) ≤ n) :
    Real.exp (-(i : ℝ) - er n K) * n.factorial ≤ zbar n (n - i) ∧
      zbar n (n - i) ≤ Real.exp (-(i : ℝ) + er n K) * n.factorial :=
  Emu_bounds (Nat.sub_le _ _) fun _ hG => reg_avoid hi hK hG

/-! ## Incidences `(graph, matching)` -/

lemma regs_zero : regs n 0 = {⊥} := by
  ext G
  rw [mem_regs, mem_singleton]
  constructor
  · rintro ⟨h, _⟩
    funext u v
    refine propext ⟨fun huv => ?_, fun h => h.elim⟩
    exact (eq_empty_iff_forall_notMem.1 (card_eq_zero.1 (h u)) v) (mem_filter.2 ⟨mem_univ _, huv⟩)
  · rintro rfl
    constructor <;> intro v <;> simp

lemma card_regs_compl (hj : j ≤ n) : (regs n j).card = (regs n (n - j)).card := by
  refine card_bij' (fun G _ => Gᶜ) (fun G _ => Gᶜ) (fun G hG => compl_mem_regs hG) (fun G hG => ?_)
    (fun G _ => compl_compl G) (fun G _ => compl_compl G)
  have := compl_mem_regs hG
  rwa [show n - (n - j) = j by omega] at this

/-- The graph of a permutation. -/
def mg (σ : Perm (Fin n)) : Bip n := fun u v => σ u = v

/-- The incidences of `j`-regular graphs with their perfect matchings. -/
def inc (n j : ℕ) : Finset (Bip n × Perm (Fin n)) := (regs n j ×ˢ univ).filter fun p => ∀ v, p.1 v (p.2 v)

lemma mem_inc {p : Bip n × Perm (Fin n)} : p ∈ inc n j ↔ p.1 ∈ regs n j ∧ ∀ v, p.1 v (p.2 v) := by simp [inc]

lemma sum_Z_eq_card_inc (j : ℕ) : ∑ G ∈ regs n j, (Z G : ℝ) = (inc n j).card := by
  have : (inc n j).card = ∑ G ∈ regs n j, Z G := by
    unfold inc Z
    rw [card_filter, sum_product]
    exact sum_congr rfl fun G _ => (card_filter _ _).symm
  rw [this]; push_cast; rfl

/-- Adding a perfect matching to a graph disjoint from it. -/
lemma sup_mg_mem_regs {G : Bip n} (hG : G ∈ regs n j) {σ : Perm (Fin n)} (h : ∀ v, ¬ G v (σ v)) :
    (G ⊔ mg σ) ∈ regs n (j + 1) := by
  rw [mem_regs] at hG ⊢
  constructor
  · intro c
    have e : univ.filter ((G ⊔ mg σ) c) = insert (σ c) (univ.filter (G c)) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_insert, Pi.sup_apply, sup_Prop_eq, mg]
      rw [or_comm, eq_comm]
    rw [e, card_insert_of_notMem (by simpa using h c), hG.1 c]
  · intro s
    have e : (univ.filter fun c => (G ⊔ mg σ) c s) = insert (σ.symm s) (univ.filter fun c => G c s) := by
      ext c
      rw [mem_filter, mem_insert, mem_filter]
      simp only [mem_univ, true_and, Pi.sup_apply, sup_Prop_eq, mg]
      rw [or_comm, Equiv.eq_symm_apply]
    rw [e, card_insert_of_notMem, hG.2 s]
    have := h (σ.symm s)
    rw [apply_symm_apply] at this
    simpa using this

/-- The switching of an incidence: complement, then put the matching back. -/
def flip (p : Bip n × Perm (Fin n)) : Bip n × Perm (Fin n) := (p.1ᶜ ⊔ mg p.2, p.2)

lemma flip_mem (hjn : j ≤ n) {p : Bip n × Perm (Fin n)} (hp : p ∈ inc n j) :
    flip p ∈ inc n (n + 1 - j) ∧ flip (flip p) = p := by
  obtain ⟨G, σ⟩ := p
  rw [mem_inc] at hp
  obtain ⟨hG, hsub⟩ := hp
  dsimp only at hG hsub
  refine ⟨mem_inc.2 ⟨?_, fun v => Or.inr rfl⟩, ?_⟩
  · have := sup_mg_mem_regs (compl_mem_regs hG) (σ := σ) fun v h => h (hsub v)
    rwa [show n - j + 1 = n + 1 - j by omega] at this
  · refine Prod.ext ?_ rfl
    funext u v
    refine propext ?_
    change (¬ (¬ G u v ∨ σ u = v) ∨ σ u = v) ↔ G u v
    constructor
    · rintro (h | h)
      · by_contra hc; exact h (Or.inl hc)
      · rw [← h]; exact hsub u
    · intro h
      by_cases e : σ u = v
      · exact Or.inr e
      · exact Or.inl fun h' => h'.elim (fun h' => h' h) e

lemma sum_Z_symm (hj : 1 ≤ j) (hjn : j ≤ n) :
    ∑ G ∈ regs n j, (Z G : ℝ) = ∑ G ∈ regs n (n + 1 - j), (Z G : ℝ) := by
  have h2 : n + 1 - j ≤ n := by omega
  have e : n + 1 - (n + 1 - j) = j := by omega
  rw [sum_Z_eq_card_inc, sum_Z_eq_card_inc]
  congr 1
  refine card_bij' (fun p _ => flip p) (fun p _ => flip p) (fun p hp => (flip_mem hjn hp).1) (fun p hp => ?_)
    (fun p hp => (flip_mem hjn hp).2) (fun p hp => (flip_mem h2 hp).2)
  have := (flip_mem h2 hp).1
  rwa [e] at this

/-- `N_i z_i = N_{i-1} z_{n+1-i}`. -/
theorem zbar_step (hi : 1 ≤ i) (hin : i ≤ n) :
    zbar n i * (regs n i).card = zbar n (n + 1 - i) * (regs n (i - 1)).card := by
  have hC : (regs n (i - 1)).card = (regs n (n + 1 - i)).card := by
    rw [card_regs_compl (by omega : i - 1 ≤ n)]
    congr 2
    omega
  rw [hC]
  unfold zbar Emu
  rw [div_mul_cancel₀ _ (regs_card_pos hin).ne', div_mul_cancel₀ _ (regs_card_pos (by omega)).ne']
  exact sum_Z_symm hi hin

/-- `N_m P_m = ∏_{i < m} z_{n-i}`. -/
theorem Pz_mul_card : ∀ m ≤ n, Pz n m * (regs n m).card = ∏ i ∈ range m, zbar n (n - i) := by
  intro m
  induction m with
  | zero => intro _; simp [Pz, regs_zero]
  | succ m ih =>
    intro hm
    have h := zbar_step (n := n) (i := m + 1) (by omega) hm
    rw [Nat.add_sub_cancel, show n + 1 - (m + 1) = n - m by omega] at h
    rw [prod_range_succ, ← ih (by omega)]
    unfold Pz
    rw [prod_Icc_succ_top (by omega), mul_assoc, h]
    ring

/-! ## Latin rectangles with few rows -/

lemma sum_range_cast (k : ℕ) : ∑ i ∈ range k, (i : ℝ) = (k : ℝ) * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

lemma prod_low (n k K : ℕ) : ∏ i ∈ range k, (Real.exp (-(i : ℝ) - er n K) * n.factorial)
    = (n.factorial : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) - k * er n K) := by
  rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum, sum_sub_distrib, sum_neg_distrib, sum_range_cast,
    sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma prod_up (n k K : ℕ) : ∏ i ∈ range k, (Real.exp (-(i : ℝ) + er n K) * n.factorial)
    = (n.factorial : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) + k * er n K) := by
  rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum, sum_add_distrib, sum_neg_distrib, sum_range_cast,
    sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma facts_zero : facts n 0 = {fun i => i.elim0} := by
  ext F
  simp only [mem_facts, mem_singleton]
  exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩

/-- Sequential counting of the Latin rectangles, with a weight. -/
lemma sum_facts_succ (g : (Fin (k + 1) → Perm (Fin n)) → ℝ) : ∑ F ∈ facts n (k + 1), g F
    = ∑ σ ∈ facts n k, ∑ x ∈ univ.filter (fun x : Perm (Fin n) => ∀ c, rem σ c (x c)),
        g (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) := by
  unfold facts
  rw [sum_filter, sum_snoc, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_filter]
  split_ifs with hσ
  · refine sum_congr rfl fun x _ => ?_
    have : IsPartial (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) ↔ ∀ c, rem σ c (x c) := by
      rw [isPartial_snoc]
      simp only [hσ, true_and, rem_apply]
      exact ⟨fun h c i => h i c, fun h i c => h c i⟩
    simp only [this]
  · exact sum_eq_zero fun x _ => if_neg fun h => hσ (isPartial_snoc.1 h).1

lemma card_facts_succ (n k : ℕ) : ((facts n (k + 1)).card : ℝ) = ∑ σ ∈ facts n k, (Z (rem σ) : ℝ) := by
  have h := sum_facts_succ (n := n) (k := k) fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact h

lemma facts_lower (hK : 8 * (K + 1) ≤ n) : ∀ k ≤ K,
    (n.factorial : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) - k * er n K) ≤ (facts n k).card := by
  intro k hk
  rw [← prod_low]
  induction k with
  | zero => simp [facts_zero]
  | succ k ih =>
    rw [prod_range_succ, card_facts_succ]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ hσ => (reg_avoid (by omega) hK (rem_mem_regs (mem_facts.1 hσ))).1

lemma facts_upper (hK : 8 * (K + 1) ≤ n) : ∀ k ≤ K,
    ((facts n k).card : ℝ) ≤ (n.factorial : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) + k * er n K) := by
  intro k hk
  rw [← prod_up]
  induction k with
  | zero => simp [facts_zero]
  | succ k ih =>
    rw [prod_range_succ, card_facts_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ hσ => (reg_avoid (by omega) hK (rem_mem_regs (mem_facts.1 hσ))).2

/-! ## The sequential law of few rows -/

lemma qW_eq {σ : Fin k → Perm (Fin n)} (hσ : IsPartial σ) :
    qW σ = (∏ i : Fin k, (Z (rem (pre σ i)) : ℝ))⁻¹ := by
  unfold qW; rw [if_pos hσ, prod_inv_distrib]

lemma prod_Z_bounds (hk : k ≤ K) (hK : 8 * (K + 1) ≤ n) {σ : Fin k → Perm (Fin n)} (hσ : IsPartial σ) :
    (n.factorial : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) - k * er n K) ≤
        ∏ i : Fin k, (Z (rem (pre σ i)) : ℝ) ∧
      ∏ i : Fin k, (Z (rem (pre σ i)) : ℝ) ≤
        (n.factorial : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) + k * er n K) := by
  rw [← prod_low, ← prod_up, ← Fin.prod_univ_eq_prod_range (fun i => Real.exp (-(i : ℝ) - er n K) * n.factorial),
    ← Fin.prod_univ_eq_prod_range (fun i => Real.exp (-(i : ℝ) + er n K) * n.factorial)]
  have h : ∀ i : Fin k, _ := fun i =>
    reg_avoid (K := K) (by have := i.isLt; omega : i.val ≤ K) hK (rem_mem_regs (isPartial_pre hσ i))
  exact ⟨prod_le_prod₀ (fun i _ => by positivity) fun i _ => (h i).1,
    prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => (h i).2⟩

lemma qW_upper (hk : k ≤ K) (hK : 8 * (K + 1) ≤ n) {σ : Fin k → Perm (Fin n)} (hσ : IsPartial σ) :
    qW σ ≤ ((n.factorial : ℝ) ^ k)⁻¹ * Real.exp ((k : ℝ) * (k - 1) / 2 + k * er n K) := by
  rw [qW_eq hσ]
  have h0 := factorial_pos' n
  refine (inv_anti₀ (by positivity) (prod_Z_bounds hk hK hσ).1).trans_eq ?_
  rw [mul_inv, ← Real.exp_neg]
  congr 2; ring

lemma qW_lower (hk : k ≤ K) (hK : 8 * (K + 1) ≤ n) {σ : Fin k → Perm (Fin n)} (hσ : IsPartial σ) :
    ((n.factorial : ℝ) ^ k)⁻¹ * Real.exp ((k : ℝ) * (k - 1) / 2 - k * er n K) ≤ qW σ := by
  rw [qW_eq hσ]
  have h0 := factorial_pos' n
  obtain ⟨h1, h2⟩ := prod_Z_bounds hk hK hσ
  refine le_trans (le_of_eq ?_) (inv_anti₀ (lt_of_lt_of_le (by positivity) h1) h2)
  rw [mul_inv, ← Real.exp_neg]
  congr 2; ring

/-! ## The mean of `f_k` -/

/-- `N_k P_k`. -/
def Xk (n k : ℕ) : ℝ := Pz n k * (regs n k).card

lemma Xk_bounds (hK : 8 * (K + 1) ≤ n) (hk : k ≤ K) :
    (n.factorial : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) - k * er n K) ≤ Xk n k ∧
      Xk n k ≤ (n.factorial : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) + k * er n K) := by
  unfold Xk
  rw [Pz_mul_card k (by omega), ← prod_low, ← prod_up]
  have h : ∀ i ∈ range k, _ := fun i hi => zbar_bounds (K := K) (by rw [mem_range] at hi; omega : i ≤ K) hK
  exact ⟨prod_le_prod₀ (fun i _ => by positivity) fun i hi => (h i hi).1,
    prod_le_prod₀ (fun i hi => le_trans (by positivity) (h i hi).1) fun i hi => (h i hi).2⟩

lemma Xk_pos (hk : k ≤ n) : 0 < Xk n k := mul_pos (Pz_pos hk) (regs_card_pos hk)

lemma facts_div_Xk (hK : 8 * (K + 1) ≤ n) (hk : k ≤ K) :
    Real.exp (-(2 * k * er n K)) ≤ ((facts n k).card : ℝ) / Xk n k ∧
      ((facts n k).card : ℝ) / Xk n k ≤ Real.exp (2 * k * er n K) := by
  have hX0 : 0 < Xk n k := Xk_pos (by omega)
  obtain ⟨x1, x2⟩ := Xk_bounds hK hk
  rw [le_div_iff₀ hX0, div_le_iff₀ hX0]
  constructor
  · refine (mul_le_mul_of_nonneg_left x2 (Real.exp_pos _).le).trans (le_trans (le_of_eq ?_) (facts_lower hK k hk))
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  · refine (facts_upper hK k hk).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left x1 (Real.exp_pos _).le))
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring

/-! ## `Col` as a number of fibres -/

lemma col_eq_fiber (G : Bip n) : Col k G = ((facts n k).filter fun F => colourGraph F = G).card := by
  unfold Col facts
  rw [filter_filter]
  congr 1
  refine filter_congr fun F _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    funext u v
    rw [eq_iff_iff, colourGraph_apply, h]
  · rintro rfl u v
    exact colourGraph_apply F u v

lemma sum_col : ∑ G ∈ regs n k, Col k G = (facts n k).card := by
  simp only [col_eq_fiber]
  exact (card_eq_sum_card_fiberwise fun F hF => colourGraph_mem_regs (mem_facts.1 hF)).symm

/-- A sum over Latin rectangles of a function of their union. -/
lemma sum_facts_colourGraph (g : Bip n → ℝ) :
    ∑ F ∈ facts n k, g (colourGraph F) = ∑ G ∈ regs n k, (Col k G : ℝ) * g G := by
  rw [← sum_fiberwise_of_maps_to (s := facts n k) (t := regs n k) (g := colourGraph)
    fun F hF => colourGraph_mem_regs (mem_facts.1 hF)]
  refine sum_congr rfl fun G _ => ?_
  rw [col_eq_fiber, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun F hF => by rw [(mem_filter.1 hF).2]

lemma Emu_ff (hk : k ≤ n) : Emu n k (ff n k) = ((facts n k).card : ℝ) / Xk n k := by
  have h1 : ∑ G ∈ regs n k, (Col k G : ℝ) = (facts n k).card := by exact_mod_cast sum_col (n := n) (k := k)
  unfold Emu Xk ff
  rw [← sum_div, h1, div_div]

end

end LatinSeq.Counting
