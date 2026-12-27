module

public import LatinSeq.NormExp.Count

@[expose] public section

/-!
# Hoeffding, the net, and `NormTailExp`
-/

namespace LatinSeq.NormExp

open Finset
open OneFactorizations.Inclusion (binom_mode exp_le_cosh net card_net round_net abs_entry_le)
open scoped Classical

noncomputable section

variable {n j : ℕ}

/-- Product Bernoulli weight. -/
def wt {ι : Type*} [Fintype ι] (p : ℝ) (S : Finset ι) : ℝ := p ^ S.card * (1 - p) ^ (Fintype.card ι - S.card)

lemma wt_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) : 0 ≤ wt p S := by
  have : 0 ≤ 1 - p := by linarith
  unfold wt; positivity

/-- Hoeffding's inequality for centred indicators. -/
lemma hoeffding {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ι → ℝ) :
    ∑ S : Finset ι, wt p S * Real.exp ((∑ e ∈ S, c e) - p * ∑ e, c e) ≤ Real.exp ((∑ e, c e ^ 2) / 2) := by
  have e1 : ∀ S ∈ (univ : Finset ι).powerset, wt p S * Real.exp ((∑ e ∈ S, c e) - p * ∑ e, c e) =
      (∏ e ∈ S, p * Real.exp (c e * (1 - p))) * ∏ e ∈ univ \ S, (1 - p) * Real.exp (c e * (-p)) := by
    intro S hS
    rw [mem_powerset] at hS
    have split : (∑ e ∈ S, c e) - p * ∑ e, c e =
        (∑ e ∈ S, c e * (1 - p)) + ∑ e ∈ univ \ S, c e * (-p) := by
      rw [← sum_sdiff hS, ← sum_mul, ← sum_mul]; ring
    rw [split, Real.exp_add, Real.exp_sum, Real.exp_sum, prod_mul_distrib, prod_mul_distrib,
      prod_const, prod_const, card_sdiff_of_subset hS, wt, card_univ]
    ring
  rw [← powerset_univ, sum_congr rfl e1, ← prod_add, sum_div, Real.exp_sum]
  refine prod_le_prod₀ (fun e _ => ?_) fun e _ => ?_
  · have : 0 ≤ 1 - p := by linarith
    positivity
  have a := exp_le_cosh (h := c e) (z := 1 - p) (by rw [abs_le]; constructor <;> linarith)
  have b := exp_le_cosh (h := c e) (z := -p) (by rw [abs_le]; constructor <;> linarith)
  have := add_le_add (mul_le_mul_of_nonneg_left a hp0)
    (mul_le_mul_of_nonneg_left b (show 0 ≤ 1 - p by linarith))
  refine this.trans (le_of_eq_of_le ?_ (Real.cosh_le_exp_half_sq (c e)))
  ring

/-! ## The bilinear form and the net -/

/-- The set of edges. -/
def ES (G : Bip n) : Finset (Fin n × Fin n) := univ.filter fun e => G e.1 e.2

lemma mem_ES {G : Bip n} {a b : Fin n} : (a, b) ∈ ES G ↔ G a b := by simp [ES]

def bform (p : ℝ) (x y : Fin n → ℝ) (S : Finset (Fin n × Fin n)) : ℝ :=
  ∑ a, ∑ b, x a * y b * ((if (a, b) ∈ S then 1 else 0) - p)

lemma bform_eq (p : ℝ) (x y : Fin n → ℝ) (S : Finset (Fin n × Fin n)) :
    bform p x y S = (∑ e ∈ S, x e.1 * y e.2) - p * ∑ e : Fin n × Fin n, x e.1 * y e.2 := by
  have h : bform p x y S = ∑ e : Fin n × Fin n, x e.1 * y e.2 * ((if e ∈ S then 1 else 0) - p) :=
    (Fintype.sum_prod_type fun e : Fin n × Fin n => x e.1 * y e.2 * ((if e ∈ S then 1 else 0) - p)).symm
  rw [h]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]
  rw [sum_ite_mem, univ_inter, mul_sum]
  simp only [mul_comm p]

/-- `‖(A - pJ) g‖ ≤ t ‖g‖` for every `g`. -/
def Nice (p t : ℝ) (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ g : Fin n → ℝ, ∑ x, (∑ y, ((if (x, y) ∈ S then 1 else 0) - p) * g y) ^ 2 ≤ t ^ 2 * ∑ y, g y ^ 2

lemma nice_of_net (hN : 2 ≤ n) {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 6 ≤ t)
    {S : Finset (Fin n × Fin n)} (h : ∀ x ∈ net n, ∀ y ∈ net n, bform p x y S ≤ t / 2) : Nice p t S := by
  have hN' : (2 : ℝ) ≤ n := by exact_mod_cast hN
  have unit : ∀ g h' : Fin n → ℝ, ∑ a, g a ^ 2 ≤ 1 → ∑ a, h' a ^ 2 ≤ 1 → bform p g h' S ≤ t := by
    intro g h' hg hh
    obtain ⟨x, hx, cx⟩ := round_net hN g hg
    obtain ⟨y, hy, cy⟩ := round_net hN h' hh
    have key := h x hx y hy
    have hx4 := (mem_filter.1 hx).2
    have hxa : ∀ a, |x a| ≤ 2 := by
      intro a
      have : x a ^ 2 ≤ 4 :=
        (single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans hx4
      exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
    have hha : ∀ a, |h' a| ≤ 1 := by
      intro a
      have : h' a ^ 2 ≤ 1 :=
        (single_le_sum (f := fun a => h' a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans hh
      exact (sq_le_one_iff_abs_le_one _).1 this
    have diff : bform p g h' S - bform p x y S ≤ 3 := by
      have term : ∀ a b : Fin n, g a * h' b * ((if (a, b) ∈ S then 1 else 0) - p)
          - x a * y b * ((if (a, b) ∈ S then 1 else 0) - p) ≤ 3 / (n : ℝ) ^ 2 := by
        intro a b
        rw [← sub_mul]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (abs_entry_le hp0 hp1 _)).trans ?_
        have e : g a * h' b - x a * y b = -((x a - g a) * h' b + x a * (y b - h' b)) := by ring
        rw [e, abs_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (cx a) (hha b) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul (hxa a) (cy b) (abs_nonneg _) (by norm_num)
        have e3 : (3 : ℝ) / (n : ℝ) ^ 2 = 1 / (n : ℝ) ^ 2 * 1 + 2 * (1 / (n : ℝ) ^ 2) := by ring
        rw [e3]; exact add_le_add h1 h2
      have := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => term a b
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      unfold bform
      refine this.trans_eq ?_
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  intro g
  set w : Fin n → ℝ := fun x => ∑ y, ((if (x, y) ∈ S then 1 else 0) - p) * g y with hw
  change ∑ x, w x ^ 2 ≤ t ^ 2 * ∑ y, g y ^ 2
  set A := ∑ x, w x ^ 2 with hA
  set B := ∑ y, g y ^ 2 with hB
  have A0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have B0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  rcases A0.eq_or_lt with hA0 | hA0
  · rw [← hA0]; positivity
  have Bpos : 0 < B := by
    refine B0.lt_of_ne fun hB0 => ?_
    have gz : ∀ y, g y = 0 := by
      intro y
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hB0.symm y (mem_univ y)
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have : A = 0 := by simp [hA, hw, gz]
    linarith
  set a := Real.sqrt A with ha
  set b := Real.sqrt B with hb
  have a0 : 0 < a := Real.sqrt_pos.2 hA0
  have b0 : 0 < b := Real.sqrt_pos.2 Bpos
  have a2 : a ^ 2 = A := Real.sq_sqrt A0
  have b2 : b ^ 2 = B := Real.sq_sqrt B0
  have norm1 : ∀ (f : Fin n → ℝ) (c : ℝ), 0 < c → c ^ 2 = ∑ x, f x ^ 2 → ∑ x, (f x / c) ^ 2 ≤ 1 := by
    intro f c c0 e
    simp only [div_pow]
    rw [← sum_div, ← e, div_self (pow_ne_zero 2 c0.ne')]
  have key := unit (fun x => w x / a) (fun y => g y / b) (norm1 w a a0 a2) (norm1 g b b0 b2)
  have val : bform p (fun x => w x / a) (fun y => g y / b) S = A / (a * b) := by
    rw [hA, sum_div]
    unfold bform
    refine sum_congr rfl fun x _ => ?_
    have : w x ^ 2 = w x * ∑ y, ((if (x, y) ∈ S then 1 else 0) - p) * g y := by rw [sq]
    rw [this, mul_sum, sum_div]
    refine sum_congr rfl fun y _ => ?_
    field_simp
  rw [val, div_le_iff₀ (mul_pos a0 b0), ← a2] at key
  have : a ≤ t * b := by nlinarith
  calc A = a ^ 2 := a2.symm
    _ ≤ (t * b) ^ 2 := pow_le_pow_left₀ a0.le this 2
    _ = t ^ 2 * B := by rw [mul_pow, b2]

lemma tail_pair {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) {x y : Fin n → ℝ} (hx : x ∈ net n)
    (hy : y ∈ net n) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n × Fin n) => t / 2 < bform p x y S), wt p S ≤
      Real.exp (-(t ^ 2 / 128)) := by
  have hx4 := (mem_filter.1 hx).2
  have hy4 := (mem_filter.1 hy).2
  set l := t / 32 with hl
  have l0 : 0 ≤ l := by rw [hl]; linarith
  have hc : ∑ e : Fin n × Fin n, (l * (x e.1 * y e.2)) ^ 2 ≤ l ^ 2 * 16 := by
    simp only [mul_pow]
    rw [← mul_sum, Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    dsimp only
    rw [← sum_mul_sum]
    have := mul_le_mul hx4 hy4 (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have mk : ∀ S ∈ univ.filter (fun S : Finset (Fin n × Fin n) => t / 2 < bform p x y S),
      wt p S ≤ (wt p S * Real.exp ((∑ e ∈ S, l * (x e.1 * y e.2)) - p * ∑ e : Fin n × Fin n, l * (x e.1 * y e.2))) *
        Real.exp (-(l * (t / 2))) := by
    intro S hS
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (wt_nonneg hp0 hp1 S) (Real.one_le_exp ?_)
    rw [← mul_sum, ← mul_sum]
    have h2 := (mem_filter.1 hS).2
    rw [bform_eq p x y] at h2
    have := mul_le_mul_of_nonneg_left h2.le l0
    linarith
  refine (sum_le_sum mk).trans ?_
  rw [← sum_mul]
  have h4 := sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun S : Finset (Fin n × Fin n) => t / 2 < bform p x y S) univ)
    (f := fun S => wt p S * Real.exp ((∑ e ∈ S, l * (x e.1 * y e.2)) - p * ∑ e : Fin n × Fin n, l * (x e.1 * y e.2)))
    (fun S _ _ => mul_nonneg (wt_nonneg hp0 hp1 S) (Real.exp_pos _).le)
  have h5 := h4.trans (hoeffding hp0 hp1 (fun e : Fin n × Fin n => l * (x e.1 * y e.2)))
  refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have e : l ^ 2 * 8 + -(l * (t / 2)) = -(t ^ 2 / 128) := by rw [hl]; ring
  linarith

/-! ## Conclusion -/

lemma card_ES {G : Bip n} (hG : G ∈ regs n j) : (ES G).card = n * j := by
  obtain ⟨-, h1, -⟩ := mem_filter.1 hG
  unfold ES
  rw [card_filter, Fintype.sum_prod_type]
  simp only [← card_filter]
  rw [sum_congr rfl fun c _ => h1 c, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

lemma nice_iff {G : Bip n} {t : ℝ} : Nice (pdens n j) t (ES G) ↔ OpBound t n j G := by
  unfold Nice OpBound
  simp only [mem_ES]

/-- Every regular graph has a weight at least `exp (-O(n log n))`. -/
lemma many (hn : 0 < n) (hj : j ≤ n) :
    1 ≤ ((n : ℝ) + 1) ^ (2 * n) * (regs n j).card *
      (pdens n j ^ (n * j) * (1 - pdens n j) ^ (n * n - n * j)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have p0 : 0 ≤ pdens n j := by unfold pdens; positivity
  have p1 : 0 ≤ 1 - pdens n j := by
    unfold pdens
    rw [sub_nonneg, div_le_one hn']; exact_mod_cast hj
  have h1 := one_le_pow₀ (n := n) (binom_mode n j hj (pdens n j) rfl hn)
  have h2 : ((n.choose j : ℝ)) ^ n ≤ ((n : ℝ) + 1) ^ n * (regs n j).card := by
    exact_mod_cast choose_le_regs (n := n) (j := j)
  rw [mul_pow, mul_pow, mul_pow] at h1
  have e1 : (pdens n j ^ j) ^ n = pdens n j ^ (n * j) := by rw [← pow_mul, mul_comm]
  have e2 : ((1 - pdens n j) ^ (n - j)) ^ n = (1 - pdens n j) ^ (n * n - n * j) := by
    rw [← pow_mul, mul_comm, Nat.mul_sub]
  rw [e1, e2] at h1
  refine h1.trans ?_
  have h3 := mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ pdens n j ^ (n * j) * (1 - pdens n j) ^ (n * n - n * j))
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ n)
  refine le_of_eq_of_le (by ring) (h4.trans_eq ?_)
  rw [two_mul, pow_add]
  ring

theorem norm_tail (hn : 2 ≤ n) (hj : j ≤ n) {t : ℝ} (ht : 6 ≤ t) :
    (((regs n j).filter fun G => ¬ OpBound t n j G).card : ℝ) ≤
      (n : ℝ) ^ (12 * n) * Real.exp (-(t ^ 2 / 128)) * (regs n j).card := by
  have n0 : 0 < n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 ≤ pdens n j := by unfold pdens; positivity
  have hp1 : pdens n j ≤ 1 := by
    unfold pdens
    rw [div_le_one (by linarith)]; exact_mod_cast hj
  have M := many n0 hj
  set p := pdens n j with hp
  set w0 := p ^ (n * j) * (1 - p) ^ (n * n - n * j) with hw0
  have w00 : 0 ≤ w0 := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  set bad := (regs n j).filter fun G => ¬ OpBound t n j G with hbad
  set U := (net n ×ˢ net n).biUnion fun q =>
    univ.filter (fun S : Finset (Fin n × Fin n) => t / 2 < bform p q.1 q.2 S) with hU
  have PU : ∑ S ∈ U, wt p S ≤ (net n).card * (net n).card * Real.exp (-(t ^ 2 / 128)) := by
    have sub : ∀ (I : Finset ((Fin n → ℝ) × (Fin n → ℝ)))
        (F : (Fin n → ℝ) × (Fin n → ℝ) → Finset (Finset (Fin n × Fin n))),
        ∑ S ∈ I.biUnion F, wt p S ≤ ∑ q ∈ I, ∑ S ∈ F q, wt p S := by
      intro I F
      induction I using Finset.induction with
      | empty => simp
      | insert a s h ih =>
        rw [biUnion_insert, sum_insert h]
        have := sum_union_inter (s₁ := F a) (s₂ := s.biUnion F) (f := wt p)
        have : 0 ≤ ∑ S ∈ F a ∩ s.biUnion F, wt p S := sum_nonneg fun _ _ => wt_nonneg hp0 hp1 _
        linarith
    refine (sub _ _).trans ?_
    refine (sum_le_sum fun q hq => tail_pair hp0 hp1 (by linarith) (mem_product.1 hq).1
      (mem_product.1 hq).2).trans_eq ?_
    rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
  have badU : (bad.card : ℝ) * w0 ≤ ∑ S ∈ U, wt p S := by
    have inj : Set.InjOn (fun G : Bip n => ES G) bad := by
      intro a _ b _ h
      funext x y
      have h' : ES a = ES b := h
      exact propext (by rw [← mem_ES (G := a), ← mem_ES (G := b), h'])
    have img : bad.image (fun G => ES G) ⊆ U := by
      intro S hS
      obtain ⟨G, hG, rfl⟩ := mem_image.1 hS
      rw [hbad, mem_filter] at hG
      by_contra hc
      refine hG.2 (nice_iff.1 (nice_of_net hn hp0 hp1 ht fun x hx y hy => ?_))
      by_contra hxy
      exact hc (mem_biUnion.2 ⟨(x, y), mem_product.2 ⟨hx, hy⟩, mem_filter.2 ⟨mem_univ _, not_le.1 hxy⟩⟩)
    have weight : ∀ G ∈ bad, wt p (ES G) = w0 := by
      intro G hG
      rw [wt, card_ES (mem_filter.1 hG).1, Fintype.card_prod, Fintype.card_fin]
    have := sum_le_sum_of_subset_of_nonneg img (f := wt p) fun S _ _ => wt_nonneg hp0 hp1 S
    rwa [sum_image inj, sum_congr rfl weight, sum_const, nsmul_eq_mul] at this
  have hnet : ((net n).card : ℝ) ≤ (n : ℝ) ^ (4 * n) := by
    refine (card_net (by omega)).trans ?_
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc 3 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (n : ℝ) ^ 4 := by ring
  have hn1 : ((n : ℝ) + 1) ^ (2 * n) ≤ (n : ℝ) ^ (4 * n) := by
    rw [show 4 * n = 2 * (2 * n) by ring, pow_mul (n : ℝ) 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  set E := Real.exp (-(t ^ 2 / 128)) with hE
  have E0 : 0 ≤ E := (Real.exp_pos _).le
  have R0 : (0 : ℝ) ≤ (regs n j).card := Nat.cast_nonneg _
  have step1 : (bad.card : ℝ) ≤ ((net n).card * (net n).card * E) *
      (((n : ℝ) + 1) ^ (2 * n) * (regs n j).card) := by
    have h1 := mul_le_mul_of_nonneg_left M (Nat.cast_nonneg bad.card : (0 : ℝ) ≤ bad.card)
    have h2 := mul_le_mul_of_nonneg_right (badU.trans PU)
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * n) * (regs n j).card)
    rw [mul_one] at h1
    refine h1.trans (le_of_eq_of_le (by ring) h2)
  have step2 : ((net n).card * (net n).card * E) * (((n : ℝ) + 1) ^ (2 * n) * (regs n j).card) ≤
      ((n : ℝ) ^ (4 * n) * (n : ℝ) ^ (4 * n) * E) * ((n : ℝ) ^ (4 * n) * (regs n j).card) := by
    gcongr
  refine step1.trans (step2.trans_eq ?_)
  rw [show 12 * n = 4 * n + 4 * n + 4 * n by ring, pow_add, pow_add]
  ring

theorem normTailExp : NormTailExp := by
  refine ⟨128, by norm_num, fun n j hn hj τ hτ => ?_⟩
  have h := norm_tail hn hj (t := τ) (by linarith)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have R0 : (0 : ℝ) < (regs n j).card := by
    have M := many (n := n) (j := j) (by omega) hj
    refine (Nat.cast_nonneg _).lt_of_ne fun e => ?_
    rw [← e] at M
    norm_num at M
  unfold Emu
  rw [div_le_iff₀ R0]
  have e : ∑ G ∈ regs n j, (if OpBound τ n j G then (0 : ℝ) else 1) =
      ((regs n j).filter fun G => ¬ OpBound τ n j G).card := by
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun G _ => by split_ifs <;> simp
  rw [e]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ R0.le)
  have e2 : (n : ℝ) ^ (12 * n) = Real.exp (12 * (n * Real.log n)) := by
    rw [← Real.exp_log (pow_pos n0 (12 * n)), Real.log_pow]
    congr 1
    push_cast; ring
  rw [e2, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg n0.le hlog
  linarith

end

end LatinSeq.NormExp
