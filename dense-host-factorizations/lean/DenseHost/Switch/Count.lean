module

public import DenseHost.Switch.Cycle
public import DenseHost.Hosts

@[expose] public section

/-!
# The number of removal and addition sequences

Steps are normalised by the degrees `k` (inside `A`) and `l` (outside), so that they are doubly stochastic. With
`β = 1/l`:

* the sequences with a repeated vertex or a step in `E` have weight at most `(n² + 2n + 2n|E|) β²` (`remSeq_lower`);
* the total weight is `1/N` up to `β θ^(t-1)`, `θ` a bound for `‖B/l - J/N‖` (`mprod_lower`);
* the weight of the addition sequences is at most `β` (`addSeq_upper`).
-/

namespace DenseHost.Switch

open Finset OneFactorizations
open scoped Classical

noncomputable section

variable {N n k l g : ℕ}

/-! ## Normalised steps -/

/-- The normalised adjacency matrix. -/
def nadj (H : SimpleGraph (Fin N)) (h : ℕ) : Matrix (Fin N) (Fin N) ℝ := (h : ℝ)⁻¹ • adj H

lemma nadj_apply (H : SimpleGraph (Fin N)) (h : ℕ) (u v : Fin N) : nadj H h u v = (h : ℝ)⁻¹ * adj H u v := rfl

lemma ds_nadj {H : SimpleGraph (Fin N)} {h : ℕ} (hH : IsRegular H h) (h0 : 0 < h) : DS (nadj H h) := by
  have h0' : (h : ℝ) ≠ 0 := by positivity
  refine ⟨fun u v => mul_nonneg (by positivity) (adj_nonneg _ _ _), fun u => ?_, fun v => ?_⟩
  · simp only [nadj_apply, ← mul_sum]; rw [sum_adj hH, inv_mul_cancel₀ h0']
  · simp only [nadj_apply, ← mul_sum, fun u => adj_symm H u v]; rw [sum_adj hH, inv_mul_cancel₀ h0']

lemma nadj_le (H : SimpleGraph (Fin N)) (h : ℕ) (u v : Fin N) : nadj H h u v ≤ (h : ℝ)⁻¹ := by
  rw [nadj_apply]
  have h1 : adj H u v ≤ 1 := by simp only [adj, Matrix.of_apply]; split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ (h : ℝ)⁻¹)
  linarith

/-- Normalised steps of a removal sequence. -/
def nM (B A : SimpleGraph (Fin N)) (l k : ℕ) (i : ℕ) : Matrix (Fin N) (Fin N) ℝ := if Even i then nadj B l else nadj A k

lemma ds_nM {B A : SimpleGraph (Fin N)} (hB : IsRegular B l) (hA : IsRegular A k) (hl : 0 < l) (hk : 0 < k) (i : ℕ) :
    DS (nM B A l k i) := by
  unfold nM; split_ifs
  · exact ds_nadj hB hl
  · exact ds_nadj hA hk

/-- The product of the degrees along `m` steps. -/
def dprod (l k : ℕ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | i, m + 1 => (if Even i then (l : ℝ) else k) * dprod l k (i + 1) m

lemma dprod_pos (hl : 0 < l) (hk : 0 < k) : ∀ m i, 0 < dprod l k i m := by
  intro m
  induction m with
  | zero => intro i; exact one_pos
  | succ m ih =>
    intro i
    refine mul_pos ?_ (ih _)
    split_ifs <;> positivity

lemma dprod_two (l k t : ℕ) (i : ℕ) : dprod l k i (2 * t) = ((l : ℝ) * k) ^ t := by
  induction t generalizing i with
  | zero => simp [dprod]
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, dprod, dprod, ih]
    by_cases h : Even i
    · have h' : ¬Even (i + 1) := by simpa [Nat.even_add_one] using h
      rw [if_pos h, if_neg h']; ring
    · have h' : Even (i + 1) := by simpa [Nat.even_add_one] using h
      rw [if_neg h, if_pos h']; ring

lemma dprod_odd (l k t : ℕ) : dprod l k 0 (2 * t + 1) = l * ((l : ℝ) * k) ^ t := by
  rw [dprod, dprod_two]; simp

/-- The weight with 0/1 steps is the normalised weight times the degrees. -/
lemma pe_scale (B A : SimpleGraph (Fin N)) (hl : 0 < l) (hk : 0 < k) :
    ∀ (n i : ℕ) (x : Fin N) (z : Fin n → Fin N) (y : Fin N),
      pe (fun i => if Even i then adj B else adj A) n i x z y = dprod l k i (n + 1) * pe (nM B A l k) n i x z y := by
  have hs : ∀ (i : ℕ) (u v : Fin N), (if Even i then adj B else adj A) u v =
      (if Even i then (l : ℝ) else k) * nM B A l k i u v := by
    intro i u v
    unfold nM
    split_ifs
    · rw [nadj_apply, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    · rw [nadj_apply, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  intro n
  induction n with
  | zero => intro i x z y; simp only [pe, dprod, mul_one]; exact hs i x y
  | succ n ih =>
    intro i x z y
    simp only [pe]
    have e : dprod l k i (n + 1 + 1) = (if Even i then (l : ℝ) else k) * dprod l k (i + 1) (n + 1) := rfl
    rw [ih, hs, e]; ring

lemma mprod_scale (B A : SimpleGraph (Fin N)) (hl : 0 < l) (hk : 0 < k) (n i : ℕ) (x y : Fin N) :
    mprod (fun i => if Even i then adj B else adj A) i (n + 1) x y =
      dprod l k i (n + 1) * mprod (nM B A l k) i (n + 1) x y := by
  rw [← sum_pe, ← sum_pe, mul_sum]
  exact sum_congr rfl fun z _ => pe_scale B A hl hk n i x z y

/-- A path with 0/1 steps has weight one or zero. -/
lemma pe_indicator (B A : SimpleGraph (Fin N)) (x : Fin N) (z : Fin n → Fin N) (y : Fin N) :
    pe (fun i => if Even i then adj B else adj A) n 0 x z y =
      if (∀ r : Fin (n + 1), (Even r.val → B.Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
        (¬Even r.val → A.Adj (cyc x z y r.castSucc) (cyc x z y r.succ))) then 1 else 0 := by
  rw [pe_eq_prod]
  have h1 : ∀ r : Fin (n + 1), (if Even (0 + r.val) then adj B else adj A) (cyc x z y r.castSucc) (cyc x z y r.succ) =
      if ((Even r.val → B.Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
        (¬Even r.val → A.Adj (cyc x z y r.castSucc) (cyc x z y r.succ))) then 1 else 0 := by
    intro r
    rw [zero_add]
    by_cases he : Even r.val <;> simp [he, adj]
  rw [prod_congr rfl fun r _ => h1 r, prod_ite_zero]
  simp

/-! ## The addition sequences -/

lemma addSeq_card (G A : SimpleGraph (Fin N)) (x y : Fin N) :
    ((addSeq n G A x y).card : ℝ) = mprod (fun i => if Even i then adj A else adj (G \ A)) 0 (n + 1) x y := by
  rw [← sum_pe]
  simp only [pe_indicator]
  unfold addSeq
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun z _ => ?_
  congr

/-- `#additions ≤ k (kl)^t / l`, `n = 2t ≥ 2`. -/
lemma addSeq_upper {G A : SimpleGraph (Fin N)} (hB : IsRegular (G \ A) l) (hA : IsRegular A k) (hl : 0 < l) (hk : 0 < k)
    {t : ℕ} (ht : 1 ≤ t) (x y : Fin N) :
    ((addSeq (2 * t) G A x y).card : ℝ) ≤ k * ((k : ℝ) * l) ^ t * (l : ℝ)⁻¹ := by
  rw [addSeq_card, mprod_scale A (G \ A) hk hl, dprod_odd]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mprod_entry_le (ds_nM hA hB hk hl) (2 * t + 1) 0 1 (by omega) (by omega) (fun u v => ?_) x y
  simp only [nM, show ¬Even 1 by decide, if_false]
  exact nadj_le _ _ _ _

/-! ## The removal sequences -/

/-- The weight of the sequences which are not valid. -/
lemma remSeq_lower {G A : SimpleGraph (Fin N)} (hB : IsRegular (G \ A) l) (hA : IsRegular A k) (hl : 0 < l) (hk : 0 < k)
    (hn : Even n) (E : Finset (Sym2 (Fin N))) (hE : ∀ e ∈ E, e ∈ A.edgeSet) {x y : Fin N} (hxy : x ≠ y) :
    dprod l k 0 (n + 1) * (mprod (nM (G \ A) A l k) 0 (n + 1) x y -
      ((n : ℝ) ^ 2 + 2 * n + 2 * n * E.card) * ((l : ℝ)⁻¹) ^ 2) ≤ (remSeq n G A E x y).card := by
  set X := nM (G \ A) A l k with hX
  have hds : ∀ i, DS (X i) := ds_nM hB hA hl hk
  set β : ℝ := (l : ℝ)⁻¹ with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hXe : ∀ i, Even i → ∀ u v, X i u v ≤ β := by
    intro i hi u v; simp only [hX, nM, if_pos hi]; exact nadj_le _ _ _ _
  have hdiag : ∀ i u, X i u u = 0 := by
    intro i u; simp only [hX, nM]; split_ifs <;> simp [nadj_apply, adj]
  -- a product starting at step `0`, or ending at step `n`, has entries `≤ β`
  have hpre : ∀ m u v, mprod X 0 (m + 1) u v ≤ β := fun m u v =>
    mprod_entry_le hds (m + 1) 0 0 le_rfl (by omega) (hXe 0 (by decide)) u v
  have hsuf : ∀ i m, i + (m + 1) = n + 1 → ∀ u v, mprod X i (m + 1) u v ≤ β := fun i m him u v =>
    mprod_entry_le hds (m + 1) i n (by omega) (by omega) (hXe n hn) u v
  have hpos : ∀ i m u v, 0 ≤ mprod X i m u v := fun i m => (DS.mprod hds m i).nonneg
  have hpe : ∀ z, 0 ≤ pe X n 0 x z y := fun z => pe_nonneg (fun i => (hds i).nonneg) n 0 x z y
  -- one prescribed vertex
  have h1 : ∀ (p : Fin n) (u : Fin N), ∑ z, (if z p = u then pe X n 0 x z y else 0) ≤ β ^ 2 := by
    intro p u
    rw [sum_pe_one, sq]
    refine mul_le_mul (hpre _ _ _) ?_ (hpos _ _ _ _) hβ0
    have := p.isLt
    obtain ⟨m, hm⟩ : ∃ m, n - p.val = m + 1 := ⟨n - p.val - 1, by omega⟩
    rw [hm]; exact hsuf _ m (by omega) _ _
  -- two prescribed vertices
  have h2 : ∀ (p q : Fin n) (_ : p < q) (u v : Fin N),
      ∑ z, (if z p = u ∧ z q = v then pe X n 0 x z y else 0) ≤ β ^ 2 := by
    intro p q hpq u v
    refine le_trans (sum_le_sum fun z _ => ?_) (h1 p u)
    by_cases h : z p = u
    · by_cases h' : z q = v
      · simp [h, h']
      · simp only [h, h', and_false, if_false, if_true]; exact hpe z
    · simp [h]
  -- a repetition
  have h3 : ∀ (p q : Fin n) (_ : p < q), ∑ z, (if z p = z q then pe X n 0 x z y else 0) ≤ β ^ 2 := by
    intro p q hpq
    have hp := p.isLt
    have hq := q.isLt
    have hpq' : p.val < q.val := hpq
    have e : ∑ z, (if z p = z q then pe X n 0 x z y else 0) =
        ∑ u, ∑ z, (if z p = u ∧ z q = u then pe X n 0 x z y else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_eq_single (z p)]
      · by_cases h : z p = z q
        · simp [← h]
        · simp [h, Ne.symm h]
      · intro u _ hu; simp [Ne.symm hu]
      · simp
    rw [e]
    simp only [sum_pe_two X n 0 p q hpq]
    obtain ⟨m, hm⟩ : ∃ m, n - q.val = m + 1 := ⟨n - q.val - 1, by omega⟩
    have hmid : ∀ u, mprod X (0 + (p.val + 1)) (q.val - p.val) u u ≤ β := by
      intro u
      rcases Nat.lt_or_ge (p.val + 1) q.val with hlt | hge
      · by_cases he : Even (p.val + 1)
        · exact mprod_entry_le hds _ _ (p.val + 1) (by omega) (by omega) (hXe _ he) u u
        · have he' : Even (p.val + 2) := by
            rw [show p.val + 2 = (p.val + 1) + 1 by ring, Nat.even_add_one]; exact he
          exact mprod_entry_le hds _ _ (p.val + 2) (by omega) (by omega) (hXe _ he') u u
      · rw [show q.val - p.val = 1 by omega, mprod_one, hdiag]; exact hβ0
    calc ∑ u, mprod X 0 (p.val + 1) x u * mprod X (0 + (p.val + 1)) (q.val - p.val) u u *
          mprod X (0 + (q.val + 1)) (n - q.val) u y
        ≤ ∑ u, β * β * mprod X (0 + (q.val + 1)) (n - q.val) u y := by
          refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (hpos _ _ _ _)
          exact mul_le_mul (hpre _ _ _) (hmid u) (hpos _ _ _ _) hβ0
      _ = β ^ 2 := by rw [← mul_sum, (DS.mprod hds _ _).col, mul_one, sq]
  -- a step in `E`
  have h4 : ∀ (r : Fin (n + 1)) (e : Sym2 (Fin N)) (_ : e ∈ E),
      ∑ z, (if s(cyc x z y r.castSucc, cyc x z y r.succ) = e then pe X n 0 x z y else 0) ≤
        if 1 ≤ r.val ∧ r.val < n then 2 * β ^ 2 else 0 := by
    intro r e he
    have hzero : ¬(1 ≤ r.val ∧ r.val < n) → Even r.val := by
      intro h
      have := r.isLt
      rcases Nat.eq_zero_or_pos r.val with h0 | h0
      · rw [h0]; decide
      · rw [show r.val = n by omega]; exact hn
    split_ifs with hr
    · induction e using Sym2.ind with
      | _ u v =>
        have e1 : cyc x = cyc (n := n) x := rfl
        set p : Fin n := ⟨r.val - 1, by omega⟩ with hp
        set q : Fin n := ⟨r.val, hr.2⟩ with hq
        have hpq : p < q := by rw [Fin.lt_def]; simp only [hp, hq]; omega
        have hz1 : ∀ z : Fin n → Fin N, cyc x z y r.castSucc = z p := by
          intro z
          rw [← cyc_inner x z y p]; congr 1
          ext; simp only [Fin.val_castSucc, Fin.val_succ, hp]; omega
        have hz2 : ∀ z : Fin n → Fin N, cyc x z y r.succ = z q := by
          intro z
          rw [← cyc_inner x z y q]; congr 1
        refine le_trans (b := ∑ z, ((if z p = u ∧ z q = v then pe X n 0 x z y else 0) +
          (if z p = v ∧ z q = u then pe X n 0 x z y else 0))) (sum_le_sum fun z _ => ?_) ?_
        · rw [hz1, hz2]
          have := hpe z
          by_cases h : s(z p, z q) = s(u, v)
          · rw [if_pos h]
            rcases Sym2.eq_iff.1 h with h' | h'
            · rw [if_pos h']; split_ifs <;> linarith
            · rw [if_pos h' (c := z p = v ∧ z q = u)]; split_ifs <;> linarith
          · rw [if_neg h]; split_ifs <;> linarith
        · rw [sum_add_distrib]
          linarith [h2 p q hpq u v, h2 p q hpq v u]
    · refine le_of_eq (sum_eq_zero fun z _ => ?_)
      split_ifs with hs
      · -- an even step is outside `A`
        have hA' : A.Adj (cyc x z y r.castSucc) (cyc x z y r.succ) := by
          have := hE e he
          rwa [← hs, SimpleGraph.mem_edgeSet] at this
        rw [pe_eq_prod]
        refine prod_eq_zero (mem_univ r) ?_
        simp only [zero_add, hX, nM, if_pos (hzero hr), nadj_apply, adj, Matrix.of_apply, SimpleGraph.sdiff_adj, hA',
          not_true_eq_false, and_false, if_false, mul_zero]
      · rfl
  -- the indicator of validity
  have hval : ∀ z, pe X n 0 x z y - ((∑ p, ∑ q, if p < q then (if z p = z q then pe X n 0 x z y else 0) else 0) +
      (∑ p, if z p = x then pe X n 0 x z y else 0) + (∑ p, if z p = y then pe X n 0 x z y else 0) +
      ∑ r : Fin (n + 1), ∑ e ∈ E, if s(cyc x z y r.castSucc, cyc x z y r.succ) = e then pe X n 0 x z y else 0) ≤
      if z ∈ remSeq n G A E x y then (dprod l k 0 (n + 1))⁻¹ else 0 := by
    intro z
    have hP := hpe z
    have hD := dprod_pos hl hk (n + 1) 0
    have hscale := pe_scale (G \ A) A hl hk n 0 x z y
    rw [pe_indicator] at hscale
    have n1 : 0 ≤ ∑ p, ∑ q, (if p < q then (if z p = z q then pe X n 0 x z y else 0) else 0) :=
      sum_nonneg fun p _ => sum_nonneg fun q _ => by split_ifs <;> first | exact hP | exact le_rfl
    have n2 : ∀ w, 0 ≤ ∑ p, (if z p = w then pe X n 0 x z y else 0) :=
      fun w => sum_nonneg fun p _ => by split_ifs <;> first | exact hP | exact le_rfl
    have n3 : 0 ≤ ∑ r : Fin (n + 1), ∑ e ∈ E, (if s(cyc x z y r.castSucc, cyc x z y r.succ) = e then pe X n 0 x z y else 0) :=
      sum_nonneg fun p _ => sum_nonneg fun q _ => by split_ifs <;> first | exact hP | exact le_rfl
    by_cases hz : z ∈ remSeq n G A E x y
    · rw [if_pos hz]
      have hs := (mem_filter.1 hz).2.2.1
      rw [if_pos hs] at hscale
      have : pe X n 0 x z y = (dprod l k 0 (n + 1))⁻¹ := by
        exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hscale.symm)
      linarith [n2 x, n2 y]
    · rw [if_neg hz]
      by_cases hs : ∀ r : Fin (n + 1), (Even r.val → (G \ A).Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
          (¬Even r.val → A.Adj (cyc x z y r.castSucc) (cyc x z y r.succ))
      · -- some repetition or step in `E`
        have hcases : (∃ p q, p < q ∧ z p = z q) ∨ (∃ p, z p = x) ∨ (∃ p, z p = y) ∨
            ∃ r : Fin (n + 1), s(cyc x z y r.castSucc, cyc x z y r.succ) ∈ E := by
          by_contra hcon
          push Not at hcon
          obtain ⟨c1, c2, c3, c4⟩ := hcon
          refine hz (mem_filter.2 ⟨mem_univ _, cyc_injective hxy ?_ c2 c3, hs, c4⟩)
          intro p q hpq
          rcases lt_trichotomy p q with h | h | h
          · exact absurd hpq (c1 p q h)
          · exact h
          · exact absurd hpq.symm (c1 q p h)
        have hge : pe X n 0 x z y ≤ (∑ p, ∑ q, if p < q then (if z p = z q then pe X n 0 x z y else 0) else 0) +
            (∑ p, if z p = x then pe X n 0 x z y else 0) + (∑ p, if z p = y then pe X n 0 x z y else 0) +
            ∑ r : Fin (n + 1), ∑ e ∈ E, if s(cyc x z y r.castSucc, cyc x z y r.succ) = e then pe X n 0 x z y else 0 := by
          have m2 : ∀ w, (∃ p, z p = w) → pe X n 0 x z y ≤ ∑ p, (if z p = w then pe X n 0 x z y else 0) := by
            rintro w ⟨p, hp⟩
            have := single_le_sum (f := fun p => if z p = w then pe X n 0 x z y else 0)
              (fun p _ => by split_ifs <;> first | exact hP | exact le_rfl) (mem_univ p)
            simpa [hp] using this
          rcases hcases with ⟨p, q, hpq, h⟩ | h | h | ⟨r, hr⟩
          · have a1 := single_le_sum (f := fun p => ∑ q, if p < q then (if z p = z q then pe X n 0 x z y else 0) else 0)
              (fun p _ => sum_nonneg fun q _ => by split_ifs <;> first | exact hP | exact le_rfl) (mem_univ p)
            have a2 := single_le_sum (f := fun q => if p < q then (if z p = z q then pe X n 0 x z y else 0) else 0)
              (fun q _ => by split_ifs <;> first | exact hP | exact le_rfl) (mem_univ q)
            rw [if_pos hpq, if_pos h] at a2
            linarith [n2 x, n2 y]
          · linarith [m2 x h, n2 y]
          · linarith [m2 y h, n2 x]
          · have a1 := single_le_sum (f := fun r : Fin (n + 1) => ∑ e ∈ E,
                if s(cyc x z y r.castSucc, cyc x z y r.succ) = e then pe X n 0 x z y else 0)
              (fun p _ => sum_nonneg fun q _ => by split_ifs <;> first | exact hP | exact le_rfl) (mem_univ r)
            have a2 := single_le_sum (f := fun e => if s(cyc x z y r.castSucc, cyc x z y r.succ) = e then pe X n 0 x z y
              else 0) (fun q _ => by split_ifs <;> first | exact hP | exact le_rfl) hr
            simp only [if_true] at a2
            linarith [n2 x, n2 y]
        linarith
      · rw [if_neg hs] at hscale
        have : pe X n 0 x z y = 0 := by
          rcases mul_eq_zero.1 hscale.symm with h | h
          · exact absurd h hD.ne'
          · exact h
        linarith [n2 x, n2 y]
  -- sum over all sequences
  have hsum := sum_le_sum fun z (_ : z ∈ (univ : Finset (Fin n → Fin N))) => hval z
  rw [sum_sub_distrib, sum_pe, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at hsum
  have b1 : ∑ z, ∑ p, ∑ q, (if p < q then (if z p = z q then pe X n 0 x z y else 0) else 0) ≤ (n : ℝ) ^ 2 * β ^ 2 := by
    rw [sum_comm]
    calc _ ≤ ∑ p : Fin n, ∑ q : Fin n, β ^ 2 := by
          refine sum_le_sum fun p _ => ?_
          rw [sum_comm]
          refine sum_le_sum fun q _ => ?_
          by_cases hpq : p < q
          · simp only [hpq, if_true]; exact h3 p q hpq
          · simp only [hpq, if_false, sum_const_zero]; positivity
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have b2 : ∀ w, ∑ z, ∑ p, (if z p = w then pe X n 0 x z y else 0) ≤ n * β ^ 2 := by
    intro w
    rw [sum_comm]
    calc _ ≤ ∑ p : Fin n, β ^ 2 := sum_le_sum fun p _ => h1 p w
      _ = _ := by simp
  have b3 : ∑ z, ∑ r : Fin (n + 1), ∑ e ∈ E, (if s(cyc x z y r.castSucc, cyc x z y r.succ) = e then pe X n 0 x z y
      else 0) ≤ 2 * n * E.card * β ^ 2 := by
    rw [sum_comm]
    calc _ ≤ ∑ r : Fin (n + 1), ∑ e ∈ E, (if 1 ≤ r.val ∧ r.val < n then 2 * β ^ 2 else 0) := by
          refine sum_le_sum fun r _ => ?_
          rw [sum_comm]
          exact sum_le_sum fun e he => h4 r e he
      _ = (∑ r : Fin (n + 1), (if 1 ≤ r.val ∧ r.val < n then (1 : ℝ) else 0)) * (2 * E.card * β ^ 2) := by
          rw [sum_mul]
          refine sum_congr rfl fun r _ => ?_
          split_ifs <;> simp; ring
      _ ≤ n * (2 * E.card * β ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [sum_boole]
          have : (univ.filter fun r : Fin (n + 1) => 1 ≤ r.val ∧ r.val < n) ⊆ univ.erase 0 := by
            intro r hr
            refine mem_erase.2 ⟨?_, mem_univ _⟩
            rintro rfl
            simp at hr
          have h := card_le_card this
          rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
          exact_mod_cast h
      _ = _ := by ring
  simp only [sum_add_distrib] at hsum
  have hD := dprod_pos hl hk (n + 1) 0
  have hfin : mprod X 0 (n + 1) x y - ((n : ℝ) ^ 2 + 2 * n + 2 * n * E.card) * β ^ 2 ≤
      (remSeq n G A E x y).card * (dprod l k 0 (n + 1))⁻¹ := by
    refine le_trans ?_ hsum
    have := b2 x
    have := b2 y
    linarith
  calc _ ≤ dprod l k 0 (n + 1) * ((remSeq n G A E x y).card * (dprod l k 0 (n + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hfin hD.le
    _ = _ := by field_simp

end

end DenseHost.Switch
