module

public import BoundedDegree.Small.Count
public import BoundedDegree.Hypotheses
public import BoundedDegree.Stirling
public import BoundedDegree.Basic
public import BoundedDegree.Lower

@[expose] public section

/-!
# Lists of factors of small total degree: the estimate and the proof of `SmallLists`
-/

namespace BoundedDegree.Small

open Finset Equiv Filter Topology
open scoped Classical

noncomputable section

variable {N m : ℕ} {a : Fin m → ℕ}

lemma sum_doubles (hN : 0 < N) (ha : ∀ i, 0 < a i) :
    ∑ B ∈ doubles (vx : HE N a → Fin N) cl, 1 / wt cl B
      = (1 - 1 / N) * ((∑ i, (a i : ℝ)) ^ 2 - 2 * ∑ i, (a i : ℝ) + m) / 4 := by
  set f : (Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a) → Finset (Sym2 (HE N a)) :=
    fun q => {s(q.1, q.2.2.1), s(q.2.1, q.2.2.2)} with hf
  have hmaps : ∀ q ∈ data N a, f q ∈ doubles (vx : HE N a → Fin N) cl := by
    rintro ⟨x, z, y, w⟩ hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩ := mem_data.1 hq
    exact mem_doubles.2 ⟨x, y, z, w, h1, h5, h2, h6, h3, h4.symm, h7.symm, rfl⟩
  have hfib : ∀ B ∈ doubles (vx : HE N a → Fin N) cl,
      ∑ q ∈ (data N a).filter (fun q => f q = B), 1 / (((N : ℝ) * a (cl q.1)) * ((N : ℝ) * a (cl q.2.1)))
        = 4 * (1 / wt cl B) := by
    intro B hB
    obtain ⟨p, q, r, t, hpr, hqt, hXpr, hXqt, hXpq, hγpq, hγrt, rfl⟩ := mem_doubles.1 hB
    have hrt : vx r ≠ vx t := by rw [← hXpr, ← hXqt]; exact hXpq
    have hpq : p ≠ q := fun h => hXpq (by rw [h])
    have hrt' : r ≠ t := fun h => hrt (by rw [h])
    have hpt : p ≠ t := fun h => hXpq (by rw [h, ← hXqt])
    have hrq : r ≠ q := fun h => hXpq (by rw [hXpr, h])
    set q1 : Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a := ⟨p, r, q, t⟩ with hq1
    set q2 : Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a := ⟨r, p, t, q⟩ with hq2
    set q3 : Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a := ⟨q, t, p, r⟩ with hq3
    set q4 : Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a := ⟨t, q, r, p⟩ with hq4
    have e : (data N a).filter (fun d => f d = {s(p, q), s(r, t)}) = {q1, q2, q3, q4} := by
      ext ⟨x, z, y, w⟩
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hd, he⟩
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩ := mem_data.1 hd
        have m1 : s(x, y) ∈ ({s(p, q), s(r, t)} : Finset (Sym2 (HE N a))) := he ▸ mem_insert_self _ _
        have m2 : s(z, w) ∈ ({s(p, q), s(r, t)} : Finset (Sym2 (HE N a))) :=
          he ▸ mem_insert_of_mem (mem_singleton_self _)
        rw [mem_insert, mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at m1 m2
        rcases m1 with (⟨a1, a2⟩ | ⟨a1, a2⟩) | (⟨a1, a2⟩ | ⟨a1, a2⟩) <;>
          rcases m2 with (⟨b1, b2⟩ | ⟨b1, b2⟩) | (⟨b1, b2⟩ | ⟨b1, b2⟩) <;> subst x y z w <;>
          first
          | exact absurd rfl h1
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl))
          | exact Or.inr (Or.inr (Or.inr rfl))
          | (exfalso
             try simp only [← hXpr, ← hXqt] at h2
             first
             | exact hXpq h2
             | exact hXpq h2.symm)
      · intro h
        have key : ∀ x z y w : HE N a, (⟨x, z, y, w⟩ : Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a) = q1 ∨
            (⟨x, z, y, w⟩ : Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a) = q2 ∨
            (⟨x, z, y, w⟩ : Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a) = q3 ∨
            (⟨x, z, y, w⟩ : Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a) = q4 →
            (⟨x, z, y, w⟩ : Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a) ∈ data N a ∧
              f ⟨x, z, y, w⟩ = {s(p, q), s(r, t)} := by
          intro x z y w h
          simp only [hq1, hq2, hq3, hq4, Sigma.mk.injEq, heq_eq_eq] at h
          rcases h with h | h | h | h <;> obtain ⟨c1, c2, c3, c4⟩ := h <;> subst x z y w
          · exact ⟨mem_data.2 ⟨⟨hpr, hXpr⟩, ⟨hXpq, hγpq.symm⟩, hqt, hXqt, hγrt.symm⟩, rfl⟩
          · exact ⟨mem_data.2 ⟨⟨hpr.symm, hXpr.symm⟩, ⟨hrt, hγrt.symm⟩, hqt.symm, hXqt.symm, hγpq.symm⟩,
              by simp only [hf]; exact pair_comm _ _⟩
          · exact ⟨mem_data.2 ⟨⟨hqt, hXqt⟩, ⟨hXpq.symm, hγpq⟩, hpr, hXpr, hγrt⟩,
              by simp only [hf]; rw [Sym2.eq_swap, Sym2.eq_swap (a := t)]⟩
          · exact ⟨mem_data.2 ⟨⟨hqt.symm, hXqt.symm⟩, ⟨hrt.symm, hγrt⟩, hpr.symm, hXpr.symm, hγpq⟩,
              by simp only [hf]; rw [Sym2.eq_swap, Sym2.eq_swap (a := q), pair_comm]⟩
        exact key x z y w h
    have n12 : q1 ≠ q2 := fun h => hpr (Sigma.mk.inj_iff.1 h).1
    have n13 : q1 ≠ q3 := fun h => hpq (Sigma.mk.inj_iff.1 h).1
    have n14 : q1 ≠ q4 := fun h => hpt (Sigma.mk.inj_iff.1 h).1
    have n23 : q2 ≠ q3 := fun h => hrq (Sigma.mk.inj_iff.1 h).1
    have n24 : q2 ≠ q4 := fun h => hrt' (Sigma.mk.inj_iff.1 h).1
    have n34 : q3 ≠ q4 := fun h => hqt (Sigma.mk.inj_iff.1 h).1
    have hne : (s(p, q) : Sym2 (HE N a)) ≠ s(r, t) := fun h => by
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
      exacts [hpr h, hpt h]
    have hw : wt cl {s(p, q), s(r, t)} = ((N : ℝ) * a (cl p)) * ((N : ℝ) * a (cl r)) := by
      rw [wt, prod_pair hne, mce_mk hγpq, mce_mk hγrt]
      unfold mc
      rw [cellCard_eq, cellCard_eq]; push_cast; rfl
    rw [e, sum_insert (by simp [n12, n13, n14]), sum_insert (by simp [n23, n24]),
      sum_insert (by simp [n34]), sum_singleton, hw]
    have c1 : cl q = cl p := hγpq.symm
    have c2 : cl t = cl r := hγrt.symm
    simp only [hq1, hq2, hq3, hq4, c1, c2]
    ring
  have h := sum_fiberwise_of_maps_to hmaps
    (fun q => 1 / (((N : ℝ) * a (cl q.1)) * ((N : ℝ) * a (cl q.2.1))))
  rw [sum_congr rfl hfib, ← mul_sum, sum_data hN ha] at h
  linarith

/-! ## The estimate -/

/-- The sum of the expected numbers of bad events. -/
def Tsum (N : ℕ) (a : Fin m → ℕ) : ℝ :=
  ((∑ i, (a i : ℝ)) - m) / 2 + (1 - 1 / N) * ((∑ i, (a i : ℝ)) ^ 2 - 2 * ∑ i, (a i : ℝ) + m) / 4

lemma log_lists (ha : ∀ i, 0 < a i) (hm : 1 ≤ m) (heven : ∀ i, Even (N * a i))
    (hbig : 168 * (∑ i, a i) ^ 2 ≤ N) :
    0 < (lists N a univ).card ∧
      |Real.log (lists N a univ).card
          - (∑ i, Real.log (mcount (N * a i)) - N * ∑ i, Real.log (a i).factorial - Tsum N a)|
        ≤ 100 * ((∑ i, a i : ℕ) : ℝ) ^ 2 / N * Tsum N a := by
  set s := ∑ i, a i with hs
  have hs1 : 1 ≤ s := by
    have := ha ⟨0, hm⟩
    exact le_trans this (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hN : 0 < N := by
    have : 0 < s ^ 2 := pow_pos hs1 2
    omega
  have hbigR : 168 * (s : ℝ) ^ 2 ≤ N := by exact_mod_cast hbig
  have S : Setting (vx : HE N a → Fin N) cl s (N : ℝ) := by
    refine ⟨hs1, degLe_HE, ?_, fun h => ?_⟩
    · have : (0 : ℝ) ≤ (s : ℝ) ^ 2 := sq_nonneg _
      linarith
    · unfold mc
      rw [cellCard_eq]
      exact_mod_cast Nat.le_mul_of_pos_right N (ha _)
  have hmc : ∀ i, 0 < mcount (N * a i) := by
    intro i
    obtain ⟨n, hn⟩ := heven i
    have h0 : 0 < N * a i := Nat.mul_pos hN (ha i)
    have e : N * a i = 2 * n := by omega
    rw [e]
    exact OneFactorizations.Entropy.card_matchings_pos (by omega)
  have hconf : (conf (cl : HE N a → Fin m)).card = ∏ i, mcount (N * a i) := card_conf_HE
  have hne : (conf (cl : HE N a → Fin m)).Nonempty :=
    card_pos.1 (by rw [hconf]; exact prod_pos fun i _ => hmc i)
  obtain ⟨hpos, hlog⟩ := log_prob_simple S hbigR (by exact_mod_cast hN) hne
  have hsum : ∑ B ∈ loops (vx : HE N a → Fin N) cl ∪ doubles vx cl, 1 / wt cl B = Tsum N a := by
    rw [sum_union disjoint_loops_doubles, sum_loops hN ha, sum_doubles hN ha, sum_sub_distrib]
    unfold Tsum
    simp
  have hsimple : (avoid cl (loops (vx : HE N a → Fin N) cl ∪ doubles vx cl)).card
      = (lists N a univ).card * ∏ i, (a i).factorial ^ N := card_simple
  rw [hsum, hsimple] at hlog
  rw [hsimple] at hpos
  have hfac : 0 < ∏ i, (a i).factorial ^ N := prod_pos fun i _ => pow_pos (Nat.factorial_pos _) _
  have hlists : 0 < (lists N a univ).card := Nat.pos_of_mul_pos_right hpos
  refine ⟨hlists, ?_⟩
  have e1 : Real.log (((lists N a univ).card * ∏ i, (a i).factorial ^ N : ℕ) : ℝ)
      = Real.log (lists N a univ).card + N * ∑ i, Real.log (a i).factorial := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hlists.ne') (by exact_mod_cast hfac.ne'),
      Nat.cast_prod, Real.log_prod (fun i _ => by
        exact_mod_cast (pow_pos (Nat.factorial_pos (a i)) N).ne'), mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Nat.cast_pow, Real.log_pow]
  have e2 : Real.log (conf (cl : HE N a → Fin m)).card = ∑ i, Real.log (mcount (N * a i)) := by
    rw [hconf, Nat.cast_prod, Real.log_prod fun i _ => by exact_mod_cast (hmc i).ne']
  rw [e1, e2] at hlog
  refine le_of_eq_of_le ?_ hlog
  congr 1
  ring

/-! ## Stirling for the matchings -/

lemma log_mcount {M : ℕ} (hM : 0 < M) (he : Even M) :
    |Real.log (mcount M) - (Real.log 2 / 2 + (M / 2 : ℝ) * (Real.log M - 1))| ≤ 1 / M := by
  obtain ⟨n, hn⟩ := he
  have e : M = 2 * n := by omega
  have hn0 : 0 < n := by omega
  subst e
  have h := OneFactorizations.Entropy.card_matchings_mul hn0
  have hc := OneFactorizations.Entropy.card_matchings_pos hn0
  change mcount (2 * n) * (2 ^ n * n.factorial) = (2 * n).factorial at h
  change 0 < mcount (2 * n) at hc
  have hR : (mcount (2 * n) : ℝ) * (2 ^ n * n.factorial) = (2 * n).factorial := by exact_mod_cast h
  have hlog := congrArg Real.log hR
  have h1 : (mcount (2 * n) : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Real.log_mul h1 (mul_ne_zero (by positivity) h2), Real.log_mul (by positivity) h2, Real.log_pow,
    log_factorial_eq hn0, log_factorial_eq (by omega : 0 < 2 * n)] at hlog
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have c : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  rw [c] at hlog ⊢
  have l1 : Real.log (2 * (2 * (n : ℝ))) = Real.log 2 + Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
  have l2 : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n := Real.log_mul two_ne_zero hnR.ne'
  rw [l1, l2] at hlog
  have key : Real.log (mcount (2 * n)) - (Real.log 2 / 2 + 2 * (n : ℝ) / 2 * (Real.log (2 * n) - 1))
      = stirErr (2 * n) - stirErr n := by
    rw [l2]; linear_combination hlog
  rw [key]
  have a1 := stirErr_le (by omega : 0 < 2 * n)
  have a2 := stirErr_le hn0
  have b1 := le_stirErr (by omega : 0 < 2 * n)
  have b2 := le_stirErr hn0
  rw [c] at a1 b1
  have p1 : (0 : ℝ) ≤ stirErr (2 * n) := le_trans (by positivity) b1
  have p2 : (0 : ℝ) ≤ stirErr n := le_trans (by positivity) b2
  have q1 : (1 : ℝ) / (12 * (2 * n)) ≤ 1 / (2 * n) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have q2 : (1 : ℝ) / (12 * n) ≤ 1 / (2 * n) := one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-! ## The falling factorial -/

lemma log_one_sub_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have h1 : 0 < 1 - x := by linarith
  have l1 := Real.log_le_sub_one_of_pos h1
  have l2 := Real.one_sub_inv_le_log_of_pos h1
  have l3 : -x - 2 * x ^ 2 ≤ 1 - (1 - x)⁻¹ := by
    have : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ h1]
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
    linarith
  have := sq_nonneg x
  rw [abs_le]
  constructor <;> linarith

lemma log_descFactorial {D s : ℕ} (h : 2 * s ≤ D) (hD : 0 < D) :
    |Real.log D.factorial - Real.log (D - s).factorial - (s * Real.log D - (s : ℝ) * (s - 1) / (2 * D))|
      ≤ 2 * (s : ℝ) ^ 3 / D ^ 2 := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hstep : ∀ k ≤ s, |Real.log D.factorial - Real.log (D - k).factorial
      - (k * Real.log D - (k : ℝ) * (k - 1) / (2 * D))| ≤ 2 * (k : ℝ) * (s : ℝ) ^ 2 / D ^ 2 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hkD : k < D := by omega
      have e1 : (D - k).factorial = (D - k) * (D - (k + 1)).factorial := by
        have : D - k = (D - (k + 1)) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hpos : (0 : ℝ) < (D : ℝ) - k := by
        have : (k : ℝ) < D := by exact_mod_cast hkD
        linarith
      have e2 : Real.log (D - k).factorial = Real.log ((D : ℝ) - k) + Real.log (D - (k + 1)).factorial := by
        rw [e1, Nat.cast_mul, Nat.cast_sub hkD.le,
          Real.log_mul hpos.ne' (by exact_mod_cast Nat.factorial_ne_zero _)]
      set x : ℝ := k / D with hx
      have hx0 : 0 ≤ x := by positivity
      have hxh : x ≤ 1 / 2 := by
        rw [hx, div_le_iff₀ hDR]
        have : (2 : ℝ) * k ≤ D := by exact_mod_cast (show 2 * k ≤ D by omega)
        linarith
      have e3 : Real.log ((D : ℝ) - k) = Real.log D + Real.log (1 - x) := by
        have : (D : ℝ) - k = D * (1 - x) := by rw [hx]; field_simp
        rw [this, Real.log_mul hDR.ne' (by linarith : (1 : ℝ) - x ≠ 0)]
      have hl := log_one_sub_two hx0 hxh
      have hx2 : 2 * x ^ 2 ≤ 2 * (s : ℝ) ^ 2 / D ^ 2 := by
        rw [hx, div_pow, mul_div_assoc]
        have : (k : ℝ) ≤ s := by exact_mod_cast (show k ≤ s by omega)
        gcongr
      have key : Real.log D.factorial - Real.log (D - (k + 1)).factorial
            - (((k + 1 : ℕ) : ℝ) * Real.log D - ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / (2 * D))
          = (Real.log D.factorial - Real.log (D - k).factorial - (k * Real.log D - (k : ℝ) * (k - 1) / (2 * D)))
            + (Real.log (1 - x) + x) := by
        rw [e2, e3, hx]; push_cast; field_simp; ring
      rw [key]
      refine (abs_add_le _ _).trans ((add_le_add ih' (hl.trans hx2)).trans (le_of_eq ?_))
      push_cast; ring
  have := hstep s le_rfl
  refine this.trans (le_of_eq ?_)
  ring

/-- `log (D - s)` expanded. -/
lemma mul_log_sub {D s : ℕ} (h : 2 * s ≤ D) (hD : 0 < D) :
    |((D : ℝ) - s) * Real.log ((D : ℝ) - s) - (((D : ℝ) - s) * Real.log D - s + (s : ℝ) ^ 2 / (2 * D))|
      ≤ 3 * (s : ℝ) ^ 3 / D ^ 2 := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hs : (2 : ℝ) * s ≤ D := by exact_mod_cast h
  set x : ℝ := s / D with hx
  have hx0 : 0 ≤ x := by positivity
  have hxh : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ hDR]; linarith
  have hDs : (D : ℝ) - s = D * (1 - x) := by rw [hx]; field_simp
  have e : Real.log ((D : ℝ) - s) = Real.log D + Real.log (1 - x) := by
    rw [hDs, Real.log_mul hDR.ne' (by linarith : (1 : ℝ) - x ≠ 0)]
  have hl := log_one_sub_two hx0 hxh
  have key : ((D : ℝ) - s) * Real.log ((D : ℝ) - s) - (((D : ℝ) - s) * Real.log D - s + (s : ℝ) ^ 2 / (2 * D))
      = ((D : ℝ) - s) * (Real.log (1 - x) + x) + (s : ℝ) ^ 2 / (2 * D) := by
    rw [e, hx]; field_simp; ring
  have key2 : ((D : ℝ) - s) * (Real.log (1 - x) + x) + (s : ℝ) ^ 2 / (2 * D)
      = ((D : ℝ) - s) * (Real.log (1 - x) + x + x ^ 2 / 2) + (s : ℝ) ^ 3 / (2 * D ^ 2) := by
    rw [hx]; field_simp; ring
  rw [key, key2]
  -- third order
  have h3 : |Real.log (1 - x) + x + x ^ 2 / 2| ≤ 2 * x ^ 3 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; linarith) 2
    rw [abs_of_nonneg hx0] at h
    have e2 : ∑ i ∈ range 2, x ^ (i + 1) / ((i : ℝ) + 1) = x + x ^ 2 / 2 := by
      rw [sum_range_succ, sum_range_one]; norm_num
    rw [e2] at h
    have e3 : Real.log (1 - x) + x + x ^ 2 / 2 = x + x ^ 2 / 2 + Real.log (1 - x) := by ring
    rw [e3]
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ x ^ 3 * (1 - 2 * x) := mul_nonneg (pow_nonneg hx0 3) (by linarith)
    have e5 : x ^ (2 + 1) = x ^ 3 := by norm_num
    rw [e5]
    nlinarith [this]
  have hDs0 : 0 ≤ (D : ℝ) - s := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hDsD : (D : ℝ) - s ≤ D := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have t1 : |((D : ℝ) - s) * (Real.log (1 - x) + x + x ^ 2 / 2)| ≤ D * (2 * x ^ 3) := by
    rw [abs_mul, abs_of_nonneg hDs0]
    exact mul_le_mul hDsD h3 (abs_nonneg _) hDR.le
  have t2 : D * (2 * x ^ 3) = 2 * (s : ℝ) ^ 3 / D ^ 2 := by rw [hx]; field_simp
  have t3 : (0 : ℝ) ≤ (s : ℝ) ^ 3 / (2 * D ^ 2) := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg t3]
  refine (add_le_add (t1.trans_eq t2) le_rfl).trans ?_
  have e4 : (s : ℝ) ^ 3 / (2 * D ^ 2) = (s : ℝ) ^ 3 / D ^ 2 / 2 := by ring
  have e5 : (0 : ℝ) ≤ (s : ℝ) ^ 3 / D ^ 2 := by positivity
  rw [e4, mul_div_assoc, mul_div_assoc]
  linarith

lemma log_pred {N : ℕ} (h : 2 ≤ N) :
    |Real.log ((N - 1 : ℕ) : ℝ) - (Real.log N - 1 / N)| ≤ 2 / (N : ℝ) ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast h
  have hx : (1 : ℝ) / N ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
  have e : ((N - 1 : ℕ) : ℝ) = N * (1 - 1 / N) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
  rw [e, Real.log_mul hN.ne' (by linarith : (1 : ℝ) - 1 / N ≠ 0)]
  have hl := log_one_sub_two (x := 1 / N) (by positivity) hx
  have e2 : Real.log N + Real.log (1 - 1 / N) - (Real.log N - 1 / N) = Real.log (1 - 1 / N) + 1 / N := by ring
  rw [e2]
  refine hl.trans_eq ?_
  ring

/-! ## The comparison with `B(N-1, s) Φ` -/

lemma log_W (N s : ℕ) : Real.log (W N s) = N * (Real.log s.factorial - s / 2 * Real.log s) := by
  unfold W
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h
    simp
  have hs : (0 : ℝ) < s := by exact_mod_cast h
  rw [Real.log_pow, Real.log_div (by exact_mod_cast s.factorial_ne_zero)
    (Real.rpow_pos_of_pos hs _).ne', Real.log_rpow hs]

lemma log_cc : Real.log cc = Real.log 2 / 2 + 1 / 4 := by
  unfold cc
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_sqrt zero_le_two, Real.log_exp]

lemma log_Bf_phiJ (hm : 1 ≤ m) (N : ℕ) :
    Real.log (Bf N (N - 1) (∑ i, a i) * phiJ N a univ)
      = m * Real.log cc + Real.log (W N (N - 1)) - Real.log (W N (N - 1 - ∑ i, a i))
        - ∑ i, Real.log (W N (a i)) := by
  have hcc := cc_pos
  have hp : 0 < ∏ i, W N (a i) := prod_pos fun i _ => W_pos N (a i)
  have e : sdeg a univ = ∑ i, a i := rfl
  have h1 : Real.log (Bf N (N - 1) (∑ i, a i)) = Real.log cc + Real.log (W N (N - 1))
      - (Real.log (W N (∑ i, a i)) + Real.log (W N (N - 1 - ∑ i, a i))) := by
    unfold Bf
    rw [Real.log_div (mul_pos hcc (W_pos _ _)).ne' (mul_pos (W_pos _ _) (W_pos _ _)).ne',
      Real.log_mul hcc.ne' (W_pos _ _).ne', Real.log_mul (W_pos _ _).ne' (W_pos _ _).ne']
  have h2 : Real.log (phiJ N a univ) = ((m - 1 : ℕ) : ℝ) * Real.log cc + Real.log (W N (∑ i, a i))
      - ∑ i, Real.log (W N (a i)) := by
    unfold phiJ
    rw [e, card_univ, Fintype.card_fin, Real.log_div (mul_pos (pow_pos hcc _) (W_pos _ _)).ne' hp.ne',
      Real.log_mul (pow_pos hcc _).ne' (W_pos _ _).ne', Real.log_pow,
      Real.log_prod fun i _ => (W_pos N (a i)).ne']
  rw [Real.log_mul (Bf_pos _ _ _).ne' (phiJ_pos _ _ _).ne', h1, h2, Nat.cast_sub hm]
  push_cast
  ring

set_option maxHeartbeats 2000000 in
/-- **Corollary V.4**, quantitative form. -/
theorem lists_estimate (ha : ∀ i, 0 < a i) (hm : 1 ≤ m) (heven : ∀ i, Even (N * a i))
    (hbig : 168 * (∑ i, a i) ^ 2 ≤ N) (hN : 4 ≤ N) :
    0 < (lists N a univ).card ∧
      |Real.log (lists N a univ).card - Real.log (Bf N (N - 1) (∑ i, a i) * phiJ N a univ)|
        ≤ 100 * ((∑ i, a i : ℕ) : ℝ) ^ 4 / N := by
  obtain ⟨hpos, hest⟩ := log_lists ha hm heven hbig
  refine ⟨hpos, ?_⟩
  set s := ∑ i, a i with hs
  have hms : m ≤ s := by
    have := sum_le_sum (s := univ) (f := fun _ : Fin m => 1) (g := a) fun i _ => ha i
    simpa [hs] using this
  have hs1 : 1 ≤ s := le_trans hm hms
  have hsR : (∑ i, (a i : ℝ)) = s := by rw [hs]; push_cast; rfl
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2s : 2 * s ≤ N - 1 := by
    have : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
    omega
  have hD : 0 < N - 1 := by omega
  have hDR : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hD0 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hD
  have hDN : (N : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    rw [hDR]; linarith
  have hsub : ((N - 1 - s : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) - s := by rw [Nat.cast_sub (by omega)]
  set D : ℕ := N - 1 with hDdef
  -- Stirling for the cells
  set η : ℝ := ∑ i, (Real.log (mcount (N * a i))
    - (Real.log 2 / 2 + ((N * a i : ℕ) / 2 : ℝ) * (Real.log (N * a i : ℕ) - 1))) with hη
  have hηle : |η| ≤ s / N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i ∈ (univ : Finset (Fin m)), |Real.log (mcount (N * a i))
        - (Real.log 2 / 2 + ((N * a i : ℕ) / 2 : ℝ) * (Real.log (N * a i : ℕ) - 1))| ≤ 1 / (N : ℝ) := by
      intro i _
      refine (log_mcount (Nat.mul_pos (by omega) (ha i)) (heven i)).trans ?_
      exact one_div_le_one_div_of_le hNR (by exact_mod_cast Nat.le_mul_of_pos_right N (ha i))
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hms) hNR.le
  have hsumcells : ∑ i, Real.log (mcount (N * a i))
      = η + m * (Real.log 2 / 2) + (N : ℝ) / 2 * s * (Real.log N - 1)
        + (N : ℝ) * ∑ i, (a i : ℝ) / 2 * Real.log (a i) := by
    have e : ∀ i, ((N * a i : ℕ) / 2 : ℝ) * (Real.log (N * a i : ℕ) - 1)
        = (N : ℝ) / 2 * (Real.log N - 1) * a i + N * ((a i : ℝ) / 2 * Real.log (a i)) := by
      intro i
      have h1 : (a i : ℝ) ≠ 0 := by exact_mod_cast (ha i).ne'
      rw [Nat.cast_mul, Real.log_mul hNR.ne' h1]; ring
    rw [hη, sum_sub_distrib, sum_add_distrib, sum_congr rfl fun i _ => e i, sum_add_distrib, ← mul_sum,
      ← mul_sum, hsR, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hW : ∑ i, Real.log (W N (a i))
      = (N : ℝ) * ∑ i, Real.log (a i).factorial - (N : ℝ) * ∑ i, (a i : ℝ) / 2 * Real.log (a i) := by
    simp only [log_W]
    rw [← mul_sum, sum_sub_distrib, mul_sub]
  -- the falling factorial
  have f1 := log_descFactorial h2s hD
  have f2 := mul_log_sub h2s hD
  have f3 := log_pred (show 2 ≤ N by omega)
  rw [← hDdef] at f3
  set e1 : ℝ := Real.log D.factorial - Real.log (D - s).factorial
    - (s * Real.log D - (s : ℝ) * (s - 1) / (2 * D)) with he1
  set e2 : ℝ := ((D : ℝ) - s) * Real.log ((D : ℝ) - s)
    - (((D : ℝ) - s) * Real.log D - s + (s : ℝ) ^ 2 / (2 * D)) with he2
  set e3 : ℝ := Real.log D - (Real.log N - 1 / N) with he3
  set T := Tsum N a with hT
  set r : ℝ := Real.log (lists N a univ).card
    - (∑ i, Real.log (mcount (N * a i)) - N * ∑ i, Real.log (a i).factorial - T) with hr
  have hTv : T = ((s : ℝ) - m) / 2 + (1 - 1 / N) * ((s : ℝ) ^ 2 - 2 * s + m) / 4 := by
    rw [hT]; unfold Tsum; rw [hsR]
  -- the identity
  have key : Real.log (lists N a univ).card - Real.log (Bf N D s * phiJ N a univ)
      = r + η - N * e1 - N / 2 * e2 + (N : ℝ) * s / 2 * (-e3)
        + ((s : ℝ) ^ 2 - 2 * s + m) / (4 * N) - (N : ℝ) * ((2 : ℝ) * s - s ^ 2) / (4 * D)
        + ((2 : ℝ) * s - s ^ 2) / 4 := by
    have hB := log_Bf_phiJ (a := a) hm N
    rw [← hs, ← hDdef] at hB
    rw [hB, log_W, log_W, hW, hsub, log_cc]
    have h1 : Real.log (lists N a univ).card
        = r + (∑ i, Real.log (mcount (N * a i)) - N * ∑ i, Real.log (a i).factorial - T) := by rw [hr]; ring
    rw [h1, hsumcells, hTv]
    have g1 : Real.log D.factorial - Real.log (D - s).factorial
        = e1 + (s * Real.log D - (s : ℝ) * (s - 1) / (2 * D)) := by rw [he1]; ring
    have g2 : ((D : ℝ) - s) * Real.log ((D : ℝ) - s)
        = e2 + (((D : ℝ) - s) * Real.log D - s + (s : ℝ) ^ 2 / (2 * D)) := by rw [he2]; ring
    have g3 : Real.log D = e3 + (Real.log N - 1 / N) := by rw [he3]; ring
    have g4 : Real.log D.factorial
        = Real.log (D - s).factorial + (e1 + (s * Real.log D - (s : ℝ) * (s - 1) / (2 * D))) := by
      rw [← g1]; ring
    have g5 : (N : ℝ) * (Real.log (D - s).factorial - ((D : ℝ) - s) / 2 * Real.log ((D : ℝ) - s))
        = (N : ℝ) * Real.log (D - s).factorial - N / 2 * (((D : ℝ) - s) * Real.log ((D : ℝ) - s)) := by ring
    rw [g5, g2, g4, g3]
    have hD' : (D : ℝ) ≠ 0 := hD0.ne'
    have hN' : (N : ℝ) ≠ 0 := hNR.ne'
    field_simp
    ring
  rw [key]
  -- the error terms
  have hs4 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hmR : (m : ℝ) ≤ s := by exact_mod_cast hms
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have p2 : (s : ℝ) ≤ s ^ 4 := le_self_pow₀ hs4 (by norm_num)
  have p3 : (s : ℝ) ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs4 (by norm_num)
  have p4 : (s : ℝ) ^ 3 ≤ s ^ 4 := pow_le_pow_right₀ hs4 (by norm_num)
  set u : ℝ := (s : ℝ) ^ 4 / N with hu
  have hu0 : 0 ≤ u := by positivity
  have small : ∀ x : ℝ, x ≤ (s : ℝ) ^ 4 → x / N ≤ u := fun x hx => div_le_div_of_nonneg_right hx hNR.le
  have b_r : |r| ≤ 60 * u := by
    refine hest.trans ?_
    have h1 : 0 ≤ T := by
      rw [hTv]
      have a1 : 0 ≤ (1 : ℝ) - 1 / N := by
        have : (1 : ℝ) / N ≤ 1 := by
          rw [div_le_one hNR]; exact_mod_cast (show 1 ≤ N by omega)
        linarith
      have a2 : 0 ≤ (s : ℝ) ^ 2 - 2 * s + m := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [sq_nonneg ((s : ℝ) - 1)]
      have a3 := mul_nonneg a1 a2
      linarith
    have h2 : T ≤ 3 / 5 * (s : ℝ) ^ 2 := by
      rw [hTv]
      have a1 : (1 - 1 / (N : ℝ)) * ((s : ℝ) ^ 2 - 2 * s + m) ≤ 1 * ((s : ℝ) ^ 2 - s) := by
        have a2 : 0 ≤ (s : ℝ) ^ 2 - 2 * s + m := by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          nlinarith [sq_nonneg ((s : ℝ) - 1)]
        have a3 : (1 : ℝ) - 1 / N ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / N := by positivity
          linarith
        have a4 : (m : ℝ) ≤ s := hmR
        exact mul_le_mul a3 (by linarith) a2 zero_le_one
      have : (s : ℝ) ≤ s ^ 2 := le_self_pow₀ hs4 two_ne_zero
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 100 * (s : ℝ) ^ 2 / N by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [hu]; ring
  have b_η : |η| ≤ u := hηle.trans (small _ p2)
  have b_1 : |(N : ℝ) * e1| ≤ 8 * u := by
    rw [abs_mul, abs_of_pos hNR]
    refine (mul_le_mul_of_nonneg_left f1 hNR.le).trans ?_
    have h1 : 2 * (s : ℝ) ^ 3 / (D : ℝ) ^ 2 ≤ 2 * (s : ℝ) ^ 3 / ((N : ℝ) / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hDN 2)
    refine (mul_le_mul_of_nonneg_left h1 hNR.le).trans ?_
    have e : (N : ℝ) * (2 * (s : ℝ) ^ 3 / ((N : ℝ) / 2) ^ 2) = 8 * ((s : ℝ) ^ 3 / N) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (small _ p4) (by norm_num)
  have b_2 : |(N : ℝ) / 2 * e2| ≤ 6 * u := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < N / 2)]
    refine (mul_le_mul_of_nonneg_left f2 (by positivity)).trans ?_
    have h1 : 3 * (s : ℝ) ^ 3 / (D : ℝ) ^ 2 ≤ 3 * (s : ℝ) ^ 3 / ((N : ℝ) / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hDN 2)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have e : (N : ℝ) / 2 * (3 * (s : ℝ) ^ 3 / ((N : ℝ) / 2) ^ 2) = 6 * ((s : ℝ) ^ 3 / N) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (small _ p4) (by norm_num)
  have b_3 : |(N : ℝ) * s / 2 * (-e3)| ≤ u := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N * s / 2)]
    refine (mul_le_mul_of_nonneg_left f3 (by positivity)).trans ?_
    have e : (N : ℝ) * s / 2 * (2 / (N : ℝ) ^ 2) = s / N := by field_simp
    rw [e]
    exact small _ p2
  have b_4 : |((s : ℝ) ^ 2 - 2 * s + m) / (4 * N)| ≤ u := by
    have a2 : 0 ≤ (s : ℝ) ^ 2 - 2 * s + m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [sq_nonneg ((s : ℝ) - 1)]
    rw [abs_of_nonneg (div_nonneg a2 (by positivity))]
    refine le_trans ?_ (small _ p3)
    exact div_le_div₀ (sq_nonneg _) (by linarith) hNR (by linarith)
  have b_5 : |((2 : ℝ) * s - s ^ 2) / 4 - (N : ℝ) * ((2 : ℝ) * s - s ^ 2) / (4 * D)| ≤ 2 * u := by
    have e : ((2 : ℝ) * s - s ^ 2) / 4 - (N : ℝ) * ((2 : ℝ) * s - s ^ 2) / (4 * D)
        = -(((2 : ℝ) * s - s ^ 2) / (4 * D)) := by
      have hD' : (D : ℝ) ≠ 0 := hD0.ne'
      have : (N : ℝ) = D + 1 := by rw [hDR]; ring
      rw [this]; field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * D)]
    have h1 : |(2 : ℝ) * s - s ^ 2| ≤ 2 * (s : ℝ) ^ 2 := by
      have : (s : ℝ) ≤ s ^ 2 := le_self_pow₀ hs4 two_ne_zero
      rw [abs_le]; constructor <;> linarith [sq_nonneg (s : ℝ)]
    have h2 : |(2 : ℝ) * s - s ^ 2| / (4 * D) ≤ 2 * (s : ℝ) ^ 2 / (2 * N) :=
      div_le_div₀ (by positivity) h1 (by positivity) (by linarith)
    refine h2.trans ?_
    have e2' : 2 * (s : ℝ) ^ 2 / (2 * N) = (s : ℝ) ^ 2 / N := by ring
    rw [e2']
    have := small _ p3
    linarith
  have htot : 100 * (s : ℝ) ^ 4 / N = 100 * u := by rw [hu]; ring
  rw [htot]
  have A := abs_le.1 b_r
  have B := abs_le.1 b_η
  have C1 := abs_le.1 b_1
  have C2 := abs_le.1 b_2
  have C3 := abs_le.1 b_3
  have C4 := abs_le.1 b_4
  have C5 := abs_le.1 b_5
  rw [abs_le]
  constructor <;> linarith [A.1, A.2, B.1, B.2, C1.1, C1.2, C2.1, C2.2, C3.1, C3.2, C4.1, C4.2, C5.1, C5.2]

/-! ## `SmallLists` -/

/-- A total degree `≤ 4b` is small compared with `N`. -/
theorem eventually_small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ ∀ s : ℕ, s ≤ 4 * bN N → 168 * s ^ 2 ≤ N ∧ 100 * (s : ℝ) ^ 4 / N ≤ δ := by
  have htend : Tendsto (fun N : ℕ => 25600 * (N : ℝ) ^ (-(49 / 50 : ℝ))) atTop (𝓝 (25600 * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at htend
  have hsm : Tendsto (fun N : ℕ => 2688 * (N : ℝ) ^ (-(99 / 100 : ℝ))) atTop (𝓝 (2688 * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at hsm
  filter_upwards [htend.eventually (ge_mem_nhds hδ), hsm.eventually (ge_mem_nhds one_pos),
    eventually_ge_atTop 4] with N h1 h2 h4
  refine ⟨h4, fun s hsize => ?_⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : (bN N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (Real.rpow_nonneg hNR.le _)
  have hsR : (s : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 200) := by
    have : (s : ℝ) ≤ 4 * bN N := by exact_mod_cast hsize
    linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hpow : ∀ k : ℕ, (s : ℝ) ^ k ≤ 4 ^ k * (N : ℝ) ^ ((k : ℝ) / 200) := by
    intro k
    refine (pow_le_pow_left₀ hs0 hsR k).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 200)), ← Real.rpow_mul hNR.le]
    congr 2
    ring
  have hdiv : ∀ k : ℕ, ∀ c : ℝ, (k : ℝ) / 200 - 1 = c → (s : ℝ) ^ k / N ≤ 4 ^ k * (N : ℝ) ^ c := by
    intro k c hc
    rw [div_le_iff₀ hNR, mul_assoc]
    nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNR, ← hc, sub_add_cancel]
    exact hpow k
  constructor
  · have h := hdiv 2 (-(99 / 100)) (by norm_num)
    have h' : 168 * ((s : ℝ) ^ 2 / N) ≤ 1 := by
      refine le_trans ?_ h2
      have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 168 by norm_num)
      refine this.trans_eq ?_
      ring
    rw [← mul_div_assoc, div_le_one hNR] at h'
    exact_mod_cast h'
  · refine le_trans ?_ h1
    have h := hdiv 4 (-(49 / 50)) (by norm_num)
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 100)).trans_eq ?_
    ring

/-- **The hypothesis `SmallLists` holds.** -/
theorem smallLists : SmallLists := by
  intro Δ ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_small (min (ε / 2) 1) (lt_min (by positivity) one_pos))
  refine ⟨N₀, fun N hN n σ hn hσ _ heven hsize => ?_⟩
  obtain ⟨h4, hsm⟩ := hN₀ N hN
  have hsum : (∑ _i : Fin n, σ : ℕ) = n * σ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  set s := n * σ with hs
  obtain ⟨hbig, herr⟩ := hsm s hsize
  have hest := lists_estimate (N := N) (a := cst n σ) (fun _ => hσ) hn (fun _ => heven)
    (by change 168 * (∑ _i : Fin n, σ) ^ 2 ≤ N; rw [hsum]; exact hbig) h4
  obtain ⟨hpos, hlog⟩ := hest
  have e : (∑ i : Fin n, cst n σ i) = s := hsum
  rw [e] at hlog
  set L : ℝ := ((lists N (cst n σ) univ).card : ℝ) with hL
  set P : ℝ := Bf N (N - 1) s * phiJ N (cst n σ) univ with hP
  have hLpos : 0 < L := by rw [hL]; exact_mod_cast hpos
  have hPpos : 0 < P := mul_pos (Bf_pos _ _ _) (phiJ_pos _ _ _)
  have h3 : |Real.log (L / P)| ≤ min (ε / 2) 1 := by
    rw [Real.log_div hLpos.ne' hPpos.ne']
    exact hlog.trans herr
  have h5 := Real.abs_exp_sub_one_le (h3.trans (min_le_right _ _))
  rw [Real.exp_log (div_pos hLpos hPpos)] at h5
  refine h5.trans ?_
  have := h3.trans (min_le_left _ _)
  linarith

end

end BoundedDegree.Small
