module

public import TwoFactorizations.ZeroDisc

/-!
# Algebraic Gaussian moments needed for the identity

`Σ_F ∏_{e ∈ F} w_e` as a moment (`sum_twoFactors`), by computing in `ℂ[x] ⧸ (x_v³)`.
-/

@[expose] public section

namespace TwoFactorizations

open Finset MvPolynomial
open OneFactorizations (regs)
open OneFactorizations.ClusterExpansion (haf Qf sz ex fct ind)
open scoped Classical

noncomputable section

variable {N : ℕ}

lemma ex_apply (n : Fin N → ℕ) (a : Fin N) : ex n a = n a := by simp [ex]

lemma degree_ex (n : Fin N → ℕ) : (ex n).degree = sz n := by
  rw [Finsupp.degree_eq_sum]; simp [sz, ex_apply]

lemma fct_ne_zero (n : Fin N → ℕ) : fct n ≠ 0 :=
  prod_ne_zero_iff.2 fun a _ => by exact_mod_cast (n a).factorial_ne_zero

lemma Qf_hom (W : Fin N → Fin N → ℂ) : (Qf W).IsHomogeneous 2 := by
  unfold Qf
  refine IsHomogeneous.sum _ _ _ fun a _ => IsHomogeneous.sum _ _ _ fun b _ => ?_
  exact ((isHomogeneous_X ℂ a).mul (isHomogeneous_X ℂ b)).C_mul _

lemma coeff_Qf_pow (W : Fin N → Fin N → ℂ) (i : ℕ) (n : Fin N → ℕ) :
    (Qf W ^ i).coeff (ex n) = if sz n = 2 * i then (i.factorial : ℂ) * haf W n / fct n else 0 := by
  split_ifs with h
  · have h2 : sz n % 2 = 0 := by omega
    have h3 : sz n / 2 = i := by omega
    have hi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    have := fct_ne_zero n
    rw [haf, if_pos h2, h3]
    field_simp
  · refine ((Qf_hom W).pow i).coeff_eq_zero ?_
    rwa [degree_ex]

/-- `haf (A + B)` is the binomial convolution of the two. -/
lemma haf_add (A B : Fin N → Fin N → ℂ) (m : Fin N → ℕ) :
    haf (fun a b => A a b + B a b) m =
      ∑ n ∈ Fintype.piFinset (fun a => range (m a + 1)),
        (∏ a, ((m a).choose (n a) : ℂ)) * haf A n * haf B (m - n) := by
  have hle : ∀ n ∈ Fintype.piFinset (fun a => range (m a + 1)), ∀ a, n a ≤ m a := by
    intro n hn a
    have := mem_range.1 (Fintype.mem_piFinset.1 hn a)
    omega
  have hsz : ∀ n ∈ Fintype.piFinset (fun a => range (m a + 1)), sz n + sz (m - n) = sz m := by
    intro n hn
    unfold sz
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by
      have := hle n hn a
      simp only [Pi.sub_apply]; omega
  by_cases hpar : sz m % 2 = 0
  swap
  · rw [haf, if_neg hpar]
    symm
    refine sum_eq_zero fun n hn => ?_
    have := hsz n hn
    by_cases h : sz n % 2 = 0
    · have : haf B (m - n) = 0 := by rw [haf, if_neg (by omega)]
      rw [this, mul_zero]
    · have : haf A n = 0 := by rw [haf, if_neg h]
      rw [this, mul_zero, zero_mul]
  set r := sz m / 2 with hr
  have hsm : sz m = 2 * r := by omega
  have hQ : Qf (fun a b => A a b + B a b) = Qf A + Qf B := by
    unfold Qf
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [add_div, map_add, add_mul]
  have hco : ∀ i ∈ range (r + 1), (Qf A ^ i * Qf B ^ (r - i)).coeff (ex m) =
      ∑ n ∈ Fintype.piFinset (fun a => range (m a + 1)),
        (Qf A ^ i).coeff (ex n) * (Qf B ^ (r - i)).coeff (ex (m - n)) := by
    intro i _
    rw [coeff_mul]
    refine sum_bij' (fun x _ => fun a => x.1 a) (fun n _ => (ex n, ex (m - n))) (fun x hx => ?_)
      (fun n hn => ?_) (fun x hx => ?_) (fun n hn => ?_) (fun x hx => ?_)
    · rw [HasAntidiagonal.mem_antidiagonal] at hx
      refine Fintype.mem_piFinset.2 fun a => mem_range.2 ?_
      have := DFunLike.congr_fun hx a
      simp only [Finsupp.add_apply, ex_apply] at this
      omega
    · rw [HasAntidiagonal.mem_antidiagonal]
      ext a
      have := hle n hn a
      simp only [Finsupp.add_apply, ex_apply, Pi.sub_apply]; omega
    · rw [HasAntidiagonal.mem_antidiagonal] at hx
      refine Prod.ext (Finsupp.ext fun a => by simp [ex_apply]) (Finsupp.ext fun a => ?_)
      have := DFunLike.congr_fun hx a
      simp only [Finsupp.add_apply, ex_apply] at this
      simp only [ex_apply, Pi.sub_apply]; omega
    · funext a; simp [ex_apply]
    · rw [HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : ex (fun a => x.1 a) = x.1 := Finsupp.ext fun a => by simp [ex_apply]
      have h2 : ex (m - fun a => x.1 a) = x.2 := by
        ext a
        have := DFunLike.congr_fun hx a
        simp only [Finsupp.add_apply, ex_apply] at this
        simp only [ex_apply, Pi.sub_apply]; omega
      rw [h1, h2]
  rw [haf, if_pos hpar, ← hr, hQ, add_pow, coeff_sum]
  have hterm : ∀ i ∈ range (r + 1), (Qf A ^ i * Qf B ^ (r - i) * (r.choose i : MvPolynomial (Fin N) ℂ)).coeff
        (ex m) = ∑ n ∈ Fintype.piFinset (fun a => range (m a + 1)),
          (r.choose i : ℂ) * ((Qf A ^ i).coeff (ex n) * (Qf B ^ (r - i)).coeff (ex (m - n))) := by
    intro i hi
    rw [show (r.choose i : MvPolynomial (Fin N) ℂ) = C (r.choose i : ℂ) by rw [map_natCast],
      mul_comm, coeff_C_mul, hco i hi, mul_sum]
  rw [sum_congr rfl hterm, sum_comm, mul_sum, sum_div]
  refine sum_congr rfl fun n hn => ?_
  have hmn := hsz n hn
  have hfct : fct m = (∏ a, ((m a).choose (n a) : ℂ)) * fct n * fct (m - n) := by
    unfold fct
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (hle n hn a)).symm
  have h1 := fct_ne_zero n
  have h2 := fct_ne_zero (m - n)
  have hr0 : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  by_cases h : sz n % 2 = 0
  swap
  · have hA : haf A n = 0 := by rw [haf, if_neg h]
    rw [sum_eq_zero, mul_zero, zero_div, hA, mul_zero, zero_mul]
    intro i _
    rw [coeff_Qf_pow, if_neg (by omega), zero_mul, mul_zero]
  have hk : sz n / 2 ∈ range (r + 1) := mem_range.2 (by omega)
  rw [sum_eq_single (sz n / 2) _ (fun h => absurd hk h)]
  swap
  · intro i _ hi
    rw [coeff_Qf_pow, if_neg (by omega), zero_mul, mul_zero]
  have hk' : sz n / 2 ≤ r := by omega
  have hch : (r.factorial : ℂ) = (r.choose (sz n / 2) : ℂ) * (sz n / 2).factorial *
      (r - sz n / 2).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk').symm
  have hc0 : (r.choose (sz n / 2) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  have hf1 : ((sz n / 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf2 : ((r - sz n / 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [coeff_Qf_pow, coeff_Qf_pow, if_pos (by omega), if_pos (by omega), hfct, hch]
  field_simp

/-! ## The all-ones covariance -/

/-- `E[s^k]` for a standard Gaussian `s`. -/
def dfm (k : ℕ) : ℂ := if k % 2 = 0 then ((k - 1).doubleFactorial : ℂ) else 0

lemma haf_one (n : Fin N → ℕ) : haf (fun _ _ : Fin N => (1 : ℂ)) n = dfm (sz n) := by
  induction n using OneFactorizations.ClusterExpansion.exv_induction with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | h0
    · rw [OneFactorizations.ClusterExpansion.haf_zero]
      simp [dfm, sz]
    · obtain ⟨c, m, rfl, _⟩ := OneFactorizations.ClusterExpansion.exists_add_e1 h0
      rw [OneFactorizations.ClusterExpansion.haf_wick _ (fun _ _ => rfl),
        OneFactorizations.ClusterExpansion.sz_add, OneFactorizations.ClusterExpansion.sz_e1]
      have h1 : ∀ d, (1 : ℂ) * (m d) * haf (fun _ _ : Fin N => (1 : ℂ))
          (m - OneFactorizations.ClusterExpansion.e1 d) = (m d : ℂ) * dfm (sz m - 1) := by
        intro d
        by_cases hd : m d = 0
        · simp [hd]
        have h2 := OneFactorizations.ClusterExpansion.sz_sub_e1 hd
        rw [ih _ (OneFactorizations.ClusterExpansion.sz_sub_lt hd), one_mul]
        congr 2
        omega
      rw [sum_congr rfl fun d _ => h1 d, ← sum_mul, ← Nat.cast_sum]
      change (sz m : ℂ) * dfm (sz m - 1) = dfm (sz m + 1)
      rcases h : sz m with _ | k
      · simp [dfm]
      · unfold dfm
        rw [Nat.add_sub_cancel]
        by_cases hk : k % 2 = 0
        · rw [if_pos hk, if_pos (by omega), show k + 1 + 1 - 1 = k + 1 by omega]
          rcases k with _ | k
          · simp [Nat.doubleFactorial]
          · rw [show k + 1 - 1 = k by omega, Nat.doubleFactorial_add_two]
            push_cast; ring
        · rw [if_neg hk, if_neg (by omega), mul_zero]

/-! ## The truncated exponential of `Qf` -/

def expQf (W : Fin N → Fin N → ℂ) : MvPolynomial (Fin N) ℂ :=
  ∑ r ∈ range (N + 1), C ((r.factorial : ℂ)⁻¹) * Qf W ^ r

lemma coeff_expQf (W : Fin N → Fin N → ℂ) (n : Fin N → ℕ) (h : sz n ≤ 2 * N) :
    (expQf W).coeff (ex n) = haf W n / fct n := by
  unfold expQf
  rw [coeff_sum]
  by_cases hpar : sz n % 2 = 0
  swap
  · have : haf W n = 0 := by rw [haf, if_neg hpar]
    rw [this, zero_div]
    refine sum_eq_zero fun r _ => ?_
    rw [coeff_C_mul, coeff_Qf_pow, if_neg (by omega), mul_zero]
  have hk : sz n / 2 ∈ range (N + 1) := mem_range.2 (by omega)
  rw [sum_eq_single (sz n / 2) _ (fun h => absurd hk h)]
  swap
  · intro i _ hi
    rw [coeff_C_mul, coeff_Qf_pow, if_neg (by omega), mul_zero]
  have hi : ((sz n / 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [coeff_C_mul, coeff_Qf_pow, if_pos (by omega)]
  field_simp

/-! ## The ring `ℂ[x] ⧸ (x_v³)` -/

def I3 (N : ℕ) : Ideal (MvPolynomial (Fin N) ℂ) :=
  Ideal.span ((fun s => monomial s (1 : ℂ)) '' Set.range fun a : Fin N => Finsupp.single a 3)

lemma mem_I3 (p : MvPolynomial (Fin N) ℂ) : p ∈ I3 N ↔ ∀ m ∈ p.support, ∃ a, 3 ≤ m a := by
  rw [I3, mem_ideal_span_monomial_image]
  refine forall₂_congr fun m _ => ?_
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    exact ⟨a, by simpa using h a⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, ⟨a, rfl⟩, by simpa [Finsupp.single_le_iff] using ha⟩

/-- A homogeneous polynomial of degree `> 2N` lies in `I3`. -/
lemma hom_mem_I3 {p : MvPolynomial (Fin N) ℂ} {k : ℕ} (hp : p.IsHomogeneous k) (hk : 2 * N < k) :
    p ∈ I3 N := by
  rw [mem_I3]
  intro m hm
  by_contra h
  push Not at h
  have h1 : m.degree = k := by
    by_contra h1
    exact (mem_support_iff.1 hm) (hp.coeff_eq_zero h1)
  have h2 : ∑ a, m a ≤ ∑ _a : Fin N, 2 := sum_le_sum fun a _ => by have := h a; omega
  rw [Finsupp.degree_eq_sum] at h1
  simp at h2
  omega

lemma coeff_eq_of_mk {p q : MvPolynomial (Fin N) ℂ} (h : Ideal.Quotient.mk (I3 N) p = Ideal.Quotient.mk (I3 N) q)
    (m : Fin N →₀ ℕ) (hm : ∀ a, m a ≤ 2) : p.coeff m = q.coeff m := by
  rw [Ideal.Quotient.eq, mem_I3] at h
  have : (p - q).coeff m = 0 := by
    by_contra h0
    obtain ⟨a, ha⟩ := h m (mem_support_iff.2 h0)
    have := hm a
    omega
  rwa [coeff_sub, sub_eq_zero] at this

lemma exp_sum_nil {ι R : Type*} [CommRing R] [Module ℚ R] [Algebra ℚ R] (s : Finset ι) (y : ι → R)
    (h : ∀ i, IsNilpotent (y i)) :
    IsNilpotent.exp (∑ i ∈ s, y i) = ∏ i ∈ s, IsNilpotent.exp (y i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, ← ih]
    exact IsNilpotent.exp_add_of_commute (Commute.all _ _) (h a) (isNilpotent_sum fun i _ => h i)

end

end TwoFactorizations
