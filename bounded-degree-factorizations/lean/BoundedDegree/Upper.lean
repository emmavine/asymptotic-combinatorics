module

public import BoundedDegree.Lower

@[expose] public section

/-!
# Section 3, upper bound

Entropy of the uniform law on the factorizations: chain rule over successive observations, Gibbs inequality.
-/

namespace BoundedDegree

open Finset
open scoped Classical

noncomputable section

/-! ## Entropy on a finite set -/

section Abstract

variable {Ω α β : Type*} {U : Finset Ω}

/-- The points of `U` with the same observation as `x`. -/
def fib (U : Finset Ω) (π : Ω → α) (x : Ω) : Finset Ω := U.filter fun y => π y = π x

/-- The conditional entropy given the observation `π`: the mean logarithm of the size of the fibre. -/
def cent (U : Finset Ω) (π : Ω → α) : ℝ := avg U fun x => Real.log (fib U π x).card

lemma mem_fib_self {π : Ω → α} {x : Ω} (hx : x ∈ U) : x ∈ fib U π x := by simp [fib, hx]

lemma fib_card_pos {π : Ω → α} {x : Ω} (hx : x ∈ U) : (0 : ℝ) < (fib U π x).card := by
  exact_mod_cast card_pos.2 ⟨x, mem_fib_self hx⟩

lemma cent_congr {π : Ω → α} {π' : Ω → β} (h : ∀ x ∈ U, ∀ y ∈ U, π y = π x ↔ π' y = π' x) :
    cent U π = cent U π' := by
  unfold cent avg
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have : fib U π x = fib U π' x := filter_congr fun y hy => h x hx y hy
  simp only [this]

lemma cent_of_injOn {π : Ω → α} (h : Set.InjOn π U) : cent U π = 0 := by
  unfold cent avg
  rw [sum_eq_zero, zero_div]
  intro x hx
  have : fib U π x = {x} := by
    ext y
    simp only [fib, mem_filter, mem_singleton]
    refine ⟨fun hy => h hy.1 hx hy.2, ?_⟩
    rintro rfl
    exact ⟨hx, rfl⟩
  simp [this]

/-- The chain rule with the bound "at most `n x` possible values of the new observation". -/
lemma cent_chain [DecidableEq β] {π : Ω → α} {π' : Ω → β} (href : ∀ x ∈ U, ∀ y ∈ U, π' y = π' x → π y = π x)
    (n : Ω → ℝ) (hn : ∀ x ∈ U, ∀ y ∈ U, π y = π x → n y = n x)
    (hcard : ∀ x ∈ U, ((image π' (fib U π x)).card : ℝ) ≤ n x) :
    cent U π ≤ avg U (fun x => Real.log (n x)) + cent U π' := by
  have key : ∑ x ∈ U, (Real.log (fib U π x).card - Real.log (n x) - Real.log (fib U π' x).card) ≤ 0 := by
    rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem π hx)]
    refine sum_nonpos fun a ha => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 ha
    change ∑ x ∈ fib U π x₀, _ ≤ 0
    set A := fib U π x₀ with hA
    have hAU : ∀ x ∈ A, x ∈ U ∧ π x = π x₀ := fun x hx => mem_filter.1 hx
    have hfibA : ∀ x ∈ A, fib U π x = A := by
      intro x hx
      refine filter_congr fun y _ => ?_
      rw [(hAU x hx).2]
    set k : ℝ := ((image π' A).card : ℝ) with hk
    have hx₀A : x₀ ∈ A := mem_fib_self hx₀
    have hkpos : 0 < k := by
      rw [hk]; exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem π' hx₀A⟩
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 ⟨_, hx₀A⟩
    have hsub : ∀ x ∈ A, fib U π' x = A.filter fun y => π' y = π' x := by
      intro x hx
      ext y
      simp only [fib, mem_filter]
      constructor
      · rintro ⟨hy, h⟩
        refine ⟨?_, h⟩
        rw [← hfibA x hx]
        exact mem_filter.2 ⟨hy, href x (hAU x hx).1 y hy h⟩
      · rintro ⟨hy, h⟩
        exact ⟨(hAU y hy).1, h⟩
    have hinv : ∑ x ∈ A, ((fib U π' x).card : ℝ)⁻¹ = k := by
      rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem π' hx), hk]
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
      have e : ∀ x ∈ A.filter (fun y => π' y = π' z), ((fib U π' x).card : ℝ)⁻¹
          = ((A.filter fun y => π' y = π' z).card : ℝ)⁻¹ := by
        intro x hx
        rw [mem_filter] at hx
        rw [hsub x hx.1, hx.2]
      have hpos : (0 : ℝ) < (A.filter fun y => π' y = π' z).card := by
        have hz' : z ∈ A.filter (fun y => π' y = π' z) := mem_filter.2 ⟨hz, rfl⟩
        exact_mod_cast card_pos.2 ⟨z, hz'⟩
      rw [sum_congr rfl e, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne', Nat.cast_one]
    have hterm : ∀ x ∈ A, Real.log (fib U π x).card - Real.log (n x) - Real.log (fib U π' x).card
        ≤ (A.card : ℝ) / k * ((fib U π' x).card : ℝ)⁻¹ - 1 := by
      intro x hx
      have hxU := (hAU x hx).1
      have h1 : (0 : ℝ) < (fib U π' x).card := fib_card_pos hxU
      have hkn : k ≤ n x := by
        have h := hcard x hxU
        rwa [hfibA x hx] at h
      have hlog : Real.log k ≤ Real.log (n x) := Real.log_le_log hkpos hkn
      have h2 := Real.log_le_sub_one_of_pos (x := (A.card : ℝ) / k * ((fib U π' x).card : ℝ)⁻¹)
        (by positivity)
      rw [Real.log_mul (by positivity) (inv_ne_zero h1.ne'), Real.log_div hApos.ne' hkpos.ne',
        Real.log_inv] at h2
      rw [hfibA x hx]
      linarith
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, hinv, sum_const, nsmul_eq_mul, mul_one, div_mul_cancel₀ _ hkpos.ne',
      sub_self]
  rw [sum_sub_distrib, sum_sub_distrib] at key
  unfold cent avg
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- The entropy of the observation `π` relative to the reference law `q`. -/
def kl (U : Finset Ω) (π : Ω → α) (q : α → ℝ) : ℝ :=
  avg U fun x => Real.log (((fib U π x).card : ℝ) / U.card / q (π x))

/-- Gibbs inequality. -/
lemma gibbs (hU : U.Nonempty) (π : Ω → α) (q g : α → ℝ) (T : Finset α) (hT : ∀ x ∈ U, π x ∈ T)
    (hq : ∀ y ∈ T, 0 < q y) (hg0 : ∀ y ∈ T, 0 ≤ g y) (hg : ∀ x ∈ U, 0 < g (π x)) :
    avg U (fun x => Real.log (g (π x))) ≤ kl U π q + Real.log (∑ y ∈ T, q y * g y) := by
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  set Z := ∑ y ∈ T, q y * g y with hZ
  obtain ⟨x₀, hx₀⟩ := hU
  have hZpos : 0 < Z :=
    lt_of_lt_of_le (mul_pos (hq _ (hT x₀ hx₀)) (hg x₀ hx₀))
      (single_le_sum (f := fun y => q y * g y) (fun y hy => mul_nonneg (hq y hy).le (hg0 y hy)) (hT x₀ hx₀))
  set t : Ω → ℝ := fun x => q (π x) * g (π x) * U.card / ((fib U π x).card * Z) with ht
  have htsum : ∑ x ∈ U, t x ≤ U.card := by
    rw [← sum_fiberwise_of_maps_to hT]
    have hle : ∀ y ∈ T, ∑ x ∈ U.filter (fun x => π x = y), t x ≤ q y * g y * U.card / Z := by
      intro y hy
      have e : ∀ x ∈ U.filter (fun x => π x = y), t x
          = q y * g y * U.card / (((U.filter fun x => π x = y).card : ℝ) * Z) := by
        intro x hx
        rw [mem_filter] at hx
        have : fib U π x = U.filter fun x => π x = y := by unfold fib; rw [hx.2]
        simp only [ht, this, hx.2]
      rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (U.filter fun x => π x = y).card with h | h
      · rw [h, Nat.cast_zero, zero_mul]
        exact div_nonneg (mul_nonneg (mul_nonneg (hq y hy).le (hg0 y hy)) hUpos.le) hZpos.le
      · have h' : (0 : ℝ) < (U.filter fun x => π x = y).card := by exact_mod_cast h
        apply le_of_eq
        field_simp
    refine (sum_le_sum hle).trans (le_of_eq ?_)
    rw [← sum_div, ← sum_mul, ← hZ]
    field_simp
  have hterm : ∀ x ∈ U, Real.log (g (π x)) - Real.log (((fib U π x).card : ℝ) / U.card / q (π x))
      - Real.log Z ≤ t x - 1 := by
    intro x hx
    have h1 : (0 : ℝ) < (fib U π x).card := fib_card_pos hx
    have h2 := hq _ (hT x hx)
    have h3 := hg x hx
    have htpos : 0 < t x := div_pos (mul_pos (mul_pos h2 h3) hUpos) (mul_pos h1 hZpos)
    have h4 := Real.log_le_sub_one_of_pos htpos
    have e : Real.log (t x) = Real.log (g (π x))
        - Real.log (((fib U π x).card : ℝ) / U.card / q (π x)) - Real.log Z := by
      simp only [ht]
      rw [Real.log_div (mul_pos (mul_pos h2 h3) hUpos).ne' (mul_pos h1 hZpos).ne',
        Real.log_mul (mul_pos h2 h3).ne' hUpos.ne', Real.log_mul h2.ne' h3.ne',
        Real.log_mul h1.ne' hZpos.ne', Real.log_div (div_pos h1 hUpos).ne' h2.ne',
        Real.log_div h1.ne' hUpos.ne']
      ring
    rw [← e]; exact h4
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one] at hsum
  unfold kl avg
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hUpos, mul_comm (Real.log Z)]
  linarith

lemma avg_const (hU : U.Nonempty) (c : ℝ) : avg U (fun _ => c) = c := by
  unfold avg
  have : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ this]

lemma avg_add (f g : Ω → ℝ) : avg U (fun x => f x + g x) = avg U f + avg U g := by
  unfold avg; rw [sum_add_distrib, add_div]

lemma avg_mono {f g : Ω → ℝ} (h : ∀ x ∈ U, f x ≤ g x) : avg U f ≤ avg U g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma avg_congr {f g : Ω → ℝ} (h : ∀ x ∈ U, f x = g x) : avg U f = avg U g := by
  unfold avg; rw [sum_congr rfl h]

/-- For a uniform reference law on `T`, the relative entropy is nonnegative. -/
lemma kl_nonneg (hU : U.Nonempty) (π : Ω → α) (T : Finset α) (hT : ∀ x ∈ U, π x ∈ T) :
    0 ≤ kl U π (fun _ => (T.card : ℝ)⁻¹) := by
  have hTpos : (0 : ℝ) < T.card := by
    obtain ⟨x, hx⟩ := hU
    exact_mod_cast card_pos.2 ⟨_, hT x hx⟩
  have h := gibbs hU π (fun _ => (T.card : ℝ)⁻¹) (fun _ => 1) T hT (fun _ _ => inv_pos.2 hTpos)
    (fun _ _ => zero_le_one) (fun _ _ => one_pos)
  simpa [avg, hTpos.ne'] using h

/-- `log |U| = log |T| - KL + (conditional entropy)`. -/
lemma log_card_eq (hU : U.Nonempty) (π : Ω → α) {n : ℝ} (hn : 0 < n) :
    Real.log U.card = Real.log n - kl U π (fun _ => n⁻¹) + cent U π := by
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have e : kl U π (fun _ => n⁻¹) = avg U (fun x => (Real.log n - Real.log U.card)
      + Real.log (fib U π x).card) := by
    refine avg_congr fun x hx => ?_
    have h1 : (0 : ℝ) < (fib U π x).card := fib_card_pos hx
    rw [Real.log_div (div_pos h1 hUpos).ne' (inv_ne_zero hn.ne'), Real.log_div h1.ne' hUpos.ne',
      Real.log_inv]
    ring
  rw [e, avg_add, avg_const hU]
  unfold cent
  ring

end Abstract

/-! ## The chain over the colours -/

variable {N r Δ : ℕ} {d : Fin r → ℕ} {C ω : ℝ}

/-- The factorizations of `K_N` of type `d`. -/
def facts (N : ℕ) (d : Fin r → ℕ) : Finset (Fin r → SimpleGraph (Fin N)) := decs d univ ⊤

lemma mem_facts_lists {x : Fin r → SimpleGraph (Fin N)} (hx : x ∈ facts N d) : x ∈ lists N d univ :=
  (mem_filter.1 hx).1

lemma facts_union {x : Fin r → SimpleGraph (Fin N)} (hx : x ∈ facts N d) : unionG univ x = ⊤ :=
  (mem_filter.1 hx).2

/-- In a factorization the union of the other colours is the complement. -/
lemma unionG_compl {x : Fin r → SimpleGraph (Fin N)} (hx : x ∈ facts N d) (J : Finset (Fin r)) :
    unionG (univ \ J) x = (unionG J x)ᶜ := by
  have h1 : unionG J x ⊔ unionG (univ \ J) x = ⊤ := by
    have : unionG (J ∪ univ \ J) x = unionG J x ⊔ unionG (univ \ J) x := Finset.sup_union
    rw [← this, union_sdiff_of_subset (subset_univ J), facts_union hx]
  have h2 : Disjoint (unionG (univ \ J) x) (unionG J x) := by
    refine disjoint_unionG.2 fun i hi => Disjoint.symm (disjoint_unionG.2 fun k hk => ?_)
    exact (mem_lists.1 (mem_facts_lists hx)).2.2 i (mem_univ _) k (mem_univ _)
      (fun h => (mem_sdiff.1 hk).2 (h ▸ hi))
  exact (IsCompl.of_le (le_of_eq_of_le (disjoint_iff.1 h2.symm) bot_le)
    (le_of_le_of_eq le_top h1.symm)).compl_eq.symm

lemma restr_eq_iff {J : Finset (Fin r)} {x y : Fin r → SimpleGraph (Fin N)} :
    restr J y = restr J x ↔ ∀ i ∈ J, y i = x i := by
  constructor
  · intro h i hi
    simpa [restr, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ J
    · simp [restr, hi, h i hi]
    · simp [restr, hi]

/-- `Λ(J) = |J| log c + log W(s_J) - ∑_J log W(d_i)`. -/
def Lam (N : ℕ) (d : Fin r → ℕ) (J : Finset (Fin r)) : ℝ :=
  J.card * Real.log cc + Real.log (W N (sdeg d J)) - ∑ i ∈ J, Real.log (W N (d i))

lemma log_phiJ {J : Finset (Fin r)} (hJ : J.Nonempty) :
    Real.log (phiJ N d J) = Lam N d J - Real.log cc := by
  have hcc := cc_pos
  have h1 : 0 < ∏ i ∈ J, W N (d i) := prod_pos fun i _ => W_pos N (d i)
  have hk : 1 ≤ J.card := hJ.card_pos
  unfold phiJ Lam
  rw [Real.log_div (mul_pos (pow_pos hcc _) (W_pos _ _)).ne' h1.ne',
    Real.log_mul (pow_pos hcc _).ne' (W_ne _ _), Real.log_pow,
    Real.log_prod fun i _ => W_ne N (d i), Nat.cast_sub hk]
  push_cast
  ring

lemma log_Bf_step {J : Finset (Fin r)} {i : Fin r} (hi : i ∈ J) :
    Real.log (Bf N (sdeg d J) (d i)) = Lam N d J - Lam N d (J.erase i) := by
  have hcc := cc_pos
  have hs : sdeg d (J.erase i) = sdeg d J - d i := by
    have h : sdeg d (J.erase i) + d i = sdeg d J := sum_erase_add J d hi
    omega
  have hk : (J.erase i).card + 1 = J.card := card_erase_add_one hi
  have hsum : ∑ k ∈ J.erase i, Real.log (W N (d k)) + Real.log (W N (d i)) = ∑ k ∈ J, Real.log (W N (d k)) :=
    sum_erase_add J (fun k => Real.log (W N (d k))) hi
  have hk' : ((J.erase i).card : ℝ) + 1 = J.card := by exact_mod_cast hk
  unfold Bf Lam
  rw [Real.log_div (mul_pos hcc (W_pos _ _)).ne' (mul_pos (W_pos _ _) (W_pos _ _)).ne',
    Real.log_mul hcc.ne' (W_ne _ _), Real.log_mul (W_ne _ _) (W_ne _ _), hs, ← hk', ← hsum]
  ring

/-- The degree-by-degree estimates used by the upper bound. -/
structure Moments (N Δ : ℕ) (C ω e : ℝ) : Prop where
  b_pos : 1 ≤ bN N
  e_pos : 0 < e
  C_nonneg : 0 ≤ C
  est : ∀ j a, bN N ≤ j → j ≤ N - 1 → 1 ≤ a → a ≤ Δ → Even (N * j) → Even (N * a) →
    avg (regs N j) (fun G => Xv j a G ^ lam e j) ≤ 1 + C * lam e j * (j : ℝ) ^ (-(1 + ω))

/-- `D_J`: the relative entropy of the union of the colours of `J` with respect to the uniform regular graph. -/
def DJ (N : ℕ) (d : Fin r → ℕ) (J : Finset (Fin r)) : ℝ :=
  kl (facts N d) (unionG J) (fun _ => ((regs N (sdeg d J) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹)

/-- `E log X_{j,d}(G_J) ≤ D_J/λ + C j^(-(1+ω))`. -/
lemma avg_log_Xv_le {e : ℝ} (hM : Moments N Δ C ω e) (I : Inst N Δ r d C ω) (hU : (facts N d).Nonempty)
    {J : Finset (Fin r)} {i : Fin r} (hi : i ∈ J) (hb : bN N ≤ sdeg d J) (hle : sdeg d J ≤ N - 1) :
    (∀ x ∈ facts N d, 0 < Xv (sdeg d J) (d i) (unionG J x)) ∧
      avg (facts N d) (fun x => Real.log (Xv (sdeg d J) (d i) (unionG J x)))
        ≤ DJ N d J * (sdeg d J : ℝ) ^ (-(1 + e)) + C * (sdeg d J : ℝ) ^ (-(1 + ω)) := by
  set j := sdeg d J with hj
  have hXpos : ∀ x ∈ facts N d, 0 < Xv j (d i) (unionG J x) := by
    intro x hx
    have hmem : x i ∈ factorsOf (unionG J x) (d i) :=
      mem_factorsOf.2 ⟨le_unionG hi, (mem_lists.1 (mem_facts_lists hx)).1 i (mem_univ _)⟩
    have hZ : (0 : ℝ) < Zf (unionG J x) (d i) := by exact_mod_cast card_pos.2 ⟨_, hmem⟩
    exact div_pos hZ (mul_pos (Bf_pos _ _ _) (Real.exp_pos _))
  refine ⟨hXpos, ?_⟩
  have hj0 : 0 < j := lt_of_lt_of_le hM.b_pos hb
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  set l := lam e j with hl
  have hlpos : 0 < l := Real.rpow_pos_of_pos hjR _
  have hT : ∀ x ∈ facts N d, unionG J x ∈ regs N j := by
    intro x hx
    exact unionG_mem_regs (restr_mem_lists (mem_facts_lists hx) (subset_univ J)) |> fun h => by
      rwa [unionG_congr (F' := x) (fun k hk => by simp [restr, hk])] at h
  have hn : (0 : ℝ) < (regs N j : Finset (SimpleGraph (Fin N))).card := by
    obtain ⟨x, hx⟩ := hU
    exact_mod_cast card_pos.2 ⟨_, hT x hx⟩
  have h := gibbs hU (unionG J) (fun _ => ((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹)
    (fun G => Xv j (d i) G ^ l) (regs N j) hT (fun _ _ => inv_pos.2 hn)
    (fun G _ => Real.rpow_nonneg (Xv_nonneg _ _ _) _)
    (fun x hx => Real.rpow_pos_of_pos (hXpos x hx) _)
  have e1 : avg (facts N d) (fun x => Real.log (Xv j (d i) (unionG J x) ^ l))
      = l * avg (facts N d) (fun x => Real.log (Xv j (d i) (unionG J x))) := by
    unfold avg
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun x hx => Real.log_rpow (hXpos x hx) _
  have e2 : ∑ G ∈ regs N j, ((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹ * Xv j (d i) G ^ l
      = avg (regs N j) (fun G => Xv j (d i) G ^ l) := by
    unfold avg
    rw [← mul_sum, inv_mul_eq_div]
  have hpos : 0 < avg (regs N j) (fun G => Xv j (d i) G ^ l) := by
    rw [← e2]
    obtain ⟨x, hx⟩ := hU
    refine lt_of_lt_of_le (mul_pos (inv_pos.2 hn) (Real.rpow_pos_of_pos (hXpos x hx) _))
      (single_le_sum (f := fun G => ((regs N j : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹ * Xv j (d i) G ^ l)
        (fun G _ => mul_nonneg (inv_nonneg.2 hn.le) (Real.rpow_nonneg (Xv_nonneg _ _ _) _)) (hT x hx))
  have hdi := I.pos i
  have hsdeg : Even (N * j) := even_sdeg I J
  have hest := hM.est j (d i) hb hle hdi (I.le i) hsdeg (I.even i)
  have hlog : Real.log (avg (regs N j) (fun G => Xv j (d i) G ^ l)) ≤ C * l * (j : ℝ) ^ (-(1 + ω)) := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  rw [e1, e2] at h
  have h' : l * avg (facts N d) (fun x => Real.log (Xv j (d i) (unionG J x)))
      ≤ DJ N d J + C * l * (j : ℝ) ^ (-(1 + ω)) := h.trans (add_le_add le_rfl hlog)
  have hinv : (j : ℝ) ^ (-(1 + e)) = l⁻¹ := by rw [hl, lam, Real.rpow_neg hjR.le]
  rw [hinv]
  have hfin : avg (facts N d) (fun x => Real.log (Xv j (d i) (unionG J x)))
      ≤ (DJ N d J + C * l * (j : ℝ) ^ (-(1 + ω))) / l := by
    rw [le_div_iff₀ hlpos, mul_comm]; exact h'
  refine hfin.trans (le_of_eq ?_)
  field_simp

/-- The chain rule along the colours of `S`, ending with the list of the colours of `E`. -/
lemma chain {e : ℝ} (hM : Moments N Δ C ω e) (I : Inst N Δ r d C ω) (hU : (facts N d).Nonempty)
    {Mm : ℝ} (hMm : 0 ≤ Mm) (E : Finset (Fin r)) (hEb : bN N ≤ sdeg d E) (S : Finset (Fin r))
    (hSE : Disjoint S E) (hD : ∀ J, E ⊆ J → J ⊆ S ∪ E → DJ N d J ≤ Mm) :
    ∀ {α : Type} (π : (Fin r → SimpleGraph (Fin N)) → α),
      (∀ x ∈ facts N d, ∀ y ∈ facts N d, π y = π x → unionG (S ∪ E) y = unionG (S ∪ E) x) →
      cent (facts N d) π
        ≤ Lam N d (S ∪ E) - Lam N d E + (∑ i ∈ S, uu (d i)) / N
          + Mm * (∑ k ∈ Ioc (sdeg d E) (sdeg d (S ∪ E)), hterm N e k)
          + C * (∑ k ∈ Ioc (sdeg d E) (sdeg d (S ∪ E)), hterm N ω k)
          + avg (facts N d) (fun x => Real.log (Tn d E (unionG E x)))
          + cent (facts N d) (fun x => (π x, restr (S ∪ E) x)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro α π hπ
    rw [empty_union] at hπ ⊢
    have h := cent_chain (U := facts N d) (π := π) (π' := fun x => (π x, restr E x))
      (fun x _ y _ h => (Prod.ext_iff.1 h).1)
      (fun x => (Tn d E (unionG E x) : ℝ))
      (fun x hx y hy h => by rw [hπ x hx y hy h])
      (fun x hx => by
        refine Nat.cast_le.2 ?_
        refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq h => ?_)
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
          obtain ⟨hyU, hπy⟩ := mem_filter.1 hy
          rw [mem_coe, decs, mem_filter]
          refine ⟨restr_mem_lists (mem_facts_lists hyU) (subset_univ E), ?_⟩
          rw [unionG_congr (F' := y) (fun k hk => by simp [restr, hk])]
          exact hπ x hx y hyU hπy
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
          exact Prod.ext ((mem_filter.1 hy).2.trans (mem_filter.1 hz).2.symm) h)
    simpa only [sum_empty, sub_self, zero_div, zero_add, Ioc_self, mul_zero, add_zero] using h
  | insert i S hiS ih =>
    intro α π hπ
    rw [disjoint_insert_left] at hSE
    set J := insert i S ∪ E with hJ
    have hiJ : i ∈ J := mem_union_left _ (mem_insert_self _ _)
    have hJe : J.erase i = S ∪ E := by
      rw [hJ, insert_union, erase_insert]
      rw [mem_union, not_or]; exact ⟨hiS, hSE.1⟩
    have hsJ : sdeg d (S ∪ E) + d i = sdeg d J := by
      rw [← hJe]; exact sum_erase_add J d hiJ
    have hdisJ : Disjoint S E := hSE.2
    have hsE : sdeg d E ≤ sdeg d (S ∪ E) := sum_le_sum_of_subset subset_union_right
    have hsJN : sdeg d J ≤ N - 1 := by rw [← I.sum]; exact sum_le_sum_of_subset (subset_univ _)
    have hbJ : bN N ≤ sdeg d J := by omega
    have hdi := I.pos i
    -- the union of the remaining colours
    have hrest : ∀ x ∈ facts N d, unionG (S ∪ E) x = unionG J x \ x i := by
      intro x hx
      have h1 : unionG J x = x i ⊔ unionG (S ∪ E) x := by
        rw [hJ, insert_union, unionG_insert]
      have h2 : Disjoint (unionG (S ∪ E) x) (x i) := by
        refine (disjoint_unionG.2 fun k hk => ?_).symm
        refine (mem_lists.1 (mem_facts_lists hx)).2.2 i (mem_univ _) k (mem_univ _) (fun h => ?_)
        rw [← h] at hk
        rcases mem_union.1 hk with h' | h'
        · exact hiS h'
        · exact hSE.1 h'
      rw [h1, sup_sdiff_left_self, sdiff_eq_left.2 h2]
    have hπ1 : ∀ x ∈ facts N d, ∀ y ∈ facts N d, (π y, y i) = (π x, x i) →
        unionG (S ∪ E) y = unionG (S ∪ E) x := by
      intro x hx y hy h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only at h1 h2
      rw [hrest x hx, hrest y hy, hπ x hx y hy h1, h2]
    have hih := ih hSE.2 (fun K hK hKS => hD K hK (hKS.trans (by
      rw [hJ, insert_union]; exact subset_insert _ _))) (fun x => (π x, x i)) hπ1
    have hstep := cent_chain (U := facts N d) (π := π) (π' := fun x => (π x, x i))
      (fun x _ y _ h => (Prod.ext_iff.1 h).1)
      (fun x => (Zf (unionG J x) (d i) : ℝ))
      (fun x hx y hy h => by rw [hπ x hx y hy h])
      (fun x hx => by
        refine Nat.cast_le.2 ?_
        refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq h => ?_)
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
          obtain ⟨hyU, hπy⟩ := mem_filter.1 hy
          refine mem_factorsOf.2 ⟨?_, (mem_lists.1 (mem_facts_lists hyU)).1 i (mem_univ _)⟩
          have := le_unionG (F := y) hiJ
          rwa [hπ x hx y hyU hπy] at this
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
          exact Prod.ext ((mem_filter.1 hy).2.trans (mem_filter.1 hz).2.symm) h)
    have hfinal : cent (facts N d) (fun x => ((π x, x i), restr (S ∪ E) x))
        = cent (facts N d) (fun x => (π x, restr J x)) := by
      refine cent_congr fun x _ y _ => ?_
      simp only [Prod.mk.injEq, restr_eq_iff]
      rw [hJ, insert_union]
      simp only [forall_mem_insert]
      tauto
    obtain ⟨hXpos, hXle⟩ := avg_log_Xv_le hM I hU hiJ hbJ hsJN
    have hZ : avg (facts N d) (fun x => Real.log (Zf (unionG J x) (d i)))
        = (Lam N d J - Lam N d (S ∪ E)) + uu (d i) / N
          + avg (facts N d) (fun x => Real.log (Xv (sdeg d J) (d i) (unionG J x))) := by
      have e1 : ∀ x ∈ facts N d, Real.log (Zf (unionG J x) (d i))
          = ((Lam N d J - Lam N d (S ∪ E)) + uu (d i) / N)
            + Real.log (Xv (sdeg d J) (d i) (unionG J x)) := by
        intro x hx
        rw [Zf_eq_mul_Xv (sdeg d J), Real.log_mul (mul_pos (Bf_pos _ _ _) (Real.exp_pos _)).ne'
          (hXpos x hx).ne', Real.log_mul (Bf_pos _ _ _).ne' (Real.exp_ne_zero _), Real.log_exp,
          log_Bf_step hiJ, hJe]
      rw [avg_congr e1, avg_add, avg_const hU]
    have hDJ : DJ N d J ≤ Mm := hD J (by rw [hJ]; exact subset_union_right) subset_rfl
    -- the sums over the degrees
    have hsum : ∀ c : ℝ, (∑ k ∈ Ioc (sdeg d E) (sdeg d (S ∪ E)), hterm N c k)
        + (sdeg d J : ℝ) ^ (-(1 + c)) ≤ ∑ k ∈ Ioc (sdeg d E) (sdeg d J), hterm N c k := by
      intro c
      have h1 : (sdeg d J : ℝ) ^ (-(1 + c)) = hterm N c (sdeg d J) := by rw [hterm, if_pos hbJ]
      have hnm : sdeg d J ∉ Ioc (sdeg d E) (sdeg d (S ∪ E)) := by rw [mem_Ioc]; omega
      rw [h1, add_comm, ← sum_insert hnm]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hterm_nonneg _ _ _)
      intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · rw [mem_Ioc]; omega
      · rw [mem_Ioc] at hk ⊢; omega
    have h1 := mul_le_mul_of_nonneg_left (hsum e) hMm
    have h2 := mul_le_mul_of_nonneg_left (hsum ω) hM.C_nonneg
    rw [mul_add] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right hDJ
      (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (sdeg d J)) (-(1 + e)))
    rw [hZ] at hstep
    rw [hfinal] at hih
    rw [sum_insert hiS, add_div]
    linarith

/-! ## The two inequalities -/

lemma telescope_compl (d : Fin r → ℕ) (I : Finset (Fin r)) (h1 : I.Nonempty) (h2 : (univ \ I).Nonempty)
    (hsum : ∑ i, d i = N - 1) :
    Real.log (Bf N (N - 1) (sdeg d I)) + Real.log (phiJ N d I) + Real.log (phiJ N d (univ \ I))
      = Real.log (Phi N d) := by
  have hcc := cc_pos
  have hs : sdeg d (univ \ I) + sdeg d I = N - 1 := by rw [← hsum]; exact sum_sdiff (subset_univ I)
  have hs' : N - 1 - sdeg d I = sdeg d (univ \ I) := by omega
  have hcard : (univ \ I).card + I.card = r := by
    have := card_sdiff_add_card_eq_card (subset_univ I)
    simpa using this
  have hk1 : 1 ≤ I.card := h1.card_pos
  have hk2 : 1 ≤ (univ \ I).card := h2.card_pos
  have hsumW : ∑ i ∈ univ \ I, Real.log (W N (d i)) + ∑ i ∈ I, Real.log (W N (d i))
      = ∑ i, Real.log (W N (d i)) := sum_sdiff (subset_univ I)
  have hP : Real.log (Phi N d) = ((r - 1 : ℕ) : ℝ) * Real.log cc + Real.log (W N (N - 1))
      - ∑ i, Real.log (W N (d i)) := by
    unfold Phi
    have h1 : 0 < ∏ i, W N (d i) := prod_pos fun i _ => W_pos N (d i)
    rw [Real.log_div (mul_pos (pow_pos hcc _) (W_pos _ _)).ne' h1.ne',
      Real.log_mul (pow_pos hcc _).ne' (W_ne _ _), Real.log_pow, Real.log_prod fun i _ => W_ne N (d i)]
  have hr : ((r - 1 : ℕ) : ℝ) = ((univ \ I).card : ℝ) + I.card - 1 := by
    have h3 : ((univ \ I).card : ℝ) + I.card = r := by exact_mod_cast hcard
    rw [h3, Nat.cast_sub (by omega), Nat.cast_one]
  have hB : Real.log (Bf N (N - 1) (sdeg d I)) = Real.log cc + Real.log (W N (N - 1))
      - Real.log (W N (sdeg d I)) - Real.log (W N (sdeg d (univ \ I))) := by
    unfold Bf
    rw [hs', Real.log_div (mul_pos hcc (W_pos _ _)).ne' (mul_pos (W_pos _ _) (W_pos _ _)).ne',
      Real.log_mul hcc.ne' (W_ne _ _), Real.log_mul (W_ne _ _) (W_ne _ _)]
    ring
  rw [log_phiJ h1, log_phiJ h2, hB, hP, hr, ← hsumW]
  unfold Lam
  ring

lemma sum_uu_ge (I : Inst N Δ r d C ω) (A : Finset (Fin r)) : -((A.card : ℝ) / 4) ≤ ∑ i ∈ A, uu (d i) := by
  have h : ∀ i ∈ A, -(1 / 4 : ℝ) ≤ uu (d i) := by
    intro i _
    unfold uu
    have : (0 : ℝ) ≤ 1 / (12 * (d i : ℝ)) := by positivity
    linarith
  have := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at this
  linarith

/-- The terms `u` of the colours kept inside the two revealed lists are negligible. -/
lemma sum_uu_steps (I : Inst N Δ r d C ω) {S A : Finset (Fin r)} (hdis : Disjoint S A)
    (hu : S ∪ A = univ) {k : ℕ} (hk : A.card ≤ k) :
    (∑ i ∈ S, uu (d i)) / N ≤ (∑ i, uu (d i)) / N + (k : ℝ) / 4 / N := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 := sum_uu_ge I A
  have h2 : ∑ i, uu (d i) = ∑ i ∈ S, uu (d i) + ∑ i ∈ A, uu (d i) := by
    rw [← hu, sum_union hdis]
  have h3 : (A.card : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma log_mainTerm (N : ℕ) (d : Fin r → ℕ) :
    Real.log (mainTerm N d) = Real.log (Phi N d) + (∑ i, uu (d i)) / N := by
  unfold mainTerm
  rw [Real.log_mul (Phi_pos N d).ne' (Real.exp_ne_zero _), Real.log_exp]

/-- **Upper bound** (Propositions 3.9, 3.10 and the conclusion). -/
theorem upper_bound {e : ℝ} (hM : Moments N Δ C ω e) (I : Inst N Δ r d C ω) (S : Finset (Fin r))
    (σ k : ℕ) (hS : ∀ i ∈ S, d i = σ) (hk : 1 ≤ k) (h3k : 3 * k ≤ S.card) (hkσ : k * σ = I.β)
    (hU : (facts N d).Nonempty) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 400)
    (hlow : Real.log (mainTerm N d) - 34 * η ≤ Real.log (facts N d).card)
    (hreg : ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) →
      ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) ≤ (1 + η) * Bf N (N - 1) s)
    (hsmall : ∀ E1 E2 : Finset (Fin r), E1 ⊆ S → E1.card = k → E2 ⊆ S → E2.card = k → Disjoint E1 E2 →
      ((lists N d (E1 ∪ E2)).card : ℝ)
        ≤ (1 + η) * (Bf N (N - 1) (sdeg d (E1 ∪ E2)) * phiJ N d (E1 ∪ E2)))
    (hsq : ∀ E : Finset (Fin r), E ⊆ S → E.card = k → avg (regs N I.β) (fun H => fJ d E H ^ 2) ≤ 1 + η)
    (htwo : ∀ E1 E2 : Finset (Fin r), E1 ⊆ S → E1.card = k → E2 ⊆ S → E2.card = k → Disjoint E1 E2 →
      avg (lists N d (E1 ∪ E2)) (fun F => fJ d E1 (unionG E1 F) * fJ d E2 (unionG E2 F)) ≤ 1 + η)
    (hte : tailSum N e ≤ η) (htω : C * tailSum N ω ≤ η) (hsmk : (3 * k : ℝ) / 4 / N ≤ η) :
    Real.log (facts N d).card ≤ Real.log (mainTerm N d) + 100 * η := by
  set U := facts N d with hUdef
  have h2β := I.two_β
  have hβ := I.β_pos
  set 𝓘 : Finset (Finset (Fin r)) :=
    univ.filter fun J => k ≤ (J ∩ S).card ∧ k ≤ (S \ J).card with h𝓘
  have hmem : ∀ J E E' : Finset (Fin r), E ⊆ S → E.card = k → E ⊆ J → E' ⊆ S → E'.card = k →
      Disjoint E' J → J ∈ 𝓘 := fun J E E' h1 h2 h3 h4 h5 h6 => by
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [← h2]; exact card_le_card (subset_inter h3 h1)
    · rw [← h5]; exact card_le_card fun i hi =>
        mem_sdiff.2 ⟨h4 hi, fun h => disjoint_left.1 h6 hi h⟩
  have hblock : ∀ E : Finset (Fin r), E ⊆ S → E.card = k → sdeg d E = I.β := by
    intro E h1 h2
    rw [sdeg, sum_congr rfl fun i hi => hS i (h1 hi), sum_const, h2, smul_eq_mul, hkσ]
  have hne : ∀ E : Finset (Fin r), E.card = k → E.Nonempty := fun E h =>
    card_pos.1 (by omega)
  have hthree : ∀ E1 E2 : Finset (Fin r), E1.card = k → E2.card = k →
      ∃ E3 ⊆ S, E3.card = k ∧ Disjoint E3 E1 ∧ Disjoint E3 E2 := by
    intro E1 E2 h1 h2
    have h : k ≤ (S \ (E1 ∪ E2)).card := by
      have h4 := le_card_sdiff (E1 ∪ E2) S
      have h5 := card_union_le E1 E2
      omega
    obtain ⟨E3, h3, hc⟩ := exists_subset_card_eq h
    refine ⟨E3, h3.trans sdiff_subset, hc, ?_, ?_⟩
    · exact disjoint_left.2 fun i hi hi1 => (mem_sdiff.1 (h3 hi)).2 (mem_union_left _ hi1)
    · exact disjoint_left.2 fun i hi hi2 => (mem_sdiff.1 (h3 hi)).2 (mem_union_right _ hi2)
  obtain ⟨A1, hA1S, hA1⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
  obtain ⟨A2, hA2S', hA2⟩ := exists_subset_card_eq (show k ≤ (S \ A1).card by
    have := le_card_sdiff A1 S; omega)
  have hA2S : A2 ⊆ S := hA2S'.trans sdiff_subset
  have h𝓘ne : A1 ∈ 𝓘 := hmem _ _ A2 hA1S hA1 subset_rfl hA2S hA2
    (disjoint_of_subset_left hA2S' sdiff_disjoint)
  obtain ⟨Is, hIs, hmax⟩ := exists_max_image 𝓘 (DJ N d) ⟨_, h𝓘ne⟩
  set Mm := DJ N d Is with hMm
  -- a block on each side of `Is`
  obtain ⟨hIs1, hIs2⟩ := (mem_filter.1 hIs).2
  obtain ⟨E1, hE1sub, hE1k⟩ := exists_subset_card_eq hIs1
  obtain ⟨E2, hE2sub, hE2k⟩ := exists_subset_card_eq hIs2
  have hE1S : E1 ⊆ S := hE1sub.trans inter_subset_right
  have hE1I : E1 ⊆ Is := hE1sub.trans inter_subset_left
  have hE2S : E2 ⊆ S := hE2sub.trans sdiff_subset
  have hE2I : Disjoint E2 Is := disjoint_of_subset_left hE2sub sdiff_disjoint
  have h12 : Disjoint E1 E2 := disjoint_of_subset_left hE1I hE2I.symm
  have hb1 : bN N ≤ sdeg d E1 := by rw [hblock _ hE1S hE1k]; exact I.b_le
  have hb2 : bN N ≤ sdeg d E2 := by rw [hblock _ hE2S hE2k]; exact I.b_le
  have hsdeg : ∀ J : Finset (Fin r), J.Nonempty → 1 ≤ sdeg d J := by
    intro J ⟨i, hi⟩
    exact le_trans (I.pos i) (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi)
  have hregs_ne : ∀ J : Finset (Fin r), (regs N (sdeg d J) : Finset (SimpleGraph (Fin N))).Nonempty := by
    intro J
    obtain ⟨x, hx⟩ := hU
    have h := unionG_mem_regs (restr_mem_lists (mem_facts_lists hx) (subset_univ J))
    exact ⟨_, h⟩
  have hunion : ∀ J, ∀ x ∈ U, unionG J x ∈ regs N (sdeg d J) := by
    intro J x hx
    have h := unionG_mem_regs (restr_mem_lists (mem_facts_lists hx) (subset_univ J))
    rwa [unionG_congr (F' := x) (fun k hk => by simp [restr, hk])] at h
  have hD0 : ∀ J, 0 ≤ DJ N d J := fun J =>
    kl_nonneg hU (unionG J) (regs N (sdeg d J)) (hunion J)
  have hMm0 : 0 ≤ Mm := hD0 _
  -- `f_E > 0` on the factorizations
  have hTpos : ∀ E : Finset (Fin r), ∀ x ∈ U, (0 : ℝ) < Tn d E (unionG E x) := by
    intro E x hx
    have : restr E x ∈ decs d E (unionG E x) := by
      rw [decs, mem_filter]
      exact ⟨restr_mem_lists (mem_facts_lists hx) (subset_univ E),
        unionG_congr fun k hk => by simp [restr, hk]⟩
    exact_mod_cast card_pos.2 ⟨_, this⟩
  have hfpos : ∀ E : Finset (Fin r), ∀ x ∈ U, 0 < fJ d E (unionG E x) := fun E x hx =>
    div_pos (hTpos E x hx) (phiJ_pos _ _ _)
  have hlogT : ∀ E : Finset (Fin r), E.Nonempty → avg U (fun x => Real.log (Tn d E (unionG E x)))
      = Real.log (phiJ N d E) + avg U (fun x => Real.log (fJ d E (unionG E x))) := by
    intro E _
    have h : ∀ x ∈ U, Real.log (Tn d E (unionG E x))
        = Real.log (phiJ N d E) + Real.log (fJ d E (unionG E x)) := by
      intro x hx
      rw [Tn_eq_mul_fJ, Real.log_mul (phiJ_pos _ _ _).ne' (hfpos E x hx).ne']
    rw [avg_congr h, avg_add, avg_const hU]
  have htail : ∀ (c : ℝ) (lo hi : ℕ), hi ≤ N - 1 → ∑ k ∈ Ioc lo hi, hterm N c k ≤ tailSum N c := by
    intro c lo hi h
    refine sum_hterm_le_tail fun k hk => ?_
    rw [mem_Ioc] at hk; rw [mem_range]; omega
  have hsN : ∀ J : Finset (Fin r), sdeg d J ≤ N - 1 := fun J => by
    rw [← I.sum]; exact sum_le_sum_of_subset (subset_univ _)
  have hchainTail : ∀ (lo hi : ℕ), hi ≤ N - 1 →
      Mm * (∑ k ∈ Ioc lo hi, hterm N e k) + C * (∑ k ∈ Ioc lo hi, hterm N ω k) ≤ Mm * η + η := by
    intro lo hi h
    exact add_le_add (mul_le_mul_of_nonneg_left ((htail e lo hi h).trans hte) hMm0)
      ((mul_le_mul_of_nonneg_left (htail ω lo hi h) I.C_nonneg).trans htω)
  have hlogη : Real.log (1 + η) ≤ η := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + η by linarith)
    linarith
  have hk4 : ((2 * k : ℕ) : ℝ) / 4 / N ≤ η := by
    refine le_trans ?_ hsmk
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) (Nat.cast_nonneg _)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hk5 : ((3 * k : ℕ) : ℝ) / 4 / N ≤ η := by push_cast; exact hsmk
  -- the second observation: the list of the two blocks
  set E12 := E1 ∪ E2 with hE12
  have hE12ne : E12.Nonempty := (hne _ hE1k).mono subset_union_left
  obtain ⟨E3, hE3S, hE3k, h31, h32⟩ := hthree E1 E2 hE1k hE2k
  have hne3 := hne _ hE3k
  have hs3 := hblock _ hE3S hE3k
  have hb3 : bN N ≤ sdeg d E3 := by rw [hs3]; exact I.b_le
  have hlistT : ∀ x ∈ U, restr E12 x ∈ lists N d E12 := fun x hx =>
    restr_mem_lists (mem_facts_lists hx) (subset_univ E12)
  have hlistne : (lists N d E12).Nonempty := by
    obtain ⟨x, hx⟩ := hU
    exact ⟨_, hlistT x hx⟩
  have hlistpos : (0 : ℝ) < (lists N d E12).card := by exact_mod_cast hlistne.card_pos
  set K := kl U (restr E12) (fun _ => ((lists N d E12).card : ℝ)⁻¹) with hK
  have hK0 : 0 ≤ K := kl_nonneg hU (restr E12) (lists N d E12) hlistT
  -- the two blocks are controlled by `K`
  have htwoU : avg U (fun x => Real.log (fJ d E1 (unionG E1 x)))
      + avg U (fun x => Real.log (fJ d E2 (unionG E2 x))) ≤ K + η := by
    set g : (Fin r → SimpleGraph (Fin N)) → ℝ :=
      fun F => fJ d E1 (unionG E1 F) * fJ d E2 (unionG E2 F) with hg
    have h1 : ∀ x : Fin r → SimpleGraph (Fin N), unionG E1 (restr E12 x) = unionG E1 x := fun x =>
      unionG_congr fun k hk => by simp [restr, hE12, hk]
    have h2 : ∀ x : Fin r → SimpleGraph (Fin N), unionG E2 (restr E12 x) = unionG E2 x := fun x =>
      unionG_congr fun k hk => by simp [restr, hE12, hk]
    have hgx : ∀ x ∈ U, 0 < g (restr E12 x) := by
      intro x hx
      simp only [hg, h1, h2]
      exact mul_pos (hfpos _ x hx) (hfpos _ x hx)
    have h := gibbs hU (restr E12) (fun _ => ((lists N d E12).card : ℝ)⁻¹) g (lists N d E12) hlistT
      (fun _ _ => inv_pos.2 hlistpos) (fun F _ => mul_nonneg (fJ_nonneg _ _ _) (fJ_nonneg _ _ _)) hgx
    have e1 : avg U (fun x => Real.log (g (restr E12 x)))
        = avg U (fun x => Real.log (fJ d E1 (unionG E1 x)))
          + avg U (fun x => Real.log (fJ d E2 (unionG E2 x))) := by
      rw [← avg_add]
      refine avg_congr fun x hx => ?_
      simp only [hg, h1, h2]
      rw [Real.log_mul (hfpos _ x hx).ne' (hfpos _ x hx).ne']
    have e2 : ∑ F ∈ lists N d E12, ((lists N d E12).card : ℝ)⁻¹ * g F = avg (lists N d E12) g := by
      unfold avg; rw [← mul_sum, inv_mul_eq_div]
    have hpos : 0 < avg (lists N d E12) g := by
      rw [← e2]
      obtain ⟨x, hx⟩ := hU
      exact lt_of_lt_of_le (mul_pos (inv_pos.2 hlistpos) (hgx x hx))
        (single_le_sum (f := fun F => ((lists N d E12).card : ℝ)⁻¹ * g F)
          (fun F _ => mul_nonneg (inv_nonneg.2 hlistpos.le)
            (mul_nonneg (fJ_nonneg _ _ _) (fJ_nonneg _ _ _))) (hlistT x hx))
    have hl : Real.log (avg (lists N d E12) g) ≤ η := by
      have := Real.log_le_sub_one_of_pos hpos
      have h' : avg (lists N d E12) g ≤ 1 + η := htwo E1 E2 hE1S hE1k hE2S hE2k h12
      linarith
    rw [e1, e2] at h
    linarith
  -- the third block is controlled by `M`
  have h3U : avg U (fun x => Real.log (fJ d E3 (unionG E3 x))) ≤ (Mm + η) / 2 := by
    have hE3𝓘 : E3 ∈ 𝓘 := hmem _ _ E1 hE3S hE3k subset_rfl hE1S hE1k h31.symm
    have hn : (0 : ℝ) < (regs N (sdeg d E3) : Finset (SimpleGraph (Fin N))).card := by
      exact_mod_cast (hregs_ne E3).card_pos
    have h := gibbs hU (unionG E3)
      (fun _ => ((regs N (sdeg d E3) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹)
      (fun H => fJ d E3 H ^ 2) (regs N (sdeg d E3)) (hunion E3) (fun _ _ => inv_pos.2 hn)
      (fun _ _ => sq_nonneg _) (fun x hx => pow_pos (hfpos _ x hx) 2)
    have e1 : avg U (fun x => Real.log (fJ d E3 (unionG E3 x) ^ 2))
        = 2 * avg U (fun x => Real.log (fJ d E3 (unionG E3 x))) := by
      unfold avg
      rw [← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun x _ => by simp only [Real.log_pow, Nat.cast_ofNat]
    have e2 : ∑ H ∈ regs N (sdeg d E3),
          ((regs N (sdeg d E3) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹ * fJ d E3 H ^ 2
        = avg (regs N (sdeg d E3)) (fun H => fJ d E3 H ^ 2) := by
      unfold avg; rw [← mul_sum, inv_mul_eq_div]
    have hpos : 0 < avg (regs N (sdeg d E3)) (fun H => fJ d E3 H ^ 2) := by
      rw [← e2]
      obtain ⟨x, hx⟩ := hU
      exact lt_of_lt_of_le (mul_pos (inv_pos.2 hn) (pow_pos (hfpos _ x hx) 2))
        (single_le_sum (f := fun H => ((regs N (sdeg d E3) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹
          * fJ d E3 H ^ 2) (fun _ _ => mul_nonneg (inv_nonneg.2 hn.le) (sq_nonneg _)) (hunion E3 x hx))
    have hl : Real.log (avg (regs N (sdeg d E3)) (fun H => fJ d E3 H ^ 2)) ≤ η := by
      have := Real.log_le_sub_one_of_pos hpos
      have h' : avg (regs N (sdeg d E3)) (fun H => fJ d E3 H ^ 2) ≤ 1 + η := by
        rw [hs3]; exact hsq E3 hE3S hE3k
      linarith
    rw [e1, e2] at h
    have hD : DJ N d E3 ≤ Mm := hmax _ hE3𝓘
    have h' : 2 * avg U (fun x => Real.log (fJ d E3 (unionG E3 x))) ≤ DJ N d E3 + η :=
      h.trans (add_le_add le_rfl hl)
    linarith
  set v := Real.log (U.card : ℝ) - Real.log (mainTerm N d) with hv
  -- first chain: from the union of `Is`
  have hA : v + Mm ≤ K + 5 * η + 2 * η * Mm := by
    have hF2sub : E2 ⊆ univ \ Is := fun i hi =>
      mem_sdiff.2 ⟨mem_univ _, fun h => disjoint_left.1 hE2I hi h⟩
    have hIsne : Is.Nonempty := (hne _ hE1k).mono hE1I
    have hIcne : (univ \ Is).Nonempty := (hne _ hE2k).mono hF2sub
    have hu1 : (Is \ E1) ∪ E1 = Is := sdiff_union_of_subset hE1I
    have hu2 : ((univ \ Is) \ E2) ∪ E2 = univ \ Is := sdiff_union_of_subset hF2sub
    have c1 := chain hM I hU hMm0 E1 hb1 (Is \ E1) sdiff_disjoint (fun J h1 h2 => by
      rw [hu1] at h2
      exact hmax J (hmem J E1 E2 hE1S hE1k h1 hE2S hE2k (disjoint_of_subset_right h2 hE2I)))
      (unionG Is) (fun x _ y _ h => by rw [hu1]; exact h)
    rw [hu1] at c1
    have c2 := chain hM I hU hMm0 E2 hb2 ((univ \ Is) \ E2) sdiff_disjoint (fun J h1 h2 => by
      rw [hu2] at h2
      have hJIs : Disjoint J Is := disjoint_of_subset_left h2 sdiff_disjoint
      exact hmax J (hmem J E2 E1 hE2S hE2k h1 hE1S hE1k (disjoint_of_subset_left hE1I hJIs.symm)))
      (fun x => (unionG Is x, restr Is x)) (fun x hx y hy h => by
        have h1 : unionG Is y = unionG Is x := (Prod.ext_iff.1 h).1
        rw [hu2, unionG_compl hy, unionG_compl hx, h1])
    rw [hu2] at c2
    have hzero : cent U (fun x => ((unionG Is x, restr Is x), restr (univ \ Is) x)) = 0 := by
      refine cent_of_injOn fun x hx y hy h => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have h3 := (Prod.ext_iff.1 h1).2
      funext i
      by_cases hi : i ∈ Is
      · exact (restr_eq_iff.1 h3) i hi
      · exact (restr_eq_iff.1 h2) i (mem_sdiff.2 ⟨mem_univ _, hi⟩)
    rw [hzero, add_zero] at c2
    have hn : (0 : ℝ) < (regs N (sdeg d Is) : Finset (SimpleGraph (Fin N))).card := by
      exact_mod_cast (hregs_ne Is).card_pos
    have h0 := log_card_eq hU (unionG Is) hn
    have hDIs : kl U (unionG Is)
        (fun _ => ((regs N (sdeg d Is) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹) = Mm := rfl
    rw [hDIs] at h0
    have hsIs1 : 1 ≤ sdeg d Is := hsdeg _ hIsne
    have hsIs2 : sdeg d Is ≤ N - 2 := by
      have h : sdeg d (univ \ Is) + sdeg d Is = N - 1 := by
        rw [← I.sum]; exact sum_sdiff (subset_univ _)
      have := hsdeg _ hIcne
      omega
    have hNr : Real.log (regs N (sdeg d Is) : Finset (SimpleGraph (Fin N))).card
        ≤ Real.log (Bf N (N - 1) (sdeg d Is)) + η := by
      have h := Real.log_le_log hn (hreg _ hsIs1 hsIs2 (even_sdeg I _))
      rw [Real.log_mul (by linarith) (Bf_pos _ _ _).ne'] at h
      linarith
    have hT1 := hlogT E1 (hne _ hE1k)
    have hT2 := hlogT E2 (hne _ hE2k)
    have htel := telescope_compl (N := N) d Is hIsne hIcne I.sum
    have hL1 := log_phiJ (N := N) (d := d) (hne _ hE1k)
    have hL2 := log_phiJ (N := N) (d := d) (hne _ hE2k)
    have hL3 := log_phiJ (N := N) (d := d) hIsne
    have hL4 := log_phiJ (N := N) (d := d) hIcne
    have hu : (∑ i ∈ Is \ E1, uu (d i)) / N + (∑ i ∈ (univ \ Is) \ E2, uu (d i)) / N
        ≤ (∑ i, uu (d i)) / N + ((2 * k : ℕ) : ℝ) / 4 / N := by
      rw [← add_div, ← sum_union]
      · refine sum_uu_steps I (S := (Is \ E1) ∪ ((univ \ Is) \ E2)) (A := E1 ∪ E2) ?_ ?_ ?_
        · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right hF2sub
            disjoint_sdiff)⟩, ⟨disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right hE1I
            sdiff_disjoint), sdiff_disjoint⟩⟩
        · rw [union_union_union_comm, hu1, hu2, union_sdiff_of_subset (subset_univ _)]
        · have := card_union_le E1 E2
          omega
      · exact disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset disjoint_sdiff)
    have ht1 := hchainTail (sdeg d E1) (sdeg d Is) (hsN _)
    have ht2 := hchainTail (sdeg d E2) (sdeg d (univ \ Is)) (hsN _)
    rw [hv, log_mainTerm]
    linarith
  -- second chain: from the list of the two blocks
  have hB : v + K ≤ Mm / 2 + 4 * η + η * Mm := by
    set W3 := univ \ E12 with hW3
    have hE3W : E3 ⊆ W3 := fun i hi => mem_sdiff.2 ⟨mem_univ _, fun h => by
      rcases mem_union.1 h with h' | h'
      · exact disjoint_left.1 h31 hi h'
      · exact disjoint_left.1 h32 hi h'⟩
    have hu1 : (W3 \ E3) ∪ E3 = W3 := sdiff_union_of_subset hE3W
    have c := chain hM I hU hMm0 E3 hb3 (W3 \ E3) sdiff_disjoint (fun J h1 h2 => by
      rw [hu1] at h2
      refine hmax J (hmem J E3 E1 hE3S hE3k h1 hE1S hE1k ?_)
      exact disjoint_of_subset_left (hE12 ▸ subset_union_left)
        (disjoint_of_subset_right h2 (hW3 ▸ disjoint_sdiff)))
      (restr E12) (fun x hx y hy h => by
        rw [hu1, hW3, unionG_compl hy, unionG_compl hx]
        have : unionG E12 y = unionG E12 x := unionG_congr (restr_eq_iff.1 h)
        rw [this])
    rw [hu1] at c
    have hzero : cent U (fun x => (restr E12 x, restr W3 x)) = 0 := by
      refine cent_of_injOn fun x hx y hy h => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      funext i
      by_cases hi : i ∈ E12
      · exact (restr_eq_iff.1 h1) i hi
      · exact (restr_eq_iff.1 h2) i (mem_sdiff.2 ⟨mem_univ _, hi⟩)
    rw [hzero, add_zero] at c
    have h0 := log_card_eq hU (restr E12) hlistpos
    rw [← hK] at h0
    have hW3ne : W3.Nonempty := hne3.mono hE3W
    have htel := telescope_compl (N := N) d E12 hE12ne (hW3 ▸ hW3ne) I.sum
    rw [← hW3] at htel
    have hNl : Real.log (lists N d E12).card
        ≤ Real.log (Bf N (N - 1) (sdeg d E12)) + Real.log (phiJ N d E12) + η := by
      have h := Real.log_le_log hlistpos (hsmall E1 E2 hE1S hE1k hE2S hE2k h12)
      rw [Real.log_mul (by linarith) (mul_pos (Bf_pos _ _ _) (phiJ_pos _ _ _)).ne',
        Real.log_mul (Bf_pos _ _ _).ne' (phiJ_pos _ _ _).ne'] at h
      linarith
    have hT3 := hlogT E3 hne3
    have hL3 := log_phiJ (N := N) (d := d) hne3
    have hLW := log_phiJ (N := N) (d := d) hW3ne
    have hu : (∑ i ∈ W3 \ E3, uu (d i)) / N ≤ (∑ i, uu (d i)) / N + ((3 * k : ℕ) : ℝ) / 4 / N := by
      refine sum_uu_steps I (A := E12 ∪ E3) ?_ ?_ ?_
      · rw [disjoint_union_right]
        exact ⟨disjoint_of_subset_left sdiff_subset (hW3 ▸ sdiff_disjoint), sdiff_disjoint⟩
      · rw [union_comm E12, ← union_assoc, hu1, hW3, sdiff_union_of_subset (subset_univ _)]
      · refine (card_union_le _ _).trans ?_
        have := card_union_le E1 E2
        rw [← hE12] at this
        omega
    have ht := hchainTail (sdeg d E3) (sdeg d W3) (hsN _)
    rw [hv, log_mainTerm]
    linarith
  -- conclusion
  have hvlow : -(34 * η) ≤ v := by rw [hv]; linarith
  have hsum : Mm * (1 / 2 - 3 * η) ≤ 77 * η := by
    have : Mm * (1 / 2 - 3 * η) = Mm / 2 - 3 * (η * Mm) := by ring
    rw [this]; nlinarith
  have hMsmall : Mm ≤ 170 * η := by
    have h1 : (47 : ℝ) / 100 ≤ 1 / 2 - 3 * η := by linarith
    have h2 := (mul_le_mul_of_nonneg_left h1 hMm0).trans hsum
    linarith
  have hηM : η * Mm ≤ Mm / 400 := by
    have := mul_le_mul_of_nonneg_right hη hMm0
    linarith
  have : v ≤ 100 * η := by linarith
  rw [hv] at this
  linarith

end

end BoundedDegree
