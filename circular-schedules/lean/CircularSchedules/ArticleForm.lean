module

public import CircularSchedules.Main

/-!
# The statements in the words of the article

This file was written by the AI agent which audited the formal proof. It deduces from the theorems of `Main.lean` the forms used in
the article: the eigenvalues in Theorem A(ii), the normalization by `d₀`, the sequence `ε_N → 0` in Theorem C, and the equality of the
probabilities for numbered and for unordered one-factorizations.
-/

@[expose] public section

namespace CircularSchedules.ArticleForm
open Finset Filter Topology Schedules Sequential CircularSchedules
open scoped Classical
noncomputable section

/-! ### Hamiltonian pairs -/

/-- The union of two rounds is Hamiltonian if and only if it IS a Hamilton cycle: some Hamiltonian cycle uses all its edges. -/
theorem union_is_cycle {N : ℕ} (hN : 3 ≤ N) {σ τ : Equiv.Perm (Fin N)} (hσ : IsMatching σ) (hτ : IsMatching τ) :
    (twoRounds σ τ).IsHamiltonian ↔
      ∃ a, ∃ p : (twoRounds σ τ).Walk a a, p.IsHamiltonianCycle ∧ ∀ e, e ∈ p.edges ↔ e ∈ (twoRounds σ τ).edgeSet := by
  constructor
  · intro h
    obtain ⟨a, p, hp⟩ := h (by simp; omega)
    refine ⟨a, p, hp, ?_⟩
    have c1 := SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.1 hp
    have card1 : p.edges.toFinset.card = N := by
      rw [List.toFinset_card_of_nodup c1.1.edges_nodup, SimpleGraph.Walk.length_edges, c1.2, Fintype.card_fin]
    have deg : ∀ v, (twoRounds σ τ).degree v ≤ 2 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine le_trans (card_le_card (t := {σ v, τ v}) fun w hw => ?_) card_le_two
      rw [SimpleGraph.mem_neighborFinset, Kernel.adj_iff hσ hτ] at hw
      rcases hw with h | h <;> simp [h]
    have card2 : (twoRounds σ τ).edgeFinset.card ≤ N := by
      have := (twoRounds σ τ).sum_degrees_eq_twice_card_edges
      have b : ∑ v, (twoRounds σ τ).degree v ≤ ∑ _v : Fin N, 2 := sum_le_sum fun v _ => deg v
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at b
      omega
    have sub : p.edges.toFinset ⊆ (twoRounds σ τ).edgeFinset := fun e he =>
      SimpleGraph.mem_edgeFinset.2 (p.edges_subset_edgeSet (List.mem_toFinset.1 he))
    have eq := eq_of_subset_of_card_le sub (by omega)
    intro e
    rw [← SimpleGraph.mem_edgeFinset, ← eq, List.mem_toFinset]
  · rintro ⟨a, p, hp, -⟩ _
    exact ⟨a, p, hp⟩

/-- For a one-factorization, adjacency in `compat F` is: the rounds are different and their union is Hamiltonian. -/
theorem compat_adj {N : ℕ} (F : Fin (N - 1) → Equiv.Perm (Fin N)) (i k : Fin (N - 1)) :
    (compat F).Adj i k ↔ i ≠ k ∧ (twoRounds (F i) (F k)).IsHamiltonian := by
  have s : twoRounds (F k) (F i) = twoRounds (F i) (F k) := by unfold twoRounds; congr 1; ext u v; exact or_comm
  rw [compat, SimpleGraph.fromRel_adj, s, or_self]

/-! ### Numbered and unordered one-factorizations -/
variable {N : ℕ}

theorem injective {F : Fin (N - 1) → Equiv.Perm (Fin N)} (hF : IsOneFactorization F) : Function.Injective F := by
  intro i k h
  have hN : 0 < N := by have := i.2; omega
  exact (hF.2 ⟨0, hN⟩ (F i ⟨0, hN⟩) ((hF.1 i).1 _).symm).unique rfl (by rw [h])

theorem renumber {F : Fin (N - 1) → Equiv.Perm (Fin N)} (hF : IsOneFactorization F) (π : Equiv.Perm (Fin (N - 1))) :
    IsOneFactorization (F ∘ π) := by
  refine ⟨fun i => hF.1 _, fun u v h => ?_⟩
  obtain ⟨i, hi, u'⟩ := hF.2 u v h
  exact ⟨π.symm i, by simpa using hi, fun j hj => by rw [← u' (π j) hj]; simp⟩

/-- The one-factorizations as sets of rounds. -/
def unordered (N : ℕ) : Finset (Finset (Equiv.Perm (Fin N))) := (factorizations N).image fun F => univ.image F

theorem fiber {F : Fin (N - 1) → Equiv.Perm (Fin N)} (hF : IsOneFactorization F) :
    ((factorizations N).filter fun G => univ.image G = univ.image F).card = (N - 1).factorial := by
  have e : ((factorizations N).filter fun G => univ.image G = univ.image F) =
      univ.image (fun π : Equiv.Perm (Fin (N - 1)) => F ∘ π) := by
    ext G
    simp only [mem_filter, mem_image, mem_univ, true_and, factorizations]
    constructor
    · rintro ⟨hG, h⟩
      have ex : ∀ i, ∃ j, F j = G i := fun i => by
        have : G i ∈ univ.image F := h ▸ mem_image_of_mem _ (mem_univ i)
        simpa using this
      choose π hπ using ex
      have inj : Function.Injective π := fun i j q => injective hG (by rw [← hπ i, ← hπ j, q])
      exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), funext hπ⟩
    · rintro ⟨π, rfl⟩
      refine ⟨renumber hF π, ?_⟩
      ext x
      simp only [mem_image, mem_univ, true_and, Function.comp]
      exact ⟨fun ⟨i, h⟩ => ⟨π i, h⟩, fun ⟨i, h⟩ => ⟨π.symm i, by simpa using h⟩⟩
  rw [e, card_image_of_injective, card_univ, Fintype.card_perm, Fintype.card_fin]
  intro π ρ h
  exact Equiv.ext fun i => injective hF (congrFun h i)

theorem card_numbered (P : Finset (Equiv.Perm (Fin N)) → Prop) :
    ((factorizations N).filter fun F => P (univ.image F)).card = (N - 1).factorial * ((unordered N).filter P).card := by
  have im : (((factorizations N).filter fun F => P (univ.image F)).image fun F => univ.image F) = (unordered N).filter P := by
    unfold unordered; rw [filter_image]
  rw [card_eq_sum_card_image (fun F => univ.image F), im, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨hS, hP⟩ := mem_filter.1 hS
  obtain ⟨F, hF, rfl⟩ := mem_image.1 hS
  rw [filter_filter, ← fiber (mem_filter.1 hF).2]
  congr 1
  ext G
  simp only [mem_filter, and_congr_right_iff]
  exact fun _ => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hP, h⟩⟩

/-- The probability of a property of the set of rounds is the same for the two laws. -/
theorem prob_unordered (P : Finset (Equiv.Perm (Fin N)) → Prop) :
    prob N (fun F => P (univ.image F)) = ((unordered N).filter P).card / (unordered N).card := by
  have a := card_numbered (N := N) P
  have b := card_numbered (N := N) fun _ => True
  simp only [filter_true] at b
  unfold prob
  have e : ((factorizations N).filter fun F => P (univ.image F)).card = _ := a
  have f : ((N - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [b]
  convert_to ((((factorizations N).filter fun F => P (univ.image F)).card : ℕ) : ℝ) / _ = _
  rw [e]; push_cast
  exact mul_div_mul_left _ _ f

/-- Renumbering the rounds only relabels `Γ(F)`. -/
theorem compat_renumber (F : Fin (N - 1) → Equiv.Perm (Fin N)) (π : Equiv.Perm (Fin (N - 1))) (i k : Fin (N - 1)) :
    (compat (F ∘ π)).Adj i k ↔ (compat F).Adj (π i) (π k) := by
  rw [compat_adj, compat_adj]; simp

/-- The decomposition in B(ii): with the grouping `ρ`, an edge `uv` lies in the union of a pair `{k, ρ k}`, `k ≠ i`, if and only
if it is not in the round `i`, and this pair is then unique. (Each union is a Hamilton cycle by `union_is_cycle`.) -/
theorem decomposition {F : Fin (N - 1) → Equiv.Perm (Fin N)} (hF : IsOneFactorization F) {i : Fin (N - 1)}
    {ρ : Equiv.Perm (Fin (N - 1))} (h0 : ρ i = i) (h : ∀ k, k ≠ i → ρ (ρ k) = k ∧ (compat F).Adj k (ρ k)) {u v : Fin N} (huv : u ≠ v) :
    (F i u = v → ∀ k, k ≠ i → ¬ (twoRounds (F k) (F (ρ k))).Adj u v) ∧
    (F i u ≠ v → ∃ k, k ≠ i ∧ (twoRounds (F k) (F (ρ k))).Adj u v ∧
      ∀ m, m ≠ i → (twoRounds (F m) (F (ρ m))).Adj u v → m = k ∨ m = ρ k) := by
  obtain ⟨k, hk, un⟩ := hF.2 u v huv
  constructor
  · intro hi m hm ad
    rcases (Kernel.adj_iff (hF.1 m) (hF.1 _)).1 ad with e | e
    · exact hm ((un m e).trans (un i hi).symm)
    · exact hm (ρ.injective (((un _ e).trans (un i hi).symm).trans h0.symm))
  · intro hi
    refine ⟨k, fun e => hi (e ▸ hk), (Kernel.adj_iff (hF.1 k) (hF.1 _)).2 (.inl hk), fun m hm ad => ?_⟩
    rcases (Kernel.adj_iff (hF.1 m) (hF.1 _)).1 ad with e | e
    · exact .inl (un m e)
    · exact .inr (by rw [← un _ e, (h m hm).1])

/-! ### Theorem A(ii) with eigenvalues -/

section spectrum
variable {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (hA : A.IsHermitian) (p t s : ℝ)

/-- If `A` is close to `p J` and has large row sums, all the eigenvalues except the largest one are small. -/
theorem eigen (ht : 0 ≤ t) (hD : 0 < D) (hs : t < s) (row : ∀ i, s ≤ ∑ k, A i k)
    (H : ∀ f g : Fin D → ℝ, |∑ i, ∑ k, (A i k - p) * f i * g k| ≤ t * (√(∑ i, f i ^ 2) * √(∑ k, g k ^ 2))) :
    ∃ i₀, (∀ j, hA.eigenvalues j ≤ hA.eigenvalues i₀) ∧ ∀ j, j ≠ i₀ → |hA.eigenvalues j| ≤ t := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨i₀, hi⟩ := Finite.exists_max hA.eigenvalues
  set l := hA.eigenvalues
  let u : Fin D → Fin D → ℝ := fun j k => hA.eigenvectorBasis j k
  have Au : ∀ j i, ∑ k, A i k * u j k = l j * u j i := fun j i => by
    have := congrFun (hA.mulVec_eigenvectorBasis j) i
    simpa [Matrix.mulVec, dotProduct] using this
  have orth : ∀ i j, ∑ k, u i k * u j k = if i = j then 1 else 0 := fun i j => by
    have := (orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal) i j
    rw [← this, PiLp.inner_apply]
    exact sum_congr rfl fun k _ => by simp [u, mul_comm]
  have pars : ∀ x y : Fin D → ℝ, ∑ j, (∑ k, x k * u j k) * (∑ k, u j k * y k) = ∑ k, x k * y k := fun x y => by
    have := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [PiLp.inner_apply] at this
    simpa [u, mul_comm] using this
  refine ⟨i₀, hi, ?_⟩
  -- vectors of sum zero
  have Z : ∀ f : Fin D → ℝ, ∑ k, f k = 0 → ∑ i, (∑ k, A i k * f k) ^ 2 ≤ t ^ 2 * ∑ k, f k ^ 2 := by
    intro f hf
    set g : Fin D → ℝ := fun i => ∑ k, A i k * f k
    have e : ∑ i, ∑ k, (A i k - p) * g i * f k = ∑ i, g i ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      have : ∀ k, (A i k - p) * g i * f k = g i * (A i k * f k) - p * g i * f k := fun k => by ring
      rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← mul_sum, ← mul_sum, hf]; ring
    have h := H g f
    rw [e, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at h
    have g0 : 0 ≤ ∑ i, g i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have f0 : 0 ≤ ∑ i, f i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have sg := Real.sq_sqrt g0
    have sf := Real.sq_sqrt f0
    have ng := Real.sqrt_nonneg (∑ i, g i ^ 2)
    have nf := Real.sqrt_nonneg (∑ i, f i ^ 2)
    show ∑ i, g i ^ 2 ≤ _
    rcases ng.eq_or_lt with q | q
    · rw [← sg, ← q, zero_pow two_ne_zero]; positivity
    · have : √(∑ i, g i ^ 2) ≤ t * √(∑ i, f i ^ 2) := by
        by_contra c; push Not at c; nlinarith
      rw [← sg, ← sf, ← mul_pow]
      exact pow_le_pow_left₀ ng this 2
  have big : t < l i₀ := by
    have r1 : (D : ℝ) * s ≤ ∑ i, ∑ k, A i k := by
      calc (D : ℝ) * s = ∑ _i : Fin D, s := by simp
        _ ≤ _ := sum_le_sum fun i _ => row i
    have r2 : ∑ i, ∑ k, A i k = ∑ j, l j * (∑ k, u j k) ^ 2 := by
      have := pars (fun _ => 1) (fun k => ∑ m, A k m)
      simp only [one_mul] at this
      rw [← this]
      refine sum_congr rfl fun j _ => ?_
      have sy : ∑ k, u j k * ∑ m, A k m = l j * ∑ m, u j m := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [← Au j m]
        refine sum_congr rfl fun k _ => ?_
        have : A k m = A m k := by have := hA.apply m k; simpa using this
        rw [this, mul_comm]
      rw [sy]; ring
    have r3 : ∑ j, (∑ k, u j k) ^ 2 = D := by
      have := pars (fun _ => 1) (fun _ => 1)
      simp only [one_mul, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      rw [← this]; exact sum_congr rfl fun j _ => by ring
    have r4 : ∑ j, l j * (∑ k, u j k) ^ 2 ≤ l i₀ * D := by
      rw [← r3, mul_sum]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)
    have d0 : (0 : ℝ) < D := by exact_mod_cast hD
    have : (D : ℝ) * s ≤ D * l i₀ := by linarith
    exact hs.trans_le (le_of_mul_le_mul_left this d0)
  intro j hj
  by_contra c
  push Not at c
  have lj : t ^ 2 < l j ^ 2 := by rw [← sq_abs (l j)]; exact pow_lt_pow_left₀ c ht two_ne_zero
  have li : t ^ 2 < l i₀ ^ 2 := pow_lt_pow_left₀ big ht two_ne_zero
  have o1 : ∑ k, u i₀ k ^ 2 = 1 := by simpa [sq] using orth i₀ i₀
  have o2 : ∑ k, u j k ^ 2 = 1 := by simpa [sq] using orth j j
  have o3 : ∑ k, u i₀ k * u j k = 0 := by simpa [hj.symm] using orth i₀ j
  have comb : ∀ a b : ℝ, ∑ k, (a * u i₀ k + b * u j k) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    have : ∀ k, (a * u i₀ k + b * u j k) ^ 2 = a ^ 2 * u i₀ k ^ 2 + 2 * a * b * (u i₀ k * u j k) + b ^ 2 * u j k ^ 2 :=
      fun k => by ring
    simp_rw [this, sum_add_distrib, ← mul_sum, o1, o2, o3]; ring
  have main : ∀ a b : ℝ, ∑ k, (a * u i₀ k + b * u j k) = 0 → a ^ 2 * l i₀ ^ 2 + b ^ 2 * l j ^ 2 ≤ t ^ 2 * (a ^ 2 + b ^ 2) := by
    intro a b h
    have z := Z _ h
    have : ∀ i, ∑ k, A i k * (a * u i₀ k + b * u j k) = (a * l i₀) * u i₀ i + (b * l j) * u j i := fun i => by
      have q : ∀ k, A i k * (a * u i₀ k + b * u j k) = a * (A i k * u i₀ k) + b * (A i k * u j k) := fun k => by ring
      simp_rw [q, sum_add_distrib, ← mul_sum, Au]; ring
    simp_rw [this, comb] at z
    nlinarith
  set x := ∑ k, u i₀ k
  set y := ∑ k, u j k
  by_cases h0 : x = 0
  · have := main 1 0 (by simpa using h0)
    nlinarith
  · have := main y (-x) (by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring)
    have x2 : 0 < x ^ 2 := by positivity
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 li.le), mul_pos x2 (sub_pos.2 lj)]
end spectrum

/-- `p₀ = c / √N` and `d₀ = (N - 1) p₀`, with `N = 2n`. -/
def p₀ (n : ℕ) : ℝ := c / √(2 * n : ℕ)
def d₀ (n : ℕ) : ℝ := ((2 * n : ℕ) - 1 : ℝ) * p₀ n

lemma c_pos : 0 < c := by unfold c; positivity

lemma d₀_eq {n : ℕ} (hn : 1 ≤ n) : d₀ n = c * √(2 * n : ℕ) - c / √(2 * n : ℕ) := by
  have h : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have q := Real.sq_sqrt h.le
  have r := Real.sqrt_pos.2 h
  unfold d₀ p₀
  field_simp
  rw [q]; ring

lemma tendsto_N : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))

lemma eventually_sqrt (K : ℝ) : ∀ᶠ n : ℕ in atTop, K ≤ √(2 * n : ℕ) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_N).eventually_ge_atTop K

/-- **Theorem A(i)**, as in the article, with `d₀ = D p₀`. -/
theorem theoremA_degrees : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => prob (2 * n) fun F =>
    ∀ i, (1 - ε) * d₀ n ≤ (compat F).degree i ∧ ((compat F).degree i : ℝ) ≤ (1 + ε) * d₀ n) atTop (𝓝 1) := by
  intro ε hε
  have h := theoremDegrees (ε * c / 4) (by have := c_pos; positivity)
  refine Circle.tendsto_of_two _ _ _ h h ?_
  filter_upwards [eventually_sqrt (1 + 4 / ε + 4), eventually_ge_atTop 1] with n hn h1 F hF _ i
  have q := abs_le.1 (hF i)
  have cp := c_pos
  have e4 : 0 < 4 / ε := by positivity
  have r1 : 1 ≤ √(2 * n : ℕ) := by linarith
  have r2 : c / √(2 * n : ℕ) ≤ c := div_le_self cp.le r1
  have r3 : 0 ≤ c / √(2 * n : ℕ) := by positivity
  have r4 : c ≤ ε * c / 4 * √(2 * n : ℕ) := by
    have : 4 / ε ≤ √(2 * n : ℕ) := by linarith
    rw [div_le_iff₀ hε] at this
    nlinarith
  have r5 : 4 * c ≤ c * √(2 * n : ℕ) := by nlinarith
  rw [d₀_eq h1]
  constructor <;> nlinarith [q.1, q.2]

/-- **Theorem A(ii)**, as in the article: eigenvalues with multiplicity, and the Euclidean operator norm. -/
theorem theoremA_spectrum : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => prob (2 * n) fun F =>
    (∀ hA : ((compat F).adjMatrix ℝ).IsHermitian, ∃ i₀, (∀ j, hA.eigenvalues j ≤ hA.eigenvalues i₀) ∧
      ∀ j, j ≠ i₀ → |hA.eigenvalues j| ≤ ε * d₀ n) ∧
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) ((compat F).adjMatrix ℝ - Matrix.of fun _ _ => p₀ n) :
      EuclideanSpace ℝ (Fin (2 * n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n - 1)))‖ ≤ ε * d₀ n) atTop (𝓝 1) := by
  intro ε hε
  have cp := c_pos
  set η := min ε (1 / 4) with hη
  have η0 : 0 < η := by positivity
  have h := theoremSpectrum (η * c / 2) (by positivity)
  refine Circle.tendsto_of_two _ _ _ h (theoremA_degrees (1 / 4) (by norm_num)) ?_
  filter_upwards [eventually_sqrt 2, eventually_ge_atTop 1] with n hn h1 F hF hd
  have r3 : c / √(2 * n : ℕ) ≤ c / 2 := div_le_div_of_nonneg_left cp.le (by norm_num) hn
  have low : c * √(2 * n : ℕ) / 2 ≤ d₀ n := by rw [d₀_eq h1]; nlinarith
  have dpos : 0 < d₀ n := lt_of_lt_of_le (by positivity) low
  have t1 : η * c / 2 * √(2 * n : ℕ) ≤ η * d₀ n := by nlinarith
  have t2 : η * d₀ n ≤ ε * d₀ n := mul_le_mul_of_nonneg_right (min_le_left _ _) dpos.le
  have H : ∀ f g : Fin (2 * n - 1) → ℝ, |∑ i, ∑ k, ((compat F).adjMatrix ℝ i k - p₀ n) * f i * g k| ≤
      η * d₀ n * (√(∑ i, f i ^ 2) * √(∑ k, g k ^ 2)) := fun f g => by
    have := hF f g
    refine le_trans (le_of_eq ?_) (this.trans (mul_le_mul_of_nonneg_right t1 (by positivity)))
    congr 1
  constructor
  · intro hA
    obtain ⟨i₀, a, b⟩ := eigen _ hA (p₀ n) (η * d₀ n) ((1 - 1 / 4) * d₀ n) (by positivity) (by omega)
      (mul_lt_mul_of_pos_right (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) dpos)
      (fun i => by
        have e : ∑ k, (compat F).adjMatrix ℝ i k = (compat F).degree i := by
          simp [SimpleGraph.adjMatrix_apply, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
        rw [e]; exact (hd i).1) H
    exact ⟨i₀, a, fun j hj => (b j hj).trans t2⟩
  · refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_) t2
    set T := Matrix.toEuclideanCLM (𝕜 := ℝ) ((compat F).adjMatrix ℝ - Matrix.of fun _ _ => p₀ n)
    have hT : ∀ i, T x i = ∑ k, ((compat F).adjMatrix ℝ i k - p₀ n) * x k := fun i => by
      simp [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib]
    have nx : ∀ y : EuclideanSpace ℝ (Fin (2 * n - 1)), ‖y‖ = √(∑ i, y i ^ 2) := fun y => by
      rw [EuclideanSpace.norm_eq]; simp
    have b := H (fun i => T x i) (fun k => x k)
    have e : ∑ i, ∑ k, ((compat F).adjMatrix ℝ i k - p₀ n) * T x i * x k = ‖T x‖ ^ 2 := by
      rw [nx, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      refine sum_congr rfl fun i _ => ?_
      rw [sq]; nth_rewrite 3 [hT i]; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e, ← nx, ← nx, abs_of_nonneg (sq_nonneg _)] at b
    rcases (norm_nonneg (T x)).eq_or_lt with q | q
    · rw [← q]; positivity
    · by_contra c'; push Not at c'; nlinarith

/-! ### Theorem B: both statements at once -/

theorem theoremB : Tendsto (fun n : ℕ => prob (2 * n) fun F => (compat F).IsHamiltonian ∧ ∀ i, GroupedWithout F i) atTop (𝓝 1) :=
  Circle.tendsto_of_two _ _ _ theoremCircle theoremGrouping (Eventually.of_forall fun _ _ a b => ⟨a, b⟩)

/-! ### Theorem C: with a sequence `ε_N → 0`, and with `D (log d₀ - 1)` -/

/-- From "for every fixed `ε`" to a sequence `ε_n → 0`. -/
theorem diagonal (X : (n : ℕ) → (Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n))) → ℝ)
    (h : ∀ ε > (0 : ℝ), Tendsto (fun n => prob (2 * n) fun F => X n F ≤ ε) atTop (𝓝 1)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ Tendsto (fun n => prob (2 * n) fun F => X n F ≤ e n) atTop (𝓝 1) := by
  have k : ∀ m : ℕ, ∃ n₀, ∀ n ≥ n₀, 1 - 1 / ((m : ℝ) + 1) < prob (2 * n) fun F => X n F ≤ 1 / ((m : ℝ) + 1) := fun m =>
    eventually_atTop.1 ((h (1 / ((m : ℝ) + 1)) (by positivity)).eventually_const_lt (by simp; positivity))
  choose a ha using k
  let M : ℕ → ℕ := fun n => Nat.findGreatest (fun m => a m ≤ n) n
  have M1 : ∀ n, a 0 ≤ n → a (M n) ≤ n := fun n hn => Nat.findGreatest_spec (P := fun m => a m ≤ n) (Nat.zero_le n) hn
  have M2 : Tendsto M atTop atTop := tendsto_atTop.2 fun m => by
    filter_upwards [eventually_ge_atTop (max m (a m))] with n hn
    exact Nat.le_findGreatest (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)
  have z : Tendsto (fun n => 1 / ((M n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp M2
  refine ⟨_, z, tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using z.const_sub 1) tendsto_const_nhds ?_
    (Eventually.of_forall fun n => Circle.prob_le_one' _ _)⟩
  filter_upwards [eventually_ge_atTop (a 0)] with n hn
  simpa using (ha (M n) n (M1 n hn)).le

/-- **Theorem C**, both forms. -/
theorem theoremC : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => prob (2 * n) fun F =>
      |Real.log (circularOrders F) - ((2 * n : ℕ) - 1 : ℝ) * (Real.log (d₀ n) - 1)| ≤ e n * (2 * n : ℕ)) atTop (𝓝 1) := by
  set g : ℕ → ℝ := fun n => (2 * n : ℕ) / 2 * Real.log (2 * n : ℕ) + (Real.log c - 1) * (2 * n : ℕ)
  set g' : ℕ → ℝ := fun n => ((2 * n : ℕ) - 1 : ℝ) * (Real.log (d₀ n) - 1)
  have lim : Tendsto (fun n => (g' n - g n) / (2 * n : ℕ)) atTop (𝓝 0) := by
    have key : ∀ x : ℝ, 1 < x → ((x - 1) * (Real.log ((x - 1) * (c / √x)) - 1) - (x / 2 * Real.log x + (Real.log c - 1) * x)) / x =
        (1 - 1 / x) * Real.log (1 - 1 / x) - (Real.log x / x) / 2 - (Real.log c - 1) * (1 / x) := by
      intro x hx
      have x0 : 0 < x := by linarith
      have e1 : Real.log ((x - 1) * (c / √x)) = Real.log (1 - 1 / x) + Real.log x / 2 + Real.log c := by
        have : (x - 1) = (1 - 1 / x) * x := by field_simp
        have p1 : 0 < 1 - 1 / x := by rw [sub_pos, div_lt_one x0]; exact hx
        rw [Real.log_mul (by linarith) (by have := c_pos; positivity), Real.log_div c_pos.ne' (Real.sqrt_pos.2 x0).ne', Real.log_sqrt x0.le,
          this, Real.log_mul p1.ne' x0.ne']
        ring
      rw [e1]; field_simp; ring
    have i0 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero
    have i1 : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 1) := by simpa using i0.const_sub 1
    have i2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have i3 : Tendsto (fun x : ℝ => (1 - 1 / x) * Real.log (1 - 1 / x) - (Real.log x / x) / 2 - (Real.log c - 1) * (1 / x)) atTop (𝓝 0) := by
      have := ((i1.mul (i1.log one_ne_zero)).sub (i2.div_const 2)).sub (i0.const_mul (Real.log c - 1))
      simpa using this
    refine (i3.comp tendsto_N).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (1 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (by omega : 1 < 2 * n)
    exact (key _ this).symm
  obtain ⟨e, e0, he⟩ := diagonal (fun n F => |Real.log (circularOrders F) - g' n| / (2 * n : ℕ)) (fun ε hε => by
    refine Circle.tendsto_of_two _ _ _ (theoremCount (ε / 2) (by positivity)) (theoremCount (ε / 2) (by positivity)) ?_
    filter_upwards [(Metric.tendsto_nhds.1 lim) (ε / 2) (by positivity), eventually_ge_atTop 1] with n h1 hn F hF _
    have N0 : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (by omega : 0 < 2 * n)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos N0, div_lt_iff₀ N0] at h1
    rw [div_le_iff₀ N0]
    simp only [g] at h1
    have a := abs_le.1 hF
    have b := abs_le.1 h1.le
    exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩)
  refine ⟨e, e0, he.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have N0 : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (by omega : 0 < 2 * n)
  congr 1
  funext F
  exact propext (div_le_iff₀ N0)

end
end CircularSchedules.ArticleForm
