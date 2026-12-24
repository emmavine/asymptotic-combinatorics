module

public import DenseHost.Switch.Recursion

@[expose] public section

/-!
# Good factors from a norm bound; extension counts

* `goodA_of_norm`: if `‖(G \ A)/l - J/N‖ ≤ θ ≤ 1` then `A` is good with `η = θ^(t-1)`, `n = 2t`;
* `goodA_sparse`: this holds with `θ = 2(‖R‖ + k/g)` for every `k`-factor, `2k ≤ g`;
* `card_ext_le`: a connected graph has at most `Δ^(v-|R|)` homomorphisms into a graph of maximal degree `Δ` with
  prescribed values on a nonempty set `R`.
-/

namespace DenseHost.Switch

open Finset OneFactorizations
open scoped Classical

noncomputable section

variable {N n g k l : ℕ}

lemma opNorm_pairs {Y : ℕ → Matrix (Fin N) (Fin N) ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (h1 : ∀ i, opNorm (Y i) ≤ 1)
    (h2 : ∀ i, opNorm (Y i) * opNorm (Y (i + 1)) ≤ θ) : ∀ s i, opNorm (mprod Y i (2 * s + 1)) ≤ θ ^ s := by
  intro s
  induction s with
  | zero => intro i; simpa [mprod_one] using h1 i
  | succ s ih =>
    intro i
    rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 1 + 1 by ring, mprod_succ, mprod_succ, ← Matrix.mul_assoc]
    refine (opNorm_mul_le _ _).trans ?_
    calc _ ≤ θ * θ ^ s := mul_le_mul ((opNorm_mul_le _ _).trans (h2 i)) (ih _) (opNorm_nonneg _) hθ
      _ = _ := by rw [pow_succ]; ring

/-- Good factors from a norm bound for the complement in the host. -/
theorem goodA_of_norm {G A : SimpleGraph (Fin N)} (hN : 0 < N) (hB : IsRegular (G \ A) l) (hA : IsRegular A k) (hl : 0 < l)
    (hk : 0 < k) {θ : ℝ} (hθ : 0 ≤ θ) (h : opNorm (centred (G \ A) l) ≤ θ) {s : ℕ} (hn : n = 2 * (s + 1)) :
    GoodA n G A l k (θ ^ s) := by
  have key : ∀ (H₀ H₁ : SimpleGraph (Fin N)) (h₀ h₁ : ℕ), IsRegular H₀ h₀ → IsRegular H₁ h₁ → 0 < h₀ → 0 < h₁ →
      opNorm (centred H₀ h₀) * opNorm (centred H₁ h₁) ≤ θ →
      ∀ v w, |mprod (nM H₀ H₁ h₀ h₁) 1 (n - 1) v w - 1 / N| ≤ θ ^ s := by
    intro H₀ H₁ h₀ h₁ r0 r1 p0 p1 hp v w
    have hds := ds_nM r0 r1 p0 p1
    have e1 := mprod_cent hN hds (2 * s) 1
    rw [show n - 1 = 2 * s + 1 by omega]
    have e2 : mprod (nM H₀ H₁ h₀ h₁) 1 (2 * s + 1) v w - 1 / N =
        mprod (fun i => cent (nM H₀ H₁ h₀ h₁ i)) 1 (2 * s + 1) v w := by rw [e1]; rfl
    rw [e2]
    refine (abs_entry_le _ _ _).trans (opNorm_pairs hθ (fun i => ?_) (fun i => ?_) s 1)
    · unfold nM; split_ifs <;> rw [cent_nadj]
      · exact opNorm_centred_le_one r0 p0
      · exact opNorm_centred_le_one r1 p1
    · unfold nM
      by_cases hi : Even i
      · rw [if_pos hi, if_neg (by rw [Nat.even_add_one]; exact not_not.2 hi), cent_nadj, cent_nadj]; exact hp
      · rw [if_neg hi, if_pos (by rw [Nat.even_add_one]; exact hi), cent_nadj, cent_nadj, mul_comm]; exact hp
  have hA1 := opNorm_centred_le_one hA hk
  constructor
  · refine key _ _ _ _ hB hA hl hk ?_
    calc _ ≤ θ * 1 := mul_le_mul h hA1 (opNorm_nonneg _) hθ
      _ = θ := mul_one _
  · refine key _ _ _ _ hA hB hk hl ?_
    calc _ ≤ 1 * θ := mul_le_mul hA1 h (opNorm_nonneg _) zero_le_one
      _ = θ := one_mul _

/-- The centred matrix of the complement of a factor. -/
lemma centred_sdiff {G A : SimpleGraph (Fin N)} (hA : A ∈ factors G k) (hkg : k < g) (hN : 0 < N) :
    centred (G \ A) (g - k) = ((g : ℝ) / (g - k)) • centred G g + (-((k : ℝ) / (g - k))) • centred A k := by
  obtain ⟨h1, h2⟩ := mem_factors.1 hA
  have hkg' : (k : ℝ) < g := by exact_mod_cast hkg
  have hg : (0 : ℝ) < g := lt_of_le_of_lt (Nat.cast_nonneg k) hkg'
  have hl0 : (g : ℝ) - k ≠ 0 := by linarith
  have hN' : (N : ℝ) ≠ 0 := by positivity
  ext u v
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  simp only [centred, Matrix.of_apply, smul_eq_mul, Nat.cast_sub hkg.le]
  have ha : adj (G \ A) u v = adj G u v - adj A u v := by
    simp only [adj, Matrix.of_apply, SimpleGraph.sdiff_adj]
    by_cases h3 : A.Adj u v
    · simp [h3, h2 h3]
    · simp [h3]
  rw [ha]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hA0 : adj A u v = 0 := by
      have h3 := sum_adj (isRegular_iff.2 h1) u
      rw [Nat.cast_zero] at h3
      exact (sum_eq_zero_iff_of_nonneg fun w _ => adj_nonneg A u w).1 h3 v (mem_univ v)
    rw [hA0]; simp; field_simp
  · have hk' : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- For every `k`-factor, `2k ≤ g`: `‖(G \ A)/l - J/N‖ ≤ 2(‖R‖ + (k/g) ‖A/k - J/N‖)`. -/
lemma opNorm_sdiff_le {G A : SimpleGraph (Fin N)} (hA : A ∈ factors G k) (hk : 0 < k) (hkg : 2 * k ≤ g) (hN : 0 < N) :
    opNorm (centred (G \ A) (g - k)) ≤ 2 * (opNorm (centred G g) + k / g * opNorm (centred A k)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkg' : 2 * (k : ℝ) ≤ g := by exact_mod_cast hkg
  have hg : (0 : ℝ) < g := by linarith
  have hl0 : (0 : ℝ) < g - k := by linarith
  rw [centred_sdiff hA (by omega) hN]
  refine (opNorm_add_le _ _).trans ?_
  rw [opNorm_smul, opNorm_smul, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have a2 : (g : ℝ) / (g - k) ≤ 2 := by rw [div_le_iff₀ hl0]; linarith
  have a3 : (k : ℝ) / (g - k) ≤ 2 * (k / g) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hl0 hg]; nlinarith
  have b1 := mul_le_mul_of_nonneg_right a2 (opNorm_nonneg (centred G g))
  have b2 := mul_le_mul_of_nonneg_right a3 (opNorm_nonneg (centred A k))
  linarith

/-- In the sparse regime every factor is good. -/
theorem goodA_sparse {G A : SimpleGraph (Fin N)} (hN : 0 < N) (hG : IsRegular G g) (hA : A ∈ factors G k) (hk : 0 < k)
    (hkg : 2 * k ≤ g) {θ : ℝ} (h : 2 * (opNorm (centred G g) + k / g) ≤ θ) {s : ℕ} (hn : n = 2 * (s + 1)) :
    GoodA n G A (g - k) k (θ ^ s) := by
  have hAr := isRegular_iff.2 (mem_factors.1 hA).1
  have h1 := opNorm_centred_le_one hAr hk
  have h2 := opNorm_sdiff_le hA hk hkg hN
  have h3 : (k : ℝ) / g * opNorm (centred A k) ≤ k / g := mul_le_of_le_one_right (by positivity) h1
  have h4 : opNorm (centred (G \ A) (g - k)) ≤ θ := by linarith
  exact goodA_of_norm hN (regular_sdiff hG hA) hAr (by omega) hk ((opNorm_nonneg _).trans h4) h4 hn

/-! ## Extensions of partial homomorphisms -/

/-- A connected graph has at most `Δ^t` homomorphisms into a graph of maximal degree `≤ Δ` with prescribed values on a
nonempty set of all but `t` vertices. -/
theorem card_ext_le {v : ℕ} {F : SimpleGraph (Fin v)} (hF : F.Connected) (K : SimpleGraph (Fin N)) {Δ : ℕ}
    (hK : ∀ u, (univ.filter (K.Adj u)).card ≤ Δ) : ∀ (t : ℕ) (R : Finset (Fin v)), R.Nonempty → R.card + t = v →
    ∀ ψ : Fin v → Fin N, (univ.filter fun φ : Fin v → Fin N => (∀ a ∈ R, φ a = ψ a) ∧ ∀ a b, F.Adj a b → K.Adj (φ a) (φ b)).card ≤ Δ ^ t := by
  intro t
  induction t with
  | zero =>
    intro R _ hR ψ
    have hRu : R = univ := by rw [← card_eq_iff_eq_univ, Fintype.card_fin]; omega
    rw [pow_zero, card_le_one]
    intro φ hφ φ' hφ'
    funext a
    rw [(mem_filter.1 hφ).2.1 a (hRu ▸ mem_univ a), (mem_filter.1 hφ').2.1 a (hRu ▸ mem_univ a)]
  | succ t ih =>
    intro R hRne hR ψ
    -- an edge leaving `R`
    obtain ⟨r, hr, x, hx, hrx⟩ : ∃ r ∈ R, ∃ x ∉ R, F.Adj r x := by
      by_contra hcon
      push Not at hcon
      obtain ⟨r0, hr0⟩ := hRne
      obtain ⟨y, hy⟩ : ∃ y, y ∉ R := by
        by_contra h
        push Not at h
        have : R = univ := eq_univ_iff_forall.2 h
        rw [this, card_univ, Fintype.card_fin] at hR; omega
      obtain ⟨p⟩ := hF.preconnected r0 y
      have : ∀ {a b : Fin v} (p : F.Walk a b), a ∈ R → b ∈ R := by
        intro a b p
        induction p with
        | nil => exact id
        | cons h _ ihp => intro ha; exact ihp (by by_contra hn; exact hcon _ ha _ hn h)
      exact hy (this p hr0)
    have hsub : (univ.filter fun φ : Fin v → Fin N => (∀ a ∈ R, φ a = ψ a) ∧ ∀ a b, F.Adj a b → K.Adj (φ a) (φ b)) ⊆
        (univ.filter (K.Adj (ψ r))).biUnion fun w => univ.filter fun φ : Fin v → Fin N =>
          (∀ a ∈ insert x R, φ a = Function.update ψ x w a) ∧ ∀ a b, F.Adj a b → K.Adj (φ a) (φ b) := by
      intro φ hφ
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hφ
      refine mem_biUnion.2 ⟨φ x, mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, fun a ha => ?_, h2⟩⟩
      · rw [← h1 r hr]; exact h2 _ _ hrx
      · by_cases hax : a = x
        · subst hax; rw [Function.update_self]
        · rw [Function.update_of_ne hax]
          exact h1 a ((mem_insert.1 ha).resolve_left hax)
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc _ ≤ ∑ w ∈ univ.filter (K.Adj (ψ r)), Δ ^ t := by
          refine sum_le_sum fun w _ => ih (insert x R) (insert_nonempty _ _) ?_ _
          rw [card_insert_of_notMem hx]; omega
      _ = (univ.filter (K.Adj (ψ r))).card * Δ ^ t := by rw [sum_const, smul_eq_mul]
      _ ≤ Δ * Δ ^ t := Nat.mul_le_mul_right _ (hK _)
      _ = _ := by rw [pow_succ, mul_comm]

end

end DenseHost.Switch
