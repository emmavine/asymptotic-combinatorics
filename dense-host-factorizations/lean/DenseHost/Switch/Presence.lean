module

public import DenseHost.Switch.Count

@[expose] public section

/-!
# The presence lemma (Lemma 7.4 of the article)

For a dense host `G` with `‖A/g - J/N‖ ≤ 1/10`, every law on its `k`-factors whose ratios along alternating exchanges of a
fixed length are bounded by `M` satisfies `P(F ⊂ A) ≤ (C M k/N)^|F|` for every bounded set `F` of edges (`presence`).
In particular this holds for the uniform `k`-factor (`presence_uniform`), and for `k = 1` for the uniform perfect matching.
No lower bound on the density other than `g ≥ c₀ N` is used, and no hypothesis on `k`.
-/

namespace DenseHost.Switch

open Finset OneFactorizations
open scoped Classical

noncomputable section

variable {N n k l g : ℕ}

/-! ## Centred products -/

/-- `X - J/N`. -/
def cent (X : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u v => X u v - 1 / N

lemma cent_mul (hN : 0 < N) {P Q : Matrix (Fin N) (Fin N) ℝ} (hP : DS P) (hQ : DS Q) :
    cent P * cent Q = cent (P * Q) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  ext u v
  simp only [cent, Matrix.mul_apply, Matrix.of_apply]
  have : ∀ w, (P u w - 1 / N) * (Q w v - 1 / N) = P u w * Q w v - (1 / N) * P u w - (1 / N) * Q w v + 1 / N * (1 / N) := by
    intro w; ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hP.row, hQ.col, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

lemma mprod_cent (hN : 0 < N) {X : ℕ → Matrix (Fin N) (Fin N) ℝ} (hX : ∀ i, DS (X i)) : ∀ n i,
    mprod (fun i => cent (X i)) i (n + 1) = cent (mprod X i (n + 1)) := by
  intro n
  induction n with
  | zero => intro i; simp [mprod_one]
  | succ n ih =>
    intro i
    rw [mprod_succ, ih, cent_mul hN (hX i) (DS.mprod hX _ _)]
    rfl

lemma cent_nadj (H : SimpleGraph (Fin N)) (h : ℕ) : cent (nadj H h) = centred H h := by
  ext u v
  simp only [cent, centred, Matrix.of_apply, nadj_apply]
  rw [div_eq_inv_mul (adj H u v)]

/-- `‖A/k - J/N‖ ≤ 1`. -/
lemma opNorm_centred_le_one {A : SimpleGraph (Fin N)} (hA : IsRegular A k) (hk : 0 < k) : opNorm (centred A k) ≤ 1 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have e : centred A k = (k : ℝ)⁻¹ • (adj A * proj N) := by
    ext u v
    rw [Matrix.smul_apply, Matrix.mul_apply]
    have e1 : ∀ w, adj A u w * proj N w v = (if w = v then adj A u w else 0) - adj A u w * (1 / N) := by
      intro w; simp only [proj, Matrix.of_apply]; split_ifs <;> ring
    rw [sum_congr rfl fun w _ => e1 w, sum_sub_distrib, ← sum_mul, sum_adj hA, sum_ite_eq' univ v]
    simp only [mem_univ, if_true, centred, Matrix.of_apply, smul_eq_mul]
    field_simp
  rw [e, opNorm_smul, abs_of_pos (by positivity)]
  have h1 := (opNorm_mul_le (adj A) (proj N)).trans
    (mul_le_mul (opNorm_adj_le hA) opNorm_proj_le (opNorm_nonneg _) (Nat.cast_nonneg _))
  calc (k : ℝ)⁻¹ * opNorm (adj A * proj N) ≤ (k : ℝ)⁻¹ * (k * 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := by field_simp

/-- The norm of an alternating product which begins and ends inside `A`. -/
lemma opNorm_alternating {Y : ℕ → Matrix (Fin N) (Fin N) ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (h1 : ∀ i, ¬Even i → opNorm (Y i) ≤ 1)
    (h2 : ∀ i, Even i → opNorm (Y i) ≤ θ) : ∀ s i, ¬Even i → opNorm (mprod Y i (2 * s + 1)) ≤ θ ^ s := by
  intro s
  induction s with
  | zero => intro i hi; simpa [mprod_one] using h1 i hi
  | succ s ih =>
    intro i hi
    have hi1 : Even (i + 1) := by rw [Nat.even_add_one]; exact hi
    have hi2 : ¬Even (i + 1 + 1) := by rw [Nat.even_add_one]; exact not_not.2 hi1
    rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 1 + 1 by ring, mprod_succ, mprod_succ]
    refine (opNorm_mul_le _ _).trans ?_
    have h3 := (opNorm_mul_le (Y (i + 1)) (mprod Y (i + 1 + 1) (2 * s + 1))).trans
      (mul_le_mul (h2 _ hi1) (ih _ hi2) (opNorm_nonneg _) hθ)
    calc _ ≤ 1 * (θ * θ ^ s) := mul_le_mul (h1 i hi) h3 (opNorm_nonneg _) zero_le_one
      _ = _ := by rw [pow_succ]; ring

/-- An entry of `A K B`. -/
lemma entry_sq_le (A K B : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N) :
    ((A * K * B) x y) ^ 2 ≤ (∑ u, A x u ^ 2) * (opNorm K ^ 2 * ∑ v, B v y ^ 2) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  have := (opNorm_le_iff K (opNorm_nonneg K)).1 le_rfl fun v => B v y
  simpa only [Matrix.mul_apply] using this

lemma sum_cent_sq (hN : 0 < N) {f : Fin N → ℝ} (h0 : ∀ u, 0 ≤ f u) (h1 : ∑ u, f u = 1) {β : ℝ} (hβ : ∀ u, f u ≤ β) :
    ∑ u, (f u - 1 / N) ^ 2 ≤ β := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have e : ∑ u, (f u - 1 / N) ^ 2 = ∑ u, f u ^ 2 - 1 / N := by
    have : ∀ u, (f u - 1 / N) ^ 2 = f u ^ 2 - 2 / N * f u + 1 / N * (1 / N) := by intro u; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have h2 : ∑ u, f u ^ 2 ≤ β := by
    calc ∑ u, f u ^ 2 ≤ ∑ u, β * f u := sum_le_sum fun u _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hβ u) (h0 u)
      _ = β := by rw [← mul_sum, h1, mul_one]
  have : (0 : ℝ) ≤ 1 / N := by positivity
  linarith

/-- The total weight of the alternating sequences beginning and ending outside `A`. -/
lemma mprod_lower {B A : SimpleGraph (Fin N)} (hN : 0 < N) (hB : IsRegular B l) (hA : IsRegular A k) (hl : 0 < l)
    (hk : 0 < k) {θ : ℝ} (hθ : 0 ≤ θ) (h : opNorm (centred B l) ≤ θ) (s : ℕ) (x y : Fin N) :
    |mprod (nM B A l k) 0 (2 * (s + 1) + 1) x y - 1 / N| ≤ (l : ℝ)⁻¹ * θ ^ s := by
  have hds := ds_nM hB hA hl hk
  have e : mprod (nM B A l k) 0 (2 * (s + 1) + 1) x y - 1 / N =
      (cent (nM B A l k 0) * mprod (fun i => cent (nM B A l k i)) 1 (2 * s + 1) * cent (nM B A l k (2 * s + 2))) x y := by
    have h1 := mprod_cent hN hds (2 * (s + 1)) 0
    have h2 : mprod (fun i => cent (nM B A l k i)) 0 (2 * (s + 1) + 1) =
        cent (nM B A l k 0) * mprod (fun i => cent (nM B A l k i)) 1 (2 * s + 1) * cent (nM B A l k (2 * s + 2)) := by
      rw [show 2 * (s + 1) + 1 = 1 + (2 * s + 1) + 1 by ring, mprod_add, mprod_add, mprod_one, mprod_one]
      congr 2; ring_nf
    rw [← h2, h1]; rfl
  have hK : opNorm (mprod (fun i => cent (nM B A l k i)) 1 (2 * s + 1)) ≤ θ ^ s := by
    refine opNorm_alternating hθ (fun i hi => ?_) (fun i hi => ?_) s 1 (by decide)
    · simp only [nM, if_neg hi, cent_nadj]; exact opNorm_centred_le_one hA hk
    · simp only [nM, if_pos hi, cent_nadj]; exact h
  have hle : ∀ i, Even i → ∀ u v, nM B A l k i u v ≤ (l : ℝ)⁻¹ := by
    intro i hi u v; simp only [nM, if_pos hi]; exact nadj_le _ _ _ _
  have h3 := entry_sq_le (cent (nM B A l k 0)) (mprod (fun i => cent (nM B A l k i)) 1 (2 * s + 1))
    (cent (nM B A l k (2 * s + 2))) x y
  have r1 : ∑ u, cent (nM B A l k 0) x u ^ 2 ≤ (l : ℝ)⁻¹ :=
    sum_cent_sq hN ((hds 0).nonneg x) ((hds 0).row x) (hle 0 (by decide) x)
  have r2 : ∑ v, cent (nM B A l k (2 * s + 2)) v y ^ 2 ≤ (l : ℝ)⁻¹ :=
    sum_cent_sq hN (fun v => (hds _).nonneg v y) ((hds _).col y) fun v => hle _ ⟨s + 1, by ring⟩ v y
  rw [← e] at h3
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine h3.trans ?_
  have hK2 : opNorm (mprod (fun i => cent (nM B A l k i)) 1 (2 * s + 1)) ^ 2 ≤ (θ ^ s) ^ 2 :=
    pow_le_pow_left₀ (opNorm_nonneg _) hK 2
  calc _ ≤ (l : ℝ)⁻¹ * ((θ ^ s) ^ 2 * (l : ℝ)⁻¹) := by
        refine mul_le_mul r1 (mul_le_mul hK2 r2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) ?_ (by positivity)
        exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

/-! ## The complement of a factor in the host -/

lemma regular_sdiff {G A : SimpleGraph (Fin N)} (hG : IsRegular G g) (hA : A ∈ factors G k) :
    IsRegular (G \ A) (g - k) := by
  obtain ⟨h1, h2⟩ := mem_factors.1 hA
  rw [← isRegular_iff] at h1
  intro v
  have hs : univ.filter (A.Adj v) ⊆ univ.filter (G.Adj v) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact h2 hw
  have e : (univ.filter (G.Adj v) \ univ.filter (A.Adj v)).card = g - k := by
    rw [card_sdiff_of_subset hs, hG v, h1 v]
  rw [← e]
  congr 1
  ext w
  simp [SimpleGraph.sdiff_adj]

lemma opNorm_sdiff {G A : SimpleGraph (Fin N)} (hG : IsRegular G g) (hA : A ∈ factors G k) (hk : 0 < k)
    (hkg : 10 * k ≤ g) (hR : opNorm (centred G g) ≤ 1 / 10) : opNorm (centred (G \ A) (g - k)) ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := mem_factors.1 hA
  rw [← isRegular_iff] at h1
  have hg : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkg' : 10 * (k : ℝ) ≤ g := by exact_mod_cast hkg
  have hl : ((g - k : ℕ) : ℝ) = g - k := Nat.cast_sub (by omega)
  have hl0 : (0 : ℝ) < g - k := by linarith
  have e : centred (G \ A) (g - k) = ((g : ℝ) / (g - k)) • centred G g + (-((k : ℝ) / (g - k))) • centred A k := by
    ext u v
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp only [centred, Matrix.of_apply, smul_eq_mul, hl]
    have ha : adj (G \ A) u v = adj G u v - adj A u v := by
      simp only [adj, Matrix.of_apply, SimpleGraph.sdiff_adj]
      by_cases h3 : A.Adj u v
      · simp [h3, h2 h3]
      · simp [h3]
    rw [ha]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact u.elim0
    have hN' : (N : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [e]
  refine (opNorm_add_le _ _).trans ?_
  rw [opNorm_smul, opNorm_smul, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have a1 := opNorm_centred_le_one h1 hk
  have a2 : (g : ℝ) / (g - k) ≤ 10 / 9 := by rw [div_le_div_iff₀ hl0 (by norm_num)]; linarith
  have a3 : (k : ℝ) / (g - k) ≤ 1 / 9 := by rw [div_le_div_iff₀ hl0 (by norm_num)]; linarith
  calc _ ≤ 10 / 9 * (1 / 10) + 1 / 9 * 1 := add_le_add
        (mul_le_mul a2 hR (opNorm_nonneg _) (by norm_num)) (mul_le_mul a3 a1 (opNorm_nonneg _) (by norm_num))
    _ ≤ 1 / 4 := by norm_num

/-! ## The lemma -/

/-- The weight of the factors which contain `E`. -/
def wIn (G : SimpleGraph (Fin N)) (k : ℕ) (ρ : SimpleGraph (Fin N) → ℝ) (E : Finset (Sym2 (Fin N))) : ℝ :=
  ∑ A ∈ (factors G k).filter (fun A => ∀ e ∈ E, e ∈ A.edgeSet), ρ A

lemma wIn_nonneg {G : SimpleGraph (Fin N)} {ρ : SimpleGraph (Fin N) → ℝ} (hρ : ∀ A, 0 ≤ ρ A)
    (E : Finset (Sym2 (Fin N))) : 0 ≤ wIn G k ρ E := sum_nonneg fun A _ => hρ A

/-- One more edge, small degree `k ≤ g/10`. -/
lemma presence_step {G : SimpleGraph (Fin N)} (hG : IsRegular G g) (hR : opNorm (centred G g) ≤ 1 / 10)
    {c₀ : ℝ} (hc : 0 < c₀) (hg : c₀ * N ≤ g) (hk : 0 < k) (hkg : 10 * k ≤ g) {s m : ℕ}
    (hs : 10 / (9 * c₀) * (1 / 4) ^ s ≤ 1 / 4)
    (hN : 4 * (((2 * (s + 1) : ℕ) : ℝ) ^ 2 + 2 * (2 * (s + 1) : ℕ) + 2 * (2 * (s + 1) : ℕ) * m) * (10 / (9 * c₀)) ^ 2 ≤ N)
    (ρ : SimpleGraph (Fin N) → ℝ) (hρ : ∀ A, 0 ≤ ρ A) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ A ∈ factors G k, ∀ c : Fin (2 * (s + 1) + 2) → Fin N, Function.Injective c → toggle A c ∈ factors G k →
      ρ A ≤ M * ρ (toggle A c))
    (E : Finset (Sym2 (Fin N))) (hE : E.card ≤ m) {x y : Fin N} (hxy : x ≠ y) (hxyE : s(x, y) ∉ E) :
    wIn G k ρ (insert s(x, y) E) ≤ 2 * (10 / (9 * c₀)) ^ 2 * M * (k / N) * wIn G k ρ E := by
  have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  set l := g - k with hl
  have hl0 : 0 < l := by omega
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set b : ℝ := 10 / (9 * c₀) with hb
  have hb0 : 0 < b := by positivity
  have hβ : (l : ℝ)⁻¹ ≤ b / N := by
    have h1 : 9 * (g : ℝ) ≤ 10 * l := by exact_mod_cast (by omega : 9 * g ≤ 10 * l)
    rw [inv_eq_one_div, div_le_div_iff₀ hl' hN', hb, one_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  set n := 2 * (s + 1) with hn
  have hneven : Even n := ⟨s + 1, by omega⟩
  -- lower bound for the number of removal sequences
  have hlow : ∀ A ∈ (factors G k).filter (fun A => (∀ e ∈ E, e ∈ A.edgeSet) ∧ A.Adj x y),
      l * ((l : ℝ) * k) ^ (s + 1) * (1 / (2 * N)) ≤ (remSeq n G A E x y).card := by
    intro A hA
    obtain ⟨hA1, hA2, hA3⟩ := mem_filter.1 hA
    have hAr := isRegular_iff.2 (mem_factors.1 hA1).1
    have hBr := regular_sdiff hG hA1
    have h1 := remSeq_lower hBr hAr hl0 hk hneven E hA2 hxy
    have h2 := mprod_lower hN0 hBr hAr hl0 hk (by norm_num) (opNorm_sdiff hG hA1 hk hkg hR) s x y
    rw [hn, dprod_odd, ← hn] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1
    have h3 : (l : ℝ)⁻¹ * (1 / 4) ^ s ≤ 1 / (4 * N) := by
      calc (l : ℝ)⁻¹ * (1 / 4) ^ s ≤ b / N * (1 / 4) ^ s := mul_le_mul_of_nonneg_right hβ (by positivity)
        _ = b * (1 / 4) ^ s / N := by ring
        _ ≤ 1 / 4 / N := div_le_div_of_nonneg_right hs hN'.le
        _ = 1 / (4 * N) := by field_simp
    have h4 : ((n : ℝ) ^ 2 + 2 * n + 2 * n * E.card) * ((l : ℝ)⁻¹) ^ 2 ≤ 1 / (4 * N) := by
      have hEm : (E.card : ℝ) ≤ m := by exact_mod_cast hE
      calc ((n : ℝ) ^ 2 + 2 * n + 2 * n * E.card) * ((l : ℝ)⁻¹) ^ 2
          ≤ ((n : ℝ) ^ 2 + 2 * n + 2 * n * m) * (b / N) ^ 2 := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hβ 2) (by positivity) (by positivity)
            have : (0 : ℝ) ≤ 2 * n := by positivity
            nlinarith
        _ = (4 * ((n : ℝ) ^ 2 + 2 * n + 2 * n * m) * b ^ 2) / (4 * N ^ 2) := by ring
        _ ≤ N / (4 * N ^ 2) := div_le_div_of_nonneg_right hN (by positivity)
        _ = 1 / (4 * N) := by field_simp
    have h5 := (abs_le.1 h2).1
    have h6 : (1 : ℝ) / (2 * N) = 1 / N - 1 / (4 * N) - 1 / (4 * N) := by field_simp; norm_num
    rw [h6]
    linarith
  -- upper bound for the number of addition sequences
  have hup : ∀ A ∈ (factors G k).filter (fun A => (∀ e ∈ E, e ∈ A.edgeSet) ∧ ¬A.Adj x y),
      ((addSeq n G A x y).card : ℝ) ≤ k * ((k : ℝ) * l) ^ (s + 1) * (l : ℝ)⁻¹ := by
    intro A hA
    obtain ⟨hA1, -⟩ := mem_filter.1 hA
    exact addSeq_upper (regular_sdiff hG hA1) (isRegular_iff.2 (mem_factors.1 hA1).1) hl0 hk (by omega) x y
  have hcount := switch_count hneven ρ hρ hM0 hM E hxyE
  have e1 : wIn G k ρ (insert s(x, y) E) =
      ∑ A ∈ (factors G k).filter (fun A => (∀ e ∈ E, e ∈ A.edgeSet) ∧ A.Adj x y), ρ A := by
    unfold wIn
    refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
    simp only [mem_insert, forall_eq_or_imp, SimpleGraph.mem_edgeSet]
    exact and_comm
  have e2 : ∑ A ∈ (factors G k).filter (fun A => (∀ e ∈ E, e ∈ A.edgeSet) ∧ ¬A.Adj x y), ρ A ≤ wIn G k ρ E := by
    refine sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A _ _ => hρ A
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hA
    exact mem_filter.2 ⟨h1, h2⟩
  have hD : (0 : ℝ) < l * ((l : ℝ) * k) ^ (s + 1) := by positivity
  have h7 : wIn G k ρ (insert s(x, y) E) * (l * ((l : ℝ) * k) ^ (s + 1) * (1 / (2 * N))) ≤
      M * (wIn G k ρ E * (k * ((k : ℝ) * l) ^ (s + 1) * (l : ℝ)⁻¹)) := by
    calc _ ≤ ∑ A ∈ (factors G k).filter (fun A => (∀ e ∈ E, e ∈ A.edgeSet) ∧ A.Adj x y),
          ρ A * (remSeq n G A E x y).card := by
          rw [e1, sum_mul]
          exact sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hlow A hA) (hρ A)
      _ ≤ _ := hcount
      _ ≤ M * (wIn G k ρ E * (k * ((k : ℝ) * l) ^ (s + 1) * (l : ℝ)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          refine le_trans ?_ (mul_le_mul_of_nonneg_right e2 (by positivity))
          rw [sum_mul]
          exact sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hup A hA) (hρ A)
  -- division
  have h8 : wIn G k ρ (insert s(x, y) E) ≤ 2 * N * M * k * ((l : ℝ)⁻¹) ^ 2 * wIn G k ρ E := by
    have hD' : (0 : ℝ) < l * ((l : ℝ) * k) ^ (s + 1) * (1 / (2 * N)) := by positivity
    rw [← mul_le_mul_iff_left₀ hD']
    refine h7.trans_eq ?_
    rw [mul_comm (k : ℝ) l]
    field_simp
  refine h8.trans (mul_le_mul_of_nonneg_right ?_ (wIn_nonneg hρ E))
  calc 2 * N * M * k * ((l : ℝ)⁻¹) ^ 2 ≤ 2 * N * M * k * (b / N) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβ 2) (by positivity)
    _ = 2 * b ^ 2 * M * (k / N) := by field_simp

/-- **Lemma 7.4.** `P(F ⊂ A) ≤ (C M k/N)^|F|` for the laws on the `k`-factors of a dense host whose ratios along the
alternating exchanges of length `2s + 4` are at most `M`; `s`, `C` depend on `c₀` only, `N₀` on `c₀` and the bound for
`|F|`. -/
theorem presence {c₀ : ℝ} (hc : 0 < c₀) : ∃ (s : ℕ) (C : ℝ), 0 < C ∧ ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (g : ℕ)
    (G : SimpleGraph (Fin N)), IsRegular G g → c₀ * N ≤ g → opNorm (centred G g) ≤ 1 / 10 → ∀ k : ℕ, 0 < k →
    ∀ (ρ : SimpleGraph (Fin N) → ℝ), (∀ A, 0 ≤ ρ A) → ∀ M : ℝ, 1 ≤ M →
      (∀ A ∈ factors G k, ∀ c : Fin (2 * (s + 1) + 2) → Fin N, Function.Injective c → toggle A c ∈ factors G k →
        ρ A ≤ M * ρ (toggle A c)) →
      ∀ F : Finset (Sym2 (Fin N)), F.card ≤ m →
        wIn G k ρ F ≤ (C * M * (k / N)) ^ F.card * ∑ A ∈ factors G k, ρ A := by
  set b : ℝ := 10 / (9 * c₀) with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℕ, b * (1 / 4) ^ s ≤ 1 / 4 := by
    obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (4 * b) by positivity) (show (1 / 4 : ℝ) < 1 by norm_num)
    refine ⟨s, ?_⟩
    have := mul_le_mul_of_nonneg_left hs.le hb0.le
    refine this.trans_eq ?_
    field_simp
  refine ⟨s, max (2 * b ^ 2) (10 / c₀), lt_max_of_lt_left (by positivity), fun m => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge
    (4 * (((2 * (s + 1) : ℕ) : ℝ) ^ 2 + 2 * (2 * (s + 1) : ℕ) + 2 * (2 * (s + 1) : ℕ) * m) * b ^ 2)
  refine ⟨max N₀ 1, fun N hN g G hG hg hR k hk ρ hρ M hM1 hM F hF => ?_⟩
  set C : ℝ := max (2 * b ^ 2) (10 / c₀) with hC
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNl : 4 * (((2 * (s + 1) : ℕ) : ℝ) ^ 2 + 2 * (2 * (s + 1) : ℕ) + 2 * (2 * (s + 1) : ℕ) * m) * b ^ 2 ≤ N :=
    hN₀.trans (by exact_mod_cast (le_max_left _ _).trans hN)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum0 : 0 ≤ ∑ A ∈ factors G k, ρ A := sum_nonneg fun A _ => hρ A
  have hCb : 2 * b ^ 2 ≤ C := le_max_left _ _
  have hC0 : 0 < C := lt_max_of_lt_left (by positivity)
  rcases Nat.lt_or_ge g (10 * k) with hbig | hsmall
  · -- large `k`: the bound is trivial
    have h1 : 1 ≤ C * M * (k / N) := by
      have h2 : 10 / c₀ ≤ C := le_max_right _ _
      have h3 : c₀ * N ≤ 10 * k := hg.trans (by exact_mod_cast hbig.le)
      have h4 : c₀ / 10 ≤ (k : ℝ) / N := by rw [div_le_div_iff₀ (by norm_num) hN']; linarith
      calc (1 : ℝ) = 10 / c₀ * 1 * (c₀ / 10) := by field_simp
        _ ≤ C * M * (k / N) := mul_le_mul (mul_le_mul h2 hM1 zero_le_one hC0.le) h4 (by positivity) (by positivity)
    have h5 : wIn G k ρ F ≤ ∑ A ∈ factors G k, ρ A :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => hρ A
    exact h5.trans (le_mul_of_one_le_left hsum0 (one_le_pow₀ h1))
  · induction F using Finset.induction_on with
    | empty => simp [wIn]
    | insert e E he ih =>
      have hEm : E.card ≤ m := by rw [card_insert_of_notMem he] at hF; omega
      have ih' := ih hEm
      rw [card_insert_of_notMem he, pow_succ]
      induction e using Sym2.ind with
      | _ x y =>
        by_cases hxy : x = y
        · -- a loop is in no graph
          subst hxy
          have : wIn G k ρ (insert s(x, x) E) = 0 := by
            unfold wIn
            rw [filter_false_of_mem, sum_empty]
            intro A _ h
            have := h _ (mem_insert_self _ _)
            rw [SimpleGraph.mem_edgeSet] at this
            exact A.loopless.irrefl x this
          rw [this]; positivity
        · have h1 := presence_step hG hR hc hg hk hsmall hs hNl ρ hρ (by linarith) hM E hEm hxy he
          have hx0 : 0 ≤ M * ((k : ℝ) / N) := by positivity
          calc _ ≤ 2 * b ^ 2 * M * (k / N) * wIn G k ρ E := h1
            _ ≤ C * M * (k / N) * ((C * M * (k / N)) ^ E.card * ∑ A ∈ factors G k, ρ A) := by
                refine mul_le_mul ?_ ih' (wIn_nonneg hρ E) (by positivity)
                have := mul_le_mul_of_nonneg_right hCb hx0
                linarith
            _ = _ := by ring

/-- The uniform `k`-factor of a dense host contains a given set `F` of edges with probability at most `(C k/N)^|F|`. -/
theorem presence_uniform {c₀ δ : ℝ} (hc : 0 < c₀) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (g : ℕ) (G : SimpleGraph (Fin N)), IsHost c₀ δ G g → ∀ k : ℕ, 0 < k → ∀ F : Finset (Sym2 (Fin N)), F.card ≤ m →
      Enu G k (fun A => if ∀ e ∈ F, e ∈ A.edgeSet then 1 else 0) ≤ (C * (k / N)) ^ F.card := by
  obtain ⟨s, C, hC, h⟩ := presence hc
  refine ⟨C, hC, fun m => ?_⟩
  obtain ⟨N₀, hN₀⟩ := h m
  have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (h1.eventually_le_const (show (0 : ℝ) < 1 / 10 by norm_num))
  refine ⟨max N₀ N₁, fun N hN g G hG k hk F hF => ?_⟩
  have h2 := hN₀ N ((le_max_left _ _).trans hN) g G hG.regular hG.dense
    (hG.norm_le.trans (hN₁ N ((le_max_right _ _).trans hN))) k hk (fun _ => 1) (fun _ => zero_le_one) 1 le_rfl
    (fun _ _ _ _ _ => by norm_num) F hF
  unfold Enu
  rcases Nat.eq_zero_or_pos (factors G k).card with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]; positivity
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    have e : ∑ A ∈ factors G k, (if ∀ e ∈ F, e ∈ A.edgeSet then (1 : ℝ) else 0) = wIn G k (fun _ => 1) F := by
      unfold wIn; rw [sum_filter]
    rw [e]
    simpa using h2

end

end DenseHost.Switch
