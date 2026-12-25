module

public import BoundedDegree.Local.Core.Values.Count

@[expose] public section

/-!
# `VCore`: the local polynomial of `G[C]`
-/

namespace BoundedDegree.Local.Core

open Finset Complex BoundedDegree BoundedDegree.Cum BoundedDegree.Local BoundedDegree.Local.Boundary
open scoped Real Classical

noncomputable section

variable {N j n v : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N))

/-- The indicator of the adjacency links of a placement. -/
def Aw (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) (f : Fin v ↪ Fin N) : ℝ :=
  ∏ i ∈ univ.filter (fun i => τ i = true), if G.Adj (f (s (i, 0))) (f (s (i, 1))) then 1 else 0

def den (N j : ℕ) (τ : Fin n → Bool) : ℝ :=
  (j : ℝ) ^ (univ.filter fun i => τ i = true).card * (N : ℝ) ^ ncst τ

def cnt (j : ℕ) (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : ℝ :=
  (∑ f : Fin v ↪ Fin N, Aw G τ s f) / den N j τ

/-- The normalised number of placements which avoid `S`. -/
def NTS (j : ℕ) (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : ℝ :=
  (∑ f : Fin v ↪ Fin N, if ∀ u, f u ∉ S then Aw G τ s f else 0) / den N j τ

lemma ncst_add (τ : Fin n → Bool) : (univ.filter fun i => τ i = true).card + ncst τ = n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => τ i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
  exact h

lemma prod_wt (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) (f : Fin v ↪ Fin N) :
    ∏ i, wt G j (lk τ (f ∘ s) i) = cst' τ / (den N j τ : ℂ) * (Aw G τ s f : ℂ) := by
  set k : ℕ := (univ.filter fun i => τ i = true).card with hk
  have hkn : k + ncst τ = n := ncst_add τ
  rw [← prod_filter_mul_prod_filter_not univ (fun i => τ i = true)]
  have e1 : ∀ i ∈ univ.filter (fun i => τ i = true), wt G j (lk τ (f ∘ s) i)
      = (1 / (2 * (j : ℂ))) * ((if G.Adj (f (s (i, 0))) (f (s (i, 1))) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    intro i hi
    have hi' := (mem_filter.1 hi).2
    simp only [wt, lk, hi', if_true, Function.comp_apply]
    split_ifs <;> simp
  have e2 : ∀ i ∈ univ.filter (fun i => ¬τ i = true), wt G j (lk τ (f ∘ s) i)
      = -(1 / (2 * (N : ℂ))) := by
    intro i hi
    have hi' := (mem_filter.1 hi).2
    simp [wt, lk, hi']
  have hc : (univ.filter fun i => ¬τ i = true).card = ncst τ := by
    unfold ncst
    simp only [Bool.not_eq_true]
  rw [prod_congr rfl e1, prod_congr rfl e2, prod_mul_distrib, prod_const, prod_const, hc, ← hk,
    ← Complex.ofReal_prod]
  simp only [Aw, den, cst', ← hk]
  have hp : (1 / 2 : ℂ) ^ n = (1 / 2 : ℂ) ^ k * (1 / 2 : ℂ) ^ ncst τ := by rw [← pow_add, hkn]
  simp only [hp, neg_pow (1 / (2 * (N : ℂ))), div_pow, one_pow, mul_pow]
  push_cast
  ring

lemma cst_ne (τ : Fin n → Bool) : cst' τ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))

lemma NT_eq_cnt (hN : 0 < N) (hj : 0 < j) (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) :
    NT G j n v τ s = cnt G j τ s := by
  have h := sum_wt G hN hj τ s
  simp only [prod_wt] at h
  rw [← mul_sum, ← Complex.ofReal_sum] at h
  have h' : cst' τ * (cnt G j τ s : ℂ) = cst' τ * (NT G j n v τ s : ℂ) := by
    refine Eq.trans ?_ h
    unfold cnt
    rw [Complex.ofReal_div]
    ring
  exact_mod_cast (mul_left_cancel₀ (cst_ne τ) h').symm

lemma sum_wS (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) (hs : Function.Surjective s) :
    ∑ f : Fin v ↪ Fin N, ∏ i, wS G S j (lk τ (f ∘ s) i) = cst' τ * (NTS G S j τ s : ℂ) := by
  have h : ∀ f : Fin v ↪ Fin N, ∏ i, wS G S j (lk τ (f ∘ s) i)
      = cst' τ / (den N j τ : ℂ) * ((if ∀ u, f u ∉ S then Aw G τ s f else 0 : ℝ) : ℂ) := by
    intro f
    split_ifs with hf
    · rw [← prod_wt]
      refine prod_congr rfl fun i _ => ?_
      unfold wS
      rw [if_neg]
      simp only [lk, Function.comp_apply, not_or]
      exact ⟨hf _, hf _⟩
    · push Not at hf
      obtain ⟨u, hu⟩ := hf
      obtain ⟨⟨i, b⟩, hq⟩ := hs u
      rw [Complex.ofReal_zero, mul_zero]
      refine prod_eq_zero (mem_univ i) ?_
      unfold wS
      rw [if_pos]
      simp only [lk, Function.comp_apply]
      fin_cases b
      · exact Or.inl (show f (s (i, 0)) ∈ S from (show s (i, 0) = u from hq) ▸ hu)
      · exact Or.inr (show f (s (i, 1)) ∈ S from (show s (i, 1) = u from hq) ▸ hu)
  rw [sum_congr rfl fun f _ => h f, ← mul_sum, ← Complex.ofReal_sum]
  unfold NTS
  rw [Complex.ofReal_div]
  ring

lemma Kcoef_eqS {a : ℕ} {x : ℂ} (hψ : psi j a x ≠ 0) (n : ℕ) :
    Kcoef (Ml j a x) (wS G S j) n
      = shapeSum n (mu j a x) (fun _ τ s => (NTS G S j τ s : ℂ)) := by
  have h0 : mu j a x 0 = 1 := mu_zero hψ
  set F : (Fin n → Bool) → (Fin n × Fin 2 → Fin N) → ℂ := fun τ g =>
    (∏ i, wS G S j (lk τ g i)) * kap (mu j a x) (fun i => Sum.inl (lk τ g i)) with hF
  have h1 : Kcoef (Ml j a x) (wS G S j) n = ∑ τ : Fin n → Bool, ∑ g, F τ g := by
    rw [← Fintype.sum_prod_type', Kcoef]
    symm
    refine Fintype.sum_equiv (Equiv.ofBijective (β := Fin n → Bool × Fin N × Fin N)
      (fun p : (Fin n → Bool) × (Fin n × Fin 2 → Fin N) => lk p.1 p.2) ?_) _ _ fun p => ?_
    · constructor
      · rintro ⟨τ, g⟩ ⟨τ', g'⟩ h
        have h' : ∀ i, τ i = τ' i ∧ g (i, 0) = g' (i, 0) ∧ g (i, 1) = g' (i, 1) := fun i => by
          have := congrFun h i
          simpa [lk] using this
        refine Prod.ext (funext fun i => (h' i).1) (funext fun q => ?_)
        obtain ⟨i, b⟩ := q
        fin_cases b
        · exact (h' i).2.1
        · exact (h' i).2.2
      · intro f
        refine ⟨(fun i => (f i).1, fun q => if q.2 = 0 then (f q.1).2.1 else (f q.1).2.2), ?_⟩
        funext i
        simp [lk]
    · simp only [hF, Equiv.ofBijective_apply]
      congr 1
      unfold kap
      refine congrArg (fun M => cum M univ) (funext fun B => ?_)
      unfold Mf Ml
      rw [Multiset.map_map]
      rfl
  have h2 : ∀ τ : Fin n → Bool, ∑ g, F τ g
      = ∑ v ∈ range (2 * n + 1), (v.factorial : ℂ)⁻¹ * ∑ s ∈ shapes n v,
          kap (mu j a x) (fun i => Sum.inl (lk τ s i))
            * ((1 / 2 : ℂ) ^ n * (-1) ^ ncst τ) * (NTS G S j τ s : ℂ) := by
    intro τ
    rw [sum_kernel (F τ), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm n 2]
    refine sum_congr rfl fun v _ => ?_
    refine congrArg _ (sum_congr rfl fun s hs => ?_)
    have h3 : ∀ f : Fin v ↪ Fin N, F τ (f ∘ s)
        = (∏ i, wS G S j (lk τ (f ∘ s) i)) * kap (mu j a x) (fun i => Sum.inl (lk τ s i)) := by
      intro f
      simp only [hF]
      congr 1
      exact kap_imap h0 f (fun i => Sum.inl (lk τ s i))
    rw [sum_congr rfl fun f _ => h3 f, ← sum_mul, sum_wS G S τ s (mem_filter.1 hs).2]
    unfold cst'
    ring
  rw [h1, sum_congr rfl fun τ _ => h2 τ, shapeSum, sum_comm]
  exact sum_congr rfl fun v _ => by rw [mul_sum]

/-- Placements which meet `S` are rare. -/
lemma diff_le (hG : IsRegular G j) (hj : 0 < j) (hjN : j ≤ N) (τ : Fin n → Bool)
    (s : Fin n × Fin 2 → Fin v) (hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1)))
    (hv : v ≤ n + 1) :
    |NTS G S j τ s - cnt G j τ s| ≤ v * (S.card / (j : ℝ) ^ (n + 1 - v)) := by
  have hN : 0 < N := lt_of_lt_of_le hj hjN
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : 0 < den N j τ := by unfold den; positivity
  have hA0 : ∀ f, 0 ≤ Aw G τ s f := fun f => prod_nonneg fun i _ => by split_ifs <;> norm_num
  have h1 : cnt G j τ s - NTS G S j τ s
      = (∑ f : Fin v ↪ Fin N, if ∀ u, f u ∉ S then 0 else Aw G τ s f) / den N j τ := by
    unfold cnt NTS
    rw [← sub_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun f _ => ?_
    split_ifs <;> ring
  have h0 : 0 ≤ cnt G j τ s - NTS G S j τ s := by
    rw [h1]
    exact div_nonneg (sum_nonneg fun f _ => by split_ifs <;> [exact le_rfl; exact hA0 f]) hden.le
  rw [abs_sub_comm, abs_of_nonneg h0, h1]
  have h2 : (∑ f : Fin v ↪ Fin N, if ∀ u, f u ∉ S then 0 else Aw G τ s f)
      ≤ ∑ u : Fin v, ∑ f : Fin v ↪ Fin N, if f u ∈ S then Aw G τ s f else 0 := by
    rw [sum_comm]
    refine sum_le_sum fun f _ => ?_
    have hnn : ∀ u ∈ (univ : Finset (Fin v)), 0 ≤ (if f u ∈ S then Aw G τ s f else 0) :=
      fun u _ => by split_ifs <;> [exact hA0 f; exact le_rfl]
    split_ifs with h
    · exact sum_nonneg hnn
    · push Not at h
      obtain ⟨u, hu⟩ := h
      refine le_trans ?_ (single_le_sum hnn (mem_univ u))
      rw [if_pos hu]
  have h3 : ∀ u : Fin v, (∑ f : Fin v ↪ Fin N, if f u ∈ S then Aw G τ s f else 0) / den N j τ
      ≤ S.card / (j : ℝ) ^ (n + 1 - v) := by
    intro u
    obtain ⟨ca, cc, c1, c2, c3, c4⟩ :=
      count_root G hG (fun i : Fin n => τ i = true) (fun i => s (i, 0)) (fun i => s (i, 1)) hc u S hN
    set T : Finset (Fin v → Fin N) := univ.filter fun f => f u ∈ S ∧
      ∀ i, τ i = true → G.Adj (f (s (i, 0))) (f (s (i, 1))) with hT
    have h4 : (∑ f : Fin v ↪ Fin N, if f u ∈ S then Aw G τ s f else 0) ≤ T.card := by
      have e : ∀ f : Fin v ↪ Fin N, (if f u ∈ S then Aw G τ s f else 0)
          = if (f : Fin v → Fin N) ∈ T then 1 else 0 := by
        intro f
        by_cases hu : f u ∈ S
        · rw [if_pos hu]
          by_cases h : ∀ i, τ i = true → G.Adj (f (s (i, 0))) (f (s (i, 1)))
          · rw [if_pos (by rw [hT, mem_filter]; exact ⟨mem_univ _, hu, h⟩)]
            exact prod_eq_one fun i hi => if_pos (h i (mem_filter.1 hi).2)
          · rw [if_neg (by rw [hT, mem_filter]; exact fun g => h g.2.2)]
            push Not at h
            obtain ⟨i, hi, hi'⟩ := h
            exact prod_eq_zero (mem_filter.2 ⟨mem_univ i, hi⟩) (if_neg hi')
        · rw [if_neg hu, if_neg (by rw [hT, mem_filter]; exact fun g => hu g.2.1)]
      rw [sum_congr rfl fun f _ => e f, sum_boole, Nat.cast_le]
      refine card_le_card_of_injOn (fun f => (f : Fin v → Fin N)) (fun f hf => ?_)
        fun f _ g _ h => DFunLike.coe_injective h
      exact (mem_filter.1 hf).2
    have h5 : (T.card : ℝ) ≤ S.card * (j : ℝ) ^ ca * (N : ℝ) ^ cc := by
      have : T.card ≤ S.card * j ^ ca * N ^ cc := by
        refine le_trans (le_of_eq (congrArg card ?_)) c4
        rw [hT]
        congr!
      exact_mod_cast this
    set na := (univ.filter fun i => τ i = true).card with hna
    have hnb : (univ.filter fun i => ¬τ i = true).card = ncst τ := by
      unfold ncst
      simp only [Bool.not_eq_true]
    rw [hnb] at c3
    have hab : na + ncst τ = n := ncst_add τ
    rw [Fintype.card_fin] at c1
    have e : n + 1 - v = (na - ca) + (ncst τ - cc) := by omega
    rw [e, div_le_div_iff₀ hden (by positivity)]
    have h6 : (j : ℝ) ^ (ncst τ - cc) ≤ (N : ℝ) ^ (ncst τ - cc) :=
      pow_le_pow_left₀ hj'.le (by exact_mod_cast hjN) _
    have ea : (j : ℝ) ^ na = (j : ℝ) ^ ca * (j : ℝ) ^ (na - ca) := by
      rw [← pow_add, Nat.add_sub_cancel' c2]
    have eb : (N : ℝ) ^ ncst τ = (N : ℝ) ^ cc * (N : ℝ) ^ (ncst τ - cc) := by
      rw [← pow_add, Nat.add_sub_cancel' c3]
    unfold den
    rw [← hna, ea, eb, pow_add]
    calc _ ≤ (S.card * (j : ℝ) ^ ca * (N : ℝ) ^ cc)
          * ((j : ℝ) ^ (na - ca) * (N : ℝ) ^ (ncst τ - cc)) :=
          mul_le_mul (h4.trans h5) (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity)
            (by positivity)
      _ = _ := by ring
  refine (div_le_div_of_nonneg_right h2 hden.le).trans ?_
  rw [sum_div]
  refine (sum_le_sum fun u _ => h3 u).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

set_option maxHeartbeats 2000000 in
theorem vCore (L Δ : ℕ) : VCore L Δ := by
  obtain ⟨R, hR, K, hK, hmom⟩ := moment_bounds Δ
  obtain ⟨N₀, hN₀⟩ := bN_large (4 * Δ)
  refine ⟨min R 1, lt_min hR one_pos, fun c0 _ hc0 => ?_⟩
  set W := Wm K Δ L with hW
  have hW1 : 1 ≤ W := one_le_Wm (by linarith)
  set B := K * (4 * (Δ : ℝ) + 1) with hB
  have hB0 : 0 ≤ B := by rw [hB]; have := Nat.cast_nonneg (α := ℝ) Δ; positivity
  set M : ℝ := ∑ m ∈ range L, ∑ _v ∈ range (2 * (m + 1) + 1), W * (2 * L + 1) with hM
  have hM0 : 0 ≤ M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by linarith) (by positivity)
  refine ⟨B + M, add_nonneg hB0 hM0, N₀, fun N hN j a hr G hG S _ x hx => ?_⟩
  obtain ⟨hj1, hj2, ha1, haΔ, _, _⟩ := hr
  have hj4 : 4 * Δ ≤ j := by exact_mod_cast hN₀ N hN j hj1
  have h : Ctx Δ N j a G K R :=
    ⟨(mem_filter.1 hG).2, ha1, haΔ, hj4, hj2, hK, hR, hmom j a ha1 haΔ hj4⟩
  have hj0 : 0 < j := by have := h.j4; omega
  have hN0 : 0 < N := by have := h.N5; omega
  have hxR : ‖(x : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hx.trans (hc0.trans (min_le_left _ _))
  have hxn : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hψ := (h.mom x hxR).2.1
  -- the difference of the two sums of shapes
  set U : (m : ℕ) → (v : ℕ) → (Fin (m + 1) → Bool) → (Fin (m + 1) × Fin 2 → Fin v) → ℂ :=
    fun m v τ s => ((NTS G S j τ s - NT G j (m + 1) v τ s : ℝ) : ℂ) with hU
  set D : ℕ → ℂ → ℂ := fun r y => ∑ m ∈ range L, (((m + 1).factorial : ℂ))⁻¹
    * ∑ v ∈ range (2 * (m + 1) + 1), Tv j a N (m + 1) r v y (U m v) with hD
  have hdiff : StruncS L G S j a x - Strunc L G j a x = -(S.card * log (psi j a x)) + D 0 x := by
    rw [StruncS_eq G S L h.p_lt hψ, Strunc_eq G L h.p_lt hψ]
    have hc : (Sᶜ.card : ℂ) = N - S.card := by
      rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]
    have e : D 0 x = ∑ n ∈ range L, Kcoef (Ml j a x) (wS G S j) (n + 1) / ((n + 1).factorial : ℂ)
        - ∑ n ∈ range L, Kcoef (Ml j a x) (wt G j) (n + 1) / ((n + 1).factorial : ℂ) := by
      rw [← sum_sub_distrib, hD]
      refine sum_congr rfl fun m _ => ?_
      rw [Kcoef_eqS G S hψ, Kcoef_eq G hN0 hj0 hψ, ← sub_div, div_eq_inv_mul]
      congr 1
      rw [shapeSum, shapeSum, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [Tv_zero hψ, ← mul_sub, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun τ _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [hU, cst', Complex.ofReal_sub]
      ring
    rw [e, hc]
    ring
  -- term bounds
  have hterm : ∀ (m : ℕ), m ∈ range L → ∀ v ∈ range (2 * (m + 1) + 1), ∀ r, r ≤ 1 → ∀ y : ℂ, ‖y‖ ≤ R →
      ∀ q : ℝ, 0 ≤ q → (∀ τ s, Function.Surjective s → ∀ b : Fin r → Fin v,
        kap (mu j a y) (items τ s b) ≠ 0 → ‖U m v τ s‖ ≤ q) →
      ‖Tv j a N (m + 1) r v y (U m v)‖ ≤ W * q := by
    intro m hm v hv r hr y hy q hq hU'
    rw [mem_range] at hm hv
    exact Tv_le h (by omega) (by omega) (by omega) hy (U m v) hq hU'
  have hUle : ∀ (m v r : ℕ) (y : ℂ), ‖y‖ ≤ R → ∀ (τ : Fin (m + 1) → Bool) (s : Fin (m + 1) × Fin 2 → Fin v),
      Function.Surjective s → ∀ b : Fin r → Fin v, kap (mu j a y) (items τ s b) ≠ 0 →
      v ≤ m + 1 + 1 ∧ ‖U m v τ s‖ ≤ v * (S.card / (j : ℝ) ^ (m + 1 + 1 - v)) := by
    intro m v r y hy τ s hs b hk
    have hc := conn_of_kap (mu_zero (h.mom y hy).2.1) hs hk
    have hv0 : 0 < v := Fin.pos_iff_nonempty.2 ⟨s (⟨0, Nat.succ_pos m⟩, 0)⟩
    have hv := conn_le hc hv0
    refine ⟨hv, ?_⟩
    simp only [hU]
    rw [Complex.norm_real, Real.norm_eq_abs, NT_eq_cnt G hN0 hj0]
    exact diff_le G S h.hG hj0 h.hjN' τ s hc hv
  have hvL : ∀ m ∈ range L, ∀ v : ℕ, v ≤ m + 1 + 1 → (v : ℝ) ≤ 2 * L + 1 := by
    intro m hm v hv
    rw [mem_range] at hm
    exact_mod_cast (show v ≤ 2 * L + 1 by omega)
  have hsum : ∀ (r : ℕ) (y : ℂ) (q : ℝ), 0 ≤ q →
      (∀ m ∈ range L, ∀ v ∈ range (2 * (m + 1) + 1),
        ‖Tv j a N (m + 1) r v y (U m v)‖ ≤ W * (2 * L + 1) * q) → ‖D r y‖ ≤ M * q := by
    intro r y q hq ht
    simp only [hD, hM]
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    rw [norm_mul, sum_mul]
    have h1 : ‖(((m + 1).factorial : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
    refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ?_
    exact (norm_sum_le _ _).trans (sum_le_sum fun v hv => ht m hm v hv)
  -- at `0`
  have hD0 : ‖D 0 0‖ ≤ M * (S.card / j) := by
    refine hsum 0 0 _ (by positivity) fun m hm v hv => ?_
    rw [mul_assoc]
    refine hterm m hm v hv 0 (by omega) 0 h.zero_mem _ (by positivity) fun τ s hs b hk => ?_
    obtain ⟨hv', hle⟩ := hUle m v 0 0 h.zero_mem τ s hs b hk
    have h2v := surplus_nonneg h.mu1 hs hk
    refine hle.trans (mul_le_mul (hvL m hm v hv') ?_ (by positivity) (by positivity))
    refine div_le_div_of_nonneg_left (by positivity) h.jpos ?_
    exact le_self_pow₀ (by exact_mod_cast hj0) (by omega)
  -- the derivative
  have hDer : ∀ y : ℂ, ‖y‖ ≤ R → HasDerivAt (D 0) (D 1 y) y ∧ ‖D 1 y‖ ≤ M * S.card := by
    intro y hy
    refine ⟨?_, ?_⟩
    · simp only [hD]
      refine HasDerivAt.fun_sum fun m _ => HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun v _ => ?_)
      exact hasDerivAt_Tv h.p_lt (h.mom y hy).2.1 (Nat.succ_pos m) (U m v)
    · refine hsum 1 y _ (Nat.cast_nonneg _) fun m hm v hv => ?_
      rw [mul_assoc]
      refine hterm m hm v hv 1 le_rfl y hy _ (by positivity) fun τ s hs b hk => ?_
      obtain ⟨hv', hle⟩ := hUle m v 1 y hy τ s hs b hk
      refine hle.trans (mul_le_mul (hvL m hm v hv') ?_ (by positivity) (by positivity))
      exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by exact_mod_cast hj0))
  have hball : ∀ y ∈ Metric.closedBall (0 : ℂ) R, ‖y‖ ≤ R := fun y hy => by simpa using hy
  have hx0 : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by simpa using hxR
  have h00 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := Metric.mem_closedBall_self h.hR.le
  have hDx : ‖D 0 x - D 0 0‖ ≤ M * S.card * |x| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := D 0) (f' := D 1)
      (s := Metric.closedBall (0 : ℂ) R) (C := M * S.card)
      (fun y hy => (hDer y (hball y hy)).1.hasDerivWithinAt) (fun y hy => (hDer y (hball y hy)).2)
      (convex_closedBall _ _) h00 hx0
    rwa [sub_zero, hxn] at this
  have hlog : ‖log (psi j a x)‖ ≤ B * |x| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Lg j a 0) (f' := Lg j a 1)
      (s := Metric.closedBall (0 : ℂ) R) (C := B)
      (fun y hy => (hasDerivAt_Lg h.p_lt (h.mom y (hball y hy)).1 (h.mom y (hball y hy)).2.1
        (by omega)).hasDerivWithinAt)
      (fun y hy => by
        have := (h.mom y (hball y hy)).2.2 1
        rw [pow_one] at this
        exact this)
      (convex_closedBall _ _) h00 hx0
    simp only [Lg] at this
    rwa [psi_zero h.ha1 h.two_a, log_one, sub_zero, sub_zero, hxn] at this
  -- conclusion
  have hDn : ‖D 0 x‖ ≤ M * (S.card / j) + M * S.card * |x| := by
    have := norm_add_le (D 0 0) (D 0 x - D 0 0)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add hD0 hDx)
  have hre : (StruncS L G S j a x - Strunc L G j a x).re
      ≤ S.card * (B * |x|) + (M * (S.card / j) + M * S.card * |x|) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add ?_ hDn)
    rw [norm_neg, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  rw [Complex.sub_re] at hre
  have alg : ∀ (b m sc ij ax xx : ℝ), 0 ≤ b → 0 ≤ m → 0 ≤ sc → 0 ≤ ij → 0 ≤ xx →
      sc * (b * ax) + (m * (sc * ij) + m * sc * ax) ≤ (b + m) * (sc * (ij + xx + ax)) := by
    intro b m sc ij ax xx hb hm hsc hij hxx
    have h1 : 0 ≤ b * sc * ij := mul_nonneg (mul_nonneg hb hsc) hij
    have h2 : 0 ≤ (b + m) * sc * xx := mul_nonneg (mul_nonneg (add_nonneg hb hm) hsc) hxx
    nlinarith only [h1, h2]
  have e : (S.card : ℝ) / j = S.card * (1 / j) := by ring
  rw [e] at hre
  have fin := hre.trans (alg B M S.card (1 / j) |x| (x ^ 2) hB0 hM0 (Nat.cast_nonneg _)
    (by positivity) (sq_nonneg x))
  linarith only [fin]

end

end BoundedDegree.Local.Core
