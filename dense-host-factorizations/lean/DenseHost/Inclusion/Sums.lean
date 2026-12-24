module

public import DenseHost.Inclusion.Defect

@[expose] public section

/-!
# The defects summed over the placements

`dv A c` is the change of `V` along the cycle `c`, `QQ` the sum of `ρ |dv|` over the removal sequences.
`defect_le_QQ`, then three bounds for `∑_φ QQ`: crude (`sum_QQ_crude`), by counting paths and motifs (`sum_QQ_count`,
Lemma 8.2), and through the rooted counts (`sum_QQ_rooted`, Lemma 8.5).
-/

namespace DenseHost.Motifs

open Finset Matrix OneFactorizations OneFactorizations.Sequential DenseHost.Switch
open scoped Classical

noncomputable section

variable {N g j k L t v : ℕ}

/-- The change of `V`. -/
def dv (G : SimpleGraph (Fin N)) (f : Bool) (cf : Motif L → ℝ) (j : ℕ) {n : ℕ} (A : SimpleGraph (Fin N))
    (c : Fin (n + 2) → Fin N) : ℝ :=
  Vs cf j (hm G f (toggle A c)) - Vs cf j (hm G f A)

/-- The removal sequences. -/
def VS (G A : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) (x y : Fin N) (n : ℕ) : Finset (Fin n → Fin N) :=
  univ.filter fun z => Valid true G A E x y z

def QQ (G : SimpleGraph (Fin N)) (f : Bool) (cf : Motif L → ℝ) (j k : ℕ) (s : ℝ) (n : ℕ) (E : Finset (Sym2 (Fin N)))
    (x y : Fin N) : ℝ :=
  ∑ A ∈ fIn G k (insert s(x, y) E), rho G f cf j s A * ∑ z ∈ VS G A E x y n, |dv G f cf j A (cyc x z y)|

variable {G : SimpleGraph (Fin N)} {f : Bool} {cf : Motif L → ℝ} {s : ℝ}

lemma dv_eq {n : ℕ} {A : SimpleGraph (Fin N)} {c : Fin (n + 2) → Fin N} (h : Good G c) :
    dv G f cf j A c = Vs cf j (toggle (hm G f A) c) - Vs cf j (hm G f A) := by
  unfold dv; rw [hm_toggle h]

lemma mem_VS {n : ℕ} {A : SimpleGraph (Fin N)} {E : Finset (Sym2 (Fin N))} {x y : Fin N} {z : Fin n → Fin N}
    (h : z ∈ VS G A E x y n) : Valid true G A E x y z := (mem_filter.1 h).2

lemma valid_closing {n : ℕ} (hn : Even n) {A : SimpleGraph (Fin N)} {E : Finset (Sym2 (Fin N))} {x y : Fin N}
    {z : Fin n → Fin N} (h : Valid true G A E x y z) : s(x, y) ∈ A.edgeSet := by
  have h1 := (h.2.1 (Fin.last (n + 1))).2
  rw [(closing_step hn x y z).1, cyc_last] at h1
  exact (h1 (iff_of_true (closing_step hn x y z).2 rfl)).symm

lemma dv_abs_le {n : ℕ} (hctx : Ctx G g j k f) (hj : n + 2 ≤ j) (hcf : ∀ F, |cf F| ≤ 1) {A : SimpleGraph (Fin N)}
    (hA : A ∈ factors G k) {c : Fin (n + 2) → Fin N} (h : Good G c) :
    |dv G f cf j A c| ≤ C1 L n * ((j : ℝ) ^ 2)⁻¹ := by
  rw [dv_eq h]
  exact Vs_crude (hctx.reg hA) h.inj h.ne hj hcf

lemma sum_fIn_le {E : Finset (Sym2 (Fin N))} (ρ : SimpleGraph (Fin N) → ℝ) (hρ : ∀ A, 0 ≤ ρ A)
    (F : SimpleGraph (Fin N) → ℝ) (M : ℝ) (hF : ∀ A ∈ fIn G k E, F A ≤ M) :
    ∑ A ∈ fIn G k E, ρ A * F A ≤ M * wIn G k ρ E := by
  have e : wIn G k ρ E = ∑ A ∈ fIn G k E, ρ A := rfl
  rw [e, mul_sum]
  exact sum_le_sum fun A hA => by
    rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hF A hA) (hρ A)

lemma defect_le_QQ {n : ℕ} (hn : Even n) (hctx : Ctx G g j k f) (hj : n + 2 ≤ j) (hcf : ∀ F, |cf F| ≤ 1) (hs : 0 ≤ s)
    (hsC : s * C1 L n ≤ (j : ℝ) ^ 2) {l : ℕ} (hl : 0 < l) (hk : 0 < k) (E : Finset (Sym2 (Fin N))) {x y : Fin N}
    (hxyE : s(x, y) ∉ E) :
    defect n G k l (rho G f cf j s) E x y ≤ 2 * s * (N / dprod l k 0 (n + 1)) * QQ G f cf j k s n E x y := by
  have hD := dprod_pos hl hk (n + 1) 0
  have hj2 : (0 : ℝ) < (j : ℝ) ^ 2 := by
    have : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    positivity
  unfold defect QQ
  rw [show 2 * s * (N / dprod l k 0 (n + 1)) * ∑ A ∈ fIn G k (insert s(x, y) E),
      rho G f cf j s A * ∑ z ∈ VS G A E x y n, |dv G f cf j A (cyc x z y)| =
      (N : ℝ) / dprod l k 0 (n + 1) * ∑ A ∈ fIn G k (insert s(x, y) E),
        2 * s * (rho G f cf j s A * ∑ z ∈ VS G A E x y n, |dv G f cf j A (cyc x z y)|) by rw [← mul_sum]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hD.le)
  have hsub : fIn G k (insert s(x, y) E) ⊆ fIn G k E := by
    intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.1 hA
    exact mem_filter.2 ⟨h1, fun e he => h2 e (mem_insert_of_mem he)⟩
  rw [← sum_subset hsub]
  · refine sum_le_sum fun A hA => ?_
    have hAf : A ∈ factors G k := (mem_filter.1 hA).1
    rw [← mul_assoc, mul_sum]
    refine sum_le_sum fun z hz => ?_
    have hv := mem_VS hz
    have hd := dv_abs_le hctx hj hcf hAf ⟨hv.2.2.1, hv.1⟩
    have hsd : |s * dv G f cf j A (cyc x z y)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs]
      refine (mul_le_mul_of_nonneg_left hd hs).trans ?_
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_one hj2]; exact hsC
    have e : rho G f cf j s (toggle A (cyc x z y)) - rho G f cf j s A =
        rho G f cf j s A * (Real.exp (s * dv G f cf j A (cyc x z y)) - 1) := by
      unfold rho dv
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [e, abs_mul, abs_of_pos (rho_pos _ _ _ _ _ _)]
    have h2 := Real.abs_exp_sub_one_le hsd
    rw [abs_mul, abs_of_nonneg hs] at h2
    refine (mul_le_mul_of_nonneg_left h2 (rho_pos _ _ _ _ _ _).le).trans_eq ?_
    ring
  · intro A hA hnot
    refine sum_eq_zero fun z hz => ?_
    refine absurd (mem_filter.2 ⟨(mem_filter.1 hA).1, fun e he => ?_⟩) hnot
    rcases mem_insert.1 he with rfl | he
    · exact valid_closing hn (mem_filter.1 hz).2
    · exact (mem_filter.1 hA).2 e he

/-- The number of removal sequences. -/
lemma card_VS_le {n l : ℕ} (hn : 1 ≤ n) (hG : IsRegular G g) (hl : l = g - k) (hl0 : 0 < l) (hk : 0 < k)
    {A : SimpleGraph (Fin N)} (hA : A ∈ factors G k) (E : Finset (Sym2 (Fin N))) (x y : Fin N) :
    ((VS G A E x y n).card : ℝ) ≤ dprod l k 0 (n + 1) * tau l k := by
  have hB : IsRegular (G \ A) l := by rw [hl]; exact regular_sdiff hG hA
  exact card_valid_le hB (isRegular_iff.2 (mem_factors.1 hA).1) hl0 hk hn E x y

/-- The part of `QQ` which is bounded by a constant on each sequence. -/
lemma sum_VS_const_le {n l : ℕ} (hn : 1 ≤ n) (hG : IsRegular G g) (hl : l = g - k) (hl0 : 0 < l) (hk : 0 < k)
    (E E' : Finset (Sym2 (Fin N))) (x y : Fin N) {c : ℝ} (hc : 0 ≤ c) (ρ : SimpleGraph (Fin N) → ℝ) (hρ : ∀ A, 0 ≤ ρ A) :
    ∑ A ∈ fIn G k E', ρ A * ∑ _z ∈ VS G A E x y n, c ≤ c * (dprod l k 0 (n + 1) * tau l k) * wIn G k ρ E' := by
  refine sum_fIn_le ρ hρ _ _ fun A hA => ?_
  rw [sum_const, nsmul_eq_mul, mul_comm c]
  exact mul_le_mul_of_nonneg_right (card_VS_le hn hG hl hl0 hk (mem_filter.1 hA).1 E x y) hc

lemma QQ_crude {n l : ℕ} (hn : 1 ≤ n) (hctx : Ctx G g j k f) (hj : n + 2 ≤ j) (hcf : ∀ F, |cf F| ≤ 1) (hl : l = g - k)
    (hl0 : 0 < l) (hk : 0 < k) (E : Finset (Sym2 (Fin N))) (x y : Fin N) :
    QQ G f cf j k s n E x y ≤
      C1 L n * ((j : ℝ) ^ 2)⁻¹ * (dprod l k 0 (n + 1) * tau l k) * wIn G k (rho G f cf j s) (insert s(x, y) E) := by
  have h0 : 0 ≤ C1 L n * ((j : ℝ) ^ 2)⁻¹ := mul_nonneg (C1_nonneg _ _) (by positivity)
  refine le_trans (sum_le_sum fun A hA => ?_)
    (sum_VS_const_le hn hctx.regular hl hl0 hk E _ x y h0 _ fun A => (rho_pos _ _ _ _ _ _).le)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) (rho_pos _ _ _ _ _ _).le
  exact dv_abs_le hctx hj hcf (mem_filter.1 hA).1 ⟨(mem_VS hz).2.2.1, (mem_VS hz).1⟩

/-! ## Counting paths and motifs -/

/-- The pairs `(z 0, z 1), (z 2, z 3), …`. -/
def zp (z : Fin (2 * t) → Fin N) : Fin t → Fin N × Fin N :=
  fun m => (z ⟨2 * m.val, by omega⟩, z ⟨2 * m.val + 1, by omega⟩)

lemma zp_injective : Function.Injective (zp (N := N) (t := t)) := by
  intro z z' h
  funext i
  obtain ⟨i, hi⟩ := i
  have h1 := congrFun h ⟨i / 2, by omega⟩
  unfold zp at h1
  rw [Prod.mk.injEq] at h1
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · have e : (⟨2 * (2 * m / 2), by omega⟩ : Fin (2 * t)) = ⟨2 * m, hi⟩ := Fin.ext (by dsimp only; omega)
    rw [← e]; exact h1.1
  · have e : (⟨2 * ((2 * m + 1) / 2) + 1, by omega⟩ : Fin (2 * t)) = ⟨2 * m + 1, hi⟩ := Fin.ext (by dsimp only; omega)
    rw [← e]; exact h1.2

lemma valid_path {A : SimpleGraph (Fin N)} {E : Finset (Sym2 (Fin N))} {x y : Fin N} {z : Fin (2 * t) → Fin N}
    (h : Valid true G A E x y z) : ∀ e ∈ pairIm (zp z), e ∈ A.edgeSet := by
  intro e he
  obtain ⟨m, -, rfl⟩ := mem_image.1 he
  have hm' := m.isLt
  set i : Fin (2 * t) := ⟨2 * m.val, by omega⟩ with hi
  set i' : Fin (2 * t) := ⟨2 * m.val + 1, by omega⟩ with hi'
  set r : Fin (2 * t + 2) := i.castSucc.succ with hr
  have h1 := (h.2.1 r).2 (iff_of_true ⟨m.val, by simp [hr, hi]⟩ rfl)
  have e1 : cyc x z y r = z i := cyc_inner x z y i
  have e2 : r + 1 = i'.castSucc.succ := by
    have : r = i'.castSucc.castSucc := by
      apply Fin.ext; simp [hr, hi, hi']
    rw [this, Fin.coeSucc_eq_succ, Fin.succ_castSucc]
  rw [e1, e2, cyc_inner] at h1
  rw [SimpleGraph.mem_edgeSet]
  exact h1

lemma mem_cyc {n : ℕ} (x y : Fin N) (z : Fin n → Fin N) (i : Fin (n + 2)) :
    cyc x z y i = x ∨ cyc x z y i = y ∨ cyc x z y i ∈ univ.image z := by
  induction i using Fin.cases with
  | zero => exact Or.inl (cyc_zero _ _ _)
  | succ i =>
    induction i using Fin.lastCases with
    | last => rw [Fin.succ_last]; exact Or.inr (Or.inl (cyc_last _ _ _))
    | cast i => rw [cyc_inner]; exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))

lemma rt_eq_filter {w : ℕ} (M : SimpleGraph (Fin w)) (p q : Fin w) (A : SimpleGraph (Fin N)) (u u' : Fin N) :
    rt M p q A u u' = (rooted p q u u').filter fun ψ : Fin w ↪ Fin N => ∀ e ∈ restIm M p q ψ, e ∈ A.edgeSet := by
  unfold rt rooted
  rw [filter_filter]
  refine filter_congr fun ψ _ => ?_
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    obtain ⟨h1, h2⟩ := mem_erase.1 he'
    induction e' using Sym2.ind with
    | _ a b => exact h a b (SimpleGraph.mem_edgeFinset.1 h2) h1
  · intro h a b hab hne
    exact h s(ψ a, ψ b) (mem_image.2 ⟨s(a, b), mem_erase.2 ⟨hne, SimpleGraph.mem_edgeFinset.2 hab⟩, rfl⟩)

/-- The constant of `sum_count`. -/
def Kn (L t w : ℕ) (B : ℝ) : ℝ := (B + 2 * (L + t + 1)) ^ t * Cm w (L + 2 * t) B

lemma Kn_nonneg (L t w : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ Kn L t w B :=
  mul_nonneg (pow_nonneg (by positivity) _) (Cm_nonneg _ _ hB)

/-- **The count of placements, paths and motifs.** -/
lemma sum_count {M : SimpleGraph (Fin v)} (hM : M.Connected) (hedges : M.edgeFinset.card = v) (hv : 3 ≤ v)
    {p q : Fin v} (hpq : M.Adj p q) {w : ℕ} (hw : w ≤ L) (S : Finset (Sym2 (Fin w))) {a b : Fin w} (hab : s(a, b) ∉ S)
    (hS : S.card + 1 ≤ L) (hN : 0 < N) (hk : 0 < k) {x B : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hB : 0 ≤ B)
    (hNx : (N : ℝ) * x ≤ B * k) (i : Fin (2 * t + 2)) :
    ∑ φ : Fin w ↪ Fin N, ∑ z : Fin (2 * t) → Fin N,
        ∑ ψ ∈ rooted p q (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)),
          x ^ (insert s(φ a, φ b) (im φ S) ∪ pairIm (zp z) ∪ restIm M p q ψ).card ≤
      (N : ℝ) ^ w * x ^ (S.card + 1) * ((N : ℝ) * k) ^ t * (Kn L t v B * ((k : ℝ) ^ (v - 1) / N + (k : ℝ) ^ (v - 3))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set Z : ℝ := (k : ℝ) ^ (v - 1) / N + (k : ℝ) ^ (v - 3) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set C := Cm v (L + 2 * t) B with hC
  have hC0 : 0 ≤ C := Cm_nonneg _ _ hB
  set m := L + t + 1 with hm'
  have hone : ∀ φ : Fin w ↪ Fin N, ∑ z : Fin (2 * t) → Fin N,
      ∑ ψ ∈ rooted p q (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)),
        x ^ (insert s(φ a, φ b) (im φ S) ∪ pairIm (zp z) ∪ restIm M p q ψ).card ≤
      x ^ (S.card + 1) * ((N : ℝ) ^ 2 * x + 2 * m) ^ t * (C * Z) := by
    intro φ
    set E0 := insert s(φ a, φ b) (im φ S) with hE0
    have hE0c : E0.card = S.card + 1 := by
      rw [hE0, card_insert_of_notMem (fun h => hab (mem_im.1 h)), card_im]
    have hz : ∀ z : Fin (2 * t) → Fin N,
        ∑ ψ ∈ rooted p q (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)),
          x ^ (E0 ∪ pairIm (zp z) ∪ restIm M p q ψ).card ≤ x ^ (E0 ∪ pairIm (zp z)).card * (C * Z) := by
      intro z
      set Y := univ.image φ ∪ univ.image z with hY
      have hYc : Y.card ≤ L + 2 * t := by
        refine (card_union_le _ _).trans (add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))
        · simpa using hw
        · simp
      have hφY : ∀ c, φ c ∈ Y := fun c => mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      have hzY : ∀ c, z c ∈ Y := fun c => mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      have hcY : ∀ r, cyc (φ a) z (φ b) r ∈ Y := by
        intro r
        rcases mem_cyc (φ a) (φ b) z r with h | h | h
        · rw [h]; exact hφY _
        · rw [h]; exact hφY _
        · exact mem_union_right _ h
      have hU : ∀ e ∈ E0 ∪ pairIm (zp z), ∀ c ∈ e, c ∈ Y := by
        intro e he c hc
        rcases mem_union.1 he with he | he
        · rcases mem_insert.1 he with rfl | he
          · rcases Sym2.mem_iff.1 hc with rfl | rfl <;> exact hφY _
          · obtain ⟨e', -, rfl⟩ := mem_image.1 he
            obtain ⟨d, -, rfl⟩ := Sym2.mem_map.1 hc
            exact hφY _
        · obtain ⟨r, -, rfl⟩ := mem_image.1 he
          rcases Sym2.mem_iff.1 hc with rfl | rfl
          · exact hzY _
          · exact hzY _
      exact motif_sum hM hedges hv hpq hU hYc (hcY _) (hcY _) hN hx0 hx1 hB hk1 hNx
    refine (sum_le_sum fun z _ => hz z).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC0 hZ0)
    have h1 : ∑ z : Fin (2 * t) → Fin N, x ^ (E0 ∪ pairIm (zp z)).card ≤
        ∑ P : Fin t → Fin N × Fin N, x ^ (E0 ∪ pairIm P).card := by
      have h2 := sum_image (s := (univ : Finset (Fin (2 * t) → Fin N))) (g := zp)
        (f := fun P => x ^ (E0 ∪ pairIm P).card) (zp_injective.injOn)
      rw [← h2]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pow_nonneg hx0 _
    refine h1.trans ?_
    have h3 := pairs_sum (N := N) hx0 hx1 m t E0 (by omega)
    rwa [hE0c] at h3
  refine (sum_le_sum fun φ _ => hone φ).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have h4 : (N : ℝ) ^ 2 * x + 2 * m ≤ (B + 2 * m) * ((N : ℝ) * k) := by
    have h5 : (N : ℝ) ^ 2 * x ≤ B * ((N : ℝ) * k) := by
      have := mul_le_mul_of_nonneg_left hNx (show (0 : ℝ) ≤ N by positivity)
      nlinarith
    have h6 : (1 : ℝ) ≤ (N : ℝ) * k := one_le_mul_of_one_le_of_one_le hNr hk1
    have h7 : (2 : ℝ) * m ≤ 2 * m * ((N : ℝ) * k) := le_mul_of_one_le_right (by positivity) h6
    nlinarith
  have h8 : ((N : ℝ) ^ 2 * x + 2 * m) ^ t ≤ (B + 2 * m) ^ t * ((N : ℝ) * k) ^ t := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h4 _
  have h9 : (Fintype.card (Fin w ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ w := card_emb_le
  have h10 : Kn L t v B = (B + 2 * m) ^ t * C := by
    unfold Kn; rw [hC, hm']; push_cast; ring
  rw [h10]
  calc _ ≤ (N : ℝ) ^ w * (x ^ (S.card + 1) * ((B + 2 * m) ^ t * ((N : ℝ) * k) ^ t) * (C * Z)) := by
        refine mul_le_mul h9 ?_ (mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (by positivity)) (mul_nonneg hC0 hZ0))
          (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 (pow_nonneg hx0 _)) (mul_nonneg hC0 hZ0)
    _ = _ := by ring

/-- The motifs counted along one step, summed over the placements. -/
lemma sum_rt_le {M : SimpleGraph (Fin v)} (hM : M.Connected) (hedges : M.edgeFinset.card = v) (hv : 3 ≤ v)
    {p q : Fin v} (hpq : M.Adj p q) {w : ℕ} (hw : w ≤ L) (S : Finset (Sym2 (Fin w))) {a b : Fin w} (hab : s(a, b) ∉ S)
    (hS : S.card + 1 ≤ L) (hvL : v ≤ L) (hN : 0 < N) (hk : 0 < k) {x B P : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hB : 0 ≤ B)
    (hP : 1 ≤ P) (hNx : (N : ℝ) * x ≤ B * k) (ρ : SimpleGraph (Fin N) → ℝ) (hρ : ∀ A, 0 ≤ ρ A)
    (hpres : ∀ E : Finset (Sym2 (Fin N)), E.card ≤ 2 * L + t → wIn G k ρ E ≤ (P * x) ^ E.card * wIn G k ρ ∅)
    (i : Fin (2 * t + 2)) :
    ∑ φ : Fin w ↪ Fin N, ∑ A ∈ fIn G k (insert s(φ a, φ b) (im φ S)), ρ A *
        ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t),
          ((rt M p q A (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1))).card : ℝ) ≤
      P ^ (2 * L + t) * wIn G k ρ ∅ * ((N : ℝ) ^ w * x ^ (S.card + 1) * ((N : ℝ) * k) ^ t *
        (Kn L t v B * ((k : ℝ) ^ (v - 1) / N + (k : ℝ) ^ (v - 3)))) := by
  have hW : 0 ≤ wIn G k ρ ∅ := wIn_nonneg hρ _
  have hP0 : 0 ≤ P := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_count (t := t) hM hedges hv hpq hw S hab hS hN hk hx0 hx1 hB hNx i)
    (mul_nonneg (pow_nonneg hP0 (2 * L + t)) hW))
  rw [mul_sum]
  refine sum_le_sum fun φ _ => ?_
  set E0 := insert s(φ a, φ b) (im φ S) with hE0
  set U : (Fin (2 * t) → Fin N) → (Fin v ↪ Fin N) → Finset (Sym2 (Fin N)) := fun z ψ =>
    E0 ∪ pairIm (zp z) ∪ restIm M p q ψ with hU
  set R : (Fin (2 * t) → Fin N) → Finset (Fin v ↪ Fin N) := fun z =>
    rooted p q (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)) with hR
  have h1 : ∑ A ∈ fIn G k E0, ρ A * ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t),
      ((rt M p q A (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1))).card : ℝ) ≤
      ∑ z, ∑ ψ ∈ R z, wIn G k ρ (U z ψ) := by
    have h2 : ∀ A ∈ fIn G k E0, ρ A * ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t),
        ((rt M p q A (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1))).card : ℝ) ≤
        ∑ z, ∑ ψ ∈ R z, if (∀ e ∈ U z ψ, e ∈ A.edgeSet) then ρ A else 0 := by
      intro A hA
      rw [mul_sum]
      refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ
        (VS G A (im φ S) (φ a) (φ b) (2 * t))) fun z _ _ => sum_nonneg fun ψ _ => by
          split_ifs
          · exact hρ A
          · exact le_rfl)
      rw [rt_eq_filter, ← sum_boole, mul_sum]
      refine sum_le_sum fun ψ _ => ?_
      split_ifs with h3 h4 h4
      · rw [mul_one]
      · refine absurd (fun e he => ?_) h4
        rcases mem_union.1 he with he | he
        · rcases mem_union.1 he with he | he
          · exact (mem_filter.1 hA).2 e he
          · exact valid_path (mem_VS hz) e he
        · exact h3 e he
      · rw [mul_zero]; exact hρ A
      · rw [mul_zero]
    refine (sum_le_sum h2).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun ψ _ => ?_
    unfold wIn
    rw [sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => ?_
    split_ifs
    · exact hρ A
    · exact le_rfl
  refine h1.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun ψ _ => ?_
  have hc : (U z ψ).card ≤ 2 * L + t := by
    have c1 : E0.card ≤ L := by
      refine (card_insert_le _ _).trans ?_
      rw [card_im]; exact hS
    have c2 : (pairIm (zp z)).card ≤ t := card_image_le.trans (by simp)
    have c3 : (restIm M p q ψ).card ≤ L :=
      card_image_le.trans ((card_erase_le).trans (hedges.le.trans hvL))
    have c4 := card_union_le (E0 ∪ pairIm (zp z)) (restIm M p q ψ)
    have c5 := card_union_le E0 (pairIm (zp z))
    show (E0 ∪ pairIm (zp z) ∪ restIm M p q ψ).card ≤ 2 * L + t
    omega
  refine (hpres _ hc).trans ?_
  rw [mul_pow, mul_assoc, mul_assoc, mul_comm (x ^ _) (wIn G k ρ ∅)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP hc) (mul_nonneg hW (pow_nonneg hx0 _))

/-! ## Rooted counts along the walks -/

lemma sum_emb_pair_le {w : ℕ} {a b : Fin w} (hab : a ≠ b) (h : Fin N → Fin N → ℝ) (h0 : ∀ x y, 0 ≤ h x y) :
    ∑ φ : Fin w ↪ Fin N, h (φ a) (φ b) ≤ (N : ℝ) ^ (w - 2) * ∑ x, ∑ y, h x y := by
  have h1 : ∑ φ : Fin w ↪ Fin N, h (φ a) (φ b) ≤ ∑ φ : Fin w → Fin N, h (φ a) (φ b) := by
    have h2 := sum_image (s := (univ : Finset (Fin w ↪ Fin N))) (g := fun φ => (φ : Fin w → Fin N))
      (f := fun φ => h (φ a) (φ b)) (DFunLike.coe_injective.injOn)
    rw [← h2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h0 _ _
  refine h1.trans_eq ?_
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun φ : Fin w → Fin N => (φ a, φ b))
    (fun _ _ => mem_univ _) (fun φ => h (φ a) (φ b)), Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e : ∀ φ ∈ univ.filter (fun φ : Fin w → Fin N => (φ a, φ b) = (x, y)), h (φ a) (φ b) = h x y := by
    intro φ hφ
    have := (mem_filter.1 hφ).2
    rw [Prod.mk.injEq] at this
    rw [this.1, this.2]
  have e2 : univ.filter (fun φ : Fin w → Fin N => (φ a, φ b) = (x, y)) = univ.filter fun φ => φ a = x ∧ φ b = y :=
    filter_congr fun _ _ => Prod.mk.injEq _ _ _ _ ▸ Iff.rfl
  rw [sum_congr rfl e, sum_const, e2, card_two_fixed hab, nsmul_eq_mul]
  push_cast; rfl

/-- A function of one step, summed over the placements and the removal sequences of one factor. -/
lemma sum_emb_step_le {n l w : ℕ} {a b : Fin w} (hab : a ≠ b) {A : SimpleGraph (Fin N)} (hB : IsRegular (G \ A) l)
    (hA : IsRegular A k) (hkl : k ≤ l) (hk : 0 < k) (hn : 1 ≤ n) (S : Finset (Sym2 (Fin w))) {D : Fin N → Fin N → ℝ}
    (hD : ∀ u u', 0 ≤ D u u') (i : Fin (n + 2)) :
    ∑ φ : Fin w ↪ Fin N, ∑ z ∈ VS G A (im φ S) (φ a) (φ b) n, D (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)) ≤
      (N : ℝ) ^ (w - 2) * (dprod l k 0 (n + 1) / k * ∑ u, ∑ u', D u u') := by
  set h : Fin N → Fin N → ℝ := fun x y =>
    ∑ z : Fin n → Fin N, pe (Xw G A) n 0 x z y * D (cyc x z y i) (cyc x z y (i + 1)) with hh
  have h0 : ∀ x y, 0 ≤ h x y := fun x y =>
    sum_nonneg fun z _ => mul_nonneg (walk_weight_nonneg _ _ _ _ _) (hD _ _)
  have h1 : ∀ φ : Fin w ↪ Fin N, ∑ z ∈ VS G A (im φ S) (φ a) (φ b) n,
      D (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)) ≤ h (φ a) (φ b) := by
    intro φ
    rw [hh]; dsimp only
    refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ
      (VS G A (im φ S) (φ a) (φ b) n)) fun z _ _ => mul_nonneg (walk_weight_nonneg _ _ _ _ _) (hD _ _))
    rw [valid_le_walk (mem_VS hz), one_mul]
  refine (sum_le_sum fun φ _ => h1 φ).trans ((sum_emb_pair_le hab h h0).trans ?_)
  exact mul_le_mul_of_nonneg_left (walk_step_le hB hA hkl hk hn hD i) (by positivity)

end

end DenseHost.Motifs
