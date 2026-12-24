module

public import DenseHost.Reference.NormSmall

@[expose] public section

/-!
# Counting the copies of a motif in a host

`inj(F, G)/g^e = (N)_v/(N-1)^e + O(‖A/g - J/N‖ + 1/N)` for a connected graph with `v ≤ e`: replace the edges of `A/g`
by `J/N` one at a time.
-/

namespace DenseHost.Reference

open Finset Matrix OneFactorizations OneFactorizations.Sequential DenseHost.Switch DenseHost.Motifs
open scoped Classical

noncomputable section

variable {N v g : ℕ}

/-- The weight of the edge `z` under the map `φ`. -/
def ew (M : Matrix (Fin N) (Fin N) ℝ) (hM : ∀ u w, M u w = M w u) (φ : Fin v → Fin N) (z : Sym2 (Fin v)) : ℝ :=
  Sym2.lift ⟨fun a b => M (φ a) (φ b), fun _ _ => hM _ _⟩ z

lemma ew_mk (M : Matrix (Fin N) (Fin N) ℝ) (hM) (φ : Fin v → Fin N) (a b : Fin v) :
    ew M hM φ s(a, b) = M (φ a) (φ b) := rfl

lemma ew_congr (M : Matrix (Fin N) (Fin N) ℝ) (hM) {φ ψ : Fin v → Fin N} (z : Sym2 (Fin v))
    (h : ∀ x ∈ z, φ x = ψ x) : ew M hM φ z = ew M hM ψ z := by
  induction z using Sym2.ind with
  | _ a b => rw [ew_mk, ew_mk, h a (Sym2.mem_mk_left _ _), h b (Sym2.mem_mk_right _ _)]

lemma bilin_le (R : Matrix (Fin N) (Fin N) ℝ) {τ B1 B2 : ℝ} (hτ : 0 ≤ τ) (hR : opNorm R ≤ τ) (h1 : 0 ≤ B1)
    (h2 : 0 ≤ B2) (f h : Fin N → ℝ) (hf : ∀ x, |f x| ≤ B1) (hh : ∀ y, |h y| ≤ B2) :
    |∑ x, ∑ y, f x * R x y * h y| ≤ τ * N * (B1 * B2) := by
  have e : ∑ x, ∑ y, f x * R x y * h y = ∑ x, f x * ∑ y, R x y * h y := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_assoc _ _ _
  have hsq : ∀ (k : Fin N → ℝ) (B : ℝ), (∀ x, |k x| ≤ B) → ∑ x, k x ^ 2 ≤ N * B ^ 2 := by
    intro k B hk
    refine (sum_le_sum fun x _ => ?_).trans_eq
      (show ∑ _x : Fin N, B ^ 2 = N * B ^ 2 by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hk x) 2
  have h3 : ∑ x, (∑ y, R x y * h y) ^ 2 ≤ τ ^ 2 * ∑ y, h y ^ 2 := (opNorm_le_iff R hτ).1 hR h
  have h4 := sum_mul_sq_le_sq_mul_sq univ f (fun x => ∑ y, R x y * h y)
  have h5 : (∑ x, f x * ∑ y, R x y * h y) ^ 2 ≤ (τ * N * (B1 * B2)) ^ 2 := by
    refine h4.trans ?_
    refine (mul_le_mul (hsq f B1 hf) (h3.trans (mul_le_mul_of_nonneg_left (hsq h B2 hh) (sq_nonneg _)))
      (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans_eq ?_
    ring
  rw [e]
  exact abs_le_of_sq_le_sq h5 (by positivity)

/-- Summing over two coordinates again does not change a sum over all maps. -/
lemma sum_update2 (a b : Fin v) (hab : a ≠ b) (Φ : (Fin v → Fin N) → ℝ) :
    ∑ φ : Fin v → Fin N, ∑ x, ∑ y, Φ (Function.update (Function.update φ a x) b y) =
      (N : ℝ) ^ 2 * ∑ φ, Φ φ := by
  have one : ∀ (c : Fin v) (Ψ : (Fin v → Fin N) → ℝ),
      ∑ φ : Fin v → Fin N, ∑ x, Ψ (Function.update φ c x) = (N : ℝ) * ∑ φ, Ψ φ := by
    intro c Ψ
    have key : ∑ p : (Fin v → Fin N) × Fin N, Ψ (Function.update p.1 c p.2) =
        ∑ p : (Fin v → Fin N) × Fin N, Ψ p.1 := by
      refine sum_nbij' (fun p => (Function.update p.1 c p.2, p.1 c)) (fun p => (Function.update p.1 c p.2, p.1 c))
        (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun p _ => ?_) (fun p _ => ?_) (fun p _ => rfl)
      · simp
      · simp
    simp only [Fintype.sum_prod_type] at key
    rw [key, mul_sum]
    refine sum_congr rfl fun φ _ => ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ φ : Fin v → Fin N, ∑ x, ∑ y, Φ (Function.update (Function.update φ a x) b y) =
      (N : ℝ) * ∑ φ, ∑ y, Φ (Function.update φ b y) :=
    one a fun ψ => ∑ y, Φ (Function.update ψ b y)
  rw [h1, one b Φ, ← mul_assoc, sq]

/-- One replacement. -/
lemma step_le (M : Matrix (Fin N) (Fin N) ℝ) (hM) (R : Matrix (Fin N) (Fin N) ℝ) {τ q : ℝ} (hτ : 0 ≤ τ)
    (hR : opNorm R ≤ τ) (hq : 0 ≤ q) (hMq : ∀ u w, |M u w| ≤ q) (hN : 0 < N) (a b : Fin v) (hab : a ≠ b)
    (S : Finset (Sym2 (Fin v))) (hS : s(a, b) ∉ S) :
    |∑ φ : Fin v → Fin N, (∏ z ∈ S, ew M hM φ z) * R (φ a) (φ b)| ≤ τ * (N : ℝ) ^ v / N * q ^ S.card := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set Φ : (Fin v → Fin N) → ℝ := fun φ => (∏ z ∈ S, ew M hM φ z) * R (φ a) (φ b) with hΦ
  set Sa := S.filter fun z => a ∈ z with hSa
  set Sr := S.filter fun z => a ∉ z with hSr
  set Sb := Sr.filter fun z => b ∈ z with hSb
  set Sc := Sr.filter fun z => b ∉ z with hSc
  have hnotb : ∀ z ∈ Sa, b ∉ z := by
    intro z hz hbz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    exact hS ((Sym2.mem_and_mem_iff hab).1 ⟨hz2, hbz⟩ ▸ hz1)
  have hcard : Sa.card + Sb.card + Sc.card = S.card := by
    rw [add_assoc, hSb, hSc, card_filter_add_card_filter_not, hSa, hSr, card_filter_add_card_filter_not]
  have hprod : ∀ φ : Fin v → Fin N,
      |∑ x, ∑ y, Φ (Function.update (Function.update φ a x) b y)| ≤ τ * N * q ^ S.card := by
    intro φ
    set f : Fin N → ℝ := fun x => ∏ z ∈ Sa, ew M hM (Function.update φ a x) z with hf
    set h : Fin N → ℝ := fun y => ∏ z ∈ Sb, ew M hM (Function.update φ b y) z with hh
    set C : ℝ := ∏ z ∈ Sc, ew M hM φ z with hC
    have hew : ∀ (ψ : Fin v → Fin N) (T : Finset (Sym2 (Fin v))), |∏ z ∈ T, ew M hM ψ z| ≤ q ^ T.card := by
      intro ψ T
      rw [abs_prod, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun z _ => ?_
      induction z using Sym2.ind with
      | _ c d => exact hMq _ _
    have key : ∀ x y, Φ (Function.update (Function.update φ a x) b y) = C * (f x * R x y * h y) := by
      intro x y
      set ψ := Function.update (Function.update φ a x) b y with hψ
      have ha : ψ a = x := by rw [hψ, Function.update_of_ne hab, Function.update_self]
      have hb : ψ b = y := by rw [hψ, Function.update_self]
      have h1 : ∏ z ∈ Sa, ew M hM ψ z = f x := by
        refine prod_congr rfl fun z hz => ew_congr M hM z fun c hc => ?_
        have : c ≠ b := fun e => hnotb z hz (e ▸ hc)
        rw [hψ, Function.update_of_ne this]
      have h2 : ∏ z ∈ Sb, ew M hM ψ z = h y := by
        refine prod_congr rfl fun z hz => ew_congr M hM z fun c hc => ?_
        have hza : a ∉ z := (mem_filter.1 (mem_filter.1 hz).1).2
        have : c ≠ a := fun e => hza (e ▸ hc)
        by_cases hcb : c = b
        · subst hcb; rw [hb, Function.update_self]
        · rw [hψ, Function.update_of_ne hcb, Function.update_of_ne this, Function.update_of_ne hcb]
      have h3 : ∏ z ∈ Sc, ew M hM ψ z = C := by
        refine prod_congr rfl fun z hz => ew_congr M hM z fun c hc => ?_
        have hza : a ∉ z := (mem_filter.1 (mem_filter.1 hz).1).2
        have hzb : b ∉ z := (mem_filter.1 hz).2
        have h4 : c ≠ a := fun e => hza (e ▸ hc)
        have h5 : c ≠ b := fun e => hzb (e ▸ hc)
        rw [hψ, Function.update_of_ne h5, Function.update_of_ne h4]
      have hsplit : ∏ z ∈ S, ew M hM ψ z = f x * (h y * C) := by
        rw [← prod_filter_mul_prod_filter_not S (fun z => a ∈ z), ← hSa, ← hSr,
          ← prod_filter_mul_prod_filter_not Sr (fun z => b ∈ z), ← hSb, ← hSc, h1, h2, h3]
      simp only [hΦ]
      rw [hsplit, ha, hb]
      ring
    simp only [key, ← mul_sum]
    rw [abs_mul]
    have h1 := bilin_le R hτ hR (pow_nonneg hq Sa.card) (pow_nonneg hq Sb.card) f h
      (fun x => hew _ _) (fun y => hew _ _)
    refine (mul_le_mul (hew φ Sc) h1 (abs_nonneg _) (pow_nonneg hq _)).trans_eq ?_
    rw [← hcard, pow_add, pow_add]
    ring
  have h1 := sum_update2 (N := N) a b hab Φ
  have h2 : |(N : ℝ) ^ 2 * ∑ φ, Φ φ| ≤ (N : ℝ) ^ v * (τ * N * q ^ S.card) := by
    rw [← h1]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun φ _ => hprod φ).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))] at h2
  change |∑ φ, Φ φ| ≤ _
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) (pow_pos hNr 2)
  field_simp

/-- All the edges in a set replaced: the sum of the weights is close to that of `J/N`. -/
lemma tele (M : Matrix (Fin N) (Fin N) ℝ) (hM) {τ q : ℝ} (hτ : 0 ≤ τ)
    (hR : opNorm (M - of fun _ _ => (N : ℝ)⁻¹) ≤ τ) (hq : (N : ℝ)⁻¹ ≤ q) (hMq : ∀ u w, |M u w| ≤ q) (hN : 0 < N)
    (E S : Finset (Sym2 (Fin v))) (hE : ∀ z ∈ E, ¬z.IsDiag) (hS : S ⊆ E) :
    |(∑ φ : Fin v → Fin N, ∏ z ∈ S, ew M hM φ z) * ((N : ℝ)⁻¹) ^ (E.card - S.card) -
        (N : ℝ) ^ v * ((N : ℝ)⁻¹) ^ E.card| ≤ S.card * (τ * (N : ℝ) ^ v / N * q ^ (E.card - 1)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNi : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hNr.le
  have hq0 : 0 ≤ q := hNi.trans hq
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one,
      card_empty, Nat.sub_zero, Nat.cast_pow, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
  | insert z S hz ih =>
    have hzE : z ∈ E := hS (mem_insert_self _ _)
    have hSE : S ⊆ E := (subset_insert _ _).trans hS
    have ih := ih hSE
    have hlt : S.card < E.card := card_lt_card ⟨hSE, fun h => hz (h hzE)⟩
    have hnd := hE z hzE
    induction z using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun e => hnd (Sym2.mk_isDiag_iff.2 e)
      have h1 := step_le M hM (M - of fun _ _ => (N : ℝ)⁻¹) hτ hR hq0 hMq hN a b hab S hz
      set X := ∑ φ : Fin v → Fin N, (∏ z ∈ S, ew M hM φ z) *
        (M - of fun _ _ => (N : ℝ)⁻¹ : Matrix (Fin N) (Fin N) ℝ) (φ a) (φ b) with hX
      set Y := ∑ φ : Fin v → Fin N, ∏ z ∈ S, ew M hM φ z with hY
      have hsum : ∑ φ : Fin v → Fin N, ∏ z ∈ insert s(a, b) S, ew M hM φ z = X + Y * (N : ℝ)⁻¹ := by
        rw [hX, hY, sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun φ _ => ?_
        rw [prod_insert hz, ew_mk, Matrix.sub_apply, Matrix.of_apply]
        ring
      have hk : E.card - S.card = E.card - (S.card + 1) + 1 := by omega
      set k := E.card - (S.card + 1) with hkdef
      have e : (X + Y * (N : ℝ)⁻¹) * ((N : ℝ)⁻¹) ^ k - (N : ℝ) ^ v * ((N : ℝ)⁻¹) ^ E.card =
          X * ((N : ℝ)⁻¹) ^ k +
            (Y * ((N : ℝ)⁻¹) ^ (E.card - S.card) - (N : ℝ) ^ v * ((N : ℝ)⁻¹) ^ E.card) := by
        rw [hk, pow_succ]; ring
      rw [card_insert_of_notMem hz, ← hkdef, hsum, e, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      refine (abs_add_le _ _).trans ?_
      rw [add_comm (((S.card : ℝ)) * _)]
      refine add_le_add ?_ ih
      rw [abs_mul, abs_of_nonneg (pow_nonneg hNi _)]
      refine (mul_le_mul h1 (pow_le_pow_left₀ hNi hq _) (pow_nonneg hNi _) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← pow_add]
      congr 2
      omega

/-- **The count of a motif in a host.** -/
theorem motif_count {c1 τ : ℝ} (hc1 : 0 < c1) (hc11 : c1 ≤ 1) (F : SimpleGraph (Fin v)) (hF : F.Connected)
    (hve : v ≤ F.edgeFinset.card) (G : SimpleGraph (Fin N)) (hG : IsRegular G g) (hN : 2 ≤ N) (hg : c1 * N ≤ g)
    (hgN : g ≤ N) (hτ : opNorm (DenseHost.centred G g) ≤ τ) :
    |inj F G / (g : ℝ) ^ F.edgeFinset.card - (N.descFactorial v : ℝ) / ((N - 1 : ℕ) : ℝ) ^ F.edgeFinset.card| ≤
      (F.edgeFinset.card * c1⁻¹ ^ F.edgeFinset.card) * τ +
        ((v : ℝ) ^ 2 * c1⁻¹ ^ 2 + (2 ^ F.edgeFinset.card * ((v : ℝ) ^ 2 + v + 1) + 1)) / N := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.edgeFinset.card = e := ⟨_, rfl⟩
  rw [he] at hve ⊢
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hgr : (0 : ℝ) < g := lt_of_lt_of_le (mul_pos hc1 hNr) hg
  have hg0 : 0 < g := by exact_mod_cast hgr
  have hτ0 : 0 ≤ τ := (opNorm_nonneg _).trans hτ
  have hv0 : 0 < v := Fin.pos_iff_nonempty.2 hF.nonempty
  have hNg : (N : ℝ) * (g : ℝ)⁻¹ ≤ c1⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hgr, inv_mul_eq_div, le_div_iff₀ hc1, mul_comm]; exact hg
  have hc1i : 1 ≤ c1⁻¹ := (one_le_inv₀ hc1).2 hc11
  set M : Matrix (Fin N) (Fin N) ℝ := of fun u w => adj G u w / g with hMdef
  have hMs : ∀ u w, M u w = M w u := by
    intro u w
    simp only [hMdef, Matrix.of_apply, adj, SimpleGraph.adj_comm]
  have hMq : ∀ u w, |M u w| ≤ (g : ℝ)⁻¹ := by
    intro u w
    simp only [hMdef, Matrix.of_apply, adj]
    split_ifs
    · rw [one_div, abs_of_nonneg (inv_nonneg.2 hgr.le)]
    · rw [zero_div, abs_zero]; exact inv_nonneg.2 hgr.le
  have hcen : (M - of fun _ _ => (N : ℝ)⁻¹) = DenseHost.centred G g := by
    ext u w
    simp only [Matrix.sub_apply, hMdef, DenseHost.centred, Matrix.of_apply, one_div]
  -- homomorphisms
  set homs := univ.filter fun φ : Fin v → Fin N => ∀ a b, F.Adj a b → G.Adj (φ a) (φ b) with hhoms
  have hsum : ∑ φ : Fin v → Fin N, ∏ z ∈ F.edgeFinset, ew M hMs φ z = (homs.card : ℝ) / (g : ℝ) ^ e := by
    rw [hhoms, card_filter, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun φ _ => ?_
    by_cases h : ∀ a b, F.Adj a b → G.Adj (φ a) (φ b)
    · rw [if_pos h, Nat.cast_one]
      have : ∀ z ∈ F.edgeFinset, ew M hMs φ z = (g : ℝ)⁻¹ := by
        intro z hz
        induction z using Sym2.ind with
        | _ a b =>
          have hab : F.Adj a b := by simpa using hz
          rw [ew_mk]
          simp only [hMdef, Matrix.of_apply, adj, if_pos (h a b hab), one_div]
      rw [prod_congr rfl this, prod_const, he, inv_pow, one_div]
    · rw [if_neg h, Nat.cast_zero, zero_div]
      simp only [not_forall] at h
      obtain ⟨a, b, hab, hn⟩ := h
      refine prod_eq_zero (i := s(a, b)) (by simpa using hab) ?_
      rw [ew_mk]
      simp only [hMdef, Matrix.of_apply, adj, if_neg hn, zero_div]
  have htele := tele M hMs hτ0 (hcen ▸ hτ) (inv_anti₀ hgr (by exact_mod_cast hgN)) hMq hN0 F.edgeFinset
    F.edgeFinset (fun z hz => by
      induction z using Sym2.ind with
      | _ a b =>
        have hab : F.Adj a b := by simpa using hz
        exact fun h => hab.ne (Sym2.mk_isDiag_iff.1 h)) subset_rfl
  rw [hsum, Nat.sub_self, pow_zero, mul_one, he] at htele
  have h1 : |(homs.card : ℝ) / (g : ℝ) ^ e - (N : ℝ) ^ v * ((N : ℝ)⁻¹) ^ e| ≤ (e * c1⁻¹ ^ e) * τ := by
    refine htele.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have he1 : e - 1 + 1 = e := by omega
    have h2 : τ * (N : ℝ) ^ v / N * (g : ℝ)⁻¹ ^ (e - 1) ≤ τ * ((N : ℝ) * (g : ℝ)⁻¹) ^ (e - 1) := by
      have h3 : (N : ℝ) ^ v ≤ (N : ℝ) ^ (e - 1) * N := by
        rw [← pow_succ, he1]; exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega)) hve
      rw [mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ hNr, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hτ0
    refine h2.trans ?_
    rw [mul_comm (c1⁻¹ ^ e)]
    refine mul_le_mul_of_nonneg_left ?_ hτ0
    exact (pow_le_pow_left₀ (by positivity) hNg _).trans (pow_le_pow_right₀ hc1i (by omega))
  -- injective against all
  have h2 : |inj F G / (g : ℝ) ^ e - (homs.card : ℝ) / (g : ℝ) ^ e| ≤ (v : ℝ) ^ 2 * c1⁻¹ ^ 2 / N := by
    have hinj : inj F G = ((homs.filter Function.Injective).card : ℝ) := by
      rw [inj_eq]
      congr 1
      refine card_bij (fun φ _ => ⇑φ) (fun φ hφ => ?_) (fun a _ b _ h => DFunLike.coe_injective h) fun w hw => ?_
      · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, mem_embs.1 hφ⟩, φ.injective⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hw
        exact ⟨⟨w, h2⟩, mem_embs.2 (mem_filter.1 h1).2, rfl⟩
    have hsplit := card_filter_add_card_filter_not (s := homs) Function.Injective
    have hbad : (homs.filter fun φ => ¬Function.Injective φ).card ≤ v * v * (N * g ^ (v - 2)) := by
      have hsub : (homs.filter fun φ => ¬Function.Injective φ) ⊆
          (univ.filter fun p : Fin v × Fin v => p.1 ≠ p.2).biUnion fun p =>
            univ.biUnion fun u => homs.filter fun φ => φ p.1 = u ∧ φ p.2 = u := by
        intro φ hφ
        obtain ⟨h1, h2⟩ := mem_filter.1 hφ
        obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.1 h2
        exact mem_biUnion.2 ⟨(x, y), mem_filter.2 ⟨mem_univ _, hne⟩,
          mem_biUnion.2 ⟨φ x, mem_univ _, mem_filter.2 ⟨h1, rfl, hxy.symm⟩⟩⟩
      have hone : ∀ p : Fin v × Fin v, p.1 ≠ p.2 → ∀ u : Fin N,
          (homs.filter fun φ => φ p.1 = u ∧ φ p.2 = u).card ≤ g ^ (v - 2) := by
        intro p hp u
        have h2v : ({p.1, p.2} : Finset (Fin v)).card = 2 := card_pair hp
        have h2v' := card_le_univ ({p.1, p.2} : Finset (Fin v))
        rw [h2v, Fintype.card_fin] at h2v'
        have h := card_ext_le hF G (fun w => le_of_eq (by convert hG w)) (v - 2) {p.1, p.2}
          ⟨p.1, mem_insert_self _ _⟩ (by omega) (fun _ => u)
        refine le_trans (card_le_card fun φ hφ => ?_) h
        obtain ⟨h1, h3, h4⟩ := mem_filter.1 hφ
        refine mem_filter.2 ⟨mem_univ _, fun a ha => ?_, (mem_filter.1 h1).2⟩
        rcases mem_insert.1 ha with rfl | ha
        · exact h3
        · rw [mem_singleton.1 ha]; exact h4
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      refine (sum_le_sum (g := fun _ => N * g ^ (v - 2)) fun p hp => ?_).trans ?_
      · refine card_biUnion_le.trans ((sum_le_sum fun u _ => hone p (mem_filter.1 hp).2 u).trans_eq ?_)
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      · rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin]))
    rw [hinj, div_sub_div_same, abs_div, abs_of_pos (pow_pos hgr e)]
    have h3 : |((homs.filter Function.Injective).card : ℝ) - homs.card| =
        (homs.filter fun φ => ¬Function.Injective φ).card := by
      rw [← hsplit, Nat.cast_add, show ∀ x y : ℝ, x - (x + y) = -y by intros; ring, abs_neg, Nat.abs_cast]
    rw [h3, div_le_div_iff₀ (pow_pos hgr e) hNr]
    rcases lt_or_ge v 2 with hv2 | hv2
    · have : (homs.filter fun φ => ¬Function.Injective φ).card = 0 := by
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun φ _ h => h fun x y _ => ?_)
        exact Fin.ext (by have := x.isLt; have := y.isLt; omega)
      rw [this, Nat.cast_zero, zero_mul]
      positivity
    have h4 : ((homs.filter fun φ => ¬Function.Injective φ).card : ℝ) ≤ (v : ℝ) ^ 2 * (N * (g : ℝ) ^ (v - 2)) := by
      rw [sq]; exact_mod_cast hbad
    have h5 : (N : ℝ) ^ 2 ≤ c1⁻¹ ^ 2 * (g : ℝ) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ hNr.le ?_ 2
      rw [inv_mul_eq_div, le_div_iff₀ hc1, mul_comm]; exact hg
    have h6 : (g : ℝ) ^ (v - 2) * (g : ℝ) ^ 2 ≤ (g : ℝ) ^ e := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by exact_mod_cast hg0) (by omega)
    calc ((homs.filter fun φ => ¬Function.Injective φ).card : ℝ) * N
        ≤ (v : ℝ) ^ 2 * (N * (g : ℝ) ^ (v - 2)) * N := mul_le_mul_of_nonneg_right h4 hNr.le
      _ = (v : ℝ) ^ 2 * (g : ℝ) ^ (v - 2) * (N : ℝ) ^ 2 := by ring
      _ ≤ (v : ℝ) ^ 2 * (g : ℝ) ^ (v - 2) * (c1⁻¹ ^ 2 * (g : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (v : ℝ) ^ 2 * c1⁻¹ ^ 2 * ((g : ℝ) ^ (v - 2) * (g : ℝ) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  -- the complete graph
  have h3 : |(N : ℝ) ^ v * ((N : ℝ)⁻¹) ^ e - (N.descFactorial v : ℝ) / ((N - 1 : ℕ) : ℝ) ^ e| ≤
      (2 ^ e * ((v : ℝ) ^ 2 + v + 1) + 1) / N := by
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hfle : (N.descFactorial v : ℝ) ≤ (N : ℝ) ^ v := by exact_mod_cast Nat.descFactorial_le_pow N v
    have hf0 : (0 : ℝ) ≤ N.descFactorial v := Nat.cast_nonneg _
    have hhalf : (N : ℝ) ^ e ≤ 2 ^ e * ((N : ℝ) - 1) ^ e := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hNr.le (by linarith) e
    rw [hN1]
    rcases eq_or_lt_of_le hve with hve' | hve'
    · rw [← hve'] at hhalf ⊢
      have hA : (N : ℝ) ^ v * ((N : ℝ)⁻¹) ^ v = 1 := by rw [← mul_pow, mul_inv_cancel₀ hNr.ne', one_pow]
      rw [hA]
      -- bounds of the falling factorial
      have hlow : (N : ℝ) ^ v * (1 - (v : ℝ) ^ 2 / N) ≤ N.descFactorial v := by
        have h : ∀ k : ℕ, k ≤ N → (N : ℝ) ^ k * (1 - (k : ℝ) ^ 2 / N) ≤ N.descFactorial k := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have ih := ih (by omega)
            have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
            rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ N)]
            refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
            have key : (N : ℝ) * (1 - ((k : ℝ) + 1) ^ 2 / N) ≤ ((N : ℝ) - k) * (1 - (k : ℝ) ^ 2 / N) := by
              have e1 : (N : ℝ) * (1 - ((k : ℝ) + 1) ^ 2 / N) = N - ((k : ℝ) + 1) ^ 2 := by field_simp
              have e2 : ((N : ℝ) - k) * (1 - (k : ℝ) ^ 2 / N) = N - k - (k : ℝ) ^ 2 + (k : ℝ) ^ 3 / N := by
                field_simp; ring
              have : (0 : ℝ) ≤ (k : ℝ) ^ 3 / N := by positivity
              rw [e1, e2]; nlinarith
            rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc,
              show ((N : ℝ) - k) * ((N : ℝ) ^ k * (1 - (k : ℝ) ^ 2 / N)) =
                (N : ℝ) ^ k * (((N : ℝ) - k) * (1 - (k : ℝ) ^ 2 / N)) by ring]
            exact mul_le_mul_of_nonneg_left key (pow_nonneg hNr.le _)
        rcases le_or_gt v N with h' | h'
        · exact h v h'
        · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hNr.le _) ?_) hf0
          have : (N : ℝ) ≤ (v : ℝ) ^ 2 := by
            have : N ≤ v ^ 2 := le_trans h'.le (Nat.le_self_pow two_ne_zero v)
            exact_mod_cast this
          rw [sub_nonpos, le_div_iff₀ hNr, one_mul]; exact this
      have hpow : ((N : ℝ) - 1) ^ v ≤ (N : ℝ) ^ v := pow_le_pow_left₀ hd.le (by linarith) v
      have hber : (N : ℝ) ^ v * (1 - (v : ℝ) / N) ≤ ((N : ℝ) - 1) ^ v := by
        have h := one_add_mul_le_pow (a := -(N : ℝ)⁻¹) (by
          have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          linarith) v
        have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hNr.le v)
        rw [← mul_pow, show (N : ℝ) * (1 + -(N : ℝ)⁻¹) = (N : ℝ) - 1 by field_simp; ring] at h'
        refine le_trans (le_of_eq ?_) h'
        ring
      have hD : (0 : ℝ) < ((N : ℝ) - 1) ^ v := pow_pos hd v
      rw [show (1 : ℝ) - (N.descFactorial v : ℝ) / ((N : ℝ) - 1) ^ v =
        (((N : ℝ) - 1) ^ v - N.descFactorial v) / ((N : ℝ) - 1) ^ v by field_simp, abs_div, abs_of_pos hD,
        div_le_iff₀ hD]
      have hX : (0 : ℝ) ≤ (N : ℝ) ^ v := pow_nonneg hNr.le v
      have hY : |((N : ℝ) - 1) ^ v - N.descFactorial v| ≤ (N : ℝ) ^ v * ((v : ℝ) ^ 2 + v) / N := by
        have e1 : (N : ℝ) ^ v * (1 - (v : ℝ) ^ 2 / N) = (N : ℝ) ^ v - (N : ℝ) ^ v * (v : ℝ) ^ 2 / N := by ring
        have e2 : (N : ℝ) ^ v * (1 - (v : ℝ) / N) = (N : ℝ) ^ v - (N : ℝ) ^ v * (v : ℝ) / N := by ring
        have e3 : (N : ℝ) ^ v * ((v : ℝ) ^ 2 + v) / N =
            (N : ℝ) ^ v * (v : ℝ) ^ 2 / N + (N : ℝ) ^ v * (v : ℝ) / N := by ring
        have p1 : 0 ≤ (N : ℝ) ^ v * (v : ℝ) ^ 2 / N := by positivity
        have p2 : 0 ≤ (N : ℝ) ^ v * (v : ℝ) / N := by positivity
        rw [abs_le]
        constructor <;> linarith
      refine hY.trans ?_
      have hNX : (N : ℝ) ^ v * ((v : ℝ) ^ 2 + v) ≤ (2 ^ v * ((v : ℝ) ^ 2 + v + 1) + 1) * ((N : ℝ) - 1) ^ v := by
        have h1 := mul_le_mul_of_nonneg_right hhalf (show 0 ≤ (v : ℝ) ^ 2 + v by positivity)
        have h2 : (0 : ℝ) ≤ 2 ^ v * ((N : ℝ) - 1) ^ v := mul_nonneg (pow_nonneg (by norm_num) _) hD.le
        refine h1.trans ?_
        linear_combination h2 + hD.le
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hNX hNr.le
    · have h4 : (N : ℝ) ^ v * N ≤ (N : ℝ) ^ e := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) hve'
      have hA : (N : ℝ) ^ v * ((N : ℝ)⁻¹) ^ e ≤ 1 / N := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hNr _) hNr, one_mul]; exact h4
      have hB : (N.descFactorial v : ℝ) / ((N : ℝ) - 1) ^ e ≤ 2 ^ e / N := by
        rw [div_le_div_iff₀ (pow_pos hd _) hNr]
        exact ((mul_le_mul_of_nonneg_right hfle hNr.le).trans h4).trans hhalf
      have hA0 : 0 ≤ (N : ℝ) ^ v * ((N : ℝ)⁻¹) ^ e := by positivity
      have hB0 : 0 ≤ (N.descFactorial v : ℝ) / ((N : ℝ) - 1) ^ e := div_nonneg hf0 (pow_nonneg hd.le _)
      have hfin : (1 : ℝ) / N + 2 ^ e / N ≤ (2 ^ e * ((v : ℝ) ^ 2 + v + 1) + 1) / N := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hNr.le
        have h2 : (2 : ℝ) ^ e * 1 ≤ 2 ^ e * ((v : ℝ) ^ 2 + v + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
          have : (0 : ℝ) ≤ v := Nat.cast_nonneg _
          nlinarith
        linarith
      refine le_trans ?_ hfin
      have p : (0 : ℝ) ≤ 2 ^ e / N := by positivity
      have q : (0 : ℝ) ≤ 1 / N := by positivity
      rw [abs_le]
      constructor <;> linarith
  have h4 := abs_sub_le (inj F G / (g : ℝ) ^ e) ((homs.card : ℝ) / (g : ℝ) ^ e)
    ((N.descFactorial v : ℝ) / ((N - 1 : ℕ) : ℝ) ^ e)
  have h5 := abs_sub_le ((homs.card : ℝ) / (g : ℝ) ^ e) ((N : ℝ) ^ v * ((N : ℝ)⁻¹) ^ e)
    ((N.descFactorial v : ℝ) / ((N - 1 : ℕ) : ℝ) ^ e)
  rw [add_div ((v : ℝ) ^ 2 * c1⁻¹ ^ 2)]
  linarith

end

end DenseHost.Reference
