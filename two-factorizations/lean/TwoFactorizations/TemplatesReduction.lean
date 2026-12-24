module

public import TwoFactorizations.Skeleton
public import OneFactorizations.Cumulants.Templates

/-!
# `Templates`: reduction to the form of the Taylor coefficients of `log W_G`

`templates_of_coeffs` reduces the step `Templates` to `TaylorForm`, which is
proved in `TaylorMain.lean`. The elimination of the forests and the passage from products of `Y` to
counts of subgraphs are proved.
-/

@[expose] public section

namespace TwoFactorizations

open Finset Filter
open OneFactorizations (regs Ymat)
open OneFactorizations.Sequential (inj Cyc)
open OneFactorizations.Cumulants (cl qm qm_surj sum_maps_eq chiG homc homc_forest quot Loopfree homc_eq_sum
  inj_bot quot_edges_le quot_chi_le cl_lt HG HG_edges_le HG_chi_le cyc_of_not_isAcyclic card_edges_add_chiG)
open scoped Classical Topology

noncomputable section

/-- The graphs with a cycle on at most `M` vertices. -/
abbrev Idx (M : ℕ) := {p : Σ v : Fin (M + 1), SimpleGraph (Fin v.val) // ¬p.2.IsAcyclic}

instance (M : ℕ) : Fintype (Idx M) := Fintype.ofFinite _

/-- Families of functions of graphs, indexed by `n` and `j`. -/
abbrev Fam := ∀ n : ℕ, ℕ → SimpleGraph (Fin (2 * n + 1)) → ℝ

/-- The size condition on the coefficient of the graph `F`; the degree of the regular graphs is `2j`. -/
def Small (C : ℝ) (n j : ℕ) {v : ℕ} (F : SimpleGraph (Fin v)) (c : ℝ) : Prop :=
  |c| * ((2 * n + 1 : ℕ) : ℝ) ^ chiG F * ((2 * j : ℕ) : ℝ) ^ F.edgeFinset.card ≤ C * (2 * n + 1 : ℕ)

/-- A constant plus a combination of counts of graphs with a cycle and small coefficients. -/
def Rep (M : ℕ) (f : Fam) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∃ (κ : ℝ) (c : Idx M → ℝ),
    (∀ p, Small C n j p.1.2 (c p)) ∧
    ∀ G ∈ regs (2 * n + 1) (2 * j), f n j G = κ + ∑ p, c p * inj p.1.2 G

lemma Small.mono {C C' : ℝ} {n j v : ℕ} {F : SimpleGraph (Fin v)} {c : ℝ} (h : Small C n j F c) (hC : C ≤ C') :
    Small C' n j F c :=
  h.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))

lemma rep_const (M : ℕ) (k : ℕ → ℕ → ℝ) : Rep M fun n j _ => k n j := by
  refine ⟨0, Eventually.of_forall fun n j _ _ => ⟨k n j, 0, fun p => ?_, fun G _ => ?_⟩⟩
  · simp [Small]
  · simp

lemma Rep.add {M f g} (hf : Rep M f) (hg : Rep M g) : Rep M fun n j G => f n j G + g n j G := by
  obtain ⟨C, hf⟩ := hf
  obtain ⟨C', hg⟩ := hg
  refine ⟨C + C', ?_⟩
  filter_upwards [hf, hg] with n h1 h2 j hb hd
  obtain ⟨κ, c, hc, e⟩ := h1 j hb hd
  obtain ⟨κ', c', hc', e'⟩ := h2 j hb hd
  refine ⟨κ + κ', c + c', fun p => ?_, fun G hG => ?_⟩
  · have a := hc p
    have b := hc' p
    unfold Small at a b ⊢
    refine le_trans ?_ ((add_le_add a b).trans_eq (by ring))
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_add_le _ _)
      (by positivity)) (by positivity)
  · rw [e G hG, e' G hG]
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    ring

lemma Rep.sum {M : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Fam} (h : ∀ i ∈ s, Rep M (f i)) :
    Rep M fun n j G => ∑ i ∈ s, f i n j G := by
  induction s using Finset.induction with
  | empty => simpa using rep_const M fun _ _ => 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Rep.congr {M f g} (hf : Rep M f)
    (h : ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs (2 * n + 1) (2 * j), g n j G = f n j G) :
    Rep M g := by
  obtain ⟨C, hf⟩ := hf
  refine ⟨C, ?_⟩
  filter_upwards [hf, h] with n h1 h2 j hb hd
  obtain ⟨κ, c, hc, e⟩ := h1 j hb hd
  exact ⟨κ, c, hc, fun G hG => (h2 j hb hd G hG).trans (e G hG)⟩

lemma ev_one_le_bsize : ∀ᶠ n : ℕ in atTop, 1 ≤ bsize n := tendsto_bsize.eventually_ge_atTop 1

/-- **Generator.** Any graph with a small coefficient gives a representable family: forests are
traded for proper quotients. -/
lemma rep_inj {M : ℕ} : ∀ v ≤ M, ∀ (F : SimpleGraph (Fin v)) (b : ℕ → ℕ → ℝ),
    (∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → Small C n j F (b n j)) →
    Rep M fun n j G => b n j * inj F G := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hvM F b hb
    obtain ⟨C, hC⟩ := hb
    by_cases hF : F.IsAcyclic
    swap
    · set p0 : Idx M := ⟨⟨⟨v, by omega⟩, F⟩, hF⟩ with hp0
      refine ⟨max C 0, ?_⟩
      filter_upwards [hC] with n hn j h1 h2
      refine ⟨0, Pi.single p0 (b n j), fun p => ?_, fun G _ => ?_⟩
      · by_cases h : p = p0
        · subst h
          rw [Pi.single_eq_same]
          exact (hn j h1 h2).mono (le_max_left _ _)
        · rw [Pi.single_eq_of_ne h]
          unfold Small
          rw [abs_zero, zero_mul, zero_mul]
          exact mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
      · rw [zero_add, sum_eq_single p0]
        · rw [Pi.single_eq_same]
        · intro p _ h; rw [Pi.single_eq_of_ne h, zero_mul]
        · simp
    have hforest : ∀ n j, ∃ h : ℕ, ∀ G ∈ regs (2 * n + 1) (2 * j), homc F G = h := fun n j =>
      homc_forest (2 * n + 1) (2 * j) _ (Fin v) F rfl hF
    choose hom hhom using hforest
    have hterm : ∀ R ∈ (univ : Finset (Setoid (Fin v))).erase ⊥,
        Rep M fun n j G => if Loopfree F R then -b n j * inj (quot F R) G else 0 := by
      intro R hR
      have hlt := cl_lt (ne_of_mem_erase hR)
      by_cases hL : Loopfree F R
      swap
      · simp only [if_neg hL]
        exact rep_const M fun _ _ => 0
      simp only [if_pos hL]
      refine ih _ hlt (by omega) (quot F R) (fun n j => -b n j) ⟨C, ?_⟩
      filter_upwards [hC, ev_one_le_bsize] with n hn hb1 j h1 h2
      refine le_trans ?_ (hn j h1 h2)
      rw [abs_neg]
      have hN : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
      have hj : (1 : ℝ) ≤ ((2 * j : ℕ) : ℝ) := by
        exact_mod_cast (by have := hb1.trans h1; omega : 1 ≤ 2 * j)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (quot_chi_le F R hL))
        (abs_nonneg _)) (pow_le_pow_right₀ hj (quot_edges_le F R)) (by positivity) (by positivity)
    have hsum := (rep_const M fun n j => b n j * (hom n j : ℝ)).add (Rep.sum _ hterm)
    refine hsum.congr (Eventually.of_forall fun n j _ _ G hG => ?_)
    have h1 := homc_eq_sum F G
    rw [hhom n j G hG, ← add_sum_erase _ _ (mem_univ (⊥ : Setoid (Fin v))), inj_bot] at h1
    have h2 : ∑ R ∈ univ.erase ⊥, (if Loopfree F R then -b n j * inj (quot F R) G else 0)
        = -b n j * ∑ R ∈ univ.erase ⊥, (if Loopfree F R then inj (quot F R) G else 0) := by
      rw [mul_sum]
      exact sum_congr rfl fun R _ => by split_ifs <;> simp
    rw [h2, h1]
    ring

/-- A representation on at most `M` vertices is one on at most `M' ≥ M` vertices. -/
lemma Rep.mono {M M' f} (h : Rep M f) (hM : M ≤ M') : Rep M' f := by
  obtain ⟨C, h⟩ := h
  set f' : Fam := fun n j G => if hr : bsize n ≤ j ∧ j ≤ n ∧ G ∈ regs (2 * n + 1) (2 * j) then f n j G else 0
  have hex : ∀ᶠ n in atTop, ∀ j, ∃ (κ : ℝ) (c : Idx M → ℝ), (bsize n ≤ j → j ≤ n →
      (∀ p, Small C n j p.1.2 (c p)) ∧
      ∀ G ∈ regs (2 * n + 1) (2 * j), f n j G = κ + ∑ p, c p * inj p.1.2 G) := by
    filter_upwards [h] with n hn j
    by_cases hj : bsize n ≤ j ∧ j ≤ n
    · obtain ⟨κ, c, hc⟩ := hn j hj.1 hj.2
      exact ⟨κ, c, fun _ _ => hc⟩
    · exact ⟨0, 0, fun a b => absurd ⟨a, b⟩ hj⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hex
  have hex' : ∀ n j, ∃ (κ : ℝ) (c : Idx M → ℝ), n0 ≤ n → bsize n ≤ j → j ≤ n →
      (∀ p, Small C n j p.1.2 (c p)) ∧
      ∀ G ∈ regs (2 * n + 1) (2 * j), f n j G = κ + ∑ p, c p * inj p.1.2 G := by
    intro n j
    by_cases hn : n0 ≤ n
    · obtain ⟨κ, c, hc⟩ := hn0 n hn j
      exact ⟨κ, c, fun _ => hc⟩
    · exact ⟨0, 0, fun a => absurd a hn⟩
  choose κ c hc using hex'
  have h1 : Rep M' fun n j G => κ n j + ∑ p : Idx M, c n j p * inj p.1.2 G := by
    refine (rep_const M' κ).add (Rep.sum _ fun p _ => ?_)
    refine rep_inj _ ((Nat.lt_succ_iff.1 p.1.1.isLt).trans hM) p.1.2 (fun n j => c n j p) ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop n0] with n hn j a b
    exact (hc n j hn a b).1 p
  refine h1.congr ?_
  filter_upwards [eventually_ge_atTop n0] with n hn j a b G hG
  exact (hc n j hn a b).2 G hG

/-- **Generator with `Y`.** An injective sum of products of `Y_e` over the edges of a kernel `R`, with a scalar
`O(N^(1 - i - χ))`, is representable: expand `Y = A_G / p - 1`. -/
lemma rep_Ysum {i : ℕ} (R : Setoid (Fin i × Fin 2)) (hR : ∀ e, qm R (e, 0) ≠ qm R (e, 1)) (k : ℕ → ℝ)
    (hk : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |k n| * ((2 * n + 1 : ℕ) : ℝ) ^ (i + chiG (HG R univ)) ≤ C * (2 * n + 1 : ℕ)) :
    Rep (2 * i) fun n j G => k n * ∑ φ : Fin (cl R) ↪ Fin (2 * n + 1),
      ∏ e, Ymat G (pdens n j) (φ (qm R (e, 0))) (φ (qm R (e, 1))) := by
  have hterm : ∀ S : Finset (Fin i), Rep (2 * i) fun n j G =>
      (k n * (pdens n j)⁻¹ ^ S.card * (-1) ^ (univ \ S).card) * inj (HG R S) G := by
    intro S
    have hcl : cl R ≤ 2 * i := by
      have h := Fintype.card_le_of_surjective _ (qm_surj R)
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
      omega
    refine rep_inj _ hcl (HG R S) _ ?_
    obtain ⟨C, hC0, hC⟩ := hk
    refine ⟨C, ?_⟩
    filter_upwards [hC, ev_one_le_bsize] with n hn hb1 j h1 h2
    set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
    set D : ℝ := ((2 * j : ℕ) : ℝ) with hD
    have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
    have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast (by have := hb1.trans h1; omega : 1 ≤ 2 * j)
    have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD1
    set χ := chiG (HG R univ) with hχ
    have hp : |(pdens n j)⁻¹| ≤ N / D := by
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hb1.trans h1
      unfold pdens
      rw [inv_div, abs_of_nonneg (by positivity), hN, hD, div_le_div_iff₀ hj0 (by positivity)]
      push_cast
      nlinarith
    have hSi : S.card ≤ i := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hb : |k n * (pdens n j)⁻¹ ^ S.card * (-1) ^ (univ \ S).card| ≤ |k n| * (N / D) ^ S.card := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp _) (abs_nonneg _)
    unfold Small
    rw [← hN, ← hD]
    have h3 : N ^ chiG (HG R S) ≤ N ^ (χ + (i - S.card)) := pow_le_pow_right₀ hN1 (HG_chi_le R S)
    have h4 : D ^ (HG R S).edgeFinset.card ≤ D ^ S.card := pow_le_pow_right₀ hD1 (HG_edges_le R S)
    refine (mul_le_mul (mul_le_mul hb h3 (by positivity) (by positivity)) h4 (by positivity)
      (by positivity)).trans ?_
    have e : |k n| * (N / D) ^ S.card * N ^ (χ + (i - S.card)) * D ^ S.card = |k n| * N ^ (i + χ) := by
      have e1 : (N / D) ^ S.card * D ^ S.card = N ^ S.card := by
        rw [← mul_pow, div_mul_cancel₀ _ hD0.ne']
      have e2 : N ^ S.card * N ^ (χ + (i - S.card)) = N ^ (i + χ) := by
        rw [← pow_add]; congr 1; omega
      rw [← e2, ← e1]; ring
    rw [e]
    exact hn
  refine (Rep.sum (univ : Finset (Fin i)).powerset fun S _ => hterm S).congr
    (Eventually.of_forall fun n j _ _ G _ => ?_)
  set p := pdens n j with hp
  have hprod : ∀ φ : Fin (cl R) ↪ Fin (2 * n + 1),
      ∏ e, Ymat G p (φ (qm R (e, 0))) (φ (qm R (e, 1)))
        = ∑ S ∈ (univ : Finset (Fin i)).powerset, p⁻¹ ^ S.card * (-1) ^ (univ \ S).card *
          (if (HG R S).map φ ≤ G then 1 else 0) := by
    intro φ
    have h1 : ∀ e : Fin i, Ymat G p (φ (qm R (e, 0))) (φ (qm R (e, 1)))
        = p⁻¹ * (if G.Adj (φ (qm R (e, 0))) (φ (qm R (e, 1))) then 1 else 0) + (-1) := by
      intro e
      unfold Ymat
      rw [if_neg (fun h => hR e (φ.injective h))]
      split_ifs <;> ring
    rw [prod_congr rfl fun e _ => h1 e, prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const, prod_const, prod_boole]
    have h2 : (∀ e ∈ S, G.Adj (φ (qm R (e, 0))) (φ (qm R (e, 1)))) ↔ (HG R S).map φ ≤ G := by
      constructor
      · intro h x y hxy
        rw [SimpleGraph.map_adj] at hxy
        obtain ⟨u, w, huw, rfl, rfl⟩ := hxy
        unfold OneFactorizations.Cumulants.HG at huw
        rw [SimpleGraph.fromEdgeSet_adj, mem_coe, mem_image] at huw
        obtain ⟨⟨e, he, heq⟩, -⟩ := huw
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h e he
        · exact (h e he).symm
      · intro h e he
        refine h ?_
        rw [SimpleGraph.map_adj]
        refine ⟨_, _, ?_, rfl, rfl⟩
        unfold OneFactorizations.Cumulants.HG
        rw [SimpleGraph.fromEdgeSet_adj, mem_coe, mem_image]
        exact ⟨⟨e, he, rfl⟩, hR e⟩
    simp only [h2]
    ring
  simp only [hprod]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  unfold OneFactorizations.Sequential.inj
  rw [← sum_boole, mul_sum, mul_sum]
  refine sum_congr rfl fun φ _ => ?_
  ring

/-- The Taylor coefficient of order `i` of `log W_G` at `0` is a fixed
combination, over the kernels `R` of its `i` edges, of injective sums of products of `Y_e`, with scalars which do
not depend on `G` or `j` and are `O(N^(1 - i - χ))`. -/
def TaylorForm : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∃ k : Setoid (Fin i × Fin 2) → ℕ → ℝ,
    (∀ R : Setoid (Fin i × Fin 2), (∀ e, qm R (e, 0) ≠ qm R (e, 1)) → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |k R n| * ((2 * n + 1 : ℕ) : ℝ) ^ (i + chiG (HG R univ)) ≤ C * (2 * n + 1 : ℕ)) ∧
    ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs (2 * n + 1) (2 * j),
      iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial =
        ∑ R : Setoid (Fin i × Fin 2), if (∀ e, qm R (e, 0) ≠ qm R (e, 1)) then
          k R n * ∑ φ : Fin (cl R) ↪ Fin (2 * n + 1),
            ∏ e, Ymat G (pdens n j) (φ (qm R (e, 0))) (φ (qm R (e, 1)))
        else 0

theorem templates_of_coeffs (h : TaylorForm) : Templates := by
  intro L
  have hrep : Rep (2 * L) fun n j G => Ptaylor L n j G := by
    unfold Ptaylor
    refine Rep.sum _ fun i hi => ?_
    rw [mem_Icc] at hi
    obtain ⟨k, hk, heq⟩ := h i hi.1
    have h1 : Rep (2 * i) fun n j G => ∑ R : Setoid (Fin i × Fin 2),
        if (∀ e, qm R (e, 0) ≠ qm R (e, 1)) then
          k R n * ∑ φ : Fin (cl R) ↪ Fin (2 * n + 1),
            ∏ e, Ymat G (pdens n j) (φ (qm R (e, 0))) (φ (qm R (e, 1)))
        else 0 := by
      refine Rep.sum _ fun R _ => ?_
      by_cases hR : ∀ e, qm R (e, 0) ≠ qm R (e, 1)
      · simp only [if_pos hR]
        exact rep_Ysum R hR (k R) (hk R hR)
      · simp only [if_neg hR]
        exact rep_const _ fun _ _ => 0
    exact (h1.congr heq).mono (by omega)
  obtain ⟨C, hC⟩ := hrep
  set E := Fintype.equivFin (Idx (2 * L)) with hE
  refine ⟨Fintype.card (Idx (2 * L)), fun m => (E.symm m).1.1.val, fun m => (E.symm m).1.2,
    fun m => cyc_of_not_isAcyclic (E.symm m).2, fun m => card_edges_add_chiG _ (E.symm m).2, C, ?_⟩
  filter_upwards [hC] with n hn j h1 h2
  obtain ⟨κ, c, hc, e⟩ := hn j h1 h2
  refine ⟨κ, fun m => c (E.symm m), fun m => hc (E.symm m), fun G hG => ?_⟩
  rw [e G hG, ← E.symm.sum_comp]

end

end TwoFactorizations
