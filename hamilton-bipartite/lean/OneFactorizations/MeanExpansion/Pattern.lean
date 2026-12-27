module

public import OneFactorizations.Cumulants.Dense
public import OneFactorizations.Inclusion.Expansion

@[expose] public section

/-!
# Moments of a labelled edge pattern on distinct vertices
-/

namespace OneFactorizations.MeanExpansion

open Finset Filter OneFactorizations
open scoped Classical Topology

noncomputable section

variable {v : ℕ} {ι : Type*} [Fintype ι]

/-- The simple graph underlying the labelled edges `(s e, t e)`. -/
def pg (s t : ι → Fin v) : SimpleGraph (Fin v) :=
  SimpleGraph.fromEdgeSet ((univ.image fun e => s(s e, t e) : Finset _) : Set _)

/-- The multiplicity of an edge. -/
def mult (s t : ι → Fin v) (z : Sym2 (Fin v)) : ℕ := (univ.filter fun e => s(s e, t e) = z).card

/-- The number of simple edges. -/
def simp1 (s t : ι → Fin v) : ℕ := ((pg s t).edgeFinset.filter fun z => mult s t z = 1).card

/-- The sum of the pattern over all injective maps. -/
def pat (s t : ι → Fin v) {N : ℕ} (y : Fin N → Fin N → ℝ) : ℝ :=
  ∑ x : Fin v → Fin N, if Function.Injective x then ∏ e, y (x (s e)) (x (t e)) else 0

lemma pg_edgeFinset (s t : ι → Fin v) (h : ∀ e, s e ≠ t e) :
    (pg s t).edgeFinset = univ.image fun e => s(s e, t e) := by
  ext z
  have : z ∈ (pg s t).edgeFinset ↔ z ∈ (pg s t).edgeSet := SimpleGraph.mem_edgeFinset
  rw [this]
  unfold pg
  rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
  refine and_iff_left_of_imp fun hz => ?_
  obtain ⟨e, -, rfl⟩ := mem_image.1 hz
  simpa using h e

/-- Group the labels by edge. -/
lemma prod_labels (s t : ι → Fin v) (h : ∀ e, s e ≠ t e) (f : Sym2 (Fin v) → ℝ) :
    ∏ e, f s(s e, t e) = ∏ z ∈ (pg s t).edgeFinset, f z ^ mult s t z := by
  rw [pg_edgeFinset s t h, prod_comp f fun e => s(s e, t e)]
  rfl

/-- The graph with edge set `S`. -/
def hg (S : Finset (Sym2 (Fin v))) : SimpleGraph (Fin v) :=
  SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin v)))

/-- `α(S) = ∑_x choose(deg_S x, 2)` as a sum over pairs of edges. -/
lemma alpha_eq {E S : Finset (Sym2 (Fin v))} (hS : S ⊆ E) (x : Fin v) :
    ((S.filter fun z => x ∈ z).card.choose 2 : ℝ)
      = ∑ P ∈ (E.filter fun z => x ∈ z).powersetCard 2, if P ⊆ S then (1 : ℝ) else 0 := by
  rw [sum_boole, ← card_powersetCard]
  congr 2
  ext P
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.trans (filter_subset_filter _ hS), h2⟩, h1.trans (filter_subset _ _)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun z hz => mem_filter.2 ⟨h3 hz, (mem_filter.1 (h1 hz)).2⟩, h2⟩

lemma sum_prod_sup {β : Type*} [DecidableEq β] (E P : Finset β) (hP : P ⊆ E) (w c : β → ℝ) :
    ∑ S ∈ E.powerset, (if P ⊆ S then (∏ z ∈ S, w z) * ∏ z ∈ E \ S, c z else 0)
      = (∏ z ∈ P, w z) * ∏ z ∈ E \ P, (w z + c z) := by
  rw [prod_add, mul_sum, ← sum_filter]
  refine sum_bij' (fun S _ => S \ P) (fun T _ => T ∪ P) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_filter, mem_powerset] at hS
    exact mem_powerset.2 (sdiff_subset_sdiff hS.1 subset_rfl)
  · intro T hT
    rw [mem_powerset] at hT
    rw [mem_filter, mem_powerset]
    exact ⟨union_subset (hT.trans sdiff_subset) hP, subset_union_right⟩
  · intro S hS
    exact sdiff_union_of_subset (mem_filter.1 hS).2
  · intro T hT
    rw [mem_powerset] at hT
    exact union_sdiff_cancel_right (disjoint_of_subset_left hT sdiff_disjoint)
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    rw [mem_powerset] at h1
    have e : (E \ P) \ (S \ P) = E \ S := by
      ext z
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, fun h => c ⟨h, b⟩⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, fun h => b (h2 h)⟩, fun h => b h.1⟩
    rw [e, ← mul_assoc, mul_comm (∏ z ∈ P, w z), prod_sdiff h2]

set_option maxHeartbeats 2000000 in
/-- The moment of a pattern on fixed distinct vertices. -/
lemma moment_bound (s t : ι → Fin v) (h : ∀ e, s e ≠ t e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, n ≤ j → j ≤ dg n → ∀ φ : Fin v ↪ Fin (2 * n),
      let m := Emu (2 * n) j fun G => ∏ e, Ymat G (pdens n j) (φ (s e)) (φ (t e))
      |m| ≤ C ∧ (1 ≤ simp1 s t → |m| ≤ C / (2 * n : ℕ)) ∧
        (3 ≤ simp1 s t → |m| ≤ C * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨E, hE⟩ : ∃ E, E = (pg s t).edgeFinset := ⟨_, rfl⟩
  choose C hC using fun S : Finset (Sym2 (Fin v)) =>
    Inclusion.inclusionExpansion v (hg S)
  obtain ⟨K, hK⟩ : ∃ z : ℝ, z = ∑ S ∈ E.powerset, |C S| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; exact sum_nonneg fun S _ => abs_nonneg _
  obtain ⟨A, hA⟩ : ∃ z : ℝ, z = ∑ x : Fin v, (((E.filter fun z => x ∈ z).powersetCard 2).card : ℝ) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]; exact sum_nonneg fun x _ => Nat.cast_nonneg _
  obtain ⟨W, hW⟩ : ∃ z : ℝ, z = (2 : ℝ) ^ E.card := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨c1, hc1⟩ : ∃ z : ℝ, z = W * (2 ^ E.card * (2 * A + 5 * K)) := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  obtain ⟨c0, hc0⟩ : ∃ z : ℝ, z = W * 2 ^ E.card + c1 := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by rw [hc0]; positivity
  refine ⟨c0 + c1 + W * 2 ^ E.card * (5 * K), by positivity, ?_⟩
  have hall := (eventually_all_finset E.powerset).2 fun S _ => hC S
  filter_upwards [hall, Cumulants.ev_bsize] with n hn hb j hj hjd φ
  intro m
  have hn1 := hb.2
  obtain ⟨N, hN⟩ : ∃ z : ℝ, z = ((2 * n : ℕ) : ℝ) := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hN0 : (0 : ℝ) < N := by linarith
  have hj1 : 1 ≤ j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjd' : (j : ℝ) ≤ dg n := by exact_mod_cast hjd
  have hd0 : (0 : ℝ) < dg n := by linarith
  have hbj : bsize n ≤ j := by
    refine le_trans ?_ hj
    have h1 : bsize n < n + 1 := by
      unfold bsize
      refine (Nat.floor_lt (Real.rpow_nonneg (by positivity) _)).2 ?_
      rw [← hN]
      have h3 : N ^ ((1 : ℝ) / 200) ≤ N ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      refine h3.trans_lt ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by positivity)]
      have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have h5 : N = 2 * (n : ℝ) := by rw [hN]; push_cast; ring
      push_cast
      nlinarith
    omega
  obtain ⟨p, hp⟩ : ∃ p, p = pdens n j := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact div_pos hj0 hd0
  have hp1 : p ≤ 1 := by rw [hp]; unfold pdens; rw [div_le_one hd0]; exact hjd'
  have hp2 : 1 / 2 ≤ p := by
    rw [hp]; unfold pdens
    rw [div_le_div_iff₀ two_pos hd0, one_mul]
    exact_mod_cast (by unfold dg; omega : dg n ≤ j * 2)
  obtain ⟨a, ha⟩ : ∃ z : ℝ, z = p⁻¹ - 1 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    have : 1 ≤ p⁻¹ := (one_le_inv₀ hp0).2 hp1
    linarith
  have ha1 : a ≤ 1 := by
    have : p⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp0 two_pos, ← one_div]; exact hp2
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = mult s t := ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ z : Sym2 (Fin v) → ℝ, z = fun z => (-1) ^ k z := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ z : Sym2 (Fin v) → ℝ, z = fun z => (a ^ k z - (-1) ^ k z) * p := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ z : Sym2 (Fin v) → ℝ, z = fun z => a ^ k z - (-1) ^ k z := ⟨_, rfl⟩
  have hcv1 : ∀ z, |cv z| ≤ 2 := by intro z; simp [hcv]
  have hw2 : ∀ z, |w z| ≤ 2 := by
    intro z
    simp only [hw]
    rw [abs_mul, abs_of_pos hp0]
    refine (mul_le_of_le_one_right (abs_nonneg _) hp1).trans ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg ha0]
    have := pow_le_one₀ (n := k z) ha0 ha1
    linarith
  have hsimple : ∀ z, k z = 1 → w z + cv z = 0 := by
    intro z hz
    simp only [hw, hcv, hz, pow_one, ha]
    field_simp
    ring
  -- the expansion
  obtain ⟨A_, hA_⟩ : ∃ z : SimpleGraph (Fin (2 * n)) → Sym2 (Fin v) → ℝ, z = fun G z => if z.map φ ∈ G.edgeSet then 1 else 0 := ⟨_, rfl⟩
  have hdiag : ∀ z ∈ E, ¬z.IsDiag := by
    intro z hz
    rw [hE, SimpleGraph.mem_edgeFinset] at hz
    exact (pg s t).not_isDiag_of_mem_edgeSet hz
  have hHE : ∀ S ⊆ E, (hg S).edgeFinset = S := by
    intro S hS
    ext z
    rw [SimpleGraph.mem_edgeFinset]
    simp only [hg, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
    exact and_iff_left_of_imp fun hz => by simpa using hdiag z (hS hz)
  have hpoint : ∀ G : SimpleGraph (Fin (2 * n)),
      ∏ e, Ymat G p (φ (s e)) (φ (t e))
        = ∑ S ∈ E.powerset, ((∏ z ∈ S, u z) * ∏ z ∈ E \ S, cv z) *
            (if (hg S).map φ ≤ G then 1 else 0) := by
    intro G
    have h1 : ∀ e, Ymat G p (φ (s e)) (φ (t e))
        = (fun z => (if z.map φ ∈ G.edgeSet then p⁻¹ else 0) - 1) s(s e, t e) := by
      intro e
      unfold Ymat
      rw [if_neg (fun hh => h e (φ.injective hh))]
      rfl
    rw [prod_congr rfl fun e _ => h1 e,
      prod_labels s t h fun z => (if z.map φ ∈ G.edgeSet then p⁻¹ else 0) - 1]
    have h2 : ∀ z ∈ E, ((if z.map φ ∈ G.edgeSet then p⁻¹ else 0) - 1) ^ k z
        = u z * A_ G z + cv z := by
      intro z _
      simp only [hA_, hu, hcv]
      split_ifs
      · rw [← ha]; ring
      · ring
    rw [← hE, ← hk, prod_congr rfl h2, prod_add]
    refine sum_congr rfl fun S hS => ?_
    rw [mem_powerset] at hS
    have h3 : ∏ z ∈ S, A_ G z = if (hg S).map φ ≤ G then 1 else 0 := by
      have h4 : (hg S).map φ ≤ G ↔ ∀ z ∈ S, z.map φ ∈ G.edgeSet := by
        constructor
        · intro hle z hz
          induction z using Sym2.ind with
          | _ x y =>
            have hxy : x ≠ y := by simpa using hdiag _ (hS hz)
            refine hle ?_
            rw [SimpleGraph.map_adj]
            exact ⟨x, y, ⟨hz, hxy⟩, rfl, rfl⟩
        · intro hz x y hxy
          rw [SimpleGraph.map_adj] at hxy
          obtain ⟨x', y', h', rfl, rfl⟩ := hxy
          exact hz _ h'.1
      simp only [hA_]
      by_cases hh : (hg S).map φ ≤ G
      · rw [ite_eq_left hh]
        exact prod_eq_one fun z hz => ite_eq_left (h4.1 hh z hz)
      · rw [ite_eq_right hh]
        obtain ⟨z, hz, hz'⟩ : ∃ z ∈ S, z.map φ ∉ G.edgeSet := by
          by_contra hcon
          push Not at hcon
          exact hh (h4.2 hcon)
        exact prod_eq_zero hz (ite_eq_right hz')
    rw [prod_mul_distrib, h3]
    ring
  obtain ⟨P, hP⟩ : ∃ z : Finset (Sym2 (Fin v)) → ℝ, z = fun S => Emu (2 * n) j (fun G => if (hg S).map φ ≤ G then 1 else 0) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ z : Finset (Sym2 (Fin v)) → ℝ, z = fun S => P S / p ^ S.card := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ z : Finset (Sym2 (Fin v)) → ℝ, z = fun S => (∏ z ∈ S, w z) * ∏ z ∈ E \ S, cv z := ⟨_, rfl⟩
  have hm : m = ∑ S ∈ E.powerset, F S * r S := by
    have h1 : m = ∑ S ∈ E.powerset, ((∏ z ∈ S, u z) * ∏ z ∈ E \ S, cv z) * P S := by
      show Emu (2 * n) j _ = _
      rw [← hp]
      simp only [hP]
      unfold Emu
      rw [sum_congr rfl fun G _ => hpoint G, sum_comm, sum_div]
      refine sum_congr rfl fun S _ => ?_
      rw [← mul_sum, mul_div_assoc]
    rw [h1]
    refine sum_congr rfl fun S _ => ?_
    have e : ∏ z ∈ S, w z = (∏ z ∈ S, u z) * p ^ S.card := by
      simp only [hw, hu]
      rw [prod_mul_distrib, prod_const]
    simp only [hF, hr, e]
    field_simp
  obtain ⟨ε, hε⟩ : ∃ z : ℝ, z = 1 / j - 1 / dg n := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hε]; exact sub_nonneg.2 (one_div_le_one_div_of_le hj0 hjd')
  have hjN : N ≤ 2 * (j : ℝ) := by
    rw [hN]; exact_mod_cast (by omega : 2 * n ≤ 2 * j)
  have hε2 : ε ≤ 2 / N := by
    have h1 : 1 / (j : ℝ) ≤ 2 / N := by
      rw [div_le_div_iff₀ hj0 hN0]; linarith
    have h2 : (0 : ℝ) ≤ 1 / dg n := by positivity
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ z : ℝ, z = N ^ (-(3 / 2 : ℝ)) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]; exact Real.rpow_nonneg hN0.le _
  have hρN : ρ ≤ 1 / N := by
    rw [hρ]
    have h1 : N ^ (-(3 / 2 : ℝ)) ≤ N ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rwa [Real.rpow_neg_one, ← one_div] at h1
  have hj2 : ((j : ℝ) ^ 2)⁻¹ ≤ 4 * ρ := by
    rw [hρ]
    have h1 : ((j : ℝ) ^ 2)⁻¹ ≤ 4 * (N ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ hN0.le hjN 2
      linarith
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have e : (N ^ 2)⁻¹ = N ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hN0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  obtain ⟨α, hα⟩ : ∃ z : Finset (Sym2 (Fin v)) → ℝ, z = fun S => ∑ x, (((hg S).degree x).choose 2 : ℝ) := ⟨_, rfl⟩
  have hα1 : ∀ S ⊆ E, α S = ∑ x : Fin v, ∑ Q ∈ (E.filter fun z => x ∈ z).powersetCard 2,
      if Q ⊆ S then (1 : ℝ) else 0 := by
    intro S hS
    simp only [hα]
    refine sum_congr rfl fun x _ => ?_
    rw [← alpha_eq hS x]
    congr 2
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    refine congrArg card ?_
    ext z
    rw [SimpleGraph.mem_incidenceFinset, mem_filter]
    have : z ∈ S ↔ z ∈ (hg S).edgeSet := by
      rw [← SimpleGraph.mem_edgeFinset, hHE S hS]
    rw [this]
    rfl
  have hαA : ∀ S ⊆ E, 0 ≤ α S ∧ α S ≤ A := by
    intro S hS
    refine ⟨by simp only [hα]; exact sum_nonneg fun x _ => Nat.cast_nonneg _, ?_⟩
    rw [hα1 S hS, hA]
    refine sum_le_sum fun x _ => ?_
    rw [sum_boole]
    exact_mod_cast card_filter_le _ _
  have herr : ∀ S ∈ E.powerset, |r S - (1 - α S * ε)| ≤ 5 * K * ρ := by
    intro S hS
    have h1 := hn S hS j hbj hjd φ
    have hS' := mem_powerset.1 hS
    have h2 : ∀ [Fintype (hg S).edgeSet],
        (hg S).edgeFinset.card = S.card := by
      intro _
      convert congrArg card (hHE S hS')
    have h4 : ∀ [∀ x, Fintype ((hg S).neighborSet x)],
        (∑ x, (((hg S).degree x).choose 2 : ℝ)) = α S := by
      intro _
      simp only [hα]
      convert rfl
    rw [h2, h4] at h1
    have h1' : |r S - (1 - α S * ε)| ≤ C S * (((j : ℝ) ^ 2)⁻¹ + ρ) := by
      simp only [hr, hP, hp, hε, hρ, hN]
      exact h1
    refine le_trans h1' ?_
    have h3 : C S ≤ K := by
      rw [hK]; exact (le_abs_self _).trans (single_le_sum (fun T _ => abs_nonneg (C T)) hS)
    have h5 : ((j : ℝ) ^ 2)⁻¹ + ρ ≤ 5 * ρ := by linarith
    refine (mul_le_mul h3 h5 (by positivity) hK0).trans_eq (by ring)
  have hFW : ∀ S ∈ E.powerset, |F S| ≤ W := by
    intro S hS
    have hS' := mem_powerset.1 hS
    simp only [hF]
    rw [abs_mul, abs_prod, abs_prod, hW]
    have h1 : ∏ z ∈ S, |w z| ≤ 2 ^ S.card := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun z _ => hw2 z
    have h2 : ∏ z ∈ E \ S, |cv z| ≤ 1 := by
      refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun z _ => by simp [hcv]
    refine (mul_le_mul h1 h2 (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one]
    exact pow_le_pow_right₀ one_le_two (card_le_card hS')
  have hsum : ∀ (g : Finset (Sym2 (Fin v)) → ℝ) (B : ℝ), 0 ≤ B → (∀ S ∈ E.powerset, |g S| ≤ B) →
      |∑ S ∈ E.powerset, F S * g S| ≤ W * (2 ^ E.card * B) := by
    intro g B hB hg
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ S ∈ E.powerset, |F S * g S| ≤ W * B := by
      intro S hS
      rw [abs_mul]
      exact mul_le_mul (hFW S hS) (hg S hS) (abs_nonneg _) hW0
    refine (sum_le_card_nsmul _ _ _ h1).trans_eq ?_
    rw [card_powerset, nsmul_eq_mul]
    push_cast; ring
  have hr1 : ∀ S ∈ E.powerset, |r S - 1| ≤ (2 * A + 5 * K) / N := by
    intro S hS
    have h1 := herr S hS
    obtain ⟨h2, h3⟩ := hαA S (mem_powerset.1 hS)
    have h4 : |α S * ε| ≤ A * (2 / N) := by
      rw [abs_of_nonneg (mul_nonneg h2 hε0)]
      exact mul_le_mul h3 hε2 hε0 hA0
    have e : r S - 1 = (r S - (1 - α S * ε)) - α S * ε := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add h1 h4).trans ?_)
    have h5 := mul_le_mul_of_nonneg_left hρN (show 0 ≤ 5 * K by positivity)
    have e2 : (2 * A + 5 * K) / N = 5 * K * (1 / N) + A * (2 / N) := by ring
    rw [e2]; linarith
  have hsplit : m = (∑ S ∈ E.powerset, F S) + ∑ S ∈ E.powerset, F S * (r S - 1) := by
    rw [hm, ← sum_add_distrib]
    exact sum_congr rfl fun S _ => by ring
  have htot : ∑ S ∈ E.powerset, F S = ∏ z ∈ E, (w z + cv z) := by
    simp only [hF]; exact (prod_add _ _ _).symm
  have hvanish : ∀ Q : Finset (Sym2 (Fin v)), Q.card < simp1 s t →
      ∏ z ∈ E \ Q, (w z + cv z) = 0 := by
    intro Q hQ
    have : ¬ (E.filter fun z => k z = 1) ⊆ Q := fun hsub =>
      absurd (card_le_card hsub) (not_le.2 (by simpa only [simp1, ← hk, ← hE] using hQ))
    obtain ⟨z, hz, hzQ⟩ := not_subset.1 this
    rw [mem_filter] at hz
    exact prod_eq_zero (Finset.mem_sdiff.2 ⟨hz.1, hzQ⟩) (hsimple z hz.2)
  have h1m : 1 ≤ simp1 s t → |m| ≤ c1 / N := by
    intro hs
    have h0 : ∑ S ∈ E.powerset, F S = 0 := by
      rw [htot]
      simpa using hvanish ∅ (by rw [card_empty]; omega)
    rw [hsplit, h0, zero_add]
    refine (hsum _ _ (by positivity) hr1).trans_eq ?_
    rw [hc1]; ring
  refine ⟨?_, fun hs => ?_, fun hs => ?_⟩
  · have hb0 : |∑ S ∈ E.powerset, F S| ≤ W * 2 ^ E.card := by
      have := hsum (fun _ => 1) 1 zero_le_one (by simp)
      simpa using this
    have hb1 : |∑ S ∈ E.powerset, F S * (r S - 1)| ≤ c1 := by
      refine (hsum _ _ (by positivity) hr1).trans ?_
      have h2 : (2 * A + 5 * K) / N ≤ 2 * A + 5 * K := div_le_self (by positivity) hN1
      rw [hc1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hW0
    rw [hsplit]
    refine (abs_add_le _ _).trans ((add_le_add hb0 hb1).trans ?_)
    have : 0 ≤ W * 2 ^ E.card * (5 * K) := by positivity
    linarith
  · rw [← hN]
    refine (h1m hs).trans (div_le_div_of_nonneg_right ?_ hN0.le)
    have : 0 ≤ W * 2 ^ E.card * (5 * K) := by positivity
    linarith
  · have h0 : ∑ S ∈ E.powerset, F S = 0 := by
      rw [htot]
      simpa using hvanish ∅ (by simp; omega)
    have hα0 : ∑ S ∈ E.powerset, F S * α S = 0 := by
      have e1 : ∀ S ∈ E.powerset, F S * α S = ∑ x : Fin v,
          ∑ Q ∈ (E.filter fun z => x ∈ z).powersetCard 2, if Q ⊆ S then F S else 0 := by
        intro S hS
        rw [hα1 S (mem_powerset.1 hS), mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun Q _ => by rw [mul_ite, mul_one, mul_zero]
      rw [sum_congr rfl e1, sum_comm]
      refine sum_eq_zero fun x _ => ?_
      rw [sum_comm]
      refine sum_eq_zero fun Q hQ => ?_
      obtain ⟨hQ1, hQ2⟩ := mem_powersetCard.1 hQ
      simp only [hF]
      rw [sum_prod_sup E Q (hQ1.trans (filter_subset _ _)) w cv, hvanish Q (by omega), mul_zero]
    have e : m = ∑ S ∈ E.powerset, F S * (r S - (1 - α S * ε)) := by
      have e1 : ∀ S ∈ E.powerset, F S * (r S - (1 - α S * ε))
          = F S * r S - F S + F S * α S * ε := fun S _ => by ring
      rw [sum_congr rfl e1, sum_add_distrib, sum_sub_distrib, ← sum_mul, h0, hα0, ← hm]
      ring
    rw [e]
    refine (hsum _ _ (by positivity) herr).trans ?_
    have e2 : W * (2 ^ E.card * (5 * K * ρ)) = (W * 2 ^ E.card * (5 * K)) * ρ := by ring
    rw [e2]
    rw [← hN, ← hρ]
    refine mul_le_mul_of_nonneg_right ?_ hρ0
    linarith

/-- The sum of the pattern over distinct vertices. -/
lemma pat_bound (s t : ι → Fin v) (h : ∀ e, s e ≠ t e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, n ≤ j → j ≤ dg n →
      let m := Emu (2 * n) j fun G => pat s t (Ymat G (pdens n j))
      |m| ≤ C * ((2 * n : ℕ) : ℝ) ^ v ∧
      (1 ≤ simp1 s t → |m| ≤ C * ((2 * n : ℕ) : ℝ) ^ v / (2 * n : ℕ)) ∧
      (3 ≤ simp1 s t →
        |m| ≤ C * ((2 * n : ℕ) : ℝ) ^ v * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := moment_bound s t h
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with n hn j hj hjd
  intro m
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  set f : (Fin v → Fin (2 * n)) → ℝ := fun x =>
    Emu (2 * n) j fun G => ∏ e, Ymat G (pdens n j) (x (s e)) (x (t e)) with hf
  have hm : m = ∑ x : Fin v → Fin (2 * n), if Function.Injective x then f x else 0 := by
    show Emu (2 * n) j _ = _
    simp only [hf]
    unfold Emu pat
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · simp
  have key : ∀ B : ℝ, 0 ≤ B → (∀ x, Function.Injective x → |f x| ≤ B) → |m| ≤ N ^ v * B := by
    intro B hB hfB
    rw [hm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ x : Fin v → Fin (2 * n), |if Function.Injective x then f x else 0| ≤ B := by
      intro x
      split_ifs with hx
      · exact hfB x hx
      · simpa using hB
    refine (sum_le_card_nsmul _ _ _ fun x _ => h1 x).trans_eq ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, hN]
    push_cast; ring
  refine ⟨?_, fun hs => ?_, fun hs => ?_⟩
  · refine (key C hC0 fun x hx => (hn j hj hjd ⟨x, hx⟩).1).trans_eq (by ring)
  · refine (key (C / N) (by positivity) fun x hx => (hn j hj hjd ⟨x, hx⟩).2.1 hs).trans_eq (by ring)
  · refine (key (C * N ^ (-(3 / 2 : ℝ))) (mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _))
      fun x hx => (hn j hj hjd ⟨x, hx⟩).2.2 hs).trans_eq (by ring)

end

end OneFactorizations.MeanExpansion
