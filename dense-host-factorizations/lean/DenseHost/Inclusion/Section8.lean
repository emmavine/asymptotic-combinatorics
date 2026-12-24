module

public import DenseHost.Inclusion.Sums
public import DenseHost.Inclusion.Tail
public import DenseHost.Steps

@[expose] public section

/-!
# Proposition 8.1: exponential concentration of the subgraph counts in a random factor

`section8_of_weak : Section7aWeak → Section8`. The only input is a lower bound `exp(-C N^(8/5))` for the probability that a
random subgraph of the host is a `j`-factor (`Section7aWeak`, a weak form of Lemma 7.3).
-/

namespace DenseHost

open Finset Matrix Filter OneFactorizations OneFactorizations.Sequential DenseHost.Switch DenseHost.Motifs
open scoped Classical Topology

noncomputable section

/-- A weak form of Lemma 7.3, sufficient for Section 8. -/
def Section7aWeak : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))),
    IsHost c₀ δ G g → ∀ j ≤ g,
      Real.exp (-C * ((2 * n : ℕ) : ℝ) ^ ((8 : ℝ) / 5)) ≤
        (factors G j).card * (((j : ℝ) / g) ^ (n * j) * (1 - (j : ℝ) / g) ^ (n * (g - j)))

namespace Motifs

variable {N n g j k L : ℕ}

/-! ## The complementary factor -/

lemma sum_hm {G : SimpleGraph (Fin N)} {f : Bool} (h : Ctx G g j k f) (Φ : SimpleGraph (Fin N) → ℝ) :
    ∑ H ∈ factors G j, Φ H = ∑ A ∈ factors G k, Φ (hm G f A) := by
  have hk := h.kj
  have hj := h.jlt
  cases f
  · simp only [Bool.false_eq_true, if_false] at hk
    subst hk; rfl
  · simp only [if_true] at hk
    have hinv : ∀ H : SimpleGraph (Fin N), H ≤ G → G \ (G \ H) = H := fun H hH => sdiff_sdiff_eq_self hH
    have hmem : ∀ a b, a + b = g → ∀ H ∈ factors G a, G \ H ∈ factors G b := by
      intro a b hab H hH
      refine mem_factors.2 ⟨isRegular_iff.1 ?_, sdiff_le⟩
      have := regular_sdiff h.regular hH
      rwa [show g - a = b by omega] at this
    refine (sum_bij' (fun A _ => G \ A) (fun H _ => G \ H) (fun A hA => hmem k j (by omega) A hA)
      (fun H hH => hmem j k (by omega) H hH) (fun A hA => hinv A (mem_factors.1 hA).2)
      (fun H hH => hinv H (mem_factors.1 hH).2) (fun A _ => rfl)).symm

/-! ## Inclusion and exclusion over the edges of a motif -/

lemma dS_eq_filter {v : ℕ} {J : Finset (Sym2 (Fin v))} (hJ : ∀ e ∈ J, ¬e.IsDiag) (a : Fin v) :
    dS J a = (J.filter fun e => a ∈ e).card := by
  unfold dS
  refine card_bij (fun b _ => s(a, b)) (fun b hb => mem_filter.2 ⟨(mem_filter.1 hb).2, Sym2.mem_mk_left _ _⟩)
    (fun b _ c _ h => ?_) (fun e he => ?_)
  · rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 h2
    exact ⟨b, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩

lemma sum_powerset_pow {α : Type*} (S : Finset α) (y : ℝ) : ∑ J ∈ S.powerset, y ^ J.card = (1 + y) ^ S.card := by
  have := Finset.prod_one_add (f := fun _ => y) S
  simp only [prod_const] at this
  exact this.symm

lemma sum_powerset_sup {α : Type*} [DecidableEq α] {S P : Finset α} (hP : P ⊆ S) (y : ℝ) :
    ∑ J ∈ S.powerset.filter (fun J => P ⊆ J), y ^ J.card = y ^ P.card * (1 + y) ^ (S.card - P.card) := by
  rw [← card_sdiff_of_subset hP, ← sum_powerset_pow (S \ P) y, mul_sum]
  refine sum_bij' (fun J _ => J \ P) (fun K _ => K ∪ P) (fun J hJ => ?_) (fun K hK => ?_) (fun J hJ => ?_)
    (fun K hK => ?_) (fun J hJ => ?_)
  · exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hJ).1) Subset.rfl)
  · exact mem_filter.2 ⟨mem_powerset.2 (union_subset ((mem_powerset.1 hK).trans sdiff_subset) hP), subset_union_right⟩
  · exact sdiff_union_of_subset (mem_filter.1 hJ).2
  · refine union_sdiff_cancel_right (disjoint_left.2 fun a ha => (mem_sdiff.1 (mem_powerset.1 hK ha)).2)
  · have h := (mem_filter.1 hJ).2
    rw [← pow_add, card_sdiff_of_subset h, Nat.add_sub_cancel' (card_le_card h)]

/-- `∑_{J ⊆ S} (-x)^|J| ι(J) = ι(S) x² (1-x)^(|S|-2)`. -/
lemma sum_iS {v : ℕ} {S : Finset (Sym2 (Fin v))} (hS : ∀ e ∈ S, ¬e.IsDiag) (x : ℝ) :
    ∑ J ∈ S.powerset, (-x) ^ J.card * iS J = iS S * (x ^ 2 * (1 - x) ^ (S.card - 2)) := by
  have h1 : ∀ J ∈ S.powerset, iS J = ∑ a : Fin v, ∑ P ∈ (S.filter fun e => a ∈ e).powersetCard 2,
      if P ⊆ J then (1 : ℝ) else 0 := by
    intro J hJ
    have hJS := mem_powerset.1 hJ
    unfold iS
    refine sum_congr rfl fun a _ => ?_
    rw [sum_boole, dS_eq_filter (fun e he => hS e (hJS he)), ← card_powersetCard]
    congr 2
    ext P
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨⟨h2.trans (filter_subset_filter _ hJS), h3⟩, h2.trans (filter_subset _ _)⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩
      exact ⟨fun e he => mem_filter.2 ⟨h4 he, (mem_filter.1 (h2 he)).2⟩, h3⟩
  rw [sum_congr rfl fun J hJ => by rw [h1 J hJ]]
  unfold iS
  rw [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have h2 : ∀ P ∈ (S.filter fun e => a ∈ e).powersetCard 2,
      ∑ J ∈ S.powerset, (-x) ^ J.card * (if P ⊆ J then (1 : ℝ) else 0) = x ^ 2 * (1 - x) ^ (S.card - 2) := by
    intro P hP
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 hP
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, sum_powerset_sup (h3.trans (filter_subset _ _)), h4, neg_sq, ← sub_eq_add_neg]
  rw [sum_congr rfl h2, sum_const, card_powersetCard, nsmul_eq_mul, dS_eq_filter hS]

/-- The main terms after inclusion and exclusion. -/
lemma main_terms {v : ℕ} {S : Finset (Sym2 (Fin v))} (hS : ∀ e ∈ S, ¬e.IsDiag) (h2 : 2 ≤ S.card) {g j k : ℝ}
    (hg : 0 < g) (hj : 0 < j) (hk : 0 < k) (hjk : j = g - k) :
    ∑ J ∈ S.powerset, (-(k / g)) ^ J.card * (1 - iS J * (1 / k - 1 / g)) =
      (j / g) ^ S.card * (1 - iS S * (1 / j - 1 / g)) := by
  set x := k / g with hx
  have e1 : ∑ J ∈ S.powerset, (-x) ^ J.card * (1 - iS J * (1 / k - 1 / g)) =
      ∑ J ∈ S.powerset, (-x) ^ J.card - (∑ J ∈ S.powerset, (-x) ^ J.card * iS J) * (1 / k - 1 / g) := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun J _ => by ring
  have e2 : j / g = 1 - x := by rw [hx, hjk]; field_simp
  rw [e1, sum_powerset_pow, sum_iS hS, ← sub_eq_add_neg, e2]
  have e3 : (1 - x) ^ S.card = (1 - x) ^ (S.card - 2) * (1 - x) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  have e4 : x ^ 2 * (1 / k - 1 / g) = (1 - x) ^ 2 * (1 / j - 1 / g) := by
    have hgk : g - k ≠ 0 := by rw [← hjk]; exact hj.ne'
    rw [hx, hjk]; field_simp; ring
  rw [e3]
  linear_combination (-(iS S * (1 - x) ^ (S.card - 2))) * e4

/-! ## From inclusion probabilities to subgraph counts -/

lemma im_subset_iff {v : ℕ} (F : SimpleGraph (Fin v)) (φ : Fin v ↪ Fin N) (H : SimpleGraph (Fin N)) :
    (∀ e ∈ im φ F.edgeFinset, e ∈ H.edgeSet) ↔ φ ∈ embs F H := by
  rw [mem_embs]
  constructor
  · intro h a b hab
    exact h s(φ a, φ b) (mem_im.2 (show s(a, b) ∈ F.edgeFinset by simpa using hab))
  · intro h e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    induction e' using Sym2.ind with
    | _ a b => exact h a b (SimpleGraph.mem_edgeFinset.1 he')

lemma adm_eq_embs {v : ℕ} (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) : adm G F.edgeFinset = embs F G := by
  ext φ
  rw [adm, mem_filter]
  simp only [mem_univ, true_and]
  exact im_subset_iff F φ G

lemma iota_eq {v : ℕ} (F : SimpleGraph (Fin v)) : iota F = iS F.edgeFinset := by
  unfold iota iS dS
  refine sum_congr rfl fun a _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 3
  ext b
  simp

/-- The terms of the expansion of `[φF ⊆ H]`. -/
def Tset {v : ℕ} (f : Bool) (S : Finset (Sym2 (Fin v))) : Finset (Finset (Sym2 (Fin v))) := if f then S.powerset else {S}

def sgn {v : ℕ} (f : Bool) (J : Finset (Sym2 (Fin v))) : ℝ := if f then (-1) ^ J.card else 1

lemma weight_expand {v : ℕ} {G : SimpleGraph (Fin N)} {f : Bool} (F : SimpleGraph (Fin v)) {φ : Fin v ↪ Fin N}
    (hφ : φ ∈ embs F G) (ρ : SimpleGraph (Fin N) → ℝ) :
    ∑ A ∈ factors G k, ρ A * (if φ ∈ embs F (hm G f A) then 1 else 0) =
      ∑ J ∈ Tset f F.edgeFinset, sgn f J * wIn G k ρ (im φ J) := by
  unfold Tset sgn wIn
  cases f
  · simp only [Bool.false_eq_true, if_false, sum_singleton, one_mul, hm, mul_ite, mul_one, mul_zero]
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    exact if_congr (im_subset_iff F φ A).symm rfl rfl
  · simp only [if_true]
    have key : ∀ A ∈ factors G k, ρ A * (if φ ∈ embs F (hm G true A) then (1 : ℝ) else 0) =
        ∑ J ∈ F.edgeFinset.powerset, (-1) ^ J.card * (if ∀ e ∈ im φ J, e ∈ A.edgeSet then ρ A else 0) := by
      intro A _
      set ind : Sym2 (Fin v) → ℝ := fun e => if Sym2.map φ e ∈ A.edgeSet then 1 else 0 with hind
      have h1 : (if φ ∈ embs F (hm G true A) then (1 : ℝ) else 0) = ∏ e ∈ F.edgeFinset, (1 + -ind e) := by
        split_ifs with h
        · refine (prod_eq_one fun e he => ?_).symm
          induction e using Sym2.ind with
          | _ a b =>
            have h2 := mem_embs.1 h a b (SimpleGraph.mem_edgeFinset.1 he)
            simp only [hm, if_true, SimpleGraph.sdiff_adj] at h2
            rw [hind]; dsimp only
            rw [Sym2.map_mk, if_neg (by rw [SimpleGraph.mem_edgeSet]; exact h2.2)]; ring
        · rw [mem_embs] at h
          push Not at h
          obtain ⟨a, b, hab, h2⟩ := h
          refine (prod_eq_zero (show s(a, b) ∈ F.edgeFinset by simpa using hab) ?_).symm
          have h3 : A.Adj (φ a) (φ b) := by
            by_contra h4
            exact h2 (by simp only [hm, if_true, SimpleGraph.sdiff_adj]; exact ⟨mem_embs.1 hφ a b hab, h4⟩)
          rw [hind]; dsimp only
          rw [Sym2.map_mk, if_pos (by rw [SimpleGraph.mem_edgeSet]; exact h3)]; ring
      rw [h1, Finset.prod_one_add, mul_sum]
      refine sum_congr rfl fun J _ => ?_
      rw [prod_neg]
      have h5 : ∏ e ∈ J, ind e = if ∀ e ∈ im φ J, e ∈ A.edgeSet then 1 else 0 := by
        split_ifs with h
        · refine prod_eq_one fun e he => ?_
          rw [hind]; exact if_pos (h _ (mem_image_of_mem _ he))
        · push Not at h
          obtain ⟨e, he, hne⟩ := h
          obtain ⟨e', he', rfl⟩ := mem_image.1 he
          refine prod_eq_zero he' ?_
          rw [hind]; exact if_neg hne
      rw [h5]
      split_ifs <;> ring
    rw [sum_congr rfl key, sum_comm]
    refine sum_congr rfl fun J _ => ?_
    rw [← mul_sum, sum_filter]

set_option maxHeartbeats 800000 in
/-- **The mean of a subgraph count** from the inclusion probabilities. -/
lemma mean_bound {v : ℕ} {F : SimpleGraph (Fin v)} {G : SimpleGraph (Fin N)} {f : Bool} (hctx : Ctx G g j k f)
    (hk : 0 < k) (hj : 0 < j) (hN : 0 < N) (h2 : 2 ≤ F.edgeFinset.card) (hv : v ≤ F.edgeFinset.card)
    (hL : F.edgeFinset.card ≤ L) {c1 : ℝ} (hc : 0 < c1) (hc1 : c1 ≤ 1) (hgN : c1 * N ≤ g) {ε : ℝ} (hε : 0 ≤ ε)
    (ρ : SimpleGraph (Fin N) → ℝ) (hW : 0 < wIn G k ρ ∅)
    (hr : ∀ J ∈ Tset f F.edgeFinset, J.Nonempty → (if f then ((k : ℝ) / g) ^ J.card else 1) *
      ∑ φ ∈ adm G J, |wIn G k ρ (im φ J) / (((k : ℝ) / g) ^ J.card * wIn G k ρ ∅) - (1 - iS J * (1 / k - 1 / g))| ≤
        ε * (N : ℝ) ^ v) :
    |∑ A ∈ factors G k, ρ A * (Tm F j (hm G f A) - tref F G g j)| ≤ 4 ^ L * (c1⁻¹) ^ L * ε * wIn G k ρ ∅ := by
  set S := F.edgeFinset with hSdef
  set e := S.card with he
  set x : ℝ := (k : ℝ) / g with hx
  set γ : ℝ := 1 / k - 1 / g with hγ
  set W := wIn G k ρ ∅ with hWdef
  have h2k := hctx.le
  have hg : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 < x := by positivity
  have hSd : ∀ d ∈ S, ¬d.IsDiag := fun d hd => F.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 hd)
  set p : Finset (Sym2 (Fin v)) → (Fin v ↪ Fin N) → ℝ := fun J φ => wIn G k ρ (im φ J) / (x ^ J.card * W) with hp
  set r : Finset (Sym2 (Fin v)) → (Fin v ↪ Fin N) → ℝ := fun J φ => p J φ - (1 - iS J * γ) with hr'
  have hmain : ∑ J ∈ Tset f S, sgn f J * x ^ J.card * (1 - iS J * γ) = ((j : ℝ) / g) ^ e * (1 - iS S * (1 / j - 1 / g)) := by
    have hkj := hctx.kj
    have hjlt := hctx.jlt
    unfold Tset sgn
    cases f
    · simp only [Bool.false_eq_true, if_false] at hkj
      simp only [Bool.false_eq_true, if_false, sum_singleton, one_mul]
      rw [hx, hγ, hkj]
    · simp only [if_true] at hkj
      simp only [if_true]
      have hjk : (j : ℝ) = g - k := by
        have : j + k = g := by omega
        rw [← this]; push_cast; ring
      have h := main_terms hSd (by omega : 2 ≤ S.card) hgr hjr hkr hjk
      rw [← hx, ← hγ] at h
      rw [← h]
      refine sum_congr rfl fun J _ => ?_
      rw [← mul_pow, neg_one_mul]
  -- the sum as a sum over the placements
  have hsum : ∑ A ∈ factors G k, ρ A * inj F (hm G f A) =
      ∑ φ ∈ embs F G, W * ∑ J ∈ Tset f S, sgn f J * x ^ J.card * p J φ := by
    have h1 : ∀ A ∈ factors G k, inj F (hm G f A) = ∑ φ ∈ embs F G, if φ ∈ embs F (hm G f A) then (1 : ℝ) else 0 := by
      intro A hA
      have hle : hm G f A ≤ G := by
        cases f
        · exact (mem_factors.1 hA).2
        · exact sdiff_le
      rw [inj_eq, sum_boole]
      congr 2
      ext φ
      rw [mem_filter]
      exact ⟨fun h => ⟨mem_embs.2 fun a b hab => hle (mem_embs.1 h a b hab), h⟩, fun h => h.2⟩
    rw [sum_congr rfl fun A hA => by rw [h1 A hA, mul_sum], sum_comm]
    refine sum_congr rfl fun φ hφ => ?_
    rw [weight_expand F hφ, mul_sum]
    refine sum_congr rfl fun J _ => ?_
    have : x ^ J.card * W ≠ 0 := (mul_pos (pow_pos hx0 _) hW).ne'
    rw [hp]; dsimp only
    field_simp
  have hW' : ∑ A ∈ factors G k, ρ A = W := by
    rw [hWdef]; unfold wIn
    rw [filter_true_of_mem]
    intro A _ d hd
    simp at hd
  have htot : ∑ A ∈ factors G k, ρ A * (Tm F j (hm G f A) - tref F G g j) =
      W / (j : ℝ) ^ e * ∑ φ ∈ embs F G, ∑ J ∈ Tset f S, sgn f J * x ^ J.card * r J φ := by
    have h1 : ∑ A ∈ factors G k, ρ A * (Tm F j (hm G f A) - tref F G g j) =
        (∑ A ∈ factors G k, ρ A * inj F (hm G f A)) / (j : ℝ) ^ e - W * tref F G g j := by
      rw [← hW', sum_div, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun A _ => ?_
      unfold Tm
      rw [← hSdef, ← he]; ring
    have h2' : ∀ φ : Fin v ↪ Fin N, ∑ J ∈ Tset f S, sgn f J * x ^ J.card * p J φ =
        ((j : ℝ) / g) ^ e * (1 - iS S * (1 / j - 1 / g)) + ∑ J ∈ Tset f S, sgn f J * x ^ J.card * r J φ := by
      intro φ
      rw [← hmain, ← sum_add_distrib]
      refine sum_congr rfl fun J _ => ?_
      rw [hr']; ring
    rw [h1, hsum, ← mul_sum, sum_congr rfl fun φ _ => h2' φ, sum_add_distrib, sum_const, nsmul_eq_mul]
    unfold tref
    rw [inj_eq, iota_eq, ← hSdef, ← he, div_pow]
    field_simp
    ring
  -- the bound
  have hterm : ∀ J ∈ Tset f S, ∑ φ ∈ embs F G, |sgn f J * x ^ J.card * r J φ| ≤
      (if f then 1 else x ^ e) * (ε * (N : ℝ) ^ v) := by
    intro J hJ
    have hJS : J ⊆ S := by
      unfold Tset at hJ
      split_ifs at hJ
      · exact mem_powerset.1 hJ
      · rw [mem_singleton.1 hJ]
    have hRHS : 0 ≤ (if f then 1 else x ^ e) * (ε * (N : ℝ) ^ v) := by
      refine mul_nonneg ?_ (by positivity)
      split_ifs <;> positivity
    rcases J.eq_empty_or_nonempty with h0 | hne
    · have : ∀ φ : Fin v ↪ Fin N, r J φ = 0 := by
        intro φ
        have e1 : im φ J = ∅ := by rw [h0]; rfl
        have e2 : iS J = 0 := by rw [h0]; simp [iS, dS]
        rw [hr', hp]; dsimp only
        rw [e1, e2, h0, card_empty, pow_zero, one_mul, ← hWdef, div_self hW.ne']; ring
      simp only [this, mul_zero, abs_zero, sum_const_zero]
      exact hRHS
    have h1 := hr J hJ hne
    have hsub : embs F G ⊆ adm G J := by
      intro φ hφ
      rw [← adm_eq_embs] at hφ
      refine mem_filter.2 ⟨mem_univ _, fun d hd => (mem_filter.1 hφ).2 d (image_subset_image hJS hd)⟩
    have h3 : ∑ φ ∈ embs F G, |sgn f J * x ^ J.card * r J φ| ≤ x ^ J.card * ∑ φ ∈ adm G J, |r J φ| := by
      have h4 : ∀ φ, |sgn f J * x ^ J.card * r J φ| = x ^ J.card * |r J φ| := by
        intro φ
        have : |sgn f J| = 1 := by unfold sgn; split_ifs <;> simp
        rw [abs_mul, abs_mul, this, one_mul, abs_of_nonneg (pow_nonneg hx0.le _)]
      simp only [h4, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _)
        (pow_nonneg hx0.le _)
    refine h3.trans ?_
    unfold Tset at hJ
    split_ifs at h1 hJ ⊢ with hf
    · rw [one_mul]; exact h1
    · rw [mem_singleton.1 hJ] at h1 ⊢
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hx0.le _)
  have hcardT : ((Tset f S).card : ℝ) ≤ 2 ^ L := by
    have : (Tset f S).card ≤ 2 ^ L := by
      unfold Tset
      split_ifs
      · rw [card_powerset]; exact Nat.pow_le_pow_right two_pos hL
      · rw [card_singleton]; exact Nat.one_le_two_pow
    exact_mod_cast this
  have hNg : (N : ℝ) ^ v / (g : ℝ) ^ e ≤ (c1⁻¹) ^ L := by
    have h1 : (N : ℝ) ^ v ≤ (N : ℝ) ^ e := pow_le_pow_right₀ (by exact_mod_cast hN) hv
    have h3 : (N : ℝ) / g ≤ c1⁻¹ := by
      rw [div_le_iff₀ hgr, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact hgN
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    rw [← div_pow]
    exact (pow_le_pow_left₀ (by positivity) h3 _).trans (pow_le_pow_right₀ (one_le_inv₀ hc |>.2 hc1) hL)
  have hfac : (if f then 1 else x ^ e) / (j : ℝ) ^ e ≤ 2 ^ L / (g : ℝ) ^ e := by
    have hkj := hctx.kj
    have hjlt := hctx.jlt
    have h1 : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ one_le_two
    split_ifs with hf
    · rw [if_pos hf] at hkj
      have h3 : (g : ℝ) ≤ 2 * j := by exact_mod_cast (show g ≤ 2 * j by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      refine (pow_le_pow_left₀ hgr.le h3 _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hL) (by positivity)
    · rw [if_neg hf] at hkj
      have : x ^ e / (j : ℝ) ^ e = 1 / (g : ℝ) ^ e := by
        rw [hx, hkj, div_pow]; field_simp
      rw [this]
      exact div_le_div_of_nonneg_right h1 (by positivity)
  rw [htot, abs_mul, abs_of_nonneg (div_nonneg hW.le (by positivity))]
  have h1 : |∑ φ ∈ embs F G, ∑ J ∈ Tset f S, sgn f J * x ^ J.card * r J φ| ≤
      (2 : ℝ) ^ L * ((if f then 1 else x ^ e) * (ε * (N : ℝ) ^ v)) := by
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun J hJ => (abs_sum_le_sum_abs _ _).trans (hterm J hJ)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right hcardT (mul_nonneg ?_ (by positivity))
    split_ifs <;> positivity
  refine (mul_le_mul_of_nonneg_left h1 (div_nonneg hW.le (by positivity))).trans ?_
  have e1 : W / (j : ℝ) ^ e * (2 ^ L * ((if f then 1 else x ^ e) * (ε * (N : ℝ) ^ v))) =
      W * 2 ^ L * ε * ((if f then 1 else x ^ e) / (j : ℝ) ^ e) * (N : ℝ) ^ v := by ring
  rw [e1]
  have h3 : W * 2 ^ L * ε * ((if f then 1 else x ^ e) / (j : ℝ) ^ e) * (N : ℝ) ^ v ≤
      W * 2 ^ L * ε * (2 ^ L / (g : ℝ) ^ e) * (N : ℝ) ^ v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity)) (by positivity)
  refine h3.trans ?_
  have e2 : W * 2 ^ L * ε * (2 ^ L / (g : ℝ) ^ e) * (N : ℝ) ^ v = W * ε * (2 ^ L * 2 ^ L) * ((N : ℝ) ^ v / (g : ℝ) ^ e) := by
    ring
  have e3 : (4 : ℝ) ^ L * (c1⁻¹) ^ L * ε * W = W * ε * (2 ^ L * 2 ^ L) * (c1⁻¹) ^ L := by
    rw [← mul_pow (2 : ℝ) 2 L]; norm_num; ring
  rw [e2, e3]
  exact mul_le_mul_of_nonneg_left hNg (by positivity)

end Motifs

end

end DenseHost
