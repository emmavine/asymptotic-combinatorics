module

public import Decomp.Large.Core
public import Decomp.Large.Perfect

@[expose] public section

/-!
# Unions and complements of regular graphs, and the hypotheses of the criterion for the reservoir

* `near_remove`: removing a graph of small degree changes the walk very little.
* `union_gap`, `union_local`: gap and local norms of the union of the completed copies, of a good graph and of a graph of small degree.
* `copies_law`: the uniform law on the selected copies satisfies `PatternLaw`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Sector Decomp.Thin Decomp.Extract Decomp.Commutator Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

lemma sdiff_regular {G X : SimpleGraph V} {d x : ℕ} (hX : X ≤ G) (hG : IsRegular G d) (hx : IsRegular X x) : IsRegular (G \ X) (d - x) := by
  intro v
  have e : (G \ X).neighborSet v = G.neighborSet v \ X.neighborSet v := rfl
  rw [e, Set.ncard_diff (fun y hy => hX hy), hG v, hx v]

lemma sup_regular {A B : SimpleGraph V} {a b : ℕ} (hd : ∀ x y, A.Adj x y → ¬ B.Adj x y) (hA : IsRegular A a) (hB : IsRegular B b) : IsRegular (A ⊔ B) (a + b) := by
  intro v
  have e : (A ⊔ B).neighborSet v = A.neighborSet v ∪ B.neighborSet v := rfl
  rw [e, Set.ncard_union_eq (Set.disjoint_left.2 fun y h h' => hd v y h h') (Set.toFinite _) (Set.toFinite _), hA v, hB v]

lemma ones_sup_le (A B : SimpleGraph V) (x y : V) : ones (A ⊔ B).Adj x y ≤ ones A.Adj x y + ones B.Adj x y := by
  by_cases h : (A ⊔ B).Adj x y
  · rw [ones_of h]
    rcases h with h | h <;> rw [ones_of h]
    · linarith [ones_nonneg B.Adj x y]
    · linarith [ones_nonneg A.Adj x y]
  · rw [ones_not h]; exact add_nonneg (ones_nonneg _ _ _) (ones_nonneg _ _ _)

lemma ones_mono {A B : SimpleGraph V} (h : A ≤ B) (x y : V) : ones A.Adj x y ≤ ones B.Adj x y := by
  by_cases c : A.Adj x y
  · rw [ones_of c, ones_of (h c)]
  · rw [ones_not c]; exact ones_nonneg _ _ _

/-- Removing a graph of small degree. -/
lemma near_remove {G X : SimpleGraph V} {d x : ℕ} (hX : X ≤ G) (hG : IsRegular G d) (hx : IsRegular X x) (hd : x < d) :
    IsNear G d (G \ X) (d - x) (2 * x / (d - x : ℕ)) := by
  intro f
  have d0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have u0 : (0 : ℝ) < (d - x : ℕ) := by exact_mod_cast (by omega : 0 < d - x)
  have ud : ((d - x : ℕ) : ℝ) = d - x := Nat.cast_sub hd.le
  have e : qf (adjM (G \ X)) f = qf (adjM G) f - qf (adjM X) f := by
    rw [← qf_sub]; congr 1
    ext a b
    rw [Matrix.sub_apply]
    exact ones_diff (A := G.Adj) (F := X.Adj) (fun _ _ h => hX h) a b
  have h1 := qf_adj_le hG f
  have h2 := qf_adj_le hx f
  set n2 := ∑ x, f x ^ 2
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have e2 : qf (adjM (G \ X)) f / (d - x : ℕ) - qf (adjM G) f / d = (x * (qf (adjM G) f / d) - qf (adjM X) f) / (d - x : ℕ) := by
    rw [e]; rw [ud] at u0 ⊢; field_simp; ring
  rw [e2, abs_div, abs_of_pos u0, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ u0.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg x0, abs_div, abs_of_pos d0]
  have h3 : |qf (adjM G) f| / d ≤ n2 := by rw [div_le_iff₀ d0]; linarith
  have := mul_le_mul_of_nonneg_left h3 x0
  linarith

lemma gap_of_block {W : V → V → ℝ} {I J : Finset V} {γ : ℝ} (h : HasBlockGap W I J γ) : Gap (fun (x : I) (y : J) => W x y) γ := by
  intro f
  obtain ⟨m, hm⟩ := h (fun v => if h : v ∈ I then f (.inl ⟨v, h⟩) else 0) fun v => if h : v ∈ J then f (.inr ⟨v, h⟩) else 0
  refine ⟨m, le_trans (le_of_eq ?_) (hm.trans (le_of_eq ?_))⟩
  · rw [Fintype.sum_sum_type]
    congr 2
    · rw [← sum_coe_sort I]; exact sum_congr rfl fun x _ => by rw [dif_pos x.2]
    · rw [← sum_coe_sort J]; exact sum_congr rfl fun x _ => by rw [dif_pos x.2]
  · unfold En
    rw [← sum_coe_sort I]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_coe_sort J]
    exact sum_congr rfl fun y _ => by rw [dif_pos x.2, dif_pos y.2]

/-- The gap of a graph containing a good graph. -/
lemma union_gap {K S : SimpleGraph V} {D s : ℕ} {I J : Finset V} {γ η : ℝ} (hS : S ≤ K) (D0 : 0 < D) (s0 : 0 < s) (hη : η * D ≤ s) (γ0 : 0 ≤ γ)
    (h : HasBlockGap (walkMatrix S s) I J γ) : HasBlockGap (walkMatrix K D) I J (η * γ) := by
  intro f g
  obtain ⟨m, hm⟩ := h f g
  refine ⟨m, ?_⟩
  have Dr : (0 : ℝ) < D := by exact_mod_cast D0
  have sr : (0 : ℝ) < s := by exact_mod_cast s0
  set Q := ∑ x ∈ I, (f x - m) ^ 2 + ∑ y ∈ J, (g y - m) ^ 2
  have Q0 : 0 ≤ Q := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : (s / D : ℝ) * ∑ x ∈ I, ∑ y ∈ J, walkMatrix S s x y * (f x - g y) ^ 2 ≤ ∑ x ∈ I, ∑ y ∈ J, walkMatrix K D x y * (f x - g y) ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun x _ => ?_
    rw [mul_sum]; refine sum_le_sum fun y _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [walk_ones, walk_ones]
    calc (s / D : ℝ) * (ones S.Adj x y / s) = ones S.Adj x y / D := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (ones_mono hS x y) Dr.le
  refine le_trans ?_ h1
  have h2 : η ≤ s / D := by rw [le_div_iff₀ Dr]; exact hη
  calc η * γ * Q ≤ s / D * γ * Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 γ0) Q0
    _ = s / D * (γ * Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

lemma graph_row {X : SimpleGraph V} {x : ℕ} (hX : IsRegular X x) (S T : Finset V) (f g : V → ℝ) :
    ∑ v ∈ S, ∑ y ∈ T, ones X.Adj v y * (|f v| * |g y|) ≤ x / 2 * (∑ x ∈ S, f x ^ 2 + ∑ y ∈ T, g y ^ 2) := by
  have h1 : ∀ v, ∑ y, ones X.Adj v y ≤ (x : ℝ) := fun v => by rw [Reserve.sum_ones_row]; exact_mod_cast (hX v).le
  refine row_norm X.Adj (fun v _ => (sum_sub_le _ v T).trans (h1 v)) (fun y _ => (sum_sub_le' _ y S).trans ?_) f g
  rw [sum_congr rfl fun v _ => ones_comm X v y]; exact h1 y

/-- The local norm of the union of the copies `K₁`, of a good graph `S` and of a graph `X` of small degree. -/
lemma union_local {K₁ S X : SimpleGraph V} {D s x : ℕ} {A B : Finset V} {β b₁ b : ℝ} (hdis : ∀ v y, K₁.Adj v y → ¬ S.Adj v y) (hdis' : ∀ v y, X.Adj v y → ¬ S.Adj v y) (D0 : 0 < D) (s0 : 0 < s) (hs : s ≤ D) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hS : LocalNormLE (walkMatrix S s) A B β) (hX : IsRegular X x)
    (hK : ∀ f g : V → ℝ, ∑ v ∈ A, ∑ y ∈ B, ones K₁.Adj v y * (|f v| * |g y|) ≤ b₁ * (∑ x ∈ A, f x ^ 2 + ∑ y ∈ B, g y ^ 2))
    (hsum : b₁ / D + x / (2 * D) + β / 2 ≤ b / 2) : LocalNormLE (walkMatrix (K₁ ⊔ S ⊔ X) D) A B b := by
  refine localNorm_of_sum hb fun f g => ?_
  have Dr : (0 : ℝ) < D := by exact_mod_cast D0
  have sr : (0 : ℝ) < s := by exact_mod_cast s0
  set Q := ∑ x ∈ A, f x ^ 2 + ∑ y ∈ B, g y ^ 2 with hQ
  have Q0 : 0 ≤ Q := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 := hK f g
  have h2 := graph_row hX A B f g
  have h3 := sum_of_localNorm hβ hS f g
  rw [← hQ] at h1 h2 h3
  -- the part of `S` and the rest
  have split1 : ∀ v y, |walkMatrix (K₁ ⊔ S ⊔ X) D v y * f v * g y - s / D * (walkMatrix S s v y * f v * g y)| ≤
      (ones K₁.Adj v y * (|f v| * |g y|) + ones X.Adj v y * (|f v| * |g y|)) / D := by
    intro v y
    have e : walkMatrix (K₁ ⊔ S ⊔ X) D v y * f v * g y - s / D * (walkMatrix S s v y * f v * g y) = (ones (K₁ ⊔ S ⊔ X).Adj v y - ones S.Adj v y) / D * (f v * g y) := by
      rw [walk_ones, walk_ones]; field_simp
    have h4 : |ones (K₁ ⊔ S ⊔ X).Adj v y - ones S.Adj v y| ≤ ones K₁.Adj v y + ones X.Adj v y := by
      have h5 := ones_sup_le (K₁ ⊔ S) X v y
      have h6 := ones_sup_le K₁ S v y
      have h7 := ones_mono (le_sup_right.trans le_sup_left : S ≤ K₁ ⊔ S ⊔ X) v y
      have h8 := ones_nonneg K₁.Adj v y
      have h9 := ones_nonneg X.Adj v y
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [e, abs_mul, abs_div, abs_mul, abs_of_pos Dr, ← add_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by positivity)) Dr.le
  have h4 : |∑ v ∈ A, ∑ y ∈ B, walkMatrix (K₁ ⊔ S ⊔ X) D v y * f v * g y - s / D * ∑ v ∈ A, ∑ y ∈ B, walkMatrix S s v y * f v * g y| ≤
      (∑ v ∈ A, ∑ y ∈ B, ones K₁.Adj v y * (|f v| * |g y|) + ∑ v ∈ A, ∑ y ∈ B, ones X.Adj v y * (|f v| * |g y|)) / D := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_div]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => split1 v y)
  have h5 : |(s / D : ℝ) * ∑ v ∈ A, ∑ y ∈ B, walkMatrix S s v y * f v * g y| ≤ β / 2 * Q := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h3
    rw [div_le_one Dr]; exact_mod_cast hs
  have h6 : (∑ v ∈ A, ∑ y ∈ B, ones K₁.Adj v y * (|f v| * |g y|) + ∑ v ∈ A, ∑ y ∈ B, ones X.Adj v y * (|f v| * |g y|)) / D ≤ (b₁ / D + x / (2 * D)) * Q := by
    rw [div_le_iff₀ Dr]
    have : (b₁ / D + x / (2 * D)) * Q * D = b₁ * Q + x / 2 * Q := by field_simp
    linarith
  have h7 := abs_sub_abs_le_abs_sub (∑ v ∈ A, ∑ y ∈ B, walkMatrix (K₁ ⊔ S ⊔ X) D v y * f v * g y) (s / D * ∑ v ∈ A, ∑ y ∈ B, walkMatrix S s v y * f v * g y)
  have h8 := mul_le_mul_of_nonneg_right hsum Q0
  rw [add_mul] at h8
  linarith

/-- A defect of uniformity is carried by a small flow, if there is a gap. -/
lemma transport_of_gap {W : V → V → ℝ} (hW : ∀ x y, 0 ≤ W x y) {I J : Finset V} {γ κ s : ℝ} (hγ : 0 < γ) (h : HasBlockGap W I J γ) (hκ : 0 ≤ κ) (hs : 2 * κ / γ ≤ s) {β : V → ℝ} :
    ((∀ x ∈ I, |β x| ≤ κ) → ∑ x ∈ I, β x = 0 → TransportRows W I J s β) ∧
      ((∀ y ∈ J, |β y| ≤ κ) → ∑ y ∈ J, β y = 0 → TransportRows (fun y x => W x y) J I s β) := by
  have g := gap_of_block h
  have ext : ∀ F : I → J → ℝ, (∀ x y, |F x y| ≤ 2 * κ / γ * W x y) → ∃ F' : V → V → ℝ, (∀ x ∈ I, ∀ y ∈ J, |F' x y| ≤ s * W x y) ∧
      (∀ x : I, ∑ y ∈ J, F' x y = ∑ y, F x y) ∧ ∀ y : J, ∑ x ∈ I, F' x y = ∑ x, F x y := by
    intro F hF
    let F' : V → V → ℝ := fun x y => if hx : x ∈ I then (if hy : y ∈ J then F ⟨x, hx⟩ ⟨y, hy⟩ else 0) else 0
    have e : ∀ (x : I) (y : J), F' x y = F x y := fun x y => by simp [F']
    refine ⟨F', fun x hx y hy => ?_, fun x => ?_, fun y => ?_⟩
    · rw [e ⟨x, hx⟩ ⟨y, hy⟩]; exact (hF _ _).trans (mul_le_mul_of_nonneg_right hs (hW _ _))
    · rw [← sum_coe_sort J]; exact sum_congr rfl fun y _ => e x y
    · rw [← sum_coe_sort I]; exact sum_congr rfl fun x _ => e x y
  constructor
  · intro h1 h2
    obtain ⟨F, f1, f2, f3⟩ := flow_of_gap (fun x y => hW _ _) hγ g (b := Sum.elim (fun x : I => β x) fun _ => 0) (by
      rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero]; rw [sum_coe_sort I β, h2]) hκ (by
      rintro (x | y)
      · exact h1 x x.2
      · simpa using hκ)
    obtain ⟨F', k1, k2, k3⟩ := ext F f1
    exact ⟨F', k1, fun x hx => (k2 ⟨x, hx⟩).trans (f2 _), fun y hy => (k3 ⟨y, hy⟩).trans ((f3 _).trans (by simp))⟩
  · intro h1 h2
    obtain ⟨F, f1, f2, f3⟩ := flow_of_gap (fun x y => hW _ _) hγ g (b := Sum.elim (fun _ => 0) fun y : J => -β y) (by
      rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add, sum_neg_distrib]; rw [sum_coe_sort J β, h2, neg_zero]) hκ (by
      rintro (x | y)
      · simpa using hκ
      · simp only [Sum.elim_inr, abs_neg]; exact h1 y y.2)
    obtain ⟨F', k1, k2, k3⟩ := ext F f1
    exact ⟨fun y x => F' x y, fun y hy x hx => k1 x hx y hy, fun y hy => (k3 ⟨y, hy⟩).trans ((f3 _).trans (by simp)), fun x hx => (k2 ⟨x, hx⟩).trans (f2 _)⟩

/-- **The law of the selected copies.** -/
theorem copies_law {G K : SimpleGraph V} {d D c w w' : ℕ} {I J : Finset V} {τ ε γ a' A' : ℝ} {Arr : Finset (Vertex × Vertex)} {side : Vertex → Finset V} {ν : (Vertex → V) → ℝ}
    {Φ : Fin (#I * c) → Vertex → V} (P : Pat d I J τ ν Arr side) (inj : ∀ φ, ν φ ≠ 0 → Function.Injective φ) (hF : Family #I c d w' τ ε Arr side ν G Φ)
    (hK : ∀ j, ∀ a ∈ Arr, K.Adj (Φ j a.1) (Φ j a.2)) (hI : 0 < #I) (hc : 0 < c) (D0 : 0 < D) (hD : (D : ℝ) ≤ A' * c) (e0 : 0 ≤ ε) (e1 : 5 * ε ≤ 1 / 2)
    (hγ : 0 < γ) (hg : HasBlockGap (walkMatrix K D) I J γ) (h1 : 4 * τ * c + 3 * w' ≤ (w : ℝ) ^ (-a') * (c / 2)) (h2 : 2 * (5 * ε) / γ ≤ (w : ℝ) ^ (-(1 : ℝ))) :
    PatternLaw a' A' 1 w K D I J (Graphs.push Φ) := by
  classical
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have i0 : (0 : ℝ) < #I := by exact_mod_cast hI
  have ne : Nonempty (Fin (#I * c)) := ⟨⟨0, Nat.mul_pos hI hc⟩⟩
  have pr : ∀ (E : (Vertex → V) → Prop) [DecidablePred E], prob (Graphs.push Φ) E = (∑ j, if E (Φ j) then (1 : ℝ) else 0) / (#I * c) := fun E _ => by
    rw [Graphs.prob_push, Fintype.card_fin, Nat.cast_mul]
    refine congrArg (· / _) (sum_congr rfl fun j _ => ?_)
    by_cases h : E (Φ j)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have mem : ∀ j p, Φ j p ∈ side p := fun j p => Phi_side P.law (hF.supp j) p
  have onep : ∀ p, ∀ x ∈ side p, |#I * prob (Graphs.push Φ) (fun φ => φ p = x) - 1| ≤ 5 * ε := fun p x hx => by
    have h3 := hF.count p x hx
    rw [pr]
    have e : (#I : ℝ) * ((∑ j, if Φ j p = x then (1 : ℝ) else 0) / (#I * c)) - 1 = (∑ j, (if Φ j p = x then (1 : ℝ) else 0) - c) / c := by field_simp
    rw [e, abs_div, abs_of_pos c0, div_le_iff₀ c0]; exact h3
  have tot : ∀ p, ∑ x ∈ side p, (#I * prob (Graphs.push Φ) (fun φ => φ p = x) - 1) = 0 := fun p => by
    simp only [pr]
    rw [sum_sub_distrib, ← mul_sum, ← sum_div, sum_comm, sum_const, P.card, nsmul_eq_mul, mul_one]
    have : ∑ j, ∑ x ∈ side p, (if Φ j p = x then (1 : ℝ) else 0) = #I * c := by
      rw [sum_congr rfl fun j _ => by rw [sum_ite_eq, if_pos (mem j p)]]
      simp
    rw [this]; field_simp; ring
  have cJ : ∀ p, Odd (commutator.stage p) → #J = #I := fun p hp => by rw [← P.odd p hp, P.card]
  have tr := fun β => transport_of_gap (β := β) (fun x y => walk0 K D x y) hγ hg (by positivity : 0 ≤ 5 * ε) h2
  refine ⟨Graphs.push_nonneg _, Graphs.sum_push _, fun φ h => ?_, fun φ h p q hpq => ?_, fun φ h p hp => ?_, fun φ h p hp => ?_, fun p q hpq x y => ?_, fun p q hpq x y => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨j, rfl⟩ := Graphs.exists_of_push h; exact inj _ (hF.supp j)
  · obtain ⟨j, rfl⟩ := Graphs.exists_of_push h
    exact (P.all p q hpq).elim (fun h => hK j _ h) fun h => (hK j _ h).symm
  · obtain ⟨j, rfl⟩ := Graphs.exists_of_push h; rw [← P.even p hp]; exact mem j p
  · obtain ⟨j, rfl⟩ := Graphs.exists_of_push h; rw [← P.odd p hp]; exact mem j p
  · rw [pr]
    have key : ∀ a ∈ Arr, ∀ x y, ∑ j, (if Φ j a.1 = x ∧ Φ j a.2 = y then (1 : ℝ) else 0) ≤ 1 := by
      intro a ha x y
      refine le_trans ?_ (ones_le (EA Arr Φ) x y)
      rw [EA_ones hF inj]
      exact single_le_sum (f := fun a => ∑ j, if Φ j a.1 = x ∧ Φ j a.2 = y then (1 : ℝ) else 0) (fun a _ => sum_nonneg fun j _ => by split_ifs <;> norm_num) ha
    have h3 : ∑ j, (if Φ j p = x ∧ Φ j q = y then (1 : ℝ) else 0) ≤ 1 := by
      rcases P.all p q hpq with h | h
      · exact key _ h x y
      · refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (key _ h y x)
        simp only [and_comm]
    have Dr : (0 : ℝ) < D := by exact_mod_cast D0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ j, if Φ j p = x ∧ Φ j q = y then (1 : ℝ) else 0) * (#I * D) ≤ 1 * (#I * D) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ #I * (A' * c) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hD i0.le
      _ = _ := by ring
  · rw [pr, pr, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have wp : 0 ≤ (w : ℝ) ^ (-a') := Real.rpow_nonneg (Nat.cast_nonneg _) _
    by_cases hx : x ∈ side p
    · refine (hF.pair p q hpq x y).trans (h1.trans (mul_le_mul_of_nonneg_left ?_ wp))
      have h3 := (abs_le.1 (hF.count p x hx)).1
      nlinarith
    · rw [sum_eq_zero fun j _ => if_neg fun hh : Φ j p = x ∧ Φ j q = y => hx (hh.1 ▸ mem j p)]
      exact mul_nonneg wp (sum_nonneg fun j _ => by split_ifs <;> norm_num)
  · refine (tr _).1 (fun x hx => onep p x (by rw [P.even p hp]; exact hx)) ?_
    have := tot p; rwa [P.even p hp] at this
  · refine (tr _).2 (fun x hx => ?_) ?_
    · rw [cJ p hp]; exact onep p x (by rw [P.odd p hp]; exact hx)
    · have := tot p; rw [P.odd p hp] at this; rw [cJ p hp]; exact this

end Decomp.Large
