module

public import Decomp.Reserve.Base
public import Decomp.Reserve.Pieces
public import Decomp.Final.Assembly
public import Decomp.Thin.Energy

@[expose] public section

/-!
# The host without the reserve

`rest_sector`: the edges of the reserve join few pairs of stages, so they are thin on the slow functions; on the fast functions their small degree is enough. Hence the rest of the host is a sector,
with exponents which do not depend on the degree of the reserve.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Place Decomp.Net Decomp.Commutator Decomp.Thin Decomp.Extract Realization Realization.Slicing Decomp.Mask

noncomputable section

/-- Two stages which can be joined by the reserve. -/
def Lk (T e : ℕ) {K : ℕ} [NeZero K] (s s' : Fin K) : Prop :=
  s' = s + 1 ∨ s = s' + 1 ∨ ((s : ℕ) = T + 1 ∧ (s' : ℕ) = T + 2 + e) ∨ ((s : ℕ) = T + 2 + e ∧ (s' : ℕ) = T + 1)

lemma Lk.symm {T e K : ℕ} [NeZero K] {s s' : Fin K} (h : Lk T e s s') : Lk T e s' s := by
  rcases h with h | h | h | h
  exacts [.inr (.inl h), .inl h, .inr (.inr (.inr ⟨h.2, h.1⟩)), .inr (.inr (.inl ⟨h.2, h.1⟩))]

open Classical in
lemma lk_card (T e K : ℕ) [NeZero K] : #(univ.filter fun z : Fin K × Fin K => Lk T e z.1 z.2) ≤ 2 * K + 2 := by
  have h1 : (univ.filter fun z : Fin K × Fin K => Lk T e z.1 z.2) ⊆ ((univ.image fun s : Fin K => (s, s + 1)) ∪ (univ.image fun s : Fin K => (s + 1, s))) ∪
      ((univ.filter fun z : Fin K × Fin K => (z.1 : ℕ) = T + 1 ∧ (z.2 : ℕ) = T + 2 + e) ∪ (univ.filter fun z : Fin K × Fin K => (z.1 : ℕ) = T + 2 + e ∧ (z.2 : ℕ) = T + 1)) := by
    rintro ⟨s, s'⟩ hz
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
    rcases (mem_filter.1 hz).2 with h | h | h | h
    · have h : s' = s + 1 := h
      exact .inl (.inl ⟨s, by rw [h]⟩)
    · have h : s = s' + 1 := h
      exact .inl (.inr ⟨s', by rw [h]⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have one : ∀ p q : ℕ, #(univ.filter fun z : Fin K × Fin K => (z.1 : ℕ) = p ∧ (z.2 : ℕ) = q) ≤ 1 := fun p q =>
    card_le_one.2 fun x hx y hy => Prod.ext (Fin.ext ((mem_filter.1 hx).2.1.trans (mem_filter.1 hy).2.1.symm)) (Fin.ext ((mem_filter.1 hx).2.2.trans (mem_filter.1 hy).2.2.symm))
  have im : ∀ F : Fin K → Fin K × Fin K, #(univ.image F) ≤ K := fun F => card_image_le.trans (by simp)
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have a1 := (card_union_le (univ.image fun s : Fin K => (s, s + 1)) (univ.image fun s : Fin K => (s + 1, s)))
  have a2 := (card_union_le (univ.filter fun z : Fin K × Fin K => (z.1 : ℕ) = T + 1 ∧ (z.2 : ℕ) = T + 2 + e) (univ.filter fun z : Fin K × Fin K => (z.1 : ℕ) = T + 2 + e ∧ (z.2 : ℕ) = T + 1))
  have a3 := im fun s => (s, s + 1)
  have a4 := im fun s => (s + 1, s)
  have a5 := one (T + 1) (T + 2 + e)
  have a6 := one (T + 2 + e) (T + 1)
  omega

/-- Smaller nonnegative matrices have smaller norms. -/
lemma norm_mono {α β : Type} [Fintype α] [Fintype β] {M M' : α → β → ℝ} {c b : ℝ} (h0 : ∀ x y, 0 ≤ M x y) (h : ∀ x y, M x y ≤ c * M' x y) (c0 : 0 ≤ c) {S : Finset α} {T : Finset β}
    (hn : LocalNormLE M' S T b) : LocalNormLE M S T (c * b) := by
  intro f g
  have h1 := hn (fun x => |f x|) fun y => |g y|
  simp only [sq_abs] at h1
  have h2 : |∑ x ∈ S, ∑ y ∈ T, M x y * f x * g y| ≤ c * ∑ x ∈ S, ∑ y ∈ T, M' x y * |f x| * |g y| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (h0 x y)]
    calc M x y * |f x| * |g y| ≤ c * M' x y * |f x| * |g y| := by have := h x y; gcongr
      _ = _ := by ring
  rw [← sq_abs]
  calc |∑ x ∈ S, ∑ y ∈ T, M x y * f x * g y| ^ 2 ≤ (c * ∑ x ∈ S, ∑ y ∈ T, M' x y * |f x| * |g y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ = c ^ 2 * (∑ x ∈ S, ∑ y ∈ T, M' x y * |f x| * |g y|) ^ 2 := by ring
    _ ≤ c ^ 2 * (b ^ 2 * (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem rest_sector (a β D κ : ℝ) (T : ℕ) (ha : 0 < a) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκa : κ < a / 3) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V σ' : Type) [Fintype V] [DecidableEq V] [Fintype σ'] [DecidableEq σ'] (Cₑ : ℝ) (M : ℕ) (G : SimpleGraph V) (I J : Finset V) (sd : ℕ → σ') (i₀ j₀ : σ') (pt : V → σ')
      (μ : (Vertex → V) → ℝ) (L : Layout T) [NeZero L.K] (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (vt : Fin L.K × Word T → Finset V) (mt : Fin 3 → V → V)
      (l : Fin T) (e : ℕ) (z₀ : Word T) (R : V → V → Prop) (r d₀ : ℕ), Base a β D κ Cₑ nn n M G I J sd i₀ j₀ pt μ L cell copies vt mt l e z₀ → Balanced G r R → n = 2 * r + d₀ → 128 * r ≤ n →
      (∀ x y, R x y → Lk T e (cell x).1 (cell y).1) → IsSector (a / 2) (β + 1) D 1 nn n (hostBlk (without G R) d₀ I J) := by
  classical
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and ((ev_pow 1 (show -a / 3 < 0 by linarith)).and ((ev_pow (192 * 1024) (show κ + -κ * 2 < 0 by linarith)).and
    ((ev_pow 192 (show κ + -a / 3 < 0 by linarith)).and ((ev_ge 1 hκ).and (ev_pow 2 (show -a < -(a / 2) by linarith)))))))
  refine ⟨n₀, fun n hn V σ' _ _ _ _ Cₑ M G I J sd i₀ j₀ pt μ L _ cell copies vt mt l e z₀ R r d₀ H hR hd hr hloc => ?_⟩
  obtain ⟨n2, e1, e2, e3, e4, e5⟩ := h₀ n hn
  rw [Real.rpow_zero] at e1 e2 e3
  have n1 : 1 ≤ n := by omega
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have nr : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := rpow_pos n1
  have hS : Shape G I J := by
    rcases H.shape with h | h
    · exact .inl h
    · refine .inr ⟨h, fun x y hxy => ⟨H.frame.adj x y hxy, fun hy => H.frame.adj' y x hxy.symm hy⟩⟩
  have hS' : Shape (without G R) I J := hS.mono fun x y h => h.1
  have hreg := Final.without_regular H.frame.regular hR hd
  set Y := blk G n I J with hY
  have secY := H.frame.sector
  have bis := secY.bisto
  have Y0 : ∀ x y, 0 ≤ Y x y := bis.nonneg
  have Ye : ∀ x y, Y x y = if G.Adj (x : V) y then (n : ℝ)⁻¹ else 0 := fun x y => by change walkMatrix G n x y = _; unfold walkMatrix; congr
  have d0 : (0 : ℝ) < d₀ := by exact_mod_cast (by omega : 0 < d₀)
  have dn : (d₀ : ℝ) ≤ n := by exact_mod_cast (by omega : d₀ ≤ n)
  have nd : (n : ℝ) ≤ 2 * d₀ := by exact_mod_cast (by omega : n ≤ 2 * d₀)
  -- the edges of the reserve
  let E : I → J → ℝ := fun x y => if R (x : V) y ∨ R (y : V) x then 1 else 0
  have E0 : ∀ x y, 0 ≤ E x y := fun x y => by simp only [E]; split_ifs <;> norm_num
  have rel : ∀ x y, hostBlk (without G R) d₀ I J x y = (n * Y x y - E x y) / d₀ := by
    intro x y
    have hG : (R (x : V) y ∨ R (y : V) x) → G.Adj (x : V) y := fun h => h.elim (hR.sub _ _) fun h => (hR.sub _ _ h).symm
    unfold hostBlk scaled ones
    congr 1
    rw [Ye]
    by_cases c1 : G.Adj (x : V) y
    · by_cases c2 : R (x : V) y ∨ R (y : V) x
      · rw [if_neg fun h : (without G R).Adj _ _ => c2.elim h.2.1 h.2.2, if_pos c1]; simp only [E, if_pos c2]; field_simp; ring
      · rw [if_pos (show (without G R).Adj _ _ from ⟨c1, fun h => c2 (.inl h), fun h => c2 (.inr h)⟩), if_pos c1]; simp only [E, if_neg c2]; field_simp; ring
    · rw [if_neg fun h : (without G R).Adj _ _ => c1 h.1, if_neg c1]; simp only [E, if_neg fun h => c1 (hG h)]; ring
  have Erow : ∀ x, ∑ y, E x y ≤ 2 * r := fun x => by
    have h1 : ∑ y : J, E x y ≤ ∑ y : V, (if R (x : V) y ∨ R y x then (1 : ℝ) else 0) := by
      rw [show ∑ y : J, E x y = ∑ y ∈ J, (if R (x : V) y ∨ R y x then (1 : ℝ) else 0) from sum_coe_sort J fun y => (if R (x : V) y ∨ R y x then (1 : ℝ) else 0)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by split_ifs <;> norm_num
    refine h1.trans ?_
    rw [sum_boole]
    have h2 : #(univ.filter fun y => R (x : V) y ∨ R y x) ≤ 2 * r := by
      rw [← Set.ncard_coe_finset]
      have : ((univ.filter fun y => R (x : V) y ∨ R y x : Finset V) : Set V) = {y | R x y} ∪ {y | R y x} := by ext; simp
      rw [this]
      have := Set.ncard_union_le {y | R (x : V) y} {y | R y x}
      rw [hR.out, hR.inn] at this; omega
    exact_mod_cast h2
  have Ecol : ∀ y, ∑ x, E x y ≤ 2 * r := fun y => by
    have h1 : ∑ x : I, E x y ≤ ∑ x : V, (if R x (y : V) ∨ R (y : V) x then (1 : ℝ) else 0) := by
      rw [show ∑ x : I, E x y = ∑ x ∈ I, (if R x (y : V) ∨ R (y : V) x then (1 : ℝ) else 0) from sum_coe_sort I fun x => (if R x (y : V) ∨ R (y : V) x then (1 : ℝ) else 0)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by split_ifs <;> norm_num
    refine h1.trans ?_
    rw [sum_boole]
    have h2 : #(univ.filter fun x => R x (y : V) ∨ R (y : V) x) ≤ 2 * r := by
      rw [← Set.ncard_coe_finset]
      have : ((univ.filter fun x => R x (y : V) ∨ R (y : V) x : Finset V) : Set V) = {x | R x y} ∪ {x | R y x} := by ext; simp
      rw [this]
      have := Set.ncard_union_le {x | R x (y : V)} {x | R (y : V) x}
      rw [hR.out, hR.inn] at this; omega
    exact_mod_cast h2
  -- the restrictions to two stages
  have M0 := H.frame.M0
  set p₀ : ℝ := #(univ : Finset (Word T × Cls)) * (L.u / M) with hp₀
  have cQ : ((#(univ : Finset (Word T × Cls)) : ℕ) : ℝ) = 30 * 3 ^ T := by
    rw [card_univ, Fintype.card_prod, Layout.card_word]; simp; ring
  have K0 : (0 : ℝ) < L.K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L.K)
  have p0 : 0 ≤ p₀ := by positivity
  have p1 : p₀ * L.K ≤ 4 := by
    have h1 := H.sizes.Mu
    rw [hp₀, cQ]
    have : 30 * 3 ^ T * ((L.u : ℝ) / M) * L.K = (30 * 3 ^ T * L.K * L.u) / M := by ring
    rw [this, div_le_iff₀ M0]; exact h1
  have p2 : p₀ ≤ 32 * (n : ℝ) ^ (-κ) := by
    have h1 := H.sizes.Klow
    have h2 : p₀ * (n : ℝ) ^ κ ≤ 32 := by nlinarith
    calc p₀ = p₀ * (n : ℝ) ^ κ * (n : ℝ) ^ (-κ) := by rw [mul_assoc, rpow_mul_rpow n1, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (pp _).le
  let act : Fin L.K × Fin L.K → Finset (I ⊕ J) := fun z => active I J cell (L.cellsAt z.1 univ) (L.cellsAt z.2 univ)
  let PP := univ.filter fun z : Fin L.K × Fin L.K => Lk T e z.1 z.2 ∧ sd z.1 = i₀ ∧ sd z.2 = j₀
  have cell_mem : ∀ (v : V) (s : Fin L.K), cell v ∈ L.cellsAt s univ ↔ (cell v).1 = s := fun v s => by
    simp only [Layout.cellsAt, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w, h⟩; rw [← h]
    · intro h; exact ⟨(cell v).2, by rw [← h]⟩
  have uM : (L.u : ℝ) / M ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 30 * 3 ^ T := by have : (1 : ℝ) ≤ 3 ^ T := one_le_pow₀ (by norm_num); linarith
    have h2 : (4 : ℝ) ≤ L.K := by exact_mod_cast (by have := H.geo.big; omega : 4 ≤ L.K)
    have h3 : (L.u : ℝ) / M * 4 ≤ p₀ * L.K := by
      rw [hp₀, cQ]
      have u0 : (0 : ℝ) ≤ L.u / M := by positivity
      calc (L.u : ℝ) / M * 4 ≤ (30 * 3 ^ T * (L.u / M)) * L.K := mul_le_mul (le_mul_of_one_le_left u0 h1) h2 (by norm_num) (by positivity)
        _ = _ := rfl
    linarith
  have slow : ∀ g ∈ slowSpace (placeWalk Y) (1 / 2), En E g ≤ n * (1 / 16) * En Y g := by
    intro g hg
    have hg' : g ∈ slowSpace (placeWalk Y) (L.u / M / 4) := slowSpace_anti Y (by linarith) hg
    have EY := En_nonneg Y0 g
    have h1 : En E g ≤ n * ∑ z ∈ PP, En (cut Y (act z)) g := by
      have eq1 : n * ∑ z ∈ PP, En (cut Y (act z)) g = En (fun x y => n * ∑ z ∈ PP, cut Y (act z) x y) g := by
        simp only [En, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
      rw [eq1]
      refine En_mono (fun x y => ?_) g
      have c0 : ∀ z ∈ PP, 0 ≤ cut Y (act z) x y := fun z _ => cut_nonneg Y0 _ _ _
      simp only [E]
      split_ifs with c
      · have hG : G.Adj (x : V) y := c.elim (hR.sub _ _) fun h => (hR.sub _ _ h).symm
        have hl : Lk T e (cell x).1 (cell y).1 := c.elim (hloc _ _) fun h => (hloc _ _ h).symm
        have s1 : sd (cell (x : V)).1 = i₀ := (H.placed.placed.side (x : V)).trans ((H.frame.mem_I _).1 x.2)
        have s2 : sd (cell (y : V)).1 = j₀ := (H.placed.placed.side (y : V)).trans ((H.frame.mem_J _).1 y.2)
        have hz : ((cell (x : V)).1, (cell (y : V)).1) ∈ PP := mem_filter.2 ⟨mem_univ _, hl, s1, s2⟩
        have hv : cut Y (act ((cell (x : V)).1, (cell (y : V)).1)) x y = (n : ℝ)⁻¹ := by
          unfold cut
          rw [if_pos ⟨mem_active.2 ((cell_mem _ _).2 rfl), mem_active.2 ((cell_mem _ _).2 rfl)⟩, Ye, if_pos hG]
        have h2 := single_le_sum c0 hz
        rw [hv] at h2
        calc (1 : ℝ) = n * (n : ℝ)⁻¹ := (mul_inv_cancel₀ nr.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 nr.le
      · exact mul_nonneg nr.le (sum_nonneg c0)
    have h2 : ∀ z ∈ PP, En (cut Y (act z)) g ≤ (p₀ ^ 2 + (n : ℝ) ^ (-a / 3)) * En Y g := by
      intro z hz
      obtain ⟨-, -, s1, s2⟩ := mem_filter.1 hz
      have ne : (univ : Finset (Word T × Cls)).Nonempty := univ_nonempty
      have h3 := (H.placed.restrict z.1 z.2 univ univ s1 s2 rfl ne (act z) (fun x => by
        have : (univ.filter fun y => y ∈ ball (Place.blk G n I J) (radius a β D) x ∧ ¬(y ∈ act z ↔ y ∈ active I J cell (L.cellsAt z.1 univ) (L.cellsAt z.2 univ))) = ∅ :=
          filter_eq_empty_iff.2 fun y _ h => h.2 Iff.rfl
        refine le_trans (le_of_eq ?_) (div_nonneg (pp (a / 10)).le zero_le_two)
        have h4 := congrArg (fun S : Finset (I ⊕ J) => (#S : ℝ)) this
        simp only [card_empty, Nat.cast_zero] at h4
        convert h4)).slow g hg'
      have h4 := (abs_le.1 h3).2
      rw [add_mul]
      linarith
    have h3 : (#PP : ℝ) ≤ 2 * L.K + 2 := by
      have h4 : #PP ≤ #(univ.filter fun z : Fin L.K × Fin L.K => Lk T e z.1 z.2) := card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1⟩
      exact_mod_cast h4.trans (lk_card T e L.K)
    have h4 : (#PP : ℝ) ≤ 6 * (n : ℝ) ^ κ := by have := H.sizes.Khigh; linarith
    have h5 : (#PP : ℝ) * (p₀ ^ 2 + (n : ℝ) ^ (-a / 3)) ≤ 1 / 32 + 1 / 32 := by
      have q1 : p₀ ^ 2 ≤ 1024 * (n : ℝ) ^ (-κ * 2) := by
        calc p₀ ^ 2 ≤ (32 * (n : ℝ) ^ (-κ)) ^ 2 := pow_le_pow_left₀ p0 p2 2
          _ = _ := by rw [mul_pow, rpow_pow]; norm_num
      have q2 := pp (-a / 3)
      calc (#PP : ℝ) * (p₀ ^ 2 + (n : ℝ) ^ (-a / 3)) ≤ 6 * (n : ℝ) ^ κ * (1024 * (n : ℝ) ^ (-κ * 2) + (n : ℝ) ^ (-a / 3)) := mul_le_mul h4 (by linarith) (by positivity) (by positivity)
        _ = 6 * 1024 * (n : ℝ) ^ (κ + -κ * 2) + 6 * (n : ℝ) ^ (κ + -a / 3) := by rw [← rpow_mul_rpow n1 κ, ← rpow_mul_rpow n1 κ]; ring
        _ ≤ _ := by linarith
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ nr.le
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h5.trans (by norm_num)) EY
  -- all functions
  have main : ∀ f, En E f ≤ n / 8 * En Y f := by
    intro f
    obtain ⟨g, hg, v, hfv, -, hv⟩ := decompose (slowSpace (placeWalk Y) (1 / 2)) (fun _ => 1) f (fun _ => Or.inr rfl) fun _ h => absurd h one_ne_zero
    obtain ⟨a1, a2⟩ := En_split bis (by norm_num : (0 : ℝ) ≤ 1 / 2) hg hv
    have ef : f = fun z => g z + v z := funext fun z => by rw [hfv]; ring
    have b1 := slow g hg
    have b2 := En_le_norm E0 Erow Ecol v
    have b3 := En_add_le E0 g v
    have Ev := En_nonneg Y0 v
    have hr' : (128 * r : ℝ) ≤ n := by exact_mod_cast hr
    have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have b4 : ∑ z, v z ^ 2 ≤ 2 * En Y v := by linarith
    have b5 : 2 * (2 * r : ℝ) * ∑ z, v z ^ 2 ≤ 2 * (2 * r) * (2 * En Y v) := mul_le_mul_of_nonneg_left b4 (by positivity)
    have b6 := mul_le_mul_of_nonneg_right hr' Ev
    rw [ef, a1]
    have b7 : En E (fun z => g z + v z) ≤ 2 * (n * (1 / 16) * En Y g) + 2 * (2 * (2 * r) * (2 * En Y v)) := by linarith
    refine b7.trans ?_
    linarith
  set Z := hostBlk (without G R) d₀ I J with hZ
  have Zf : Z = scaled (rct (without G R).Adj I J) d₀ := rfl
  have Z0 : ∀ x y, 0 ≤ Z x y := fun x y => div_nonneg (ones_nonneg _ _ _) d0.le
  have half : ∀ f, En Y f ≤ 2 * En Z f := by
    intro f
    have h1 : En Z f = (n * En Y f - En E f) / d₀ := by
      simp only [En, mul_sum, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [rel]; ring
    have h2 := main f
    have EY := En_nonneg Y0 f
    rw [h1, ← mul_div_assoc, le_div_iff₀ d0]
    have h3 := mul_le_mul_of_nonneg_left dn EY
    nlinarith [mul_nonneg nr.le EY]
  refine ⟨⟨⟨Z0, fun x => ?_, fun y => ?_⟩, gap_half n2 secY.gap half, secY.size, fun C hC S T' hS1 hT1 => ?_⟩, fun x y hxy => ?_⟩
  · rw [Zf]; unfold scaled; rw [← sum_div, row_reg hS', hreg, div_self d0.ne']
  · rw [Zf]; unfold scaled; rw [← sum_div, col_reg hS', hreg, div_self d0.ne']
  · have h1 := norm_mono (c := 2) Z0 (fun x y => by
      rw [rel, div_le_iff₀ d0]
      have := mul_le_mul_of_nonneg_right nd (Y0 x y)
      linarith [E0 x y]) zero_le_two (secY.dispersion C hC S T' hS1 hT1)
    intro f g
    refine (h1 f g).trans ?_
    have h2 := pow_le_pow_left₀ (by positivity) e5 2
    have h3 : 0 ≤ (∑ x ∈ S, f x ^ 2) := sum_nonneg fun _ _ => sq_nonneg _
    have h4 : 0 ≤ (∑ x ∈ T', g x ^ 2) := sum_nonneg fun _ _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 h3) h4
  · have h1 : rct (without G R).Adj I J x y := scaled_ne hxy
    have h2 : Z x y = 1 / d₀ := by rw [Zf]; unfold scaled; rw [ones_of h1]
    rw [h2, Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le d0 dn

end

end Decomp.Reserve
