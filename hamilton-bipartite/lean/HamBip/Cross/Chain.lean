module

public import HamBip.Cross.Step

/-!
# The exceptional families, and all the cells

* `step`: one more cell; `bad_le`: the number of the exceptional families;
* `chain`: the product of the steps; `wp_univ`: there are `k² (k-2)²` ordered pairs of well crossed cells.
-/

@[expose] public section

namespace HamBip.Cross

open Finset Equiv
open HamBip.Dec
open LatinSeq.SmallBlock (cells Tup mem_cells Has)
open scoped Classical

noncomputable section

variable {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))}

/-! ## Means over the bijection of one cell -/

theorem forth_pos (g : Tup (cells π) (cells ψ)) (c : Ce (2 * m)) : (0 : ℝ) < Fintype.card (Forth π ψ c) := by
  have : Nonempty (Forth π ψ c) := ⟨g c⟩
  exact_mod_cast Fintype.card_pos

theorem avg (P : Tup (cells π) (cells ψ) → Prop) (c : Ce (2 * m)) {e : ℝ}
    (h : ∀ g, ∑ τ : Forth π ψ c, ind (P (Function.update g c τ)) ≤ e * Fintype.card (Forth π ψ c)) :
    ∑ g, ind (P g) ≤ e * Fintype.card (Tup (cells π) (cells ψ)) := by
  rcases isEmpty_or_nonempty (Tup (cells π) (cells ψ)) with he | ⟨⟨g₀⟩⟩
  · simp
  have c0 := forth_pos g₀ c
  have h1 := sum_le_sum fun g (_ : g ∈ (univ : Finset (Tup (cells π) (cells ψ)))) => h g
  rw [sum_upd (fun g => ind (P g)) c, sum_const, card_univ, nsmul_eq_mul] at h1
  refine le_of_mul_le_mul_left (h1.trans (le_of_eq (by ring))) c0

/-- **One more cell.** -/
theorem step (hE : EdgeProb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))} {β : Ce (2 * m)}
    {T : Finset (Ce (2 * m))} {L h J D : ℕ}, β ∉ T → 1 ≤ J → 1 ≤ D → T.card ≤ D →
      8 * J + 8 ≤ (cells π β).card → nu T β * L ≤ (cells π β).card → C * ((D * (2 * h) : ℕ) + (J : ℝ) * D) ≤ (cells π β).card →
      DN π ψ (insert β T) ≤
        (Real.exp (-(((nu T β * L : ℕ) : ℝ) / (cells π β).card)) + C * (((D * (2 * h) : ℕ) + (J : ℝ) * D) / (cells π β).card) + 2 / (2 * J + 1).factorial) *
            DN π ψ T + ∑ g : Tup (cells π) (cells ψ), ind (Bad β T L h g) := by
  obtain ⟨C, C0, H⟩ := fibre_step hE
  refine ⟨C, C0, fun {n m π ψ β T L h J D} hβ hJ hD hT hκ hL hs => ?_⟩
  rcases isEmpty_or_nonempty (Tup (cells π) (cells ψ)) with he | ⟨⟨g₀⟩⟩
  · unfold DN; simp
  have c0 := forth_pos g₀ β
  have h1 := sum_le_sum fun g (_ : g ∈ (univ : Finset (Tup (cells π) (cells ψ)))) => H (π := π) (ψ := ψ) g hβ hJ hD hT hκ hL hs
  rw [sum_add_distrib, ← mul_sum, sum_upd (fun g => ind (HA g ∧ CF (insert β T) g)) β, sum_upd (fun g => ind (HA g ∧ CF T g)) β,
    sum_upd (fun g => ind (Bad β T L h g)) β] at h1
  refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) c0
  unfold DN; ring

/-! ## The exceptional families -/

theorem low_cell {c β : Ce (2 * m)} (hne : (cells ψ c).Nonempty) {L Δ N : ℝ} (hN : 0 < N) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (hA : ((cells π c ∩ cells π β).card : ℝ) ≤ N)
    (hμ : (L + Δ) * (cells ψ c).card ≤ ((cells π c ∩ cells π β).card : ℝ) * (cells ψ c ∩ cells ψ β).card) :
    ∑ τ : Forth π ψ c, ind ((yc c β τ : ℝ) < L) ≤ Real.exp (-(Δ ^ 2 / (4 * N))) * Fintype.card (Forth π ψ c) := by
  have cA : ((univ.filter fun x : {x // x ∈ cells π c} => x.1 ∈ cells π β).card) = (cells π c ∩ cells π β).card := by
    rw [← card_image_of_injective _ (Subtype.val_injective (p := fun x => x ∈ cells π c))]
    congr 1; ext x; simp [and_comm]
  have cB : ((univ.filter fun y : {y // y ∈ cells ψ c} => y.1 ∈ cells ψ β).card) = (cells ψ c ∩ cells ψ β).card := by
    rw [← card_image_of_injective _ (Subtype.val_injective (p := fun x => x ∈ cells ψ c))]
    congr 1; ext x; simp [and_comm]
  have t := low_tail (X := {x // x ∈ cells π c}) (Y := {y // y ∈ cells ψ c}) (by rw [Fintype.card_coe]; exact card_pos.2 hne)
    (univ.filter fun x => x.1 ∈ cells π β) (univ.filter fun y => y.1 ∈ cells ψ β) hN (by rw [cA]; exact hA) hL (Δ := Δ) (by rw [cA, cB, Fintype.card_coe]; exact hμ) hΔ
  rw [sum_ind]
  refine le_trans (le_of_eq ?_) t
  congr 2
  ext τ
  rw [mem_fil, mem_fil]
  unfold yc
  rw [filter_filter]
  have : (univ.filter fun x : {x // x ∈ cells π c} => x.1 ∈ cells π β ∧ (τ x).1 ∈ cells ψ β) =
      univ.filter fun x : {x // x ∈ cells π c} => x.1 ∈ cells π β ∧ τ x ∈ univ.filter fun y : {y // y ∈ cells ψ c} => y.1 ∈ cells ψ β := by
    ext x; simp
  rw [this]

theorem match_cell (c β : Ce (2 * m)) (r : Back π ψ β) (h : ℕ) :
    ∑ τ : Forth π ψ c, ind (h ≤ mt c β r τ) ≤ 3 / 2 ^ h * Fintype.card (Forth π ψ c) := by
  rcases isEmpty_or_nonempty (Forth π ψ c) with he | ⟨⟨τ₀⟩⟩
  · simp
  -- the partner of a point
  let f : {x // x ∈ cells π c} → {y // y ∈ cells ψ c} := fun x =>
    if q : ∃ y : {y // y ∈ cells ψ c}, ∃ hy : y.1 ∈ cells ψ β, (r ⟨y.1, hy⟩).1 = x.1 then q.choose else τ₀ x
  have t := match_tail f h
  rw [sum_ind]
  refine le_trans (Nat.cast_le.2 (card_le_card fun τ hτ => ?_)) t
  have hτ := mem_fil.1 hτ
  refine mem_fil.2 (hτ.trans (card_le_card fun x hx => ?_))
  obtain ⟨hy, e⟩ := (mem_filter.1 hx).2
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have q : ∃ y : {y // y ∈ cells ψ c}, ∃ hy : y.1 ∈ cells ψ β, (r ⟨y.1, hy⟩).1 = x.1 := ⟨τ x, hy, e⟩
  have e1 : f x = q.choose := dif_pos q
  rw [e1]
  obtain ⟨hy', e'⟩ := q.choose_spec
  have := r.injective (Subtype.ext (e.trans e'.symm))
  exact Subtype.ext (congrArg (fun z : {y // y ∈ cells ψ β} => z.1) this)

/-- **The number of the exceptional families.** -/
theorem bad_le {β : Ce (2 * m)} {T : Finset (Ce (2 * m))} {L h : ℕ} {Δ N : ℝ} (hN : 0 < N) (hΔ : 0 ≤ Δ) (hne : ∀ c, (cells ψ c).Nonempty)
    (hA : ∀ c, WC c β → ((cells π c ∩ cells π β).card : ℝ) ≤ N)
    (hμ : ∀ c, WC c β → ((L : ℝ) + Δ) * (cells ψ c).card ≤ ((cells π c ∩ cells π β).card : ℝ) * (cells ψ c ∩ cells ψ β).card) :
    ∑ g : Tup (cells π) (cells ψ), ind (Bad β T L h g) ≤ T.card * (Real.exp (-(Δ ^ 2 / (4 * N))) + 6 / 2 ^ h) * Fintype.card (Tup (cells π) (cells ψ)) := by
  have pt : ∀ g : Tup (cells π) (cells ψ), ind (Bad β T L h g) ≤ ∑ c ∈ T.filter (fun c => WC c β),
      (ind ((yc c β (g c) : ℝ) < L) + ind (h ≤ mt c β (rR β g) (g c)) + ind (h ≤ mt c β (rC β g) (g c))) := by
    intro g
    have nn : ∀ c ∈ T.filter (fun c => WC c β), 0 ≤ ind ((yc c β (g c) : ℝ) < L) + ind (h ≤ mt c β (rR β g) (g c)) + ind (h ≤ mt c β (rC β g) (g c)) :=
      fun c _ => add_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
    by_cases b : Bad β T L h g
    · obtain ⟨c, hc, w, q⟩ := b
      rw [ind_pos (show Bad β T L h g from ⟨c, hc, w, q⟩)]
      refine le_trans ?_ (single_le_sum nn (mem_filter.2 ⟨hc, w⟩))
      have a1 := ind_nonneg ((yc c β (g c) : ℝ) < L)
      have a2 := ind_nonneg (h ≤ mt c β (rR β g) (g c))
      have a3 := ind_nonneg (h ≤ mt c β (rC β g) (g c))
      rcases q with q | q | q
      · rw [ind_pos q]; linarith
      · rw [ind_pos q]; linarith
      · rw [ind_pos q]; linarith
    · rw [ind_neg b]; exact sum_nonneg nn
  have F0 : (0 : ℝ) ≤ Fintype.card (Tup (cells π) (cells ψ)) := Nat.cast_nonneg _
  have each : ∀ c ∈ T.filter (fun c => WC c β), ∑ g : Tup (cells π) (cells ψ), (ind ((yc c β (g c) : ℝ) < L) + ind (h ≤ mt c β (rR β g) (g c)) +
      ind (h ≤ mt c β (rC β g) (g c))) ≤ (Real.exp (-(Δ ^ 2 / (4 * N))) + 6 / 2 ^ h) * Fintype.card (Tup (cells π) (cells ψ)) := by
    intro c hc
    have w := (mem_filter.1 hc).2
    rw [sum_add_distrib, sum_add_distrib]
    have b1 := avg (π := π) (ψ := ψ) (fun g => (yc c β (g c) : ℝ) < L) c (e := Real.exp (-(Δ ^ 2 / (4 * N)))) fun g => by
      simp only [Function.update_self]
      exact low_cell (hne c) hN (Nat.cast_nonneg _) hΔ (hA c w) (hμ c w)
    have b2 := avg (π := π) (ψ := ψ) (fun g => h ≤ mt c β (rR β g) (g c)) c (e := 3 / 2 ^ h) fun g => by
      simp only [Function.update_self, rR_upd w]
      exact match_cell c β _ h
    have b3 := avg (π := π) (ψ := ψ) (fun g => h ≤ mt c β (rC β g) (g c)) c (e := 3 / 2 ^ h) fun g => by
      simp only [Function.update_self, rC_upd w]
      exact match_cell c β _ h
    have e : (Real.exp (-(Δ ^ 2 / (4 * N))) + 6 / 2 ^ h) * (Fintype.card (Tup (cells π) (cells ψ)) : ℝ) =
        Real.exp (-(Δ ^ 2 / (4 * N))) * Fintype.card (Tup (cells π) (cells ψ)) + 3 / 2 ^ h * Fintype.card (Tup (cells π) (cells ψ)) +
          3 / 2 ^ h * Fintype.card (Tup (cells π) (cells ψ)) := by ring
    rw [e]
    exact add_le_add (add_le_add b1 b2) b3
  refine (sum_le_sum fun g _ => pt g).trans ?_
  rw [sum_comm]
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)

/-! ## The number of the well crossed pairs -/

def wp (T : Finset (Ce (2 * m))) : ℕ := ((T ×ˢ T).filter fun p => WC p.1 p.2).card

theorem wp_insert {T : Finset (Ce (2 * m))} {β : Ce (2 * m)} (h : β ∉ T) : wp (insert β T) = wp T + 2 * nu T β := by
  have e : ((insert β T) ×ˢ (insert β T)).filter (fun p => WC p.1 p.2) = ((T ×ˢ T).filter fun p => WC p.1 p.2) ∪
      (((T.filter fun c => WC c β).image fun c => (c, β)) ∪ (T.filter fun c => WC c β).image fun c => (β, c)) := by
    ext ⟨c, d⟩
    simp only [mem_filter, mem_product, mem_insert, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | hc, rfl | hd⟩, w⟩
      · exact absurd rfl w.1
      · exact .inr (.inr ⟨d, ⟨hd, w.symm⟩, rfl, rfl⟩)
      · exact .inr (.inl ⟨c, ⟨hc, w⟩, rfl, rfl⟩)
      · exact .inl ⟨⟨hc, hd⟩, w⟩
    · rintro (⟨⟨hc, hd⟩, w⟩ | ⟨x, ⟨hx, w⟩, rfl, rfl⟩ | ⟨x, ⟨hx, w⟩, rfl, rfl⟩)
      · exact ⟨⟨.inr hc, .inr hd⟩, w⟩
      · exact ⟨⟨.inr hx, .inl rfl⟩, w⟩
      · exact ⟨⟨.inl rfl, .inr hx⟩, w.symm⟩
  unfold wp nu
  rw [e, card_union_of_disjoint, card_union_of_disjoint, card_image_of_injective _ fun a b q => congrArg Prod.fst q,
    card_image_of_injective _ fun a b q => congrArg Prod.snd q]
  · ring
  · rw [disjoint_left]
    intro p h1 h2
    obtain ⟨c, hc, rfl⟩ := mem_image.1 h1
    obtain ⟨d, hd, q⟩ := mem_image.1 h2
    exact h (by rw [show β = c from congrArg Prod.fst q]; exact (mem_filter.1 hc).1)
  · rw [disjoint_left]
    intro p h1 h2
    obtain ⟨a, -⟩ := mem_filter.1 h1
    obtain ⟨a1, a2⟩ := mem_product.1 a
    rcases mem_union.1 h2 with h2 | h2
    · obtain ⟨c, -, rfl⟩ := mem_image.1 h2; exact h a2
    · obtain ⟨c, -, rfl⟩ := mem_image.1 h2; exact h a1

theorem card_pr (a : Fin m) : (univ.filter fun i : Fin (2 * m) => pr i ≠ a).card = 2 * m - 2 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m)))) (fun i => pr i = a)
  rw [card_univ, Fintype.card_fin] at h
  have two : (univ.filter fun i : Fin (2 * m) => pr i = a) = {ix a 0, ix a 1} := by
    ext i
    rw [mem_filter, mem_insert, mem_singleton, eq_ix, and_iff_right (mem_univ _)]
  rw [two, card_pair (ix_ne a)] at h
  have h' : 2 + (univ.filter fun i : Fin (2 * m) => pr i ≠ a).card = 2 * m := h
  omega

theorem nu_univ (β : Ce (2 * m)) : nu univ β = (2 * m - 2) ^ 2 := by
  have e : (univ.filter fun c : Ce (2 * m) => WC c β).card =
      ((univ.filter fun i : Fin (2 * m) => pr i ≠ pr (ofLex β).1) ×ˢ univ.filter fun j : Fin (2 * m) => pr j ≠ pr (ofLex β).2).card := by
    refine card_bij (fun c _ => ofLex c) (fun c hc => ?_) (fun _ _ _ _ q => ofLex.injective q) fun p hp => ?_
    · have w := (mem_filter.1 hc).2
      exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, w.1⟩, mem_filter.2 ⟨mem_univ _, w.2⟩⟩
    · obtain ⟨a, b⟩ := mem_product.1 hp
      exact ⟨toLex p, mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2, (mem_filter.1 b).2⟩, rfl⟩
  unfold nu
  rw [e, card_product, card_pr, card_pr, sq]

theorem nu_le (T : Finset (Ce (2 * m))) (β : Ce (2 * m)) : nu T β ≤ (2 * m - 2) ^ 2 := by
  rw [← nu_univ β]; exact card_le_card (filter_subset_filter _ (subset_univ _))

theorem card_Ce : Fintype.card (Ce (2 * m)) = (2 * m) ^ 2 := by
  change Fintype.card (Fin (2 * m) × Fin (2 * m)) = _
  rw [Fintype.card_prod, Fintype.card_fin, sq]

theorem wp_univ : wp (univ : Finset (Ce (2 * m))) = (2 * m) ^ 2 * (2 * m - 2) ^ 2 := by
  unfold wp
  rw [univ_product_univ]
  have e : (univ.filter fun p : Ce (2 * m) × Ce (2 * m) => WC p.1 p.2).card = ∑ β : Ce (2 * m), nu univ β := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun β _ => ?_
    unfold nu
    refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq e => ?_) fun c hc => ?_
    · obtain ⟨a, b⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_univ _, b ▸ (mem_filter.1 a).2⟩
    · exact Prod.ext e ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)
    · exact ⟨(c, β), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2⟩, rfl⟩, rfl⟩
  rw [e, sum_congr rfl fun β _ => nu_univ β, sum_const, card_univ, card_Ce, smul_eq_mul]

/-- **All the cells.** -/
theorem chain {θ ρ B : ℝ} (θ0 : 0 ≤ θ) (ρ0 : 0 ≤ ρ) (B0 : 0 ≤ B)
    (h : ∀ (T : Finset (Ce (2 * m))) (β : Ce (2 * m)), β ∉ T → DN π ψ (insert β T) ≤ (1 + θ) * Real.exp (-(nu T β * ρ)) * DN π ψ T + B) (T : Finset (Ce (2 * m))) :
    DN π ψ T ≤ (1 + θ) ^ T.card * (Real.exp (-(wp T * ρ / 2)) * DN π ψ ∅ + T.card * B) := by
  induction T using Finset.induction_on with
  | empty => simp [wp]
  | insert β T hβ ih =>
    refine (h T β hβ).trans ?_
    rw [card_insert_of_notMem hβ, wp_insert hβ]
    have e1 : Real.exp (-(((wp T + 2 * nu T β : ℕ) : ℝ) * ρ / 2)) = Real.exp (-(nu T β * ρ)) * Real.exp (-(wp T * ρ / 2)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e1]
    have x0 := Real.exp_pos (-(nu T β * ρ))
    have x2 : 0 ≤ (nu T β : ℝ) * ρ := by positivity
    have x1 : Real.exp (-(nu T β * ρ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have p1 : (1 : ℝ) ≤ (1 + θ) ^ (T.card + 1) := one_le_pow₀ (by linarith)
    have d0 := DN_nonneg (π := π) (ψ := ψ) ∅
    generalize Real.exp (-(nu T β * ρ)) = x at *
    generalize Real.exp (-(wp T * ρ / 2)) = y at *
    have a1 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (1 + θ) * x)
    have a2 : (1 + θ) * x * ((1 + θ) ^ T.card * (y * DN π ψ ∅ + T.card * B)) = (1 + θ) ^ (T.card + 1) * (x * y * DN π ψ ∅ + x * (T.card * B)) := by ring
    rw [a2] at a1
    have a3 : (1 + θ) ^ (T.card + 1) * (x * (T.card * B)) ≤ (1 + θ) ^ (T.card + 1) * (T.card * B) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) x1) (by positivity)
    have a4 : B ≤ (1 + θ) ^ (T.card + 1) * B := le_mul_of_one_le_left B0 p1
    push_cast
    nlinarith

end

end HamBip.Cross
