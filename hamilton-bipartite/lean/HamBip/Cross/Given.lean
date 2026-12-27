module

public import HamBip.Dec.Edges

/-!
# The sum of the conditional probabilities of the edges of a set

`sum_given`: let `S` be a set of edges and `E` a set of edges with degrees at most `D`, of which at most `q` are in the graphs of `r₁`, `r₂`.
The number of the bijections which close `r₁` and `r₂` and contain `S` and one more edge of `E`, summed over `E`, is
`|E| / (κ - |S| - 1)` times the number of those which contain `S`, up to `O(D + q + |S| D) / (κ - |S| - 1)`, whatever the number of the
fixed points of `r₂ r₁⁻¹`.
-/

@[expose] public section

namespace HamBip.Cross

open Finset Equiv
open HamBip.Dec
open HamBip.LongC (sub long_sub)
open scoped Classical

noncomputable section

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The edges of `E` in the graph of `r₁` or of `r₂`. -/
def exc (r₁ r₂ : Y ≃ X) (E : Finset (X × Y)) : Finset (X × Y) := E.filter fun e => e.1 = r₁ e.2 ∨ e.1 = r₂ e.2

theorem pre_empty (r₁ r₂ : Y ≃ X) : pre r₁ r₂ ∅ = Clo r₁ r₂ := filter_true_of_mem fun _ _ e he => absurd he (notMem_empty e)

theorem pre_one (r₁ r₂ : Y ≃ X) (e : X × Y) : pre r₁ r₂ (insert e ∅) = (Clo r₁ r₂).filter fun g => g e.1 = e.2 := by
  unfold pre; refine filter_congr fun σ _ => ?_; simp

/-- No edge is given. -/
theorem sum_base {C : ℝ} (C0 : 0 ≤ C) (r₁ r₂ : Y ≃ X) (E : Finset (X × Y)) {D q : ℕ} (h2 : 2 ≤ Fintype.card X)
    (H : ∀ (x : X) (y : Y), (x = r₁ y ∨ x = r₂ y → ∀ g ∈ Clo r₁ r₂, g x ≠ y) ∧ (x ≠ r₁ y → x ≠ r₂ y →
      (dif r₁ r₂ x = x ∨ r₁ y = r₂ y → (Fintype.card X - 1) * ((Clo r₁ r₂).filter fun g => g x = y).card = (Clo r₁ r₂).card) ∧
      |((Fintype.card X : ℝ) - 1) * ((Clo r₁ r₂).filter fun g => g x = y).card - (Clo r₁ r₂).card| * mov r₁ r₂ ≤ C * (Clo r₁ r₂).card))
    (hD : ∀ x, (E.filter fun e => e.1 = x).card ≤ D) (hq : (exc r₁ r₂ E).card ≤ q) :
    |((Fintype.card X : ℝ) - 1) * ∑ e ∈ E, (((Clo r₁ r₂).filter fun g => g e.1 = e.2).card : ℝ) - E.card * (Clo r₁ r₂).card| ≤
      (C * D + q) * (Clo r₁ r₂).card := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((Clo r₁ r₂).card : ℝ) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; exact Nat.cast_nonneg _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = mov r₁ r₂ := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact Nat.cast_nonneg _
  let a : X × Y → ℝ := fun e => ((Fintype.card X : ℝ) - 1) * ((Clo r₁ r₂).filter fun g => g e.1 = e.2).card - Q
  have e0 : ((Fintype.card X : ℝ) - 1) * ∑ e ∈ E, (((Clo r₁ r₂).filter fun g => g e.1 = e.2).card : ℝ) - E.card * Q = ∑ e ∈ E, a e := by
    simp only [a, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  rw [← hQ, e0]
  -- the three kinds of edges
  have each : ∀ e ∈ E, |a e| ≤ (if e ∈ exc r₁ r₂ E then Q else 0) + if dif r₁ r₂ e.1 ≠ e.1 then C * Q / M else 0 := by
    intro e he
    have t0 : 0 ≤ if dif r₁ r₂ e.1 ≠ e.1 then C * Q / M else 0 := by split_ifs <;> positivity
    obtain ⟨h3, h4⟩ := H e.1 e.2
    by_cases h5 : e.1 = r₁ e.2 ∨ e.1 = r₂ e.2
    · have z : ((Clo r₁ r₂).filter fun g => g e.1 = e.2).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; exact fun g hg => h3 h5 g hg
      have : a e = -Q := by simp only [a, z]; push_cast; ring
      rw [this, abs_neg, abs_of_nonneg Q0, if_pos (show e ∈ exc r₁ r₂ E from mem_filter.2 ⟨he, h5⟩)]
      linarith
    · rw [if_neg (show e ∉ exc r₁ r₂ E from fun q => h5 (mem_filter.1 q).2), zero_add]
      rw [not_or] at h5
      obtain ⟨h6, h7⟩ := h4 h5.1 h5.2
      by_cases h8 : dif r₁ r₂ e.1 = e.1
      · have h9 := h6 (.inl h8)
        have : a e = 0 := by
          simp only [a]
          rw [hQ, ← h9, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; ring
        rw [this, abs_zero]; exact t0
      · rw [if_pos h8]
        have m1 : 0 < M := by rw [hM]; exact_mod_cast card_pos.2 ⟨e.1, mem_filter.2 ⟨mem_univ _, h8⟩⟩
        rw [le_div_iff₀ m1, hM]; simp only [a]; rw [hQ]; exact h7
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have c1 : ((E.filter fun e => e ∈ exc r₁ r₂ E).card : ℝ) ≤ q := by
    exact_mod_cast (card_le_card fun e he => (mem_filter.1 he).2).trans hq
  have c2 : ((E.filter fun e => dif r₁ r₂ e.1 ≠ e.1).card : ℝ) ≤ M * D := by
    have h := card_le_mul_card_image_of_maps_to (s := E.filter fun e => dif r₁ r₂ e.1 ≠ e.1) (t := univ.filter fun x => dif r₁ r₂ x ≠ x)
      (f := Prod.fst) (fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩) D fun x _ =>
        (card_le_card fun e he => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 he).1).1, (mem_filter.1 he).2⟩).trans (hD x)
    rw [hM]
    have : ((E.filter fun e => dif r₁ r₂ e.1 ≠ e.1).card : ℝ) ≤ D * (univ.filter fun x => dif r₁ r₂ x ≠ x).card := by exact_mod_cast h
    rw [mul_comm]; exact this
  have c3 : ((E.filter fun e => dif r₁ r₂ e.1 ≠ e.1).card : ℝ) * (C * Q / M) ≤ C * D * Q := by
    rcases M0.eq_or_lt with z | z
    · rw [← z, div_zero, mul_zero]; positivity
    · calc _ ≤ M * D * (C * Q / M) := mul_le_mul_of_nonneg_right c2 (by positivity)
        _ = _ := by field_simp
  have := mul_le_mul_of_nonneg_right c1 Q0
  linarith

variable {x₀ : X} {y₀ : Y}

theorem rcon_val (r : Y ≃ X) (y : {y // y ≠ y₀}) : (rcon r x₀ y₀ y).1 = swap x₀ (r y₀) (r y.1) := rfl

/-- The contraction creates at most two excluded edges. -/
theorem card_exc (r₁ r₂ : Y ≃ X) (E : Finset (X × Y)) : (exc (rcon r₁ x₀ y₀) (rcon r₂ x₀ y₀) (esub E x₀ y₀)).card ≤ (exc r₁ r₂ E).card + 2 := by
  have one : ∀ (r : Y ≃ X) (e : {x // x ≠ x₀} × {y // y ≠ y₀}), e.1 = rcon r x₀ y₀ e.2 → e.1.1 = r e.2.1 ∨ (e.1.1, e.2.1) = (r y₀, r.symm x₀) := by
    intro r e h
    have h1 : e.1.1 = swap x₀ (r y₀) (r e.2.1) := congrArg Subtype.val h
    by_cases h2 : r e.2.1 = x₀
    · right
      rw [h2, swap_apply_left] at h1
      exact Prod.ext h1 ((Equiv.eq_symm_apply r).2 h2)
    · left
      rw [swap_apply_of_ne_of_ne h2 fun q => e.2.2 (r.injective q)] at h1; exact h1
  have : ((exc (rcon r₁ x₀ y₀) (rcon r₂ x₀ y₀) (esub E x₀ y₀)).image fun e => (e.1.1, e.2.1)) ⊆
      insert (r₁ y₀, r₁.symm x₀) (insert (r₂ y₀, r₂.symm x₀) (exc r₁ r₂ E)) := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.1 hf
    obtain ⟨he, h⟩ := mem_filter.1 he
    have hE := (mem_filter.1 he).2
    rcases h with h | h
    · rcases one r₁ e h with q | q
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨hE, .inl q⟩))
      · rw [q]; exact mem_insert_self _ _
    · rcases one r₂ e h with q | q
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨hE, .inr q⟩))
      · rw [q]; exact mem_insert_of_mem (mem_insert_self _ _)
  have inj : Function.Injective fun e : {x // x ≠ x₀} × {y // y ≠ y₀} => (e.1.1, e.2.1) := fun e f q =>
    Prod.ext (Subtype.ext (congrArg Prod.fst q)) (Subtype.ext (congrArg Prod.snd q))
  rw [← card_image_of_injective _ inj]
  refine (card_le_card this).trans ((card_insert_le _ _).trans ?_)
  have := card_insert_le (r₂ y₀, r₂.symm x₀) (exc r₁ r₂ E)
  omega

theorem image_esub (E : Finset (X × Y)) : (esub E x₀ y₀).image (fun e => (e.1.1, e.2.1)) = E.filter fun e => e.1 ≠ x₀ ∧ e.2 ≠ y₀ := by
  ext f
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨(mem_filter.1 he).2, e.1.2, e.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(⟨f.1, h2⟩, ⟨f.2, h3⟩), mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩

theorem esub_inj : Function.Injective fun e : {x // x ≠ x₀} × {y // y ≠ y₀} => (e.1.1, e.2.1) := fun e f q =>
  Prod.ext (Subtype.ext (congrArg Prod.fst q)) (Subtype.ext (congrArg Prod.snd q))

theorem card_esub_eq (E : Finset (X × Y)) : (esub E x₀ y₀).card = (E.filter fun e => e.1 ≠ x₀ ∧ e.2 ≠ y₀).card := by
  rw [← image_esub, card_image_of_injective _ esub_inj]

end

/-- **The sum of the conditional probabilities.** -/
theorem sum_given (hE : EdgeProb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℕ) (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (r₁ r₂ : Y ≃ X) (S E : Finset (X × Y)) (D q : ℕ), S.card = s → s + 2 ≤ Fintype.card X → (∀ x, (E.filter fun e => e.1 = x).card ≤ D) →
      (∀ y, (E.filter fun e => e.2 = y).card ≤ D) → (exc r₁ r₂ E).card ≤ q →
      |((Fintype.card X : ℝ) - s - 1) * ∑ e ∈ E \ S, ((pre r₁ r₂ (insert e S)).card : ℝ) - E.card * (pre r₁ r₂ S).card| ≤
        (C * D + q + 2 * s * (D + 1)) * (pre r₁ r₂ S).card := by
  obtain ⟨C, C0, H⟩ := hE
  refine ⟨C, C0, fun s => ?_⟩
  induction s with
  | zero =>
    intro X Y _ _ _ _ r₁ r₂ S E D q hS h2 hD _ hq
    obtain rfl : S = ∅ := card_eq_zero.1 hS
    have b := sum_base C0 r₁ r₂ E (by omega) (fun x y => H X Y r₁ r₂ x y (by omega)) hD hq
    rw [sdiff_empty, pre_empty, sum_congr rfl fun e _ => by rw [pre_one]]
    simp only [Nat.cast_zero, sub_zero, mul_zero, zero_mul, add_zero]
    exact b
  | succ s ih =>
    intro X Y _ _ _ _ r₁ r₂ S E D q hS h2 hD hD' hq
    by_cases zero : pre r₁ r₂ S = ∅
    · have z : ∀ e, (pre r₁ r₂ (insert e S)).card = 0 := by
        intro e
        rw [card_eq_zero, ← subset_empty, ← zero]
        intro σ hσ
        obtain ⟨a, b⟩ := mem_pre.1 hσ
        exact mem_pre.2 ⟨a, fun f hf => b f (mem_insert_of_mem hf)⟩
      simp [z, zero]
    obtain ⟨σ, hσ⟩ := nonempty_iff_ne_empty.2 zero
    have hσ := (mem_pre.1 hσ).2
    obtain ⟨⟨x₀, y₀⟩, h0⟩ : S.Nonempty := card_pos.1 (by omega)
    have cons : ∀ e ∈ S, (e.1 = x₀ ↔ e.2 = y₀) := by
      intro e he
      have h00 : σ x₀ = y₀ := hσ (x₀, y₀) h0
      rw [← hσ e he, ← h00]
      exact σ.injective.eq_iff.symm
    have two : 2 ≤ Fintype.card X := by omega
    have cS := card_pre (r₁ := r₁) (r₂ := r₂) two h0 cons
    have good : r₁ y₀ ≠ x₀ ∧ r₂ y₀ ≠ x₀ := by
      by_contra no
      rw [if_neg no, card_eq_zero] at cS
      exact zero cS
    rw [if_pos good] at cS
    -- the contracted sets
    have cS' : (esub S x₀ y₀).card = s := by
      rw [card_esub_eq]
      have : (S.filter fun e => e.1 ≠ x₀ ∧ e.2 ≠ y₀) = S.erase (x₀, y₀) := by
        ext e
        rw [mem_filter, mem_erase]
        constructor
        · rintro ⟨a, b, -⟩; exact ⟨fun q => b (congrArg Prod.fst q), a⟩
        · rintro ⟨a, b⟩
          have : e.1 ≠ x₀ := fun q => a (Prod.ext q ((cons e b).1 q))
          exact ⟨b, this, fun q => this ((cons e b).2 q)⟩
      rw [this, card_erase_of_mem h0, hS]; rfl
    have cE : E.card ≤ (esub E x₀ y₀).card + 2 * D := by
      rw [card_esub_eq, ← card_filter_add_card_filter_not (s := E) (fun e => e.1 ≠ x₀ ∧ e.2 ≠ y₀)]
      refine Nat.add_le_add_left ?_ _
      have : (E.filter fun e => ¬(e.1 ≠ x₀ ∧ e.2 ≠ y₀)) ⊆ (E.filter fun e => e.1 = x₀) ∪ E.filter fun e => e.2 = y₀ := by
        intro e he
        obtain ⟨a, b⟩ := mem_filter.1 he
        rw [not_and_or, not_not, not_not] at b
        exact mem_union.2 (b.imp (fun b => mem_filter.2 ⟨a, b⟩) fun b => mem_filter.2 ⟨a, b⟩)
      have h1 := (card_le_card this).trans (card_union_le _ _)
      have h2 := hD x₀
      have h3 := hD' y₀
      omega
    have cE' : (esub E x₀ y₀).card ≤ E.card := by rw [card_esub_eq]; exact card_le_card (filter_subset _ _)
    have dX : ∀ x : {x // x ≠ x₀}, ((esub E x₀ y₀).filter fun e => e.1 = x).card ≤ D := by
      intro x
      refine le_trans ?_ (hD x.1)
      refine card_le_card_of_injOn (fun e => (e.1.1, e.2.1)) (fun e he => ?_) esub_inj.injOn
      obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 he)
      exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 a).2, congrArg Subtype.val b⟩)
    have dY : ∀ y : {y // y ≠ y₀}, ((esub E x₀ y₀).filter fun e => e.2 = y).card ≤ D := by
      intro y
      refine le_trans ?_ (hD' y.1)
      refine card_le_card_of_injOn (fun e => (e.1.1, e.2.1)) (fun e he => ?_) esub_inj.injOn
      obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 he)
      exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 a).2, congrArg Subtype.val b⟩)
    have cX : Fintype.card {x // x ≠ x₀} = Fintype.card X - 1 := LongC.card_sub _
    have use := ih {x // x ≠ x₀} {y // y ≠ y₀} (rcon r₁ x₀ y₀) (rcon r₂ x₀ y₀) (esub S x₀ y₀) (esub E x₀ y₀) D (q + 2) cS'
      (by rw [cX]; omega) dX dY ((card_exc r₁ r₂ E).trans (by omega))
    -- the two sums are equal
    have sums : ∑ e ∈ E \ S, ((pre r₁ r₂ (insert e S)).card : ℝ) =
        ∑ e ∈ esub E x₀ y₀ \ esub S x₀ y₀, ((pre (rcon r₁ x₀ y₀) (rcon r₂ x₀ y₀) (insert e (esub S x₀ y₀))).card : ℝ) := by
      have part : ∑ e ∈ E \ S, ((pre r₁ r₂ (insert e S)).card : ℝ) = ∑ e ∈ (E \ S).filter (fun e => e.1 ≠ x₀ ∧ e.2 ≠ y₀), ((pre r₁ r₂ (insert e S)).card : ℝ) := by
        refine (sum_subset (filter_subset _ _) fun e he hn => ?_).symm
        rw [Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
        intro τ hτ
        have t := (mem_pre.1 hτ).2
        have t0 := t _ (mem_insert_of_mem h0)
        have t1 := t _ (mem_insert_self _ _)
        have : ¬(e.1 ≠ x₀ ∧ e.2 ≠ y₀) := fun q => hn (mem_filter.2 ⟨he, q⟩)
        rw [not_and_or, not_not, not_not] at this
        refine (mem_sdiff.1 he).2 ?_
        have eq : e = (x₀, y₀) := by
          rcases this with q | q
          · exact Prod.ext q (by rw [← t1, q]; exact t0)
          · exact Prod.ext (τ.injective (by rw [t1, q]; exact t0.symm)) q
        rw [eq]; exact h0
      rw [part]
      refine (sum_bij (fun e _ => (e.1.1, e.2.1)) (fun e he => ?_) (fun e _ f _ q => esub_inj q) (fun f hf => ?_) fun e he => ?_).symm
      · obtain ⟨a, b⟩ := mem_sdiff.1 he
        exact mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_filter.1 a).2, fun q => b (mem_filter.2 ⟨mem_univ _, q⟩)⟩, e.1.2, e.2.2⟩
      · obtain ⟨a, b, c⟩ := mem_filter.1 hf
        obtain ⟨a1, a2⟩ := mem_sdiff.1 a
        exact ⟨(⟨f.1, b⟩, ⟨f.2, c⟩), mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, a1⟩, fun q => a2 (mem_filter.1 q).2⟩, rfl⟩
      · have cons' : ∀ f ∈ insert (e.1.1, e.2.1) S, (f.1 = x₀ ↔ f.2 = y₀) := by
          intro f hf
          rcases mem_insert.1 hf with rfl | hf
          · exact ⟨fun q => absurd q e.1.2, fun q => absurd q e.2.2⟩
          · exact cons f hf
        rw [card_pre two (mem_insert_of_mem h0) cons', if_pos good]
        congr 3
        ext f
        unfold esub
        rw [mem_filter, mem_insert, mem_insert, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
        exact or_congr ⟨fun q => by rw [q], fun q => esub_inj q⟩ Iff.rfl
    rw [sums, cS]
    rw [cX, Nat.cast_sub (by omega), Nat.cast_one] at use
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((pre (rcon r₁ x₀ y₀) (rcon r₂ x₀ y₀) (esub S x₀ y₀)).card : ℝ) := ⟨_, rfl⟩
    have P0 : 0 ≤ P := by rw [hP]; exact Nat.cast_nonneg _
    rw [← hP] at use ⊢
    have l1 : (E.card : ℝ) ≤ (esub E x₀ y₀).card + 2 * D := by exact_mod_cast cE
    have l2 : ((esub E x₀ y₀).card : ℝ) ≤ E.card := by exact_mod_cast cE'
    generalize ∑ e ∈ esub E x₀ y₀ \ esub S x₀ y₀, ((pre (rcon r₁ x₀ y₀) (rcon r₂ x₀ y₀) (insert e (esub S x₀ y₀))).card : ℝ) = Z at use ⊢
    have m1 := mul_le_mul_of_nonneg_right l1 P0
    have m2 := mul_le_mul_of_nonneg_right l2 P0
    push_cast at use ⊢
    rw [abs_le] at use ⊢
    constructor <;> nlinarith [use.1, use.2]

end

end HamBip.Cross
