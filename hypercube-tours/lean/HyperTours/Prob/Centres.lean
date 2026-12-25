module

public import HyperTours.Layers

/-!
# Centres (article, Lemma 5.1), by a perfect code

Instead of a random walk, we decode `κ` blocks of coordinates by the Hamming code and average
over translations and cyclic shifts of the coordinates.
-/

@[expose] public section

open MeasureTheory Finset Filter

namespace HyperTours

namespace Centres

variable {d κ k : ℕ}

/-- Nonzero syndromes. -/
abbrev NZ (k : ℕ) := {b : Fin k → ZMod 2 // b ≠ 0}

/-- Flip the letters in `S`. -/
def flipS (S : Finset (Fin d)) (v : Cube d) : Cube d := fun c => if c ∈ S then !v c else v c

/-- Translation. -/
def add (v a : Cube d) : Cube d := fun c => xor (v c) (a c)

lemma add_add (v a : Cube d) : add (add v a) a = v := by
  funext c; unfold add; cases v c <;> cases a c <;> rfl

lemma add_flipS (S : Finset (Fin d)) (v a : Cube d) : add (flipS S v) a = flipS S (add v a) := by
  funext c; unfold add flipS; split_ifs <;> simp

lemma flipS_flipS (S : Finset (Fin d)) (v : Cube d) : flipS S (flipS S v) = v := by
  funext c; unfold flipS; split_ifs <;> simp

variable (ι : Fin κ × NZ k → Fin d)

/-- The syndrome of block `i`. -/
def syn (v : Cube d) (i : Fin κ) : Fin k → ZMod 2 :=
  ∑ b : NZ k, if v (ι (i, b)) = true then b.1 else 0

/-- The letters to flip in the blocks of `I`, the syndromes being `s`. -/
def mask (s : Fin κ → Fin k → ZMod 2) (I : Finset (Fin κ)) : Finset (Fin d) :=
  (univ.filter fun q : Fin κ × NZ k => q.1 ∈ I ∧ s q.1 = q.2.1).image ι

/-- The centre of `v`, for the translation `a`. -/
def cen (a v : Cube d) : Cube d := flipS (mask ι (syn ι (add v a)) univ) v

variable {ι}

lemma mem_mask (hι : Function.Injective ι) (s : Fin κ → Fin k → ZMod 2) (I : Finset (Fin κ))
    (i : Fin κ) (b : NZ k) : ι (i, b) ∈ mask ι s I ↔ i ∈ I ∧ s i = b.1 := by
  unfold mask
  rw [mem_image]
  constructor
  · rintro ⟨q, hq, h⟩
    rw [hι h] at hq
    exact (mem_filter.1 hq).2
  · exact fun h => ⟨(i, b), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

lemma vec_add_self (x : Fin k → ZMod 2) : x + x = 0 := by
  funext j; exact CharTwo.add_self_eq_zero (x j)

/-- Flipping the mask adds `s` to the syndrome. -/
lemma syn_flip_mask (hι : Function.Injective ι) (s : Fin κ → Fin k → ZMod 2)
    (I : Finset (Fin κ)) (v : Cube d) (i : Fin κ) :
    syn ι (flipS (mask ι s I) v) i = syn ι v i + if i ∈ I then s i else 0 := by
  unfold syn
  have h : ∀ b : NZ k, (if flipS (mask ι s I) v (ι (i, b)) = true then b.1 else 0)
      = (if v (ι (i, b)) = true then b.1 else 0) + (if i ∈ I ∧ s i = b.1 then b.1 else 0) := by
    intro b
    unfold flipS
    simp only [mem_mask hι]
    by_cases hc : i ∈ I ∧ s i = b.1
    · rw [if_pos hc, if_pos hc]
      cases v (ι (i, b)) <;> simp [vec_add_self]
    · rw [if_neg hc, if_neg hc, add_zero]
  rw [sum_congr rfl fun b _ => h b, sum_add_distrib]
  congr 1
  by_cases hi : i ∈ I
  · rw [if_pos hi]
    by_cases hs : s i = 0
    · rw [hs]
      refine sum_eq_zero fun b _ => ?_
      rw [if_neg]
      exact fun h => b.2 h.2.symm
    · rw [sum_eq_single (⟨s i, hs⟩ : NZ k)]
      · rw [if_pos ⟨hi, rfl⟩]
      · exact fun b _ hb => if_neg fun h => hb (Subtype.ext h.2.symm)
      · exact fun h => absurd (mem_univ _) h
  · rw [if_neg hi]
    exact sum_eq_zero fun b _ => if_neg fun h => hi h.1

/-- The syndrome of one block takes all its values equally often. -/
lemma sum_syn (hι : Function.Injective ι) (i : Fin κ) (F : (Fin k → ZMod 2) → ℝ) :
    (2:ℝ) ^ k * ∑ u : Cube d, F (syn ι u i) = 2 ^ d * ∑ b, F b := by
  have h : ∀ x : Fin k → ZMod 2, ∑ u : Cube d, F (syn ι u i) = ∑ u, F (syn ι u i + x) := by
    intro x
    set s : Fin κ → Fin k → ZMod 2 := fun _ => x
    have hb : Function.Bijective (flipS (mask ι s univ) : Cube d → Cube d) :=
      Function.Involutive.bijective (flipS_flipS _)
    refine (Fintype.sum_bijective _ hb (fun u => F (syn ι u i + x)) (fun u => F (syn ι u i))
      fun u => ?_).symm
    rw [syn_flip_mask hι, if_pos (mem_univ _)]
  have h2 : ∑ x : Fin k → ZMod 2, ∑ u : Cube d, F (syn ι u i + x)
      = ∑ _u : Cube d, ∑ b, F b := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => Fintype.sum_equiv (Equiv.addLeft (syn ι u i)) _ _ fun _ => rfl
  rw [← sum_congr rfl fun x _ => h x] at h2
  rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul] at h2
  simpa using h2

/-- There are few centres. -/
lemma card_image_cen (hι : Function.Injective ι) (a : Cube d) :
    #(univ.image (cen ι a)) * 2 ^ (k * κ) ≤ 2 ^ d := by
  set C : Finset (Cube d) := univ.filter fun c => ∀ i, syn ι c i = 0 with hC
  have h1 : #(univ.image (cen ι a)) ≤ #C := by
    refine card_le_card_of_injOn (fun w => add w a) (fun w hw => ?_) fun x _ y _ h => ?_
    · rw [mem_coe, mem_image] at hw
      obtain ⟨v, -, rfl⟩ := hw
      rw [mem_coe, hC, mem_filter]
      refine ⟨mem_univ _, fun i => ?_⟩
      beta_reduce
      unfold cen
      rw [add_flipS, syn_flip_mask hι, if_pos (mem_univ _)]
      exact vec_add_self _
    · have := congrArg (fun w => add w a) h
      simpa only [add_add] using this
  have h2 : #(C ×ˢ (univ : Finset (Fin κ → Fin k → ZMod 2))) ≤ #(univ : Finset (Cube d)) := by
    refine card_le_card_of_injOn (fun q => flipS (mask ι q.2 univ) q.1)
      (fun _ _ => mem_univ _) fun q hq r hr h => ?_
    rw [mem_coe, mem_product] at hq hr
    have hs : q.2 = r.2 := by
      funext i
      have := congrArg (fun w => syn ι w i) h
      simp only [syn_flip_mask hι, if_pos (mem_univ _), (mem_filter.1 hq.1).2 i,
        (mem_filter.1 hr.1).2 i, zero_add] at this
      exact this
    refine Prod.ext ?_ hs
    have := congrArg (flipS (mask ι q.2 univ)) h
    rw [flipS_flipS, hs, flipS_flipS] at this
    exact this
  rw [card_product, card_univ, card_univ] at h2
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_bool] at h2
  rw [← pow_mul] at h2
  exact (Nat.mul_le_mul_right _ h1).trans h2

/-- The total variation of `f` in direction `c`. -/
def dirSum (f : Cube d → ℝ) (c : Fin d) : ℝ := ∑ x, |f x - f (flipS {c} x)|

lemma dirSum_nonneg (f : Cube d → ℝ) (c : Fin d) : 0 ≤ dirSum f c :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- The path from `v` to its centre, one block after the other. -/
lemma dist_le (hι : Function.Injective ι) (f : Cube d → ℝ) (s : Fin κ → Fin k → ZMod 2)
    (I : Finset (Fin κ)) :
    ∑ v, |f v - f (flipS (mask ι s I) v)|
      ≤ ∑ i ∈ I, ∑ b : NZ k, if s i = b.1 then dirSum f (ι (i, b)) else 0 := by
  induction I using Finset.induction with
  | empty =>
    have h : mask ι s ∅ = ∅ := by simp [mask]
    rw [h]
    have : ∀ v : Cube d, flipS ∅ v = v := fun v => by funext c; simp [flipS]
    simp [this]
  | insert i I hi ih =>
    rw [sum_insert hi]
    by_cases hs : s i = 0
    · have h : mask ι s (insert i I) = mask ι s I := by
        unfold mask
        congr 1
        refine filter_congr fun q _ => ?_
        rw [mem_insert]
        constructor
        · rintro ⟨h | h, h'⟩
          · rw [h, hs] at h'; exact absurd h'.symm q.2.2
          · exact ⟨h, h'⟩
        · exact fun h => ⟨Or.inr h.1, h.2⟩
      rw [h]
      refine ih.trans (le_add_of_nonneg_left (sum_nonneg fun b _ => ?_))
      split_ifs
      exacts [dirSum_nonneg _ _, le_rfl]
    · set b : NZ k := ⟨s i, hs⟩ with hb
      have hcomp : ∀ v : Cube d, flipS (mask ι s (insert i I)) v
          = flipS {ι (i, b)} (flipS (mask ι s I) v) := by
        intro v
        have hnot : ι (i, b) ∉ mask ι s I := by
          rw [mem_mask hι]; exact fun h => hi h.1
        have hins : mask ι s (insert i I) = insert (ι (i, b)) (mask ι s I) := by
          unfold mask
          rw [← image_insert]
          congr 1
          ext q
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · rintro ⟨h | h, h'⟩
            · left
              refine Prod.ext h (Subtype.ext ?_)
              rw [← h', h]
            · exact Or.inr ⟨h, h'⟩
          · rintro (rfl | h)
            · exact ⟨Or.inl rfl, rfl⟩
            · exact ⟨Or.inr h.1, h.2⟩
        rw [hins]
        funext c
        unfold flipS
        simp only [mem_insert, mem_singleton]
        by_cases hc : c = ι (i, b)
        · subst hc; simp [hnot]
        · simp [hc]
      have hstep : ∑ v, |f (flipS (mask ι s I) v) - f (flipS (mask ι s (insert i I)) v)|
          = dirSum f (ι (i, b)) := by
        simp only [hcomp]
        exact Fintype.sum_bijective _ (Function.Involutive.bijective (flipS_flipS _)) _ _
          fun v => rfl
      have hsum : (∑ b' : NZ k, if s i = b'.1 then dirSum f (ι (i, b')) else 0)
          = dirSum f (ι (i, b)) := by
        rw [sum_eq_single b]
        · rw [if_pos rfl]
        · exact fun b' _ h => if_neg fun e => h (Subtype.ext e.symm)
        · exact fun h => absurd (mem_univ _) h
      rw [hsum, add_comm, ← hstep]
      refine le_trans ?_ (add_le_add ih le_rfl)
      rw [← sum_add_distrib]
      exact sum_le_sum fun v _ => abs_sub_le _ _ _

/-- Average over the translations. -/
lemma sum_dist_le (hι : Function.Injective ι) (f : Cube d → ℝ) :
    ∑ a, ∑ v, |f v - f (cen ι a v)|
      ≤ ∑ u : Cube d, ∑ i, ∑ b : NZ k,
          if syn ι u i = b.1 then dirSum f (ι (i, b)) else 0 := by
  have h1 : ∑ a, ∑ v, |f v - f (cen ι a v)|
      = ∑ v, ∑ u, |f v - f (flipS (mask ι (syn ι u) univ) v)| := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have hb : Function.Bijective (add v) :=
      Function.Involutive.bijective (f := add v) fun a => by
        funext c; unfold add; cases v c <;> cases a c <;> rfl
    exact Fintype.sum_bijective _ hb _ _ fun a => rfl
  rw [h1, sum_comm]
  exact sum_le_sum fun u _ => dist_le hι f _ _

end Centres

open Centres in
/-- **Lemma 5.1.** A finite family of maps with few images which move the values of any
function, on the average, at most `4 κ` times its mean gradient. -/
theorem exists_centres (κ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (π : T → Cube d → Cube d),
      (∀ t, (#(univ.image (π t)) : ℝ) ≤ C * 2 ^ d * (d : ℝ) ^ (-(κ:ℝ))) ∧
      ∀ f : Cube d → ℝ, ∑ t, ∑ v, |f v - f (π t v)|
        ≤ Fintype.card T * (4 * κ * (esum d (fun x y => |f x - f y|) / d)) := by
  refine ⟨(2 * κ + 2 : ℝ) ^ κ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * κ + 2)] with d hd
  have hd0 : 0 < d := by omega
  haveI : NeZero d := ⟨hd0.ne'⟩
  set q := d / (κ + 1) with hq
  have hq0 : q ≠ 0 := by
    have : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    omega
  set k := Nat.log 2 q with hk
  have hk1 : 2 ^ k ≤ q := Nat.pow_log_le_self 2 hq0
  have hk2 : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two q
  have hcard : Fintype.card (Fin κ × NZ k) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have h1 : Fintype.card (NZ k) ≤ 2 ^ k := by
      refine (Fintype.card_subtype_le _).trans_eq ?_
      simp [ZMod.card]
    have h2 : κ * q ≤ d := (Nat.mul_le_mul_right _ (Nat.le_succ κ)).trans (Nat.mul_div_le d _)
    exact (Nat.mul_le_mul_left _ (h1.trans hk1)).trans h2
  obtain ⟨ι₀⟩ := Function.Embedding.nonempty_of_card_le hcard
  set ι : Fin d → Fin κ × NZ k → Fin d := fun t p => ι₀ p + t with hι
  have hinj : ∀ t, Function.Injective (ι t) := fun t x y h => ι₀.injective (add_right_cancel h)
  refine ⟨Fin d × Cube d, inferInstance, inferInstance, fun t => cen (ι t.1) t.2, fun t => ?_,
    fun f => ?_⟩
  · have h1 : (#(univ.image (cen (ι t.1) t.2)) : ℝ) * ((2:ℝ) ^ k) ^ κ ≤ 2 ^ d := by
      rw [← pow_mul]
      exact_mod_cast card_image_cen (hinj t.1) t.2
    have h2 : (d:ℝ) ≤ (2 * κ + 2) * 2 ^ k := by
      have h3 : d ≤ (κ + 1) * (q + 1) := (Nat.lt_mul_div_succ d (Nat.succ_pos κ)).le
      have h4 : q + 1 ≤ 2 * 2 ^ k := by rw [pow_succ] at hk2; omega
      have h5 : d ≤ (2 * κ + 2) * 2 ^ k := by
        refine h3.trans ((Nat.mul_le_mul_left _ h4).trans_eq ?_); ring
      exact_mod_cast h5
    have hdR : (0:ℝ) < d := by exact_mod_cast hd0
    rw [Real.rpow_neg hdR.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hdR _)]
    have h6 : (d:ℝ) ^ κ ≤ (2 * κ + 2) ^ κ * ((2:ℝ) ^ k) ^ κ := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hdR.le h2 _
    refine (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · set G : Fin d → ℝ := dirSum f with hG
    have hG0 : ∀ c, 0 ≤ G c := dirSum_nonneg f
    have hpow : (0:ℝ) < 2 ^ k := by positivity
    have hone : ∀ t : Fin d, ∑ a, ∑ v, |f v - f (cen (ι t) a v)|
        ≤ 2 ^ d / 2 ^ k * ∑ i, ∑ b : NZ k, G (ι t (i, b)) := by
      intro t
      refine (sum_dist_le (hinj t) f).trans (le_of_eq ?_)
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have h := sum_syn (hinj t) i (fun x => ∑ b : NZ k, if x = b.1 then G (ι t (i, b)) else 0)
      have h2 : ∑ x : Fin k → ZMod 2, ∑ b : NZ k, (if x = b.1 then G (ι t (i, b)) else 0)
          = ∑ b : NZ k, G (ι t (i, b)) := by
        rw [sum_comm]
        exact sum_congr rfl fun b _ => by rw [sum_ite_eq' univ b.1, if_pos (mem_univ _)]
      rw [h2] at h
      rw [div_mul_eq_mul_div, eq_div_iff hpow.ne', mul_comm, h]
    have hshift : ∀ p : Fin κ × NZ k, ∑ t, G (ι t p) = ∑ c, G c := fun p =>
      Fintype.sum_equiv (Equiv.addLeft (ι₀ p)) _ _ fun _ => rfl
    have htot : ∑ c, G c = 2 * esum d (fun x y => |f x - f y|) := by
      unfold esum
      rw [hG]
      unfold dirSum
      have hflip : ∀ (c : Fin d) (x : Cube d), flipS {c} x = flipAt c x := by
        intro c x
        funext j
        unfold flipS flipAt
        by_cases h : j = c
        · subst h; simp
        · simp [h]
      simp only [hflip]
      rw [sum_comm, two_mul]
      rw [← sum_filter_add_sum_filter_not univ (isEvenV (d := d))]
      congr 1
      have hpar : ∀ (i : Fin d) (x : Cube d), isEvenV (flipAt i x) ↔ ¬ isEvenV x := by
        intro i x
        unfold isEvenV
        have hset : #{j | flipAt i x j = true}
            = if x i = true then #{j | x j = true} - 1 else #{j | x j = true} + 1 := by
          split_ifs with h
          · have : ({j | flipAt i x j = true} : Finset (Fin d))
                = ({j | x j = true} : Finset (Fin d)).erase i := by
              ext j
              by_cases hj : j = i
              · subst hj; simp [flipAt, h]
              · have e : flipAt i x j = x j := Function.update_of_ne hj _ _
                simp [mem_filter, hj, e]
            rw [this, card_erase_of_mem (by simpa using h)]
          · have : ({j | flipAt i x j = true} : Finset (Fin d))
                = insert i ({j | x j = true} : Finset (Fin d)) := by
              ext j
              by_cases hj : j = i
              · subst hj; simp [flipAt, h]
              · have e : flipAt i x j = x j := Function.update_of_ne hj _ _
                simp [mem_filter, hj, e]
            rw [this, card_insert_of_notMem (by simpa using h)]
        rw [hset]
        split_ifs with h
        · have : 1 ≤ #{j | x j = true} := card_pos.2 ⟨i, by simpa using h⟩
          rw [Nat.even_sub this]; simp
        · rw [Nat.even_add_one]
      have hinv : ∀ (i : Fin d) (x : Cube d), flipAt i (flipAt i x) = x := by
        intro i x; funext j
        unfold flipAt
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      -- the odd ends are the images of the even ends
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      refine sum_bij' (fun x _ => flipAt i x) (fun x _ => flipAt i x) (fun x hx => ?_)
        (fun x hx => ?_) (fun x _ => hinv i x) (fun x _ => hinv i x) fun x _ => ?_
      · rw [mem_filter] at hx ⊢
        exact ⟨mem_univ _, (hpar i x).2 hx.2⟩
      · rw [mem_filter] at hx ⊢
        exact ⟨mem_univ _, fun h => (hpar i x).1 h hx.2⟩
      · change |f x - f (flipAt i x)| = |f (flipAt i x) - f (flipAt i (flipAt i x))|
        rw [hinv, abs_sub_comm]
    have hall : ∑ t : Fin d, ∑ a, ∑ v, |f v - f (cen (ι t) a v)| ≤ 2 ^ d * κ * ∑ c, G c := by
      refine (sum_le_sum fun t _ => hone t).trans ?_
      rw [← mul_sum, sum_comm]
      have h3 : ∑ i : Fin κ, ∑ t : Fin d, ∑ b : NZ k, G (ι t (i, b))
          ≤ κ * (2 ^ k * ∑ c, G c) := by
        have h4 : ∀ i : Fin κ, ∑ t : Fin d, ∑ b : NZ k, G (ι t (i, b)) ≤ 2 ^ k * ∑ c, G c := by
          intro i
          rw [sum_comm, sum_congr rfl fun b _ => hshift (i, b), sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun c _ => hG0 c)
          have : Fintype.card (NZ k) ≤ 2 ^ k := by
            refine (Fintype.card_subtype_le _).trans_eq ?_
            simp [ZMod.card]
          exact_mod_cast this
        refine (sum_le_sum fun i _ => h4 i).trans_eq ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      field_simp
    rw [Fintype.sum_prod_type]
    refine hall.trans ?_
    rw [htot, Fintype.card_prod, Fintype.card_fin]
    have hdR : (0:ℝ) < d := by exact_mod_cast hd0
    have : Fintype.card (Cube d) = 2 ^ d := by simp
    rw [this]; push_cast
    have h0 : 0 ≤ esum d (fun x y => |f x - f y|) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have h1 : (d:ℝ) * 2 ^ d * (4 * κ * (esum d (fun x y => |f x - f y|) / d))
        = 2 ^ d * κ * (4 * esum d (fun x y => |f x - f y|)) := by field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end HyperTours
