module

public import Resolutions.Cover
public import Resolutions.Basic

/-!
# From bit masks to resolutions

The points, the lines and the parallel classes are given by bit masks. The list of the parallel classes is complete if its length is the
number computed by `ec`; then `ec` counts the resolutions.
-/

@[expose] public section

namespace Resolutions

open Finset

/-! ## From masks to resolutions -/

/-- The elements of a mask, below `b`. -/
def bits (b k : ℕ) : Finset ℕ := (range b).filter fun i => k.testBit i = true

theorem mem_bits {b k i : ℕ} : i ∈ bits b k ↔ i < b ∧ k.testBit i = true := by unfold bits; rw [mem_filter, mem_range]

/-- `pt 0, …, pt (a-1)` are the points, `ln 0, …, ln (b-1)` the blocks, `lm i` is the mask of `ln i`, and `Sm` is a list of masks of
sets of blocks which cover each point once. -/
structure Coded {W : Type} [DecidableEq W] (V : Finset W) (E : Finset (Finset W)) (a b : ℕ) (pt : ℕ → W) (lm : ℕ → ℕ)
    (Sm : List ℕ) : Prop where
  pts : V = (range a).image pt
  inj : ∀ i < a, ∀ j < a, pt i = pt j → i = j
  lines : E = (range b).image fun i => (bits a (lm i)).image pt
  lm_ok : ∀ i < b, lm i < 2 ^ a ∧ lm i ≠ 0
  lm_inj : ∀ i < b, ∀ j < b, lm i = lm j → i = j
  nd : Sm.Nodup
  Sm_ok : ∀ k ∈ Sm, k < 2 ^ b ∧ k ≠ 0
  cov : ∀ k ∈ Sm, ∀ j < a, ((List.range b).filter fun i => k.testBit i && (lm i).testBit j).length = 1

namespace Coded

variable {W : Type} [DecidableEq W] {V : Finset W} {E : Finset (Finset W)} {a b : ℕ} {pt : ℕ → W} {lm : ℕ → ℕ} {Sm : List ℕ}
  (H : Coded V E a b pt lm Sm)

/-- The block number `i`. -/
def ln (a : ℕ) (pt : ℕ → W) (lm : ℕ → ℕ) (i : ℕ) : Finset W := (bits a (lm i)).image pt

/-- The class with the mask `k`. -/
def cl (a b : ℕ) (pt : ℕ → W) (lm : ℕ → ℕ) (k : ℕ) : Finset (Finset W) := (bits b k).image (ln a pt lm)

include H

theorem mem_ln {i j : ℕ} (hj : j < a) : pt j ∈ ln a pt lm i ↔ (lm i).testBit j = true := by
  unfold ln
  rw [mem_image]
  constructor
  · rintro ⟨j', h1, h2⟩
    obtain ⟨h3, h4⟩ := mem_bits.1 h1
    rwa [H.inj j' h3 j hj h2] at h4
  · exact fun h => ⟨j, mem_bits.2 ⟨hj, h⟩, rfl⟩

theorem ln_inj {i i' : ℕ} (hi : i < b) (hi' : i' < b) (h : ln a pt lm i = ln a pt lm i') : i = i' := by
  refine H.lm_inj i hi i' hi' (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < a
  · have h1 := H.mem_ln (i := i) hj
    have h2 := H.mem_ln (i := i') hj
    rw [h] at h1
    exact Bool.eq_iff_iff.2 (h1.symm.trans h2)
  · have big : ∀ i < b, (lm i).testBit j = false := fun i hi =>
      Nat.testBit_lt_two_pow ((H.lm_ok i hi).1.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))
    rw [big i hi, big i' hi']

theorem mem_E {t : Finset W} : t ∈ E ↔ ∃ i < b, ln a pt lm i = t := by
  rw [H.lines, mem_image]
  simp only [mem_range]; rfl

theorem mem_V {v : W} : v ∈ V ↔ ∃ j < a, pt j = v := by rw [H.pts, mem_image]; simp only [mem_range]

theorem mem_cl {k i : ℕ} (hi : i < b) : ln a pt lm i ∈ cl a b pt lm k ↔ k.testBit i = true := by
  unfold cl
  rw [mem_image]
  constructor
  · rintro ⟨i', h1, h2⟩
    obtain ⟨h3, h4⟩ := mem_bits.1 h1
    rwa [H.ln_inj h3 hi h2] at h4
  · exact fun h => ⟨i, mem_bits.2 ⟨hi, h⟩, rfl⟩

theorem cl_inj {k k' : ℕ} (hk : k ∈ Sm) (hk' : k' ∈ Sm) (h : cl a b pt lm k = cl a b pt lm k') : k = k' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < b
  · have h1 := H.mem_cl (k := k) hi
    have h2 := H.mem_cl (k := k') hi
    rw [h] at h1
    exact Bool.eq_iff_iff.2 (h1.symm.trans h2)
  · have big : ∀ k ∈ Sm, k.testBit i = false := fun k hk =>
      Nat.testBit_lt_two_pow ((H.Sm_ok k hk).1.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))
    rw [big k hk, big k' hk']

/-- The sets of blocks which cover each point once, as sets of numbers. -/
def Ex (a b : ℕ) (lm : ℕ → ℕ) (s : Finset ℕ) : Prop := s ⊆ range b ∧ ∀ j < a, ∃! i, i ∈ s ∧ (lm i).testBit j = true

omit H in
theorem unique_of_length {b : ℕ} {p : ℕ → Bool} (h : ((List.range b).filter p).length = 1) : ∃! i, i < b ∧ p i = true := by
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.1 h
  have key : ∀ x, (x < b ∧ p x = true) ↔ x = i := fun x => by
    rw [← List.mem_range, ← List.mem_filter, hi, List.mem_singleton]
  exact ⟨i, (key i).2 rfl, fun y hy => (key y).1 hy⟩

theorem ex_bits {k : ℕ} (hk : k ∈ Sm) : Ex a b lm (bits b k) := by
  refine ⟨filter_subset _ _, fun j hj => ?_⟩
  obtain ⟨i, ⟨h1, h2⟩, un⟩ := unique_of_length (H.cov k hk j hj)
  rw [Bool.and_eq_true] at h2
  refine ⟨i, ⟨mem_bits.2 ⟨h1, h2.1⟩, h2.2⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  obtain ⟨h3, h4⟩ := mem_bits.1 hy
  exact un y ⟨h3, by rw [h4, hy']; rfl⟩

/-- The list `Sm` is complete if it has the right length. -/
theorem complete (hc : ec (fun i j => bit (lm i) j) (fun i i' => dis (lm i) (lm i')) (a + 1) (List.range a) (List.range b) = Sm.length)
    {s : Finset ℕ} (hs : Ex a b lm s) : ∃ k ∈ Sm, bits b k = s := by
  classical
  have h1 := ec_eq (m := fun i j => bit (lm i) j) (d := fun i i' => dis (lm i) (lm i')) (List.range a) (a + 1) (List.range a)
    (List.range b) (by simp) List.nodup_range
    (fun i hi i' _ => dis_iff (H.lm_ok i (List.mem_range.1 hi)).1) (fun _ h => h) (fun i hi => by
      obtain ⟨hl, h0⟩ := H.lm_ok i (List.mem_range.1 hi)
      obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero h0
      refine ⟨q, List.mem_range.2 ?_, hq⟩
      by_contra hN
      have := Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hN)))
      rw [this] at hq
      exact absurd hq (by simp)) fun _ _ _ hq _ => hq
  rw [hc] at h1
  set A := (List.range b).toFinset.powerset.filter (Cov (fun i j => bit (lm i) j) (List.range a)) with hA
  have mA : ∀ s, s ∈ A ↔ Ex a b lm s := by
    intro s
    rw [hA, mem_filter, mem_powerset, List.toFinset_range]
    exact and_congr_right fun _ => ⟨fun h p hp => h p (List.mem_range.2 hp), fun h p hp => h p (List.mem_range.1 hp)⟩
  have sub : Sm.toFinset.image (bits b) ⊆ A := fun s hs => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hs
    exact (mA _).2 (H.ex_bits (List.mem_toFinset.1 hk))
  have inj : Set.InjOn (bits b) (Sm.toFinset : Set ℕ) := fun k hk k' hk' e =>
    H.cl_inj (List.mem_toFinset.1 (mem_coe.1 hk)) (List.mem_toFinset.1 (mem_coe.1 hk')) (by unfold cl; rw [e])
  have eq := eq_of_subset_of_card_le sub (by rw [h1, card_image_of_injOn inj, List.toFinset_card_of_nodup H.nd])
  have : s ∈ Sm.toFinset.image (bits b) := eq ▸ (mA s).2 hs
  obtain ⟨k, hk, e⟩ := mem_image.1 this
  exact ⟨k, List.mem_toFinset.1 hk, e⟩

/-- A class: a set of blocks which covers each point exactly once. -/
theorem class_iff (hc : ec (fun i j => bit (lm i) j) (fun i i' => dis (lm i) (lm i')) (a + 1) (List.range a) (List.range b) = Sm.length)
    {C : Finset (Finset W)} : (C ⊆ E ∧ ∀ v ∈ V, ∃! t, t ∈ C ∧ v ∈ t) ↔ ∃ k ∈ Sm, cl a b pt lm k = C := by
  constructor
  · rintro ⟨hC, cov⟩
    set s := (range b).filter fun i => ln a pt lm i ∈ C with hs
    have ms : ∀ i, i ∈ s ↔ i < b ∧ ln a pt lm i ∈ C := fun i => by rw [hs, mem_filter, mem_range]
    have ex : Ex a b lm s := by
      refine ⟨filter_subset _ _, fun j hj => ?_⟩
      obtain ⟨t, ⟨h1, h2⟩, un⟩ := cov (pt j) (H.mem_V.2 ⟨j, hj, rfl⟩)
      obtain ⟨i, hi, rfl⟩ := H.mem_E.1 (hC h1)
      refine ⟨i, ⟨(ms i).2 ⟨hi, h1⟩, (H.mem_ln hj).1 h2⟩, ?_⟩
      rintro y ⟨hy, hy'⟩
      obtain ⟨h3, h4⟩ := (ms y).1 hy
      exact H.ln_inj h3 hi (un _ ⟨h4, (H.mem_ln hj).2 hy'⟩)
    obtain ⟨k, hk, e⟩ := H.complete hc ex
    refine ⟨k, hk, ?_⟩
    ext t
    unfold cl
    rw [e, mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ((ms i).1 hi).2
    · intro ht
      obtain ⟨i, hi, rfl⟩ := H.mem_E.1 (hC ht)
      exact ⟨i, (ms i).2 ⟨hi, ht⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun t ht => ?_, fun v hv => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
      exact H.mem_E.2 ⟨i, (mem_bits.1 hi).1, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := H.mem_V.1 hv
      obtain ⟨i, ⟨h1, h2⟩, un⟩ := (H.ex_bits hk).2 j hj
      refine ⟨ln a pt lm i, ⟨mem_image_of_mem _ h1, (H.mem_ln hj).2 h2⟩, ?_⟩
      rintro t ⟨ht, ht'⟩
      obtain ⟨i', hi', rfl⟩ := mem_image.1 ht
      rw [un i' ⟨hi', (H.mem_ln hj).1 ht'⟩]

/-- **The number of parallel classes.** -/
theorem numClasses_eq
    (hc : ec (fun i j => bit (lm i) j) (fun i i' => dis (lm i) (lm i')) (a + 1) (List.range a) (List.range b) = Sm.length) :
    Nat.card {C : Finset (Finset W) // C ⊆ E ∧ ∀ v ∈ V, ∃! t, t ∈ C ∧ v ∈ t} = Sm.length := by
  classical
  rw [← List.toFinset_card_of_nodup H.nd, ← card_image_of_injOn (f := cl a b pt lm) fun k hk k' hk' e =>
    H.cl_inj (List.mem_toFinset.1 (mem_coe.1 hk)) (List.mem_toFinset.1 (mem_coe.1 hk')) e]
  refine Nat.subtype_card _ fun C => ?_
  rw [H.class_iff hc, mem_image]
  simp only [List.mem_toFinset]

/-- **The number of resolutions.** -/
theorem numResolutions_eq
    (hc : ec (fun i j => bit (lm i) j) (fun i i' => dis (lm i) (lm i')) (a + 1) (List.range a) (List.range b) = Sm.length) {r : ℕ}
    (hr : ec bit dis (b + 1) (List.range b) Sm = r) : numResolutions V E = r := by
  classical
  set 𝓒 := Sm.toFinset.powerset.filter fun Q => ∀ i < b, ∃! k, k ∈ Q ∧ k.testBit i = true with h𝓒
  have m𝓒 : ∀ Q, Q ∈ 𝓒 ↔ Q ⊆ Sm.toFinset ∧ ∀ i < b, ∃! k, k ∈ Q ∧ k.testBit i = true := fun Q => by
    rw [h𝓒, mem_filter, mem_powerset]
  rw [← card_covers b Sm H.nd H.Sm_ok hr 𝓒 m𝓒]
  have inj : Set.InjOn (cl a b pt lm) (Sm.toFinset : Set ℕ) := fun k hk k' hk' e =>
    H.cl_inj (List.mem_toFinset.1 (mem_coe.1 hk)) (List.mem_toFinset.1 (mem_coe.1 hk')) e
  have inj2 : Set.InjOn (fun Q : Finset ℕ => Q.image (cl a b pt lm)) (𝓒 : Set (Finset ℕ)) := by
    intro Q hQ Q' hQ' e
    have s1 := ((m𝓒 Q).1 (mem_coe.1 hQ)).1
    have s2 := ((m𝓒 Q').1 (mem_coe.1 hQ')).1
    have e : Q.image (cl a b pt lm) = Q'.image (cl a b pt lm) := e
    ext k
    constructor
    · intro hk
      obtain ⟨k', hk', e'⟩ := mem_image.1 (e ▸ mem_image_of_mem _ hk)
      rwa [← inj (mem_coe.2 (s2 hk')) (mem_coe.2 (s1 hk)) e']
    · intro hk
      obtain ⟨k', hk', e'⟩ := mem_image.1 (e.symm ▸ mem_image_of_mem (cl a b pt lm) hk)
      rwa [← inj (mem_coe.2 (s1 hk')) (mem_coe.2 (s2 hk)) e']
  rw [← card_image_of_injOn inj2]
  refine Nat.subtype_card _ fun P => ?_
  rw [mem_image]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨s1, cov⟩ := (m𝓒 Q).1 hQ
    refine ⟨fun C hC => ?_, fun t ht => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hC
      exact (H.class_iff hc).2 ⟨k, List.mem_toFinset.1 (s1 hk), rfl⟩
    · obtain ⟨i, hi, rfl⟩ := H.mem_E.1 ht
      obtain ⟨k, ⟨h1, h2⟩, un⟩ := cov i hi
      refine ⟨cl a b pt lm k, ⟨mem_image_of_mem _ h1, (H.mem_cl hi).2 h2⟩, ?_⟩
      rintro C ⟨hC, hC'⟩
      obtain ⟨k', hk', rfl⟩ := mem_image.1 hC
      rw [un k' ⟨hk', (H.mem_cl hi).1 hC'⟩]
  · rintro ⟨h1, h2⟩
    have eP : (Sm.toFinset.filter fun k => cl a b pt lm k ∈ P).image (cl a b pt lm) = P := by
      ext C
      rw [mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact (mem_filter.1 hk).2
      · intro hC
        obtain ⟨k, hk, rfl⟩ := (H.class_iff hc).1 (h1 C hC)
        exact ⟨k, mem_filter.2 ⟨List.mem_toFinset.2 hk, hC⟩, rfl⟩
    refine ⟨_, (m𝓒 _).2 ⟨filter_subset _ _, fun i hi => ?_⟩, eP⟩
    obtain ⟨C, ⟨hC, hi'⟩, un⟩ := h2 _ (H.mem_E.2 ⟨i, hi, rfl⟩)
    obtain ⟨k, hk, rfl⟩ := (H.class_iff hc).1 (h1 C hC)
    refine ⟨k, ⟨mem_filter.2 ⟨List.mem_toFinset.2 hk, hC⟩, (H.mem_cl hi).1 hi'⟩, ?_⟩
    rintro k' ⟨hk', hb⟩
    obtain ⟨h3, h4⟩ := mem_filter.1 hk'
    exact H.cl_inj (List.mem_toFinset.1 h3) hk (un _ ⟨h4, (H.mem_cl hi).2 hb⟩)

end Coded

end Resolutions
