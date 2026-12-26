module

public import Schedules.LotD2
public import Schedules.LotFTransfer

/-!
# Lot D: theorem 4, second part
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Sequential
open scoped Topology

variable {N T K : ℕ}

/-- The classes of the colours of `C`. -/
def classes (K : ℕ) {D : ℕ} (C : Finset (Fin D)) : Finset ℕ := C.image fun c : Fin D => c.val % K

open scoped Classical in
/-- The vertex sets carrying a sub-factorization of order 4 with colours in the classes `J`. -/
noncomputable def Zset (K : ℕ) (F : Fin (N - 1) → Perm (Fin N)) (J : Finset ℕ) : Finset (Finset (Fin N)) :=
  (univ.powersetCard 4).filter fun W => ∃ C, IsSubfactorization F W C ∧ classes K C = J

theorem sub_unique {F : Fin (N - 1) → Perm (Fin N)} (hF : IsOneFactorization F) {W : Finset (Fin N)} (W4 : W.card = 4)
    {C C' : Finset (Fin (N - 1))} (h : IsSubfactorization F W C) (h' : IsSubfactorization F W C') : C = C' := by
  have key : ∀ C C' : Finset (Fin (N - 1)), IsSubfactorization F W C → IsSubfactorization F W C' → C' ⊆ C := by
    intro C C' h h' c hc
    obtain ⟨v, hv⟩ : W.Nonempty := card_pos.1 (by omega)
    have C3 : C.card = 3 := by have := h.1; omega
    have im : C.image (fun d => F d v) = W.erase v := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
        exact mem_erase.2 ⟨(hF.1 d).1 v, h.2 d hd v hv⟩
      · rw [card_erase_of_mem hv, W4, card_image_of_injOn, C3]
        intro a _ b _ (e : F a v = F b v)
        obtain ⟨_, _, u⟩ := hF.2 v (F a v) ((hF.1 a).1 v).symm
        exact (u a rfl).trans (u b e.symm).symm
    have m : F c v ∈ W.erase v := mem_erase.2 ⟨(hF.1 c).1 v, h'.2 c hc v hv⟩
    rw [← im] at m
    obtain ⟨d, hd, e⟩ := mem_image.1 m
    obtain ⟨_, _, u⟩ := hF.2 v (F c v) ((hF.1 c).1 v).symm
    rwa [(u c rfl).trans (u d e).symm]
  exact Subset.antisymm (key C' C h' h) (key C C' h h')

theorem sum_Z (K : ℕ) (hK : 0 < K) {F : Fin (N - 1) → Perm (Fin N)} (hF : IsOneFactorization F) :
    subOfOrderFour F = ∑ J ∈ (range K).powerset, (Zset K F J).card := by
  classical
  set S := (univ.powersetCard 4).filter fun W : Finset (Fin N) => ∃ C, IsSubfactorization F W C with hS
  set f : Finset (Fin N) → Finset ℕ := fun W =>
    if h : ∃ C, IsSubfactorization F W C then classes K h.choose else ∅ with hf
  have maps : ∀ W ∈ S, f W ∈ (range K).powerset := by
    intro W hW
    have h := (mem_filter.1 hW).2
    simp only [hf, dif_pos h]
    refine mem_powerset.2 fun x hx => ?_
    obtain ⟨c, -, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (Nat.mod_lt _ hK)
  have := card_eq_sum_card_fiberwise maps
  change S.card = _
  rw [this]
  refine sum_congr rfl fun J _ => congrArg card ?_
  ext W
  unfold Zset
  simp only [hS, mem_filter]
  constructor
  · rintro ⟨⟨w, h⟩, e⟩
    simp only [hf, dif_pos h] at e
    exact ⟨w, h.choose, h.choose_spec, e⟩
  · rintro ⟨w, C, h, e⟩
    have ex : ∃ C, IsSubfactorization F W C := ⟨C, h⟩
    refine ⟨⟨w, ex⟩, ?_⟩
    simp only [hf, dif_pos ex]
    rw [sub_unique hF (mem_powersetCard.1 w).2 ex.choose_spec h]
    exact e

theorem card_inj_image {W : Finset (Fin N)} (W4 : W.card = 4) :
    (univ.filter fun v : Fin 4 → Fin N => Function.Injective v ∧ univ.image v = W).card = 24 := by
  classical
  have e : (univ.filter fun v : Fin 4 → Fin N => Function.Injective v ∧ univ.image v = W).card =
      (univ : Finset (Fin 4 ↪ W)).card := by
    symm
    refine card_bij (fun f _ => fun i => (f i : Fin N)) (fun f _ => ?_) (fun a _ b _ q => ?_) (fun v hv => ?_)
    · have inj : Function.Injective fun i => (f i : Fin N) := fun a b q => f.injective (Subtype.ext q)
      refine mem_filter.2 ⟨mem_univ _, inj, eq_of_subset_of_card_le (fun x hx => ?_) ?_⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        exact (f i).2
      · rw [card_image_of_injective _ inj, W4, card_univ, Fintype.card_fin]
    · exact DFunLike.ext _ _ fun i => Subtype.ext (congrFun q i)
    · obtain ⟨-, inj, im⟩ := mem_filter.1 hv
      exact ⟨⟨fun i => ⟨v i, im ▸ mem_image_of_mem _ (mem_univ _)⟩,
        fun a b q => inj (congrArg Subtype.val q)⟩, mem_univ _, rfl⟩
  rw [e, card_univ, Fintype.card_embedding_eq, Fintype.card_coe, W4, Fintype.card_fin]
  rfl

/-- The classes attached to the first `T` rounds after the permutation `ρ`. -/
def resOf (K : ℕ) {D : ℕ} (hT : T ≤ D) (ρ : Perm (Fin D)) (i : Fin T) : ℕ := (ρ ⟨i, i.2.trans_le hT⟩ : ℕ) % K

/-- The motif on the first rounds is `24` times the number of sub-factorizations. -/
theorem motif_eq_Z {n : ℕ} (hT : T ≤ 2 * n - 1) (ρ : Perm (Fin (2 * n - 1))) (J : Finset ℕ)
    (beg : ∀ c ∈ blockSet K (2 * n - 1) J, ∃ i : Fin T, ρ ⟨i, i.2.trans_le hT⟩ = c)
    {F : Fin (2 * n - 1) → Perm (Fin (2 * n))} (hF : IsOneFactorization F) :
    motif (patI (2 * n) T 4 3 (CK (resOf K hT ρ) J)) (patH (N := 2 * n) (t := T) EK χK) (rounds T (F ∘ ρ)) =
      24 * (Zset K F J).card := by
  classical
  set G := F ∘ ρ with hG
  have hGF : IsOneFactorization G := by
    refine ⟨fun i => hF.1 _, fun u v huv => ?_⟩
    obtain ⟨i, hi, hu⟩ := hF.2 u v huv
    refine ⟨ρ.symm i, by simpa [hG] using hi, fun j hj => ?_⟩
    rw [← hu (ρ j) hj, Equiv.symm_apply_apply]
  set h := rounds T G with hh
  have sh : Sched h := by
    have key : ∀ i < T, ∀ hi : i < 2 * n - 1, ext G i = G ⟨i, hi⟩ := fun i _ hi => ext_of_lt _ hi
    refine ⟨fun σ hσ => ?_, ?_⟩
    · rw [hh] at hσ
      unfold rounds at hσ
      rw [List.mem_ofFn] at hσ
      obtain ⟨i, rfl⟩ := hσ
      rw [key i i.2 (i.2.trans_le hT)]
      exact hGF.1 _
    · rw [hh]
      unfold rounds
      rw [List.pairwise_ofFn]
      intro i j ij v e
      rw [key i i.2 (i.2.trans_le hT), key j j.2 (j.2.trans_le hT)] at e
      obtain ⟨_, _, u⟩ := hGF.2 v (G ⟨i, i.2.trans_le hT⟩ v) ((hGF.1 _).1 v).symm
      have q := (u ⟨i, i.2.trans_le hT⟩ rfl).trans (u ⟨j, j.2.trans_le hT⟩ e.symm).symm
      have := congrArg Fin.val q
      exact absurd this (Nat.ne_of_lt ij)
  have len : h.length = T := length_rounds T G
  have rn : ∀ i : Fin T, rnd h i = G ⟨i, i.2.trans_le hT⟩ := by
    intro i
    unfold rnd
    rw [hh, getD_rounds i.2, ext_of_lt _ (i.2.trans_le hT)]
  unfold motif
  set P := (patI (2 * n) T 4 3 (CK (resOf K hT ρ) J)).filter
    (fun p => ∀ c ∈ patH (N := 2 * n) (t := T) EK χK p, Holds c h) with hP
  have memP : ∀ p, p ∈ P ↔ (CK (resOf K hT ρ) J p.1 ∧ Function.Injective p.2) ∧
      ∀ e, G ⟨p.1 (χK e), (p.1 (χK e)).2.trans_le hT⟩ (p.2 (EK e).1) = p.2 (EK e).2 := by
    intro p
    rw [hP, mem_filter, present_pat sh len p]
    refine and_congr ?_ (forall_congr' fun e => by rw [rn])
    unfold patI
    rw [mem_product, mem_filter, mem_filter]
    simp
  -- the colour classes of an image
  have cls : ∀ κ : Fin 3 → Fin T, classes K (univ.image fun m => ρ ⟨κ m, (κ m).2.trans_le hT⟩) =
      univ.image (resOf K hT ρ ∘ κ) := by
    intro κ
    unfold classes
    rw [image_image]
    rfl
  have maps : ∀ p ∈ P, univ.image p.2 ∈ Zset K F J := by
    intro p hp
    obtain ⟨⟨⟨κi, κJ⟩, vi⟩, pr⟩ := (memP p).1 hp
    set C := univ.image fun m => ρ ⟨p.1 m, (p.1 m).2.trans_le hT⟩ with hC
    have W4 : (univ.image p.2).card = 4 := by
      rw [card_image_of_injective _ vi, card_univ, Fintype.card_fin]
    have C3 : C.card = 3 := by
      rw [hC, card_image_of_injective _ (fun a b q => κi (Fin.ext (Fin.mk.inj (ρ.injective q)))), card_univ,
        Fintype.card_fin]
    have sub : IsSubfactorization F (univ.image p.2) C := by
      refine ⟨by omega, fun c hc x hx => ?_⟩
      obtain ⟨m, -, rfl⟩ := mem_image.1 hc
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx
      have dec : ∀ (m : Fin 3) (j : Fin 4), ∃ e, χK e = m ∧ ((EK e).1 = j ∨ (EK e).2 = j) := by decide
      obtain ⟨e, em, ej⟩ := dec m j
      have q := pr e
      rw [em] at q
      change F (ρ ⟨p.1 m, (p.1 m).2.trans_le hT⟩) (p.2 (EK e).1) = p.2 (EK e).2 at q
      rcases ej with r | r <;> rw [← r]
      · rw [q]; exact mem_image_of_mem _ (mem_univ _)
      · rw [← q, (hF.1 _).2]; exact mem_image_of_mem _ (mem_univ _)
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, W4⟩, C, sub, ?_⟩
    rw [hC, cls, κJ]
  have fib : ∀ W ∈ Zset K F J, (P.filter fun p => univ.image p.2 = W).card = 24 := by
    intro W hW
    obtain ⟨w, C, sub, cJ⟩ := mem_filter.1 hW
    have W4 := (mem_powersetCard.1 w).2
    have C3 : C.card = 3 := by have := sub.1; omega
    set S := univ.filter fun v : Fin 4 → Fin (2 * n) => Function.Injective v ∧ univ.image v = W with hS
    have ex : ∀ v ∈ S, ∀ m : Fin 3, ∃ i : Fin T, ρ ⟨i, i.2.trans_le hT⟩ ∈ C ∧
        G ⟨i, i.2.trans_le hT⟩ (v 0) = v m.succ := by
      intro v hv m
      obtain ⟨-, vi, im⟩ := mem_filter.1 hv
      have vW : ∀ j, v j ∈ W := fun j => im ▸ mem_image_of_mem _ (mem_univ _)
      have imC : C.image (fun d => F d (v 0)) = W.erase (v 0) := by
        refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
          exact mem_erase.2 ⟨(hF.1 d).1 _, sub.2 d hd _ (vW 0)⟩
        · rw [card_erase_of_mem (vW 0), W4, card_image_of_injOn, C3]
          intro a _ b _ (e : F a (v 0) = F b (v 0))
          obtain ⟨_, _, u⟩ := hF.2 (v 0) (F a (v 0)) ((hF.1 a).1 _).symm
          exact (u a rfl).trans (u b e.symm).symm
      have mw : v m.succ ∈ W.erase (v 0) := mem_erase.2 ⟨fun q => Fin.succ_ne_zero m (vi q), vW _⟩
      rw [← imC] at mw
      obtain ⟨d, hd, e⟩ := mem_image.1 mw
      have dJ : d ∈ blockSet K (2 * n - 1) J := by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [← cJ]; exact mem_image_of_mem _ hd
      obtain ⟨i, hi⟩ := beg d dJ
      refine ⟨i, hi ▸ hd, ?_⟩
      change F (ρ ⟨i, i.2.trans_le hT⟩) (v 0) = v m.succ
      rw [hi]; exact e
    have T0 : Nonempty (Fin T) := by
      obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by rw [hS, card_inj_image W4]; norm_num)
      exact ⟨(ex v hv 0).choose⟩
    choose! κ κC κv using ex
    have inP : ∀ v ∈ S, (κ v, v) ∈ P := by
      intro v hv
      obtain ⟨-, vi, im⟩ := mem_filter.1 hv
      have vW : ∀ j, v j ∈ W := fun j => im ▸ mem_image_of_mem _ (mem_univ _)
      have κi : Function.Injective (κ v) := by
        intro a b q
        have e := κv v hv a
        rw [q, κv v hv b] at e
        exact (Fin.succ_injective _ (vi e)).symm
      have colC : univ.image (fun m => ρ ⟨κ v m, (κ v m).2.trans_le hT⟩) = C := by
        refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨m, -, rfl⟩ := mem_image.1 hx
          exact κC v hv m
        · rw [C3, card_image_of_injective _ (fun a b q => κi (Fin.ext (Fin.mk.inj (ρ.injective q)))), card_univ,
            Fintype.card_fin]
      refine (memP _).2 ⟨⟨⟨κi, ?_⟩, vi⟩, fun e => ?_⟩
      · rw [← cls, colC, cJ]
      set m := χK e with hm
      set d := ρ ⟨κ v m, (κ v m).2.trans_le hT⟩ with hd
      have dC : d ∈ C := κC v hv m
      have z : F d (v 0) = v m.succ := κv v hv m
      change F d (v (EK e).1) = v (EK e).2
      have dec : ∀ e : Fin 6, ((EK e).1 = 0 ∧ (EK e).2 = (χK e).succ) ∨
          ((EK e).1 ≠ 0 ∧ (EK e).1 ≠ (χK e).succ ∧ (EK e).2 ≠ 0 ∧ (EK e).2 ≠ (χK e).succ ∧ (EK e).1 ≠ (EK e).2 ∧
            ∀ j : Fin 4, j ≠ 0 → j ≠ (χK e).succ → j ≠ (EK e).1 → j = (EK e).2) := by decide
      rcases dec e with ⟨a, b⟩ | ⟨a0, am, -, -, -, only⟩
      · rw [a, b]; exact z
      have mem : F d (v (EK e).1) ∈ W := sub.2 d dC _ (vW _)
      rw [← im] at mem
      obtain ⟨j, -, hj⟩ := mem_image.1 mem
      have inv : F d (v j) = v (EK e).1 := by rw [hj, (hF.1 d).2]
      have j0 : j ≠ 0 := by
        intro q
        rw [q, z] at inv
        exact am (vi inv).symm
      have jm : j ≠ m.succ := by
        intro q
        rw [q, ← z, (hF.1 d).2] at inv
        exact a0 (vi inv).symm
      have ja : j ≠ (EK e).1 := by
        intro q
        rw [q] at inv
        exact (hF.1 d).1 _ inv
      rw [← hj, only j j0 jm ja]
    have img : (P.filter fun p => univ.image p.2 = W) = S.image fun v => (κ v, v) := by
      ext p
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨hp, im⟩
        obtain ⟨⟨⟨κi, -⟩, vi⟩, pr⟩ := (memP p).1 hp
        have pS : p.2 ∈ S := mem_filter.2 ⟨mem_univ _, vi, im⟩
        refine ⟨p.2, pS, Prod.ext (funext fun m => ?_) rfl⟩
        have dec : ∀ m : Fin 3, ∃ e, χK e = m ∧ (EK e).1 = 0 ∧ (EK e).2 = m.succ := by decide
        obtain ⟨e, em, a, b⟩ := dec m
        have q := pr e
        rw [em, a, b] at q
        have z := κv p.2 pS m
        obtain ⟨_, _, u⟩ := hGF.2 (p.2 0) (p.2 m.succ) (fun q => Fin.succ_ne_zero m (vi q).symm)
        have := (u _ z).trans (u _ q).symm
        exact Fin.ext (Fin.mk.inj this)
      · rintro ⟨v, hv, rfl⟩
        exact ⟨inP v hv, (mem_filter.1 hv).2.2⟩
    rw [img, card_image_of_injective _ (fun a b q => (Prod.ext_iff.1 q).2), hS, card_inj_image W4]
  rw [card_eq_sum_card_fiberwise maps, sum_congr rfl fib, sum_const, smul_eq_mul, mul_comm]

end Schedules
