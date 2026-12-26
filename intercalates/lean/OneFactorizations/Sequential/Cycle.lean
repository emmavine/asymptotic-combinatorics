module

public import OneFactorizations.Sequential.Colour

@[expose] public section

/-!
# Copies with repeated colours are controlled by the cyclic words
-/

namespace OneFactorizations.Sequential

open Finset Filter Equiv OneFactorizations
open scoped Classical

noncomputable section

variable {N v d m ν : ℕ}

lemma rot_val (i : Fin m) : (finRotate m i).val = (i.val + 1) % m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.isLt; omega⟩
  rw [coe_finRotate]
  split
  · rename_i h
    rw [h, Fin.val_last, Nat.mod_self]
  · rename_i h
    have : i.val ≠ k := fun h' => h (Fin.ext (by simpa using h'))
    have := i.isLt
    rw [Nat.mod_eq_of_lt (by omega)]

lemma rot_iter_val (i : Fin m) (k : ℕ) : ((finRotate m)^[k] i).val = (i.val + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', rot_val, ih, Nat.mod_add_mod, add_assoc]

/-- The number of injective cycles with the colours of `w`, for the assignment `a`. -/
def cyc (T : Fin d → Perm (Fin N)) (w : Word) (a : Fin w.letters ↪ Fin d) : ℕ :=
  (univ.filter fun x : Fin w.len ↪ Fin N =>
    ∀ t, T (a (w.letter t)) (x t) = x (finRotate w.len t)).card

lemma Xw_eq (T : Fin d → Perm (Fin N)) (w : Word) :
    Xw w T = (∑ a, (cyc T w a : ℝ)) / Fintype.card (Fin w.letters ↪ Fin d) := rfl

lemma Xw_nonneg (T : Fin d → Perm (Fin N)) (w : Word) : 0 ≤ Xw w T := by
  rw [Xw_eq]; positivity

lemma sum_cyc_le (T : Fin d → Perm (Fin N)) (w : Word) :
    ∑ a, (cyc T w a : ℝ) ≤ Xw w T * (d : ℝ) ^ w.letters := by
  have hc : (Fintype.card (Fin w.letters ↪ Fin d) : ℝ) ≤ (d : ℝ) ^ w.letters := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc (Xw_nonneg T w))
  rw [Xw_eq]
  rcases eq_or_ne (Fintype.card (Fin w.letters ↪ Fin d) : ℝ) 0 with h | h
  · have : IsEmpty (Fin w.letters ↪ Fin d) := Fintype.card_eq_zero_iff.1 (by exact_mod_cast h)
    simp
  · rw [div_mul_cancel₀ _ h]

/-- If a letter occurs only once, `X_w` is bounded. -/
lemma Xw_le_two {T : Fin d → Perm (Fin N)} (hT : IsPartial T) (w : Word) (hN : N = d + 1)
    (h3 : 3 ≤ w.len) (hadj : ∀ t, w.letter t ≠ w.letter (finRotate w.len t))
    (hsurj : Function.Surjective w.letter) (hna : ¬ w.Admissible) (hlet : w.letters ≤ w.len)
    (hd : 2 * w.len + 1 ≤ d) : Xw w T ≤ 2 := by
  obtain ⟨c, hc⟩ : ∃ c, (univ.filter fun t => w.letter t = c).card < 2 := by
    by_contra h
    push Not at h
    exact hna ⟨h3, hadj, h⟩
  obtain ⟨t0, ht0⟩ := hsurj c
  have honly : ∀ t, w.letter t = c → t = t0 := by
    intro t ht
    exact card_le_one.1 (by omega : (univ.filter fun t => w.letter t = c).card ≤ 1) t
      (by simpa using ht) t0 (by simpa using ht0)
  set s := finRotate w.len t0 with hs
  set A := univ.filter fun q : (Fin w.letters ↪ Fin d) × (Fin w.len ↪ Fin N) =>
    ∀ t, T (q.1 (w.letter t)) (q.2 t) = q.2 (finRotate w.len t) with hA
  have hsum : ∑ a, cyc T w a = A.card := by
    rw [hA, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    unfold cyc
    rw [card_filter]
  set ρ : (Fin w.letters ↪ Fin d) → ({c' : Fin w.letters // c' ≠ c} ↪ Fin d) :=
    fun a => (Function.Embedding.subtype _).trans a with hρ
  have hinj : A.card ≤ Fintype.card (({c' : Fin w.letters // c' ≠ c} ↪ Fin d) × Fin N) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun q => (ρ q.1, q.2 s)) (fun _ _ => mem_univ _) ?_
    rintro ⟨a, x⟩ h1 ⟨a', x'⟩ h2 h
    rw [mem_coe, hA, mem_filter] at h1 h2
    replace h1 := h1.2
    replace h2 := h2.2
    dsimp only at h1 h2
    obtain ⟨hr, hxs⟩ := Prod.mk.inj h
    have hr' : ∀ c', c' ≠ c → a c' = a' c' := fun c' h' => DFunLike.congr_fun hr ⟨c', h'⟩
    have hlen : 0 < w.len := by omega
    have key : ∀ k < w.len, x ((finRotate w.len)^[k] s) = x' ((finRotate w.len)^[k] s) := by
      intro k
      induction k with
      | zero => intro _; exact hxs
      | succ k ih =>
        intro hk
        have hne : w.letter ((finRotate w.len)^[k] s) ≠ c := by
          intro h'
          have h'' := congrArg Fin.val (honly _ h')
          rw [rot_iter_val, hs, rot_val, Nat.mod_add_mod] at h''
          have e : t0.val + 1 + k = t0.val + (k + 1) := by omega
          rw [e] at h''
          have h4 : (t0.val + (k + 1)) % w.len = (t0.val + 0) % w.len := by
            rw [h'', Nat.add_zero, Nat.mod_eq_of_lt t0.isLt]
          have h5 := Nat.ModEq.add_left_cancel' t0.val h4
          unfold Nat.ModEq at h5
          rw [Nat.zero_mod, Nat.mod_eq_of_lt hk] at h5
          omega
        rw [Function.iterate_succ_apply', ← h1, ← h2, ih (by omega), hr' _ hne]
    have hx : x = x' := by
      ext t
      have hsval : s.val < w.len := s.isLt
      set k := (t.val + w.len - s.val) % w.len with hk
      have ht : (finRotate w.len)^[k] s = t := by
        apply Fin.ext
        rw [rot_iter_val, hk, Nat.add_mod_mod,
          show s.val + (t.val + w.len - s.val) = t.val + w.len by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt t.isLt]
      have := key k (Nat.mod_lt _ hlen)
      rw [ht] at this
      exact congrArg Fin.val this
    subst hx
    have ha : a = a' := by
      ext c'
      by_cases hc' : c' = c
      · subst hc'
        have e1 := h1 t0
        have e2 := h2 t0
        rw [ht0] at e1 e2
        by_contra hne
        exact hT.2 (fun h => hne (congrArg Fin.val h)) (x t0) (e1.trans e2.symm)
      · rw [hr' c' hc']
    subst ha; rfl
  have hL : 0 < w.letters := Fin.pos c
  have hcard1 : Fintype.card ({c' : Fin w.letters // c' ≠ c} ↪ Fin d)
      = d.descFactorial (w.letters - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  have hcard2 : Fintype.card (Fin w.letters ↪ Fin d)
      = (d - (w.letters - 1)) * d.descFactorial (w.letters - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, ← Nat.descFactorial_succ,
      Nat.sub_add_cancel hL]
  have hpos : (0 : ℝ) < Fintype.card (Fin w.letters ↪ Fin d) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_pos.2 (by omega)
  rw [Xw_eq, div_le_iff₀ hpos, ← Nat.cast_sum, hsum]
  have h6 : N ≤ 2 * (d - (w.letters - 1)) := by omega
  have h7 : A.card ≤ 2 * Fintype.card (Fin w.letters ↪ Fin d) := by
    refine hinj.trans ?_
    rw [Fintype.card_prod, hcard1, hcard2, Fintype.card_fin]
    calc d.descFactorial (w.letters - 1) * N
        ≤ d.descFactorial (w.letters - 1) * (2 * (d - (w.letters - 1))) :=
          Nat.mul_le_mul_left _ h6
      _ = _ := by ring
  exact_mod_cast h7

/-! ## The word of a cycle of `F` under a colour pattern -/

variable (F : SimpleGraph (Fin v))

/-- A cycle of length at least three in `F`. -/
structure Cyc where
  m : ℕ
  hm : 3 ≤ m
  γ : Fin m ↪ Fin v
  adj : ∀ t, F.Adj (γ t) (γ (finRotate m t))

variable {F} (γ : Cyc F) (π : F.edgeFinset → Fin ν)

def cedge (t : Fin γ.m) : F.edgeFinset :=
  ⟨s(γ.γ t, γ.γ (finRotate γ.m t)), by rw [SimpleGraph.mem_edgeFinset]; exact γ.adj t⟩

def letters : Finset (Fin ν) := univ.image fun t => π (cedge γ t)

def word : Word where
  len := γ.m
  letters := (letters γ π).card
  letter t := (letters γ π).equivFin ⟨π (cedge γ t), mem_image_of_mem _ (mem_univ t)⟩

/-- Consecutive edges of the cycle are in different classes. -/
def Proper : Prop := ∀ t, π (cedge γ t) ≠ π (cedge γ (finRotate γ.m t))

def incl : Fin (word γ π).letters ↪ Fin ν :=
  (letters γ π).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

lemma incl_letter (t : Fin γ.m) : incl γ π ((word γ π).letter t) = π (cedge γ t) := by
  change (((letters γ π).equivFin.symm ((letters γ π).equivFin
    ⟨π (cedge γ t), mem_image_of_mem _ (mem_univ t)⟩)) : Fin ν) = _
  rw [Equiv.symm_apply_apply]

lemma word_surj : Function.Surjective (word γ π).letter := by
  intro c
  have h := ((letters γ π).equivFin.symm c).2
  obtain ⟨t, -, ht⟩ := mem_image.1 h
  refine ⟨t, ?_⟩
  refine (letters γ π).equivFin.symm.injective (Subtype.ext ?_)
  exact (incl_letter γ π t).trans ht

lemma word_adj (hp : Proper γ π) (t : Fin γ.m) :
    (word γ π).letter t ≠ (word γ π).letter (finRotate γ.m t) := by
  intro h
  have h' := congrArg (incl γ π) h
  exact hp t ((incl_letter γ π t).symm.trans (h'.trans (incl_letter γ π _)))

lemma word_letters_le : (word γ π).letters ≤ γ.m :=
  card_image_le.trans (Finset.card_fin _).le

/-! ## Counting the copies with a given pattern -/

variable [NeZero d] (Φ : Fac N d)

/-- Copies whose edge `e` has colour `a (π e)`. -/
def copies (a : Fin ν ↪ Fin d) : Finset (Fin v ↪ Fin N) :=
  univ.filter fun φ => ∀ e : F.edgeFinset, ecol Φ φ e = a (π e)

lemma card_copies_le (a : Fin ν ↪ Fin d) :
    (copies π Φ a).card ≤ cyc Φ.T (word γ π) ((incl γ π).trans a)
      * N ^ (Nat.card F.ConnectedComponent - 1) := by
  have hm0 : 0 < γ.m := by have := γ.hm; omega
  set c0 := F.connectedComponentMk (γ.γ ⟨0, hm0⟩) with hc0
  set X := univ.filter fun x : Fin γ.m ↪ Fin N =>
    ∀ t, Φ.T (((incl γ π).trans a) ((word γ π).letter t)) (x t) = x (finRotate γ.m t) with hX
  have hcard : (X ×ˢ (univ : Finset ({c : F.ConnectedComponent // c ≠ c0} → Fin N))).card
      = cyc Φ.T (word γ π) ((incl γ π).trans a) * N ^ (Nat.card F.ConnectedComponent - 1) := by
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card]
    rfl
  rw [← hcard]
  refine card_le_card_of_injOn (fun φ => (γ.γ.trans φ, fun c => φ c.1.out)) (fun φ hφ => ?_) ?_
  · rw [mem_coe, copies, mem_filter] at hφ
    rw [mem_coe, mem_product, hX, mem_filter]
    refine ⟨⟨mem_univ _, fun t => ?_⟩, mem_univ _⟩
    have h := hφ.2 (cedge γ t)
    have hne : φ (γ.γ t) ≠ φ (γ.γ (finRotate γ.m t)) := φ.injective.ne (γ.adj t).ne
    change Φ.T (a (incl γ π ((word γ π).letter t))) (φ (γ.γ t)) = φ (γ.γ (finRotate γ.m t))
    rw [show incl γ π ((word γ π).letter t) = π (cedge γ t) from incl_letter γ π t]
    exact (Φ.col_iff hne _).1 h
  · intro φ hφ φ' hφ' h
    rw [mem_coe, copies, mem_filter] at hφ hφ'
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have step : ∀ x y, F.Adj x y → φ x = φ' x → φ y = φ' y := by
      intro x y hxy hx
      have he : s(x, y) ∈ F.edgeFinset := by rwa [SimpleGraph.mem_edgeFinset]
      have e1 := hφ.2 ⟨_, he⟩
      have e2 := hφ'.2 ⟨_, he⟩
      have f1 := (Φ.col_iff (φ.injective.ne hxy.ne) _).1 e1
      have f2 := (Φ.col_iff (φ'.injective.ne hxy.ne) _).1 e2
      rw [← f1, ← f2, hx]
    have closed : ∀ x y, F.Reachable x y → φ x = φ' x → φ y = φ' y := by
      intro x y hr hx
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact hx
      | tail _ hadj ih => exact step _ _ hadj ih
    ext u
    refine congrArg Fin.val ?_
    by_cases hu : F.connectedComponentMk u = c0
    · refine closed _ u (SimpleGraph.ConnectedComponent.exact (hu.trans hc0).symm) ?_
      exact DFunLike.congr_fun h1 ⟨0, hm0⟩
    · have hr : F.Reachable (F.connectedComponentMk u).out u :=
        SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
      exact closed _ u hr (congrFun h2 ⟨_, hu⟩)

lemma card_fiber_le {σ : ℕ} (ι : Fin σ ↪ Fin ν) (a' : Fin σ ↪ Fin d) :
    (univ.filter fun a : Fin ν ↪ Fin d => ι.trans a = a').card ≤ d ^ (ν - σ) := by
  set R : Finset (Fin ν) := (univ.map ι)ᶜ with hR
  have hRc : R.card = ν - σ := by
    rw [hR, card_compl, card_map, card_univ, Fintype.card_fin, Fintype.card_fin]
  have h : (univ.filter fun a : Fin ν ↪ Fin d => ι.trans a = a').card
      ≤ (univ : Finset (R → Fin d)).card := by
    refine card_le_card_of_injOn (fun a r => a r.1) (fun _ _ => mem_univ _) ?_
    intro a ha b hb h
    rw [mem_coe, mem_filter] at ha hb
    refine DFunLike.ext _ _ fun x => ?_
    by_cases hx : x ∈ R
    · exact congrFun h ⟨x, hx⟩
    · rw [hR, mem_compl, not_not, Finset.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact DFunLike.congr_fun (ha.2.trans hb.2.symm) y
  refine h.trans_eq ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hRc]

lemma sum_copies_le (hp : ν ≤ d) :
    ∑ a : Fin ν ↪ Fin d, ((copies π Φ a).card : ℝ) ≤
      (d : ℝ) ^ ν * (N : ℝ) ^ (Nat.card F.ConnectedComponent - 1) * Xw (word γ π) Φ.T := by
  have _ := hp
  set w := word γ π with hw
  have hσ : w.letters ≤ ν := by
    simpa using Fintype.card_le_of_embedding (incl γ π)
  have h1 : ∑ a : Fin ν ↪ Fin d, (cyc Φ.T w ((incl γ π).trans a) : ℝ)
      ≤ (d : ℝ) ^ (ν - w.letters) * ∑ a', (cyc Φ.T w a' : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
      (g := fun a : Fin ν ↪ Fin d => (incl γ π).trans a) (fun _ _ => mem_univ _), mul_sum]
    refine sum_le_sum fun a' _ => ?_
    have : ∀ a ∈ univ.filter (fun a : Fin ν ↪ Fin d => (incl γ π).trans a = a'),
        (cyc Φ.T w ((incl γ π).trans a) : ℝ) = cyc Φ.T w a' := by
      intro a ha
      rw [(mem_filter.1 ha).2]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast card_fiber_le (incl γ π) a'
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (sum_cyc_le Φ.T w) (by positivity))
  have h3 : (d : ℝ) ^ (ν - w.letters) * (Xw w Φ.T * (d : ℝ) ^ w.letters)
      = (d : ℝ) ^ ν * Xw w Φ.T := by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hσ, mul_comm]
  rw [h3] at h2
  refine le_trans (sum_le_sum fun a _ => (?_ : ((copies π Φ a).card : ℝ) ≤
    (cyc Φ.T w ((incl γ π).trans a) : ℝ) * (N : ℝ) ^ (Nat.card F.ConnectedComponent - 1))) ?_
  · exact_mod_cast card_copies_le γ π Φ a
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  ring

lemma copies_empty (hp : ¬ Proper γ π) (a : Fin ν ↪ Fin d) : copies π Φ a = ∅ := by
  unfold Proper at hp
  push Not at hp
  obtain ⟨t, ht⟩ := hp
  refine filter_eq_empty_iff.2 fun φ _ h => ?_
  have h1 := h (cedge γ t)
  have h2 := h (cedge γ (finRotate γ.m t))
  rw [← ht, ← h1] at h2
  have hac : γ.γ t ≠ γ.γ (finRotate γ.m (finRotate γ.m t)) := by
    refine γ.γ.injective.ne fun h => ?_
    have h3 := congrArg Fin.val h
    rw [rot_val, rot_val, Nat.mod_add_mod] at h3
    have h4 : (t.val + 2) % γ.m = (t.val + 0) % γ.m := by
      have e : (t.val + 0) % γ.m = t.val := Nat.mod_eq_of_lt t.isLt
      exact h3.symm.trans e.symm
    have h5 := Nat.ModEq.add_left_cancel' t.val h4
    have := γ.hm
    unfold Nat.ModEq at h5
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h5
    omega
  exact ecol_adj_ne Φ F φ (γ.adj t) (γ.adj _) hac h2.symm

/-- Copies with exactly `ν` colours. -/
lemma card_used_le (hp : ν ≤ d) :
    ((univ.filter fun φ : Fin v ↪ Fin N => (used Φ F φ).card = ν).card : ℝ) ≤
      (d : ℝ) ^ ν * (N : ℝ) ^ (Nat.card F.ConnectedComponent - 1) *
        ∑ π ∈ univ.filter (fun π : F.edgeFinset → Fin ν => Proper γ π), Xw (word γ π) Φ.T := by
  have h1 : (univ.filter fun φ : Fin v ↪ Fin N => (used Φ F φ).card = ν) ⊆
      (univ.filter fun π : F.edgeFinset → Fin ν => Proper γ π).biUnion fun π =>
        univ.biUnion fun a => copies π Φ a := by
    intro φ hφ
    have hν := (mem_filter.1 hφ).2
    set q := (used Φ F φ).equivFin.trans (finCongr hν) with hq
    set π : F.edgeFinset → Fin ν := fun e => q ⟨ecol Φ φ e.1, mem_image_of_mem _ e.2⟩ with hπ
    set a : Fin ν ↪ Fin d := q.symm.toEmbedding.trans (Function.Embedding.subtype _) with ha
    have hcop : φ ∈ copies π Φ a := by
      refine mem_filter.2 ⟨mem_univ _, fun e => ?_⟩
      change _ = ((q.symm (q ⟨ecol Φ φ e.1, mem_image_of_mem _ e.2⟩)) : Fin d)
      rw [Equiv.symm_apply_apply]
    refine mem_biUnion.2 ⟨π, mem_filter.2 ⟨mem_univ _, ?_⟩,
      mem_biUnion.2 ⟨a, mem_univ _, hcop⟩⟩
    by_contra h
    rw [copies_empty γ π Φ h] at hcop
    exact absurd hcop (notMem_empty _)
  rw [mul_sum]
  refine (Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun π _ => ?_
  refine le_trans ?_ (sum_copies_le γ π Φ hp)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.2 card_biUnion_le

end

end OneFactorizations.Sequential
