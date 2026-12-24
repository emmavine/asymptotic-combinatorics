module

public import TwoFactorizations.ComparisonColour
public import TwoFactorizations.XwBound

/-!
# Copies with repeated colours are controlled by the cyclic words

Adapted from `Sequential/Cycle.lean` of the library `OneFactorizations`. An edge of known colour gives two choices for its
second end: a bit per ordered pair of vertices of `F` encodes the choices.
-/

@[expose] public section

namespace TwoFactorizations.Cmp

open Finset Filter
open OneFactorizations (regs Emu Word)
open OneFactorizations.Sequential (inj Cyc cedge letters word incl incl_letter word_surj word_letters_le card_fiber_le
  rot_val rot_iter_val)
open scoped Classical

noncomputable section

variable {N v d m ν : ℕ}

/-! ## Bits -/

lemma exists_bits {T : Fin d → SimpleGraph (Fin N)} (hT : IsPartial T) :
    ∃ g : Fin d → Fin N → Fin 2 → Fin N, ∀ i x y, (T i).Adj x y → ∃ β, g i x β = y := by
  choose g hg using fun i x => XwB.exists_nb (hT.1 i) x
  exact ⟨g, hg⟩

/-- The number of injective cycles with the colours of `w`, for the assignment `a`. -/
def cyc (T : Fin d → SimpleGraph (Fin N)) (w : Word) (a : Fin w.letters ↪ Fin d) : ℕ :=
  (univ.filter fun x : Fin w.len ↪ Fin N => ∀ t, (T (a (w.letter t))).Adj (x t) (x (finRotate w.len t))).card

lemma Xw_eq (T : Fin d → SimpleGraph (Fin N)) (w : Word) :
    Xw w T = (∑ a, (cyc T w a : ℝ)) / Fintype.card (Fin w.letters ↪ Fin d) := by
  unfold Xw cyc
  congr 1

lemma Xw_nonneg (T : Fin d → SimpleGraph (Fin N)) (w : Word) : 0 ≤ Xw w T := by
  rw [Xw_eq]; positivity

lemma sum_cyc_le (T : Fin d → SimpleGraph (Fin N)) (w : Word) :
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
lemma Xw_le_const {T : Fin d → SimpleGraph (Fin N)} (hT : IsPartial T) (w : Word) (hN : N = 2 * d + 1)
    (h3 : 3 ≤ w.len) (hsurj : Function.Surjective w.letter) (hna : ¬Admissible w) (hlet : w.letters ≤ w.len)
    (hd : 2 * w.len + 1 ≤ d) : Xw w T ≤ 4 * 2 ^ w.len := by
  obtain ⟨g, hg⟩ := exists_bits hT
  obtain ⟨c, hc⟩ : ∃ c, (univ.filter fun t => w.letter t = c).card < 2 := by
    by_contra h
    push Not at h
    exact hna ⟨h3, h⟩
  obtain ⟨t0, ht0⟩ := hsurj c
  have honly : ∀ t, w.letter t = c → t = t0 := by
    intro t ht
    exact card_le_one.1 (by omega : (univ.filter fun t => w.letter t = c).card ≤ 1) t
      (by simpa using ht) t0 (by simpa using ht0)
  set s := finRotate w.len t0 with hs
  set A := univ.filter fun q : (Fin w.letters ↪ Fin d) × (Fin w.len ↪ Fin N) =>
    ∀ t, (T (q.1 (w.letter t))).Adj (q.2 t) (q.2 (finRotate w.len t)) with hA
  have hsum : ∑ a, cyc T w a = A.card := by
    rw [hA, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    unfold cyc
    rw [card_filter]
  set ρ : (Fin w.letters ↪ Fin d) → ({c' : Fin w.letters // c' ≠ c} ↪ Fin d) :=
    fun a => (Function.Embedding.subtype _).trans a with hρ
  have hb : ∀ q : (Fin w.letters ↪ Fin d) × (Fin w.len ↪ Fin N), ∃ β : Fin w.len → Fin 2, q ∈ A →
      ∀ t, g (q.1 (w.letter t)) (q.2 t) (β t) = q.2 (finRotate w.len t) := by
    intro q
    by_cases hq : q ∈ A
    · choose β hβ using fun t => hg _ _ _ ((mem_filter.1 hq).2 t)
      exact ⟨β, fun _ => hβ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hq⟩
  choose β hβ using hb
  have hinj : A.card ≤
      Fintype.card ((({c' : Fin w.letters // c' ≠ c} ↪ Fin d) × Fin N) × (Fin w.len → Fin 2)) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun q => ((ρ q.1, q.2 s), β q)) (fun _ _ => mem_univ _) ?_
    rintro ⟨a, x⟩ hq ⟨a', x'⟩ hq' h
    have b1 := hβ _ hq
    have b2 := hβ _ hq'
    have h1 := (mem_filter.1 hq).2
    have h2 := (mem_filter.1 hq').2
    dsimp only at h1 h2 b1 b2
    obtain ⟨h0, hbit⟩ := Prod.mk.inj h
    obtain ⟨hr, hxs⟩ := Prod.mk.inj h0
    dsimp only at hbit hxs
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
        rw [Function.iterate_succ_apply', ← b1, ← b2, ih (by omega), hr' _ hne, hbit]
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
        exact congrArg Fin.val (adj_unique hT e1 e2)
      · rw [hr' c' hc']
    subst ha; rfl
  have hL : 0 < w.letters := Fin.pos c
  have hcard1 : Fintype.card ({c' : Fin w.letters // c' ≠ c} ↪ Fin d) = d.descFactorial (w.letters - 1) := by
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
  have h6 : N ≤ 4 * (d - (w.letters - 1)) := by omega
  have h7 : A.card ≤ 4 * 2 ^ w.len * Fintype.card (Fin w.letters ↪ Fin d) := by
    refine hinj.trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, hcard1, hcard2, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    calc d.descFactorial (w.letters - 1) * N * 2 ^ w.len
        ≤ d.descFactorial (w.letters - 1) * (4 * (d - (w.letters - 1))) * 2 ^ w.len :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6)
      _ = _ := by ring
  exact_mod_cast h7

/-! ## Counting the copies with a given pattern -/

variable {F : SimpleGraph (Fin v)} (γ : Cyc F) (π : F.edgeFinset → Fin ν)

variable [NeZero d] (Φ : Fac N d)

/-- Copies whose edge `e` has colour `a (π e)`. -/
def copies (a : Fin ν ↪ Fin d) : Finset (Fin v ↪ Fin N) :=
  univ.filter fun φ => ∀ e : F.edgeFinset, ecol Φ φ e = a (π e)

lemma card_copies_le (a : Fin ν ↪ Fin d) :
    (copies π Φ a).card ≤ cyc Φ.T (word γ π) ((incl γ π).trans a)
      * N ^ (Nat.card F.ConnectedComponent - 1) * 2 ^ (v * v) := by
  obtain ⟨g, hg⟩ := exists_bits Φ.partl
  have hm0 : 0 < γ.m := by have := γ.hm; omega
  set c0 := F.connectedComponentMk (γ.γ ⟨0, hm0⟩) with hc0
  set X := univ.filter fun x : Fin γ.m ↪ Fin N =>
    ∀ t, (Φ.T (((incl γ π).trans a) ((word γ π).letter t))).Adj (x t) (x (finRotate γ.m t)) with hX
  have hcard : ((X ×ˢ (univ : Finset ({c : F.ConnectedComponent // c ≠ c0} → Fin N))) ×ˢ
      (univ : Finset (Fin v × Fin v → Fin 2))).card
      = cyc Φ.T (word γ π) ((incl γ π).trans a) * N ^ (Nat.card F.ConnectedComponent - 1) * 2 ^ (v * v) := by
    rw [card_product, card_product, card_univ, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rfl
  -- the colour of the image of an edge
  have hadj : ∀ φ ∈ copies π Φ a, ∀ x y (h : F.Adj x y),
      (Φ.T (a (π ⟨s(x, y), by rwa [SimpleGraph.mem_edgeFinset]⟩))).Adj (φ x) (φ y) := by
    intro φ hφ x y h
    exact (Φ.col_iff (φ.injective.ne h.ne) _).1 ((mem_filter.1 hφ).2 ⟨s(x, y), _⟩)
  have hb : ∀ φ : Fin v ↪ Fin N, ∃ β : Fin v × Fin v → Fin 2, φ ∈ copies π Φ a →
      ∀ x y (h : F.Adj x y), g (a (π ⟨s(x, y), by rwa [SimpleGraph.mem_edgeFinset]⟩)) (φ x) (β (x, y)) = φ y := by
    intro φ
    by_cases hφ : φ ∈ copies π Φ a
    · have : ∀ q : Fin v × Fin v, ∃ β : Fin 2, ∀ h : F.Adj q.1 q.2,
          g (a (π ⟨s(q.1, q.2), by rwa [SimpleGraph.mem_edgeFinset]⟩)) (φ q.1) β = φ q.2 := by
        intro q
        by_cases h : F.Adj q.1 q.2
        · obtain ⟨β, hβ⟩ := hg _ _ _ (hadj φ hφ q.1 q.2 h)
          exact ⟨β, fun _ => hβ⟩
        · exact ⟨0, fun h' => absurd h' h⟩
      choose β hβ using this
      exact ⟨β, fun _ x y h => hβ (x, y) h⟩
    · exact ⟨fun _ => 0, fun h => absurd h hφ⟩
  choose β hβ using hb
  rw [← hcard]
  refine card_le_card_of_injOn (fun φ => ((γ.γ.trans φ, fun c => φ c.1.out), β φ)) (fun φ hφ => ?_) ?_
  · rw [mem_coe, mem_product, mem_product, hX, mem_filter]
    refine ⟨⟨⟨mem_univ _, fun t => ?_⟩, mem_univ _⟩, mem_univ _⟩
    change (Φ.T (a (incl γ π ((word γ π).letter t)))).Adj (φ (γ.γ t)) (φ (γ.γ (finRotate γ.m t)))
    rw [show incl γ π ((word γ π).letter t) = π (cedge γ t) from incl_letter γ π t]
    exact hadj φ hφ _ _ (γ.adj t)
  · intro φ hφ φ' hφ' h
    obtain ⟨h0, hbit⟩ := Prod.mk.inj h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    have step : ∀ x y, F.Adj x y → φ x = φ' x → φ y = φ' y := by
      intro x y hxy hx
      rw [← hβ φ hφ x y hxy, ← hβ φ' hφ' x y hxy, hx, hbit]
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

lemma sum_copies_le :
    ∑ a : Fin ν ↪ Fin d, ((copies π Φ a).card : ℝ) ≤
      (d : ℝ) ^ ν * (N : ℝ) ^ (Nat.card F.ConnectedComponent - 1) * 2 ^ (v * v) * Xw (word γ π) Φ.T := by
  set w := word γ π with hw
  have hσ : w.letters ≤ ν := by simpa using Fintype.card_le_of_embedding (incl γ π)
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
  have h3 : (d : ℝ) ^ (ν - w.letters) * (Xw w Φ.T * (d : ℝ) ^ w.letters) = (d : ℝ) ^ ν * Xw w Φ.T := by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hσ, mul_comm]
  rw [h3] at h2
  refine le_trans (sum_le_sum fun a _ => (?_ : ((copies π Φ a).card : ℝ) ≤ (cyc Φ.T w ((incl γ π).trans a) : ℝ) *
    ((N : ℝ) ^ (Nat.card F.ConnectedComponent - 1) * 2 ^ (v * v)))) ?_
  · have h := card_copies_le γ π Φ a
    rw [mul_assoc] at h
    exact_mod_cast h
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  ring

/-- Copies with exactly `ν` colours. -/
lemma card_used_le :
    ((univ.filter fun φ : Fin v ↪ Fin N => (used Φ F φ).card = ν).card : ℝ) ≤
      (d : ℝ) ^ ν * (N : ℝ) ^ (Nat.card F.ConnectedComponent - 1) * 2 ^ (v * v) *
        ∑ π : F.edgeFinset → Fin ν, Xw (word γ π) Φ.T := by
  have h1 : (univ.filter fun φ : Fin v ↪ Fin N => (used Φ F φ).card = ν) ⊆
      (univ : Finset (F.edgeFinset → Fin ν)).biUnion fun π => univ.biUnion fun a => copies π Φ a := by
    intro φ hφ
    have hν := (mem_filter.1 hφ).2
    set q := (used Φ F φ).equivFin.trans (finCongr hν) with hq
    set π : F.edgeFinset → Fin ν := fun e => q ⟨ecol Φ φ e.1, mem_image_of_mem _ e.2⟩ with hπ
    set a : Fin ν ↪ Fin d := q.symm.toEmbedding.trans (Function.Embedding.subtype _) with ha
    have hcop : φ ∈ copies π Φ a := by
      refine mem_filter.2 ⟨mem_univ _, fun e => ?_⟩
      change _ = ((q.symm (q ⟨ecol Φ φ e.1, mem_image_of_mem _ e.2⟩)) : Fin d)
      rw [Equiv.symm_apply_apply]
    exact mem_biUnion.2 ⟨π, mem_univ _, mem_biUnion.2 ⟨a, mem_univ _, hcop⟩⟩
  rw [mul_sum]
  refine (Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun π _ => ?_
  refine le_trans ?_ (sum_copies_le γ π Φ)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.2 card_biUnion_le

end

end TwoFactorizations.Cmp
