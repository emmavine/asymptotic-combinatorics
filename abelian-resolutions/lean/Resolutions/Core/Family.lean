module

public import Resolutions.Core.Degrees

/-!
# The weights and the greedy procedure, applied to the remaining hypergraph
-/

@[expose] public section

namespace Resolutions.Cor

open Finset Inst
open Groups (bb)
open scoped Classical

/-- The conclusion of `GreedyM` for one order. -/
def GreedyAt (a C : ℝ) (n : ℕ) : Prop :=
  ∀ (V F τ : Type) [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    [Fintype τ] (X : Groups.Hyp V F) (w : F → ℝ) (θ M D : ℝ) (S : τ → Finset V) (m : τ → ℝ), bb a n ≤ θ → θ * Real.log n ≤ 1 →
    (n : ℝ) ^ (19 / 10 : ℝ) ≤ M → M ≤ (n : ℝ) ^ 2 → (n : ℝ) / 8 ≤ D → D ≤ n →
    4 * M * (1 - θ) ≤ Fintype.card V → (Fintype.card V : ℝ) ≤ 4 * M →
    (∀ f, 0 ≤ w f ∧ w f ≤ (1 + θ) / D) →
    (∀ u, |∑ f ∈ univ.filter (fun f => ∃ i, X.inc f i = u), w f - 1| ≤ (n : ℝ) ^ (-(1 / 4) : ℝ)) →
    (Fintype.card τ : ℝ) ≤ (n : ℝ) ^ 3 →
    (∀ s, ((S s).card : ℝ) ≤ m s ∧ (n : ℝ) ^ (7 / 10 : ℝ) ≤ m s ∧ m s ≤ 4 * (n : ℝ) ^ 2) →
      ∃ 𝓜 : Finset (Finset F),
        Real.exp (M * (Real.log D - 3) - C * θ * (n : ℝ) ^ 2 * Real.log n) ≤ 𝓜.card ∧
        ∀ Q ∈ 𝓜, X.Matching Q ∧ M * (1 - C * θ) ≤ Q.card ∧ (∀ f ∈ Q, w f ≠ 0) ∧
          ∀ s, ∀ N ⊆ S s, (∀ u ∈ N, ¬X.Covers Q u) → (N.card : ℝ) ≤ bb a n * m s / 2

theorem greedyAt (h : GreedyM) {a : ℝ} (ha : Groups.Small a) : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, GreedyAt a C n := by
  obtain ⟨C, n₀, h⟩ := h a ha
  refine ⟨C, n₀, fun n hn V F τ _ _ _ _ _ X w θ M D S m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => ?_⟩
  refine h n hn V F τ X w θ M D S m h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun u => ?_) h11 h12
  convert h10 u

theorem card_val {γ β : Type} {R : Finset γ} (g : β → γ) (N : Finset {u // u ∈ R}) (T : Finset β)
    (h : ∀ u ∈ N, ∃ t ∈ T, u.1 = g t) : N.card ≤ T.card := by
  rw [← card_image_of_injective N Subtype.val_injective]
  refine (card_le_card fun x hx => ?_).trans (card_image_le (s := T) (f := g))
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
  obtain ⟨t, ht, e⟩ := h u hu
  exact mem_image.2 ⟨t, ht, e.symm⟩

theorem card_val' {γ β : Type} {R : Finset γ} {g : β → γ} (hg : Function.Injective g) (N : Finset {u // u ∈ R}) (T : Finset β)
    (h : ∀ t ∈ T, ∃ u ∈ N, u.1 = g t) : T.card ≤ N.card := by
  rw [← card_image_of_injective T hg]
  refine (card_le_card fun x hx => ?_).trans (card_image_le (s := N) (f := Subtype.val))
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
  obtain ⟨u, hu, e⟩ := h t ht
  exact mem_image.2 ⟨u, hu, e⟩

theorem family (hW : Weights) : ∃ CW : ℝ, 1 ≤ CW ∧ ∀ K : ℕ, ∃ nW : ℕ, ∀ (W ι : Type) [AddCommGroup W] [Fintype W] [DecidableEq W]
    [Fintype ι] [DecidableEq ι] (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) (d : Draw W ι) (P : ι → Finset (Finset W))
    (b₁ b₂ b₃ : ℕ) (a CG ϑ ξ θ : ℝ), nW ≤ Fintype.card W → GreedyAt a CG (Fintype.card W) → Base K V E U d P →
    Miss V E U d P b₁ b₂ b₃ → 0 < ξ → ξ ≤ ϑ → CW * ϑ ≤ 1 →
    ((3 * b₁ : ℕ) : ℝ) ≤ ϑ * Fintype.card ι → ((K + b₂ + b₃ : ℕ) : ℝ) ≤ ϑ * Fintype.card ι →
    (∀ v ∈ V, |((univ.filter fun i : ι => (.inr (i, v) : Res E ι) ∈ RS V E U d P).card : ℝ) -
      (univ.filter fun e : {e // e ∈ E} => v ∈ e.1 ∧ (.inl e : Res E ι) ∈ RS V E U d P).card| ≤ ξ * Fintype.card W) →
    CW * ξ ≤ (Fintype.card W : ℝ) ^ (-(1 / 4) : ℝ) → CW * ϑ ≤ θ → Fintype.card W * ((b₂ + b₃ : ℕ) : ℝ) ≤ 4 * E.card * θ →
    bb a (Fintype.card W) ≤ θ → θ * Real.log (Fintype.card W) ≤ 1 → 0 ≤ bb a (Fintype.card W) →
    (Fintype.card W : ℝ) ^ (19 / 10 : ℝ) ≤ E.card → (E.card : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 →
    (Fintype.card W : ℝ) / 8 ≤ Fintype.card ι → Fintype.card ι ≤ Fintype.card W → 2 ≤ Fintype.card W →
      ∃ 𝓜 : Finset (Finset (ι × {e // e ∈ E})),
        Real.exp (E.card * (Real.log (Fintype.card ι) - 3) - CG * θ * (Fintype.card W : ℝ) ^ 2 * Real.log (Fintype.card W)) ≤ 𝓜.card ∧
        ∀ A ∈ 𝓜, Mat V E U d P A ∧ (E.card : ℝ) * (1 - CG * θ) ≤ A.card ∧
          (∀ i, ((univ.filter fun v => (.inr (i, v) : Res E ι) ∈ RS V E U d P ∧ ¬∃ f ∈ A, Inc f (.inr (i, v))).card : ℝ) ≤
            bb a (Fintype.card W) * Fintype.card W) ∧
          ∀ v, ((univ.filter fun i => (.inr (i, v) : Res E ι) ∈ RS V E U d P ∧ ¬∃ f ∈ A, Inc f (.inr (i, v))).card : ℝ) ≤
            bb a (Fintype.card W) * Fintype.card W := by
  obtain ⟨CW, CW1, hW⟩ := hW
  refine ⟨CW, CW1, fun K => ?_⟩
  obtain ⟨nW, hW⟩ := hW K
  refine ⟨nW, ?_⟩
  intro W ι _ _ _ _ _ V E U d P b₁ b₂ b₃ a CG ϑ ξ θ hn Gr B X ξ0 ξϑ ϑ1 hb1 hb2 im1 hξ hCW hb3 hbb hlog bb0 E1 E2 D1 D2 n2
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, n = Fintype.card W := ⟨_, rfl⟩
  have n0 : 0 < Fintype.card W := by omega
  have np : (0 : ℝ) < Fintype.card W := by exact_mod_cast n0
  have n1 : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast n0
  have n2' : (2 : ℝ) ≤ Fintype.card W := by exact_mod_cast n2
  have Dp : (0 : ℝ) < Fintype.card ι := by linarith
  have G : Geo E := geo_of fun t ht => (B.set.sys.triple t ht).2
  have num : ∀ e : {e // e ∈ E}, Nonempty (Fin 3 ≃ {v // v ∈ e.1}) := fun e =>
    ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact G.three e.1 e.2)).symm⟩
  let num : ∀ e : {e // e ∈ E}, Fin 3 ≃ {v // v ∈ e.1} := fun e => (num e).some
  obtain ⟨w, w1, w2, w3, w4⟩ := hW W ι V E U hn B.set ϑ ξ (RS V E U d P) ξ0 ξϑ ϑ1 (fun u hu => by
    have key : ∀ N b : ℕ, Fintype.card ι ≤ N + b → (b : ℝ) ≤ ϑ * Fintype.card ι → (1 - ϑ) * Fintype.card ι ≤ (N : ℝ) := by
      intro N b h1 h2
      have h1 : (Fintype.card ι : ℝ) ≤ N + b := by exact_mod_cast h1
      linarith
    rcases u with e | ⟨i, v⟩
    · refine (key _ _ (deg_cell B X (mem_inl.1 hu)) hb1).trans (le_of_eq ?_)
      congr 2
      ext f; rw [mem_filter, mem_filter]; rfl
    · refine (key _ _ (deg_pair B X (mem_inr.1 hu)) hb2).trans (le_of_eq ?_)
      congr 2
      ext f; rw [mem_filter, mem_filter]; rfl)
    (fun v hv => by convert im1 v hv)
  -- the hypergraph and its weights
  have cV : Fintype.card {u // u ∈ RS V E U d P} = (RS V E U d P).card := Fintype.card_coe _
  have ϑ0 : 0 < ϑ := ξ0.trans_le ξϑ
  have θ0 : 0 < θ := (mul_pos (by linarith) ϑ0).trans_le hCW
  let S : ι ⊕ W → Finset {u // u ∈ RS V E U d P} := Sum.elim (fun i => univ.filter fun u => ∃ v, u.1 = .inr (i, v))
    fun v => univ.filter fun u => ∃ i, u.1 = .inr (i, v)
  have n7 : (Fintype.card W : ℝ) ^ (7 / 10 : ℝ) ≤ Fintype.card W := by
    calc (Fintype.card W : ℝ) ^ (7 / 10 : ℝ) ≤ (Fintype.card W : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
      _ = Fintype.card W := Real.rpow_one _
  have nsq : (Fintype.card W : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := le_self_pow₀ n1 (by norm_num)
  have D2' : (Fintype.card ι : ℝ) ≤ Fintype.card W := by exact_mod_cast D2
  obtain ⟨𝓜, g1, g2⟩ := Gr {u // u ∈ RS V E U d P} {f : ι × {e // e ∈ E} // Full V E U d P f} (ι ⊕ W) (HH num G V U d P)
    (fun f => w f.1) θ E.card (Fintype.card ι) S (fun _ => Fintype.card W) hbb hlog E1 E2 D1 D2' (by
      have h1 := card_RS B X D2
      have h1 : 4 * (E.card : ℝ) ≤ (RS V E U d P).card + Fintype.card W * ((b₂ + b₃ : ℕ) : ℝ) := by exact_mod_cast h1
      rw [cV]
      linarith) (by
      rw [cV]
      have := card_le_card (RS_Adm (V := V) (E := E) (U := U) (d := d) (P := P))
      rw [card_Adm B] at this
      exact_mod_cast this) (fun f => ⟨w1 _, by
        have h1 := (abs_le.1 (w3 f.1 f.2)).2
        rw [le_div_iff₀ Dp]
        linarith⟩) (fun u => by
      refine le_trans (le_of_eq ?_) ((w4 u.1 u.2).trans hξ)
      congr 2
      rw [sum_filter, sum_filter]
      have h1 : ∀ f : ι × {e // e ∈ E}, ¬Full V E U d P f → (if Inc f u.1 then w f else 0) = 0 := by
        intro f hf; rw [w2 f hf]; simp
      rw [← sum_filter_of_ne (p := Full V E U d P) (s := univ) (f := fun f => if Inc f u.1 then w f else 0)
        fun f _ hf => by by_contra q; exact hf (h1 f q)]
      rw [sum_subtype (univ.filter fun f => Full V E U d P f) (p := Full V E U d P) (fun f => by simp)]
      exact sum_congr rfl fun f _ => if_congr (HH_inc num) rfl rfl) (by
      rw [Fintype.card_sum]
      push_cast
      have h3 : (Fintype.card W : ℝ) ^ 2 * 2 ≤ (Fintype.card W : ℝ) ^ 3 := by
        rw [pow_succ _ 2]; exact mul_le_mul_of_nonneg_left n2' (sq_nonneg _)
      linarith) (fun s => by
      refine ⟨?_, n7, by linarith⟩
      rcases s with i | v
      · have : (S (.inl i)).card ≤ (univ : Finset W).card :=
          card_val (fun v => (.inr (i, v) : Res E ι)) _ _ fun u hu => by
            obtain ⟨v, hv⟩ := (mem_filter.1 hu).2
            exact ⟨v, mem_univ _, hv⟩
        rw [card_univ] at this
        exact_mod_cast this
      · have : (S (.inr v)).card ≤ (univ : Finset ι).card :=
          card_val (fun i => (.inr (i, v) : Res E ι)) _ _ fun u hu => by
            obtain ⟨i, hi⟩ := (mem_filter.1 hu).2
            exact ⟨i, mem_univ _, hi⟩
        rw [card_univ] at this
        exact_mod_cast this.trans D2)
  have half : bb a (Fintype.card W) * Fintype.card W / 2 ≤ bb a (Fintype.card W) * Fintype.card W := by
    have := mul_nonneg bb0 np.le
    linarith
  refine ⟨𝓜.image fun Q => Q.image Subtype.val, ?_, fun A hA => ?_⟩
  · rw [card_image_of_injective _ (image_injective Subtype.val_injective)]
    exact g1
  · obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hA
    obtain ⟨m1, m2, _, m4⟩ := g2 Q hQ
    refine ⟨HH_mat num m1, ?_, fun i => ?_, fun v => ?_⟩
    · rw [card_image_of_injective _ Subtype.val_injective]; exact m2
    · have h := m4 (.inl i) ((S (.inl i)).filter fun u => ¬(HH num G V U d P).Covers Q u) (filter_subset _ _)
        fun u hu => (mem_filter.1 hu).2
      refine le_trans (Nat.cast_le.2 ?_) (h.trans half)
      refine card_val' (g := fun v => (.inr (i, v) : Res E ι)) (fun a b e => congrArg Prod.snd (Sum.inr.inj e)) _ _ fun v hv => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.1 hv).2
      exact ⟨⟨_, h1⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, v, rfl⟩, fun q => h2 ((HH_cov num).1 q)⟩, rfl⟩
    · have h := m4 (.inr v) ((S (.inr v)).filter fun u => ¬(HH num G V U d P).Covers Q u) (filter_subset _ _)
        fun u hu => (mem_filter.1 hu).2
      refine le_trans (Nat.cast_le.2 ?_) (h.trans half)
      refine card_val' (g := fun i => (.inr (i, v) : Res E ι)) (fun a b e => congrArg Prod.fst (Sum.inr.inj e)) _ _ fun i hi => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
      exact ⟨⟨_, h1⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, i, rfl⟩, fun q => h2 ((HH_cov num).1 q)⟩, rfl⟩

end Resolutions.Cor
