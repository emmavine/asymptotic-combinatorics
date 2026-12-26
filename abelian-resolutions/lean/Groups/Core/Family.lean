module

public import Groups.Core.Degrees

/-!
# The weights and the greedy procedure, applied to the remaining hypergraph
-/

@[expose] public section

namespace Groups.Cor

open Finset Inst
open scoped Classical

/-- The conclusion of `Greedy` for one order. -/
def GreedyAt (a C : ℝ) (n : ℕ) : Prop :=
  ∀ (V F τ : Type) [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    [Fintype τ] (X : Hyp V F) (w : F → ℝ) (θ : ℝ) (S : τ → Finset V) (m : τ → ℝ), bb a n ≤ θ → θ * Real.log n ≤ 1 →
    4 * (n : ℝ) ^ 2 * (1 - θ) ≤ Fintype.card V → (Fintype.card V : ℝ) ≤ 4 * (n : ℝ) ^ 2 →
    (∀ f, 0 ≤ w f ∧ w f ≤ (1 + θ) / n) →
    (∀ u, |∑ f ∈ univ.filter (fun f => ∃ i, X.inc f i = u), w f - 1| ≤ (n : ℝ) ^ (-(1 / 4) : ℝ)) →
    (Fintype.card τ : ℝ) ≤ (n : ℝ) ^ 3 →
    (∀ s, ((S s).card : ℝ) ≤ m s ∧ (n : ℝ) ^ (7 / 10 : ℝ) ≤ m s ∧ m s ≤ 4 * (n : ℝ) ^ 2) →
      ∃ 𝓜 : Finset (Finset F),
        Real.exp ((n : ℝ) ^ 2 * (Real.log n - 3) - C * θ * (n : ℝ) ^ 2 * Real.log n) ≤ 𝓜.card ∧
        ∀ Q ∈ 𝓜, X.Matching Q ∧ (n : ℝ) ^ 2 * (1 - C * θ) ≤ Q.card ∧ (∀ f ∈ Q, w f ≠ 0) ∧
          ∀ s, ∀ N ⊆ S s, (∀ u ∈ N, ¬X.Covers Q u) → (N.card : ℝ) ≤ bb a n * m s / 2

theorem greedyAt (h : Greedy) {a : ℝ} (ha : Small a) : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, GreedyAt a C n := by
  obtain ⟨C, n₀, h⟩ := h a ha
  refine ⟨C, n₀, fun n hn V F τ _ _ _ _ _ X w θ S m h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  refine h n hn V F τ X w θ S m h1 h2 h3 h4 h5 (fun u => ?_) h7 h8
  convert h6 u

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {d : Draw M ι} {P : ι → Finset M.Cell} {K b₁ b₂ b₃ : ℕ}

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

theorem family (hW : Weights) : ∃ CW : ℝ, ∀ (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι]
    (E : Finset M.Cell) (U : ι → Finset M.Nam) (d : Draw M ι) (P : ι → Finset M.Cell) (K b₁ b₂ b₃ : ℕ) (a CG ϑ ξ θ : ℝ),
    GreedyAt a CG M.n → Base K E U d P → Miss E U d P b₁ b₂ b₃ → 0 < M.n → 0 < ξ → ξ ≤ ϑ → ϑ ≤ 1 / 50 →
    ((3 * b₁ : ℕ) : ℝ) ≤ ϑ * M.n → ((b₂ + b₃ : ℕ) : ℝ) ≤ ϑ * M.n →
    (∀ v : M.Nam, |((univ.filter fun i : ι => (.inr (i, v) : Res M ι) ∈ RS E U d P).card : ℝ) -
      (univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ (.inl e : Res M ι) ∈ RS E U d P).card| ≤ ξ * M.n) →
    (∀ i k k', |((univ.filter fun x : M.α => (.inr (i, (k, x)) : Res M ι) ∈ RS E U d P).card : ℝ) -
      (univ.filter fun x : M.α => (.inr (i, (k', x)) : Res M ι) ∈ RS E U d P).card| ≤ ξ * M.n) →
    11 * ξ ≤ (M.n : ℝ) ^ (-(1 / 4) : ℝ) → ϑ ≤ θ → CW * ϑ ≤ θ → bb a M.n ≤ θ → θ * Real.log M.n ≤ 1 → 0 ≤ bb a M.n → 2 ≤ M.n →
      ∃ 𝓜 : Finset (Finset (ι × M.Cell)),
        Real.exp ((M.n : ℝ) ^ 2 * (Real.log M.n - 3) - CG * θ * (M.n : ℝ) ^ 2 * Real.log M.n) ≤ 𝓜.card ∧
        ∀ A ∈ 𝓜, Mat E U d P A ∧ (M.n : ℝ) ^ 2 * (1 - CG * θ) ≤ A.card ∧
          (∀ i, ((univ.filter fun v => (.inr (i, v) : Res M ι) ∈ RS E U d P ∧ ¬∃ f ∈ A, ∃ k, res M f k = .inr (i, v)).card : ℝ) ≤
            2 * (bb a M.n * M.n)) ∧
          ∀ v, ((univ.filter fun i => (.inr (i, v) : Res M ι) ∈ RS E U d P ∧ ¬∃ f ∈ A, ∃ k, res M f k = .inr (i, v)).card : ℝ) ≤
            bb a M.n * M.n := by
  obtain ⟨CW, hW⟩ := hW
  refine ⟨CW, ?_⟩
  intro M ι _ _ E U d P K b₁ b₂ b₃ a CG ϑ ξ θ G B X n0 ξ0 ξϑ ϑ50 hb1 hb2 im1 im2 hξ hϑθ hCW hbb hlog bb0 n2
  have np : (0 : ℝ) < M.n := by exact_mod_cast n0
  have n1 : (1 : ℝ) ≤ M.n := by exact_mod_cast n0
  have hι : Fintype.card ι = M.n := B.set.card
  obtain ⟨w, w1, w2, w3, w4⟩ := hW M ι ϑ ξ (RS E U d P) ξ0 ξϑ ϑ50 hι (fun u hu => by
    have key : ∀ N b : ℕ, M.n ≤ N + b → (b : ℝ) ≤ ϑ * M.n → (1 - ϑ) * M.n ≤ (N : ℝ) := by
      intro N b h1 h2
      have h1 : (M.n : ℝ) ≤ N + b := by exact_mod_cast h1
      linarith
    rcases u with e | ⟨i, v⟩
    · refine (key _ _ (deg_cell B X (mem_inl.1 hu)) hb1).trans (le_of_eq ?_)
      congr 2
      ext f; rw [mem_filter, mem_filter]; rfl
    · refine (key _ _ (deg_pair X (mem_inr.1 hu)) hb2).trans (le_of_eq ?_)
      congr 2
      ext f; rw [mem_filter, mem_filter]; rfl)
    (fun v => by convert im1 v) (fun i k k' => by convert im2 i k k')
  -- the hypergraph and its weights
  have card4 : Fintype.card (Res M ι) = 4 * M.n ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hι]; ring
  have cV : Fintype.card {u // u ∈ RS E U d P} = (RS E U d P).card := Fintype.card_coe _
  have θ0 : 0 < θ := (ξ0.trans_le ξϑ).trans_le hϑθ
  let S : ι ⊕ M.Nam → Finset {u // u ∈ RS E U d P} := Sum.elim (fun i => univ.filter fun u => ∃ v, u.1 = .inr (i, v))
    fun v => univ.filter fun u => ∃ i, u.1 = .inr (i, v)
  let m : ι ⊕ M.Nam → ℝ := Sum.elim (fun _ => 3 * M.n) fun _ => M.n
  have cardN : Fintype.card M.Nam = 3 * M.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have n7 : (M.n : ℝ) ^ (7 / 10 : ℝ) ≤ M.n := by
    calc (M.n : ℝ) ^ (7 / 10 : ℝ) ≤ (M.n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
      _ = M.n := Real.rpow_one _
  have nsq : (M.n : ℝ) ≤ (M.n : ℝ) ^ 2 := le_self_pow₀ n1 (by norm_num)
  have n2' : (2 : ℝ) ≤ M.n := by exact_mod_cast n2
  obtain ⟨𝓜, g1, g2⟩ := G {u // u ∈ RS E U d P} {f : ι × M.Cell // Full E U d P f} (ι ⊕ M.Nam) (HH E U d P) (fun f => w f.1) θ
    S m hbb hlog (by
      have h1 := card_RS B X
      have h1 : 4 * (M.n : ℝ) ^ 2 ≤ (RS E U d P).card + M.n * ((b₂ + b₃ : ℕ) : ℝ) := by exact_mod_cast h1
      have h2 := mul_le_mul_of_nonneg_left hb2 np.le
      have h3 := mul_le_mul_of_nonneg_right hϑθ (sq_nonneg (M.n : ℝ))
      have h4 : 0 ≤ θ * (M.n : ℝ) ^ 2 := by positivity
      rw [cV]
      nlinarith) (by
      rw [cV]
      have := card_le_univ (RS E U d P)
      rw [card4] at this
      exact_mod_cast this) (fun f => ⟨w1 _, by
        have h1 := (abs_le.1 (w3 f.1 f.2)).2
        rw [le_div_iff₀ np]
        linarith⟩) (fun u => by
      refine le_trans (le_of_eq ?_) ((w4 u.1 u.2).trans hξ)
      congr 2
      rw [sum_filter, sum_filter]
      have h1 : ∀ f : ι × M.Cell, ¬Full E U d P f → (if ∃ k, res M f k = u.1 then w f else 0) = 0 := by
        intro f hf; rw [w2 f hf]; simp
      rw [← sum_filter_of_ne (p := Full E U d P) (s := univ) (f := fun f => if ∃ k, res M f k = u.1 then w f else 0)
        fun f _ hf => by by_contra q; exact hf (h1 f q)]
      rw [sum_subtype (univ.filter fun f => Full E U d P f) (p := Full E U d P) (fun f => by simp)]
      refine sum_congr rfl fun f _ => ?_
      refine if_congr ⟨fun ⟨k, h⟩ => ⟨k, congrArg Subtype.val h⟩, fun ⟨k, h⟩ => ⟨k, Subtype.ext h⟩⟩ rfl rfl) (by
      rw [Fintype.card_sum, hι, cardN]
      push_cast
      nlinarith [mul_le_mul n2' n2' (by norm_num) np.le, mul_nonneg np.le (sq_nonneg ((M.n : ℝ) - 2))]) (fun s => by
      rcases s with i | v
      · refine ⟨?_, by change _ ≤ 3 * (M.n : ℝ); linarith, by change 3 * (M.n : ℝ) ≤ _; linarith⟩
        have : (S (.inl i)).card ≤ (univ : Finset M.Nam).card :=
          card_val (fun v => (.inr (i, v) : Res M ι)) _ _ fun u hu => by
            obtain ⟨v, hv⟩ := (mem_filter.1 hu).2
            exact ⟨v, mem_univ _, hv⟩
        rw [card_univ, cardN] at this
        change ((S (.inl i)).card : ℝ) ≤ 3 * (M.n : ℝ)
        exact_mod_cast this
      · refine ⟨?_, n7, by change (M.n : ℝ) ≤ _; linarith⟩
        have : (S (.inr v)).card ≤ (univ : Finset ι).card :=
          card_val (fun i => (.inr (i, v) : Res M ι)) _ _ fun u hu => by
            obtain ⟨i, hi⟩ := (mem_filter.1 hu).2
            exact ⟨i, mem_univ _, hi⟩
        rw [card_univ, hι] at this
        change ((S (.inr v)).card : ℝ) ≤ (M.n : ℝ)
        exact_mod_cast this)
  refine ⟨𝓜.image fun Q => Q.image Subtype.val, ?_, fun A hA => ?_⟩
  · rw [card_image_of_injective _ (image_injective Subtype.val_injective)]
    exact g1
  · obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hA
    obtain ⟨m1, m2, _, m4⟩ := g2 Q hQ
    refine ⟨HH_mat m1, ?_, fun i => ?_, fun v => ?_⟩
    · rw [card_image_of_injective _ Subtype.val_injective]; exact m2
    · have h := m4 (.inl i) ((S (.inl i)).filter fun u => ¬(HH E U d P).Covers Q u) (filter_subset _ _)
        fun u hu => (mem_filter.1 hu).2
      have h' : bb a M.n * (3 * M.n) / 2 ≤ 2 * (bb a M.n * M.n) := by
        have := mul_nonneg bb0 np.le
        linarith
      refine le_trans (Nat.cast_le.2 ?_) (h.trans h')
      refine card_val' (g := fun v => (.inr (i, v) : Res M ι)) (fun a b e => congrArg Prod.snd (Sum.inr.inj e)) _ _ fun v hv => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.1 hv).2
      exact ⟨⟨_, h1⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, v, rfl⟩, fun q => h2 (HH_cov.1 q)⟩, rfl⟩
    · have h := m4 (.inr v) ((S (.inr v)).filter fun u => ¬(HH E U d P).Covers Q u) (filter_subset _ _)
        fun u hu => (mem_filter.1 hu).2
      have h' : bb a M.n * M.n / 2 ≤ bb a M.n * M.n := by
        have := mul_nonneg bb0 np.le
        linarith
      refine le_trans (Nat.cast_le.2 ?_) (h.trans h')
      refine card_val' (g := fun i => (.inr (i, v) : Res M ι)) (fun a b e => congrArg Prod.fst (Sum.inr.inj e)) _ _ fun i hi => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
      exact ⟨⟨_, h1⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, i, rfl⟩, fun q => h2 (HH_cov.1 q)⟩, rfl⟩

end Groups.Cor
