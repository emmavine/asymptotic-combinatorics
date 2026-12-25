module

public import BoundedDegree.Local.Cleaning.Switching

@[expose] public section

/-!
# The regular graph as a conditioned binomial random graph (Lemma II.8(a))
-/

namespace BoundedDegree.Local

open Finset BoundedDegree
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- All pairs of distinct vertices. -/
def Ed (N : ℕ) : Finset (Sym2 (Fin N)) := (⊤ : SimpleGraph (Fin N)).edgeFinset

/-- The probability that `G(N,p)` has the property `P`. -/
def Gnp (N : ℕ) (p : ℝ) (P : Finset (Sym2 (Fin N)) → Prop) : ℝ :=
  ∑ E ∈ (Ed N).powerset.filter P, p ^ E.card * (1 - p) ^ ((Ed N).card - E.card)

/-! ## The mode of a binomial law with integer mean -/

lemma binom_mode {n m : ℕ} (hm : m ≤ n) :
    ((n : ℝ)) ^ n ≤ (n + 1) * (n.choose m * (m : ℝ) ^ m * ((n - m : ℕ) : ℝ) ^ (n - m)) := by
  set b : ℕ → ℝ := fun k => n.choose k * (m : ℝ) ^ k * ((n - m : ℕ) : ℝ) ^ (n - k) with hb
  have hsum : ∑ k ∈ range (n + 1), b k = (n : ℝ) ^ n := by
    have := add_pow (m : ℝ) ((n - m : ℕ) : ℝ) n
    rw [show (m : ℝ) + ((n - m : ℕ) : ℝ) = n by exact_mod_cast Nat.add_sub_cancel' hm] at this
    rw [this]
    exact sum_congr rfl fun k _ => by simp only [hb]; ring
  have hstep : ∀ k < n, b (k + 1) * ((k + 1) * ((n - m : ℕ) : ℝ)) = b k * (((n - k : ℕ) : ℝ) * m) := by
    intro k hk
    have hc : ((n.choose (k + 1) : ℝ)) * (k + 1) = n.choose k * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    have e : n - k = n - (k + 1) + 1 := by omega
    simp only [hb]
    conv_rhs => rw [e, pow_succ ((n - m : ℕ) : ℝ), ← e]
    calc _ = (n.choose (k + 1) * (k + 1) : ℝ) * (m : ℝ) ^ (k + 1) * ((n - m : ℕ) : ℝ) ^ (n - (k + 1))
          * ((n - m : ℕ) : ℝ) := by ring
      _ = _ := by rw [hc]; ring
  have hb0 : ∀ k, 0 ≤ b k := fun k => by simp only [hb]; positivity
  have hmax : ∀ k ∈ range (n + 1), b k ≤ b m := by
    intro k hk
    rw [mem_range] at hk
    rcases eq_or_lt_of_le hm with rfl | hmn
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | h
      · exact le_rfl
      · refine le_trans (le_of_eq ?_) (hb0 m)
        simp only [hb, Nat.sub_self, Nat.cast_zero, zero_pow (by omega : m - k ≠ 0), mul_zero]
    have hq : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
    have up : ∀ k < m, b k ≤ b (k + 1) := by
      intro k hk
      have h1 : (k + 1) * (n - m) ≤ (n - k) * m := by
        have : (k + 1) * n ≤ m * (n + 1) := by nlinarith
        zify [hm, (by omega : k ≤ n)] at this ⊢
        nlinarith
      have h2 : ((k : ℝ) + 1) * ((n - m : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) * m := by exact_mod_cast h1
      have h3 := hstep k (by omega)
      have h4 : b k * (((k : ℝ) + 1) * ((n - m : ℕ) : ℝ)) ≤ b (k + 1) * (((k : ℝ) + 1) * ((n - m : ℕ) : ℝ)) := by
        rw [h3]; exact mul_le_mul_of_nonneg_left h2 (hb0 k)
      exact le_of_mul_le_mul_right h4 (by positivity)
    have down : ∀ k, m ≤ k → k < n → b (k + 1) ≤ b k := by
      intro k hk hkn
      have h1 : (n - k) * m ≤ (k + 1) * (n - m) := by
        have : m * (n + 1) ≤ (k + 1) * n := by nlinarith
        zify [hm, hkn.le] at this ⊢
        nlinarith
      have h2 : ((n - k : ℕ) : ℝ) * m ≤ ((k : ℝ) + 1) * ((n - m : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 := hstep k hkn
      have h4 : b (k + 1) * (((k : ℝ) + 1) * ((n - m : ℕ) : ℝ)) ≤ b k * (((k : ℝ) + 1) * ((n - m : ℕ) : ℝ)) := by
        rw [h3]; exact mul_le_mul_of_nonneg_left h2 (hb0 k)
      exact le_of_mul_le_mul_right h4 (by positivity)
    rcases le_total k m with h | h
    · have : ∀ d, d ≤ m → b (m - d) ≤ b m := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          intro hd
          refine le_trans ?_ (ih (by omega))
          have := up (m - (d + 1)) (by omega)
          rwa [show m - (d + 1) + 1 = m - d by omega] at this
      have := this (m - k) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self h] at this
    · have : ∀ k, m ≤ k → k ≤ n → b k ≤ b m := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ k hk ih => exact fun h => (down k hk (by omega)).trans (ih (by omega))
      exact this k h (by omega)
  have := sum_le_card_nsmul _ _ _ hmax
  rw [hsum, card_range, nsmul_eq_mul] at this
  push_cast at this
  exact this

/-! ## Degree sequences -/

/-- The graphs with the degrees `y`. -/
def degS (y : Fin N → ℕ) : Finset (SimpleGraph (Fin N)) := univ.filter fun G => ∀ v, (nb G v).card = y v

lemma mem_degS {y : Fin N → ℕ} {G : SimpleGraph (Fin N)} : G ∈ degS y ↔ ∀ v, (nb G v).card = y v := by
  simp [degS]

/-- Vertices other than `u`, `v` adjacent to exactly one of `u`, `v`. -/
def Xs (G : SimpleGraph (Fin N)) (u v : Fin N) : Finset (Fin N) :=
  univ.filter fun w => w ≠ u ∧ w ≠ v ∧ ¬(G.Adj u w ↔ G.Adj v w)

/-- Among the vertices of `X`, join those of `B` to `u` and the others to `v`. -/
def re (G : SimpleGraph (Fin N)) (u v : Fin N) (X B : Finset (Fin N)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun a b =>
    if a = u ∧ b ∈ X then b ∈ B else if a = v ∧ b ∈ X then b ∉ B else
      if b = u ∧ a ∈ X then a ∈ B else if b = v ∧ a ∈ X then a ∉ B else G.Adj a b

variable {G : SimpleGraph (Fin N)} {u v : Fin N} {X B : Finset (Fin N)}

lemma re_adj_u (huv : u ≠ v) (hu : u ∉ X) (hv : v ∉ X) (w : Fin N) :
    (re G u v X B).Adj u w ↔ u ≠ w ∧ if w ∈ X then w ∈ B else G.Adj u w := by
  by_cases hw : w ∈ X
  · have h1 : w ≠ u := fun h => hu (h ▸ hw)
    have h2 : w ≠ v := fun h => hv (h ▸ hw)
    simp [re, hw, hu, h1, h2, huv, h1.symm]
  · simp [re, hw, hu, huv, G.adj_comm w u]

lemma re_adj_v (huv : u ≠ v) (hu : u ∉ X) (hv : v ∉ X) (w : Fin N) :
    (re G u v X B).Adj v w ↔ v ≠ w ∧ if w ∈ X then w ∉ B else G.Adj v w := by
  by_cases hw : w ∈ X
  · have h1 : w ≠ u := fun h => hu (h ▸ hw)
    have h2 : w ≠ v := fun h => hv (h ▸ hw)
    simp [re, hw, hv, h1, h2, huv.symm, h2.symm]
  · simp [re, hw, hv, huv.symm, G.adj_comm w v]

lemma re_adj_other {a b : Fin N} (ha : a ≠ u ∧ a ≠ v) (hb : b ≠ u ∧ b ≠ v) :
    (re G u v X B).Adj a b ↔ G.Adj a b := by
  simp only [re, SimpleGraph.fromRel_adj, ha.1, ha.2, hb.1, hb.2, false_and, if_false, G.adj_comm b a, or_self]
  exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩

lemma notMem_Xs_left : u ∉ Xs G u v := by simp [Xs]
lemma notMem_Xs_right : v ∉ Xs G u v := by simp [Xs]

/-- The degrees after a rearrangement. -/
lemma nb_re (huv : u ≠ v) (B : Finset (Fin N)) (hB : B ⊆ Xs G u v) (A : Finset (Fin N))
    (hA : A = (Xs G u v).filter (G.Adj u)) :
    (nb (re G u v (Xs G u v) B) u).card + A.card = (nb G u).card + B.card ∧
    (nb (re G u v (Xs G u v) B) v).card + B.card = (nb G v).card + A.card ∧
    ∀ w, w ≠ u → w ≠ v → (nb (re G u v (Xs G u v) B) w).card = (nb G w).card := by
  set X := Xs G u v with hX
  have huX : u ∉ X := notMem_Xs_left
  have hvX : v ∉ X := notMem_Xs_right
  have hXv : ∀ w ∈ X, (G.Adj v w ↔ ¬G.Adj u w) := by
    intro w hw
    rw [hX, Xs, mem_filter] at hw
    have := hw.2.2.2
    tauto
  have key : ∀ (a : Fin N) (S T : Finset (Fin N)), S ⊆ X → T ⊆ X → (∀ w ∈ X, (G.Adj a w ↔ w ∈ S)) →
      (∀ w, (re G u v X B).Adj a w ↔ if w ∈ X then w ∈ T else G.Adj a w) →
      (nb (re G u v X B) a).card + S.card = (nb G a).card + T.card := by
    intro a S T hS hT h1 h2
    have e1 : nb (re G u v X B) a = (nb G a \ X) ∪ T := by
      ext w
      rw [mem_nb, h2, mem_union, mem_sdiff, mem_nb]
      by_cases hw : w ∈ X
      · simp [hw]
      · have : w ∉ T := fun h => hw (hT h)
        simp [hw, this]
    have e2 : nb G a = (nb G a \ X) ∪ S := by
      ext w
      rw [mem_union, mem_sdiff, mem_nb]
      by_cases hw : w ∈ X
      · simp [hw, h1 w hw]
      · have : w ∉ S := fun h => hw (hS h)
        simp [hw, this]
    have d : ∀ T : Finset (Fin N), T ⊆ X → Disjoint (nb G a \ X) T := fun T hT =>
      disjoint_left.2 fun w h h' => (mem_sdiff.1 h).2 (hT h')
    rw [e1, card_union_of_disjoint (d T hT)]
    conv_rhs => rw [e2, card_union_of_disjoint (d S hS)]
    omega
  have hAX : A ⊆ X := hA ▸ filter_subset _ _
  have hAm : ∀ w ∈ X, (G.Adj u w ↔ w ∈ A) := fun w hw => by simp [hA, hw]
  refine ⟨?_, ?_, ?_⟩
  · refine key u A B hAX hB hAm fun w => ?_
    rw [re_adj_u huv huX hvX]
    split_ifs with hw
    · exact ⟨fun h => h.2, fun h => ⟨fun c => huX (c ▸ hw), h⟩⟩
    · exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  · have h := key v (X \ A) (X \ B) sdiff_subset sdiff_subset (fun w hw => by
      rw [hXv w hw, hAm w hw, mem_sdiff]; simp [hw]) fun w => by
        rw [re_adj_v huv huX hvX]
        split_ifs with hw
        · rw [mem_sdiff]
          exact ⟨fun h => ⟨hw, h.2⟩, fun h => ⟨fun c => hvX (c ▸ hw), h.2⟩⟩
        · exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
    rw [card_sdiff_of_subset hAX, card_sdiff_of_subset hB] at h
    have := card_le_card hAX
    have := card_le_card hB
    omega
  · intro w hwu hwv
    by_cases hw : w ∈ X
    · -- the neighbour among `u`, `v` is exchanged
      have e : ∀ H : SimpleGraph (Fin N), (H.Adj w u ↔ ¬H.Adj w v) →
          (nb H w).card = ((nb H w) \ {u, v}).card + 1 := by
        intro H h
        have : ((nb H w) ∩ {u, v}).card = 1 := by
          by_cases hu' : H.Adj w u
          · have : (nb H w) ∩ {u, v} = {u} := by
              ext z
              simp only [mem_inter, mem_nb, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hz, rfl | rfl⟩
                exacts [rfl, absurd hz (h.1 hu')]
              · rintro rfl; exact ⟨hu', Or.inl rfl⟩
            rw [this, card_singleton]
          · have hv' : H.Adj w v := by tauto
            have : (nb H w) ∩ {u, v} = {v} := by
              ext z
              simp only [mem_inter, mem_nb, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hz, rfl | rfl⟩
                exacts [absurd hz hu', rfl]
              · rintro rfl; exact ⟨hv', Or.inr rfl⟩
            rw [this, card_singleton]
        rw [← card_sdiff_add_card_inter (nb H w) {u, v}, this]
      have h1 : (G.Adj w u ↔ ¬G.Adj w v) := by
        rw [G.adj_comm w u, G.adj_comm w v, hXv w hw, not_not]
      have h2 : ((re G u v X B).Adj w u ↔ ¬(re G u v X B).Adj w v) := by
        rw [(re G u v X B).adj_comm w u, (re G u v X B).adj_comm w v, re_adj_u huv huX hvX,
          re_adj_v huv huX hvX, if_pos hw, if_pos hw]
        have a : u ≠ w := hwu.symm
        have b : v ≠ w := hwv.symm
        simp [a, b]
      rw [e G h1, e _ h2]
      congr 2
      ext z
      simp only [mem_sdiff, mem_nb, mem_insert, mem_singleton, not_or]
      exact and_congr_left fun hz => re_adj_other ⟨hwu, hwv⟩ hz
    · congr 1
      ext z
      rw [mem_nb, mem_nb]
      by_cases hzu : z = u
      · subst hzu
        rw [(re G z v X B).adj_comm, re_adj_u huv huX hvX, if_neg hw, G.adj_comm]
        exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
      by_cases hzv : z = v
      · subst hzv
        rw [(re G u z X B).adj_comm, re_adj_v huv huX hvX, if_neg hw, G.adj_comm]
        exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
      exact re_adj_other ⟨hwu, hwv⟩ ⟨hzu, hzv⟩

/-- Rearranging twice. -/
lemma Xs_re (huv : u ≠ v) (B : Finset (Fin N)) :
    Xs (re G u v (Xs G u v) B) u v = Xs G u v := by
  set X := Xs G u v with hX
  have huX : u ∉ X := notMem_Xs_left
  have hvX : v ∉ X := notMem_Xs_right
  ext w
  by_cases hw : w = u
  · subst hw; simp [notMem_Xs_left, huX]
  by_cases hw' : w = v
  · subst hw'; simp [notMem_Xs_right, hvX]
  have a : u ≠ w := Ne.symm hw
  have b : v ≠ w := Ne.symm hw'
  conv_lhs => rw [Xs, mem_filter, re_adj_u huv huX hvX, re_adj_v huv huX hvX]
  by_cases hwX : w ∈ X
  · simp [hwX, hw, hw', a, b]
  · have hnot : (G.Adj u w ↔ G.Adj v w) := by
      by_contra h
      exact hwX (by rw [hX]; simp [Xs, hw, hw', h])
    simp [hwX, hw, hw', a, b, hnot]

lemma re_re (huv : u ≠ v) (B : Finset (Fin N)) :
    re (re G u v (Xs G u v) B) u v (Xs G u v) ((Xs G u v).filter (G.Adj u)) = G := by
  set X := Xs G u v with hX
  have huX : u ∉ X := notMem_Xs_left
  have hvX : v ∉ X := notMem_Xs_right
  set H := re G u v X B with hH
  have hu : ∀ w, (re H u v X (X.filter (G.Adj u))).Adj u w ↔ G.Adj u w := by
    intro w
    rw [re_adj_u huv huX hvX]
    by_cases hw : w ∈ X
    · rw [if_pos hw, mem_filter]
      exact ⟨fun h => h.2.2, fun h => ⟨h.ne, hw, h⟩⟩
    · rw [if_neg hw, hH, re_adj_u huv huX hvX, if_neg hw]
      exact ⟨fun h => h.2.2, fun h => ⟨h.ne, h.ne, h⟩⟩
  have hv : ∀ w, (re H u v X (X.filter (G.Adj u))).Adj v w ↔ G.Adj v w := by
    intro w
    rw [re_adj_v huv huX hvX]
    by_cases hw : w ∈ X
    · have hx : (G.Adj v w ↔ ¬G.Adj u w) := by
        have := hw
        rw [hX, Xs, mem_filter] at this
        have := this.2.2.2
        tauto
      rw [if_pos hw, mem_filter]
      refine ⟨fun h => hx.2 fun c => h.2 ⟨hw, c⟩, fun h => ⟨h.ne, fun c => hx.1 h c.2⟩⟩
    · rw [if_neg hw, hH, re_adj_v huv huX hvX, if_neg hw]
      exact ⟨fun h => h.2.2, fun h => ⟨h.ne, h.ne, h⟩⟩
  ext a b
  by_cases ha : a = u
  · subst ha; exact hu b
  by_cases ha' : a = v
  · subst ha'; exact hv b
  by_cases hb : b = u
  · subst hb; rw [SimpleGraph.adj_comm, G.adj_comm]; exact hu a
  by_cases hb' : b = v
  · subst hb'; rw [SimpleGraph.adj_comm, G.adj_comm]; exact hv a
  rw [re_adj_other ⟨ha, ha'⟩ ⟨hb, hb'⟩, hH, re_adj_other ⟨ha, ha'⟩ ⟨hb, hb'⟩]

/-- Moving one unit of degree from a large vertex to a small one does not decrease the count. -/
lemma card_degS_move (y : Fin N → ℕ) (huv : u ≠ v) (h : y v + 2 ≤ y u) :
    (degS y).card ≤ (degS (Function.update (Function.update y u (y u - 1)) v (y v + 1))).card := by
  set y' := Function.update (Function.update y u (y u - 1)) v (y v + 1) with hy'
  set d := y u - y v with hd
  -- an injection of the `(x+d)/2`-subsets of `X` into the subsets with one element less
  have psi : ∀ X : Finset (Fin N), ∃ f : Finset (Fin N) → Finset (Fin N),
      Set.InjOn f {A | A ⊆ X ∧ 2 * A.card = X.card + d} ∧
      ∀ A, A ⊆ X → 2 * A.card = X.card + d → f A ⊆ X ∧ (f A).card + 1 = A.card := by
    intro X
    by_cases hx : ∃ i, 2 * i = X.card + d
    · obtain ⟨i, hi⟩ := hx
      by_cases hiX : i ≤ X.card
      swap
      · exact ⟨id, fun _ _ _ _ h => h, fun A hA h => absurd (card_le_card hA) (by omega)⟩
      have hle : (X.powersetCard i).card ≤ (X.powersetCard (i - 1)).card := by
        rw [card_powersetCard, card_powersetCard]
        have e := Nat.choose_succ_right_eq X.card (i - 1)
        rw [show i - 1 + 1 = i by omega] at e
        refine Nat.le_of_mul_le_mul_right (c := i) ?_ (by omega)
        rw [e]
        exact Nat.mul_le_mul_left _ (by omega)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (α := X.powersetCard i) (β := X.powersetCard (i - 1)) (by rwa [Fintype.card_coe, Fintype.card_coe])
      refine ⟨fun A => if h : A ∈ X.powersetCard i then (e ⟨A, h⟩).1 else ∅, ?_, ?_⟩
      · rintro A ⟨hA, hAc⟩ A' ⟨hA', hAc'⟩ hf
        have m : A ∈ X.powersetCard i := mem_powersetCard.2 ⟨hA, by omega⟩
        have m' : A' ∈ X.powersetCard i := mem_powersetCard.2 ⟨hA', by omega⟩
        simp only [dif_pos m, dif_pos m'] at hf
        exact congrArg Subtype.val (e.injective (Subtype.ext hf))
      · intro A hA hAc
        have m : A ∈ X.powersetCard i := mem_powersetCard.2 ⟨hA, by omega⟩
        simp only [dif_pos m]
        have := mem_powersetCard.1 (e ⟨A, m⟩).2
        exact ⟨this.1, by omega⟩
    · exact ⟨id, fun _ _ _ _ h => h, fun A _ h => absurd ⟨_, h⟩ hx⟩
  choose f finj fspec using psi
  set A : SimpleGraph (Fin N) → Finset (Fin N) := fun G => (Xs G u v).filter (G.Adj u) with hA
  have hAX : ∀ G, A G ⊆ Xs G u v := fun G => filter_subset _ _
  have hcard : ∀ G ∈ degS y, 2 * (A G).card = (Xs G u v).card + d := by
    intro G hG
    rw [mem_degS] at hG
    have := (nb_re (G := G) huv ∅ (empty_subset _) (A G) rfl)
    obtain ⟨h1, h2, _⟩ := this
    -- count the neighbours of `u` and `v` outside `X`
    have e1 : nb (re G u v (Xs G u v) ∅) u = nb G u \ Xs G u v := by
      ext w
      rw [mem_nb, re_adj_u huv notMem_Xs_left notMem_Xs_right, mem_sdiff, mem_nb]
      split_ifs with hw
      · simp [hw]
      · exact ⟨fun h => ⟨h.2, hw⟩, fun h => ⟨h.1.ne, h.1⟩⟩
    have e2 : nb (re G u v (Xs G u v) ∅) v = (nb G v \ (Xs G u v)) ∪ (Xs G u v) := by
      ext w
      rw [mem_nb, re_adj_v huv notMem_Xs_left notMem_Xs_right, mem_union, mem_sdiff, mem_nb]
      split_ifs with hw
      · exact ⟨fun _ => Or.inr hw, fun _ => ⟨fun c => notMem_Xs_right (c ▸ hw), notMem_empty _⟩⟩
      · exact ⟨fun h => Or.inl ⟨h.2, hw⟩, fun h => by
          rcases h with h | h
          exacts [⟨h.1.ne, h.1⟩, absurd h hw]⟩
    have eq : (nb G u \ Xs G u v).card + (if G.Adj u v then 0 else 0)
        = (nb G v \ Xs G u v).card := by
      simp only [ite_self, add_zero]
      -- the neighbourhoods outside `X` correspond under the exchange of `u` and `v`
      refine card_bij' (fun w _ => Equiv.swap u v w) (fun w _ => Equiv.swap u v w) ?_ ?_
        (fun w _ => Equiv.swap_apply_self _ _ _) (fun w _ => Equiv.swap_apply_self _ _ _)
      · intro w hw
        rw [mem_sdiff, mem_nb] at hw
        rw [mem_sdiff, mem_nb]
        by_cases c : w = v
        · subst c
          rw [Equiv.swap_apply_right]
          exact ⟨hw.1.symm, notMem_Xs_left⟩
        have c' : w ≠ u := hw.1.ne'
        rw [Equiv.swap_apply_of_ne_of_ne c' c]
        refine ⟨?_, hw.2⟩
        have := hw.2
        simp only [Xs, mem_filter, mem_univ, true_and, not_and, not_not] at this
        exact (this c' c).1 hw.1
      · intro w hw
        rw [mem_sdiff, mem_nb] at hw
        rw [mem_sdiff, mem_nb]
        by_cases c : w = u
        · subst c
          rw [Equiv.swap_apply_left]
          exact ⟨hw.1.symm, notMem_Xs_right⟩
        have c' : w ≠ v := hw.1.ne'
        rw [Equiv.swap_apply_of_ne_of_ne c c']
        refine ⟨?_, hw.2⟩
        have := hw.2
        simp only [Xs, mem_filter, mem_univ, true_and, not_and, not_not] at this
        exact (this c c').2 hw.1
    simp only [ite_self, add_zero] at eq
    rw [e1, card_empty, add_zero] at h1
    rw [e2, card_union_of_disjoint sdiff_disjoint, card_empty, add_zero] at h2
    have := hG u
    have := hG v
    omega
  set g : SimpleGraph (Fin N) → SimpleGraph (Fin N) :=
    fun G => re G u v (Xs G u v) (f (Xs G u v) (A G)) with hg
  refine card_le_card_of_injOn g ?_ ?_
  · intro G hG
    have hc := hcard G hG
    obtain ⟨sub, len⟩ := fspec _ _ (hAX G) hc
    obtain ⟨h1, h2, h3⟩ := nb_re (G := G) huv _ sub (A G) rfl
    rw [mem_coe, mem_degS] at hG ⊢
    intro w
    have a := hG u
    have b := hG v
    by_cases hwv : w = v
    · subst hwv
      rw [hy', Function.update_self]
      simp only [hg]; omega
    rw [hy', Function.update_of_ne hwv]
    by_cases hwu : w = u
    · subst hwu
      rw [Function.update_self]
      simp only [hg]; omega
    rw [Function.update_of_ne hwu]
    simp only [hg]
    rw [h3 w hwu hwv, hG w]
  · intro G hG G' hG' he
    have hX : Xs G u v = Xs G' u v := by
      rw [← Xs_re (G := G) huv (f (Xs G u v) (A G)), ← Xs_re (G := G') huv (f (Xs G' u v) (A G'))]
      exact congrArg (fun H => Xs H u v) he
    have hB : f (Xs G u v) (A G) = f (Xs G u v) (A G') := by
      have key : ∀ H : SimpleGraph (Fin N), H ∈ degS y →
          (nb (g H) u \ (univ \ Xs H u v)) = f (Xs H u v) (A H) := by
        intro H hH
        obtain ⟨sub, _⟩ := fspec _ _ (hAX H) (hcard H hH)
        ext w
        simp only [hg, mem_sdiff, mem_univ, true_and, not_not, mem_nb,
          re_adj_u huv notMem_Xs_left notMem_Xs_right]
        constructor
        · rintro ⟨⟨_, h⟩, hw⟩
          rwa [if_pos hw] at h
        · intro h
          have hw := sub h
          refine ⟨⟨fun c => notMem_Xs_left (c ▸ hw), ?_⟩, hw⟩
          rwa [if_pos hw]
      rw [← key G hG, he, hX, key G' hG']
    have hAA : A G = A G' := by
      refine finj (Xs G u v) ⟨hAX G, hcard G hG⟩ ⟨?_, ?_⟩ hB
      · rw [hX]; exact hAX G'
      · rw [hX]; exact hcard G' hG'
    have r1 := re_re (G := G) huv (f (Xs G u v) (A G))
    have r2 := re_re (G := G') huv (f (Xs G' u v) (A G'))
    change re (g G) u v (Xs G u v) (A G) = G at r1
    change re (g G') u v (Xs G' u v) (A G') = G' at r2
    rw [← r1, ← r2, he, hX, hAA]

/-- The constant degree sequence of the same sum maximises the number of graphs. -/
lemma card_degS_le (j : ℕ) (y : Fin N → ℕ) (hy : ∑ v, y v = N * j) : (degS y).card ≤ (regs N j).card := by
  have hreg : degS (fun _ : Fin N => j) = regs N j := by
    ext G; rw [mem_degS, mem_regs, isRegular_iff_nb]
  rw [← hreg]
  generalize hn : ∑ v, y v ^ 2 = n
  induction n using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hc : y = fun _ => j
    · rw [hc]
    have hex : ∃ u v, y v + 2 ≤ y u := by
      have hsum : ∑ v, y v = ∑ _v : Fin N, j := by simp [hy]
      have h1 : ∃ u, j < y u := by
        by_contra h
        refine hc (funext fun v => ?_)
        have hle : ∀ v ∈ (univ : Finset (Fin N)), y v ≤ j := fun v _ => not_lt.1 fun c => h ⟨v, c⟩
        exact (sum_eq_sum_iff_of_le hle).1 hsum v (mem_univ _)
      have h2 : ∃ v, y v < j := by
        by_contra h
        refine hc (funext fun v => ?_)
        have hle : ∀ v ∈ (univ : Finset (Fin N)), j ≤ y v := fun v _ => not_lt.1 fun c => h ⟨v, c⟩
        exact ((sum_eq_sum_iff_of_le hle).1 hsum.symm v (mem_univ _)).symm
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      exact ⟨u, v, by omega⟩
    obtain ⟨u, v, huv⟩ := hex
    have hne : u ≠ v := by rintro rfl; omega
    set y' := Function.update (Function.update y u (y u - 1)) v (y v + 1) with hy'
    refine (card_degS_move y hne huv).trans ?_
    have split : ∀ f : Fin N → ℕ, ∑ w, f w = f u + f v + ∑ w ∈ (univ.erase u).erase v, f w := by
      intro f
      rw [← add_sum_erase _ f (mem_univ u), ← add_sum_erase _ f (mem_erase.2 ⟨hne.symm, mem_univ v⟩),
        add_assoc]
    have eu : y' u = y u - 1 := by rw [hy', Function.update_of_ne hne, Function.update_self]
    have ev : y' v = y v + 1 := by rw [hy', Function.update_self]
    have er : ∀ w ∈ (univ.erase u).erase v, y' w = y w := by
      intro w hw
      rw [mem_erase, mem_erase] at hw
      rw [hy', Function.update_of_ne hw.1, Function.update_of_ne hw.2.1]
    have s1 : ∑ w, y' w = N * j := by
      have a : ∑ w, y' w = y' u + y' v + ∑ w ∈ (univ.erase u).erase v, y' w := split y'
      have b : ∑ w, y w = y u + y v + ∑ w ∈ (univ.erase u).erase v, y w := split y
      have c : ∑ w ∈ (univ.erase u).erase v, y' w = ∑ w ∈ (univ.erase u).erase v, y w := sum_congr rfl er
      omega
    have s2 : ∑ w, y' w ^ 2 < n := by
      rw [← hn, split (fun w => y w ^ 2), split (fun w => y' w ^ 2),
        sum_congr rfl fun w hw => by rw [er w hw], eu, ev]
      obtain ⟨a, ha⟩ : ∃ a, y u = y v + 2 + a := ⟨y u - y v - 2, by omega⟩
      rw [ha, show y v + 2 + a - 1 = y v + 1 + a by omega]
      nlinarith
    exact ih _ s2 y' s1 rfl

/-! ## The lower bound -/

lemma card_graphs (m : ℕ) : (univ.filter fun G : SimpleGraph (Fin N) => G.edgeFinset.card = m).card
    = (Ed N).card.choose m := by
  rw [← card_powersetCard]
  refine card_bij' (fun G _ => G.edgeFinset) (fun E _ => SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))))
    ?_ ?_ ?_ ?_
  · intro G hG
    rw [mem_powersetCard]
    exact ⟨SimpleGraph.edgeFinset_mono le_top, (mem_filter.1 hG).2⟩
  · intro E hE
    rw [mem_powersetCard] at hE
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← hE.2]
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := hE.1 h
    rw [Ed, SimpleGraph.mem_edgeFinset] at this
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ this
  · intro G _
    simp
  · intro E hE
    rw [mem_powersetCard] at hE
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := hE.1 h
    rw [Ed, SimpleGraph.mem_edgeFinset] at this
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ this

lemma card_Ed_two : (Ed N).card * 2 = N * (N - 1) := by
  rw [Ed, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self N).two_dvd

lemma nb_card_eq_degree (G : SimpleGraph (Fin N)) (v : Fin N) : (nb G v).card = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_nb, SimpleGraph.mem_neighborFinset]

/-- At most `N^N` degree sequences. -/
lemma choose_le_regs {j m : ℕ} (hm : 2 * m = N * j) :
    (Ed N).card.choose m ≤ N ^ N * (regs N j).card := by
  rw [← card_graphs]
  set S := univ.filter fun G : SimpleGraph (Fin N) => G.edgeFinset.card = m with hS
  set Y : Finset (Fin N → ℕ) := (Fintype.piFinset fun _ : Fin N => range N).filter
    fun y => ∑ v, y v = N * j with hY
  have hsub : S ⊆ Y.biUnion degS := by
    intro G hG
    rw [mem_biUnion]
    refine ⟨fun v => (nb G v).card, ?_, mem_degS.2 fun _ => rfl⟩
    rw [hY, mem_filter, Fintype.mem_piFinset]
    refine ⟨fun v => ?_, ?_⟩
    · have := G.degree_lt_card_verts v
      rw [Fintype.card_fin] at this
      rwa [mem_range, nb_card_eq_degree]
    · simp only [nb_card_eq_degree]
      rw [G.sum_degrees_eq_twice_card_edges, (mem_filter.1 hG).2, hm]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun y hy => card_degS_le j y (mem_filter.1 hy).2).trans ?_
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
  simp

/-- **Lemma II.8(a)**: the uniform regular graph against the binomial random graph. -/
theorem regs_le_Gnp {j : ℕ} (hN : 2 ≤ N) (hj : j ≤ N - 1) (he : Even (N * j))
    (P : SimpleGraph (Fin N) → Prop) :
    (((regs N j).filter P).card : ℝ) ≤ (N : ℝ) ^ (N + 2) * (regs N j).card *
      Gnp N ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) (fun E => P (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))))) := by
  obtain ⟨m, hm⟩ := he
  have hm2 : 2 * m = N * j := by omega
  set n := (Ed N).card with hn
  have hn2 : n * 2 = N * (N - 1) := card_Ed_two
  have hN1 : 0 < N - 1 := by omega
  have hmn : m ≤ n := by
    have : N * j ≤ N * (N - 1) := Nat.mul_le_mul_left _ hj
    omega
  have hn0 : 0 < n := by
    have : 2 * 1 ≤ N * (N - 1) := Nat.mul_le_mul hN hN1
    omega
  set p : ℝ := (j : ℝ) / ((N - 1 : ℕ) : ℝ) with hp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpm : p = m / n := by
    have h1 : (j : ℝ) * n = m * ((N - 1 : ℕ) : ℝ) := by
      have : j * n = m * (N - 1) := by
        have : j * (n * 2) = (2 * m) * (N - 1) := by rw [hn2, hm2]; ring
        nlinarith
      exact_mod_cast this
    have : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hN1
    rw [hp, div_eq_div_iff this.ne' hnr.ne']
    exact h1
  have hp0 : 0 ≤ p := by positivity
  have hp1 : 0 ≤ 1 - p := by
    rw [hpm, sub_nonneg, div_le_one hnr]; exact_mod_cast hmn
  set w : ℝ := p ^ m * (1 - p) ^ (n - m) with hw
  have hw0 : 0 ≤ w := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hp1 _)
  have hmode : 1 ≤ ((n : ℝ) + 1) * (n.choose m * w) := by
    have h := binom_mode hmn
    have e : (n.choose m : ℝ) * (m : ℝ) ^ m * ((n - m : ℕ) : ℝ) ^ (n - m) = (n : ℝ) ^ n * (n.choose m * w) := by
      have e1 : (m : ℝ) = n * p := by rw [hpm]; field_simp
      have e2 : ((n - m : ℕ) : ℝ) = n * (1 - p) := by rw [Nat.cast_sub hmn, e1]; ring
      have e3 : (n : ℝ) ^ n = (n : ℝ) ^ m * (n : ℝ) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_cancel' hmn]
      rw [e2, hw]
      conv_lhs => rw [e1]
      rw [e3, mul_pow, mul_pow]
      ring
    rw [e] at h
    have hpos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hnr _
    refine le_of_mul_le_mul_left ?_ hpos
    rw [mul_one]
    exact h.trans (le_of_eq (by ring))
  have hlow : 1 ≤ (N : ℝ) ^ (N + 2) * ((regs N j).card * w) := by
    have h1 : (n : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by
      have : n + 1 ≤ N ^ 2 := by
        have : N * (N - 1) + N = N ^ 2 := by
          rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self N), sq]
        omega
      exact_mod_cast this
    have h2 : (n.choose m : ℝ) ≤ (N : ℝ) ^ N * (regs N j).card := by exact_mod_cast choose_le_regs hm2
    refine hmode.trans ?_
    calc ((n : ℝ) + 1) * (n.choose m * w) ≤ (N : ℝ) ^ 2 * (((N : ℝ) ^ N * (regs N j).card) * w) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hw0) (mul_nonneg (Nat.cast_nonneg _) hw0) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have hmain : (((regs N j).filter P).card : ℝ) * w
      ≤ Gnp N p (fun E => P (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))))) := by
    set S := (regs N j).filter P with hS
    have hinj : Set.InjOn (fun G : SimpleGraph (Fin N) => G.edgeFinset) S := fun a _ b _ h =>
      SimpleGraph.edgeFinset_inj.1 h
    have hcardE : ∀ G ∈ S, G.edgeFinset.card = m := by
      intro G hG
      have h := mem_regs.1 (mem_filter.1 hG).1
      rw [isRegular_iff_nb] at h
      have := G.sum_degrees_eq_twice_card_edges
      simp only [← nb_card_eq_degree, h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
    have himg : S.image (fun G : SimpleGraph (Fin N) => G.edgeFinset)
        ⊆ (Ed N).powerset.filter (fun E : Finset (Sym2 (Fin N)) =>
          P (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))))) := by
      intro E hE
      obtain ⟨G, hG, rfl⟩ := mem_image.1 hE
      rw [mem_filter, mem_powerset]
      refine ⟨SimpleGraph.edgeFinset_mono le_top, ?_⟩
      rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      exact (mem_filter.1 hG).2
    calc (S.card : ℝ) * w = ∑ E ∈ S.image (fun G => G.edgeFinset), p ^ E.card * (1 - p) ^ (n - E.card) := by
          rw [sum_image hinj, sum_congr rfl fun G hG => by rw [hcardE G hG], sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg himg fun _ _ _ =>
          mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hp1 _)
  have h0 : (0 : ℝ) ≤ (((regs N j).filter P).card : ℝ) := Nat.cast_nonneg _
  calc (((regs N j).filter P).card : ℝ)
      ≤ (((regs N j).filter P).card : ℝ) * ((N : ℝ) ^ (N + 2) * ((regs N j).card * w)) :=
        le_mul_of_one_le_right h0 hlow
    _ = (N : ℝ) ^ (N + 2) * (regs N j).card * ((((regs N j).filter P).card : ℝ) * w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity)

end

end BoundedDegree.Local
