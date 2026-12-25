module

public import BoundedDegree.Local.Motifs.Moments

@[expose] public section

/-!
# Counting maps of a connected multigraph into a regular graph, and switchings (Lemmas II.6, II.9)
-/

namespace BoundedDegree.Local

open Finset BoundedDegree
open scoped Classical

noncomputable section

variable {N v m l : ℕ}

/-- The adjacency links `(a k, b k)` and constant links `(c k, d k)` connect `Fin v`. -/
def MConn (a b : Fin m → Fin v) (c d : Fin l → Fin v) : Prop :=
  ∀ S : Finset (Fin v), S.Nonempty → S ≠ univ →
    (∃ k, (a k ∈ S ∧ b k ∉ S) ∨ (b k ∈ S ∧ a k ∉ S)) ∨ (∃ k, (c k ∈ S ∧ d k ∉ S) ∨ (d k ∈ S ∧ c k ∉ S))

/-- The maps which agree with `f` on `S` and send the links of `T` to edges. -/
def maps (G : SimpleGraph (Fin N)) (a b : Fin m → Fin v) (S : Finset (Fin v)) (f : Fin v → Fin N)
    (T : Finset (Fin m)) : Finset (Fin v → Fin N) :=
  univ.filter fun φ => (∀ x ∈ S, φ x = f x) ∧ ∀ k ∈ T, G.Adj (φ (a k)) (φ (b k))

lemma card_le_fibres {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β) (t : Finset β)
    (hg : ∀ x ∈ s, g x ∈ t) (B : ℕ) (hB : ∀ z ∈ t, (s.filter fun x => g x = z).card ≤ B) :
    s.card ≤ B * t.card := by
  rw [card_eq_sum_card_fiberwise (f := g) (t := t) (fun x hx => hg x hx), mul_comm, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hB

/-- **The tree lemma.** -/
lemma tree {a b : Fin m → Fin v} {c d : Fin l → Fin v} (hc : MConn a b c d) {j : ℕ} :
    ∀ n (S : Finset (Fin v)), S.Nonempty → (univ \ S).card = n →
      ∃ (Ta : Finset (Fin m)) (Tc : Finset (Fin l)), (∀ k ∈ Ta, a k ∉ S ∨ b k ∉ S) ∧
        (∀ k ∈ Tc, c k ∉ S ∨ d k ∉ S) ∧ Ta.card + Tc.card = n ∧
        ∀ G : SimpleGraph (Fin N), IsRegular G j → ∀ f, (maps G a b S f Ta).card ≤ j ^ Ta.card * N ^ Tc.card := by
  intro n
  induction n with
  | zero =>
    intro S _ h
    refine ⟨∅, ∅, by simp, by simp, rfl, fun G _ f => ?_⟩
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h
    simp only [card_empty, pow_zero, mul_one]
    refine card_le_one.2 fun φ h1 ψ h2 => funext fun x => ?_
    rw [maps, mem_filter] at h1 h2
    rw [h1.2.1 x (h (mem_univ x)), h2.2.1 x (h (mem_univ x))]
  | succ n ih =>
    intro S hS h
    have ne : S ≠ univ := by
      intro e; rw [e, sdiff_self, bot_eq_empty, card_empty] at h; omega
    have step : ∀ w ∉ S, (univ \ insert w S).card = n := by
      intro w hw
      rw [sdiff_insert, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hw⟩), h]; rfl
    have count : ∀ (G : SimpleGraph (Fin N)) (w : Fin v) (f : Fin v → Fin N) (T T' : Finset (Fin m))
        (t : Finset (Fin N)) (B : ℕ), w ∉ S → T' ⊆ T →
        (∀ φ ∈ maps G a b S f T, φ w ∈ t) →
        (∀ g, (maps G a b (insert w S) g T').card ≤ B) → (maps G a b S f T).card ≤ B * t.card := by
      intro G w f T T' t B hw hsub ht hB
      refine card_le_fibres _ (fun φ => φ w) t ht B fun z _ => le_trans (card_le_card ?_) (hB (Function.update f w z))
      intro φ hφ
      rw [mem_filter, maps, mem_filter] at hφ
      obtain ⟨⟨_, h1, h2⟩, h3⟩ := hφ
      rw [maps, mem_filter]
      refine ⟨mem_univ _, fun x hx => ?_, fun k hk => h2 k (hsub hk)⟩
      rcases mem_insert.1 hx with rfl | hx
      · rw [Function.update_self, h3]
      · rw [Function.update_of_ne (fun e => hw (by rw [← e]; exact hx)), h1 x hx]
    rcases hc S hS ne with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨u, w, hu, hw, or⟩ : ∃ u w, u ∈ S ∧ w ∉ S ∧ ((a k = u ∧ b k = w) ∨ (b k = u ∧ a k = w)) := by
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, _, h1, h2, Or.inr ⟨rfl, rfl⟩⟩]
      obtain ⟨Ta, Tc, h1, h2, h3, h4⟩ := ih (insert w S) (insert_nonempty _ _) (step w hw)
      have kn : k ∉ Ta := by
        intro c'
        have := h1 k c'
        simp only [mem_insert, not_or] at this
        rcases or with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at this <;> rcases this with t | t
        exacts [t.2 hu, t.1 rfl, t.1 rfl, t.2 hu]
      refine ⟨insert k Ta, Tc, ?_, ?_, ?_, ?_⟩
      · intro k' hk'
        rcases mem_insert.1 hk' with rfl | hk'
        · rcases or with ⟨_, e2⟩ | ⟨_, e2⟩
          exacts [Or.inr (e2 ▸ hw), Or.inl (e2 ▸ hw)]
        exact (h1 k' hk').imp (fun t c => t (mem_insert_of_mem c)) (fun t c => t (mem_insert_of_mem c))
      · exact fun k' hk' => (h2 k' hk').imp (fun t c => t (mem_insert_of_mem c)) (fun t c => t (mem_insert_of_mem c))
      · rw [card_insert_of_notMem kn]; omega
      · intro G hG f
        have := count G w f (insert k Ta) Ta (nb G (f u)) (j ^ Ta.card * N ^ Tc.card) hw (subset_insert _ _)
          (fun φ hφ => by
            rw [maps, mem_filter] at hφ
            have adj := hφ.2.2 k (mem_insert_self _ _)
            rw [mem_nb, ← hφ.2.1 u hu]
            rcases or with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · rwa [e1, e2] at adj
            · rw [e1, e2] at adj; exact adj.symm)
          (fun g => h4 G hG g)
        rw [isRegular_iff_nb.1 hG] at this
        rw [card_insert_of_notMem kn, pow_succ]
        exact this.trans (le_of_eq (by ring))
    · obtain ⟨u, w, hu, hw, or⟩ : ∃ u w, u ∈ S ∧ w ∉ S ∧ ((c k = u ∧ d k = w) ∨ (d k = u ∧ c k = w)) := by
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, _, h1, h2, Or.inr ⟨rfl, rfl⟩⟩]
      obtain ⟨Ta, Tc, h1, h2, h3, h4⟩ := ih (insert w S) (insert_nonempty _ _) (step w hw)
      have kn : k ∉ Tc := by
        intro c'
        have := h2 k c'
        simp only [mem_insert, not_or] at this
        rcases or with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at this <;> rcases this with t | t
        exacts [t.2 hu, t.1 rfl, t.1 rfl, t.2 hu]
      refine ⟨Ta, insert k Tc, ?_, ?_, ?_, ?_⟩
      · exact fun k' hk' => (h1 k' hk').imp (fun t c => t (mem_insert_of_mem c)) (fun t c => t (mem_insert_of_mem c))
      · intro k' hk'
        rcases mem_insert.1 hk' with rfl | hk'
        · rcases or with ⟨_, e2⟩ | ⟨_, e2⟩
          exacts [Or.inr (e2 ▸ hw), Or.inl (e2 ▸ hw)]
        exact (h2 k' hk').imp (fun t c => t (mem_insert_of_mem c)) (fun t c => t (mem_insert_of_mem c))
      · rw [card_insert_of_notMem kn]; omega
      · intro G hG f
        have := count G w f Ta Ta univ (j ^ Ta.card * N ^ Tc.card) hw (subset_refl _) (fun _ _ => mem_univ _)
          (fun g => h4 G hG g)
        rw [card_univ, Fintype.card_fin] at this
        rw [card_insert_of_notMem kn, pow_succ]
        exact this.trans (le_of_eq (by ring))

/-- The inequality `count · j^{e+|S|-v} ≤ j^m N^l` behind Lemma II.6. -/
lemma pow_tree {j t c e m l : ℕ} (hj : j ≤ N) (ht : t ≤ m) (hc : c ≤ l) (he : t + c + e = m + l) :
    j ^ t * N ^ c * j ^ e ≤ j ^ m * N ^ l := by
  have e1 : t + e = m + (l - c) := by omega
  calc j ^ t * N ^ c * j ^ e = j ^ (t + e) * N ^ c := by rw [pow_add]; ring
    _ = j ^ m * (j ^ (l - c) * N ^ c) := by rw [e1, pow_add]; ring
    _ ≤ j ^ m * (N ^ (l - c) * N ^ c) :=
        Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.pow_le_pow_left hj _) le_rfl)
    _ = j ^ m * N ^ l := by rw [← pow_add, Nat.sub_add_cancel hc]

lemma tree_bound {a b : Fin m → Fin v} {c d : Fin l → Fin v} (hc : MConn a b c d) {j : ℕ} (hj : j ≤ N)
    (S : Finset (Fin v)) (hS : S.Nonempty) (e : ℕ) (he : e + v = m + l + S.card) :
    ∃ Ta : Finset (Fin m), (∀ k ∈ Ta, a k ∉ S ∨ b k ∉ S) ∧
      ∀ G : SimpleGraph (Fin N), IsRegular G j → ∀ f, (maps G a b S f Ta).card * j ^ e ≤ j ^ m * N ^ l := by
  obtain ⟨Ta, Tc, h1, _, h3, h4⟩ := tree (N := N) hc (j := j) _ S hS rfl
  refine ⟨Ta, h1, fun G hG f => ?_⟩
  refine (Nat.mul_le_mul_right _ (h4 G hG f)).trans (pow_tree hj (by simpa using card_le_univ Ta)
    (by simpa using card_le_univ Tc) ?_)
  have := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ, Fintype.card_fin] at this
  omega

/-- A set of vertices contains at most `|S| + m + l - v` links. -/
lemma links_in {a b : Fin m → Fin v} {c d : Fin l → Fin v} (hc : MConn a b c d) (S : Finset (Fin v))
    (hS : S.Nonempty) : (univ.filter fun k => a k ∈ S ∧ b k ∈ S).card + v ≤ m + l + S.card := by
  obtain ⟨Ta, Tc, h1, _, h3, _⟩ := tree (N := 0) hc (j := 0) _ S hS rfl
  have d1 : Disjoint (univ.filter fun k => a k ∈ S ∧ b k ∈ S) Ta := by
    rw [disjoint_left]
    intro k hk hT
    have := (mem_filter.1 hk).2
    exact (h1 k hT).elim (fun t => t this.1) (fun t => t this.2)
  have h5 := card_le_univ ((univ.filter fun k => a k ∈ S ∧ b k ∈ S) ∪ Ta)
  rw [card_union_of_disjoint d1, Fintype.card_fin] at h5
  have h6 : Tc.card ≤ l := by simpa using card_le_univ Tc
  have := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ, Fintype.card_fin] at this
  omega

/-! ## Lemma II.6 -/

def adjI (G : SimpleGraph (Fin N)) (u w : Fin N) : ℝ := if G.Adj u w then 1 else 0

lemma adjI_nonneg (G : SimpleGraph (Fin N)) (u w : Fin N) : 0 ≤ adjI G u w := by
  unfold adjI; split_ifs <;> norm_num

lemma adjI_le (G : SimpleGraph (Fin N)) (u w : Fin N) : adjI G u w ≤ 1 := by
  unfold adjI; split_ifs <;> norm_num

lemma prod_univ_le {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (s : Finset α) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) : ∏ i, f i ≤ ∏ i ∈ s, f i := by
  rw [← prod_sdiff (subset_univ s)]
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i) (prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

def injs (v N : ℕ) : Finset (Fin v → Fin N) := univ.filter Function.Injective

lemma mem_injs {φ : Fin v → Fin N} : φ ∈ injs v N ↔ Function.Injective φ := by simp [injs]

lemma prod_adjI (G : SimpleGraph (Fin N)) (a b : Fin m → Fin v) (T : Finset (Fin m)) (φ : Fin v → Fin N) :
    ∏ k ∈ T, adjI G (φ (a k)) (φ (b k)) = if ∀ k ∈ T, G.Adj (φ (a k)) (φ (b k)) then 1 else 0 := by
  unfold adjI
  rw [prod_boole]
  congr

lemma sum_prod_le_maps (G : SimpleGraph (Fin N)) (a b : Fin m → Fin v) (S : Finset (Fin v)) (f : Fin v → Fin N)
    (T : Finset (Fin m)) (s : Finset (Fin v → Fin N)) (hs : ∀ φ ∈ s, ∀ x ∈ S, φ x = f x) :
    ∑ φ ∈ s, ∏ k ∈ T, adjI G (φ (a k)) (φ (b k)) ≤ (maps G a b S f T).card := by
  simp only [prod_adjI]
  rw [sum_boole]
  refine Nat.cast_le.2 (card_le_card fun φ hφ => ?_)
  rw [mem_filter] at hφ
  rw [maps, mem_filter]
  exact ⟨mem_univ _, hs φ hφ.1, hφ.2⟩

/-- The number of weighted injective maps. -/
def cnt (G : SimpleGraph (Fin N)) (a b : Fin m → Fin v) : ℝ := ∑ φ ∈ injs v N, ∏ k, adjI G (φ (a k)) (φ (b k))

lemma cnt_nonneg (G : SimpleGraph (Fin N)) (a b : Fin m → Fin v) : 0 ≤ cnt G a b :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => adjI_nonneg _ _ _

/-- **Lemma II.6(a).** -/
lemma cnt_le {a b : Fin m → Fin v} {c d : Fin l → Fin v} (hc : MConn a b c d) {j e : ℕ} (hj : j ≤ N) (hv : 0 < v)
    (he : e + v = m + l + 1) {G : SimpleGraph (Fin N)} (hG : IsRegular G j) :
    cnt G a b * (j : ℝ) ^ e ≤ N * ((j : ℝ) ^ m * (N : ℝ) ^ l) := by
  set r : Fin v := ⟨0, hv⟩ with hr
  obtain ⟨Ta, _, h⟩ := tree_bound (N := N) hc hj {r} (singleton_nonempty _) e (by simpa using he)
  have h1 : cnt G a b ≤ ∑ z : Fin N, ∑ φ ∈ (injs v N).filter (fun φ => φ r = z), ∏ k ∈ Ta, adjI G (φ (a k)) (φ (b k)) := by
    rw [cnt, sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
    refine sum_le_sum fun φ _ => ?_
    refine prod_univ_le _ Ta (fun _ => adjI_nonneg _ _ _) (fun _ => adjI_le _ _ _)
  have h2 : ∀ z : Fin N, (∑ φ ∈ (injs v N).filter (fun φ => φ r = z), ∏ k ∈ Ta, adjI G (φ (a k)) (φ (b k)))
      * (j : ℝ) ^ e ≤ (j : ℝ) ^ m * (N : ℝ) ^ l := by
    intro z
    refine (mul_le_mul_of_nonneg_right (sum_prod_le_maps G a b {r} (fun _ => z) Ta _ fun φ hφ x hx => ?_)
      (by positivity)).trans (by exact_mod_cast h G hG fun _ => z)
    rw [mem_singleton.1 hx]
    exact (mem_filter.1 hφ).2
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun z _ => h2 z).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The eight orientations of the pairs of a switching on `q`. -/
def slot : Fin 8 → Fin 4 × Fin 4 := ![(0, 1), (1, 0), (2, 3), (3, 2), (0, 3), (3, 0), (2, 1), (1, 2)]

/-- `G` and `G'` differ at most on the pairs of the switching on `q`. -/
def Near (q : Fin 4 → Fin N) (G G' : SimpleGraph (Fin N)) : Prop :=
  ∀ u w, (∀ s : Fin 8, ¬(u = q (slot s).1 ∧ w = q (slot s).2)) → (G'.Adj u w ↔ G.Adj u w)

lemma slot_ne (s : Fin 8) : (slot s).1 ≠ (slot s).2 := by
  revert s; decide

lemma slot_inj : Function.Injective slot := by
  unfold Function.Injective; decide

/-- **Lemma II.6(b).** -/
lemma cnt_near {a b : Fin m → Fin v} {c d : Fin l → Fin v} (hc : MConn a b c d) {j e : ℕ} (hj : j ≤ N)
    (hab : ∀ k, a k ≠ b k) (he : e + v = m + l + 2) {q : Fin 4 → Fin N} {G G' : SimpleGraph (Fin N)}
    (hG : IsRegular G j) (hG' : IsRegular G' j) (h : Near q G G') :
    |cnt G' a b - cnt G a b| * (j : ℝ) ^ e ≤ 16 * m * ((j : ℝ) ^ m * (N : ℝ) ^ l) := by
  have T : ∀ k : Fin m, ∃ Ta : Finset (Fin m), (∀ k' ∈ Ta, a k' ∉ ({a k, b k} : Finset _) ∨ b k' ∉ ({a k, b k} : Finset _)) ∧
      ∀ G : SimpleGraph (Fin N), IsRegular G j → ∀ f, (maps G a b {a k, b k} f Ta).card * j ^ e ≤ j ^ m * N ^ l :=
    fun k => tree_bound hc hj _ (insert_nonempty _ _) e (by rw [card_pair (hab k)]; exact he)
  choose Ta h1 h2 using T
  have kn : ∀ k, k ∉ Ta k := by
    intro k hk
    have := h1 k k hk
    simp at this
  set X : SimpleGraph (Fin N) → Fin m → Fin 8 → (Fin v → Fin N) → ℝ := fun H k s φ =>
    if φ (a k) = q (slot s).1 ∧ φ (b k) = q (slot s).2 then ∏ k' ∈ Ta k, adjI H (φ (a k')) (φ (b k')) else 0 with hX
  have X0 : ∀ H k s φ, 0 ≤ X H k s φ := by
    intro H k s φ
    rw [hX]; dsimp only
    split_ifs
    exacts [prod_nonneg fun _ _ => adjI_nonneg _ _ _, le_rfl]
  have pt : ∀ φ ∈ injs v N, |∏ k, adjI G' (φ (a k)) (φ (b k)) - ∏ k, adjI G (φ (a k)) (φ (b k))|
      ≤ ∑ k, ∑ s, (X G k s φ + X G' k s φ) := by
    intro φ _
    by_cases c0 : ∃ k, ∃ s : Fin 8, φ (a k) = q (slot s).1 ∧ φ (b k) = q (slot s).2
    · obtain ⟨k, s, hs⟩ := c0
      have le : ∀ H : SimpleGraph (Fin N), ∏ k', adjI H (φ (a k')) (φ (b k')) ≤ X H k s φ := by
        intro H
        rw [hX]; dsimp only
        rw [if_pos hs]
        exact prod_univ_le _ (Ta k) (fun _ => adjI_nonneg _ _ _) (fun _ => adjI_le _ _ _)
      have p0 : ∀ H : SimpleGraph (Fin N), 0 ≤ ∏ k', adjI H (φ (a k')) (φ (b k')) :=
        fun H => prod_nonneg fun _ _ => adjI_nonneg _ _ _
      have big : X G k s φ + X G' k s φ ≤ ∑ k, ∑ s, (X G k s φ + X G' k s φ) := by
        have nn : ∀ k s, 0 ≤ X G k s φ + X G' k s φ := fun k s => add_nonneg (X0 _ _ _ _) (X0 _ _ _ _)
        exact (single_le_sum (fun s _ => nn k s) (mem_univ s)).trans
          (single_le_sum (f := fun k => ∑ s, (X G k s φ + X G' k s φ)) (fun k _ => sum_nonneg fun s _ => nn k s)
            (mem_univ k))
      refine le_trans ?_ big
      rw [abs_le]
      have := le G
      have := le G'
      have := p0 G
      have := p0 G'
      constructor <;> linarith
    · have : ∏ k, adjI G' (φ (a k)) (φ (b k)) = ∏ k, adjI G (φ (a k)) (φ (b k)) := by
        refine prod_congr rfl fun k _ => ?_
        unfold adjI
        exact if_congr (h _ _ fun s hs => c0 ⟨k, s, hs⟩) rfl rfl
      rw [this, sub_self, abs_zero]
      exact sum_nonneg fun k _ => sum_nonneg fun s _ => add_nonneg (X0 _ _ _ _) (X0 _ _ _ _)
  have bnd : ∀ H : SimpleGraph (Fin N), IsRegular H j → ∀ k s,
      (∑ φ ∈ injs v N, X H k s φ) * (j : ℝ) ^ e ≤ (j : ℝ) ^ m * (N : ℝ) ^ l := by
    intro H hH k s
    set f : Fin v → Fin N := fun x => if x = a k then q (slot s).1 else q (slot s).2 with hf
    rw [hX]; dsimp only
    rw [← sum_filter]
    refine (mul_le_mul_of_nonneg_right (sum_prod_le_maps H a b {a k, b k} f (Ta k) _ fun φ hφ x hx => ?_)
      (by positivity)).trans (by exact_mod_cast h2 k H hH f)
    have h3 := (mem_filter.1 hφ).2
    rcases mem_insert.1 hx with rfl | hx
    · rw [hf]; simp [h3.1]
    · rw [mem_singleton] at hx
      subst hx
      rw [hf]; simp [(hab k).symm, h3.2]
  have s1 : |cnt G' a b - cnt G a b| ≤ ∑ k, ∑ s : Fin 8, ((∑ φ ∈ injs v N, X G k s φ) + ∑ φ ∈ injs v N, X G' k s φ) := by
    unfold cnt
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum pt).trans (le_of_eq ?_))
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_add_distrib
  refine (mul_le_mul_of_nonneg_right s1 (by positivity)).trans ?_
  rw [sum_mul]
  have each : ∀ k : Fin m, (∑ s : Fin 8, ((∑ φ ∈ injs v N, X G k s φ) + ∑ φ ∈ injs v N, X G' k s φ)) * (j : ℝ) ^ e
      ≤ 16 * ((j : ℝ) ^ m * (N : ℝ) ^ l) := by
    intro k
    rw [sum_mul]
    refine (sum_le_card_nsmul _ _ (2 * ((j : ℝ) ^ m * (N : ℝ) ^ l)) fun s _ => ?_).trans (le_of_eq ?_)
    · rw [add_mul, two_mul]
      exact add_le_add (bnd G hG k s) (bnd G' hG' k s)
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  refine (sum_le_sum fun k _ => each k).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## The expansion behind ranges 2 and 3 of Lemma II.9 -/

def psum (z : Fin N → Fin N → ℝ) (a b : Fin m → Fin v) (K : Finset (Fin m)) : ℝ :=
  ∑ φ ∈ injs v N, ∏ k ∈ K, z (φ (a k)) (φ (b k))

def Om (z : Fin N → Fin N → ℝ) (a b : Fin m → Fin v) (K : Finset (Fin m)) (k1 : Fin m) (u w : Fin N) : ℝ :=
  ∑ φ ∈ (injs v N).filter (fun φ => φ (a k1) = u ∧ φ (b k1) = w), ∏ k ∈ K.erase k1, z (φ (a k)) (φ (b k))

/-- Injective maps with prescribed images of two vertices are equally numerous for all images. -/
lemma card_fix {x y : Fin v} (hxy : x ≠ y) {u w u' w' : Fin N} (h : u ≠ w) (h' : u' ≠ w') :
    ((injs v N).filter fun φ => φ x = u ∧ φ y = w).card
      = ((injs v N).filter fun φ => φ x = u' ∧ φ y = w').card := by
  have inj2 : ∀ p r : Fin N, p ≠ r → Function.Injective ![p, r] := fun p r h i j e => by
    fin_cases i <;> fin_cases j <;> simp at e ⊢
    exacts [h e, h e.symm]
  obtain ⟨σ, hσ⟩ := Law.exists_perm ![u, w] ![u', w'] (inj2 _ _ h) (inj2 _ _ h')
  have s0 : σ u = u' := hσ 0
  have s1 : σ w = w' := hσ 1
  refine card_bij' (fun φ _ => σ ∘ φ) (fun φ _ => σ.symm ∘ φ) ?_ ?_ ?_ ?_
  · intro φ hφ
    rw [mem_filter, mem_injs] at hφ ⊢
    exact ⟨σ.injective.comp hφ.1, by simp [hφ.2.1, s0], by simp [hφ.2.2, s1]⟩
  · intro φ hφ
    rw [mem_filter, mem_injs] at hφ ⊢
    refine ⟨σ.symm.injective.comp hφ.1, ?_, ?_⟩
    · simp [hφ.2.1, ← s0]
    · simp [hφ.2.2, ← s1]
  · intro φ _; funext x; simp
  · intro φ _; funext x; simp

lemma psum_one {a b : Fin m → Fin v} (hab : ∀ k, a k ≠ b k) (z z' : Fin N → Fin N → ℝ)
    (hd : ∀ u, z' u u = z u u) (hs : ∑ u, ∑ w, (z' u w - z u w) = 0) (k : Fin m) :
    psum z' a b {k} = psum z a b {k} := by
  rw [← sub_eq_zero]
  unfold psum
  simp only [prod_singleton]
  rw [← sum_sub_distrib]
  -- fibre over the images of the two ends
  have fib : ∑ φ ∈ injs v N, (z' (φ (a k)) (φ (b k)) - z (φ (a k)) (φ (b k)))
      = ∑ p : Fin N × Fin N, ((injs v N).filter fun φ => φ (a k) = p.1 ∧ φ (b k) = p.2).card
          * (z' p.1 p.2 - z p.1 p.2) := by
    rw [← sum_fiberwise_of_maps_to (s := injs v N) (t := (univ : Finset (Fin N × Fin N)))
      (g := fun φ => (φ (a k), φ (b k))) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun p _ => ?_
    rw [show ((injs v N).filter fun φ => (φ (a k), φ (b k)) = p)
      = (injs v N).filter fun φ => φ (a k) = p.1 ∧ φ (b k) = p.2 from
        filter_congr fun φ _ => Prod.ext_iff, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun φ hφ => ?_
    rw [(mem_filter.1 hφ).2.1, (mem_filter.1 hφ).2.2]
  rw [fib]
  by_cases ex : ∃ u w : Fin N, u ≠ w
  swap
  · refine sum_eq_zero fun p _ => ?_
    have : p.1 = p.2 := by
      by_contra c; exact ex ⟨_, _, c⟩
    rw [this, hd, sub_self, mul_zero]
  obtain ⟨u0, w0, h0⟩ := ex
  set C := ((injs v N).filter fun φ => φ (a k) = u0 ∧ φ (b k) = w0).card
  have : ∀ p : Fin N × Fin N, (((injs v N).filter fun φ => φ (a k) = p.1 ∧ φ (b k) = p.2).card : ℝ)
      * (z' p.1 p.2 - z p.1 p.2) = C * (z' p.1 p.2 - z p.1 p.2) := by
    intro p
    by_cases c : p.1 = p.2
    · rw [c, hd, sub_self, mul_zero, mul_zero]
    · rw [card_fix (hab k) c h0]
  rw [sum_congr rfl fun p _ => this p, ← mul_sum, Fintype.sum_prod_type, hs, mul_zero]

/-- Distinct adjacency links join distinct pairs. -/
def Simp (a b : Fin m → Fin v) : Prop := ∀ k k', s(a k, b k) = s(a k', b k') → k = k'

lemma three_le {a b : Fin m → Fin v} (hab : ∀ k, a k ≠ b k) (hsm : Simp a b) {k k' : Fin m} (h : k ≠ k') :
    3 ≤ ({a k, b k, a k', b k'} : Finset (Fin v)).card := by
  have : ¬(a k' ∈ ({a k, b k} : Finset _) ∧ b k' ∈ ({a k, b k} : Finset _)) := by
    rintro ⟨h1, h2⟩
    rw [mem_insert, mem_singleton] at h1 h2
    refine h (hsm _ _ ?_)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (hab k')
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) (hab k')
  rw [not_and_or] at this
  rcases this with c | c
  · have : ({a k, b k, a k'} : Finset (Fin v)) ⊆ {a k, b k, a k', b k'} := by
      intro x; simp only [mem_insert, mem_singleton]; tauto
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [mem_insert, mem_singleton, not_or] at c
    rw [card_insert_of_notMem, card_pair (Ne.symm c.2)]
    rw [mem_insert, mem_singleton, not_or]; exact ⟨hab k, Ne.symm c.1⟩
  · have : ({a k, b k, b k'} : Finset (Fin v)) ⊆ {a k, b k, a k', b k'} := by
      intro x; simp only [mem_insert, mem_singleton]; tauto
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [mem_insert, mem_singleton, not_or] at c
    rw [card_insert_of_notMem, card_pair (Ne.symm c.2)]
    rw [mem_insert, mem_singleton, not_or]; exact ⟨hab k, Ne.symm c.1⟩

/-- Maps with the vertices of `S` sent into `Nm`. -/
lemma card_into (S : Finset (Fin v)) (Nm : Finset (Fin N)) :
    (univ.filter fun φ : Fin v → Fin N => ∀ x ∈ S, φ x ∈ Nm).card = Nm.card ^ S.card * N ^ (v - S.card) := by
  have e : (univ.filter fun φ : Fin v → Fin N => ∀ x ∈ S, φ x ∈ Nm)
      = Fintype.piFinset fun x => if x ∈ S then Nm else univ := by
    ext φ
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun h x => ?_, fun h => ⟨mem_univ _, fun x hx => by simpa [hx] using h x⟩⟩
    split_ifs with c
    exacts [h.2 x c, mem_univ _]
  have h1 : (univ.filter fun x : Fin v => x ∈ S) = S := by ext; simp
  have h2 : (univ.filter fun x : Fin v => x ∉ S).card = v - S.card := by
    rw [filter_not, h1, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  rw [e, Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, Fintype.card_fin]
  rw [prod_ite, prod_const, prod_const, h1, h2]

/-- The expansion: only the sets `K` of at least two links contribute, through `Om`. -/
lemma delta_bound {a b : Fin m → Fin v} (hab : ∀ k, a k ≠ b k) (hsm : Simp a b)
    {q : Fin 4 → Fin N} (hq : Function.Injective q) (hN : 4 ≤ N) (z z' : Fin N → Fin N → ℝ)
    (hz : ∀ u w, |z u w| ≤ 1) (hz' : ∀ u w, |z' u w| ≤ 1)
    (hnear : ∀ u w, (∀ s : Fin 8, ¬(u = q (slot s).1 ∧ w = q (slot s).2)) → z' u w = z u w)
    (hd : ∀ u, z' u u = z u u) (hs : ∑ u, ∑ w, (z' u w - z u w) = 0) {c : ℝ} (hc : |c| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) :
    |(∑ φ ∈ injs v N, ∏ k, (c + z' (φ (a k)) (φ (b k)))) - ∑ φ ∈ injs v N, ∏ k, (c + z (φ (a k)) (φ (b k)))|
      ≤ ∑ K ∈ (univ : Finset (Fin m)).powerset.filter (fun K => 2 ≤ K.card),
          ((∑ k1 ∈ K, ∑ s : Fin 8, 2 * |Om z a b K k1 (q (slot s).1) (q (slot s).2)|)
            + (2 + 2 * m) * (m * m * (256 * (N : ℝ) ^ (v - 3)))) := by
  have expand : ∀ y : Fin N → Fin N → ℝ, (∑ φ ∈ injs v N, ∏ k, (c + y (φ (a k)) (φ (b k))))
      = ∑ K ∈ (univ : Finset (Fin m)).powerset, c ^ (m - K.card) * psum y a b K := by
    intro y
    simp only [psum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun φ _ => ?_
    simp only [add_comm c]
    rw [prod_add]
    refine sum_congr rfl fun K _ => ?_
    rw [prod_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, mul_comm]
  rw [expand, expand, ← sum_sub_distrib]
  set U := (univ : Finset (Fin m)).powerset with hU
  have small : ∀ K ∈ U, ¬2 ≤ K.card → c ^ (m - K.card) * psum z' a b K - c ^ (m - K.card) * psum z a b K = 0 := by
    intro K _ hK
    have : K.card = 0 ∨ K.card = 1 := by omega
    rcases this with h | h
    · rw [card_eq_zero] at h
      subst h
      simp [psum]
    · obtain ⟨k, rfl⟩ := card_eq_one.1 h
      rw [psum_one hab z z' hd hs, sub_self]
  rw [← sum_filter_of_ne (p := fun K : Finset (Fin m) => 2 ≤ K.card)
    (fun K hK h => by_contra fun c' => h (small K hK c'))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun K hK => ?_)
  rw [← mul_sub, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hc)).trans ?_
  -- one set `K`
  set inQ : Fin m → (Fin v → Fin N) → Prop := fun k φ =>
    ∃ s : Fin 8, φ (a k) = q (slot s).1 ∧ φ (b k) = q (slot s).2 with hinQ
  set Bad : (Fin v → Fin N) → Prop := fun φ => ∃ k ∈ K, ∃ k' ∈ K, k ≠ k' ∧ inQ k φ ∧ inQ k' φ with hBad
  set d : Fin m → (Fin v → Fin N) → ℝ := fun k φ => z' (φ (a k)) (φ (b k)) - z (φ (a k)) (φ (b k)) with hdd
  have d0 : ∀ k φ, ¬inQ k φ → d k φ = 0 := by
    intro k φ h
    rw [hdd]; dsimp only
    rw [hnear _ _ fun s hs' => h ⟨s, hs'⟩, sub_self]
  have d2 : ∀ k φ, |d k φ| ≤ 2 := fun k φ => by
    refine (abs_sub _ _).trans ?_
    have := hz' (φ (a k)) (φ (b k))
    have := hz (φ (a k)) (φ (b k))
    linarith
  have prod1 : ∀ (y : Fin N → Fin N → ℝ), (∀ u w, |y u w| ≤ 1) → ∀ (S : Finset (Fin m)) (φ : Fin v → Fin N),
      |∏ k ∈ S, y (φ (a k)) (φ (b k))| ≤ 1 := fun y hy S φ => by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hy _ _
  have pt : ∀ φ ∈ injs v N, |(∏ k ∈ K, z' (φ (a k)) (φ (b k)) - ∏ k ∈ K, z (φ (a k)) (φ (b k)))
      - ∑ k1 ∈ K, d k1 φ * ∏ k ∈ K.erase k1, z (φ (a k)) (φ (b k))| ≤ (2 + 2 * m) * (if Bad φ then 1 else 0) := by
    intro φ _
    by_cases hb : Bad φ
    · rw [if_pos hb, mul_one]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · refine (abs_sub _ _).trans ?_
        have := prod1 z' hz' K φ
        have := prod1 z hz K φ
        linarith
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul _ _ 2 fun k1 _ => ?_).trans ?_
        · rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (prod1 z hz _ φ)).trans (d2 _ _)
        · rw [nsmul_eq_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) zero_le_two
          simpa using card_le_univ K
    · rw [if_neg hb, mul_zero]
      by_cases ex : ∃ k0 ∈ K, inQ k0 φ
      · obtain ⟨k0, k0K, h0⟩ := ex
        have other : ∀ k ∈ K, k ≠ k0 → ¬inQ k φ := fun k kK ne h =>
          hb ⟨k, kK, k0, k0K, ne, h, h0⟩
        have eq : ∏ k ∈ K.erase k0, z' (φ (a k)) (φ (b k)) = ∏ k ∈ K.erase k0, z (φ (a k)) (φ (b k)) := by
          refine prod_congr rfl fun k hk => ?_
          have := d0 k φ (other k (mem_of_mem_erase hk) (mem_erase.1 hk).1)
          exact sub_eq_zero.1 this
        have s1 : ∑ k1 ∈ K, d k1 φ * ∏ k ∈ K.erase k1, z (φ (a k)) (φ (b k))
            = d k0 φ * ∏ k ∈ K.erase k0, z (φ (a k)) (φ (b k)) :=
          sum_eq_single_of_mem _ k0K fun k kK ne => by rw [d0 k φ (other k kK ne), zero_mul]
        rw [s1, ← mul_prod_erase K _ k0K, ← mul_prod_erase K (fun k => z (φ (a k)) (φ (b k))) k0K, eq, hdd]
        dsimp only
        rw [← sub_mul, sub_self, abs_zero]
      · push Not at ex
        have e1 : ∏ k ∈ K, z' (φ (a k)) (φ (b k)) = ∏ k ∈ K, z (φ (a k)) (φ (b k)) :=
          prod_congr rfl fun k hk => sub_eq_zero.1 (d0 k φ (ex k hk))
        rw [e1, sub_self, zero_sub, abs_neg, sum_eq_zero fun k hk => by rw [d0 k φ (ex k hk), zero_mul], abs_zero]
  -- the number of bad maps
  set Nm : Finset (Fin N) := univ.image q with hNm
  have cNm : Nm.card = 4 := by
    rw [hNm, card_image_of_injective _ hq, card_univ, Fintype.card_fin]
  have badc : (((injs v N).filter Bad).card : ℝ) ≤ m * m * (256 * (N : ℝ) ^ (v - 3)) := by
    have sub : (injs v N).filter Bad ⊆ (univ : Finset (Fin m × Fin m)).biUnion fun p =>
        if p.1 = p.2 then ∅ else univ.filter fun φ : Fin v → Fin N =>
          ∀ x ∈ ({a p.1, b p.1, a p.2, b p.2} : Finset (Fin v)), φ x ∈ Nm := by
      intro φ hφ
      obtain ⟨_, k, _, k', _, ne, ⟨s, hs1, hs2⟩, ⟨t, ht1, ht2⟩⟩ := mem_filter.1 hφ
      rw [mem_biUnion]
      refine ⟨(k, k'), mem_univ _, ?_⟩
      rw [if_neg ne, mem_filter]
      refine ⟨mem_univ _, fun x hx => ?_⟩
      have qm : ∀ i, q i ∈ Nm := fun i => mem_image_of_mem _ (mem_univ _)
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hs1 ▸ qm _, hs2 ▸ qm _, ht1 ▸ qm _, ht2 ▸ qm _]
    have each : ∀ p : Fin m × Fin m, (if p.1 = p.2 then (∅ : Finset (Fin v → Fin N)) else univ.filter fun φ =>
          ∀ x ∈ ({a p.1, b p.1, a p.2, b p.2} : Finset (Fin v)), φ x ∈ Nm).card ≤ 256 * N ^ (v - 3) := by
      intro p
      split_ifs with h
      · simp
      rw [card_into, cNm]
      have h3 := three_le hab hsm h
      have h4 : ({a p.1, b p.1, a p.2, b p.2} : Finset (Fin v)).card ≤ 4 := by
        refine (card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
        exact Nat.succ_le_succ card_le_two
      refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) (by omega))
      exact (Nat.pow_le_pow_right (by norm_num) h4).trans (by norm_num)
    have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun p _ => each p)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at this
    exact_mod_cast this
  -- the main term
  have main : ∀ k1 ∈ K, |∑ φ ∈ injs v N, d k1 φ * ∏ k ∈ K.erase k1, z (φ (a k)) (φ (b k))|
      ≤ ∑ s : Fin 8, 2 * |Om z a b K k1 (q (slot s).1) (q (slot s).2)| := by
    intro k1 _
    have split : ∀ φ : Fin v → Fin N, d k1 φ = ∑ s : Fin 8,
        if φ (a k1) = q (slot s).1 ∧ φ (b k1) = q (slot s).2
        then z' (q (slot s).1) (q (slot s).2) - z (q (slot s).1) (q (slot s).2) else 0 := by
      intro φ
      by_cases h : inQ k1 φ
      · obtain ⟨s, h1, h2⟩ := h
        rw [sum_eq_single_of_mem s (mem_univ _), if_pos ⟨h1, h2⟩, hdd]
        · dsimp only; rw [h1, h2]
        · intro t _ ne
          refine if_neg fun c' => ne (slot_inj (Prod.ext ?_ ?_))
          · exact hq (c'.1.symm.trans h1)
          · exact hq (c'.2.symm.trans h2)
      · rw [d0 k1 φ h]
        exact (sum_eq_zero fun s _ => if_neg fun c' => h ⟨s, c'⟩).symm
    have eq : ∑ φ ∈ injs v N, d k1 φ * ∏ k ∈ K.erase k1, z (φ (a k)) (φ (b k))
        = ∑ s : Fin 8, (z' (q (slot s).1) (q (slot s).2) - z (q (slot s).1) (q (slot s).2))
            * Om z a b K k1 (q (slot s).1) (q (slot s).2) := by
      simp only [split, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [Om, mul_sum, sum_filter]
      exact sum_congr rfl fun φ _ => by rw [ite_mul, zero_mul]
    rw [eq]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
    have := hz' (q (slot s).1) (q (slot s).2)
    have := hz (q (slot s).1) (q (slot s).2)
    linarith
  set X := psum z' a b K - psum z a b K with hX
  set Mn := ∑ k1 ∈ K, ∑ φ ∈ injs v N, d k1 φ * ∏ k ∈ K.erase k1, z (φ (a k)) (φ (b k)) with hMn
  have diff : |X - Mn| ≤ (2 + 2 * m) * (m * m * (256 * (N : ℝ) ^ (v - 3))) := by
    have eq : X - Mn = ∑ φ ∈ injs v N, ((∏ k ∈ K, z' (φ (a k)) (φ (b k)) - ∏ k ∈ K, z (φ (a k)) (φ (b k)))
        - ∑ k1 ∈ K, d k1 φ * ∏ k ∈ K.erase k1, z (φ (a k)) (φ (b k))) := by
      rw [hX, hMn, psum, psum, sum_comm (s := K), ← sum_sub_distrib, ← sum_sub_distrib]
    rw [eq]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum pt).trans ?_)
    rw [← mul_sum, sum_boole]
    exact mul_le_mul_of_nonneg_left badc (by positivity)
  have mn : |Mn| ≤ ∑ k1 ∈ K, ∑ s : Fin 8, 2 * |Om z a b K k1 (q (slot s).1) (q (slot s).2)| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum main)
  have := abs_sub_abs_le_abs_sub X Mn
  linarith only [this, diff, mn]

/-- Range 2: the complement has small degrees. -/
lemma Om_sparse {a b : Fin m → Fin v} (hsm : Simp a b) (hab : ∀ k, a k ≠ b k) (z : Fin N → Fin N → ℝ)
    (hz : ∀ u w, |z u w| ≤ 1) (H : SimpleGraph (Fin N)) {Δ : ℕ} (hH : ∀ u, (nb H u).card ≤ Δ)
    (hzH : ∀ u w, u ≠ w → ¬H.Adj u w → z u w = 0) {K : Finset (Fin m)} {k1 : Fin m} (h1 : k1 ∈ K)
    (hK : 2 ≤ K.card) (u w : Fin N) : |Om z a b K k1 u w| ≤ Δ * (N : ℝ) ^ (v - 3) := by
  obtain ⟨k2, h2⟩ : (K.erase k1).Nonempty := by
    rw [← card_pos, card_erase_of_mem h1]; omega
  have ne : k2 ≠ k1 := (mem_erase.1 h2).1
  -- an end `t` of `k2` outside the ends of `k1`, the other end being `t'`
  obtain ⟨t, t', t1, t2, tt, adj⟩ : ∃ t t' : Fin v, t ≠ a k1 ∧ t ≠ b k1 ∧ t' ≠ t ∧
      ∀ φ : Fin v → Fin N, Function.Injective φ → z (φ (a k2)) (φ (b k2)) ≠ 0 → H.Adj (φ t') (φ t) := by
    have key : ∀ φ : Fin v → Fin N, Function.Injective φ → z (φ (a k2)) (φ (b k2)) ≠ 0
        → H.Adj (φ (a k2)) (φ (b k2)) := fun φ hφ h => by
      by_contra c
      exact h (hzH _ _ (fun e => hab k2 (hφ e)) c)
    by_cases ca : a k2 ≠ a k1 ∧ a k2 ≠ b k1
    · exact ⟨a k2, b k2, ca.1, ca.2, (hab k2).symm, fun φ hφ h => (key φ hφ h).symm⟩
    refine ⟨b k2, a k2, ?_, ?_, hab k2, key⟩
    · intro c
      have h3 : a k2 = a k1 ∨ a k2 = b k1 := by
        by_contra c'; rw [not_or] at c'; exact ca c'
      rcases h3 with h3 | h3
      · exact hab k2 (h3.trans c.symm)
      · exact ne (hsm _ _ (by rw [h3, c, Sym2.eq_swap]))
    · intro c
      have h3 : a k2 = a k1 ∨ a k2 = b k1 := by
        by_contra c'; rw [not_or] at c'; exact ca c'
      rcases h3 with h3 | h3
      · exact ne (hsm _ _ (by rw [h3, c]))
      · exact hab k2 (h3.trans c.symm)
  set S := (injs v N).filter fun φ => (φ (a k1) = u ∧ φ (b k1) = w) ∧ H.Adj (φ t') (φ t) with hS
  have le : |Om z a b K k1 u w| ≤ S.card := by
    unfold Om
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : (S.card : ℝ) = ∑ φ ∈ (injs v N).filter (fun φ => φ (a k1) = u ∧ φ (b k1) = w),
        if H.Adj (φ t') (φ t) then (1 : ℝ) else 0 := by
      rw [sum_boole, hS, filter_filter]
    rw [this]
    refine sum_le_sum fun φ hφ => ?_
    have inj := mem_injs.1 (mem_filter.1 hφ).1
    split_ifs with h
    · rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hz _ _
    · have : z (φ (a k2)) (φ (b k2)) = 0 := by
        by_contra c; exact h (adj φ inj c)
      rw [prod_eq_zero h2 this, abs_zero]
  have cS : S.card ≤ Δ * N ^ (v - 3) := by
    set R : Finset (Fin v) := {a k1, b k1, t} with hR
    have cR : R.card = 3 := by
      rw [hR, card_insert_of_notMem, card_pair (Ne.symm t2)]
      rw [mem_insert, mem_singleton, not_or]; exact ⟨hab k1, Ne.symm t1⟩
    -- restriction to the other vertices
    set g : (Fin v → Fin N) → ({x : Fin v // x ∉ R} → Fin N) := fun φ x => φ x.1 with hg
    have cardc : Fintype.card ({x : Fin v // x ∉ R} → Fin N) = N ^ (v - 3) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, cR, Fintype.card_fin]
    have := card_le_fibres S g univ (fun _ _ => mem_univ _) Δ fun r _ => by
      set F := S.filter fun φ => g φ = r with hF
      rcases F.eq_empty_or_nonempty with h | ⟨φ0, h0⟩
      · rw [h]; simp
      have mem : ∀ φ ∈ F, (φ (a k1) = u ∧ φ (b k1) = w) ∧ H.Adj (φ t') (φ t) ∧ g φ = r := by
        intro φ hφ
        rw [hF, mem_filter, hS, mem_filter] at hφ
        exact ⟨hφ.1.2.1, hφ.1.2.2, hφ.2⟩
      have off : ∀ φ ∈ F, ∀ x, x ≠ t → φ x = φ0 x := by
        intro φ hφ x hx
        by_cases c1 : x = a k1
        · rw [c1, (mem φ hφ).1.1, (mem φ0 h0).1.1]
        by_cases c2 : x = b k1
        · rw [c2, (mem φ hφ).1.2, (mem φ0 h0).1.2]
        have xR : x ∉ R := by
          simp [hR, c1, c2, hx]
        exact congrFun ((mem φ hφ).2.2.trans (mem φ0 h0).2.2.symm) ⟨x, xR⟩
      refine le_trans ?_ (hH (φ0 t'))
      refine card_le_card_of_injOn (fun φ => φ t) (fun φ hφ => ?_) (fun φ hφ ψ hψ e => ?_)
      · exact mem_coe.2 (mem_nb.2 (off φ hφ t' tt ▸ (mem φ hφ).2.1))
      · funext x
        by_cases c : x = t
        · rw [c]; exact e
        · rw [off φ hφ x c, off ψ hψ x c]
    rw [card_univ, cardc] at this
    exact this
  exact le.trans (by exact_mod_cast cS)

/-- Splitting a function of `φ` along two coordinates and a bilinear bound. -/
lemma bilinear_sum {c d : Fin v} (hcd : c ≠ d) (hv : 2 ≤ v) (hN : 0 < N) (M : Fin N → Fin N → ℝ) {θ : ℝ}
    (hM : ∀ x y : Fin N → ℝ, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → |∑ s, ∑ t, x s * M s t * y t| ≤ θ * N)
    (g1 g2 : (Fin v → Fin N) → ℝ) (h1 : ∀ φ, |g1 φ| ≤ 1) (h2 : ∀ φ, |g2 φ| ≤ 1)
    (i1 : ∀ φ t, g1 (Function.update φ d t) = g1 φ) (i2 : ∀ φ s, g2 (Function.update φ c s) = g2 φ) :
    |∑ φ : Fin v → Fin N, g1 φ * M (φ c) (φ d) * g2 φ| ≤ θ * (N : ℝ) ^ (v - 1) := by
  set F : (Fin v → Fin N) → ℝ := fun φ => g1 φ * M (φ c) (φ d) * g2 φ with hF
  set up : (Fin v → Fin N) → Fin N → Fin N → (Fin v → Fin N) := fun φ s t =>
    Function.update (Function.update φ c s) d t with hup
  -- the change of variables `(φ, s, t) ↔ (φ[c ↦ s][d ↦ t], φ c, φ d)`
  have swap : ∑ φ : Fin v → Fin N, ∑ s, ∑ t, F (up φ s t) = (N : ℝ) ^ 2 * ∑ φ, F φ := by
    have h : ∑ p : (Fin v → Fin N) × Fin N × Fin N, F (up p.1 p.2.1 p.2.2)
        = ∑ p : (Fin v → Fin N) × Fin N × Fin N, F p.1 := by
      set τ : (Fin v → Fin N) × Fin N × Fin N → (Fin v → Fin N) × Fin N × Fin N :=
        fun p => (up p.1 p.2.1 p.2.2, p.1 c, p.1 d) with hτ
      have inv : Function.Involutive τ := by
        rintro ⟨φ, s, t⟩
        have e1 : up φ s t c = s := by
          rw [hup]; dsimp only
          rw [Function.update_of_ne hcd, Function.update_self]
        have e2 : up φ s t d = t := by rw [hup]; dsimp only; rw [Function.update_self]
        have e3 : up (up φ s t) (φ c) (φ d) = φ := by
          funext x
          rw [hup]; dsimp only
          by_cases cd' : x = d
          · subst cd'; rw [Function.update_self]
          rw [Function.update_of_ne cd']
          by_cases cc : x = c
          · subst cc; rw [Function.update_self]
          rw [Function.update_of_ne cc, Function.update_of_ne cd', Function.update_of_ne cc]
        simp only [hτ, e1, e2, e3]
      exact Equiv.sum_comp (inv.toPerm τ) fun p => F p.1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simp only [Fintype.sum_prod_type] at h
    rw [h, mul_sum]
    refine sum_congr rfl fun φ _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have inner : ∀ φ : Fin v → Fin N, |∑ s, ∑ t, F (up φ s t)| ≤ θ * N := by
    intro φ
    have eq : ∀ s t, F (up φ s t) = g1 (Function.update φ c s) * M s t * g2 (Function.update φ d t) := by
      intro s t
      rw [hF, hup]; dsimp only
      rw [i1, Function.update_of_ne hcd, Function.update_self, Function.update_self,
        Function.update_comm hcd, i2]
    simp only [eq]
    exact hM _ _ (fun s => h1 _) (fun t => h2 _)
  have tot : |∑ φ : Fin v → Fin N, ∑ s, ∑ t, F (up φ s t)| ≤ (N : ℝ) ^ v * (θ * N) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun φ _ => inner φ).trans (le_of_eq ?_))
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [swap, abs_mul, abs_of_nonneg (by positivity)] at tot
  have e : (N : ℝ) ^ v * (θ * N) = (N : ℝ) ^ 2 * (θ * (N : ℝ) ^ (v - 1)) := by
    have : v = (v - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ]; ring
  rw [e] at tot
  exact le_of_mul_le_mul_left tot (by positivity)

/-- Range 3: the average of `Om` is small when the matrix has small norm. -/
lemma Om_norm {a b : Fin m → Fin v} (hsm : Simp a b) (hab : ∀ k, a k ≠ b k) (hv : 3 ≤ v) (hN : 0 < N)
    (z : Fin N → Fin N → ℝ) (hz : ∀ u w, |z u w| ≤ 1) (M : Fin N → Fin N → ℝ)
    (hzM : ∀ u w, u ≠ w → z u w = M u w) {θ : ℝ}
    (hM : ∀ x y : Fin N → ℝ, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → |∑ s, ∑ t, x s * M s t * y t| ≤ θ * N)
    {K : Finset (Fin m)} {k1 : Fin m} (h1 : k1 ∈ K) (hK : 2 ≤ K.card) (hM1 : ∀ u w, |M u w| ≤ 1) :
    ∑ u, ∑ w ∈ univ.erase u, |Om z a b K k1 u w|
      ≤ θ * (N : ℝ) ^ (v - 1) + v * v * (N : ℝ) ^ (v - 1) := by
  obtain ⟨k2, h2⟩ : (K.erase k1).Nonempty := by
    rw [← card_pos, card_erase_of_mem h1]; omega
  have ne : k2 ≠ k1 := (mem_erase.1 h2).1
  set c := a k2 with hc
  set d := b k2 with hd
  have cd : c ≠ d := hab k2
  set sg : Fin N → Fin N → ℝ := fun u w => if u = w then 0 else if 0 ≤ Om z a b K k1 u w then 1 else -1 with hsg
  have sg1 : ∀ u w, |sg u w| ≤ 1 := by
    intro u w; rw [hsg]; dsimp only; split_ifs <;> norm_num
  set R := (K.erase k1).erase k2 with hR
  -- the links whose factor does not involve `d`
  set Rg := R.filter fun k => a k ≠ d ∧ b k ≠ d with hRg
  set Rc := R.filter fun k => ¬(a k ≠ d ∧ b k ≠ d) with hRc
  have noc : ∀ k ∈ Rc, a k ≠ c ∧ b k ≠ c := by
    intro k hk
    rw [hRc, mem_filter, hR, mem_erase] at hk
    have kk : k ≠ k2 := hk.1.1
    have hd' : a k = d ∨ b k = d := by
      by_contra c'; rw [not_or] at c'; exact hk.2 c'
    constructor
    · intro e
      rcases hd' with h | h
      · exact cd (e.symm.trans h)
      · exact kk (hsm _ _ (by rw [e, h]))
    · intro e
      rcases hd' with h | h
      · exact kk (hsm _ _ (by rw [e, h, Sym2.eq_swap]))
      · exact cd (e.symm.trans h)
  have pairne : s(a k1, b k1) ≠ s(c, d) := fun e => ne (hsm _ _ e).symm
  set P : Finset (Fin m) → (Fin v → Fin N) → ℝ := fun S φ => ∏ k ∈ S, z (φ (a k)) (φ (b k)) with hP
  have P1 : ∀ S φ, |P S φ| ≤ 1 := fun S φ => by
    rw [hP]; dsimp only; rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hz _ _
  set sgf : (Fin v → Fin N) → ℝ := fun φ => sg (φ (a k1)) (φ (b k1)) with hsgf
  set G : (Fin v → Fin N) → ℝ := fun φ => sgf φ * P (K.erase k1) φ with hG
  set G' : (Fin v → Fin N) → ℝ := fun φ => sgf φ * (P Rg φ * (M (φ c) (φ d) * P Rc φ)) with hG'
  have G1 : ∀ φ, |G φ| ≤ 1 := fun φ => by
    rw [hG]; dsimp only; rw [abs_mul]
    exact mul_le_one₀ (sg1 _ _) (abs_nonneg _) (P1 _ _)
  have G1' : ∀ φ, |G' φ| ≤ 1 := fun φ => by
    rw [hG']; dsimp only; rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_one₀ (sg1 _ _) (by positivity)
      (mul_le_one₀ (P1 _ _) (by positivity) (mul_le_one₀ (hM1 _ _) (abs_nonneg _) (P1 _ _)))
  have GG : ∀ φ ∈ injs v N, G φ = G' φ := by
    intro φ hφ
    have inj := mem_injs.1 hφ
    rw [hG, hG']; dsimp only
    congr 1
    rw [hP]; dsimp only
    rw [← mul_prod_erase _ _ h2, ← hR, ← hzM _ _ (fun e => cd (inj e)),
      ← prod_filter_mul_prod_filter_not R (fun k => a k ≠ d ∧ b k ≠ d), ← hRg, ← hRc]
    ring
  -- the sum of the absolute values
  have e1 : ∑ u, ∑ w ∈ univ.erase u, |Om z a b K k1 u w| = ∑ φ ∈ injs v N, G φ := by
    have h3 : ∀ u w : Fin N, (if w = u then 0 else |Om z a b K k1 u w|) = sg u w * Om z a b K k1 u w := by
      intro u w
      rw [hsg]; dsimp only
      by_cases c' : u = w
      · subst c'; simp
      rw [if_neg (Ne.symm c'), if_neg c']
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (not_le.1 h)]; ring
    have h4 : ∀ u : Fin N, ∑ w ∈ univ.erase u, |Om z a b K k1 u w| = ∑ w, sg u w * Om z a b K k1 u w := by
      intro u
      simp only [← h3]
      rw [sum_ite, sum_const_zero, zero_add]
      congr 1
      ext w; simp
    simp only [h4]
    have h5 : ∀ u w : Fin N, sg u w * Om z a b K k1 u w
        = ∑ φ ∈ (injs v N).filter (fun φ => (φ (a k1), φ (b k1)) = (u, w)), G φ := by
      intro u w
      rw [Om, mul_sum]
      refine sum_congr (filter_congr fun φ _ => by rw [Prod.mk_inj]) fun φ hφ => ?_
      have e := Prod.mk_inj.1 (mem_filter.1 hφ).2
      rw [hG, hsgf]; dsimp only; rw [e.1, e.2]
    simp only [h5]
    rw [← Fintype.sum_prod_type (f := fun p : Fin N × Fin N =>
      ∑ φ ∈ (injs v N).filter (fun φ => (φ (a k1), φ (b k1)) = p), G φ)]
    exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  -- non injective maps
  have nic : ((univ.filter fun φ : Fin v → Fin N => ¬Function.Injective φ).card : ℝ) ≤ v * v * (N : ℝ) ^ (v - 1) := by
    have sub : (univ.filter fun φ : Fin v → Fin N => ¬Function.Injective φ)
        ⊆ (univ : Finset (Fin v × Fin v)).biUnion fun p =>
          if p.1 = p.2 then ∅ else univ.filter fun φ : Fin v → Fin N => φ p.1 = φ p.2 := by
      intro φ hφ
      have := (mem_filter.1 hφ).2
      simp only [Function.Injective, not_forall] at this
      obtain ⟨x, y, e, n⟩ := this
      exact mem_biUnion.2 ⟨(x, y), mem_univ _, by rw [if_neg n, mem_filter]; exact ⟨mem_univ _, e⟩⟩
    have each : ∀ p : Fin v × Fin v, (if p.1 = p.2 then (∅ : Finset (Fin v → Fin N))
        else univ.filter fun φ => φ p.1 = φ p.2).card ≤ N ^ (v - 1) := by
      intro p
      split_ifs with h
      · simp
      set g : (Fin v → Fin N) → ({x : Fin v // x ≠ p.1} → Fin N) := fun φ x => φ x.1 with hg
      have cardc : Fintype.card ({x : Fin v // x ≠ p.1} → Fin N) = N ^ (v - 1) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Fintype.card_fin]
      rw [← cardc, ← card_univ]
      refine card_le_card_of_injOn g (fun _ _ => mem_coe.2 (mem_univ _)) fun φ hφ ψ hψ e => ?_
      have h1' := (mem_filter.1 (mem_coe.1 hφ)).2
      have h2' := (mem_filter.1 (mem_coe.1 hψ)).2
      funext x
      by_cases c' : x = p.1
      · rw [c', h1', h2']
        exact congrFun e ⟨p.2, Ne.symm h⟩
      · exact congrFun e ⟨x, c'⟩
    have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun p _ => each p)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at this
    exact_mod_cast this
  have e2 : ∑ φ ∈ injs v N, G φ
      = (∑ φ : Fin v → Fin N, G' φ) - ∑ φ ∈ univ.filter (fun φ => ¬Function.Injective φ), G' φ := by
    rw [sum_congr rfl GG, ← sum_filter_add_sum_filter_not (univ : Finset (Fin v → Fin N)) Function.Injective G',
      injs]
    ring
  have bad : |∑ φ ∈ univ.filter (fun φ : Fin v → Fin N => ¬Function.Injective φ), G' φ| ≤ v * v * (N : ℝ) ^ (v - 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun φ _ => G1' φ).trans ?_)
    rw [nsmul_eq_mul, mul_one]
    exact nic
  have main : |∑ φ : Fin v → Fin N, G' φ| ≤ θ * (N : ℝ) ^ (v - 1) := by
    -- the factor `sg`, attached to the side which contains no forbidden vertex
    have inv : ∀ (S : Finset (Fin m)) (t : Fin v), (∀ k ∈ S, a k ≠ t ∧ b k ≠ t) → ∀ (φ : Fin v → Fin N) x,
        P S (Function.update φ t x) = P S φ := by
      intro S t hS φ x
      rw [hP]; dsimp only
      exact prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (hS k hk).1, Function.update_of_ne (hS k hk).2]
    have gd : ∀ k ∈ Rg, a k ≠ d ∧ b k ≠ d := fun k hk => (mem_filter.1 hk).2
    have sginv : ∀ (t : Fin v), a k1 ≠ t → b k1 ≠ t → ∀ (φ : Fin v → Fin N) x,
        sgf (Function.update φ t x) = sgf φ := by
      intro t t1 t2 φ x
      rw [hsgf]; dsimp only
      rw [Function.update_of_ne t1, Function.update_of_ne t2]
    by_cases side : a k1 ≠ d ∧ b k1 ≠ d
    · have : ∀ φ, G' φ = (sgf φ * P Rg φ) * M (φ c) (φ d) * P Rc φ := fun φ => by rw [hG']; ring
      simp only [this]
      refine bilinear_sum cd (by omega) hN M hM _ _ (fun φ => ?_) (P1 _) (fun φ t => ?_) (inv _ _ noc)
      · rw [abs_mul]; exact mul_le_one₀ (sg1 _ _) (abs_nonneg _) (P1 _ _)
      · rw [sginv d side.1 side.2, inv _ _ gd]
    · have nc : a k1 ≠ c ∧ b k1 ≠ c := by
        have h' : a k1 = d ∨ b k1 = d := by
          by_contra c'; rw [not_or] at c'; exact side c'
        constructor
        · intro e
          rcases h' with h | h
          · exact cd (e.symm.trans h)
          · exact pairne (by rw [e, h])
        · intro e
          rcases h' with h | h
          · exact pairne (by rw [e, h, Sym2.eq_swap])
          · exact cd (e.symm.trans h)
      have : ∀ φ, G' φ = P Rg φ * M (φ c) (φ d) * (sgf φ * P Rc φ) := fun φ => by rw [hG']; ring
      simp only [this]
      refine bilinear_sum cd (by omega) hN M hM _ _ (P1 _) (fun φ => ?_) (inv _ _ gd) (fun φ s => ?_)
      · rw [abs_mul]; exact mul_le_one₀ (sg1 _ _) (abs_nonneg _) (P1 _ _)
      · rw [sginv c nc.1 nc.2, inv _ _ noc]
  rw [e1, e2]
  have := abs_le.1 main
  have := abs_le.1 bad
  linarith

end

end BoundedDegree.Local
