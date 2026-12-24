module

public import DenseHost.Switch.Spectral
public import DenseHost.Switch.TrailMain

@[expose] public section

/-!
# Subgraph counts and their variation under an exchange (Section 8)

* `embs F H`: the embeddings of `F` into `H`, `inj F H = |embs F H|`;
* `rt F p q H u w`: embeddings with `p ↦ u`, `q ↦ w` of `F` minus the edge `pq` into `H`;
* `inj_toggle`: the change of `inj F H` under an exchange along a trail, up to `O(Δ^(v-3))`;
* `card_le_of_three`, `card_two`: extension counts;
* `outer_edges`: in a connected graph at least `v - |W|` edges have an end outside `W ≠ ∅`.
-/

namespace DenseHost.Motifs

open Finset OneFactorizations OneFactorizations.Sequential DenseHost.Switch
open scoped Classical

noncomputable section

variable {N v n : ℕ}

/-- The embeddings of `F` into `H`. -/
def embs (F : SimpleGraph (Fin v)) (H : SimpleGraph (Fin N)) : Finset (Fin v ↪ Fin N) :=
  univ.filter fun φ => ∀ a b, F.Adj a b → H.Adj (φ a) (φ b)

lemma mem_embs {F : SimpleGraph (Fin v)} {H : SimpleGraph (Fin N)} {φ : Fin v ↪ Fin N} :
    φ ∈ embs F H ↔ ∀ a b, F.Adj a b → H.Adj (φ a) (φ b) := by simp [embs]

lemma inj_eq (F : SimpleGraph (Fin v)) (H : SimpleGraph (Fin N)) : inj F H = ((embs F H).card : ℝ) := by
  unfold inj embs
  congr 2
  refine filter_congr fun φ _ => ?_
  rw [SimpleGraph.map_le_iff_le_comap]
  exact Iff.rfl

/-- A connected graph with a cycle has at least as many edges as vertices. -/
lemma v_le_edges {F : SimpleGraph (Fin v)} (hF : F.Connected) (hc : ¬F.IsAcyclic) : v ≤ F.edgeFinset.card := by
  have h1 := hF.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1
  rcases h1.lt_or_eq with h | h
  · omega
  · exfalso
    refine hc (SimpleGraph.isTree_iff_connected_and_card.2 ⟨hF, ?_⟩).isAcyclic
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Fintype.card_fin]
    omega

/-- A graph with a cycle has at least three vertices. -/
lemma three_le {F : SimpleGraph (Fin v)} (hc : ¬F.IsAcyclic) : 3 ≤ v := by
  unfold SimpleGraph.IsAcyclic at hc
  push Not at hc
  obtain ⟨a, w, hw⟩ := hc
  have h1 := hw.three_le_length
  have h2 := hw.support_nodup.length_le_card
  rw [List.length_tail, w.length_support, Fintype.card_fin] at h2
  omega

/-! ## Extension counts -/

/-- Embeddings with prescribed values on a set `R` of at least `r ≥ 1` vertices. -/
lemma card_prescribed {F : SimpleGraph (Fin v)} (hF : F.Connected) (K : SimpleGraph (Fin N)) {Δ r : ℕ} (hΔ : 1 ≤ Δ)
    (hK : ∀ u, (univ.filter (K.Adj u)).card ≤ Δ) (R : Finset (Fin v)) (hr : r ≤ R.card) (hr0 : 0 < r)
    (ψ : Fin v → Fin N) : ((embs F K).filter fun φ => ∀ a ∈ R, φ a = ψ a).card ≤ Δ ^ (v - r) := by
  have hRv : R.card ≤ v := by simpa using card_le_univ R
  have h := card_ext_le hF K hK (v - R.card) R (card_pos.1 (by omega)) (by omega) ψ
  refine le_trans ?_ (h.trans (Nat.pow_le_pow_right hΔ (by omega)))
  refine card_le_card_of_injOn (fun φ : Fin v ↪ Fin N => ⇑φ) (fun φ hφ => ?_)
    (fun a _ b _ hab => DFunLike.coe_injective hab)
  obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hφ)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h2, mem_embs.1 h1⟩)

/-- A family of embeddings which all agree on three vertices (depending only on the family) is small. -/
lemma card_agree {F : SimpleGraph (Fin v)} (hF : F.Connected) (K : SimpleGraph (Fin N)) {Δ r : ℕ} (hΔ : 1 ≤ Δ)
    (hK : ∀ u, (univ.filter (K.Adj u)).card ≤ Δ) (R : Finset (Fin v)) (hr : r ≤ R.card) (hr0 : 0 < r)
    (T : Finset (Fin v ↪ Fin N)) (hT : T ⊆ embs F K) (hag : ∀ φ ∈ T, ∀ φ' ∈ T, ∀ a ∈ R, φ a = φ' a) :
    T.card ≤ Δ ^ (v - r) := by
  rcases T.eq_empty_or_nonempty with h | ⟨φ0, h0⟩
  · simp [h]
  refine le_trans (card_le_card fun φ hφ => ?_) (card_prescribed hF K hΔ hK R hr hr0 φ0)
  exact mem_filter.2 ⟨hT hφ, fun a ha => hag φ hφ φ0 h0 a ha⟩

/-! ## Rooted counts -/

/-- Embeddings with `p ↦ u`, `q ↦ w` of `F` minus the edge `pq` into `H`. -/
def rt (F : SimpleGraph (Fin v)) (p q : Fin v) (H : SimpleGraph (Fin N)) (u w : Fin N) : Finset (Fin v ↪ Fin N) :=
  univ.filter fun φ => φ p = u ∧ φ q = w ∧ ∀ a b, F.Adj a b → s(a, b) ≠ s(p, q) → H.Adj (φ a) (φ b)

/-- The ordered pairs of adjacent vertices. -/
def darts (F : SimpleGraph (Fin v)) : Finset (Fin v × Fin v) := univ.filter fun d => F.Adj d.1 d.2

lemma card_darts_le (F : SimpleGraph (Fin v)) : (darts F).card ≤ v ^ 2 := by
  refine (card_filter_le _ _).trans ?_
  simp [sq]

lemma card_rt_le {F : SimpleGraph (Fin v)} (hF : F.Connected) {H K : SimpleGraph (Fin N)} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hK : ∀ u, (univ.filter (K.Adj u)).card ≤ Δ) (hHK : H ≤ K) {p q : Fin v} (hpq : p ≠ q) {u w : Fin N}
    (huw : K.Adj u w) : (rt F p q H u w).card ≤ Δ ^ (v - 2) := by
  refine card_agree hF K hΔ (fun u => by convert hK u) {p, q} (le_of_eq (card_pair hpq).symm) two_pos _ (fun φ hφ => ?_) (fun φ hφ φ' hφ' a ha => ?_)
  · obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hφ
    refine mem_embs.2 fun a b hab => ?_
    by_cases h : s(a, b) = s(p, q)
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h1, h2]; exact huw
      · rw [h1, h2]; exact huw.symm
    · exact hHK (h3 a b hab h)
  · obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hφ
    obtain ⟨-, h1', h2', -⟩ := mem_filter.1 hφ'
    rcases mem_insert.1 ha with rfl | ha
    · rw [h1, h1']
    · rw [mem_singleton.1 ha, h2, h2']

/-! ## The variation under an exchange -/

/-- The sign of the step `i`: added edges count `+1`, removed edges `-1`. -/
def eps (H : SimpleGraph (Fin N)) (c : Fin (n + 2) → Fin N) (i : Fin (n + 2)) : ℝ :=
  if H.Adj (c i) (c (i + 1)) then -1 else 1

lemma abs_eps (H : SimpleGraph (Fin N)) (c : Fin (n + 2) → Fin N) (i : Fin (n + 2)) : |eps H c i| = 1 := by
  unfold eps; split_ifs <;> simp

/-- The main term of the variation. -/
def mainVar (F : SimpleGraph (Fin v)) (H : SimpleGraph (Fin N)) (c : Fin (n + 2) → Fin N) : ℝ :=
  ∑ i, eps H c i * ∑ d ∈ darts F, ((rt F d.1 d.2 H (c i) (c (i + 1))).card : ℝ)

/-- The constant of the error in `inj_toggle`. -/
def Ce (v n : ℕ) : ℝ := 1 + ((n : ℝ) + 2) ^ 2 * (v : ℝ) ^ 4 + ((n : ℝ) + 2) * (v : ℝ) ^ 2

lemma Ce_nonneg (v n : ℕ) : 0 ≤ Ce v n := by unfold Ce; positivity

set_option maxHeartbeats 800000 in
/-- **The variation of a subgraph count** along an exchange. -/
theorem inj_toggle {F : SimpleGraph (Fin v)} (hF : F.Connected) (hv : 3 ≤ v) {H : SimpleGraph (Fin N)}
    {c : Fin (n + 2) → Fin N} (hinj : Function.Injective (es c)) (hne : ∀ i, c i ≠ c (i + 1)) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hK : ∀ u, (univ.filter ((H ⊔ cycG c).Adj u)).card ≤ Δ) :
    |inj F (toggle H c) - inj F H - mainVar F H c| ≤ Ce v n * (N : ℝ) * (Δ : ℝ) ^ (v - 1) * 0 +
      Ce v n * ((embs F (H ⊔ cycG c)).filter fun φ => ∃ a b a' b' i i', i ≠ i' ∧ F.Adj a b ∧ F.Adj a' b' ∧
        s(φ a, φ b) = es c i ∧ s(φ a', φ b') = es c i').card := by
  set K := H ⊔ cycG c with hKdef
  set B := (embs F K).filter fun φ => ∃ a b a' b' i i', i ≠ i' ∧ F.Adj a b ∧ F.Adj a' b' ∧
    s(φ a, φ b) = es c i ∧ s(φ a', φ b') = es c i' with hB
  rw [mul_zero, zero_add]
  have hcyc : ∀ i, (cycG c).Adj (c i) (c (i + 1)) := fun i => (cycG_adj_iff c _ _).2 ⟨hne i, i, rfl⟩
  have htK : toggle H c ≤ K := by
    intro x y h
    rcases (toggle_adj H c x y).1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  -- the three indicators
  set I : SimpleGraph (Fin N) → (Fin v ↪ Fin N) → ℝ := fun G φ => if φ ∈ embs F G then 1 else 0 with hI
  set J : (Fin v ↪ Fin N) → Fin (n + 2) → Fin v × Fin v → ℝ :=
    fun φ i d => if φ ∈ rt F d.1 d.2 H (c i) (c (i + 1)) then 1 else 0 with hJ
  have hsum : ∀ G : SimpleGraph (Fin N), inj F G = ∑ φ, I G φ := by
    intro G
    rw [inj_eq, hI]
    simp only [sum_boole, filter_mem_eq_inter, univ_inter]
  have hmain : mainVar F H c = ∑ φ, ∑ i, eps H c i * ∑ d ∈ darts F, J φ i d := by
    unfold mainVar
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [hJ]; simp only [sum_boole, filter_mem_eq_inter, univ_inter]
  have hpt : ∀ φ, |I (toggle H c) φ - I H φ - ∑ i, eps H c i * ∑ d ∈ darts F, J φ i d| ≤
      Ce v n * (if φ ∈ B then 1 else 0) := by
    intro φ
    -- a term of the main sum forces `φ` into `K`, with a hit at `i`
    have hJK : ∀ i, ∀ d ∈ darts F, J φ i d ≠ 0 →
        φ ∈ embs F K ∧ F.Adj d.1 d.2 ∧ s(φ d.1, φ d.2) = es c i := by
      intro i d hd h
      have h' : φ ∈ rt F d.1 d.2 H (c i) (c (i + 1)) := by
        by_contra hn; exact h (by rw [hJ]; exact if_neg hn)
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 h'
      refine ⟨mem_embs.2 fun a b hab => ?_, (mem_filter.1 hd).2, by unfold es; rw [h1, h2]⟩
      by_cases hs : s(a, b) = s(d.1, d.2)
      · have hcad : K.Adj (c i) (c (i + 1)) := Or.inr (hcyc i)
        rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [h1, h2]; exact hcad
        · rw [h1, h2]; exact hcad.symm
      · exact Or.inl (h3 a b hab hs)
    have hIK : ∀ G, G ≤ K → I G φ ≠ 0 → φ ∈ embs F K := by
      intro G hG h
      have : φ ∈ embs F G := by by_contra hn; exact h (by rw [hI]; exact if_neg hn)
      exact mem_embs.2 fun a b hab => hG (mem_embs.1 this a b hab)
    have hI01 : ∀ G, 0 ≤ I G φ ∧ I G φ ≤ 1 := fun G => by rw [hI]; dsimp only; split_ifs <;> norm_num
    by_cases hφK : φ ∈ embs F K
    swap
    · have h1 : I (toggle H c) φ = 0 := by by_contra h; exact hφK (hIK _ htK h)
      have h2 : I H φ = 0 := by by_contra h; exact hφK (hIK _ le_sup_left h)
      have h3 : ∀ i, ∑ d ∈ darts F, J φ i d = 0 := fun i => sum_eq_zero fun d hd => by
        by_contra h; exact hφK (hJK i d hd h).1
      simp only [h1, h2, h3, mul_zero, sum_const_zero, sub_self, abs_zero]
      exact mul_nonneg (Ce_nonneg _ _) (by split_ifs <;> norm_num)
    by_cases hφB : φ ∈ B
    · rw [if_pos hφB, mul_one]
      have h1 : |∑ i, eps H c i * ∑ d ∈ darts F, J φ i d| ≤ ((n : ℝ) + 2) * (v : ℝ) ^ 2 := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have h2 : ∀ i ∈ (univ : Finset (Fin (n + 2))), |eps H c i * ∑ d ∈ darts F, J φ i d| ≤ (v : ℝ) ^ 2 := by
          intro i _
          rw [abs_mul, abs_eps, one_mul, abs_of_nonneg (sum_nonneg fun d _ => by rw [hJ]; dsimp only; split_ifs <;> norm_num)]
          calc _ ≤ ∑ _d ∈ darts F, (1 : ℝ) := sum_le_sum fun d _ => by rw [hJ]; dsimp only; split_ifs <;> norm_num
            _ ≤ (v : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast card_darts_le F
        refine (sum_le_sum h2).trans_eq ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have h3 : |I (toggle H c) φ - I H φ| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hI01 (toggle H c), hI01 H]
      refine (abs_sub _ _).trans ?_
      have h4 : 0 ≤ ((n : ℝ) + 2) ^ 2 * (v : ℝ) ^ 4 := by positivity
      unfold Ce; linarith
    · rw [if_neg hφB, mul_zero]
      refine le_of_eq (abs_eq_zero.2 ?_)
      by_cases hhit : ∃ a b i, F.Adj a b ∧ s(φ a, φ b) = es c i
      swap
      · -- no edge of the trail is used
        have h1 : I (toggle H c) φ = I H φ := by
          have : φ ∈ embs F (toggle H c) ↔ φ ∈ embs F H := by
            simp only [mem_embs]
            refine forall_congr' fun a => forall_congr' fun b => imp_congr_right fun hab => ?_
            have : ¬(cycG c).Adj (φ a) (φ b) := by
              rw [cycG_adj_iff]
              rintro ⟨-, i, hi⟩
              exact hhit ⟨a, b, i, hab, hi.symm⟩
            rw [toggle_adj]; tauto
          rw [hI]; exact if_congr this rfl rfl
        have h2 : ∀ i, ∑ d ∈ darts F, J φ i d = 0 := fun i => sum_eq_zero fun d hd => by
          by_contra h
          exact hhit ⟨d.1, d.2, i, (hJK i d hd h).2⟩
        simp only [h1, h2, mul_zero, sum_const_zero, sub_self]
      · obtain ⟨a, b, i, hab, hi⟩ := hhit
        -- one orientation of the edge
        obtain ⟨p, q, hpqA, hp, hq⟩ : ∃ p q, F.Adj p q ∧ φ p = c i ∧ φ q = c (i + 1) := by
          rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨a, b, hab, h1, h2⟩
          · exact ⟨b, a, hab.symm, h2, h1⟩
        have honly : ∀ a' b' i', F.Adj a' b' → s(φ a', φ b') = es c i' → i' = i ∧ s(a', b') = s(p, q) := by
          intro a' b' i' hab' hi'
          have hii : i' = i := by
            by_contra h
            exact hφB (mem_filter.2 ⟨hφK, a', b', a, b, i', i, h, hab', hab, hi', hi⟩)
          refine ⟨hii, ?_⟩
          apply Sym2.map.injective φ.injective
          rw [Sym2.map_mk, Sym2.map_mk, hi', hii]
          unfold es; rw [hp, hq]
        have hJ0 : ∀ i' d, d ∈ darts F → (i' ≠ i ∨ d ≠ (p, q)) → J φ i' d = 0 := by
          intro i' d hd h
          by_contra hn
          obtain ⟨-, hdA, hds⟩ := hJK i' d hd hn
          obtain ⟨hii, hsd⟩ := honly d.1 d.2 i' hdA hds
          rcases h with h | h
          · exact h hii
          · have hr : φ ∈ rt F d.1 d.2 H (c i') (c (i' + 1)) := by
              by_contra h'; exact hn (by rw [hJ]; exact if_neg h')
            obtain ⟨-, h1, -, -⟩ := mem_filter.1 hr
            rcases Sym2.eq_iff.1 hsd with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact h (Prod.ext e1 e2)
            · rw [e1, hii, hq] at h1
              exact hne i h1.symm
        have hpqd : (p, q) ∈ darts F := mem_filter.2 ⟨mem_univ _, hpqA⟩
        have hsum1 : ∑ i', eps H c i' * ∑ d ∈ darts F, J φ i' d = eps H c i * J φ i (p, q) := by
          rw [sum_eq_single i]
          · rw [sum_eq_single (p, q)]
            · exact fun d hd h => hJ0 i d hd (Or.inr h)
            · exact fun h => absurd hpqd h
          · intro i' _ h
            rw [sum_eq_zero fun d hd => hJ0 i' d hd (Or.inl h), mul_zero]
          · exact fun h => absurd (mem_univ _) h
        rw [hsum1]
        -- the other edges are not on the trail
        set Q : Prop := ∀ a b, F.Adj a b → s(a, b) ≠ s(p, q) → H.Adj (φ a) (φ b) with hQ
        have hoth : ∀ a' b', F.Adj a' b' → s(a', b') ≠ s(p, q) → ((toggle H c).Adj (φ a') (φ b') ↔ H.Adj (φ a') (φ b')) := by
          intro a' b' hab' h
          have : ¬(cycG c).Adj (φ a') (φ b') := by
            rw [cycG_adj_iff]
            rintro ⟨-, i', hi'⟩
            exact h (honly a' b' i' hab' hi'.symm).2
          rw [toggle_adj]; tauto
        have hmem : ∀ G : SimpleGraph (Fin N), (∀ a' b', F.Adj a' b' → s(a', b') ≠ s(p, q) →
            (G.Adj (φ a') (φ b') ↔ H.Adj (φ a') (φ b'))) → (φ ∈ embs F G ↔ Q ∧ G.Adj (c i) (c (i + 1))) := by
          intro G hG
          rw [mem_embs]
          constructor
          · intro h
            refine ⟨fun a' b' h1 h2 => (hG a' b' h1 h2).1 (h a' b' h1), ?_⟩
            rw [← hp, ← hq]; exact h p q hpqA
          · rintro ⟨h1, h2⟩ a' b' hab'
            by_cases h : s(a', b') = s(p, q)
            · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hp, hq]; exact h2
              · rw [hp, hq]; exact h2.symm
            · exact (hG a' b' hab' h).2 (h1 a' b' hab' h)
        have hJpq : J φ i (p, q) = if Q then 1 else 0 := by
          rw [hJ]; refine if_congr ?_ rfl rfl
          simp only [rt, mem_filter, mem_univ, true_and, hp, hq, hQ]
        have ht : I (toggle H c) φ = if Q ∧ ¬H.Adj (c i) (c (i + 1)) then 1 else 0 := by
          rw [hI]; refine if_congr ?_ rfl rfl
          rw [hmem _ hoth, toggle_step' hne]
        have hH : I H φ = if Q ∧ H.Adj (c i) (c (i + 1)) then 1 else 0 := by
          rw [hI]; exact if_congr (hmem H fun _ _ _ _ => Iff.rfl) rfl rfl
        rw [ht, hH, hJpq]
        unfold eps
        by_cases h1 : Q <;> by_cases h2 : H.Adj (c i) (c (i + 1)) <;> simp [h1, h2]
  rw [hsum, hsum, hmain, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun φ _ => hpt φ).trans_eq ?_)
  rw [← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter]

/-- Few embeddings use two different edges of the trail. -/
theorem card_two {F : SimpleGraph (Fin v)} (hF : F.Connected) {H : SimpleGraph (Fin N)} {c : Fin (n + 2) → Fin N}
    (hinj : Function.Injective (es c)) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hK : ∀ u, (univ.filter ((H ⊔ cycG c).Adj u)).card ≤ Δ) :
    (((embs F (H ⊔ cycG c)).filter fun φ => ∃ a b a' b' i i', i ≠ i' ∧ F.Adj a b ∧ F.Adj a' b' ∧
        s(φ a, φ b) = es c i ∧ s(φ a', φ b') = es c i').card : ℝ) ≤ Ce v n * (Δ : ℝ) ^ (v - 3) := by
  set K := H ⊔ cycG c with hKdef
  set T : (Fin (n + 2) × Fin (n + 2)) × ((Fin v × Fin v) × (Fin v × Fin v)) → Finset (Fin v ↪ Fin N) := fun t =>
    (embs F K).filter fun φ => t.1.1 ≠ t.1.2 ∧ F.Adj t.2.1.1 t.2.1.2 ∧ F.Adj t.2.2.1 t.2.2.2 ∧
      φ t.2.1.1 = c t.1.1 ∧ φ t.2.1.2 = c (t.1.1 + 1) ∧ φ t.2.2.1 = c t.1.2 ∧ φ t.2.2.2 = c (t.1.2 + 1) with hT
  have hsub : ((embs F K).filter fun φ => ∃ a b a' b' i i', i ≠ i' ∧ F.Adj a b ∧ F.Adj a' b' ∧
      s(φ a, φ b) = es c i ∧ s(φ a', φ b') = es c i') ⊆ univ.biUnion T := by
    intro φ hφ
    obtain ⟨h1, a, b, a', b', i, i', hii, hab, hab', hs, hs'⟩ := mem_filter.1 hφ
    have orient : ∀ a b : Fin v, F.Adj a b → ∀ i, s(φ a, φ b) = es c i →
        ∃ p q, F.Adj p q ∧ φ p = c i ∧ φ q = c (i + 1) := by
      intro a b hab i hi
      rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, b, hab, h1, h2⟩
      · exact ⟨b, a, hab.symm, h2, h1⟩
    obtain ⟨p, q, hpq, hp, hq⟩ := orient a b hab i hs
    obtain ⟨p', q', hpq', hp', hq'⟩ := orient a' b' hab' i' hs'
    exact mem_biUnion.2 ⟨((i, i'), ((p, q), (p', q'))), mem_univ _,
      mem_filter.2 ⟨h1, hii, hpq, hpq', hp, hq, hp', hq'⟩⟩
  have hbd : ∀ t, (T t).card ≤ Δ ^ (v - 3) := by
    intro t
    obtain ⟨⟨i, i'⟩, ⟨⟨p, q⟩, ⟨p', q'⟩⟩⟩ := t
    rcases (T ((i, i'), ((p, q), (p', q')))).eq_empty_or_nonempty with h | ⟨φ0, h0⟩
    · rw [h]; simp
    obtain ⟨-, hii, hpq, hpq', hp, hq, hp', hq'⟩ := mem_filter.1 h0
    have h3 : 3 ≤ ({p, q, p', q'} : Finset (Fin v)).card := by
      by_contra hcon
      have h2 : ({p, q} : Finset (Fin v)) = {p, q, p', q'} := by
        refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · simp only [mem_insert, mem_singleton] at hx ⊢; tauto
        · rw [card_pair hpq.ne]; omega
      have hmem : ∀ x, x = p' ∨ x = q' → x = p ∨ x = q := by
        intro x hx
        have : x ∈ ({p, q, p', q'} : Finset (Fin v)) := by
          simp only [mem_insert, mem_singleton]; tauto
        rw [← h2] at this
        simpa using this
      have hsym : s(p', q') = s(p, q) := by
        rcases hmem p' (Or.inl rfl) with h | h <;> rcases hmem q' (Or.inr rfl) with h' | h'
        · exact absurd (h.trans h'.symm) hpq'.ne
        · rw [h, h']
        · rw [h, h', Sym2.eq_swap]
        · exact absurd (h.trans h'.symm) hpq'.ne
      apply hii
      apply hinj
      have := congrArg (Sym2.map φ0) hsym
      rw [Sym2.map_mk, Sym2.map_mk, hp, hq, hp', hq'] at this
      exact this.symm
    refine card_agree hF K hΔ (fun u => by convert hK u) _ h3 (by norm_num) _ (filter_subset _ _) (fun φ hφ φ' hφ' x hx => ?_)
    obtain ⟨-, -, -, -, e1, e2, e3, e4⟩ := mem_filter.1 hφ
    obtain ⟨-, -, -, -, f1, f2, f3, f4⟩ := mem_filter.1 hφ'
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact e1.trans f1.symm
    · exact e2.trans f2.symm
    · exact e3.trans f3.symm
    · exact e4.trans f4.symm
  have h := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun t _ => hbd t))
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at h
  have h' : (((embs F K).filter fun φ => ∃ a b a' b' i i', i ≠ i' ∧ F.Adj a b ∧ F.Adj a' b' ∧
      s(φ a, φ b) = es c i ∧ s(φ a', φ b') = es c i').card : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * (v : ℝ) ^ 4 * (Δ : ℝ) ^ (v - 3) := by
    refine (Nat.cast_le.2 h).trans_eq ?_
    push_cast; ring
  refine h'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h4 : 0 ≤ ((n : ℝ) + 2) * (v : ℝ) ^ 2 := by positivity
  unfold Ce; linarith

/-- The variation of a subgraph count, up to `O(Δ^(v-3))`. -/
theorem abs_inj_toggle_sub {F : SimpleGraph (Fin v)} (hF : F.Connected) (hv : 3 ≤ v) {H : SimpleGraph (Fin N)}
    {c : Fin (n + 2) → Fin N} (hinj : Function.Injective (es c)) (hne : ∀ i, c i ≠ c (i + 1)) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hK : ∀ u, (univ.filter ((H ⊔ cycG c).Adj u)).card ≤ Δ) :
    |inj F (toggle H c) - inj F H - mainVar F H c| ≤ Ce v n ^ 2 * (Δ : ℝ) ^ (v - 3) := by
  have h1 := inj_toggle hF hv hinj hne hΔ hK
  rw [mul_zero, zero_add] at h1
  refine h1.trans ?_
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (card_two hF hinj hΔ hK) (Ce_nonneg _ _)

/-- The crude bound of the main term. -/
theorem abs_mainVar_le {F : SimpleGraph (Fin v)} (hF : F.Connected) {H : SimpleGraph (Fin N)}
    {c : Fin (n + 2) → Fin N} (hne : ∀ i, c i ≠ c (i + 1)) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hK : ∀ u, (univ.filter ((H ⊔ cycG c).Adj u)).card ≤ Δ) :
    |mainVar F H c| ≤ ((n : ℝ) + 2) * (v : ℝ) ^ 2 * (Δ : ℝ) ^ (v - 2) := by
  unfold mainVar
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ i ∈ (univ : Finset (Fin (n + 2))),
      |eps H c i * ∑ d ∈ darts F, ((rt F d.1 d.2 H (c i) (c (i + 1))).card : ℝ)| ≤ (v : ℝ) ^ 2 * (Δ : ℝ) ^ (v - 2) := by
    intro i _
    rw [abs_mul, abs_eps, one_mul, abs_of_nonneg (sum_nonneg fun d _ => Nat.cast_nonneg _)]
    have h3 : ∀ d ∈ darts F, ((rt F d.1 d.2 H (c i) (c (i + 1))).card : ℝ) ≤ (Δ : ℝ) ^ (v - 2) := by
      intro d hd
      have hdA : F.Adj d.1 d.2 := (mem_filter.1 hd).2
      exact_mod_cast card_rt_le hF hΔ (K := H ⊔ cycG c) (fun u => by convert hK u) le_sup_left hdA.ne (Or.inr ((cycG_adj_iff c _ _).2 ⟨hne i, i, rfl⟩))
    refine (sum_le_sum h3).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_darts_le F) (by positivity)
  refine (sum_le_sum h2).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- The crude variation. -/
theorem abs_inj_toggle_crude {F : SimpleGraph (Fin v)} (hF : F.Connected) (hv : 3 ≤ v) {H : SimpleGraph (Fin N)}
    {c : Fin (n + 2) → Fin N} (hinj : Function.Injective (es c)) (hne : ∀ i, c i ≠ c (i + 1)) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hK : ∀ u, (univ.filter ((H ⊔ cycG c).Adj u)).card ≤ Δ) :
    |inj F (toggle H c) - inj F H| ≤ 2 * Ce v n ^ 2 * (Δ : ℝ) ^ (v - 2) := by
  have h1 := abs_inj_toggle_sub hF hv hinj hne hΔ hK
  have h2 := abs_mainVar_le hF hne hΔ hK
  have h3 : (Δ : ℝ) ^ (v - 3) ≤ (Δ : ℝ) ^ (v - 2) := pow_le_pow_right₀ (by exact_mod_cast hΔ) (by omega)
  have h4 : ((n : ℝ) + 2) * (v : ℝ) ^ 2 ≤ Ce v n := by
    have : 0 ≤ ((n : ℝ) + 2) ^ 2 * (v : ℝ) ^ 4 := by positivity
    unfold Ce; linarith
  have h5 : 1 ≤ Ce v n := by
    have h6 : 0 ≤ ((n : ℝ) + 2) ^ 2 * (v : ℝ) ^ 4 := by positivity
    have h7 : 0 ≤ ((n : ℝ) + 2) * (v : ℝ) ^ 2 := by positivity
    unfold Ce; linarith
  have h8 : ((n : ℝ) + 2) * (v : ℝ) ^ 2 * (Δ : ℝ) ^ (v - 2) ≤ Ce v n ^ 2 * (Δ : ℝ) ^ (v - 2) :=
    mul_le_mul_of_nonneg_right (h4.trans (le_self_pow₀ h5 two_ne_zero)) (by positivity)
  have h9 : Ce v n ^ 2 * (Δ : ℝ) ^ (v - 3) ≤ Ce v n ^ 2 * (Δ : ℝ) ^ (v - 2) :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have h10 := abs_add_le (inj F (toggle H c) - inj F H - mainVar F H c) (mainVar F H c)
  rw [sub_add_cancel] at h10
  linarith

/-! ## Edges leaving a set of vertices -/

/-- The edges of `F` with an end outside `W`. -/
def outer (F : SimpleGraph (Fin v)) (W : Finset (Fin v)) : Finset (Sym2 (Fin v)) :=
  F.edgeFinset.filter fun e => ∃ a ∈ e, a ∉ W

lemma outer_edges {F : SimpleGraph (Fin v)} (hF : F.Connected) : ∀ (t : ℕ) (W : Finset (Fin v)), W.Nonempty →
    W.card + t = v → t ≤ (outer F W).card := by
  intro t
  induction t with
  | zero => intro W _ _; exact Nat.zero_le _
  | succ t ih =>
    intro W hWne hW
    obtain ⟨r, hr, x, hx, hrx⟩ : ∃ r ∈ W, ∃ x ∉ W, F.Adj r x := by
      by_contra hcon
      push Not at hcon
      obtain ⟨r0, hr0⟩ := hWne
      obtain ⟨y, hy⟩ : ∃ y, y ∉ W := by
        by_contra h
        push Not at h
        have : W = univ := eq_univ_iff_forall.2 h
        rw [this, card_univ, Fintype.card_fin] at hW; omega
      obtain ⟨p⟩ := hF.preconnected r0 y
      have : ∀ {a b : Fin v} (p : F.Walk a b), a ∈ W → b ∈ W := by
        intro a b p
        induction p with
        | nil => exact id
        | cons h _ ihp => intro ha; exact ihp (by by_contra hn; exact hcon _ ha _ hn h)
      exact hy (this p hr0)
    have h1 := ih (insert x W) (insert_nonempty _ _) (by rw [card_insert_of_notMem hx]; omega)
    have h2 : outer F (insert x W) ⊆ (outer F W).erase s(r, x) := by
      intro e he
      obtain ⟨he1, a, ha, haW⟩ := mem_filter.1 he
      refine mem_erase.2 ⟨?_, mem_filter.2 ⟨he1, a, ha, fun h => haW (mem_insert_of_mem h)⟩⟩
      rintro rfl
      rcases Sym2.mem_iff.1 ha with rfl | rfl
      · exact haW (mem_insert_of_mem hr)
      · exact haW (mem_insert_self _ _)
    have h3 : s(r, x) ∈ outer F W :=
      mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 hrx, x, Sym2.mem_mk_right _ _, hx⟩
    have h4 := card_le_card h2
    rw [card_erase_of_mem h3] at h4
    have h5 := card_pos.2 ⟨_, h3⟩
    omega

end

end DenseHost.Motifs
