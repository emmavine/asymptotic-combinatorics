module

public import BoundedDegree.Basic

@[expose] public section

/-!
# Counting objects used by the proof

Regular graphs, factors of a graph, lists of edge-disjoint factors of a set of colours, and the functions `B`, `X`, `f`
of the article, with the combinatorial identities.
-/

namespace BoundedDegree

open Finset
open scoped Classical

noncomputable section

variable {N r : ℕ}

/-- `X_{j,a}(G) = Z_a(G) / (B(j,a) e^(u(a)/N))`. -/
def Xv (j a : ℕ) (G : SimpleGraph (Fin N)) : ℝ := (Zf G a : ℝ) / (Bf N j a * Real.exp (uu a / N))

/-- Lists of edge-disjoint factors of the colours of `J` (the other entries are empty). -/
def lists (N : ℕ) (d : Fin r → ℕ) (J : Finset (Fin r)) : Finset (Fin r → SimpleGraph (Fin N)) :=
  univ.filter fun F => (∀ i ∈ J, IsRegular (F i) (d i)) ∧ (∀ i ∉ J, F i = ⊥) ∧
    ∀ i ∈ J, ∀ k ∈ J, i ≠ k → Disjoint (F i) (F k)

/-- The union of the factors of the colours of `J`. -/
def unionG (J : Finset (Fin r)) (F : Fin r → SimpleGraph (Fin N)) : SimpleGraph (Fin N) := J.sup F

/-- The factorizations of `H` into the colours of `J`. -/
def decs (d : Fin r → ℕ) (J : Finset (Fin r)) (H : SimpleGraph (Fin N)) :
    Finset (Fin r → SimpleGraph (Fin N)) :=
  (lists N d J).filter fun F => unionG J F = H

/-- `T_J(H)`. -/
def Tn (d : Fin r → ℕ) (J : Finset (Fin r)) (H : SimpleGraph (Fin N)) : ℕ := (decs d J H).card

/-- `s_J`. -/
def sdeg (d : Fin r → ℕ) (J : Finset (Fin r)) : ℕ := ∑ i ∈ J, d i

/-- `Φ_{s_J}(J)`. -/
def phiJ (N : ℕ) (d : Fin r → ℕ) (J : Finset (Fin r)) : ℝ :=
  cc ^ (J.card - 1) * W N (sdeg d J) / ∏ i ∈ J, W N (d i)

/-- `f_J = T_J / Φ_J`. -/
def fJ (d : Fin r → ℕ) (J : Finset (Fin r)) (H : SimpleGraph (Fin N)) : ℝ := (Tn d J H : ℝ) / phiJ N d J

/-- Keep the colours of `J` only. -/
def restr (J : Finset (Fin r)) (F : Fin r → SimpleGraph (Fin N)) : Fin r → SimpleGraph (Fin N) :=
  fun i => if i ∈ J then F i else ⊥

/-! ## Degrees -/

lemma mem_regs {j : ℕ} {G : SimpleGraph (Fin N)} : G ∈ regs N j ↔ IsRegular G j := by simp [regs]

lemma mem_factorsOf {a : ℕ} {G F : SimpleGraph (Fin N)} : F ∈ factorsOf G a ↔ F ≤ G ∧ IsRegular F a := by
  simp [factorsOf]

lemma mem_lists {d : Fin r → ℕ} {J : Finset (Fin r)} {F : Fin r → SimpleGraph (Fin N)} :
    F ∈ lists N d J ↔ (∀ i ∈ J, IsRegular (F i) (d i)) ∧ (∀ i ∉ J, F i = ⊥) ∧
      ∀ i ∈ J, ∀ k ∈ J, i ≠ k → Disjoint (F i) (F k) := by
  simp [lists]

lemma isRegular_bot : IsRegular (⊥ : SimpleGraph (Fin N)) 0 := fun v => by
  have : (⊥ : SimpleGraph (Fin N)).neighborSet v = ∅ := by ext; simp
  simp [this]

lemma isRegular_top : IsRegular (⊤ : SimpleGraph (Fin N)) (N - 1) := fun v => by
  have : (⊤ : SimpleGraph (Fin N)).neighborSet v = ↑(univ.erase v) := by
    ext w; simp [eq_comm]
  rw [this, Set.ncard_coe_finset, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

lemma IsRegular.sup {G H : SimpleGraph (Fin N)} {a b : ℕ} (hG : IsRegular G a) (hH : IsRegular H b)
    (h : Disjoint G H) : IsRegular (G ⊔ H) (a + b) := fun v => by
  have e : (G ⊔ H).neighborSet v = G.neighborSet v ∪ H.neighborSet v := by ext; simp
  rw [e, Set.ncard_union_eq, hG v, hH v]
  rw [Set.disjoint_left]
  intro w h1 h2
  exact (SimpleGraph.disjoint_left.1 h) v w h1 h2

lemma IsRegular.sdiff {G F : SimpleGraph (Fin N)} {j a : ℕ} (hG : IsRegular G j) (hF : IsRegular F a)
    (h : F ≤ G) : IsRegular (G \ F) (j - a) := fun v => by
  have e : (G \ F).neighborSet v = G.neighborSet v \ F.neighborSet v := by ext; simp
  rw [e, Set.ncard_sdiff (fun w hw => h hw), hG v, hF v]

lemma IsRegular.compl {G : SimpleGraph (Fin N)} {j : ℕ} (hG : IsRegular G j) :
    IsRegular Gᶜ (N - 1 - j) := by
  have := IsRegular.sdiff (isRegular_top (N := N)) hG le_top
  rwa [top_sdiff] at this

lemma IsRegular.le_of_le {G F : SimpleGraph (Fin N)} {j a : ℕ} (hG : IsRegular G j) (hF : IsRegular F a)
    (h : F ≤ G) (v : Fin N) : a ≤ j := by
  rw [← hF v, ← hG v]
  exact Set.ncard_le_ncard (fun w hw => h hw)

lemma disjoint_unionG {J : Finset (Fin r)} {F : Fin r → SimpleGraph (Fin N)} {H : SimpleGraph (Fin N)} :
    Disjoint H (unionG J F) ↔ ∀ i ∈ J, Disjoint H (F i) := Finset.disjoint_sup_right

lemma unionG_insert (i : Fin r) (J : Finset (Fin r)) (F : Fin r → SimpleGraph (Fin N)) :
    unionG (insert i J) F = F i ⊔ unionG J F := Finset.sup_insert

lemma unionG_congr {J : Finset (Fin r)} {F F' : Fin r → SimpleGraph (Fin N)} (h : ∀ i ∈ J, F i = F' i) :
    unionG J F = unionG J F' := Finset.sup_congr rfl h

lemma le_unionG {J : Finset (Fin r)} {F : Fin r → SimpleGraph (Fin N)} {i : Fin r} (hi : i ∈ J) :
    F i ≤ unionG J F := Finset.le_sup hi

lemma isRegular_unionG {d : Fin r → ℕ} {J : Finset (Fin r)} {F : Fin r → SimpleGraph (Fin N)}
    (hreg : ∀ i ∈ J, IsRegular (F i) (d i)) (hdis : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → Disjoint (F i) (F k)) :
    IsRegular (unionG J F) (sdeg d J) := by
  induction J using Finset.induction_on with
  | empty => simpa [unionG, sdeg] using isRegular_bot (N := N)
  | insert i J hi ih =>
    rw [unionG_insert, sdeg, sum_insert hi]
    refine IsRegular.sup (hreg i (mem_insert_self _ _)) (ih (fun k hk => hreg k (mem_insert_of_mem hk))
      (fun a ha b hb => hdis a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))) ?_
    refine disjoint_unionG.2 fun k hk => ?_
    exact hdis i (mem_insert_self _ _) k (mem_insert_of_mem hk) (fun h => hi (h ▸ hk))

lemma unionG_mem_regs {d : Fin r → ℕ} {J : Finset (Fin r)} {F : Fin r → SimpleGraph (Fin N)}
    (hF : F ∈ lists N d J) : unionG J F ∈ regs N (sdeg d J) := by
  rw [mem_lists] at hF
  exact mem_regs.2 (isRegular_unionG hF.1 hF.2.2)

/-! ## Decompositions of the sets of lists -/

lemma restr_mem_lists {d : Fin r → ℕ} {J K : Finset (Fin r)} {F : Fin r → SimpleGraph (Fin N)}
    (hF : F ∈ lists N d J) (hK : K ⊆ J) : restr K F ∈ lists N d K := by
  rw [mem_lists] at hF ⊢
  refine ⟨fun i hi => ?_, fun i hi => by simp [restr, hi], fun i hi k hk h => ?_⟩
  · simpa [restr, hi] using hF.1 i (hK hi)
  · simpa [restr, hi, hk] using hF.2.2 i (hK hi) k (hK hk) h

lemma restr_self_of_mem {d : Fin r → ℕ} {J : Finset (Fin r)} {F : Fin r → SimpleGraph (Fin N)}
    (hF : F ∈ lists N d J) : restr J F = F := by
  rw [mem_lists] at hF
  funext i
  by_cases hi : i ∈ J
  · simp [restr, hi]
  · simp [restr, hi, hF.2.1 i hi]

/-- Adding one colour: choose a factor of the complement of the union. -/
lemma sum_lists_insert {M : Type*} [AddCommMonoid M] (d : Fin r → ℕ) (J : Finset (Fin r)) (i : Fin r)
    (hi : i ∉ J) (g : (Fin r → SimpleGraph (Fin N)) → M) :
    ∑ F' ∈ lists N d (insert i J), g F'
      = ∑ F ∈ lists N d J, ∑ H ∈ factorsOf (unionG J F)ᶜ (d i), g (Function.update F i H) := by
  have hmaps : ∀ F' ∈ lists N d (insert i J), restr J F' ∈ lists N d J := fun F' hF' =>
    restr_mem_lists hF' (subset_insert _ _)
  rw [← sum_fiberwise_of_maps_to hmaps g]
  refine sum_congr rfl fun F hF => ?_
  have hF' := mem_lists.1 hF
  have hup : ∀ (H : SimpleGraph (Fin N)), ∀ k ∈ J, Function.update F i H k = F k := fun H k hk =>
    Function.update_of_ne (fun h => hi (by rw [← h]; exact hk)) _ _
  refine (sum_bij' (fun H _ => Function.update F i H) (fun F' _ => F' i) ?_ ?_ ?_ ?_ ?_).symm
  · intro H hH
    rw [mem_factorsOf] at hH
    have hHdis : ∀ k ∈ J, Disjoint H (F k) := by
      have h : Disjoint H (unionG J F) := le_compl_iff_disjoint_right.1 hH.1
      exact disjoint_unionG.1 h
    rw [mem_filter, mem_lists]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · rw [Function.update_self]; exact hH.2
      · rw [hup H k hk]; exact hF'.1 k hk
    · intro k hk
      rw [mem_insert, not_or] at hk
      rw [Function.update_of_ne hk.1]; exact hF'.2.1 k hk.2
    · intro a ha b hb hab
      rcases mem_insert.1 ha with hai | haJ <;> rcases mem_insert.1 hb with hbi | hbJ
      · exact absurd (hai.trans hbi.symm) hab
      · rw [hai, Function.update_self, hup H b hbJ]; exact hHdis b hbJ
      · rw [hbi, Function.update_self, hup H a haJ]; exact (hHdis a haJ).symm
      · rw [hup H a haJ, hup H b hbJ]; exact hF'.2.2 a haJ b hbJ hab
    · funext k
      by_cases hk : k ∈ J
      · simp [restr, hk, hup H k hk]
      · simp [restr, hk, hF'.2.1 k hk]
  · intro F' hF'mem
    rw [mem_filter, mem_lists] at hF'mem
    obtain ⟨⟨h1, h2, h3⟩, hr⟩ := hF'mem
    rw [mem_factorsOf]
    refine ⟨?_, h1 i (mem_insert_self _ _)⟩
    refine le_compl_iff_disjoint_right.2 (disjoint_unionG.2 fun k hk => ?_)
    have hFk : F k = F' k := by rw [← hr]; simp [restr, hk]
    rw [hFk]
    exact h3 i (mem_insert_self _ _) k (mem_insert_of_mem hk) (fun h => hi (by rw [h]; exact hk))
  · intro H _
    exact Function.update_self _ _ _
  · intro F' hF'mem
    rw [mem_filter] at hF'mem
    obtain ⟨hF'l, hr⟩ := hF'mem
    funext k
    by_cases hk : k = i
    · subst hk; rw [Function.update_self]
    · rw [Function.update_of_ne hk, ← hr]
      by_cases hkJ : k ∈ J
      · simp [restr, hkJ]
      · have : k ∉ insert i J := by rw [mem_insert, not_or]; exact ⟨hk, hkJ⟩
        simp [restr, hkJ, (mem_lists.1 hF'l).2.1 k this]
  · intro H _
    rfl

/-- The factorizations of `H` with colours `J ∪ K`: first the colours of `J`, then a factorization of the rest. -/
lemma Tn_union (d : Fin r → ℕ) (J K : Finset (Fin r)) (hJK : Disjoint J K) (H : SimpleGraph (Fin N)) :
    Tn d (J ∪ K) H
      = ∑ F ∈ (lists N d J).filter (fun F => unionG J F ≤ H), Tn d K (H \ unionG J F) := by
  have hmaps : ∀ F' ∈ decs d (J ∪ K) H, restr J F' ∈ (lists N d J).filter (fun F => unionG J F ≤ H) := by
    intro F' hF'
    rw [decs, mem_filter] at hF'
    refine mem_filter.2 ⟨restr_mem_lists hF'.1 subset_union_left, ?_⟩
    rw [unionG_congr (F' := F') (fun i hi => by simp [restr, hi]), ← hF'.2]
    exact Finset.sup_mono subset_union_left
  rw [Tn, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun F hF => ?_
  rw [mem_filter] at hF
  obtain ⟨hFl, hFH⟩ := hF
  have hF' := mem_lists.1 hFl
  have hnotK : ∀ i ∈ J, i ∉ K := fun i hi hk => (disjoint_left.1 hJK) hi hk
  refine card_bij' (fun F' _ => restr K F') (fun G _ => fun i => if i ∈ J then F i else G i) ?_ ?_ ?_ ?_
  · intro F' hF'm
    rw [mem_filter, decs, mem_filter] at hF'm
    obtain ⟨⟨hl, hu⟩, hr⟩ := hF'm
    have hFr : ∀ i ∈ J, F i = F' i := fun i hi => by rw [← hr]; simp [restr, hi]
    rw [decs, mem_filter]
    refine ⟨restr_mem_lists hl subset_union_right, ?_⟩
    have h1 : unionG K (restr K F') = unionG K F' := unionG_congr fun i hi => by simp [restr, hi]
    have h2 : unionG J F = unionG J F' := unionG_congr hFr
    have hdis : Disjoint (unionG K F') (unionG J F') := by
      refine disjoint_unionG.2 fun i hi => Disjoint.symm (disjoint_unionG.2 fun k hk => ?_)
      exact (mem_lists.1 hl).2.2 i (mem_union_left _ hi) k (mem_union_right _ hk)
        (fun h => hnotK i hi (by rw [h]; exact hk))
    rw [h1, h2, ← hu]
    have : unionG (J ∪ K) F' = unionG J F' ⊔ unionG K F' := Finset.sup_union
    rw [this, sup_sdiff_left_self, sdiff_eq_left.2 hdis]
  · intro G hG
    rw [decs, mem_filter] at hG
    obtain ⟨hGl, hGu⟩ := hG
    have hG' := mem_lists.1 hGl
    have hJG : ∀ i ∈ J, ∀ k ∈ K, Disjoint (F i) (G k) := by
      intro i hi k hk
      have h1 : G k ≤ H \ unionG J F := hGu ▸ le_unionG hk
      have h2 : Disjoint (G k) (unionG J F) := (le_sdiff.1 h1).2
      exact (disjoint_unionG.1 h2 i hi).symm
    have hglueJ : unionG J (fun i => if i ∈ J then F i else G i) = unionG J F :=
      unionG_congr fun i hi => by simp [hi]
    have hglueK : unionG K (fun i => if i ∈ J then F i else G i) = unionG K G :=
      unionG_congr fun i hi => by
        have : i ∉ J := fun h => hnotK i h hi
        simp [this]
    rw [mem_filter, decs, mem_filter, mem_lists]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro i hi
      by_cases hiJ : i ∈ J
      · simpa [hiJ] using hF'.1 i hiJ
      · have hiK : i ∈ K := (mem_union.1 hi).resolve_left hiJ
        simpa [hiJ] using hG'.1 i hiK
    · intro i hi
      rw [mem_union, not_or] at hi
      simpa [hi.1] using hG'.2.1 i hi.2
    · intro a ha b hb hab
      by_cases haJ : a ∈ J <;> by_cases hbJ : b ∈ J <;> simp only [haJ, hbJ, if_true, if_false]
      · exact hF'.2.2 a haJ b hbJ hab
      · exact hJG a haJ b ((mem_union.1 hb).resolve_left hbJ)
      · exact (hJG b hbJ a ((mem_union.1 ha).resolve_left haJ)).symm
      · exact hG'.2.2 a ((mem_union.1 ha).resolve_left haJ) b ((mem_union.1 hb).resolve_left hbJ) hab
    · have : unionG (J ∪ K) (fun i => if i ∈ J then F i else G i)
          = unionG J (fun i => if i ∈ J then F i else G i)
            ⊔ unionG K (fun i => if i ∈ J then F i else G i) := Finset.sup_union
      rw [this, hglueJ, hglueK, hGu, sup_sdiff_cancel_right hFH]
    · funext i
      by_cases hi : i ∈ J
      · simp [restr, hi]
      · simp [restr, hi, hF'.2.1 i hi]
  · intro F' hF'm
    rw [mem_filter, decs, mem_filter] at hF'm
    obtain ⟨⟨hl, _⟩, hr⟩ := hF'm
    funext i
    by_cases hiJ : i ∈ J
    · simp only [hiJ, if_true]
      rw [← hr]; simp [restr, hiJ]
    · simp only [hiJ, if_false, restr]
      by_cases hiK : i ∈ K
      · simp [hiK]
      · rw [if_neg hiK]
        exact ((mem_lists.1 hl).2.1 i (by rw [mem_union, not_or]; exact ⟨hiJ, hiK⟩)).symm
  · intro G hG
    rw [decs, mem_filter] at hG
    have hG' := mem_lists.1 hG.1
    funext i
    by_cases hiK : i ∈ K
    · have : i ∉ J := fun h => hnotK i h hiK
      simp [restr, hiK, this]
    · simp [restr, hiK, hG'.2.1 i hiK]

/-- The factorizations of the statement are the factorizations of the complete graph. -/
lemma numFact_eq_Tn (d : Fin r → ℕ) : numFact N d = Tn d univ (⊤ : SimpleGraph (Fin N)) := by
  unfold numFact Tn
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun F => ?_)
  rw [decs, Finset.mem_filter, mem_lists, IsFactorization]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i _ => h1 i, fun i hi => absurd (Finset.mem_univ i) hi, fun a _ b _ hab => ?_⟩, ?_⟩
    · rw [SimpleGraph.disjoint_left]
      intro u v ha hb
      exact hab ((h2 u v ha.ne).unique ha hb)
    · refine top_unique fun u v huv => ?_
      obtain ⟨i, hi, _⟩ := h2 u v huv.ne
      exact le_unionG (mem_univ i) hi
  · rintro ⟨⟨h1, _, h3⟩, hu⟩
    refine ⟨fun i => h1 i (mem_univ _), fun u v huv => ?_⟩
    have h : (unionG univ F).Adj u v := by rw [hu]; exact huv
    have hex : ∃ i, (F i).Adj u v := by
      have key : ∀ J : Finset (Fin r), (unionG J F).Adj u v → ∃ i, (F i).Adj u v := by
        intro J
        induction J using Finset.induction_on with
        | empty => simp [unionG]
        | insert i J _ ih =>
          rw [unionG_insert, SimpleGraph.sup_adj]
          rintro (h | h)
          · exact ⟨i, h⟩
          · exact ih h
      exact key univ h
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, fun k hk => ?_⟩
    by_contra hne
    exact (SimpleGraph.disjoint_left.1 (h3 k (mem_univ _) i (mem_univ _) hne)) u v hk hi

/-! ## Relabelling the colours -/

/-- Lists of the colours of the image of `e` are lists indexed by `Fin m`. -/
lemma sum_lists_map {M : Type*} [AddCommMonoid M] {m : ℕ} (d : Fin r → ℕ) (e : Fin m ↪ Fin r)
    (g : (Fin r → SimpleGraph (Fin N)) → M) :
    ∑ F ∈ lists N d (univ.map e), g F
      = ∑ G ∈ lists N (d ∘ e) univ, g (Function.extend e G (fun _ => ⊥)) := by
  have hext : ∀ (G : Fin m → SimpleGraph (Fin N)) (k : Fin m),
      Function.extend e G (fun _ => ⊥) (e k) = G k := fun G k => e.injective.extend_apply _ _ _
  have hout : ∀ (G : Fin m → SimpleGraph (Fin N)) (i : Fin r), i ∉ univ.map e →
      Function.extend e G (fun _ => ⊥) i = ⊥ := by
    intro G i hi
    refine Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi ?_
    exact mem_map.2 ⟨k, mem_univ _, hk⟩
  have hback : ∀ F ∈ lists N d (univ.map e), Function.extend e (F ∘ e) (fun _ => ⊥) = F := by
    intro F hF
    funext i
    by_cases hi : i ∈ univ.map e
    · obtain ⟨k, _, rfl⟩ := mem_map.1 hi
      rw [hext]; rfl
    · rw [hout _ i hi, (mem_lists.1 hF).2.1 i hi]
  have hmem : ∀ k : Fin m, e k ∈ univ.map e := fun k => mem_map.2 ⟨k, mem_univ _, rfl⟩
  refine sum_bij' (fun F _ => F ∘ e) (fun G _ => Function.extend e G (fun _ => ⊥)) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    rw [mem_lists] at hF ⊢
    exact ⟨fun k _ => hF.1 _ (hmem k), fun k hk => absurd (mem_univ k) hk,
      fun a _ b _ hab => hF.2.2 _ (hmem a) _ (hmem b) (fun h => hab (e.injective h))⟩
  · intro G hG
    rw [mem_lists] at hG ⊢
    refine ⟨fun i hi => ?_, hout G, fun a ha b hb hab => ?_⟩
    · obtain ⟨k, _, rfl⟩ := mem_map.1 hi
      rw [hext]; exact hG.1 k (mem_univ _)
    · obtain ⟨k, _, rfl⟩ := mem_map.1 ha
      obtain ⟨l, _, rfl⟩ := mem_map.1 hb
      rw [hext, hext]
      exact hG.2.2 k (mem_univ _) l (mem_univ _) (fun h => hab (by rw [h]))
  · intro F hF
    exact hback F hF
  · intro G _
    funext k
    exact hext G k
  · intro F hF
    rw [hback F hF]

lemma unionG_map {m : ℕ} (e : Fin m ↪ Fin r) (S : Finset (Fin m)) (G : Fin m → SimpleGraph (Fin N)) :
    unionG (S.map e) (Function.extend e G (fun _ => ⊥)) = unionG S G := by
  unfold unionG
  rw [Finset.sup_map]
  refine Finset.sup_congr rfl fun k _ => ?_
  exact e.injective.extend_apply _ _ _

lemma card_lists_map {m : ℕ} (d : Fin r → ℕ) (e : Fin m ↪ Fin r) :
    (lists N d (univ.map e)).card = (lists N (d ∘ e) univ).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones, sum_lists_map]

lemma Tn_map {m : ℕ} (d : Fin r → ℕ) (e : Fin m ↪ Fin r) (H : SimpleGraph (Fin N)) :
    Tn d (univ.map e) H = Tn (d ∘ e) univ H := by
  unfold Tn decs
  rw [card_filter, card_filter, sum_lists_map]
  simp only [unionG_map]

/-! ## Double counting -/

/-- Pairs (`j`-regular graph, `a`-factor) counted through the complement of the difference. -/
lemma sum_regs_factors {M : Type*} [AddCommMonoid M] {j a : ℕ} (ha : a ≤ j)
    (g : SimpleGraph (Fin N) → SimpleGraph (Fin N) → M) :
    ∑ G ∈ regs N j, ∑ F ∈ factorsOf G a, g G F
      = ∑ G' ∈ regs N (j - a), ∑ F ∈ factorsOf G'ᶜ a, g (G' ⊔ F) F := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1 \ x.2, x.2⟩) (fun y _ => ⟨y.1 ⊔ y.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨G, F⟩ h
    rw [mem_sigma, mem_regs, mem_factorsOf] at h
    obtain ⟨hG, hFG, hF⟩ := h
    rw [mem_sigma, mem_regs, mem_factorsOf]
    exact ⟨hG.sdiff hF hFG, le_compl_iff_disjoint_right.2 disjoint_sdiff_self_right, hF⟩
  · rintro ⟨G', F⟩ h
    rw [mem_sigma, mem_regs, mem_factorsOf] at h
    obtain ⟨hG', hFG, hF⟩ := h
    rw [mem_sigma, mem_regs, mem_factorsOf]
    have h := IsRegular.sup hG' hF (le_compl_iff_disjoint_right.1 hFG).symm
    rw [Nat.sub_add_cancel ha] at h
    exact ⟨h, le_sup_right, hF⟩
  · rintro ⟨G, F⟩ h
    rw [mem_sigma, mem_factorsOf] at h
    simp only [sdiff_sup_cancel h.2.1]
  · rintro ⟨G', F⟩ h
    rw [mem_sigma, mem_factorsOf] at h
    have hd : Disjoint G' F := (le_compl_iff_disjoint_right.1 h.2.1).symm
    simp only [sup_sdiff_right_self, sdiff_eq_left.2 hd]
  · rintro ⟨G, F⟩ h
    rw [mem_sigma, mem_factorsOf] at h
    simp only [sdiff_sup_cancel h.2.1]

/-- Complementation maps the `j`-regular graphs onto the `(N-1-j)`-regular graphs. -/
lemma sum_regs_compl {M : Type*} [AddCommMonoid M] {j : ℕ} (hj : j ≤ N - 1)
    (g : SimpleGraph (Fin N) → M) :
    ∑ G ∈ regs N j, g Gᶜ = ∑ G ∈ regs N (N - 1 - j), g G := by
  refine sum_bij' (fun G _ => Gᶜ) (fun G _ => Gᶜ) ?_ ?_ (fun G _ => compl_compl G)
    (fun G _ => compl_compl G) (fun _ _ => rfl)
  · intro G hG
    exact mem_regs.2 (mem_regs.1 hG).compl
  · intro G hG
    have h := (mem_regs.1 hG).compl
    rw [show N - 1 - (N - 1 - j) = j by omega] at h
    exact mem_regs.2 h

end

end BoundedDegree
