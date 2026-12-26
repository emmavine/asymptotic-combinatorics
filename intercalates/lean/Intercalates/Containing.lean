module

public import Intercalates.EdgeProbability

@[expose] public section

/-!
# The matchings which contain a given set of edges; lemma 1(a) repeated

`exists_host`: the perfect matchings of `G` containing a matching `S` of `G` are the perfect matchings of the host
`(A, ρ)` with `A` = the columns not covered by `S`; the symbols `ρ(A)` are those not covered by `S`.
-/

namespace Intercalates

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} [DecidableRel G] {S : Finset (V × V)} {e : V × V}

/-- The columns not covered by `S`. -/
def freeC (S : Finset (V × V)) : Finset V := univ \ S.image Prod.fst

/-- The symbols not covered by `S`. -/
def freeS (S : Finset (V × V)) : Finset V := univ \ S.image Prod.snd

theorem mem_freeC {c : V} : c ∈ freeC S ↔ ∀ e ∈ S, e.1 ≠ c := by
  unfold freeC
  rw [mem_sdiff, and_iff_right (mem_univ _), mem_image]
  push Not
  rfl

theorem mem_freeS {s : V} : s ∈ freeS S ↔ ∀ e ∈ S, e.2 ≠ s := by
  unfold freeS
  rw [mem_sdiff, and_iff_right (mem_univ _), mem_image]
  push Not
  rfl

theorem freeC_insert (S : Finset (V × V)) (e : V × V) : freeC (insert e S) = (freeC S).erase e.1 := by
  ext c
  rw [mem_erase, mem_freeC, mem_freeC, forall_mem_insert]
  exact and_congr_left fun _ => ne_comm

theorem freeS_insert (S : Finset (V × V)) (e : V × V) : freeS (insert e S) = (freeS S).erase e.2 := by
  ext c
  rw [mem_erase, mem_freeS, mem_freeS, forall_mem_insert]
  exact and_congr_left fun _ => ne_comm

/-- The perfect matchings of `G` which contain `S`. -/
def cont (G : V → V → Prop) [DecidableRel G] (S : Finset (V × V)) : Finset (Perm V) :=
  (matchings G).filter fun σ => ∀ e ∈ S, σ e.1 = e.2

theorem PrS_eq_cont (S : Finset (V × V)) : PrS G S = (cont G S).card / (matchings G).card := by
  unfold PrS ex cont
  rw [sum_boole]

theorem cont_mono {S T : Finset (V × V)} (h : S ⊆ T) : cont G T ⊆ cont G S := by
  intro σ hσ
  obtain ⟨h1, h2⟩ := mem_filter.1 hσ
  exact mem_filter.2 ⟨h1, fun e he => h2 e (h he)⟩

theorem cont_insert (S : Finset (V × V)) (e : V × V) :
    cont G (insert e S) = (cont G S).filter fun σ => σ e.1 = e.2 := by
  unfold cont
  rw [filter_filter]
  exact filter_congr fun σ _ => by rw [forall_mem_insert]; exact and_comm

/-- If the matchings contain `S`, then `S` is a matching of `G`. -/
theorem matched_of_cont (h : (cont G S).Nonempty) : S ⊆ edges G ∧ Matched S := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨h1, h2⟩ := mem_filter.1 hσ
  refine ⟨fun e he => mem_edges.2 ?_, fun e he f hf ne => ⟨fun q => ne ?_, fun q => ne ?_⟩⟩
  · rw [← h2 e he]; exact mem_matchings.1 h1 e.1
  · exact Prod.ext q (by rw [← h2 e he, ← h2 f hf, q])
  · exact Prod.ext (σ.injective (by rw [h2 e he, h2 f hf, q])) q

theorem notMem_of_free (h : e.1 ∈ freeC S) : e ∉ S := fun q => mem_freeC.1 h e q rfl

theorem matched_insert_iff (he : e ∉ S) :
    Matched (insert e S) ↔ Matched S ∧ e.1 ∈ freeC S ∧ e.2 ∈ freeS S := by
  constructor
  · intro h
    refine ⟨fun a ha b hb ab => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) ab, mem_freeC.2 fun f hf => ?_,
      mem_freeS.2 fun f hf => ?_⟩
    · exact (h f (mem_insert_of_mem hf) e (mem_insert_self _ _) fun q => he (q ▸ hf)).1
    · exact (h f (mem_insert_of_mem hf) e (mem_insert_self _ _) fun q => he (q ▸ hf)).2
  · rintro ⟨h, hc, hs⟩ a ha b hb ab
    rcases mem_insert.1 ha with ea | ha1 <;> rcases mem_insert.1 hb with eb | hb1
    · exact absurd (ea.trans eb.symm) ab
    · rw [ea]; exact ⟨(mem_freeC.1 hc b hb1).symm, (mem_freeS.1 hs b hb1).symm⟩
    · rw [eb]; exact ⟨mem_freeC.1 hc a ha1, mem_freeS.1 hs a ha1⟩
    · exact h a ha1 b hb1 ab

theorem card_freeC (h : Matched S) : (freeC S).card + S.card = Fintype.card V := by
  unfold freeC
  have c : (S.image Prod.fst).card = S.card := card_image_of_injOn fun a ha b hb q => by
    by_contra ne
    exact (h a ha b hb ne).1 q
  rw [← c, ← card_univ, card_sdiff_add_card_eq_card (subset_univ _)]

/-- **The host left by `S`.** -/
theorem exists_host (hS : S ⊆ edges G) (h : Matched S) :
    ∃ ρ : Perm V, cont G S = pm G (freeC S) ρ ∧ syms (freeC S) ρ = freeS S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, ?_⟩
    · rw [show freeC (∅ : Finset (V × V)) = univ by simp [freeC], pm_univ]
      simp [cont]
    · rw [show freeC (∅ : Finset (V × V)) = univ by simp [freeC], syms_univ]
      simp [freeS]
  | insert e S he ih =>
    obtain ⟨m, hc, hs⟩ := (matched_insert_iff he).1 h
    obtain ⟨ρ, h1, h2⟩ := ih (fun a ha => hS (mem_insert_of_mem ha)) m
    have g : G e.1 e.2 := mem_edges.1 (hS (mem_insert_self _ _))
    have hs' : e.2 ∈ syms (freeC S) ρ := by rw [h2]; exact hs
    refine ⟨rep ρ e.1 e.2, ?_, ?_⟩
    · rw [cont_insert, h1, freeC_insert, ← pmE_eq hc hs' g]; rfl
    · rw [freeC_insert, syms_erase hc hs', h2, freeS_insert]

/-- One more edge: a conditional probability in the smaller host. -/
theorem PrS_insert {ρ : Perm V} (h1 : cont G S = pm G (freeC S) ρ) (ne : (cont G S).Nonempty) (e : V × V) :
    PrS G (insert e S) = PrS G S * prE G (freeC S) ρ e.1 e.2 := by
  have z : ((cont G S).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ne).ne'
  rw [PrS_eq_cont, PrS_eq_cont, prE, ← h1, show pmE G (freeC S) ρ e.1 e.2 = cont G (insert e S) by
    rw [cont_insert, h1]; rfl]
  field_simp

/-- One more prescribed edge costs a factor at most `2 / n`. -/
theorem card_cont_insert_le {n t : ℕ} (h : IsHost G n t) (hn : 1000 ≤ n) (ht : 1000 * t ≤ n) (he : e ∉ S)
    (size : 10 * (insert e S).card ≤ n) : ((cont G (insert e S)).card : ℝ) ≤ 2 / n * (cont G S).card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases (cont G (insert e S)).eq_empty_or_nonempty with q | q
  · rw [q, card_empty, Nat.cast_zero]; positivity
  obtain ⟨sub, mat⟩ := matched_of_cont q
  obtain ⟨m, hc, hs⟩ := (matched_insert_iff he).1 mat
  obtain ⟨ρ, h1, h2⟩ := exists_host (fun a ha => sub (mem_insert_of_mem ha)) m
  have hs' : e.2 ∈ syms (freeC S) ρ := by rw [h2]; exact hs
  have c := card_pmE_mul_le (G := G) (d := t) hc hs' (fun c _ => (h.col c).symm ▸
    card_le_card fun s hs => mem_fC.2 (mem_filter.1 hs).2) (fun s _ => (h.sym s).symm ▸
    card_le_card fun c hc => mem_fS.2 (mem_filter.1 hc).2)
  rw [show pmE G (freeC S) ρ e.1 e.2 = cont G (insert e S) by rw [cont_insert, h1]; rfl, ← h1] at c
  have card := card_freeC m
  rw [h.card] at card
  rw [card_insert_of_notMem he] at size
  have half : n ≤ 2 * ((freeC S).card - 1 - 2 * t) := by omega
  have : (cont G (insert e S)).card * n ≤ 2 * (cont G S).card :=
    calc (cont G (insert e S)).card * n ≤ (cont G (insert e S)).card * (2 * ((freeC S).card - 1 - 2 * t)) :=
          Nat.mul_le_mul_left _ half
      _ = 2 * ((cont G (insert e S)).card * ((freeC S).card - 1 - 2 * t)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ c
  have : ((cont G (insert e S)).card : ℝ) * n ≤ 2 * (cont G S).card := by exact_mod_cast this
  rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
  exact this

theorem crudeContaining : CrudeContaining := by
  classical
  refine ⟨1000, fun n hn G _ t h ht W W' => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  suffices H : ∀ D : Finset (Fin n × Fin n), Disjoint D W → 10 * (D ∪ W).card ≤ n →
      ((cont G (D ∪ W)).card : ℝ) ≤ (2 / (n : ℝ)) ^ D.card * (cont G W).card by
    intro sub size
    have := H (W' \ W) sdiff_disjoint (by rwa [sdiff_union_of_subset sub])
    rwa [sdiff_union_of_subset sub] at this
  intro D
  induction D using Finset.induction_on with
  | empty => intro _ _; simp
  | insert e D he ih =>
    intro dis size
    obtain ⟨eW, dis'⟩ := disjoint_insert_left.1 dis
    rw [insert_union] at size ⊢
    have le : (D ∪ W).card ≤ (insert e (D ∪ W)).card := card_le_card (subset_insert _ _)
    refine (card_cont_insert_le h hn ht (by rw [mem_union]; tauto) size).trans ?_
    rw [card_insert_of_notMem he, pow_succ']
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih dis' (by omega)) (by positivity)

end Intercalates
