module

public import OneFactorizations.Steps

@[expose] public section

/-!
# Counting regular graphs containing a given edge set: exact identities

`W j E` is the number of `j`-regular graphs on `Fin N` containing the edges of `E`.
-/

namespace OneFactorizations.Inclusion

open Finset Equiv
open scoped Classical

noncomputable section

variable {N j : ℕ}

/-- `ind G e` is `1` if `e` is an edge of `G` and `0` otherwise. -/
def ind (G : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) : ℝ := if e ∈ G.edgeSet then 1 else 0

/-- The indicator that `G` contains all of `E`. -/
def has (G : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) : ℝ := ∏ e ∈ E, ind G e

def W (j : ℕ) (E : Finset (Sym2 (Fin N))) : ℝ := ∑ G ∈ regs N j, has G E

/-- `E` is a set of non-loop edges with both ends in `V`. -/
def Good (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))) : Prop :=
  ∀ e ∈ E, ¬e.IsDiag ∧ ∀ x ∈ e, x ∈ V

/-- The degree of `x` in the edge set `E`. -/
def dg' (E : Finset (Sym2 (Fin N))) (x : Fin N) : ℕ := (E.filter fun e => x ∈ e).card

lemma ind_nonneg (G : SimpleGraph (Fin N)) (e) : 0 ≤ ind G e := by
  unfold ind; split <;> norm_num

lemma ind_le_one (G : SimpleGraph (Fin N)) (e) : ind G e ≤ 1 := by
  unfold ind; split <;> norm_num

lemma ind_mul_self (G : SimpleGraph (Fin N)) (e) : ind G e * ind G e = ind G e := by
  unfold ind; split <;> norm_num

lemma ind_diag (G : SimpleGraph (Fin N)) (x : Fin N) : ind G s(x, x) = 0 := by
  unfold ind; simp

lemma has_nonneg (G : SimpleGraph (Fin N)) (E) : 0 ≤ has G E :=
  prod_nonneg fun _ _ => ind_nonneg _ _

lemma has_le_one (G : SimpleGraph (Fin N)) (E) : has G E ≤ 1 := by
  unfold has
  induction E using Finset.induction with
  | empty => simp
  | insert a s h ih =>
    rw [prod_insert h]
    exact mul_le_one₀ (ind_le_one _ _) (prod_nonneg fun _ _ => ind_nonneg _ _) ih

lemma has_insert (G : SimpleGraph (Fin N)) (e) (E) : has G (insert e E) = ind G e * has G E := by
  unfold has
  by_cases h : e ∈ E
  · rw [insert_eq_of_mem h]
    have : ∏ x ∈ E, ind G x = ind G e * ∏ x ∈ E.erase e, ind G x :=
      (mul_prod_erase E (ind G) h).symm
    rw [this, ← mul_assoc, ind_mul_self]
  · rw [prod_insert h]

lemma has_union (G : SimpleGraph (Fin N)) (E F) : has G (E ∪ F) = has G E * has G F := by
  induction F using Finset.induction with
  | empty => simp [has]
  | insert a s _ ih => rw [union_insert, has_insert, has_insert, ih]; ring

lemma W_nonneg (E : Finset (Sym2 (Fin N))) : 0 ≤ W j E := sum_nonneg fun _ _ => has_nonneg _ _

lemma W_empty : W j (∅ : Finset (Sym2 (Fin N))) = (regs N j).card := by
  simp [W, has]

lemma W_insert_le (e) (E : Finset (Sym2 (Fin N))) : W j (insert e E) ≤ W j E := by
  refine sum_le_sum fun G _ => ?_
  rw [has_insert]
  exact mul_le_of_le_one_left (has_nonneg _ _) (ind_le_one _ _)

lemma mem_regs {G : SimpleGraph (Fin N)} :
    G ∈ regs N j ↔ ∀ v, (univ.filter (G.Adj v)).card = j := by
  simp [regs]

/-- The degree sum at a vertex of a `j`-regular graph. -/
lemma sum_ind {G : SimpleGraph (Fin N)} (hG : G ∈ regs N j) (x : Fin N) :
    ∑ y, ind G s(x, y) = j := by
  unfold ind
  simp only [SimpleGraph.mem_edgeSet]
  rw [sum_boole, (mem_regs.1 hG x)]

lemma Good.mono {V V' : Finset (Fin N)} {E} (h : Good V E) (hV : V ⊆ V') : Good V' E :=
  fun e he => ⟨(h e he).1, fun x hx => hV ((h e he).2 x hx)⟩

lemma Good.insert {V : Finset (Fin N)} {E} (h : Good V E) {a b : Fin N} (hab : a ≠ b)
    (ha : a ∈ V) (hb : b ∈ V) : Good V (insert s(a, b) E) := by
  intro e he
  rcases mem_insert.1 he with rfl | he
  · refine ⟨by simpa using hab, fun x hx => ?_⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
  · exact h e he

lemma Good.notMem {V : Finset (Fin N)} {E} (h : Good V E) {a x : Fin N} (ha : a ∉ V) :
    s(x, a) ∉ E := fun he => ha ((h _ he).2 a (Sym2.mem_mk_right _ _))

/-! ## Symmetry -/

lemma comap_mem_regs (σ : Perm (Fin N)) {G : SimpleGraph (Fin N)} (hG : G ∈ regs N j) :
    G.comap σ ∈ regs N j := by
  rw [mem_regs] at hG ⊢
  intro v
  rw [← hG (σ v)]
  refine card_bij (fun w _ => σ w) (fun w hw => ?_) (fun a _ b _ h => σ.injective h) fun w hw => ?_
  · simpa using hw
  · refine ⟨σ.symm w, ?_, by simp⟩
    simpa using hw

lemma comap_comap_symm (σ : Perm (Fin N)) (G : SimpleGraph (Fin N)) :
    (G.comap σ).comap σ.symm = G := by ext a b; simp

lemma comap_symm_comap (σ : Perm (Fin N)) (G : SimpleGraph (Fin N)) :
    (G.comap σ.symm).comap σ = G := by ext a b; simp

lemma sum_regs_comap (σ : Perm (Fin N)) (g : SimpleGraph (Fin N) → ℝ) :
    ∑ G ∈ regs N j, g (G.comap σ) = ∑ G ∈ regs N j, g G :=
  sum_bij' (fun G _ => G.comap σ) (fun G _ => G.comap σ.symm)
    (fun _ h => comap_mem_regs σ h) (fun _ h => comap_mem_regs σ.symm h)
    (fun _ _ => comap_comap_symm σ _) (fun _ _ => comap_symm_comap σ _) fun _ _ => rfl

lemma ind_comap (σ : Perm (Fin N)) (G : SimpleGraph (Fin N)) (a b : Fin N) :
    ind (G.comap σ) s(a, b) = ind G s(σ a, σ b) := by
  unfold ind; simp

lemma ind_comap_map (σ : Perm (Fin N)) (G : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) :
    ind (G.comap σ) e = ind G (e.map σ) := by
  induction e using Sym2.inductionOn with
  | hf a b => simp [ind_comap]

lemma map_fix {V : Finset (Fin N)} {E} (h : Good V E) (σ : Perm (Fin N)) (hσ : ∀ x ∈ V, σ x = x) :
    ∀ e ∈ E, e.map σ = e := by
  intro e he
  have : e.map σ = e.map id := Sym2.map_congr fun x hx => hσ x ((h e he).2 x hx)
  simpa using this

lemma has_comap_fix {V : Finset (Fin N)} {E} (h : Good V E) (σ : Perm (Fin N))
    (hσ : ∀ x ∈ V, σ x = x) (G : SimpleGraph (Fin N)) : has (G.comap σ) E = has G E :=
  prod_congr rfl fun e he => by rw [ind_comap_map, map_fix h σ hσ e he]

/-- Two injective tuples outside `V` are exchanged by a permutation fixing `V`. -/
lemma exists_perm {m : ℕ} (V : Finset (Fin N)) (f g : Fin m → Fin N) (hf : f.Injective)
    (hg : g.Injective) (hfV : ∀ i, f i ∉ V) (hgV : ∀ i, g i ∉ V) :
    ∃ σ : Perm (Fin N), (∀ x ∈ V, σ x = x) ∧ ∀ i, σ (f i) = g i := by
  have key : ∀ h : Fin m → Fin N, h.Injective → (∀ i, h i ∉ V) →
      (Sum.elim (fun x : V => (x : Fin N)) h).Injective := by
    intro h hh hhV
    refine Subtype.val_injective.sumElim hh fun x i e => hhV i ?_
    rw [← e]; exact x.2
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (key f hf hfV) (key g hg hgV)
  exact ⟨σ, fun x hx => by simpa using hσ (Sum.inl ⟨x, hx⟩), fun i => by simpa using hσ (Sum.inr i)⟩

lemma W_pendant_sym {V : Finset (Fin N)} {E} (h : Good V E) {v a b : Fin N} (hv : v ∈ V)
    (ha : a ∉ V) (hb : b ∉ V) : W j (insert s(v, a) E) = W j (insert s(v, b) E) := by
  obtain ⟨σ, hσ, hi⟩ := exists_perm V (fun _ : Fin 1 => a) (fun _ => b)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (fun _ => ha) (fun _ => hb)
  unfold W
  rw [← sum_regs_comap σ (fun G => has G (insert s(v, a) E))]
  refine sum_congr rfl fun G _ => ?_
  rw [has_insert, has_insert, has_comap_fix h σ hσ, ind_comap, hσ v hv, hi 0]

lemma W_disjoint_sym {V : Finset (Fin N)} {E} (h : Good V E) {a b c d : Fin N} (hab : a ≠ b)
    (hcd : c ≠ d) (ha : a ∉ V) (hb : b ∉ V) (hc : c ∉ V) (hd : d ∉ V) :
    W j (insert s(a, b) E) = W j (insert s(c, d) E) := by
  have inj : ∀ x y : Fin N, x ≠ y → (![x, y] : Fin 2 → Fin N).Injective := by
    intro x y hxy i k hik
    fin_cases i <;> fin_cases k <;> simp_all [eq_comm]
  obtain ⟨σ, hσ, hi⟩ := exists_perm V ![a, b] ![c, d] (inj _ _ hab) (inj _ _ hcd)
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
  unfold W
  rw [← sum_regs_comap σ (fun G => has G (insert s(a, b) E))]
  refine sum_congr rfl fun G _ => ?_
  have h0 : σ a = c := hi 0
  have h1 : σ b = d := hi 1
  rw [has_insert, has_insert, has_comap_fix h σ hσ, ind_comap, h0, h1]

/-! ## The degree identity at a vertex of `V` -/

/-- The vertices of `V` not yet joined to `v`. -/
def chords (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))) (v : Fin N) : Finset (Fin N) :=
  V.filter fun y => y ≠ v ∧ s(v, y) ∉ E

lemma card_nbrs {V : Finset (Fin N)} {E} (h : Good V E) (v : Fin N) :
    (V.filter fun y => s(v, y) ∈ E).card = dg' E v := by
  refine card_bij (fun y _ => s(v, y)) (fun y hy => ?_) (fun a _ b _ hab => ?_) fun e he => ?_
  · rw [mem_filter] at hy ⊢
    exact ⟨hy.2, Sym2.mem_mk_left _ _⟩
  · exact Sym2.congr_right.1 hab
  · rw [mem_filter] at he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 he.2
    exact ⟨y, mem_filter.2 ⟨(h _ he.1).2 y (Sym2.mem_mk_right _ _), he.1⟩, rfl⟩

lemma card_chords {V : Finset (Fin N)} {E} (h : Good V E) {v : Fin N} (hv : v ∈ V) :
    (chords V E v).card + dg' E v + 1 = V.card := by
  have h1 := card_filter_add_card_filter_not (s := V.erase v) (fun y => s(v, y) ∈ E)
  have h2 : (V.erase v).filter (fun y => s(v, y) ∈ E) = V.filter fun y => s(v, y) ∈ E := by
    rw [filter_erase, erase_eq_of_notMem]
    intro hm
    exact (h _ (mem_filter.1 hm).2).1 (by simp)
  have h3 : (V.erase v).filter (fun y => ¬s(v, y) ∈ E) = chords V E v := by
    ext y; simp [chords]; tauto
  rw [h2, h3, card_nbrs h, card_erase_of_mem hv] at h1
  have := card_pos.2 ⟨v, hv⟩
  omega

lemma pendant_identity {V : Finset (Fin N)} {E} (h : Good V E) {v a : Fin N} (hv : v ∈ V)
    (ha : a ∉ V) :
    ((N - V.card : ℕ) : ℝ) * W j (insert s(v, a) E) + dg' E v * W j E +
      ∑ y ∈ chords V E v, W j (insert s(v, y) E) = j * W j E := by
  have total : ∑ y, W j (insert s(v, y) E) = j * W j E := by
    unfold W
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun G hG => ?_
    rw [← sum_ind hG v, sum_mul]
    exact sum_congr rfl fun y _ => has_insert _ _ _
  have out : ∑ y ∈ Vᶜ, W j (insert s(v, y) E) =
      ((N - V.card : ℕ) : ℝ) * W j (insert s(v, a) E) := by
    rw [sum_congr rfl fun y hy => W_pendant_sym h hv (mem_compl.1 hy) ha, sum_const,
      card_compl, Fintype.card_fin, nsmul_eq_mul]
  have inn : ∑ y ∈ V, W j (insert s(v, y) E) =
      dg' E v * W j E + ∑ y ∈ chords V E v, W j (insert s(v, y) E) := by
    rw [← sum_filter_add_sum_filter_not V (fun y => s(v, y) ∈ E)]
    congr 1
    · rw [sum_congr rfl fun y hy => by rw [insert_eq_of_mem (mem_filter.1 hy).2], sum_const,
        card_nbrs h, nsmul_eq_mul]
    · symm
      refine sum_subset (fun y hy => ?_) fun y hy hn => ?_
      · rw [chords, mem_filter] at hy
        exact mem_filter.2 ⟨hy.1, hy.2.2⟩
      · rw [mem_filter] at hy
        have : y = v := by
          by_contra hne
          exact hn (mem_filter.2 ⟨hy.1, hne, hy.2⟩)
        subst this
        unfold W
        refine sum_eq_zero fun G _ => ?_
        rw [has_insert, ind_diag, zero_mul]
  rw [← total, ← sum_add_sum_compl V, out, inn]
  ring

/-! ## The identity for edges outside `V` -/

lemma sum_outside {V : Finset (Fin N)} {G : SimpleGraph (Fin N)} (hG : G ∈ regs N j) :
    ∑ x ∈ Vᶜ, ∑ y ∈ Vᶜ, ind G s(x, y) =
      ((N : ℝ) - 2 * V.card) * j + ∑ x ∈ V, ∑ y ∈ V, ind G s(x, y) := by
  have row : ∀ x, ∑ y ∈ Vᶜ, ind G s(x, y) = j - ∑ y ∈ V, ind G s(x, y) := by
    intro x
    rw [← sum_ind hG x, ← sum_add_sum_compl V fun y => ind G s(x, y)]
    ring
  have col : ∑ x ∈ Vᶜ, ∑ y ∈ V, ind G s(x, y) =
      (V.card : ℝ) * j - ∑ x ∈ V, ∑ y ∈ V, ind G s(x, y) := by
    rw [sum_comm]
    have : ∀ y ∈ V, ∑ x ∈ Vᶜ, ind G s(x, y) = j - ∑ x ∈ V, ind G s(x, y) := by
      intro y _
      simp only [Sym2.eq_swap (b := y)]
      exact row y
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_comm]
  rw [sum_congr rfl fun x _ => row x, sum_sub_distrib, col, sum_const, nsmul_eq_mul, card_compl,
    Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ V)]
  ring

lemma disjoint_identity {V : Finset (Fin N)} {E} (h : Good V E) {a b : Fin N} (hab : a ≠ b)
    (ha : a ∉ V) (hb : b ∉ V) :
    (((N - V.card : ℕ) : ℝ) * ((N - V.card - 1 : ℕ) : ℝ)) * W j (insert s(a, b) E) =
      ((N : ℝ) - 2 * V.card) * j * W j E + ∑ x ∈ V, ∑ y ∈ V, W j (insert s(x, y) E) := by
  have expand : ∀ S T : Finset (Fin N), ∑ x ∈ S, ∑ y ∈ T, W j (insert s(x, y) E) =
      ∑ G ∈ regs N j, (∑ x ∈ S, ∑ y ∈ T, ind G s(x, y)) * has G E := by
    intro S T
    unfold W
    simp only [has_insert, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  have inner : ∀ x ∈ Vᶜ, ∑ y ∈ Vᶜ, W j (insert s(x, y) E) =
      ((N - V.card - 1 : ℕ) : ℝ) * W j (insert s(a, b) E) := by
    intro x hx
    rw [← sum_erase_add _ _ hx]
    have h0 : W j (insert s(x, x) E) = 0 := by
      unfold W
      refine sum_eq_zero fun G _ => ?_
      rw [has_insert, ind_diag, zero_mul]
    rw [h0, add_zero, sum_congr rfl fun y hy =>
      W_disjoint_sym h (ne_of_mem_erase hy).symm hab (mem_compl.1 hx)
        (mem_compl.1 (mem_of_mem_erase hy)) ha hb, sum_const, card_erase_of_mem hx, card_compl,
      Fintype.card_fin, nsmul_eq_mul]
  have lhs : ∑ x ∈ Vᶜ, ∑ y ∈ Vᶜ, W j (insert s(x, y) E) =
      (((N - V.card : ℕ) : ℝ) * ((N - V.card - 1 : ℕ) : ℝ)) * W j (insert s(a, b) E) := by
    rw [sum_congr rfl inner, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← lhs, expand, expand]
  unfold W
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun G hG => ?_
  rw [sum_outside hG]
  ring

/-! ## The 2-switch `uv, ab <-> ua, vb` -/

lemma symmDiff_adj' (G H : SimpleGraph (Fin N)) (z y : Fin N) :
    (symmDiff G H).Adj z y ↔ (G.Adj z y ∧ ¬H.Adj z y) ∨ (H.Adj z y ∧ ¬G.Adj z y) := Iff.rfl

lemma card_symmDiff_nbrs (G H : SimpleGraph (Fin N)) (z p q : Fin N)
    (hH : ∀ y, H.Adj z y ↔ y = p ∨ y = q) (hp : G.Adj z p) (hq : ¬G.Adj z q) :
    (univ.filter ((symmDiff G H).Adj z)).card = (univ.filter (G.Adj z)).card := by
  have hpq : p ≠ q := fun h => hq (h ▸ hp)
  have : univ.filter ((symmDiff G H).Adj z) = insert q ((univ.filter (G.Adj z)).erase p) := by
    ext y
    rw [mem_insert, mem_erase, mem_filter, mem_filter]
    simp only [mem_univ, true_and, symmDiff_adj', hH]
    by_cases h1 : y = p
    · subst h1; simp [hp, hpq]
    by_cases h2 : y = q
    · subst h2; simp [hq]
    simp [h1, h2]
  rw [this, card_insert_of_notMem, card_erase_add_one]
  · simpa using hp
  · simp [hq]

lemma card_symmDiff_same (G H : SimpleGraph (Fin N)) (z : Fin N) (hH : ∀ y, ¬H.Adj z y) :
    (univ.filter ((symmDiff G H).Adj z)).card = (univ.filter (G.Adj z)).card := by
  refine congrArg card (filter_congr fun y _ => ?_)
  simp [symmDiff_adj', hH]

def square (u v a b : Fin N) : SimpleGraph (Fin N) :=
  SimpleGraph.fromEdgeSet {s(u, v), s(a, b), s(u, a), s(v, b)}

lemma toggle_mem {u v a b : Fin N} (huv : u ≠ v) (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) {G : SimpleGraph (Fin N)} (hG : G ∈ regs N j)
    (h : (G.Adj u v ∧ G.Adj a b ∧ ¬G.Adj u a ∧ ¬G.Adj v b) ∨
      (G.Adj u a ∧ G.Adj v b ∧ ¬G.Adj u v ∧ ¬G.Adj a b)) :
    symmDiff G (square u v a b) ∈ regs N j := by
  rw [mem_regs] at hG ⊢
  intro z
  rw [← hG z]
  have nb : ∀ p q : Fin N, (∀ y, (square u v a b).Adj z y ↔ y = p ∨ y = q) →
      (G.Adj z p ∧ ¬G.Adj z q) ∨ (G.Adj z q ∧ ¬G.Adj z p) →
      (univ.filter ((symmDiff G (square u v a b)).Adj z)).card = (univ.filter (G.Adj z)).card := by
    intro p q hH h'
    rcases h' with h' | h'
    · exact card_symmDiff_nbrs G _ z p q hH h'.1 h'.2
    · exact card_symmDiff_nbrs G _ z q p (fun y => (hH y).trans or_comm) h'.1 h'.2
  have hvu := huv.symm
  have hba := hab.symm
  have hau := hua.symm
  have hbu := hub.symm
  have hav := hva.symm
  have hbv := hvb.symm
  by_cases h1 : z = u
  · subst h1
    refine nb v a (fun y => ?_) ?_
    · simp only [square, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      grind
    · tauto
  by_cases h2 : z = v
  · subst h2
    refine nb u b (fun y => ?_) ?_
    · simp only [square, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      grind
    · simp only [G.adj_comm z u]; tauto
  by_cases h3 : z = a
  · subst h3
    refine nb b u (fun y => ?_) ?_
    · simp only [square, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      grind
    · simp only [G.adj_comm z u]; tauto
  by_cases h4 : z = b
  · subst h4
    refine nb a v (fun y => ?_) ?_
    · simp only [square, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      grind
    · simp only [G.adj_comm z a, G.adj_comm z v]; tauto
  refine card_symmDiff_same G _ z fun y => ?_
  simp only [square, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sym2.eq_iff]
  grind

lemma switching {u v a b : Fin N} (huv : u ≠ v) (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) {E : Finset (Sym2 (Fin N))}
    (h1 : s(u, v) ∉ E) (h2 : s(a, b) ∉ E) (h3 : s(u, a) ∉ E) (h4 : s(v, b) ∉ E) :
    ∑ G ∈ regs N j,
        has G E * (ind G s(u, v) * ind G s(a, b) * (1 - ind G s(u, a)) * (1 - ind G s(v, b))) =
      ∑ G ∈ regs N j,
        has G E * (ind G s(u, a) * ind G s(v, b) * (1 - ind G s(u, v)) * (1 - ind G s(a, b))) := by
  set T := square u v a b with hT
  have tog : ∀ (G : SimpleGraph (Fin N)) (x y : Fin N), T.Adj x y →
      ((symmDiff G T).Adj x y ↔ ¬G.Adj x y) := by
    intro G x y h
    simp [symmDiff_def, h]
  have keep : ∀ G : SimpleGraph (Fin N), ∀ e ∈ E, ind (symmDiff G T) e = ind G e := by
    intro G e he
    induction e using Sym2.inductionOn with
    | hf x y =>
      have : ¬T.Adj x y := by
        simp only [hT, square, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rintro ⟨h | h | h | h, -⟩ <;> rw [h] at he <;> contradiction
      unfold ind
      simp [symmDiff_def, this]
  have keep' : ∀ G : SimpleGraph (Fin N), has (symmDiff G T) E = has G E := fun G =>
    prod_congr rfl (keep G)
  have A1 : T.Adj u v := by simp [hT, square, huv]
  have A2 : T.Adj a b := by simp [hT, square, hab]
  have A3 : T.Adj u a := by simp [hT, square, hua]
  have A4 : T.Adj v b := by simp [hT, square, hvb]
  have form : ∀ (G : SimpleGraph (Fin N)) (p q r t : Fin N),
      ind G s(p, q) * ind G s(r, t) * (1 - ind G s(p, r)) * (1 - ind G s(q, t)) =
        if G.Adj p q ∧ G.Adj r t ∧ ¬G.Adj p r ∧ ¬G.Adj q t then 1 else 0 := by
    intro G p q r t
    unfold ind
    simp only [SimpleGraph.mem_edgeSet]
    by_cases h1 : G.Adj p q <;> by_cases h2 : G.Adj r t <;> by_cases h3 : G.Adj p r <;>
      by_cases h4 : G.Adj q t <;> simp [h1, h2, h3, h4]
  have form' : ∀ G : SimpleGraph (Fin N),
      ind G s(u, a) * ind G s(v, b) * (1 - ind G s(u, v)) * (1 - ind G s(a, b)) =
        if G.Adj u a ∧ G.Adj v b ∧ ¬G.Adj u v ∧ ¬G.Adj a b then 1 else 0 :=
    fun G => form G u a v b
  simp only [form, form', mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun G _ => symmDiff G T) (fun G _ => symmDiff G T) (fun G hG => ?_)
    (fun G hG => ?_) (fun G _ => symmDiff_symmDiff_cancel_right T G)
    (fun G _ => symmDiff_symmDiff_cancel_right T G) fun G _ => (keep' G).symm
  · rw [mem_filter] at hG ⊢
    refine ⟨toggle_mem huv hab hua hub hva hvb hG.1 (Or.inl hG.2), ?_⟩
    rw [tog G _ _ A1, tog G _ _ A2, tog G _ _ A3, tog G _ _ A4, not_not, not_not]
    tauto
  · rw [mem_filter] at hG ⊢
    refine ⟨toggle_mem huv hab hua hub hva hvb hG.1 (Or.inr hG.2), ?_⟩
    rw [tog G _ _ A1, tog G _ _ A2, tog G _ _ A3, tog G _ _ A4, not_not, not_not]
    tauto

/-! ## One edge, and complements -/

lemma W_single (hN : 2 ≤ N) {a b : Fin N} (hab : a ≠ b) :
    ((N : ℝ) - 1) * W j {s(a, b)} = j * W j (∅ : Finset (Sym2 (Fin N))) := by
  have h : Good (∅ : Finset (Fin N)) ∅ := fun e he => absurd he (notMem_empty e)
  have key := disjoint_identity (j := j) h hab (notMem_empty _) (notMem_empty _)
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  simp only [card_empty, Nat.sub_zero, CharP.cast_eq_zero, mul_zero, sub_zero, sum_empty,
    add_zero, insert_empty_eq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at key
  refine mul_left_cancel₀ hN0 ?_
  linear_combination key

lemma compl_mem_regs (hj : j + 1 ≤ N) {G : SimpleGraph (Fin N)} (hG : G ∈ regs N j) :
    Gᶜ ∈ regs N (N - 1 - j) := by
  rw [mem_regs] at hG ⊢
  intro v
  have : univ.filter (Gᶜ.Adj v) = (univ.filter (G.Adj v))ᶜ.erase v := by
    ext w
    simp [eq_comm]
  have h2 : (univ.filter (Gᶜ.Adj v)).card = N - 1 - j := by
    have := congrArg card this
    rw [card_erase_of_mem (by simp), card_compl, Fintype.card_fin, hG] at this
    convert this using 1
    omega
  convert h2

lemma W_compl (hj : j + 1 ≤ N) {E : Finset (Sym2 (Fin N))} (hE : ∀ e ∈ E, ¬e.IsDiag) :
    W j E = ∑ S ∈ E.powerset, (-1) ^ S.card * W (N - 1 - j) S := by
  have hj' : N - 1 - j + 1 ≤ N := by omega
  have e2 : N - 1 - (N - 1 - j) = j := by omega
  have reidx : ∀ g : SimpleGraph (Fin N) → ℝ,
      ∑ G ∈ regs N j, g G = ∑ G ∈ regs N (N - 1 - j), g Gᶜ := by
    intro g
    refine sum_bij' (fun G _ => Gᶜ) (fun G _ => Gᶜ) (fun _ h => compl_mem_regs hj h)
      (fun G h => ?_) (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
      fun _ _ => by rw [compl_compl]
    have := compl_mem_regs hj' h
    rwa [e2] at this
  unfold W
  rw [reidx]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  have flip : ∀ e ∈ E, ind Gᶜ e = -ind G e + 1 := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hxy : x ≠ y := by simpa using hE _ he
      unfold ind
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
      by_cases h : G.Adj x y <;> simp [h, hxy]
  unfold has
  rw [prod_congr rfl flip, prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_neg, prod_const_one, mul_one]

end

end OneFactorizations.Inclusion
