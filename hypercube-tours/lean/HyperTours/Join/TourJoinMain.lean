module

public import HyperTours.Join.TourJoin

/-!
# `TourJoin` (article, Lemma 9.1)
-/

@[expose] public section

open Finset

namespace HyperTours
namespace Join

/-! ## The ends of a path cover -/

section Ends

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P 𝒬 : Finset (Sym2 V)}

/-- A path of a path cover has exactly two ends. -/
lemma two_ends (h : IsPathCover G P 𝒬) (x : V) : ∃ a b : V, a ≠ b ∧
    #{e ∈ P | a ∈ e} = 1 ∧ #{e ∈ P | b ∈ e} = 1 ∧ (gE P).Reachable x a ∧ (gE P).Reachable x b ∧
    ∀ c, #{e ∈ P | c ∈ e} = 1 → (gE P).Reachable x c → c = a ∨ c = b := by
  classical
  set H := gE P with hH
  set K := H.connectedComponentMk x with hK
  have htree : K.toSimpleGraph.IsTree :=
    ⟨K.connected_toSimpleGraph, (h.acyclic : H.IsAcyclic).induce _⟩
  have hdeg : ∀ v : K, K.toSimpleGraph.degree v = #{e ∈ P | (v : V) ∈ e} := by
    intro v
    have h1 : ({e ∈ P | (v : V) ∈ e} : Finset (Sym2 V))
        = (K.toSimpleGraph.neighborFinset v).image fun u : K => s((v : V), (u : V)) := by
      ext e
      simp only [mem_filter, mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨he, hv⟩
        obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
        have hadj : H.Adj v u := gE_adj.2 ⟨he, ne_of_mem h.edges he⟩
        have hu : u ∈ K.supp := K.mem_supp_of_adj_mem_supp v.2 hadj
        exact ⟨⟨u, hu⟩, hadj, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(gE_adj.1 hu).1, Sym2.mem_mk_left _ _⟩
    rw [h1, card_image_of_injective, SimpleGraph.card_neighborFinset_eq_degree]
    exact fun a b hab => Subtype.ext (Sym2.congr_right.1 hab)
  set E1 : Finset K := univ.filter fun v => #{e ∈ P | (v : V) ∈ e} = 1 with hE1
  have hcard : #E1 = 2 := by
    have h1 := K.toSimpleGraph.sum_degrees_eq_twice_card_edges
    have h2 := htree.card_edgeFinset
    have h3 : ∀ v : K, K.toSimpleGraph.degree v
        + (if #{e ∈ P | (v : V) ∈ e} = 1 then 1 else 0) = 2 := by
      intro v
      rw [hdeg v]
      have := h.deg (v : V)
      split_ifs <;> omega
    have h4 := sum_congr (s₁ := (univ : Finset K)) rfl fun v _ => h3 v
    rw [sum_add_distrib, sum_boole, sum_const, card_univ, smul_eq_mul, Nat.cast_id, h1] at h4
    rw [hE1]; omega
  obtain ⟨a, b, hab, hE⟩ := card_eq_two.1 hcard
  have hmem : ∀ c : K, c ∈ E1 ↔ c = a ∨ c = b := fun c => by rw [hE]; simp
  have ha : #{e ∈ P | (a : V) ∈ e} = 1 := (mem_filter.1 ((hmem a).2 (Or.inl rfl))).2
  have hb : #{e ∈ P | (b : V) ∈ e} = 1 := (mem_filter.1 ((hmem b).2 (Or.inr rfl))).2
  have reach : ∀ c : K, H.Reachable x c := fun c =>
    (SimpleGraph.ConnectedComponent.exact c.2).symm
  refine ⟨a, b, fun e => hab (Subtype.ext e), ha, hb, reach a, reach b, fun c hc hr => ?_⟩
  have hcK : c ∈ K.supp := SimpleGraph.ConnectedComponent.sound hr.symm
  rcases (hmem ⟨c, hcK⟩).1 (mem_filter.2 ⟨mem_univ _, hc⟩) with e | e
  exacts [Or.inl (congrArg Subtype.val e), Or.inr (congrArg Subtype.val e)]

lemma end_of_pair (h : IsPathCover G P 𝒬) {u v : V} (hq : s(u, v) ∈ 𝒬) :
    u ≠ v ∧ #{e ∈ P | u ∈ e} = 1 ∧ #{e ∈ P | v ∈ e} = 1 ∧ (gE P).Reachable u v :=
  (h.ends u v).1 hq

lemma exists_partner (h : IsPathCover G P 𝒬) {u : V} (hu : #{e ∈ P | u ∈ e} = 1) :
    ∃ v, s(u, v) ∈ 𝒬 := by
  obtain ⟨a, b, hab, ha, hb, ra, rb, huniq⟩ := two_ends h u
  rcases huniq u hu .rfl with rfl | rfl
  · exact ⟨b, (h.ends _ _).2 ⟨hab, hu, hb, rb⟩⟩
  · exact ⟨a, (h.ends _ _).2 ⟨hab.symm, hu, ha, ra⟩⟩

lemma partner_unique (h : IsPathCover G P 𝒬) {u v w : V} (hv : s(u, v) ∈ 𝒬)
    (hw : s(u, w) ∈ 𝒬) : v = w := by
  obtain ⟨n1, hu, hv1, r1⟩ := end_of_pair h hv
  obtain ⟨n2, -, hw1, r2⟩ := end_of_pair h hw
  obtain ⟨a, b, -, -, -, -, -, huniq⟩ := two_ends h u
  rcases huniq u hu .rfl with e | e <;> rcases huniq v hv1 r1 with f | f <;>
    rcases huniq w hw1 r2 with g | g
  all_goals first
    | exact f.trans g.symm
    | exact absurd (e.trans f.symm) n1
    | exact absurd (e.trans g.symm) n2

end Ends

lemma card_twoFactor {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (h : IsTwoFactor G M) : #M = Fintype.card V := by
  have h1 : ∑ v : V, #{e ∈ M | v ∈ e} = ∑ e ∈ M, #{v : V | v ∈ e} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (v : V) (e : Sym2 V) => v ∈ e)
  have h2 : ∀ e ∈ M, #{v : V | v ∈ e} = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have : ({v : V | v ∈ s(x, y)} : Finset V) = {x, y} := by
        ext v; simp
      rw [this, card_pair (ne_of_mem h.1 he)]
  rw [sum_congr rfl fun v _ => h.2 v, sum_congr rfl h2, sum_const, sum_const, card_univ,
    smul_eq_mul, smul_eq_mul] at h1
  omega

/-! ## The order of the copies -/

/-- The height in the Gray code of `Q q` of the ordered copy `k`. -/
def height (L k : ℕ) : ℕ := if (k / L) % 2 = 0 then k % L + 1 else L - k % L

def column (L k : ℕ) : Fin 4 := ![0, 3, 2, 1] (Fin.ofNat 4 (k / L))

section Order

variable {L : ℕ}

lemma height_pos (hL : 0 < L) (k : ℕ) : 0 < height L k ∧ height L k ≤ L := by
  have := Nat.mod_lt k hL
  unfold height; split_ifs <;> omega

lemma column_inj {c c' : ℕ} (hc : c < 4) (hc' : c' < 4)
    (h : (![0, 3, 2, 1] (Fin.ofNat 4 c) : Fin 4) = ![0, 3, 2, 1] (Fin.ofNat 4 c')) : c = c' := by
  interval_cases c <;> interval_cases c' <;> first | rfl | exact absurd h (by decide)

lemma column_height_inj (hL : 0 < L) {k k' : ℕ} (hk : k < 4 * L) (hk' : k' < 4 * L)
    (h1 : column L k = column L k') (h2 : height L k = height L k') : k = k' := by
  have hd : k / L = k' / L := column_inj ((Nat.div_lt_iff_lt_mul hL).2 hk)
    ((Nat.div_lt_iff_lt_mul hL).2 hk') h1
  have m1 := Nat.mod_lt k hL
  have m2 := Nat.mod_lt k' hL
  have hm : k % L = k' % L := by
    unfold height at h2
    rw [← hd] at h2
    split_ifs at h2 <;> omega
  rw [← Nat.div_add_mod k L, ← Nat.div_add_mod k' L, hd, hm]

/-- Consecutive copies differ either in the column or in the height. -/
lemma next_copy (hL : 0 < L) {k : ℕ} (hk : k + 1 < 4 * L) :
    (column L k = column L (k + 1) ∧
        (height L (k + 1) = height L k + 1 ∨ height L k = height L (k + 1) + 1)) ∨
      (height L k = height L (k + 1) ∧
        (column L (k + 1) = column L k + 1 ∨ column L k = column L (k + 1) + 1)) := by
  have m1 := Nat.mod_lt k hL
  have e := Nat.div_add_mod k L
  by_cases h : k % L + 1 < L
  · have hk1 : k + 1 = k % L + 1 + L * (k / L) := by omega
    have d1 : (k + 1) / L = k / L := by
      rw [hk1, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt h, zero_add]
    have d2 : (k + 1) % L = k % L + 1 := by
      rw [hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    refine Or.inl ⟨by unfold column; rw [d1], ?_⟩
    unfold height
    rw [d1, d2]
    split_ifs <;> omega
  · have hk1 : k + 1 = L * (k / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have d1 : (k + 1) / L = k / L + 1 := by rw [hk1, Nat.mul_div_cancel_left _ hL]
    have d2 : (k + 1) % L = 0 := by rw [hk1, Nat.mul_mod_right]
    have hc : k / L + 1 < 4 := by
      rw [← d1]; exact (Nat.div_lt_iff_lt_mul hL).2 hk
    refine Or.inr ⟨?_, ?_⟩
    · unfold height
      rw [d1, d2]
      split_ifs <;> omega
    · unfold column
      rw [d1]
      have : ∀ c, c + 1 < 4 →
          (![0, 3, 2, 1] (Fin.ofNat 4 (c + 1)) : Fin 4) = ![0, 3, 2, 1] (Fin.ofNat 4 c) + 1 ∨
          (![0, 3, 2, 1] (Fin.ofNat 4 c) : Fin 4) = ![0, 3, 2, 1] (Fin.ofNat 4 (c + 1)) + 1 := by
        intro c hc
        have : c < 3 := by omega
        interval_cases c <;> decide
      exact this _ hc

lemma first_copy (hL : 0 < L) : column L 0 = 0 ∧ height L 0 = 1 := by
  refine ⟨?_, by simp [height]⟩
  unfold column; rw [Nat.zero_div]; rfl

lemma last_copy (hL : 0 < L) : column L (4 * L - 1) = 1 ∧ height L (4 * L - 1) = 1 := by
  have h : 4 * L - 1 = (L - 1) + L * 3 := by omega
  have d1 : (4 * L - 1) / L = 3 := by
    rw [h, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega), zero_add]
  have d2 : (4 * L - 1) % L = L - 1 := by
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold column; rw [d1]; rfl, ?_⟩
  unfold height
  rw [d1, if_neg (by norm_num), d2]
  omega

end Order

/-! ## The joining -/

theorem tourJoin : TourJoin := by
  intro D q _ hq
  obtain ⟨g, hg, hgadj⟩ := exists_gray q
  obtain ⟨C0, hC2, hCc, hCr⟩ := special_exists (D := D)
  set L := 2 ^ q - 1 with hLdef
  have h2q : 2 ≤ 2 ^ q := le_self_pow (by norm_num) (by omega)
  have hL : 0 < L := by omega
  have hM : copies q = 4 * L := rfl
  set y : ℕ → Cube q := fun j => g (Fin.ofNat (2 ^ q) j) with hy
  have yinj : ∀ i j, i < 2 ^ q → j < 2 ^ q → y i = y j → i = j := by
    intro i j hi hj h
    have := congrArg Fin.val (hg.1 h)
    simpa [Fin.ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  have yadj : ∀ i j, i < 2 ^ q → j < 2 ^ q → (j = i + 1 ∨ i = j + 1) → (Q q).Adj (y i) (y j) := by
    intro i j hi hj h
    have vi : (Fin.ofNat (2 ^ q) i).val = i := by simp [Fin.ofNat, Nat.mod_eq_of_lt hi]
    have vj : (Fin.ofNat (2 ^ q) j).val = j := by simp [Fin.ofNat, Nat.mod_eq_of_lt hj]
    rcases h with h | h
    · exact hgadj _ _ (by rw [vi, vj, h])
    · exact (hgadj _ _ (by rw [vi, vj, h])).symm
  have hlt : ∀ k, height L k < 2 ^ q := fun k => by have := (height_pos hL k).2; omega
  set od : ℕ → Cube (2 + q) := fun k => Fin.append (sq (column L k)) (y (height L k)) with hod
  set sp : Fin 4 → Cube (2 + q) := fun i => Fin.append (sq i) (y 0) with hsp
  have od_inj : ∀ k k', k < 4 * L → k' < 4 * L → od k = od k' → k = k' := by
    intro k k' hk hk' h
    obtain ⟨h1, h2⟩ := append_inj.1 h
    exact column_height_inj hL hk hk' (sq_bij.1 h1) (yinj _ _ (hlt _) (hlt _) h2)
  have od_sp : ∀ k i, od k ≠ sp i := by
    intro k i h
    have := yinj _ _ (hlt k) (by omega) (append_inj.1 h).2
    have := (height_pos hL k).1
    omega
  have sp_inj : Function.Injective sp := fun i j h => sq_bij.1 (append_inj.1 h).1
  have od_adj : ∀ k, k + 1 < 4 * L → (Q (2 + q)).Adj (od k) (od (k + 1)) := by
    intro k hk
    rcases next_copy hL hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [hod, h1]
      exact (adj_vertical _ _ _).2 (yadj _ _ (hlt _) (hlt _) h2)
    · simp only [hod, h1]
      exact (adj_horizontal _ _ _).2 (sq_adj _ _ h2)
  have od_first : (Q (2 + q)).Adj (sp 0) (od 0) := by
    simp only [hod, hsp, (first_copy hL).1, (first_copy hL).2]
    exact (adj_vertical _ _ _).2 (yadj _ _ (by omega) (by omega) (Or.inl rfl))
  have od_last : (Q (2 + q)).Adj (sp 1) (od (4 * L - 1)) := by
    simp only [hod, hsp, (last_copy hL).1, (last_copy hL).2]
    exact (adj_vertical _ _ _).2 (yadj _ _ (by omega) (by omega) (Or.inl rfl))
  have cover : ∀ c : Cube (2 + q), (∃ i, c = sp i) ∨ ∃ k, k < 4 * L ∧ c = od k := by
    let f : Fin 4 ⊕ Fin (4 * L) → Cube (2 + q) := Sum.elim sp fun k => od k
    have finj : Function.Injective f := by
      rintro (i | k) (i' | k') h
      · exact congrArg _ (sp_inj h)
      · exact absurd h.symm (od_sp _ _)
      · exact absurd h (od_sp _ _)
      · exact congrArg _ (Fin.ext (od_inj _ _ k.isLt k'.isLt h))
    have fbij : Function.Bijective f := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨finj, ?_⟩
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, pow_add]
      omega
    intro c
    obtain ⟨(i | k), h⟩ := fbij.2 c
    · exact Or.inl ⟨i, h.symm⟩
    · exact Or.inr ⟨k, k.isLt, h.symm⟩
  refine ⟨fun k => od k, fun k k' h => Fin.ext (od_inj _ _ (by rw [← hM]; exact k.isLt)
    (by rw [← hM]; exact k'.isLt) h), ?_⟩
  intro 𝒬 ⟨P0, hP0⟩
  set pt : Cube D → Cube (2 + q) → Cube (D + (2 + q)) := fun u c => Fin.append u c with hpt
  have pt_inj : ∀ u u' c c', pt u c = pt u' c' ↔ u = u' ∧ c = c' := fun _ _ _ _ => append_inj
  -- the two ends of a pair
  set a : Sym2 (Cube D) → Cube D := fun e => e.out.1 with had
  set b : Sym2 (Cube D) → Cube D := fun e => e.out.2 with hbd
  have hab : ∀ e : Sym2 (Cube D), s(a e, b e) = e := fun e => e.out_eq
  have hqa : ∀ e ∈ 𝒬, s(a e, b e) ∈ 𝒬 := fun e he => (hab e).symm ▸ he
  have hqb : ∀ e ∈ 𝒬, s(b e, a e) ∈ 𝒬 := fun e he => Sym2.eq_swap ▸ hqa e he
  have a_inj : ∀ e ∈ 𝒬, ∀ e' ∈ 𝒬, a e = a e' → e = e' := by
    intro e he e' he' h
    have := partner_unique hP0 (hqa e he) (h ▸ hqa e' he')
    rw [← hab e, ← hab e', h, this]
  have b_inj : ∀ e ∈ 𝒬, ∀ e' ∈ 𝒬, b e = b e' → e = e' := by
    intro e he e' he' h
    have := partner_unique hP0 (hqb e he) (h ▸ hqb e' he')
    rw [← hab e, ← hab e', h, this]
  have a_ne_b : ∀ e ∈ 𝒬, ∀ e' ∈ 𝒬, a e ≠ b e' := by
    intro e he e' he' h
    have h1 := partner_unique hP0 (hqa e he) (h ▸ hqb e' he')
    have h2 : e = e' := by rw [← hab e, ← hab e', h, h1, Sym2.eq_swap]
    subst h2
    exact (end_of_pair hP0 (hqa e he)).1 h
  -- the edges
  set φ : Cube D × Fin 4 → Cube (D + (2 + q)) := fun x => pt x.1 (sp x.2) with hφ
  have φ_inj : Function.Injective φ := by
    intro x x' h
    obtain ⟨h1, h2⟩ := (pt_inj _ _ _ _).1 h
    exact Prod.ext h1 (sp_inj h2)
  set C' := C0.image (Sym2.map φ) with hC'
  set w : Sym2 (Cube D) → ℕ → Cube D := fun e k => if k % 2 = 0 then b e else a e with hw
  set st : Sym2 (Cube D) → ℕ → Sym2 (Cube (D + (2 + q))) :=
    fun e k => s(pt (w e k) (od k), pt (w e k) (od (k + 1))) with hst
  set j0 : Sym2 (Cube D) → Sym2 (Cube (D + (2 + q))) :=
    fun e => s(pt (a e) (sp 0), pt (a e) (od 0)) with hj0
  set j1 : Sym2 (Cube D) → Sym2 (Cube (D + (2 + q))) :=
    fun e => s(pt (a e) (sp 1), pt (a e) (od (4 * L - 1))) with hj1
  set F : Sym2 (Cube D) → Finset (Sym2 (Cube (D + (2 + q)))) :=
    fun e => (range (4 * L - 1)).image (st e) ∪ {j0 e, j1 e} with hF
  set Jn := 𝒬.biUnion F with hJn
  set rung : Cube D → Sym2 (Cube (D + (2 + q))) := fun u => s(pt u (sp 0), pt u (sp 1)) with hrg
  set R := 𝒬.image fun e => rung (a e) with hR
  refine ⟨C' ∪ Jn, ?_, ?_⟩
  · have h1 : #C' ≤ 4 * 2 ^ D := by
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_twoFactor hC2, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_fin, mul_comm]
    have h2 : #Jn ≤ #𝒬 * (copies q + 1) := by
      refine card_biUnion_le_card_mul _ _ _ fun e _ => ?_
      refine (card_union_le _ _).trans ?_
      have h3 := card_image_le (s := range (4 * L - 1)) (f := st e)
      have h4 : #({j0 e, j1 e} : Finset _) ≤ 2 := card_le_two
      rw [card_range] at h3
      omega
    refine (card_union_le _ _).trans ?_
    rw [mul_comm (copies q + 1)]
    omega
  intro P hP
  set Pn := univ.biUnion fun k : Fin (copies q) => (P k).image (Sym2.map (inCopy (od k)))
    with hPn
  set T := (C' \ R) ∪ Jn ∪ Pn with hT
  -- membership
  have memJ : ∀ f, f ∈ Jn ↔ ∃ e ∈ 𝒬, (∃ k, k < 4 * L - 1 ∧ st e k = f) ∨ f = j0 e ∨ f = j1 e := by
    intro f
    simp only [hJn, hF, mem_biUnion, mem_union, mem_image, mem_range, mem_insert, mem_singleton]
  have memP : ∀ f, f ∈ Pn ↔ ∃ k, k < 4 * L ∧ ∃ hk : k < copies q, ∃ g ∈ P ⟨k, hk⟩,
      Sym2.map (inCopy (od k)) g = f := by
    intro f
    simp only [hPn, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨k, g, hg, rfl⟩
      exact ⟨k, hM ▸ k.isLt, k.isLt, g, hg, rfl⟩
    · rintro ⟨k, -, hk, g, hg, rfl⟩
      exact ⟨⟨k, hk⟩, g, hg, rfl⟩
  have C'_verts : ∀ f ∈ C', ∀ x ∈ f, ∃ u i, x = pt u (sp i) := by
    intro f hf x hx
    obtain ⟨g, -, rfl⟩ := mem_image.1 hf
    obtain ⟨z, -, rfl⟩ := Sym2.mem_map.1 hx
    exact ⟨z.1, z.2, rfl⟩
  have P_verts : ∀ (k : ℕ) (g : Sym2 (Cube D)) x, x ∈ Sym2.map (inCopy (od k)) g →
      ∃ u ∈ g, x = pt u (od k) := by
    intro k g x hx
    obtain ⟨z, hz, rfl⟩ := Sym2.mem_map.1 hx
    exact ⟨z, hz, rfl⟩
  have Tsub : T ⊆ (C' ∪ Jn) ∪ Pn := by
    refine union_subset_union (union_subset_union sdiff_subset subset_rfl) subset_rfl
  have edges : ∀ f ∈ T, f ∈ (Q (D + (2 + q))).edgeSet := by
    intro f hf
    rcases mem_union.1 hf with hf | hf
    rcases mem_union.1 hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 (mem_sdiff.1 hf).1
      have := hC2.1 g hg
      induction g using Sym2.ind with
      | _ x x' =>
        obtain ⟨u, i⟩ := x
        obtain ⟨u', i'⟩ := x'
        rcases (show (B D).Adj (u, i) (u', i') from this) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only at h1 h2
          subst h1
          exact (adj_vertical _ _ _).2 ((adj_horizontal _ _ _).2 (sq_adj _ _ h2))
        · dsimp only at h1 h2
          subst h2
          exact (adj_horizontal _ _ _).2 h1
    · obtain ⟨e, -, (⟨k, hk, rfl⟩ | rfl | rfl)⟩ := (memJ f).1 hf
      · exact (adj_vertical _ _ _).2 (od_adj _ (by omega))
      · exact (adj_vertical _ _ _).2 od_first
      · exact (adj_vertical _ _ _).2 od_last
    · obtain ⟨k, -, hk, g, hg, rfl⟩ := (memP f).1 hf
      have := (hP ⟨k, hk⟩).edges g hg
      induction g using Sym2.ind with
      | _ x x' => exact (adj_horizontal _ _ _).2 this
  -- the three families are disjoint
  have J_spread : ∀ f ∈ Jn, ∃ u c c', c ≠ c' ∧ (∃ k, k < 4 * L ∧ c' = od k) ∧
      f = s(pt u c, pt u c') := by
    intro f hf
    obtain ⟨e, -, (⟨k, hk, rfl⟩ | rfl | rfl)⟩ := (memJ f).1 hf
    · exact ⟨_, _, _, (od_adj k (by omega)).ne, ⟨k + 1, by omega, rfl⟩, rfl⟩
    · exact ⟨_, _, _, (od_sp _ _).symm, ⟨0, by omega, rfl⟩, rfl⟩
    · exact ⟨_, _, _, (od_sp _ _).symm, ⟨4 * L - 1, by omega, rfl⟩, rfl⟩
  have dCJ : Disjoint (C' \ R) Jn := by
    rw [disjoint_left]
    intro f hf hJ
    obtain ⟨u, c, c', -, ⟨k, -, rfl⟩, rfl⟩ := J_spread f hJ
    obtain ⟨u', i, h⟩ := C'_verts _ (mem_sdiff.1 hf).1 _ (Sym2.mem_mk_right _ _)
    exact od_sp _ _ ((pt_inj _ _ _ _).1 h).2
  have dP : Disjoint (C' \ R ∪ Jn) Pn := by
    rw [disjoint_left]
    intro f hf hPf
    obtain ⟨k, hk4, hk, g, -, rfl⟩ := (memP f).1 hPf
    rcases mem_union.1 hf with hf | hf
    · have := Sym2.out_fst_mem (Sym2.map (inCopy (od k)) g)
      obtain ⟨u', i, h⟩ := C'_verts _ (mem_sdiff.1 hf).1 _ this
      obtain ⟨z, -, hz⟩ := P_verts k g _ this
      exact od_sp _ _ ((pt_inj _ _ _ _).1 (hz.symm.trans h)).2
    · obtain ⟨u, c, c', hcc, -, he⟩ := J_spread _ hf
      have h1 : pt u c ∈ Sym2.map (inCopy (od k)) g := by rw [he]; exact Sym2.mem_mk_left _ _
      have h2 : pt u c' ∈ Sym2.map (inCopy (od k)) g := by rw [he]; exact Sym2.mem_mk_right _ _
      obtain ⟨z, -, hz⟩ := P_verts k g _ h1
      obtain ⟨z', -, hz'⟩ := P_verts k g _ h2
      exact hcc (((pt_inj _ _ _ _).1 hz).2.trans ((pt_inj _ _ _ _).1 hz').2.symm)
  have degT : ∀ v, #{f ∈ T | v ∈ f} = #{f ∈ C' \ R | v ∈ f} + #{f ∈ Jn | v ∈ f}
      + #{f ∈ Pn | v ∈ f} := by
    intro v
    rw [hT, filter_union, card_union_of_disjoint (disjoint_filter_filter dP), filter_union,
      card_union_of_disjoint (disjoint_filter_filter dCJ)]
  -- degrees at the special vertices
  have deg_sp : ∀ (x : Cube D) (i : Fin 4), #{f ∈ T | pt x (sp i) ∈ f} = 2 := by
    intro x i
    set v := pt x (sp i) with hv
    have hP0' : #{f ∈ Pn | v ∈ f} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro f hf hvf
      obtain ⟨k, -, hk, g, -, rfl⟩ := (memP f).1 hf
      obtain ⟨z, -, hz⟩ := P_verts k g _ hvf
      exact od_sp _ _ ((pt_inj _ _ _ _).1 hz).2.symm
    have hC : #{f ∈ C' | v ∈ f} = 2 := by
      have : ({f ∈ C' | v ∈ f} : Finset _) = {g ∈ C0 | (x, i) ∈ g}.image (Sym2.map φ) := by
        rw [hC', filter_image]
        congr 1
        refine filter_congr fun g _ => ?_
        rw [Sym2.mem_map]
        constructor
        · rintro ⟨z, hz, h⟩
          rwa [show z = (x, i) from φ_inj h] at hz
        · exact fun h => ⟨_, h, rfl⟩
      rw [this, card_image_of_injective _ (Sym2.map.injective φ_inj), hC2.2]
    have hsub : {f ∈ Jn | v ∈ f} = ({f ∈ C' | v ∈ f} ∩ R).image fun f =>
        if i = 0 then s(v, pt x (od 0)) else s(v, pt x (od (4 * L - 1))) := by
      have rung_C' : ∀ u, ∀ e ∈ 𝒬, u = a e → rung u ∈ C' := by
        intro u e _ _
        refine mem_image.2 ⟨s((u, (0 : Fin 4)), (u, 1)), hCr u, rfl⟩
      ext f
      simp only [mem_filter, mem_image, mem_inter]
      constructor
      · rintro ⟨hf, hvf⟩
        obtain ⟨e, he, (⟨k, hk, rfl⟩ | rfl | rfl)⟩ := (memJ f).1 hf
        · exfalso
          rcases Sym2.mem_iff.1 hvf with h | h
          · exact od_sp _ _ ((pt_inj _ _ _ _).1 h).2.symm
          · exact od_sp _ _ ((pt_inj _ _ _ _).1 h).2.symm
        · rcases Sym2.mem_iff.1 hvf with h | h
          swap
          · exact absurd ((pt_inj _ _ _ _).1 h).2.symm (od_sp _ _)
          obtain ⟨h1, h2⟩ := (pt_inj _ _ _ _).1 h
          have hi := sp_inj h2
          refine ⟨rung x, ⟨⟨rung_C' x e he h1, ?_⟩, mem_image.2 ⟨e, he, by rw [h1]⟩⟩, ?_⟩
          · rw [hv, hi]; exact Sym2.mem_mk_left _ _
          · rw [if_pos hi, hv, h1, hi]
        · rcases Sym2.mem_iff.1 hvf with h | h
          swap
          · exact absurd ((pt_inj _ _ _ _).1 h).2.symm (od_sp _ _)
          obtain ⟨h1, h2⟩ := (pt_inj _ _ _ _).1 h
          have hi := sp_inj h2
          refine ⟨rung x, ⟨⟨rung_C' x e he h1, ?_⟩, mem_image.2 ⟨e, he, by rw [h1]⟩⟩, ?_⟩
          · rw [hv, hi]; exact Sym2.mem_mk_right _ _
          · have : i ≠ 0 := by rw [hi]; decide
            rw [if_neg this, hv, h1, hi]
      · rintro ⟨g, ⟨⟨-, hvg⟩, hgR⟩, rfl⟩
        obtain ⟨e, he, rfl⟩ := mem_image.1 hgR
        have key : x = a e ∧ (i = 0 ∨ i = 1) := by
          rcases Sym2.mem_iff.1 hvg with h | h
          · obtain ⟨h1, h2⟩ := (pt_inj _ _ _ _).1 h
            exact ⟨h1, Or.inl (sp_inj h2)⟩
          · obtain ⟨h1, h2⟩ := (pt_inj _ _ _ _).1 h
            exact ⟨h1, Or.inr (sp_inj h2)⟩
        obtain ⟨h1, hi⟩ := key
        rcases hi with hi | hi
        · rw [if_pos hi]
          refine ⟨(memJ _).2 ⟨e, he, Or.inr (Or.inl ?_)⟩, Sym2.mem_mk_left _ _⟩
          simp only [hj0, hv, h1, hi]
        · have : i ≠ 0 := by rw [hi]; decide
          rw [if_neg this]
          refine ⟨(memJ _).2 ⟨e, he, Or.inr (Or.inr ?_)⟩, Sym2.mem_mk_left _ _⟩
          simp only [hj1, hv, h1, hi]
    have hJ : #{f ∈ Jn | v ∈ f} = #({f ∈ C' | v ∈ f} ∩ R) := by
      rw [hsub]
      refine card_image_of_injOn fun g hg g' hg' _ => ?_
      have key : ∀ g ∈ {f ∈ C' | v ∈ f} ∩ R, g = rung x := by
        intro g hg
        obtain ⟨h1, h2⟩ := mem_inter.1 hg
        obtain ⟨e, -, rfl⟩ := mem_image.1 h2
        have hvg := (mem_filter.1 h1).2
        rcases Sym2.mem_iff.1 hvg with h | h
        · rw [((pt_inj _ _ _ _).1 h).1]
        · rw [((pt_inj _ _ _ _).1 h).1]
      rw [key g hg, key g' hg']
    have hCR : #{f ∈ C' \ R | v ∈ f} = #({f ∈ C' | v ∈ f} \ R) := by
      congr 1
      ext f
      simp only [mem_filter, mem_sdiff]
      tauto
    rw [degT, hP0', hCR, hJ, add_zero, card_sdiff_add_card_inter, hC]
  -- degrees at the ordered vertices
  have deg_od : ∀ (x : Cube D) (k : ℕ), k < 4 * L → #{f ∈ T | pt x (od k) ∈ f} = 2 := by
    intro x k hk
    set v := pt x (od k) with hv
    have hkc : k < copies q := by rw [hM]; exact hk
    have hC0' : #{f ∈ C' \ R | v ∈ f} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro f hf hvf
      obtain ⟨u, i, h⟩ := C'_verts _ (mem_sdiff.1 hf).1 _ hvf
      exact od_sp _ _ ((pt_inj _ _ _ _).1 h).2
    have hPk : #{f ∈ Pn | v ∈ f} = #{g ∈ P ⟨k, hkc⟩ | x ∈ g} := by
      have : ({f ∈ Pn | v ∈ f} : Finset _)
          = {g ∈ P ⟨k, hkc⟩ | x ∈ g}.image (Sym2.map (inCopy (od k))) := by
        ext f
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨hf, hvf⟩
          obtain ⟨k', hk4, hk', g, hg, rfl⟩ := (memP f).1 hf
          obtain ⟨z, hz, h⟩ := P_verts k' g _ hvf
          obtain ⟨h1, h2⟩ := (pt_inj _ _ _ _).1 h
          have : k = k' := od_inj _ _ hk hk4 h2
          subst this
          exact ⟨g, ⟨hg, h1 ▸ hz⟩, rfl⟩
        · rintro ⟨g, ⟨hg, hx⟩, rfl⟩
          exact ⟨(memP _).2 ⟨k, hk, hkc, g, hg, rfl⟩, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩
      rw [this, card_image_of_injective]
      exact Sym2.map.injective fun u u' h => ((pt_inj _ _ _ _).1 h).1
    have hPQ := hP ⟨k, hkc⟩
    rw [degT, hC0', hPk, zero_add]
    have hdeg := hPQ.deg x
    by_cases hend : #{g ∈ P ⟨k, hkc⟩ | x ∈ g} = 1
    swap
    · have : #{f ∈ Jn | v ∈ f} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro f hf hvf
        apply hend
        have ends : ∀ e ∈ 𝒬, x = a e ∨ x = b e → #{g ∈ P ⟨k, hkc⟩ | x ∈ g} = 1 := by
          rintro e he (h | h) <;> rw [h]
          · exact (end_of_pair hPQ (hqa e he)).2.1
          · exact (end_of_pair hPQ (hqb e he)).2.1
        obtain ⟨e, he, (⟨k', hk', rfl⟩ | rfl | rfl)⟩ := (memJ f).1 hf
        · refine ends e he ?_
          have : x = w e k' := by
            rcases Sym2.mem_iff.1 hvf with h | h <;> exact ((pt_inj _ _ _ _).1 h).1
          simp only [hw] at this
          split_ifs at this
          exacts [Or.inr this, Or.inl this]
        · refine ends e he (Or.inl ?_)
          rcases Sym2.mem_iff.1 hvf with h | h <;> exact ((pt_inj _ _ _ _).1 h).1
        · refine ends e he (Or.inl ?_)
          rcases Sym2.mem_iff.1 hvf with h | h <;> exact ((pt_inj _ _ _ _).1 h).1
      rw [this]; omega
    rw [hend]
    suffices ∃ f0, {f ∈ Jn | v ∈ f} = {f0} by
      obtain ⟨f0, h⟩ := this
      rw [h, card_singleton]
    -- `v` lies on the edge `st e k'`
    have on_st : ∀ e k', v ∈ st e k' → k' + 1 < 4 * L → x = w e k' ∧ (k = k' ∨ k = k' + 1) := by
      intro e k' h hk'
      rcases Sym2.mem_iff.1 h with h | h
      · obtain ⟨h1, h2⟩ := (pt_inj _ _ _ _).1 h
        exact ⟨h1, Or.inl (od_inj _ _ hk (by omega) h2)⟩
      · obtain ⟨h1, h2⟩ := (pt_inj _ _ _ _).1 h
        exact ⟨h1, Or.inr (od_inj _ _ hk hk' h2)⟩
    have st_mem : ∀ e k', x = w e k' → (k = k' ∨ k = k' + 1) → v ∈ st e k' := by
      intro e k' h1 h2
      rcases h2 with h2 | h2
      · rw [hv, h1, h2]; exact Sym2.mem_mk_left _ _
      · rw [hv, h1, h2]; exact Sym2.mem_mk_right _ _
    have on_j0 : ∀ e, v ∈ j0 e → x = a e ∧ k = 0 := by
      intro e h
      rcases Sym2.mem_iff.1 h with h | h
      · exact absurd ((pt_inj _ _ _ _).1 h).2 (od_sp _ _)
      · obtain ⟨h1, h2⟩ := (pt_inj _ _ _ _).1 h
        exact ⟨h1, od_inj _ _ hk (by omega) h2⟩
    have on_j1 : ∀ e, v ∈ j1 e → x = a e ∧ k = 4 * L - 1 := by
      intro e h
      rcases Sym2.mem_iff.1 h with h | h
      · exact absurd ((pt_inj _ _ _ _).1 h).2 (od_sp _ _)
      · obtain ⟨h1, h2⟩ := (pt_inj _ _ _ _).1 h
        exact ⟨h1, od_inj _ _ hk (by omega) h2⟩
    have only : ∀ f0 ∈ Jn, v ∈ f0 → (∀ f ∈ Jn, v ∈ f → f = f0) →
        ∃ f0, {f ∈ Jn | v ∈ f} = {f0} := by
      intro f0 h1 h2 h3
      refine ⟨f0, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨h1, h2⟩, fun f hf => ?_⟩⟩
      exact h3 f (mem_filter.1 hf).1 (mem_filter.1 hf).2
    obtain ⟨y0, hy0⟩ := exists_partner hPQ hend
    have hxy : (∃ e ∈ 𝒬, x = a e) ∨ ∃ e ∈ 𝒬, x = b e := by
      have := hab s(x, y0)
      rcases Sym2.eq_iff.1 this with ⟨h, -⟩ | ⟨-, h⟩
      · exact Or.inl ⟨_, hy0, h.symm⟩
      · exact Or.inr ⟨_, hy0, h.symm⟩
    rcases hxy with ⟨e, he, hxe⟩ | ⟨e, he, hxe⟩
    · have same : ∀ e' ∈ 𝒬, x = a e' → e' = e := fun e' he' h =>
        a_inj e' he' e he (h.symm.trans hxe)
      have odd_st : ∀ e' ∈ 𝒬, ∀ k', x = w e' k' → e' = e ∧ k' % 2 = 1 := by
        intro e' he' k' h
        simp only [hw] at h
        split_ifs at h with hp
        · exact absurd (hxe.symm.trans h) (a_ne_b e he e' he')
        · exact ⟨same e' he' h, by omega⟩
      have wa : ∀ k', k' % 2 = 1 → x = w e k' := fun k' h => by
        simp only [hw]; rw [if_neg (by omega)]; exact hxe
      by_cases h0 : k = 0
      · refine only (j0 e) ((memJ _).2 ⟨e, he, Or.inr (Or.inl rfl)⟩)
          (by rw [hv, hxe, h0]; exact Sym2.mem_mk_right _ _) fun f hf hvf => ?_
        obtain ⟨e', he', (⟨k', hk', rfl⟩ | rfl | rfl)⟩ := (memJ f).1 hf
        · obtain ⟨h1, h2⟩ := on_st _ _ hvf (by omega)
          have := (odd_st e' he' k' h1).2
          omega
        · rw [same e' he' (on_j0 _ hvf).1]
        · have := (on_j1 _ hvf).2
          omega
      by_cases h1 : k = 4 * L - 1
      · refine only (j1 e) ((memJ _).2 ⟨e, he, Or.inr (Or.inr rfl)⟩)
          (by rw [hv, hxe, h1]; exact Sym2.mem_mk_right _ _) fun f hf hvf => ?_
        obtain ⟨e', he', (⟨k', hk', rfl⟩ | rfl | rfl)⟩ := (memJ f).1 hf
        · obtain ⟨h2, h3⟩ := on_st _ _ hvf (by omega)
          have := (odd_st e' he' k' h2).2
          omega
        · have := (on_j0 _ hvf).2
          omega
        · rw [same e' he' (on_j1 _ hvf).1]
      set k1 := if k % 2 = 0 then k - 1 else k with hk1
      have hk1p : k1 % 2 = 1 ∧ (k = k1 ∨ k = k1 + 1) ∧ k1 < 4 * L - 1 := by
        rw [hk1]; split_ifs <;> omega
      refine only (st e k1) ((memJ _).2 ⟨e, he, Or.inl ⟨k1, hk1p.2.2, rfl⟩⟩)
        (st_mem _ _ (wa _ hk1p.1) hk1p.2.1) fun f hf hvf => ?_
      obtain ⟨e', he', (⟨k', hk', rfl⟩ | rfl | rfl)⟩ := (memJ f).1 hf
      · obtain ⟨h2, h3⟩ := on_st _ _ hvf (by omega)
        obtain ⟨h4, h5⟩ := odd_st e' he' k' h2
        have : k' = k1 := by omega
        rw [h4, this]
      · exact absurd (on_j0 _ hvf).2 h0
      · exact absurd (on_j1 _ hvf).2 h1
    · have even_st : ∀ e' ∈ 𝒬, ∀ k', x = w e' k' → e' = e ∧ k' % 2 = 0 := by
        intro e' he' k' h
        simp only [hw] at h
        split_ifs at h with hp
        · exact ⟨b_inj e' he' e he (h.symm.trans hxe), hp⟩
        · exact absurd (h.symm.trans hxe) (a_ne_b e' he' e he)
      set k1 := if k % 2 = 0 then k else k - 1 with hk1
      have hk1p : k1 % 2 = 0 ∧ (k = k1 ∨ k = k1 + 1) ∧ k1 < 4 * L - 1 := by
        rw [hk1]; split_ifs <;> omega
      have wb : x = w e k1 := by
        simp only [hw]; rw [if_pos hk1p.1]; exact hxe
      refine only (st e k1) ((memJ _).2 ⟨e, he, Or.inl ⟨k1, hk1p.2.2, rfl⟩⟩)
        (st_mem _ _ wb hk1p.2.1) fun f hf hvf => ?_
      obtain ⟨e', he', (⟨k', hk', rfl⟩ | rfl | rfl)⟩ := (memJ f).1 hf
      · obtain ⟨h2, h3⟩ := on_st _ _ hvf (by omega)
        obtain ⟨h4, h5⟩ := even_st e' he' k' h2
        have : k' = k1 := by omega
        rw [h4, this]
      · exact absurd (hxe.symm.trans (on_j0 _ hvf).1).symm (a_ne_b e' he' e he)
      · exact absurd (hxe.symm.trans (on_j1 _ hvf).1).symm (a_ne_b e' he' e he)
  have h2T : IsTwoFactor (Q (D + (2 + q))) T := by
    refine ⟨edges, fun v => ?_⟩
    obtain ⟨x, c, rfl⟩ := exists_append (d := D) (b := 2 + q) v
    rcases cover c with ⟨i, rfl⟩ | ⟨k, hk, rfl⟩
    exacts [deg_sp x i, deg_od x k hk]
  -- connectedness
  have adjT : ∀ x x', s(x, x') ∈ T → (gE T).Reachable x x' := fun x x' h =>
    (gE_adj.2 ⟨h, ne_of_mem edges h⟩).reachable
  have inJ : ∀ f ∈ Jn, f ∈ T := fun f hf => mem_union_left _ (mem_union_right _ hf)
  have path : ∀ k, k < 4 * L → ∀ (hkc : k < copies q) u u', (gE (P ⟨k, hkc⟩)).Reachable u u' →
      (gE T).Reachable (pt u (od k)) (pt u' (od k)) := by
    intro k hk hkc u u' h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact .rfl
    | cons ha _ ih =>
      refine (adjT _ _ ?_).trans ih
      exact mem_union_right _ ((memP _).2 ⟨k, hk, hkc, _, (gE_adj.1 ha).1, rfl⟩)
  have chain : ∀ e ∈ 𝒬, ∀ k, k < 4 * L →
      (gE T).Reachable (pt (a e) (od 0)) (pt (a e) (od k)) ∧
      (gE T).Reachable (pt (a e) (od 0)) (pt (b e) (od k)) := by
    intro e he k
    have across : ∀ j (hj : j < 4 * L),
        (gE T).Reachable (pt (a e) (od j)) (pt (b e) (od j)) := fun j hj =>
      path j hj (hM ▸ hj) _ _ (end_of_pair (hP ⟨j, hM ▸ hj⟩) (hqa e he)).2.2.2
    induction k with
    | zero => exact fun h => ⟨.rfl, across 0 h⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have step : (gE T).Reachable (pt (w e k) (od k)) (pt (w e k) (od (k + 1))) :=
        adjT _ _ (inJ _ ((memJ _).2 ⟨e, he, Or.inl ⟨k, by omega, rfl⟩⟩))
      simp only [hw] at step
      split_ifs at step
      · have r := h2.trans step
        exact ⟨r.trans (across _ hk).symm, r⟩
      · have r := h1.trans step
        exact ⟨r, r.trans (across _ hk)⟩
  have joinT : ∀ e ∈ 𝒬, (gE T).Reachable (pt (a e) (sp 0)) (pt (a e) (od 0)) := fun e he =>
    adjT _ _ (inJ _ ((memJ _).2 ⟨e, he, Or.inr (Or.inl rfl)⟩))
  have special : ∀ z z', (gE C0).Reachable z z' → (gE T).Reachable (φ z) (φ z') := by
    intro z z' h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact .rfl
    | @cons z1 z2 z3 ha _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      have hmem : s(φ z1, φ z2) ∈ C' := mem_image.2 ⟨s(z1, z2), (gE_adj.1 ha).1, rfl⟩
      by_cases hr : s(φ z1, φ z2) ∈ R
      swap
      · exact adjT _ _ (mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hmem, hr⟩)))
      obtain ⟨e, he, heq⟩ := mem_image.1 hr
      have detour : (gE T).Reachable (pt (a e) (sp 0)) (pt (a e) (sp 1)) := by
        refine (joinT e he).trans ((chain e he (4 * L - 1) (by omega)).1.trans (adjT _ _ ?_).symm)
        exact inJ _ ((memJ _).2 ⟨e, he, Or.inr (Or.inr rfl)⟩)
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact detour
      · rw [← h1, ← h2]; exact detour.symm
  have x0 : Cube D := fun _ => false
  have main : ∀ v, (gE T).Reachable (pt x0 (sp 0)) v := by
    intro v
    obtain ⟨x, c, rfl⟩ := exists_append (d := D) (b := 2 + q) v
    have hs : ∀ (u : Cube D) (i : Fin 4), (gE T).Reachable (pt x0 (sp 0)) (pt u (sp i)) :=
      fun u i => special (x0, 0) (u, i) (hCc _ _)
    rcases cover c with ⟨i, rfl⟩ | ⟨k, hk, rfl⟩
    · exact hs x i
    have hkc : k < copies q := hM ▸ hk
    have hPQ := hP ⟨k, hkc⟩
    obtain ⟨c1, c2, -, hc1, -, hr, -, -⟩ := two_ends hPQ x
    obtain ⟨y1, hy1⟩ := exists_partner hPQ hc1
    have back : (gE T).Reachable (pt c1 (od k)) (pt x (od k)) := (path k hk hkc _ _ hr).symm
    have he := hy1
    have hcase : c1 = a s(c1, y1) ∨ c1 = b s(c1, y1) := by
      rcases Sym2.eq_iff.1 (hab s(c1, y1)) with ⟨h, -⟩ | ⟨-, h⟩
      exacts [Or.inl h.symm, Or.inr h.symm]
    have base : (gE T).Reachable (pt x0 (sp 0)) (pt (a s(c1, y1)) (od 0)) :=
      (hs _ 0).trans (joinT _ he)
    rcases hcase with h | h
    · exact base.trans (((chain _ he k hk).1.trans (by rw [← h])).trans back)
    · exact base.trans (((chain _ he k hk).2.trans (by rw [← h])).trans back)
  refine ⟨T, isTour_of_twoFactor h2T _ main, ?_⟩
  intro f hf
  exact Tsub hf

end Join
end HyperTours
