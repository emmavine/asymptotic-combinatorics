module

public import IndepPos.Pair.Detour

/-!
# Detours, second case

Every available vertex has an available neighbour, and the number of omitted vertices is a multiple of four. Two components
`{a, b}`, `{c, e}` are added at once: the eight new copies `a, ac, c, bc, b, be, e, ae` are grouped in four pairs.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- Sets met by the detour through the copies of `x` and of `{o, x}`; `p` is the neighbour of `o`, `q` the one of `x`. -/
lemma mem_unit {K K' : Finset V} {x q o p : V} (hK' : ∀ z, z ∈ K' ↔ z = x ∨ z = q ∨ z = o ∨ z = p ∨ z ∈ K)
    (hxq : H.Adj x q) (hop : H.Adj o p) (hxo : ¬ H.Adj x o) (hx : ∀ z ∈ K, ¬ H.Adj x z) (ho : ∀ z ∈ K, ¬ H.Adj o z)
    (hxK : x ∉ K) (hoK : o ∉ K) (hpK : p ∉ K) (hxo' : x ≠ o) (hxp : p ≠ x) (Y : Finset V) :
    (∃ Z ∈ sub H K, Y = symmDiff Z {x} ∨ Y = symmDiff (symmDiff Z {o}) {x}) ↔ Y ∈ sub H K' ∧ x ∈ Y ∧ p ∉ Y := by
  have hpo : p ≠ o := hop.ne'
  constructor
  · rintro ⟨Z, hZ, h⟩
    obtain ⟨h1, h2⟩ := mem_sub.1 hZ
    have hxZ : x ∉ Z := fun h => hxK (h1 h)
    have hoZ : o ∉ Z := fun h => hoK (h1 h)
    have hpZ : p ∉ Z := fun h => hpK (h1 h)
    have key : ∀ z, z ∈ Y → z = x ∨ (z = o ∧ o ∈ Y) ∨ z ∈ Z := by
      intro z hz
      rcases h with h | h
      · rw [h, mem_symmDiff_singleton hxZ, mem_insert] at hz; tauto
      · have h3 : x ∉ symmDiff Z {o} := by rw [mem_symmDiff_singleton hoZ, mem_insert]; tauto
        have h4 : Y = insert x (insert o Z) := by rw [h, mem_symmDiff_singleton h3, mem_symmDiff_singleton hoZ]
        have h5 : o ∈ Y := by rw [h4]; simp
        rw [h4, mem_insert, mem_insert] at hz; tauto
    have hxY : x ∈ Y := by
      rcases h with h | h
      · rw [h, mem_symmDiff_singleton hxZ]; exact mem_insert_self _ _
      · have h3 : x ∉ symmDiff Z {o} := by rw [mem_symmDiff_singleton hoZ, mem_insert]; tauto
        rw [h, mem_symmDiff_singleton h3]; exact mem_insert_self _ _
    refine ⟨mem_sub.2 ⟨fun z hz => ?_, fun u hu v hv hadj => ?_⟩, hxY, fun hc => ?_⟩
    · rw [hK']; rcases key z hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h.1))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (h1 h))))
    · rcases key u hu with a | ⟨a, -⟩ | a <;> rcases key v hv with b | ⟨b, -⟩ | b
      · rw [a, b] at hadj; exact H.irrefl hadj
      · rw [a, b] at hadj; exact hxo hadj
      · rw [a] at hadj; exact hx v (h1 b) hadj
      · rw [a, b] at hadj; exact hxo hadj.symm
      · rw [a, b] at hadj; exact H.irrefl hadj
      · rw [a] at hadj; exact ho v (h1 b) hadj
      · rw [b] at hadj; exact hx u (h1 a) hadj.symm
      · rw [b] at hadj; exact ho u (h1 a) hadj.symm
      · exact h2 u a v b hadj
    · rcases key p hc with h | h | h
      · exact hxp h
      · exact hpo h.1
      · exact hpZ h
  · rintro ⟨hY, hxY, hpY⟩
    obtain ⟨h1, h2⟩ := mem_sub.1 hY
    have hqY : q ∉ Y := fun hc => h2 x hxY q hc hxq
    have hZ : Y ∩ K ∈ sub H K := mem_sub.2 ⟨inter_subset_right, fun a ha b hb =>
      h2 a (mem_inter.1 ha).1 b (mem_inter.1 hb).1⟩
    have hxZ : x ∉ Y ∩ K := fun h => hxK (mem_inter.1 h).2
    have hoZ : o ∉ Y ∩ K := fun h => hoK (mem_inter.1 h).2
    have hcase : ∀ z ∈ Y, z = x ∨ z = o ∨ z ∈ K := by
      intro z hz
      rcases (hK' z).1 (h1 hz) with h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hz; exact absurd hz hqY
      · exact Or.inr (Or.inl h)
      · rw [h] at hz; exact absurd hz hpY
      · exact Or.inr (Or.inr h)
    refine ⟨Y ∩ K, hZ, ?_⟩
    by_cases hoY : o ∈ Y
    · right
      have h3 : x ∉ symmDiff (Y ∩ K) {o} := by rw [mem_symmDiff_singleton hoZ, mem_insert]; tauto
      rw [mem_symmDiff_singleton h3, mem_symmDiff_singleton hoZ]
      ext z
      rw [mem_insert, mem_insert, mem_inter]
      constructor
      · intro hz; have := hcase z hz; tauto
      · rintro (rfl | rfl | h)
        · exact hxY
        · exact hoY
        · exact h.1
    · left
      rw [mem_symmDiff_singleton hxZ]
      ext z
      rw [mem_insert, mem_inter]
      constructor
      · intro hz
        have := hcase z hz
        have h4 : z ≠ o := by rintro rfl; exact hoY hz
        tauto
      · rintro (rfl | h)
        · exact hxY
        · exact h.1

lemma quad_inj {a b c e : Prop} (k1 : ¬ (a ∧ b)) (k2 : ¬ (c ∧ e)) {i j : Fin 4}
    (hi : (i = 0 ∧ a ∧ ¬ e) ∨ (i = 1 ∧ c ∧ ¬ a) ∨ (i = 2 ∧ b ∧ ¬ c) ∨ (i = 3 ∧ e ∧ ¬ b))
    (hj : (j = 0 ∧ a ∧ ¬ e) ∨ (j = 1 ∧ c ∧ ¬ a) ∨ (j = 2 ∧ b ∧ ¬ c) ∨ (j = 3 ∧ e ∧ ¬ b)) : i = j := by
  rcases hi with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hj with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
    first
    | exact p1.trans q1.symm
    | (exfalso; clear p1 q1; tauto)

lemma quad_cover {a b c e : Prop} (k1 : ¬ (a ∧ b)) (k2 : ¬ (c ∧ e)) (k3 : a ∨ b ∨ c ∨ e) :
    (a ∧ ¬ e) ∨ (c ∧ ¬ a) ∨ (b ∧ ¬ c) ∨ (e ∧ ¬ b) := by tauto

set_option maxHeartbeats 1600000 in
lemma step_double {U K : Finset V} (hp : ∀ r ∈ U, (U.filter fun x => H.Adj r x).card ≤ 1) (hcl : Closed H U K)
    (hall : ∀ r ∈ U, ∃ r' ∈ U, H.Adj r r') {q : ℕ} (hcard : (U \ K).card = 4 * (q + 1)) {y y' : Fin 4 → Finset V}
    (hy : ∀ i, Us H K ∅ (y i) (y' i)) :
    ∃ K', K ⊆ K' ∧ Closed H U K' ∧ (U \ K').card = 4 * q ∧ ∃ M u u', StepOut H K K' ∅ y y' M u u' := by
  have hcp : ∀ a ∈ U, ∃ b ∈ U, H.Adj a b ∧ cp H U a = {a, b} := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hall a ha
    refine ⟨b, hb, hab, ?_⟩
    unfold cp
    congr 1
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hb, hab⟩, fun x hx => ?_⟩
    exact card_le_one.1 (hp a ha) x hx b (mem_filter.2 ⟨hb, hab⟩)
  -- first component
  obtain ⟨a, ha⟩ : (U \ K).Nonempty := card_pos.1 (by omega)
  obtain ⟨haU, haK⟩ := mem_sdiff.1 ha
  obtain ⟨b, hbU, hab, hcpa⟩ := hcp a haU
  have hcl1 := closed_union hp hcl haU
  have hd1 := cp_disj hcl haU haK
  have hn1 := cp_no_edge' hp hcl haU haK
  rw [hcpa] at hcl1 hd1 hn1
  set K1 := {a, b} ∪ K with hK1
  have hc1 : (U \ K1).card = 4 * q + 2 := by
    have e : U \ K1 = (U \ K) \ {a, b} := by rw [hK1, sdiff_sdiff_left, union_comm]
    have hsub : ({a, b} : Finset V) ⊆ U \ K := by
      intro x hx
      refine mem_sdiff.2 ⟨?_, disjoint_left.1 hd1 hx⟩
      rcases mem_insert.1 hx with h | h
      · rw [h]; exact haU
      · rw [mem_singleton.1 h]; exact hbU
    rw [e, card_sdiff_of_subset hsub, card_pair hab.ne]; omega
  -- second component
  obtain ⟨c, hc⟩ : (U \ K1).Nonempty := card_pos.1 (by omega)
  obtain ⟨hcU, hcK1⟩ := mem_sdiff.1 hc
  obtain ⟨e, heU, hce, hcpc⟩ := hcp c hcU
  have hcl2 := closed_union hp hcl1 hcU
  have hd2 := cp_disj hcl1 hcU hcK1
  have hn2 := cp_no_edge' hp hcl1 hcU hcK1
  rw [hcpc] at hcl2 hd2 hn2
  set K' := {c, e} ∪ K1 with hK'
  have hc2 : (U \ K').card = 4 * q := by
    have e' : U \ K' = (U \ K1) \ {c, e} := by rw [hK', sdiff_sdiff_left, union_comm]
    have hsub : ({c, e} : Finset V) ⊆ U \ K1 := by
      intro x hx
      refine mem_sdiff.2 ⟨?_, disjoint_left.1 hd2 hx⟩
      rcases mem_insert.1 hx with h | h
      · rw [h]; exact hcU
      · rw [mem_singleton.1 h]; exact heU
    rw [e', card_sdiff_of_subset hsub, card_pair hce.ne]; omega
  have hmemK' : ∀ z, z ∈ K' ↔ z = c ∨ z = e ∨ z = a ∨ z = b ∨ z ∈ K := by
    intro z; rw [hK', hK1]; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hmemK1 : ∀ z, z ∈ K1 ↔ z = a ∨ z = b ∨ z ∈ K := by
    intro z; rw [hK1]; simp only [mem_union, mem_insert, mem_singleton]; tauto
  -- basic facts
  have hbK : b ∉ K := disjoint_left.1 hd1 (by simp)
  have heK1 : e ∉ K1 := disjoint_left.1 hd2 (by simp)
  have hcK : c ∉ K := fun h => hcK1 ((hmemK1 c).2 (by tauto))
  have heK : e ∉ K := fun h => heK1 ((hmemK1 e).2 (by tauto))
  have hca : c ≠ a := fun h => hcK1 ((hmemK1 c).2 (by tauto))
  have hcb : c ≠ b := fun h => hcK1 ((hmemK1 c).2 (by tauto))
  have hea : e ≠ a := fun h => heK1 ((hmemK1 e).2 (by tauto))
  have heb : e ≠ b := fun h => heK1 ((hmemK1 e).2 (by tauto))
  have na : ∀ z ∈ K, ¬ H.Adj a z := hn1 a (by simp)
  have nb : ∀ z ∈ K, ¬ H.Adj b z := hn1 b (by simp)
  have nc : ∀ z ∈ K, ¬ H.Adj c z := fun z hz => hn2 c (by simp) z ((hmemK1 z).2 (by tauto))
  have ne : ∀ z ∈ K, ¬ H.Adj e z := fun z hz => hn2 e (by simp) z ((hmemK1 z).2 (by tauto))
  have nca : ¬ H.Adj c a := hn2 c (by simp) a ((hmemK1 a).2 (by tauto))
  have ncb : ¬ H.Adj c b := hn2 c (by simp) b ((hmemK1 b).2 (by tauto))
  have nea : ¬ H.Adj e a := hn2 e (by simp) a ((hmemK1 a).2 (by tauto))
  have neb : ¬ H.Adj e b := hn2 e (by simp) b ((hmemK1 b).2 (by tauto))
  have hpK : ∀ r ∈ K, (K.filter fun x => H.Adj r x).card ≤ 1 := fun r hr =>
    (card_le_card (filter_subset_filter _ hcl.1)).trans (hp r (hcl.1 hr))
  -- the four detours
  have hunit : ∀ (i : Fin 4) (x q o p : V), (∀ z, z ∈ K' ↔ z = x ∨ z = q ∨ z = o ∨ z = p ∨ z ∈ K) → H.Adj x q →
      H.Adj o p → ¬ H.Adj x o → (∀ z ∈ K, ¬ H.Adj x z) → (∀ z ∈ K, ¬ H.Adj o z) → x ∉ K → o ∉ K → p ∉ K → x ≠ o →
      p ≠ x → ∃ (M A B : List (Finset V)) (r : V) (u : Finset V), r ∈ K ∧ M = A ++ u :: tog r u :: B ∧ M.Nodup ∧
        (∀ Y, Y ∈ M ↔ Y ∈ sub H K' ∧ x ∈ Y ∧ p ∉ Y) ∧ (y i :: M).IsChain Step ∧
          ∀ z ∈ (y i :: M).getLast?, Step z (y' i) := by
    intro i x q o p k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
    obtain ⟨h1, h2, r, hr, -, h3⟩ := hy i
    rw [h3] at h2
    obtain ⟨M, A, B, u, m1, m2, m3, m4, m5⟩ := unit (a := x) hpK hr h1 h2 k7 (Or.inl rfl)
    have e0 : symmDiff (y i) ∅ = y i := symmDiff_bot _
    rw [e0] at m4 m5
    refine ⟨M, A, B, r, u, hr, m1, m2, fun Y => ?_, m4, by rw [h3]; exact m5⟩
    rw [m3]; exact mem_unit k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 Y
  obtain ⟨M0, A0, B0, r0, u0, a1, a2, a3, a4, a5, a6⟩ := hunit 0 a b c e (fun z => by rw [hmemK']; tauto) hab hce
    (fun h => nca h.symm) na nc haK hcK heK hca.symm hea
  obtain ⟨M1, A1, B1, r1, u1, b1, b2, b3, b4, b5, b6⟩ := hunit 1 c e b a (fun z => by rw [hmemK']; tauto) hce hab.symm
    ncb nc nb hcK hbK haK hcb hca.symm
  obtain ⟨M2, A2, B2, r2, u2, c1, c2, c3, c4, c5, c6⟩ := hunit 2 b a e c (fun z => by rw [hmemK']; tauto) hab.symm
    hce.symm (fun h => neb h.symm) nb ne hbK heK hcK heb.symm hcb
  obtain ⟨M3, A3, B3, r3, u3, d1, d2, d3, d4, d5, d6⟩ := hunit 3 e c a b (fun z => by rw [hmemK']; tauto) hce.symm hab
    nea ne na heK haK hbK hea heb.symm
  have hKK' : K ⊆ K' := fun z hz => (hmemK' z).2 (by tauto)
  have hdet : Det H K K' y y' ![M0, M1, M2, M3] := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun Y => ?_, fun i j hij Y hY hY' => ?_⟩
    · fin_cases i
      exacts [a3, b3, c3, d3]
    · fin_cases i
      exacts [a5, b5, c5, d5]
    · fin_cases i
      exacts [a6, b6, c6, d6]
    · have e1 : (∃ i, Y ∈ (![M0, M1, M2, M3] : Fin 4 → List (Finset V)) i) ↔ Y ∈ M0 ∨ Y ∈ M1 ∨ Y ∈ M2 ∨ Y ∈ M3 := by
        rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]; rfl
      rw [e1, a4, b4, c4, d4]
      constructor
      · have hK0 : ∀ z ∈ Y, z ∉ K → Y ∉ sub H K := fun z hz hzK hc => hzK ((mem_sub.1 hc).1 hz)
        rintro (h | h | h | h)
        · exact ⟨h.1, hK0 a h.2.1 haK⟩
        · exact ⟨h.1, hK0 c h.2.1 hcK⟩
        · exact ⟨h.1, hK0 b h.2.1 hbK⟩
        · exact ⟨h.1, hK0 e h.2.1 heK⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨h3, h4⟩ := mem_sub.1 h1
        have k1 : ¬ (a ∈ Y ∧ b ∈ Y) := fun h => h4 a h.1 b h.2 hab
        have k2 : ¬ (c ∈ Y ∧ e ∈ Y) := fun h => h4 c h.1 e h.2 hce
        have k3 : a ∈ Y ∨ b ∈ Y ∨ c ∈ Y ∨ e ∈ Y := by
          by_contra hcon
          push Not at hcon
          refine h2 (mem_sub.2 ⟨fun z hz => ?_, h4⟩)
          rcases (hmemK' z).1 (h3 hz) with h | h | h | h | h
          · rw [h] at hz; exact absurd hz hcon.2.2.1
          · rw [h] at hz; exact absurd hz hcon.2.2.2
          · rw [h] at hz; exact absurd hz hcon.1
          · rw [h] at hz; exact absurd hz hcon.2.1
          · exact h
        rcases quad_cover k1 k2 k3 with h | h | h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr (Or.inl ⟨h1, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h⟩))
    · have k : ∀ i, Y ∈ (![M0, M1, M2, M3] : Fin 4 → List (Finset V)) i → Y ∈ sub H K' := by
        intro i hi
        fin_cases i
        exacts [((a4 Y).1 hi).1, ((b4 Y).1 hi).1, ((c4 Y).1 hi).1, ((d4 Y).1 hi).1]
      obtain ⟨-, h4⟩ := mem_sub.1 (k i hY)
      have k1 : ¬ (a ∈ Y ∧ b ∈ Y) := fun h => h4 a h.1 b h.2 hab
      have k2 : ¬ (c ∈ Y ∧ e ∈ Y) := fun h => h4 c h.1 e h.2 hce
      have t0 := a4 Y; have t1 := b4 Y; have t2 := c4 Y; have t3 := d4 Y
      have s0 : ∀ i, Y ∈ (![M0, M1, M2, M3] : Fin 4 → List (Finset V)) i →
          (i = 0 ∧ a ∈ Y ∧ e ∉ Y) ∨ (i = 1 ∧ c ∈ Y ∧ a ∉ Y) ∨ (i = 2 ∧ b ∈ Y ∧ c ∉ Y) ∨ (i = 3 ∧ e ∈ Y ∧ b ∉ Y) := by
        intro i hi
        fin_cases i
        · exact Or.inl ⟨rfl, (t0.1 hi).2⟩
        · exact Or.inr (Or.inl ⟨rfl, (t1.1 hi).2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, (t2.1 hi).2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, (t3.1 hi).2⟩))
      exact hij (quad_inj k1 k2 (s0 i hY) (s0 j hY'))
  have hpos : ∀ i, ∃ A B, (![M0, M1, M2, M3] : Fin 4 → List (Finset V)) i =
      A ++ (![u0, u1, u2, u3] : Fin 4 → Finset V) i ::
        (![tog r0 u0, tog r1 u1, tog r2 u2, tog r3 u3] : Fin 4 → Finset V) i :: B := by
    intro i
    fin_cases i
    exacts [⟨A0, B0, a2⟩, ⟨A1, B1, b2⟩, ⟨A2, B2, c2⟩, ⟨A3, B3, d2⟩]
  refine ⟨K', hKK', hcl2, hc2, ![M0, M1, M2, M3], ![u0, u1, u2, u3], ![tog r0 u0, tog r1 u1, tog r2 u2, tog r3 u3],
    hdet, fun i => ?_, fun i => Or.inr (hpos i)⟩
  obtain ⟨A, B, hAB⟩ := hpos i
  have hm := fun Y hY => ((hdet.mem Y).1 ⟨i, hY⟩).1
  refine ⟨hm _ (by rw [hAB]; simp), hm _ (by rw [hAB]; simp), ?_⟩
  fin_cases i
  exacts [⟨r0, hKK' a1, notMem_empty _, rfl⟩, ⟨r1, hKK' b1, notMem_empty _, rfl⟩, ⟨r2, hKK' c1, notMem_empty _, rfl⟩,
    ⟨r3, hKK' d1, notMem_empty _, rfl⟩]

theorem detours_double {U : Finset V} (hp : ∀ r ∈ U, (U.filter fun x => H.Adj r x).card ≤ 1)
    (hall : ∀ r ∈ U, ∃ r' ∈ U, H.Adj r r') (q : ℕ) : ∀ K : Finset V, (U \ K).card = 4 * q → Closed H U K →
    ∀ y y' : Fin 4 → Finset V, (∀ i, Us H K ∅ (y i) (y' i)) → ∃ M, Det H K U y y' M := by
  induction q with
  | zero =>
    intro K hK hcl y y' hy
    have : K = U := subset_antisymm hcl.1 (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega)))
    subst this
    refine ⟨fun _ => [], fun i => List.nodup_nil, fun i => List.isChain_singleton _, fun i z hz => ?_, fun Y => ?_,
      fun i j _ Y hY => ?_⟩
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hz
      obtain ⟨-, -, r, -, -, h⟩ := hy i
      exact ⟨r, by rw [← hz, h]⟩
    · simp
    · simp at hY
  | succ q ih =>
    intro K hK hcl y y' hy
    obtain ⟨K', h1, h2, h3, M, u, u', h4⟩ := step_double hp hcl hall hK hy
    obtain ⟨M', h5⟩ := ih K' h3 h2 u u' h4.us
    exact combine h1 h2.1 h4 h5

end IndepPos
