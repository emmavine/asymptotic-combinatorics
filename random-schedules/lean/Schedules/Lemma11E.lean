module

public import Schedules.Lemma10
public import Schedules.Lemma11B

/-!
# Lemma 11 (b): the pairs of configurations
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N t : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]

/-- The two edges `{x y}` and `{τx τy}`. -/
def eY (τ : Perm (Fin N)) (p : Fin N × Fin N) : Finset (Fin N × Fin N) := {nrm p.1 p.2, nrm (τ p.1) (τ p.2)}

/-- Two edge pairs which have a common edge, and whose other edges meet. -/
def Meet (s s' : Finset (Fin N × Fin N)) : Prop := ∃ g ∈ s \ s', ∃ g' ∈ s' \ s, ¬Apart2 g g'

instance : DecidableRel (Meet (N := N)) := fun s s' => by unfold Meet; infer_instance

theorem vY_eq (τ : Perm (Fin N)) (p : Fin N × Fin N) :
    verts (nrm p.1 p.2) ∪ verts (nrm (τ p.1) (τ p.2)) = vY τ p := by
  rw [verts_nrm, verts_nrm]; rfl

set_option maxHeartbeats 1600000 in
/-- The bound of `E m m m m` according to the way the two pairs meet. -/
theorem abs_ex_pairpair_le {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hR : Reg G N t R)
    (R0 : 0 ≤ R) (RN : R ≤ N) {τ τ' : Perm (Fin N)} (u : Used G τ) (u' : Used G τ') {p p' : Fin N × Fin N}
    (a1 : G.Adj p.1 p.2) (a2 : G.Adj (τ p.1) (τ p.2)) (b1 : G.Adj p'.1 p'.2) (b2 : G.Adj (τ' p'.1) (τ' p'.2)) :
    |ex G (fun σ => me ((N : ℝ) - 1 - t) (nrm p.1 p.2) σ * me ((N : ℝ) - 1 - t) (nrm (τ p.1) (τ p.2)) σ *
        (me ((N : ℝ) - 1 - t) (nrm p'.1 p'.2) σ * me ((N : ℝ) - 1 - t) (nrm (τ' p'.1) (τ' p'.2)) σ))| ≤
      10 ^ 19 * (R + 1) / (N : ℝ) ^ 6 + (if 1 ≤ (vY τ p ∩ vY τ' p').card then 10 ^ 16 / (N : ℝ) ^ 5 else 0) +
      (if 2 ≤ (vY τ p ∩ vY τ' p').card then 10 ^ 13 / (N : ℝ) ^ 4 else 0) +
      (if (eY τ p ∩ eY τ' p').Nonempty then 10 ^ 16 / (N : ℝ) ^ 4 else 0) +
      (if (eY τ p ∩ eY τ' p').Nonempty ∧ Meet (eY τ p) (eY τ' p') then 10 ^ 13 / (N : ℝ) ^ 3 else 0) +
      (if eY τ p = eY τ' p' then 10 ^ 13 / (N : ℝ) ^ 2 else 0) := by
  have hN0 : (0 : ℝ) < N := by
    have := s.large
    exact_mod_cast (show 0 < N by omega)
  set j := (N : ℝ) - 1 - t with hj
  set a := nrm p.1 p.2 with ha
  set b := nrm (τ p.1) (τ p.2) with hb
  set c := nrm p'.1 p'.2 with hc
  set d := nrm (τ' p'.1) (τ' p'.2) with hd
  have ab : Apart2 a b := cY_apart u a1
  have cd : Apart2 c d := cY_apart u' b1
  have ne : ∀ x y : Fin N × Fin N, Apart2 x y → x ≠ y := by
    rintro x y q rfl
    exact q.1 rfl
  have nab := ne a b ab
  have ncd := ne c d cd
  have ma : a ∈ edges G := nrm_mem a1
  have mb : b ∈ edges G := nrm_mem a2
  have mc : c ∈ edges G := nrm_mem b1
  have md : d ∈ edges G := nrm_mem b2
  set L := [a, b, c, d] with hL
  have mem : ∀ e ∈ L, e ∈ edges G := by
    intro e he
    simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have prod : (fun σ => me j a σ * me j b σ * (me j c σ * me j d σ)) = fun σ => (L.map fun e => me j e σ).prod := by
    funext σ; simp [hL, mul_assoc]
  rw [prod]
  have lem := fun (I : Finset (Fin N × Fin N)) (hI : Isolated L.toFinset I) (hI1 : ∀ e ∈ I, L.count e = 1) =>
    abs_ex_list_le h s hev L mem (by simp [hL]) I hI hI1
  have triv := (lem ∅ ⟨empty_subset _, by simp⟩ (by simp)).1
  rw [← hj] at triv
  have E1 : eY τ p = {a, b} := rfl
  have E2 : eY τ' p' = {c, d} := rfl
  have LF : L.toFinset = eY τ p ∪ eY τ' p' := by
    rw [E1, E2]; ext z
    simp only [hL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, mem_union, mem_insert,
      mem_singleton]
    tauto
  have V : (vY τ p ∩ vY τ' p') = (verts a ∪ verts b) ∩ (verts c ∪ verts d) := by
    rw [ha, hb, hc, hd, vY_eq, vY_eq]
  have c1 : (eY τ p).card = 2 := card_pair nab
  have c2 : (eY τ' p').card = 2 := card_pair ncd
  have pos : ∀ (P : Prop) [Decidable P] (x : ℝ), 0 ≤ x → 0 ≤ (if P then x else 0) := fun P _ x hx => by
    split_ifs <;> [exact hx; exact le_rfl]
  have p0 : 0 ≤ 10 ^ 19 * (R + 1) / (N : ℝ) ^ 6 := div_nonneg (by positivity) (by positivity)
  have p1 := pos (1 ≤ (vY τ p ∩ vY τ' p').card) (10 ^ 16 / (N : ℝ) ^ 5) (by positivity)
  have p2 := pos (2 ≤ (vY τ p ∩ vY τ' p').card) (10 ^ 13 / (N : ℝ) ^ 4) (by positivity)
  have p3 := pos ((eY τ p ∩ eY τ' p').Nonempty) (10 ^ 16 / (N : ℝ) ^ 4) (by positivity)
  have p4 := pos ((eY τ p ∩ eY τ' p').Nonempty ∧ Meet (eY τ p) (eY τ' p')) (10 ^ 13 / (N : ℝ) ^ 3) (by positivity)
  have p5 := pos (eY τ p = eY τ' p') (10 ^ 13 / (N : ℝ) ^ 2) (by positivity)
  by_cases same : eY τ p = eY τ' p'
  · have card : L.toFinset.card = 2 := by rw [LF, ← same, union_self, c1]
    rw [card] at triv
    rw [if_pos same]
    linarith
  have inter := card_union_add_card_inter (eY τ p) (eY τ' p')
  rw [← LF, c1, c2] at inter
  have lt2 : (eY τ p ∩ eY τ' p').card < 2 := by
    by_contra q
    have e1 : eY τ p ∩ eY τ' p' = eY τ p := eq_of_subset_of_card_le inter_subset_left (by omega)
    have sub : eY τ p ⊆ eY τ' p' := e1 ▸ inter_subset_right
    exact same (eq_of_subset_of_card_le sub (by omega))
  by_cases com : (eY τ p ∩ eY τ' p').Nonempty
  · have k1 : (eY τ p ∩ eY τ' p').card = 1 := by
      have := com.card_pos; omega
    have card : L.toFinset.card = 3 := by omega
    rw [card] at triv
    by_cases meet : Meet (eY τ p) (eY τ' p')
    · rw [if_pos (And.intro com meet)]
      linarith
    rw [if_pos com]
    obtain ⟨w, hw⟩ := card_eq_one.1 k1
    have s1 : (eY τ p \ eY τ' p').card = 1 := by
      have := card_sdiff_add_card_inter (eY τ p) (eY τ' p'); omega
    obtain ⟨g, hg⟩ := card_eq_one.1 s1
    have gm : g ∈ eY τ p \ eY τ' p' := by rw [hg]; exact mem_singleton_self _
    obtain ⟨g1, g2⟩ := mem_sdiff.1 gm
    have wm : w ∈ eY τ p ∩ eY τ' p' := by rw [hw]; exact mem_singleton_self _
    obtain ⟨w1, w2⟩ := mem_inter.1 wm
    have gw : g ≠ w := fun q => g2 (q ▸ w2)
    have inn : ∀ x y : Fin N × Fin N, Apart2 x y → ∀ z z' : Fin N × Fin N, z ∈ ({x, y} : Finset _) →
        z' ∈ ({x, y} : Finset _) → z ≠ z' → Apart2 z z' := by
      intro x y q z z' hz hz' nz
      rw [mem_insert, mem_singleton] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
      exacts [absurd rfl nz, q, apart2_symm q, absurd rfl nz]
    have iso : Isolated L.toFinset {g} := by
      refine ⟨by rw [singleton_subset_iff, LF]; exact mem_union_left _ g1, fun i hi e he ne' => ?_⟩
      rw [mem_singleton] at hi
      subst hi
      rw [LF, mem_union] at he
      rcases he with he | he
      · exact inn a b ab i e g1 he ne'.symm
      by_cases e1 : e ∈ eY τ p
      · exact inn a b ab i e g1 e1 ne'.symm
      by_contra q
      exact meet ⟨i, gm, e, mem_sdiff.2 ⟨he, e1⟩, q⟩
    have cnt : L.count g = 1 := by
      have gab : g = a ∨ g = b := by rw [E1, mem_insert, mem_singleton] at g1; exact g1
      have gcd : g ≠ c ∧ g ≠ d := by
        rw [E2, mem_insert, mem_singleton, not_or] at g2; exact g2
      rcases gab with q | q
      · rw [q] at gcd ⊢
        simp [hL, List.count_cons, nab.symm, gcd.1.symm, gcd.2.symm]
      · rw [q] at gcd ⊢
        simp [hL, List.count_cons, nab, gcd.1.symm, gcd.2.symm]
    have r := (lem {g} iso (fun e he => by rw [mem_singleton] at he; rw [he]; exact cnt)).2.1 (singleton_nonempty _)
    rw [← hj, card] at r
    norm_num only at r ⊢
    linarith
  -- four distinct edges
  have k0 : (eY τ p ∩ eY τ' p').card = 0 := card_eq_zero.2 (not_nonempty_iff_eq_empty.1 com)
  have card : L.toFinset.card = 4 := by omega
  have dis : Disjoint (eY τ p) (eY τ' p') := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 com)
  have nd : L.Nodup := by
    have : L.toFinset.card = L.length := by rw [card]; rfl
    exact Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 this)
  have cnt : ∀ e ∈ L, L.count e = 1 := fun e he => List.count_eq_one_of_mem nd he
  rw [card] at triv
  set k := (vY τ p ∩ vY τ' p').card with hk
  rcases Nat.lt_or_ge k 2 with k2 | k2
  swap
  · rw [if_pos k2]
    linarith
  rcases Nat.eq_zero_or_pos k with z | k1
  · have disv : Disjoint (verts a ∪ verts b) (verts c ∪ verts d) := by
      rw [disjoint_iff_inter_eq_empty, ← V]; exact card_eq_zero.1 z
    simp only [disjoint_union_left, disjoint_union_right, ← apart2_iff] at disv
    have iso : Isolated L.toFinset L.toFinset := by
      refine ⟨Subset.rfl, fun x hx y hy ne' => ?_⟩
      simp only [hL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      obtain ⟨⟨ac, bc⟩, ad, bd⟩ := disv
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl ne'
        | assumption
        | exact apart2_symm (by assumption)
    have r := (lem _ iso (fun e he => cnt e (List.mem_toFinset.1 he))).2.2 (by omega) R hR R0 RN
    rw [← hj, card] at r
    norm_num only at r ⊢
    linarith
  · obtain ⟨z, hz⟩ := card_eq_one.1 (show k = 1 by omega)
    rw [if_pos (show 1 ≤ k by omega)]
    have out : ∀ x ∈ verts a ∪ verts b, x ≠ z → x ∉ verts c ∪ verts d := by
      intro x hx xz q
      have : x ∈ vY τ p ∩ vY τ' p' := by rw [V]; exact mem_inter.2 ⟨hx, q⟩
      rw [hz, mem_singleton] at this
      exact xz this
    have key : ∀ x y : Fin N × Fin N, x ∈ [a, b] → y ∈ [a, b] → x ≠ y → z ∉ verts x →
        |ex G (fun σ => (L.map fun e => me j e σ).prod)| ≤ 10 ^ 16 / (N : ℝ) ^ 5 := by
      intro x y hx hy xy zx
      have xin : verts x ⊆ verts a ∪ verts b := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> [exact subset_union_left; exact subset_union_right]
      have far : Disjoint (verts x) (verts c ∪ verts d) :=
        disjoint_left.2 fun w hw => out w (xin hw) (fun q => zx (q ▸ hw))
      rw [disjoint_union_right] at far
      have xL : x ∈ L := by
        simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        tauto
      have iso : Isolated L.toFinset {x} := by
        refine ⟨singleton_subset_iff.2 (List.mem_toFinset.2 xL), fun i hi e he ne' => ?_⟩
        rw [mem_singleton] at hi
        subst hi
        simp only [hL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
        have other : e = a ∨ e = b → Apart2 i e := by
          intro q
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
          rcases hx with rfl | rfl <;> rcases q with rfl | rfl
          exacts [absurd rfl ne', ab, apart2_symm ab, absurd rfl ne']
        rcases he with q | q | q | q
        · exact other (Or.inl q)
        · exact other (Or.inr q)
        · rw [q]; exact apart2_iff.2 far.1
        · rw [q]; exact apart2_iff.2 far.2
      have r := (lem {x} iso (fun e he => by rw [mem_singleton] at he; rw [he]; exact cnt x xL)).2.1
        (singleton_nonempty _)
      rw [← hj, card] at r
      norm_num only at r ⊢
      exact r
    have : |ex G (fun σ => (L.map fun e => me j e σ).prod)| ≤ 10 ^ 16 / (N : ℝ) ^ 5 := by
      by_cases za : z ∈ verts a
      · exact key b a (by simp) (by simp) nab.symm (disjoint_left.1 (apart2_iff.1 ab) za)
      · exact key a b (by simp) (by simp) nab za
    linarith

/-! ## Counting -/

/-- Pairs `p` whose two edges have at least two vertices in `S`. -/
theorem card_share2 {τ : Perm (Fin N)} (u : Used G τ) {S : Finset (Fin N)} :
    (univ.filter fun p : Fin N × Fin N => 2 ≤ (vY τ p ∩ S).card) ⊆
      S ×ˢ S ∪ (S.filter fun x => τ x ∈ S) ×ˢ univ ∪ univ ×ˢ (S.filter fun x => τ x ∈ S) ∪
        S ×ˢ S.image τ ∪ S.image τ ×ˢ S ∪ S.image τ ×ˢ S.image τ := by
  intro p hp
  have h2 := (mem_filter.1 hp).2
  obtain ⟨z, hz, w, hw, zw⟩ := one_lt_card.1 (show 1 < (vY τ p ∩ S).card by omega)
  obtain ⟨z1, z2⟩ := mem_inter.1 hz
  obtain ⟨w1, w2⟩ := mem_inter.1 hw
  have img : ∀ x : Fin N, τ x ∈ S → x ∈ S.image τ := fun x q => mem_image.2 ⟨τ x, q, u.inv x⟩
  have both : ∀ x : Fin N, (z = x ∨ z = τ x) → (w = x ∨ w = τ x) → x ∈ S.filter fun x => τ x ∈ S := by
    intro x a b
    rcases a with a | a <;> rcases b with b | b
    · exact absurd (a.trans b.symm) zw
    · exact mem_filter.2 ⟨a ▸ z2, b ▸ w2⟩
    · exact mem_filter.2 ⟨b ▸ w2, a ▸ z2⟩
    · exact absurd (a.trans b.symm) zw
  have one : ∀ c : Fin N, c ∈ S → ∀ x : Fin N, (c = x ∨ c = τ x) → x ∈ S ∨ x ∈ S.image τ := by
    intro c cs x q
    rcases q with q | q
    · exact Or.inl (q ▸ cs)
    · exact Or.inr (img x (q ▸ cs))
  have mem : ∀ c : Fin N, c ∈ vY τ p → (c = p.1 ∨ c = τ p.1) ∨ (c = p.2 ∨ c = τ p.2) := by
    intro c hc
    simp only [vY, mem_union, mem_insert, mem_singleton] at hc
    tauto
  have cross : (p.1 ∈ S ∨ p.1 ∈ S.image τ) → (p.2 ∈ S ∨ p.2 ∈ S.image τ) →
      p ∈ S ×ˢ S ∪ (S.filter fun x => τ x ∈ S) ×ˢ univ ∪ univ ×ˢ (S.filter fun x => τ x ∈ S) ∪
        S ×ˢ S.image τ ∪ S.image τ ×ˢ S ∪ S.image τ ×ˢ S.image τ := by
    intro a b
    simp only [mem_union, mem_product]
    rcases a with a | a <;> rcases b with b | b
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨a, b⟩))))
    · exact Or.inl (Or.inl (Or.inr ⟨a, b⟩))
    · exact Or.inl (Or.inr ⟨a, b⟩)
    · exact Or.inr ⟨a, b⟩
  have left : p.1 ∈ S.filter (fun x => τ x ∈ S) → p ∈ S ×ˢ S ∪ (S.filter fun x => τ x ∈ S) ×ˢ univ ∪
      univ ×ˢ (S.filter fun x => τ x ∈ S) ∪ S ×ˢ S.image τ ∪ S.image τ ×ˢ S ∪ S.image τ ×ˢ S.image τ := by
    intro a
    simp only [mem_union, mem_product]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, mem_univ _⟩))))
  have right : p.2 ∈ S.filter (fun x => τ x ∈ S) → p ∈ S ×ˢ S ∪ (S.filter fun x => τ x ∈ S) ×ˢ univ ∪
      univ ×ˢ (S.filter fun x => τ x ∈ S) ∪ S ×ˢ S.image τ ∪ S.image τ ×ˢ S ∪ S.image τ ×ˢ S.image τ := by
    intro a
    simp only [mem_union, mem_product]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨mem_univ _, a⟩)))
  rcases mem z z1 with a | a <;> rcases mem w w1 with b | b
  · exact left (both _ a b)
  · exact cross (one z z2 _ a) (one w w2 _ b)
  · exact cross (one w w2 _ b) (one z z2 _ a)
  · exact right (both _ a b)

/-- Pairs `p` one of whose edges is `g`. -/
theorem card_has_edge {τ : Perm (Fin N)} (u : Used G τ) (g : Fin N × Fin N) :
    (univ.filter fun p : Fin N × Fin N => g ∈ eY τ p).card ≤ 4 := by
  have sub : (univ.filter fun p : Fin N × Fin N => g ∈ eY τ p) ⊆
      {(g.1, g.2), (g.2, g.1), (τ g.1, τ g.2), (τ g.2, τ g.1)} := by
    intro p hp
    have q := (mem_filter.1 hp).2
    have pick : ∀ a b : Fin N, g = nrm a b → (a = g.1 ∧ b = g.2) ∨ (a = g.2 ∧ b = g.1) := by
      intro a b w
      unfold nrm at w
      split_ifs at w
      · exact Or.inl ⟨(congrArg Prod.fst w).symm, (congrArg Prod.snd w).symm⟩
      · exact Or.inr ⟨(congrArg Prod.snd w).symm, (congrArg Prod.fst w).symm⟩
    simp only [eY, mem_insert, mem_singleton] at q ⊢
    rcases q with q | q
    · rcases pick _ _ q with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl (Prod.ext a b)
      · exact Or.inr (Or.inl (Prod.ext a b))
    · rcases pick _ _ q with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (by rw [← a, u.inv]) (by rw [← b, u.inv]))))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext (by rw [← a, u.inv]) (by rw [← b, u.inv]))))
  exact (card_le_card sub).trans card_le_four

end Schedules
