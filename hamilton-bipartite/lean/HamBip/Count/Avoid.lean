module

public import HamBip.Count.Switch
public import HamBip.Zero.HamCount
public import HamBip.Glue

/-!
# `AvoidH` and `ContainDense`, lemmas 3.2 and 3.3 (a)
-/

@[expose] public section

namespace HamBip.Count

open Finset Equiv SimpleGraph Real Filter
open HamiltonDecompositions (hams hams_sub Idx exists_idx toggle_connected square_comm IsHamiltonCycle isHamiltonCycle_iff)
open OneFactorizations.Inclusion (square)
open LatinSeq (Bip regs)
open LatinSeq.ZeroFree (lft rgt lft_ne_rgt lft_inj rgt_inj)
open HamBip.Zero (side)
open scoped Classical

noncomputable section

variable {n l : ℕ} {L S : Finset (Fin n × Fin n)} {F : SimpleGraph (Fin (n + n))} {c0 s0 : Fin n}

theorem card_K2 (hF : F ∈ hams (n + n)) (h2 : Two F) :
    ((Gd L S c0 s0).filter fun p => K2 F c0 s0 p).card ≤ 2 := by
  rw [← nbr_l hF h2 c0]
  refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp q hq e => ?_
  · exact mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 (mem_coe.1 hp)).2.1.1⟩)
  -- the column is determined by the symbol
  obtain ⟨gp, ⟨a1, a2, a3, a4⟩, okp⟩ := Finset.mem_filter.1 (mem_coe.1 hp)
  obtain ⟨gq, ⟨b1, b2, b3, b4⟩, okq⟩ := Finset.mem_filter.1 (mem_coe.1 hq)
  obtain ⟨-, pc, ps, -⟩ := Finset.mem_filter.1 gp
  obtain ⟨-, qc, qs, -⟩ := Finset.mem_filter.1 gq
  obtain ⟨f, I⟩ := exists_idx hF a1
  have key : ∀ r : Fin n × Fin n, r.2 = p.2 → r.1 ≠ c0 → r.2 ≠ s0 → F.Adj (lft r.1) (rgt s0) →
      ¬F.Adj (lft r.1) (rgt r.2) → Ok F c0 s0 r → f (lft r.1) = f (rgt s0) + 1 := by
    intro r er r1 r2 ay na ok
    unfold Ok sq at ok
    rw [square_comm] at ok
    rw [er] at ok na r2
    refine (toggle_connected I (u := rgt s0) (v := lft r.1) ay.symm a3 (fun h => na h.symm) (lft_ne_rgt _ _)
      (fun h => r1 (lft_inj h).symm) (fun h => r2 (rgt_inj h)) (lft_ne_rgt _ _).symm).1 ok
  have x1 := key p rfl pc ps a2 a4 okp
  have x2 := key q e.symm qc qs b2 b4 okq
  exact Prod.ext (lft_inj (I.inj _ _ (x1.trans x2.symm))) e

theorem card_K1 (hL : Deg L l) (hF : F ∈ X L S) (h0 : F.Adj (lft c0) (rgt s0)) :
    n ≤ ((Gd L S c0 s0).filter fun p => K1 F c0 s0 p).card + (2 * l + 4 + S.card) := by
  obtain ⟨⟨ham, two⟩, av, co⟩ := mem_X.1 hF
  obtain ⟨f, I⟩ := exists_idx ham h0
  obtain ⟨par_s, par_c⟩ := parity I two rfl
  -- the column after a symbol
  have nxt : ∀ s : Fin n, ∃ c : Fin n, f (lft c) = f (rgt s) + 1 := by
    intro s
    have lt := I.lt (rgt s)
    have ev := par_s s
    obtain ⟨z, hz⟩ := I.surj (i := f (rgt s) + 1) (by omega)
    rcases side z with ⟨c, rfl⟩ | ⟨s', rfl⟩
    · exact ⟨c, hz⟩
    · have := par_s s'
      omega
  choose nx hnx using nxt
  have inj : Function.Injective nx := by
    intro a b e
    have h1 := hnx a
    have h2 := hnx b
    rw [← e] at h2
    exact rgt_inj (I.inj _ _ (by omega))
  have adj : ∀ s, F.Adj (lft (nx s)) (rgt s) := fun s => ((I.adj (rgt s) (lft (nx s))).2 (.inl (hnx s))).symm
  set B1 := univ.filter fun s => F.Adj (lft c0) (rgt s) with hB1
  set B2 := (L.filter fun e => e.1 = c0).image Prod.snd with hB2
  set B3 := univ.filter fun s => (nx s, s) ∈ S with hB3
  set B4 := univ.filter fun s => F.Adj (lft (nx s)) (rgt s0) with hB4
  set B5 := univ.filter fun s => (nx s, s0) ∈ L with hB5
  have good : ∀ s ∈ (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5)ᶜ, (nx s, s) ∈ (Gd L S c0 s0).filter fun p => K1 F c0 s0 p := by
    intro s hs
    rw [mem_compl] at hs
    simp only [mem_union, not_or] at hs
    obtain ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩ := hs
    have n1 : ¬F.Adj (lft c0) (rgt s) := fun h => s1 (Finset.mem_filter.2 ⟨mem_univ _, h⟩)
    have n4 : ¬F.Adj (lft (nx s)) (rgt s0) := fun h => s4 (Finset.mem_filter.2 ⟨mem_univ _, h⟩)
    have c1 : nx s ≠ c0 := fun h => n1 (h ▸ adj s)
    have c2 : s ≠ s0 := fun h => n1 (h ▸ h0)
    have p1 : (nx s, s) ∉ L ∪ S := by
      rw [mem_union, not_or]
      exact ⟨fun h => av _ h (adj s), fun h => s3 (Finset.mem_filter.2 ⟨mem_univ _, h⟩)⟩
    have p2 : (c0, s) ∉ L ∪ S := by
      rw [mem_union, not_or]
      refine ⟨fun h => s2 (mem_image.2 ⟨(c0, s), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩), fun h => n1 (co _ h)⟩
    have p3 : (nx s, s0) ∉ L ∪ S := by
      rw [mem_union, not_or]
      exact ⟨fun h => s5 (Finset.mem_filter.2 ⟨mem_univ _, h⟩), fun h => n4 (co _ h)⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, c1, c2, p1, p2, p3⟩, ⟨h0, adj s, n1, n4⟩, ?_⟩
    exact (toggle_connected I (u := rgt s) (v := lft (nx s)) (adj s).symm n1 (fun h => n4 h.symm)
      (lft_ne_rgt _ _) (fun h => c1 (lft_inj h).symm) (fun h => c2 (rgt_inj h).symm) (lft_ne_rgt _ _).symm).2 (hnx s)
  have le : (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5)ᶜ.card ≤ ((Gd L S c0 s0).filter fun p => K1 F c0 s0 p).card :=
    card_le_card_of_injOn (fun s => (nx s, s)) (fun s hs => mem_coe.2 (good s (mem_coe.1 hs)))
      fun a _ b _ e => (Prod.mk.inj e).2
  have b1 : B1.card = 2 := nbr_l ham two c0
  have b2 : B2.card ≤ l := card_image_le.trans (hL.1 c0)
  have b3 : B3.card ≤ S.card := card_le_card_of_injOn (fun s => (nx s, s))
    (fun s hs => mem_coe.2 (Finset.mem_filter.1 (mem_coe.1 hs)).2) fun a _ b _ e => (Prod.mk.inj e).2
  have b4 : B4.card ≤ 2 := by
    rw [← nbr_r ham two s0]
    exact card_le_card_of_injOn nx (fun s hs => mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,
      (Finset.mem_filter.1 (mem_coe.1 hs)).2⟩)) fun a _ b _ e => inj e
  have b5 : B5.card ≤ l := by
    refine le_trans ?_ (hL.2 s0)
    exact card_le_card_of_injOn (fun s => (nx s, s0))
      (fun s hs => mem_coe.2 (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (mem_coe.1 hs)).2, rfl⟩))
      fun a _ b _ e => inj (Prod.mk.inj e).1
  have u := (card_union_le (B1 ∪ B2 ∪ B3 ∪ B4) B5).trans (Nat.add_le_add_right
    ((card_union_le (B1 ∪ B2 ∪ B3) B4).trans (Nat.add_le_add_right
      ((card_union_le (B1 ∪ B2) B3).trans (Nat.add_le_add_right (card_union_le B1 B2) _)) _)) _)
  have c := card_add_card_compl (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5)
  rw [Fintype.card_fin] at c
  omega

/-- An edge added to `S` costs a factor `2 / (n - O(l))`. -/
theorem edge_upper (hL : Deg L l) (e : Fin n × Fin n) (he : e ∉ S) :
    (X L (insert e S)).card * (n - (2 * l + 4 + S.card)) ≤ 2 * (X L S).card := by
  obtain ⟨c0, s0⟩ := e
  by_cases hl : (c0, s0) ∈ L
  · have : X L (insert (c0, s0) S) = ∅ := by
      refine eq_empty_of_forall_notMem fun F hF => ?_
      obtain ⟨-, av, co⟩ := mem_X.1 hF
      exact av _ hl (co _ (mem_insert_self _ _))
    rw [this, card_empty, zero_mul]; exact Nat.zero_le _
  have h0 : (c0, s0) ∉ L ∪ S := by rw [mem_union]; tauto
  have up : ∑ F ∈ X L S, ((Gd L S c0 s0).filter fun p => K2 F c0 s0 p).card ≤ 2 * (X L S).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun F hF => card_K2 (mem_X.1 hF).1.1 (mem_X.1 hF).1.2
  have low : (X L (insert (c0, s0) S)).card * (n - (2 * l + 4 + S.card)) ≤
      ∑ F ∈ X L S, ((Gd L S c0 s0).filter fun p => K1 F c0 s0 p).card := by
    rw [X_insert, ← smul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun F hF => ?_) (sum_le_sum_of_subset (filter_subset _ _))
    obtain ⟨hF, h⟩ := Finset.mem_filter.1 hF
    have := card_K1 (c0 := c0) (s0 := s0) hL hF h
    omega
  exact low.trans ((double_count h0).le.trans up)

/-! ## The dense case -/

/-- The edges which are not in `G`. -/
def co (G : Bip n) : Finset (Fin n × Fin n) := univ.filter fun e => ¬G e.1 e.2

theorem deg_co {G : Bip n} {j : ℕ} (hG : G ∈ regs n j) : Deg (co G) (n - j) := by
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hG
  constructor
  · intro c
    have e : ((co G).filter fun e => e.1 = c).card = (univ.filter fun s => ¬G c s).card := by
      refine card_bij (fun e _ => e.2) (fun e he => ?_) (fun a ha b hb q => ?_) fun s hs => ?_
      · obtain ⟨h, rfl⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 h).2⟩
      · exact Prod.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm) q
      · exact ⟨(c, s), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hs).2⟩, rfl⟩, rfl⟩
    have t := card_filter_add_card_filter_not (s := univ) fun s => G c s
    rw [card_univ, Fintype.card_fin, h1 c] at t
    omega
  · intro s
    have e : ((co G).filter fun e => e.2 = s).card = (univ.filter fun c => ¬G c s).card := by
      refine card_bij (fun e _ => e.1) (fun e he => ?_) (fun a ha b hb q => ?_) fun c hc => ?_
      · obtain ⟨h, rfl⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 h).2⟩
      · exact Prod.ext q ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
      · exact ⟨(c, s), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hc).2⟩, rfl⟩, rfl⟩
    have t := card_filter_add_card_filter_not (s := univ) fun c => G c s
    rw [card_univ, Fintype.card_fin, h2 s] at t
    omega

/-! ## Pairs and cycles -/

/-- The cycle of a pair, on `n + n` vertices. -/
def cy (p : Pr n) : SimpleGraph (Fin (n + n)) := (gr p.1 p.2).comap (phi n).symm

theorem cy_adj {p : Pr n} {c s : Fin n} : (cy p).Adj (lft c) (rgt s) ↔ edg p c s := by
  unfold cy
  rw [comap_adj, ← phi_l, ← phi_r, symm_apply_apply, symm_apply_apply, gr_lr]
  rfl

theorem ham_iso {V W : Type*} {C : SimpleGraph V} {D : SimpleGraph W} (i : C ≃g D) (h : IsHamiltonCycle C) :
    IsHamiltonCycle D := by
  refine ⟨i.connected_iff.1 h.1, fun w => ?_⟩
  have e := Nat.card_congr (i.mapNeighborSet (i.symm w))
  rw [i.apply_symm_apply, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at e
  rw [← e]
  exact h.2 _

theorem card_fibre (n2 : 2 ≤ n) (hF : F ∈ hams (n + n)) (two : Two F) :
    ((hp n).filter fun p => cy p = F).card = 2 := by
  set C : KG n := F.comap (phi n) with hC
  have iC : IsHamiltonCycle C := ham_iso (Iso.comap (phi n) F).symm (isHamiltonCycle_iff.2 hF)
  have iK : C ≤ completeBipartiteGraph (Fin n) (Fin n) := by
    intro a b h
    have h' : F.Adj (phi n a) (phi n b) := h
    obtain ⟨c, s, ⟨x, y⟩ | ⟨x, y⟩⟩ := two _ _ h'
    · rw [← phi_l] at x
      rw [← phi_r] at y
      rw [(phi n).injective x, (phi n).injective y]
      simp
    · rw [← phi_r] at x
      rw [← phi_l] at y
      rw [(phi n).injective x, (phi n).injective y]
      simp
  have eq : ∀ p : Pr n, cy p = F ↔ gr p.1 p.2 = C := by
    intro p
    constructor
    · intro h
      ext a b
      rw [hC, comap_adj, ← h]
      unfold cy
      rw [comap_adj, symm_apply_apply, symm_apply_apply]
    · intro h
      ext u v
      unfold cy
      rw [comap_adj, h, hC, comap_adj, apply_symm_apply, apply_symm_apply]
  rw [← card_pairs n2 iC iK]
  refine congrArg card ?_
  ext p
  rw [Finset.mem_filter, Finset.mem_filter, hp, Finset.mem_filter, eq]
  simp

theorem cy_mem (n2 : 2 ≤ n) {p : Pr n} (h : IsHam p.1 p.2) : cy p ∈ hams (n + n) ∧ Two (cy p) := by
  refine ⟨isHamiltonCycle_iff.1 (ham_iso (Iso.comap (phi n).symm (gr p.1 p.2)).symm (hamCycle_gr n2 h)), ?_⟩
  intro u v huv
  have key : ∀ a b : Fin n ⊕ Fin n, (gr p.1 p.2).Adj a b → ∃ c s, (phi n a = lft c ∧ phi n b = rgt s) ∨
      (phi n a = rgt s ∧ phi n b = lft c) := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact absurd h gr_ll
    · exact ⟨a, b, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨b, a, .inr ⟨rfl, rfl⟩⟩
    · exact absurd h gr_rr
  have := key _ _ huv
  rwa [apply_symm_apply, apply_symm_apply] at this

/-- The pairs of `G` which contain `S` are twice the cycles. -/
theorem pairs_cycles (n2 : 2 ≤ n) (G : Bip n) (S : Finset (Fin n × Fin n)) :
    ((hpIn G).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card = 2 * (X (co G) S).card := by
  set A := (hpIn G).filter fun p => ∀ e ∈ S, edg p e.1 e.2 with hA
  have mA : ∀ p, p ∈ A ↔ IsHam p.1 p.2 ∧ (∀ c s, edg p c s → G c s) ∧ ∀ e ∈ S, edg p e.1 e.2 := by
    intro p
    rw [hA, Finset.mem_filter, mem_hpIn, and_assoc]
  have maps : ∀ p ∈ A, cy p ∈ X (co G) S := by
    intro p hp'
    obtain ⟨h, g, s⟩ := (mA p).1 hp'
    refine mem_X.2 ⟨cy_mem n2 h, fun e he q => ?_, fun e he => cy_adj.2 (s e he)⟩
    exact (Finset.mem_filter.1 he).2 (g _ _ (cy_adj.1 q))
  rw [card_eq_sum_card_fiberwise maps, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨⟨ham, two⟩, av, con⟩ := mem_X.1 hF
  rw [← card_fibre n2 ham two]
  refine congrArg card ?_
  ext p
  rw [Finset.mem_filter, mA, Finset.mem_filter, hp, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h, -, -⟩, e⟩
    exact ⟨⟨mem_univ _, h⟩, e⟩
  · rintro ⟨⟨-, h⟩, e⟩
    refine ⟨⟨h, fun c s q => ?_, fun x hx => cy_adj.1 (e ▸ con x hx)⟩, e⟩
    by_contra no
    exact av (c, s) (Finset.mem_filter.2 ⟨mem_univ _, no⟩) (e ▸ cy_adj.2 q)

theorem HP_cycles (n2 : 2 ≤ n) (G : Bip n) : HP G = 2 * (X (co G) ∅).card := by
  have h := pairs_cycles n2 G ∅
  rwa [filter_true_of_mem fun p _ e he => absurd he (notMem_empty e)] at h

theorem containDense : ContainDense := by
  intro E
  refine ⟨8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * (E + 4)), eventually_ge_atTop 2] with n n4 n2 D D3 Dn G hG S hS
  have nR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL := deg_co hG
  set l := n - D with hl
  have l4 : 4 * l ≤ n := by omega
  have main : ∀ T : Finset (Fin n × Fin n), T.card ≤ E →
      ((X (co G) T).card : ℝ) ≤ (8 / n) ^ T.card * (X (co G) ∅).card := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; rw [card_empty, pow_zero, one_mul]
    | insert e T he ih =>
      intro h
      rw [card_insert_of_notMem he] at h ⊢
      have u := edge_upper hL e he
      have q : n ≤ 4 * (n - (2 * l + 4 + T.card)) := by omega
      have u4 : (X (co G) (insert e T)).card * n ≤ 8 * (X (co G) T).card := by
        refine le_trans (Nat.mul_le_mul_left _ q) ?_
        rw [mul_left_comm]
        omega
      have u' : ((X (co G) (insert e T)).card : ℝ) ≤ 8 / n * (X (co G) T).card := by
        rw [div_mul_eq_mul_div, le_div_iff₀ nR]
        exact_mod_cast u4
      refine u'.trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
  have h := main S hS
  rw [pairs_cycles n2, HP_cycles n2]
  push_cast
  linarith

end

end HamBip.Count
