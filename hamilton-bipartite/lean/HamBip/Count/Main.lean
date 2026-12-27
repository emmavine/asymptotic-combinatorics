module

public import HamBip.Count.Avoid

/-!
# `AvoidH`, lemma 3.3 (a)
-/

@[expose] public section

namespace HamBip.Count

open Finset Equiv SimpleGraph Real
open HamiltonDecompositions (hams hams_sub Idx exists_idx toggle_connected square_comm)
open LatinSeq (Bip regs)
open LatinSeq.ZeroFree (lft rgt lft_ne_rgt lft_inj rgt_inj)
open HamBip.Zero (side)
open scoped Classical

noncomputable section

variable {n l : ℕ} {L S : Finset (Fin n × Fin n)} {F : SimpleGraph (Fin (n + n))} {c0 s0 : Fin n}

theorem card_K1_le (hF : F ∈ hams (n + n)) (two : Two F) (h0 : F.Adj (lft c0) (rgt s0)) :
    ((Gd L S c0 s0).filter fun p => K1 F c0 s0 p).card ≤ n := by
  obtain ⟨f, I⟩ := exists_idx hF h0
  have le := card_le_univ (((Gd L S c0 s0).filter fun p => K1 F c0 s0 p).image Prod.snd)
  rw [Fintype.card_fin, card_image_of_injOn] at le
  · exact le
  intro p hp q hq e
  have key : ∀ r : Fin n × Fin n, r ∈ (Gd L S c0 s0).filter (fun p => K1 F c0 s0 p) → f (lft r.1) = f (rgt r.2) + 1 := by
    intro r hr
    obtain ⟨g, ⟨a1, a2, a3, a4⟩, ok⟩ := Finset.mem_filter.1 hr
    obtain ⟨-, r1, r2, -⟩ := Finset.mem_filter.1 g
    exact (toggle_connected I (u := rgt r.2) (v := lft r.1) a2.symm a3 (fun h => a4 h.symm) (lft_ne_rgt _ _)
      (fun h => r1 (lft_inj h).symm) (fun h => r2 (rgt_inj h).symm) (lft_ne_rgt _ _).symm).1 ok
  have x := key p (mem_coe.1 hp)
  have y := key q (mem_coe.1 hq)
  rw [e] at x
  exact Prod.ext (lft_inj (I.inj _ _ (x.trans y.symm))) e

/-- The pairs which are lost in the converse switch. -/
def bad (L : Finset (Fin n × Fin n)) (F : SimpleGraph (Fin (n + n))) (c0 s0 : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 ≠ c0 ∧ p.2 ≠ s0 ∧ F.Adj (lft c0) (rgt p.2) ∧ F.Adj (lft p.1) (rgt s0) ∧
    (p ∈ L ∨ F.Adj (lft p.1) (rgt p.2))

theorem two_le (hF : F ∈ X L ∅) (h0 : ¬F.Adj (lft c0) (rgt s0)) :
    2 ≤ ((Gd L ∅ c0 s0).filter fun p => K2 F c0 s0 p).card + (bad L F c0 s0).card := by
  obtain ⟨⟨ham, two⟩, av, -⟩ := mem_X.1 hF
  have succ : ∀ s ∈ univ.filter (fun s => F.Adj (lft c0) (rgt s)), ∃ c : Fin n, F.Adj (lft c) (rgt s0) ∧
      ∃ f, Idx F (lft c0) (rgt s) f ∧ f (lft c) = f (rgt s0) + 1 := by
    intro s hs
    have a := (Finset.mem_filter.1 hs).2
    obtain ⟨f, I⟩ := exists_idx ham a
    obtain ⟨par_s, par_c⟩ := parity I two rfl
    have lt := I.lt (rgt s0)
    have ev := par_s s0
    obtain ⟨z, hz⟩ := I.surj (i := f (rgt s0) + 1) (by omega)
    rcases side z with ⟨c, rfl⟩ | ⟨s', rfl⟩
    · exact ⟨c, ((I.adj (rgt s0) (lft c)).2 (.inl hz)).symm, f, I, hz⟩
    · have := par_s s'
      omega
  choose! g hg using succ
  refine le_trans (nbr_l ham two c0).ge (le_trans ?_ (add_comm _ _).le)
  refine le_trans (card_le_card_of_injOn (t := bad L F c0 s0 ∪ (Gd L ∅ c0 s0).filter fun p => K2 F c0 s0 p)
    (fun s => (g s, s)) (fun s hs => ?_) fun a _ b _ e => (Prod.mk.inj e).2) (card_union_le _ _)
  have a := (Finset.mem_filter.1 (mem_coe.1 hs)).2
  obtain ⟨b, f, I, hf⟩ := hg s (mem_coe.1 hs)
  have c1 : g s ≠ c0 := fun h => h0 (h ▸ b)
  have c2 : s ≠ s0 := fun h => h0 (h ▸ a)
  rw [mem_coe, mem_union]
  by_cases q : (g s, s) ∈ L ∨ F.Adj (lft (g s)) (rgt s)
  · exact .inl (Finset.mem_filter.2 ⟨mem_univ _, c1, c2, a, b, q⟩)
  rw [not_or] at q
  refine .inr (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, c1, c2, ?_, ?_, ?_⟩, ⟨a, b, h0, q.2⟩, ?_⟩)
  · simp only [union_empty]; exact q.1
  · simp only [union_empty]; exact fun h => av _ h a
  · simp only [union_empty]; exact fun h => av _ h b
  unfold Ok sq
  rw [square_comm]
  exact (toggle_connected I (u := rgt s0) (v := lft (g s)) b.symm h0 (fun h => q.2 h.symm) (lft_ne_rgt _ _)
    (fun h => c1 (lft_inj h).symm) (fun h => c2 (rgt_inj h)) (lft_ne_rgt _ _).symm).2 hf

/-! ## The probability of an edge -/

theorem edge_upper' (hL : Deg L l) (hn : 100 * (l + 1) ≤ n) {e : Fin n × Fin n} (he : e ∉ S) (hS : S.card ≤ 2) :
    ((X L (insert e S)).card : ℝ) ≤ 9 / 4 / n * (X L S).card := by
  have h := edge_upper hL e he
  have h2 : (X L (insert e S)).card * (8 * n) ≤ 9 * (2 * (X L S).card) := by
    refine le_trans ?_ (Nat.mul_le_mul_left 9 h)
    rw [Nat.mul_left_comm 9]
    exact Nat.mul_le_mul_left _ (by omega)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : ((X L (insert e S)).card : ℝ) * (8 * n) ≤ 9 * (2 * (X L S).card) := by exact_mod_cast h2
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem sum_bad (hL : Deg L l) (hn : 100 * (l + 1) ≤ n) :
    ∑ F ∈ X L ∅, ((bad L F c0 s0).card : ℝ) ≤ (6 * l + 12) / n * (X L ∅).card := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set A : ℝ := ((X L ∅).card : ℝ) with hA
  have A0 : 0 ≤ A := Nat.cast_nonneg _
  set h : ℝ := 9 / 4 / n with hh
  have h0 : 0 ≤ h := by positivity
  have two : ∀ e f : Fin n × Fin n, e ≠ f → ((X L {e, f}).card : ℝ) ≤ h ^ 2 * A := by
    intro e f ef
    have u1 := edge_upper' (S := {f}) hL hn (e := e) (by simpa using ef) (by simp)
    have u2 := edge_upper' (S := ∅) hL hn (e := f) (notMem_empty _) (by simp)
    rw [insert_empty_eq] at u2
    calc _ ≤ _ := u1
      _ ≤ h * (h * A) := mul_le_mul_of_nonneg_left u2 h0
      _ = _ := by ring
  have three : ∀ e f g : Fin n × Fin n, e ≠ f → e ≠ g → f ≠ g → ((X L {e, f, g}).card : ℝ) ≤ h ^ 3 * A := by
    intro e f g ef eg fg
    have u1 := edge_upper' (S := {f, g}) hL hn (e := e) (by simp [ef, eg]) card_le_two
    calc _ ≤ _ := u1
      _ ≤ h * (h ^ 2 * A) := mul_le_mul_of_nonneg_left (two f g fg) h0
      _ = _ := by ring
  have one : ∀ p : Fin n × Fin n, (((X L ∅).filter fun F => p ∈ bad L F c0 s0).card : ℝ) ≤
      (if p ∈ L then h ^ 2 * A else 0) + h ^ 3 * A := by
    intro p
    have i1 : 0 ≤ (if p ∈ L then h ^ 2 * A else 0) := by split_ifs <;> positivity
    have i3 : 0 ≤ h ^ 3 * A := by positivity
    by_cases q : p.1 ≠ c0 ∧ p.2 ≠ s0
    swap
    · have : (X L ∅).filter (fun F => p ∈ bad L F c0 s0) = ∅ := by
        refine filter_eq_empty_iff.2 fun F _ hF => q ?_
        have m := (Finset.mem_filter.1 hF).2
        exact ⟨m.1, m.2.1⟩
      rw [this, card_empty, Nat.cast_zero]
      linarith
    have e12 : ((c0, p.2) : Fin n × Fin n) ≠ (p.1, s0) := fun e => q.1 (Prod.mk.inj e).1.symm
    by_cases hp : p ∈ L
    · rw [if_pos hp]
      have sub : (X L ∅).filter (fun F => p ∈ bad L F c0 s0) ⊆ X L {(c0, p.2), (p.1, s0)} := by
        intro F hF
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hF
        have m := (Finset.mem_filter.1 h2).2
        obtain ⟨a, b, -⟩ := mem_X.1 h1
        refine mem_X.2 ⟨a, b, fun e he => ?_⟩
        rcases Finset.mem_insert.1 he with rfl | he
        · exact m.2.2.1
        · rw [Finset.mem_singleton.1 he]; exact m.2.2.2.1
      have := le_trans (Nat.cast_le.2 (card_le_card sub)) (two _ _ e12)
      linarith
    · rw [if_neg hp, zero_add]
      have sub : (X L ∅).filter (fun F => p ∈ bad L F c0 s0) ⊆ X L {(c0, p.2), (p.1, s0), p} := by
        intro F hF
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hF
        have m := (Finset.mem_filter.1 h2).2
        obtain ⟨a, b, -⟩ := mem_X.1 h1
        refine mem_X.2 ⟨a, b, fun e he => ?_⟩
        rcases Finset.mem_insert.1 he with rfl | he
        · exact m.2.2.1
        rcases Finset.mem_insert.1 he with rfl | he
        · exact m.2.2.2.1
        · rw [Finset.mem_singleton.1 he]; exact m.2.2.2.2.resolve_left hp
      refine le_trans (Nat.cast_le.2 (card_le_card sub)) (three _ _ _ e12 ?_ ?_)
      · exact fun e => q.1 (by rw [← e])
      · exact fun e => q.2 (by rw [← e])
  have swp : ∑ F ∈ X L ∅, ((bad L F c0 s0).card : ℝ) =
      ∑ p : Fin n × Fin n, (((X L ∅).filter fun F => p ∈ bad L F c0 s0).card : ℝ) := by
    have e : ∀ F, (bad L F c0 s0).card = ∑ p : Fin n × Fin n, if p ∈ bad L F c0 s0 then 1 else 0 := by
      intro F; rw [← card_filter]; congr 1; ext p; simp
    simp only [e, card_filter]
    push_cast
    rw [sum_comm]
  have cL : (L.card : ℝ) ≤ n * l := by
    have c : L.card ≤ n * l := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      refine (sum_le_sum fun c _ => hL.1 c).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast c
  rw [swp]
  refine (sum_le_sum fun p _ => one p).trans ?_
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  have step : (L.card : ℝ) * (h ^ 2 * A) + ((n * n : ℕ) : ℝ) * (h ^ 3 * A) ≤
      (n * l) * (h ^ 2 * A) + (n * n) * (h ^ 3 * A) := by
    push_cast
    have := mul_le_mul_of_nonneg_right cL (show 0 ≤ h ^ 2 * A by positivity)
    linarith
  refine step.trans ?_
  have e : ((n : ℝ) * l) * (h ^ 2 * A) + (n * n) * (h ^ 3 * A) = (81 / 16 * l + 729 / 64) / n * A := by
    rw [hh]; field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ n0.le) A0
  have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  linarith

/-- **One edge.** -/
theorem edge_prob (hL : Deg L l) (hn : 100 * (l + 1) ≤ n) {e : Fin n × Fin n} (he : e ∉ L) :
    (2 / (n : ℝ) - 16 * (l + 1) / (n : ℝ) ^ 2) * (X L ∅).card ≤ (X L {e}).card ∧
      ((X L {e}).card : ℝ) ≤ (2 / (n : ℝ) + 16 * (l + 1) / (n : ℝ) ^ 2) * (X L ∅).card := by
  obtain ⟨c0, s0⟩ := e
  have nR : 100 * ((l : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have n0 : (0 : ℝ) < n := by linarith
  set A : ℝ := ((X L ∅).card : ℝ) with hA
  have A0 : 0 ≤ A := Nat.cast_nonneg _
  set c : ℝ := ((X L {(c0, s0)}).card : ℝ) with hc
  have c0' : 0 ≤ c := Nat.cast_nonneg _
  have h0 : (c0, s0) ∉ L ∪ (∅ : Finset (Fin n × Fin n)) := by rwa [union_empty]
  have split : (X L {(c0, s0)}).card + ((X L ∅).filter fun F => ¬F.Adj (lft c0) (rgt s0)).card = (X L ∅).card := by
    rw [← insert_empty_eq, X_insert]
    exact card_filter_add_card_filter_not _
  constructor
  · have low : 2 * ((X L ∅).filter fun F => ¬F.Adj (lft c0) (rgt s0)).card ≤
        ∑ F ∈ X L ∅, ((Gd L ∅ c0 s0).filter fun p => K2 F c0 s0 p).card + ∑ F ∈ X L ∅, (bad L F c0 s0).card := by
      rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      refine (sum_le_sum fun F hF => ?_).trans (sum_le_sum_of_subset (filter_subset (fun F : SimpleGraph (Fin (n + n)) => ¬F.Adj (lft c0) (rgt s0)) _))
      obtain ⟨hF, q⟩ := Finset.mem_filter.1 hF
      exact two_le hF q
    have up : ∑ F ∈ X L ∅, ((Gd L ∅ c0 s0).filter fun p => K1 F c0 s0 p).card ≤ (X L {(c0, s0)}).card * n := by
      rw [← insert_empty_eq, X_insert, card_filter, sum_mul]
      refine sum_le_sum fun F hF => ?_
      by_cases h : F.Adj (lft c0) (rgt s0)
      · rw [if_pos h, one_mul]
        exact card_K1_le (mem_X.1 hF).1.1 (mem_X.1 hF).1.2 h
      · rw [if_neg h, zero_mul, Nat.le_zero, card_eq_zero]
        exact filter_eq_empty_iff.2 fun p _ hp => h hp.1.1
    rw [← double_count h0] at low
    have low' : 2 * (A - c) ≤ c * n + ∑ F ∈ X L ∅, ((bad L F c0 s0).card : ℝ) := by
      have q := low.trans (Nat.add_le_add_right up _)
      have q' : (2 : ℝ) * ((X L ∅).filter fun F => ¬F.Adj (lft c0) (rgt s0)).card ≤
          c * n + ∑ F ∈ X L ∅, ((bad L F c0 s0).card : ℝ) := by
        rw [hc]; exact_mod_cast q
      have s : c + ((X L ∅).filter fun F => ¬F.Adj (lft c0) (rgt s0)).card = A := by
        rw [hc, hA]; exact_mod_cast split
      linarith
    have hb := sum_bad (c0 := c0) (s0 := s0) hL hn
    change _ ≤ (6 * l + 12) / n * A at hb
    have key : (2 - (6 * l + 12) / n) * A ≤ c * (n + 2) := by linarith
    have h2 : (2 / (n : ℝ) - 16 * (l + 1) / (n : ℝ) ^ 2) * A * (n + 2) ≤ (2 - (6 * l + 12) / n) * A := by
      have e : (2 / (n : ℝ) - 16 * (l + 1) / (n : ℝ) ^ 2) * A * (n + 2) =
          ((2 * n - 16 * (l + 1)) * (n + 2) / (n : ℝ) ^ 2) * A := by field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ A0
      have f : 2 - (6 * (l : ℝ) + 12) / n = (2 * n - (6 * l + 12)) * n / (n : ℝ) ^ 2 := by
        field_simp
      rw [f]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_nonneg l0 n0.le]
    exact le_of_mul_le_mul_right (h2.trans key) (by linarith)
  · have h := edge_upper (S := ∅) hL (c0, s0) (notMem_empty _)
    rw [insert_empty_eq, card_empty, add_zero] at h
    have h' : c * (n - (2 * l + 4)) ≤ 2 * A := by
      have e : ((n - (2 * l + 4) : ℕ) : ℝ) = n - (2 * l + 4) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← e, hc, hA]; exact_mod_cast h
    have pos : (0 : ℝ) < n - (2 * l + 4) := by linarith
    refine le_of_mul_le_mul_right (h'.trans ?_) pos
    have e : (2 / (n : ℝ) + 16 * (l + 1) / (n : ℝ) ^ 2) * A * (n - (2 * l + 4)) =
        ((2 * n + 16 * (l + 1)) * (n - (2 * l + 4)) / (n : ℝ) ^ 2) * A := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ A0
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left nR (show (0 : ℝ) ≤ l + 1 by positivity)]

/-! ## Avoiding a set of edges -/

theorem avoid (E : Finset (Fin n × Fin n)) (hl : Deg E l) (hn : 100 * (l + 1) ≤ n) :
    exp (E.card * (-(2 / (n : ℝ)) - 30 * (l + 1) / (n : ℝ) ^ 2)) * (X (∅ : Finset (Fin n × Fin n)) ∅).card ≤
        (X E ∅).card ∧
      ((X E ∅).card : ℝ) ≤ exp (E.card * (-(2 / (n : ℝ)) + 30 * (l + 1) / (n : ℝ) ^ 2)) *
        (X (∅ : Finset (Fin n × Fin n)) ∅).card := by
  have nR : 100 * ((l : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have n0 : (0 : ℝ) < n := by linarith
  set δ : ℝ := 30 * (l + 1) / (n : ℝ) ^ 2 with hδ
  set q : ℝ := 16 * (l + 1) / (n : ℝ) ^ 2 with hq
  have q0 : 0 ≤ q := by positivity
  have qn : q ≤ 16 / 100 / n := by
    rw [hq, div_le_div_iff₀ (by positivity) n0]
    have := mul_le_mul_of_nonneg_right nR n0.le
    nlinarith
  have ni : 1 / (n : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e2 : 2 / (n : ℝ) = 2 * (1 / n) := by ring
  have e3 : 16 / 100 / (n : ℝ) = 16 / 100 * (1 / n) := by ring
  have i0 : 0 ≤ 1 / (n : ℝ) := by positivity
  suffices main : ∀ F ⊆ E, exp (F.card * (-(2 / (n : ℝ)) - δ)) * (X (∅ : Finset (Fin n × Fin n)) ∅).card ≤ (X F ∅).card ∧
      ((X F ∅).card : ℝ) ≤ exp (F.card * (-(2 / (n : ℝ)) + δ)) * (X (∅ : Finset (Fin n × Fin n)) ∅).card
    from main E Subset.rfl
  intro F
  induction F using Finset.induction with
  | empty => intro _; simp
  | insert e F heF ih =>
    intro sub
    obtain ⟨heE, hFE⟩ := insert_subset_iff.1 sub
    obtain ⟨il, iu⟩ := ih hFE
    have lF : Deg F l := ⟨fun c => (card_le_card (filter_subset_filter _ hFE)).trans (hl.1 c),
      fun s => (card_le_card (filter_subset_filter _ hFE)).trans (hl.2 s)⟩
    obtain ⟨el, eu⟩ := edge_prob lF hn heF
    have split : (X (insert e F) ∅).card + (X F {e}).card = (X F ∅).card := by
      have h1 : X (insert e F) ∅ = (X F ∅).filter fun G => ¬G.Adj (lft e.1) (rgt e.2) := by
        ext G
        simp only [Finset.mem_filter, mem_X, forall_mem_insert]
        tauto
      rw [← insert_empty_eq e, X_insert, h1, add_comm]
      exact card_filter_add_card_filter_not _
    have R : ((X (insert e F) ∅).card : ℝ) = (X F ∅).card - (X F {e}).card := by
      rw [← split]; push_cast; ring
    set p := 2 / (n : ℝ) + q with hp
    have p0 : 0 ≤ p := by positivity
    have p3 : p ≤ 216 / 100 * (1 / n) := by rw [hp]; linarith
    have p1 : p ≤ 1 / 4 := by linarith
    have lower : exp (-(2 / (n : ℝ)) - δ) ≤ 1 - p := by
      have h1 : exp (-(p / (1 - p))) ≤ 1 - p := by
        have p' : 0 < 1 - p := by linarith
        have := add_one_le_exp (p / (1 - p))
        have e : p / (1 - p) + 1 = (1 - p)⁻¹ := by field_simp; ring
        rw [e] at this
        rw [exp_neg]
        exact inv_le_of_inv_le₀ p' this
      refine le_trans (exp_le_exp.2 ?_) h1
      have h2 : p / (1 - p) ≤ p + 2 * p ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (mul_nonneg p0 p0) (show 0 ≤ 1 - 2 * p by linarith)]
      have h4 : p ^ 2 ≤ (216 / 100 * (1 / (n : ℝ))) ^ 2 := pow_le_pow_left₀ p0 p3 2
      have h5 : q + 2 * (216 / 100 * (1 / (n : ℝ))) ^ 2 ≤ δ := by
        have e : q + 2 * (216 / 100 * (1 / (n : ℝ))) ^ 2 = (16 * (l + 1) + 93312 / 10000) / (n : ℝ) ^ 2 := by
          rw [hq]; field_simp; ring
        rw [e, hδ]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h6 : p = 2 / (n : ℝ) + q := hp
      linarith
    have upper : 1 - (2 / (n : ℝ) - q) ≤ exp (-(2 / (n : ℝ)) + δ) := by
      have h1 := add_one_le_exp (-(2 / (n : ℝ) - q))
      have h2 : -(2 / (n : ℝ) - q) ≤ -(2 / (n : ℝ)) + δ := by
        have : q ≤ δ := div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have := h1.trans (exp_le_exp.2 h2)
      linarith
    have A0 : (0 : ℝ) ≤ (X F ∅).card := Nat.cast_nonneg _
    have B0 : (0 : ℝ) ≤ (X (∅ : Finset (Fin n × Fin n)) ∅).card := Nat.cast_nonneg _
    rw [card_insert_of_notMem heF, R]
    push_cast
    constructor
    · rw [add_mul, one_mul, exp_add, mul_comm (exp _) (exp _), mul_assoc]
      refine le_trans (mul_le_mul lower il (mul_nonneg (exp_pos _).le B0) (by linarith)) ?_
      nlinarith [eu]
    · rw [add_mul, one_mul, exp_add, mul_comm (exp _) (exp _), mul_assoc]
      refine le_trans ?_ (mul_le_mul upper iu A0 (exp_pos _).le)
      nlinarith [el]

theorem avoidH : AvoidH := by
  refine ⟨30, by norm_num, 100, fun n i n1 hn G hG => ?_⟩
  have n100 : 100 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos i)) hn
  have n2 : 2 ≤ n := by omega
  have i_le : i ≤ n := by omega
  have hL : Deg (co G) i := by
    have := deg_co hG
    rwa [show n - (n - i) = i by omega] at this
  have card : (co G).card = n * i := by
    have e : co G = univ \ univ.filter fun e : Fin n × Fin n => G e.1 e.2 := by
      ext e; simp [co]
    have q : (univ.filter fun e : Fin n × Fin n => G e.1 e.2).card = n * (n - i) := by
      rw [card_filter, Fintype.sum_prod_type]
      have r := (Finset.mem_filter.1 hG).2.1
      simp only [← card_filter]
      rw [sum_congr rfl fun c _ => r c, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [e, card_sdiff_of_subset (filter_subset _ _), q, card_univ, Fintype.card_prod, Fintype.card_fin,
      ← Nat.mul_sub, Nat.sub_sub_self i_le]
  have total : (2 : ℝ) * (X (∅ : Finset (Fin n × Fin n)) ∅).card = n.factorial * (n - 1).factorial := by
    have h := HP_cycles n2 (fun _ _ : Fin n => True)
    have c : co (fun _ _ : Fin n => True) = ∅ := by
      ext x; simp [co]
    have e : HP (fun _ _ : Fin n => True) = (hp n).card := by
      simp [HP, hpIn]
    rw [e, c, HamBip.Zero.hamCount n n1] at h
    exact_mod_cast h.symm
  have val : (HP G : ℝ) = 2 * (X (co G) ∅).card := by exact_mod_cast HP_cycles n2 G
  have nR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨lo, up⟩ := avoid (co G) hL (by omega : 100 * (i + 1) ≤ n)
  have e1 : ((co G).card : ℝ) * (-(2 / (n : ℝ)) - 30 * (i + 1) / (n : ℝ) ^ 2) = -(2 * i : ℝ) - 30 * (i * (i + 1)) / n := by
    rw [card]; push_cast; field_simp
  have e2 : ((co G).card : ℝ) * (-(2 / (n : ℝ)) + 30 * (i + 1) / (n : ℝ) ^ 2) = -(2 * i : ℝ) + 30 * (i * (i + 1)) / n := by
    rw [card]; push_cast; field_simp
  rw [e1] at lo
  rw [e2] at up
  rw [val, ← total]
  constructor <;> nlinarith [exp_pos (-(2 * i : ℝ) - 30 * (i * (i + 1)) / n),
    exp_pos (-(2 * i : ℝ) + 30 * (i * (i + 1)) / n)]

end

end HamBip.Count
