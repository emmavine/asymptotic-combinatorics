module

public import Intercalates.Containing

@[expose] public section

/-!
# Lemma 2: tools for the finer expansion of the edge probabilities

`Sub G n t m A ρ`: `G` is the complement of a `t`-regular graph, and `(A, ρ)` is what is left after removing `m` columns
and `m` symbols. `fdC G A ρ c` (`fdS G A s`) is the number of `F`-neighbours of the column `c` (of the symbol `s`) among
the removed vertices. Explicit constants: `n ≥ 10^10`, `t ≤ n / 1000`.
-/

namespace Intercalates

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of `F`-neighbours of the column `c` among the removed symbols. -/
def fdC (G : V → V → Prop) [DecidableRel G] (A : Finset V) (ρ : Perm V) (c : V) : ℕ :=
  ((syms A ρ)ᶜ.filter fun s => ¬G c s).card

/-- Number of `F`-neighbours of the symbol `s` among the removed columns. -/
def fdS (G : V → V → Prop) [DecidableRel G] (A : Finset V) (s : V) : ℕ := (Aᶜ.filter fun c => ¬G c s).card

/-- The host left after removing `m` columns and `m` symbols. -/
structure Sub (G : V → V → Prop) [DecidableRel G] (n t m : ℕ) (A : Finset V) (ρ : Perm V) : Prop where
  host : IsHost G n t
  large : 10000000000 ≤ n
  small : 1000 * t ≤ n
  card : A.card + m = n

variable {G : V → V → Prop} [DecidableRel G] {n t m : ℕ} {A : Finset V} {ρ : Perm V} {u v x s : V}

/-! ## Degrees -/

theorem Sub.card_compl (H : Sub G n t m A ρ) : (Aᶜ).card = m := by
  have := H.card
  rw [Finset.card_compl, H.host.card]; omega

theorem Sub.card_compl_syms (H : Sub G n t m A ρ) : ((syms A ρ)ᶜ).card = m := by
  have := H.card
  rw [Finset.card_compl, card_syms, H.host.card]; omega

theorem Sub.erase (H : Sub G n t m A ρ) (hu : u ∈ A) (v : V) : Sub G n t (m + 1) (A.erase u) (rep ρ u v) :=
  ⟨H.host, H.large, H.small, by have := H.card; have := card_erase_add_one hu; omega⟩

theorem Sub.fdC_le (H : Sub G n t m A ρ) (c : V) : fdC G A ρ c ≤ m := (card_filter_le _ _).trans H.card_compl_syms.le

theorem Sub.fdS_le (H : Sub G n t m A ρ) (s : V) : fdS G A s ≤ m := (card_filter_le _ _).trans H.card_compl.le

theorem Sub.fdS_le_t (H : Sub G n t m A ρ) (s : V) : fdS G A s ≤ t := by
  rw [← H.host.sym s]
  exact card_le_card fun c hc => mem_fS.2 (mem_filter.1 hc).2

theorem Sub.mC_le (H : Sub G n t m A ρ) (c : V) : (mC G A ρ c).card ≤ t := by
  rw [← H.host.col c]
  exact card_le_card fun s hs => mem_fC.2 (mem_filter.1 hs).2

theorem Sub.mS_le (H : Sub G n t m A ρ) (s : V) : (mS G A s).card ≤ t := by
  rw [← H.host.sym s]
  exact card_le_card fun c hc => mem_fS.2 (mem_filter.1 hc).2

/-- Degrees in the smaller host: `j - m + f(c)`. -/
theorem Sub.card_nC (H : Sub G n t m A ρ) (c : V) :
    ((nC G A ρ c).card : ℝ) = ((n : ℝ) - t) - m + fdC G A ρ c := by
  have h1 := card_nC_add (G := G) A ρ c
  have h2 : (mC G A ρ c).card + fdC G A ρ c = t := by
    rw [← H.host.col c]
    unfold mC fdC fC
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union, union_compl]
  have h3 := H.card
  have : (nC G A ρ c).card + t + m = n + fdC G A ρ c := by omega
  have : ((nC G A ρ c).card : ℝ) + t + m = n + fdC G A ρ c := by exact_mod_cast this
  linarith

theorem Sub.card_nS (H : Sub G n t m A ρ) (s : V) : ((nS G A s).card : ℝ) = ((n : ℝ) - t) - m + fdS G A s := by
  have h1 := card_nS_add (G := G) A s
  have h2 : (mS G A s).card + fdS G A s = t := by
    rw [← H.host.sym s]
    unfold mS fdS fS
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union, union_compl]
  have h3 := H.card
  have : (nS G A s).card + t + m = n + fdS G A s := by omega
  have : ((nS G A s).card : ℝ) + t + m = n + fdS G A s := by exact_mod_cast this
  linarith

theorem fdC_erase (hu : u ∈ A) (hv : v ∈ syms A ρ) (c : V) :
    fdC G (A.erase u) (rep ρ u v) c = fdC G A ρ c + if G c v then 0 else 1 := by
  unfold fdC
  rw [syms_erase hu hv, compl_erase, filter_insert]
  split_ifs with h
  · rfl
  · rw [card_insert_of_notMem fun q => mem_compl.1 (mem_filter.1 q).1 hv]

theorem fdS_erase (hu : u ∈ A) (s : V) : fdS G (A.erase u) s = fdS G A s + if G u s then 0 else 1 := by
  unfold fdS
  rw [compl_erase, filter_insert]
  split_ifs with h
  · rfl
  · rw [card_insert_of_notMem fun q => mem_compl.1 (mem_filter.1 q).1 hu]

theorem Sub.nonempty (H : Sub G n t m A ρ) (hm : 5000 * m ≤ n) : (pm G A ρ).Nonempty := by
  have := H.large
  have := H.small
  have := H.card
  exact pm_nonempty (fun c _ => H.mC_le c) (fun s _ => H.mS_le s) (by omega)

/-- Lemma 1 in the smaller host: `|j π - 1| ≤ 81 (m + 1) / n`. -/
theorem Sub.coarse (H : Sub G n t m A ρ) (hm : 5000 * m ≤ n) (hu : u ∈ A) (hv : v ∈ nC G A ρ u) :
    |((n : ℝ) - t) * prE G A ρ u v - 1| ≤ 81 * (m + 1) / n := by
  have := H.large
  have := H.small
  have := H.card
  have z : ∀ f : ℕ, f ≤ m → |((n : ℝ) - t) - m + f - ((n : ℝ) - t)| ≤ m := by
    intro f hf
    have h1 : (f : ℝ) ≤ m := by exact_mod_cast hf
    have h0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  exact abs_mul_prE_sub_one_le (n := n) (d := t) (r := m) (D0 := (n : ℝ) - t) (by omega) H.small (by omega) (by omega)
    (fun c _ => H.mC_le c) (fun s _ => H.mS_le s) (fun c _ => by rw [H.card_nC]; exact z _ (H.fdC_le c))
    (fun s _ => by rw [H.card_nS]; exact z _ (H.fdS_le s)) hu hv

/-! ## Data of one removal step -/

theorem Sub.card_diffS_le (H : Sub G n t m A ρ) (a b : V) : (diffS G A a b).card ≤ t := by
  rw [← H.host.sym a]
  exact card_le_card fun x hx => mem_fS.2 (mem_diffS.1 hx).2

theorem Sub.card_diffS_sub (H : Sub G n t m A ρ) (a b : V) :
    ((diffS G A a b).card : ℝ) - (diffS G A b a).card = fdS G A b - fdS G A a := by
  rw [card_nS_sub, H.card_nS, H.card_nS]; ring

/-- The set `Δ` of the identity: `F`-neighbours of `a` which are `G`-neighbours of `b`. -/
theorem Sub.card_diffS (H : Sub G n t m A ρ) {a b : V} (hab : a ≠ b) {R : ℝ} (hR : Reg G n t R) :
    |((diffS G A a b).card : ℝ) - (t - (t : ℝ) ^ 2 / n)| ≤ R + m := by
  have sub : diffS G A a b ⊆ fS G a \ fS G b := fun x hx =>
    mem_sdiff.2 ⟨mem_fS.2 (mem_diffS.1 hx).2, fun q => mem_fS.1 q (mem_diffS.1 hx).1.2⟩
  have sup : fS G a \ fS G b ⊆ diffS G A a b ∪ Aᶜ := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    rw [mem_union, mem_compl]
    by_cases xA : x ∈ A
    · exact Or.inl (mem_diffS.2 ⟨⟨xA, by by_contra q; exact h2 (mem_fS.2 q)⟩, mem_fS.1 h1⟩)
    · exact Or.inr xA
  have c1 := card_le_card sub
  have c2 := (card_le_card sup).trans (card_union_le _ _)
  rw [H.card_compl] at c2
  have e := card_sdiff_add_card_inter (fS G a) (fS G b)
  rw [H.host.sym] at e
  have e' : ((fS G a \ fS G b).card : ℝ) + (fS G a ∩ fS G b).card = t := by exact_mod_cast e
  have d1 : ((diffS G A a b).card : ℝ) ≤ (fS G a \ fS G b).card := by exact_mod_cast c1
  have d2 : ((fS G a \ fS G b).card : ℝ) ≤ (diffS G A a b).card + m := by exact_mod_cast c2
  have := abs_le.1 (hR.sym2 a b hab)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

/-- Sum over `Δ` of the number of `F`-neighbours among the removed symbols. -/
theorem Sub.sum_diffS_fdC (H : Sub G n t m A ρ) {a b : V} (ha : a ∈ syms A ρ) (hb : b ∈ syms A ρ) (hab : a ≠ b) {R : ℝ}
    (hR : Reg G n t R) :
    |(∑ x ∈ diffS G A a b, (fdC G A ρ x : ℝ)) - m * ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / n ^ 2)| ≤ m * (2 * R + m) := by
  have swap : (∑ x ∈ diffS G A a b, (fdC G A ρ x : ℝ)) =
      ∑ w ∈ (syms A ρ)ᶜ, (((diffS G A a b).filter fun x => ¬G x w).card : ℝ) := by
    have : ∑ x ∈ diffS G A a b, fdC G A ρ x = ∑ w ∈ (syms A ρ)ᶜ, ((diffS G A a b).filter fun x => ¬G x w).card := by
      unfold fdC
      simp only [card_filter]
      exact sum_comm
    exact_mod_cast this
  have each : ∀ w ∈ (syms A ρ)ᶜ, |((((diffS G A a b).filter fun x => ¬G x w).card : ℝ)) -
      ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / n ^ 2)| ≤ 2 * R + m := by
    intro w hw
    have aw : a ≠ w := fun q => mem_compl.1 hw (q ▸ ha)
    have bw : b ≠ w := fun q => mem_compl.1 hw (q ▸ hb)
    set P := fS G a ∩ fS G w with hP
    have sub : (diffS G A a b).filter (fun x => ¬G x w) ⊆ P \ fS G b := by
      intro x hx
      obtain ⟨hx1, xw⟩ := mem_filter.1 hx
      obtain ⟨h1, h2⟩ := mem_diffS.1 hx1
      exact mem_sdiff.2 ⟨mem_inter.2 ⟨mem_fS.2 h2, mem_fS.2 xw⟩, fun q => mem_fS.1 q h1.2⟩
    have sup : P \ fS G b ⊆ (diffS G A a b).filter (fun x => ¬G x w) ∪ Aᶜ := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      obtain ⟨q1, q2⟩ := mem_inter.1 h1
      rw [mem_union, mem_compl]
      by_cases xA : x ∈ A
      · exact Or.inl (mem_filter.2 ⟨mem_diffS.2 ⟨⟨xA, by by_contra q; exact h2 (mem_fS.2 q)⟩, mem_fS.1 q1⟩, mem_fS.1 q2⟩)
      · exact Or.inr xA
    have c1 := card_le_card sub
    have c2 := (card_le_card sup).trans (card_union_le _ _)
    rw [H.card_compl] at c2
    have e := card_sdiff_add_card_inter P (fS G b)
    have e' : ((P \ fS G b).card : ℝ) + (P ∩ fS G b).card = P.card := by exact_mod_cast e
    have r2 := abs_le.1 (hR.sym2 a w aw)
    have r3 := abs_le.1 (hR.sym3 a w b aw hab bw.symm)
    rw [← hP] at r2 r3
    have d1 : ((((diffS G A a b).filter fun x => ¬G x w).card : ℝ)) ≤ (P \ fS G b).card := by exact_mod_cast c1
    have d2 : ((P \ fS G b).card : ℝ) ≤ (((diffS G A a b).filter fun x => ¬G x w).card : ℝ) + m := by
      exact_mod_cast c2
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith [r2.1, r2.2, r3.1, r3.2]
  have e : (m : ℝ) * ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / n ^ 2) =
      ∑ w ∈ (syms A ρ)ᶜ, ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / n ^ 2) := by
    rw [sum_const, H.card_compl_syms, nsmul_eq_mul]
  rw [swap, e, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_))
  rw [H.card_compl_syms, nsmul_eq_mul]

/-! ## Sums over the neighbours of `u` -/

theorem Sub.sum_fdS (H : Sub G n t m A ρ) (u : V) :
    ∑ b ∈ nC G A ρ u, fdS G A b = ∑ c ∈ Aᶜ, ((nC G A ρ u).filter fun b => ¬G c b).card := by
  unfold fdS
  simp only [card_filter]
  exact sum_comm

theorem Sub.sum_fdS_le (H : Sub G n t m A ρ) (u : V) : ∑ b ∈ nC G A ρ u, fdS G A b ≤ m * t := by
  rw [H.sum_fdS, ← H.card_compl, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun c _ => ?_
  rw [← H.host.col c]
  exact card_le_card fun b hb => mem_fC.2 (mem_filter.1 hb).2

theorem Sub.abs_sum_fdS_sub_le (H : Sub G n t m A ρ) (hu : u ∈ A) {R : ℝ} (hR : Reg G n t R) :
    |(∑ b ∈ nC G A ρ u, (fdS G A b : ℝ)) - m * ((t : ℝ) - (t : ℝ) ^ 2 / n)| ≤ m * (R + m) := by
  have e : (∑ b ∈ nC G A ρ u, (fdS G A b : ℝ)) = ∑ c ∈ Aᶜ, (((nC G A ρ u).filter fun b => ¬G c b).card : ℝ) := by
    exact_mod_cast H.sum_fdS u
  have each : ∀ c ∈ Aᶜ, |((((nC G A ρ u).filter fun b => ¬G c b).card : ℝ)) - ((t : ℝ) - (t : ℝ) ^ 2 / n)| ≤
      R + m := by
    intro c hc
    have cu : c ≠ u := fun q => mem_compl.1 hc (q ▸ hu)
    have sub : (nC G A ρ u).filter (fun b => ¬G c b) ⊆ fC G c \ fC G u := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_sdiff.2 ⟨mem_fC.2 h2, fun q => mem_fC.1 q (mem_nC.1 h1).2⟩
    have sup : fC G c \ fC G u ⊆ (nC G A ρ u).filter (fun b => ¬G c b) ∪ (syms A ρ)ᶜ := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      rw [mem_union, mem_compl]
      by_cases xA : x ∈ syms A ρ
      · exact Or.inl (mem_filter.2 ⟨mem_nC.2 ⟨xA, by by_contra q; exact h2 (mem_fC.2 q)⟩, mem_fC.1 h1⟩)
      · exact Or.inr xA
    have c1 := card_le_card sub
    have c2 := (card_le_card sup).trans (card_union_le _ _)
    rw [H.card_compl_syms] at c2
    have e1 := card_sdiff_add_card_inter (fC G c) (fC G u)
    rw [H.host.col] at e1
    have r := abs_le.1 (hR.col2 c u cu)
    have d1 : ((((nC G A ρ u).filter fun b => ¬G c b).card : ℝ)) ≤ (fC G c \ fC G u).card := by exact_mod_cast c1
    have d2 : ((fC G c \ fC G u).card : ℝ) ≤ (((nC G A ρ u).filter fun b => ¬G c b).card : ℝ) + m := by
      exact_mod_cast c2
    have d3 : ((fC G c \ fC G u).card : ℝ) + (fC G c ∩ fC G u).card = t := by exact_mod_cast e1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith [r.1, r.2]
  have c : (m : ℝ) * ((t : ℝ) - (t : ℝ) ^ 2 / n) = ∑ c ∈ Aᶜ, ((t : ℝ) - (t : ℝ) ^ 2 / n) := by
    rw [sum_const, H.card_compl, nsmul_eq_mul]
  rw [e, c, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_))
  rw [H.card_compl, nsmul_eq_mul]

/-! ## Real inequalities -/

/-- The difference `j (s' - s)` in part (b). -/
theorem ratio_alg {n t m j T T' f f' K S S' E E' s s' R θ : ℝ} (hN : 10000000000 ≤ n) (ht : 0 ≤ t)
    (htN : 1000 * t ≤ n) (hm : 0 ≤ m) (hR : 0 ≤ R) (hj : j = n - t)
    (hT : |T - (t - t ^ 2 / n)| ≤ R + m) (hT' : |T' - (t - t ^ 2 / n)| ≤ R + m)
    (hd : T' - T = f' - f) (hf0 : 0 ≤ f) (hf : f ≤ m) (hf0' : 0 ≤ f') (hf' : f' ≤ m)
    (hK : |K| ≤ 5 * (m + 1))
    (hS : |S - m * (t ^ 2 / n - t ^ 3 / n ^ 2)| ≤ m * (2 * R + m))
    (hS' : |S' - m * (t ^ 2 / n - t ^ 3 / n ^ 2)| ≤ m * (2 * R + m))
    (hE : |E| ≤ t * θ) (hE' : |E'| ≤ t * θ)
    (es : j * s = T * (1 + (K - f) / j) - S / j + E) (es' : j * s' = T' * (1 + (K - f') / j) - S' / j + E') :
    |j * (s' - s) - (f' - f) * (1 - t / n)| ≤ 30 * ((m + 1) ^ 2 * (R + 1)) / n + 2 * t * θ := by
  have hN0 : 0 < n := by linarith
  have hj0 : 0 < j := by rw [hj]; linarith
  have hjN : 998 / 1000 * n ≤ j := by rw [hj]; linarith
  set τ := t - t ^ 2 / n with hτ
  have hτj : τ = (t / n) * j := by rw [hτ, hj]; field_simp
  set a := T - τ with ha
  set a' := T' - τ with ha'
  set δ := f' - f with hδ
  have key : j * (s' - s) - δ * (1 - t / n) = (δ * K - (a' * f' - a * f) - (S' - S)) / j + (E' - E) := by
    have eT : T = τ + a := by rw [ha]; ring
    have eT' : T' = τ + a' := by rw [ha']; ring
    have eaa : a' = a + δ := by rw [ha, ha', ← hd]; ring
    have ef : f' = f + δ := by rw [hδ]; ring
    rw [mul_sub, es, es', eT, eT', eaa, ef, hτj]
    have := hj0.ne'
    field_simp
    ring
  have δm : |δ| ≤ m := by rw [abs_le, hδ]; constructor <;> linarith
  have b1 : |δ * K| ≤ m * (5 * (m + 1)) := by
    rw [abs_mul]; exact mul_le_mul δm hK (abs_nonneg _) (by positivity)
  have b3 : |a' * f' - a * f| ≤ (R + m) * m + (R + m) * m := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hf0']; exact mul_le_mul hT' hf' hf0' (by positivity)
    · rw [abs_mul, abs_of_nonneg hf0]; exact mul_le_mul hT hf hf0 (by positivity)
  have b4 : |S' - S| ≤ m * (2 * R + m) + m * (2 * R + m) := by
    have e : S' - S = (S' - m * (t ^ 2 / n - t ^ 3 / n ^ 2)) - (S - m * (t ^ 2 / n - t ^ 3 / n ^ 2)) := by ring
    rw [e]; exact (abs_sub _ _).trans (add_le_add hS' hS)
  have num : |δ * K - (a' * f' - a * f) - (S' - S)| ≤ 29 * ((m + 1) ^ 2 * (R + 1)) := by
    refine (abs_sub _ _).trans (le_trans (add_le_add ((abs_sub _ _).trans (add_le_add b1 b3)) b4) ?_)
    nlinarith [mul_nonneg hm hR, mul_nonneg (mul_nonneg hm hm) hR]
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hj0, div_le_div_iff₀ hj0 hN0]
    refine (mul_le_mul_of_nonneg_right num hN0.le).trans ?_
    have P : 0 ≤ (m + 1) ^ 2 * (R + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hjN P]
  · exact (abs_sub _ _).trans (by linarith)

/-! ## Summing the ratios -/

/-- `1 / π(uv) = deg (1 + f(v)/j) - Σ f / j - Σ η`. -/
theorem sum_ratios (hu : u ∈ A) (hne : (pm G A ρ).Nonempty) {j : ℝ} (η : V → ℝ)
    (rat : ∀ b ∈ nC G A ρ u, prE G A ρ u b =
      prE G A ρ u v * (1 - ((fdS G A b : ℝ) - fdS G A v) / j - η b)) :
    prE G A ρ u v * ((nC G A ρ u).card * (1 + (fdS G A v : ℝ) / j) -
      (∑ b ∈ nC G A ρ u, (fdS G A b : ℝ)) / j - ∑ b ∈ nC G A ρ u, η b) = 1 := by
  have h1 := sum_prE (G := G) hu hne
  rw [sum_congr rfl rat, ← mul_sum] at h1
  refine Eq.trans ?_ h1
  congr 1
  have e : ∀ b ∈ nC G A ρ u, 1 - ((fdS G A b : ℝ) - fdS G A v) / j - η b =
      (1 + (fdS G A v : ℝ) / j) - (fdS G A b : ℝ) / j - η b := fun b _ => by ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_div]

/-- The error of the second order expansion. -/
noncomputable def dev (G : V → V → Prop) [DecidableRel G] (n t m : ℕ) (q : ℝ) (A : Finset V) (ρ : Perm V)
    (u v : V) : ℝ :=
  ((n : ℝ) - t) * prE G A ρ u v - 1 - (m * (1 + q) - fdC G A ρ u - fdS G A v) / ((n : ℝ) - t)

/-- The edges which occur in the sums of the identity (1). -/
theorem edge_of_diffS (hu : u ∈ A) {a b : V} (ha : a ∈ nC G A ρ u) (hb : b ∈ nC G A ρ u) (hab : a ≠ b)
    (hx : x ∈ diffS G A a b) : x ∈ A.erase u ∧ b ∈ nC G (A.erase u) (rep ρ u a) x := by
  obtain ⟨⟨hxA, xb⟩, xa⟩ := mem_diffS.1 hx
  obtain ⟨sa, ga⟩ := mem_nC.1 ha
  refine ⟨mem_erase.2 ⟨fun e => xa (e ▸ ga), hxA⟩, ?_⟩
  rw [nC_erase hu sa]
  exact mem_erase.2 ⟨Ne.symm hab, mem_nC.2 ⟨(mem_nC.1 hb).1, xb⟩⟩

end Intercalates
