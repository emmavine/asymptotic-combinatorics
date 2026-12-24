module

public import DenseHost.Inclusion.Motif

@[expose] public section

/-!
# Rooted counts in a graph of small norm (Lemmas 8.3 and 8.4)

* `rooted_hom_bound`: `∑_{u,w} |hom(u,w) - N^(v-2) p^(e-1)| ≤ (e-1) N^(v-1) ‖A_H - pJ‖`;
* `rt_sum_bound`: the same for the injective counts `rt`, with an error `v² N^(v-1)`;
* `walk_sum`: a function of one step of an alternating walk, summed over all walks.
-/

namespace DenseHost.Motifs

open Finset Matrix OneFactorizations DenseHost.Switch
open scoped Classical

noncomputable section

variable {N v n : ℕ}

/-- The bilinear form of a matrix, on vectors bounded by `1`. -/
lemma bilin_le (Y : Matrix (Fin N) (Fin N) ℝ) {α β : Fin N → ℝ} (hα : ∀ i, |α i| ≤ 1) (hβ : ∀ i, |β i| ≤ 1) :
    |∑ s, ∑ t, α s * Y s t * β t| ≤ (N : ℝ) * opNorm Y := by
  have h1 := (opNorm_le_iff Y (opNorm_nonneg Y)).1 le_rfl β
  have e : ∑ s, ∑ t, α s * Y s t * β t = ∑ s, α s * ∑ t, Y s t * β t := by
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  have hsq : ∀ (γ : Fin N → ℝ), (∀ i, |γ i| ≤ 1) → ∑ i, γ i ^ 2 ≤ (N : ℝ) := by
    intro γ hγ
    calc ∑ i, γ i ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) := sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).2 (hγ i)
      _ = N := by simp
  rw [e]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Nat.cast_nonneg _) (opNorm_nonneg _))
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  calc _ ≤ (N : ℝ) * (opNorm Y ^ 2 * ∑ t, β t ^ 2) :=
        mul_le_mul (hsq α hα) h1 (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (N : ℝ) * (opNorm Y ^ 2 * N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsq β hβ) (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Averaging over two coordinates. -/
lemma sum_update_two (c d : Fin v) (hcd : c ≠ d) (g : (Fin v → Fin N) → ℝ) :
    ∑ ψ : Fin v → Fin N, ∑ s, ∑ t, g (Function.update (Function.update ψ c s) d t) = (N : ℝ) ^ 2 * ∑ ψ, g ψ := by
  set T : (Fin v → Fin N) × Fin N × Fin N → (Fin v → Fin N) × Fin N × Fin N := fun x =>
    (Function.update (Function.update x.1 c x.2.1) d x.2.2, x.1 c, x.1 d) with hT
  have hinv : Function.Involutive T := by
    intro x
    obtain ⟨ψ, s, t⟩ := x
    have h1 : Function.update (Function.update (Function.update (Function.update ψ c s) d t) c (ψ c)) d (ψ d) = ψ := by
      funext a
      simp only [Function.update_apply]
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · rfl
    have h2 : Function.update (Function.update ψ c s) d t c = s := by
      rw [Function.update_of_ne hcd, Function.update_self]
    have h3 : Function.update (Function.update ψ c s) d t d = t := Function.update_self _ _ _
    simp only [hT, h1, h2, h3]
  have h := Equiv.sum_comp (hinv.toPerm T) (fun x : (Fin v → Fin N) × Fin N × Fin N => g x.1)
  simp only [Function.Involutive.coe_toPerm] at h
  have e1 : ∑ x : (Fin v → Fin N) × Fin N × Fin N, g (T x).1 =
      ∑ ψ : Fin v → Fin N, ∑ s, ∑ t, g (Function.update (Function.update ψ c s) d t) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ψ _ => ?_
    rw [Fintype.sum_prod_type]
  have e2 : ∑ x : (Fin v → Fin N) × Fin N × Fin N, g x.1 = (N : ℝ) ^ 2 * ∑ ψ, g ψ := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun ψ _ => ?_
    show ∑ _y : Fin N × Fin N, g ψ = _
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [← e1, h, e2]

/-- The adjacency indicator of the images of the ends of an edge. -/
def adjE (H : SimpleGraph (Fin N)) (ψ : Fin v → Fin N) (e : Sym2 (Fin v)) : ℝ :=
  Sym2.lift ⟨fun a b => adj H (ψ a) (ψ b), fun a b => adj_symm H _ _⟩ e

@[simp] lemma adjE_mk (H : SimpleGraph (Fin N)) (ψ : Fin v → Fin N) (a b : Fin v) :
    adjE H ψ s(a, b) = adj H (ψ a) (ψ b) := rfl

lemma adjE_mem (H : SimpleGraph (Fin N)) (ψ : Fin v → Fin N) (e : Sym2 (Fin v)) : 0 ≤ adjE H ψ e ∧ adjE H ψ e ≤ 1 := by
  induction e using Sym2.ind with
  | _ a b => rw [adjE_mk]; unfold adj; rw [Matrix.of_apply]; split_ifs <;> norm_num

lemma adjE_update (H : SimpleGraph (Fin N)) (ψ : Fin v → Fin N) (e : Sym2 (Fin v)) {c : Fin v} (hc : c ∉ e) (s : Fin N) :
    adjE H (Function.update ψ c s) e = adjE H ψ e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff, not_or] at hc
    rw [adjE_mk, adjE_mk, Function.update_of_ne (Ne.symm hc.1), Function.update_of_ne (Ne.symm hc.2)]

/-- **One edge replaced**: a signed sum with one factor `A - pJ`. -/
lemma single_edge {H : SimpleGraph (Fin N)} {p0 : ℝ} {c d p q : Fin v} (hcd : c ≠ d) (hpq : p ≠ q)
    (hne : s(c, d) ≠ s(p, q)) (T : Finset (Sym2 (Fin v))) (hT : s(c, d) ∉ T) (hTd : ∀ e ∈ T, ¬e.IsDiag)
    {σ : Fin N → Fin N → ℝ} (hσ : ∀ u w, |σ u w| ≤ 1) (hN : 0 < N) (hv : 2 ≤ v) :
    |∑ ψ : Fin v → Fin N, σ (ψ p) (ψ q) * (adj H (ψ c) (ψ d) - p0) * ∏ e ∈ T, adjE H ψ e| ≤
      (N : ℝ) ^ (v - 1) * opNorm (adj H - p0 • of fun _ _ : Fin N => (1 : ℝ)) := by
  set Y := adj H - p0 • of fun _ _ : Fin N => (1 : ℝ) with hY
  set g : (Fin v → Fin N) → ℝ := fun ψ => σ (ψ p) (ψ q) * (adj H (ψ c) (ψ d) - p0) * ∏ e ∈ T, adjE H ψ e with hg
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- one of `c`, `d` is not a root
  have hroot : (d ≠ p ∧ d ≠ q) ∨ (c ≠ p ∧ c ≠ q) := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    rcases eq_or_ne d p with hd | hd
    · rcases eq_or_ne c p with hc | hc
      · exact hcd (hc.trans hd.symm)
      · have := h2 hc
        exact hne (by rw [this, hd, Sym2.eq_swap])
    · have hd' := h1 hd
      rcases eq_or_ne c p with hc | hc
      · exact hne (by rw [hc, hd'])
      · exact hcd ((h2 hc).trans hd'.symm)
  have hinner : ∀ ψ : Fin v → Fin N, |∑ s, ∑ t, g (Function.update (Function.update ψ c s) d t)| ≤
      (N : ℝ) * opNorm Y := by
    intro ψ
    set R : Prop := d ≠ p ∧ d ≠ q with hR
    set α : Fin N → ℝ := fun s => (if R then σ (Function.update ψ c s p) (Function.update ψ c s q) else 1) *
      ∏ e ∈ T.filter (fun e => d ∉ e), adjE H (Function.update ψ c s) e with hα
    set β : Fin N → ℝ := fun t => (if R then 1 else σ (Function.update ψ d t p) (Function.update ψ d t q)) *
      ∏ e ∈ T.filter (fun e => d ∈ e), adjE H (Function.update ψ d t) e with hβ
    have hprod : ∀ (s : Finset (Sym2 (Fin v))) (φ : Fin v → Fin N), |∏ e ∈ s, adjE H φ e| ≤ 1 := by
      intro s φ
      rw [abs_of_nonneg (prod_nonneg fun e _ => (adjE_mem H φ e).1)]
      exact Finset.prod_le_one₀ (fun e _ => (adjE_mem H φ e).1) fun e _ => (adjE_mem H φ e).2
    have hα1 : ∀ s, |α s| ≤ 1 := fun s => by
      rw [hα]; dsimp only; rw [abs_mul]
      refine mul_le_one₀ ?_ (abs_nonneg _) (hprod _ _)
      split_ifs
      · exact hσ _ _
      · simp
    have hβ1 : ∀ t, |β t| ≤ 1 := fun t => by
      rw [hβ]; dsimp only; rw [abs_mul]
      refine mul_le_one₀ ?_ (abs_nonneg _) (hprod _ _)
      split_ifs
      · simp
      · exact hσ _ _
    have key : ∀ s t, g (Function.update (Function.update ψ c s) d t) = α s * Y s t * β t := by
      intro s t
      set φ := Function.update (Function.update ψ c s) d t with hφ
      have hc : φ c = s := by rw [hφ, Function.update_of_ne hcd, Function.update_self]
      have hd : φ d = t := by rw [hφ, Function.update_self]
      have hYst : adj H (φ c) (φ d) - p0 = Y s t := by
        rw [hc, hd, hY]; simp
      have hσ' : σ (φ p) (φ q) = (if R then σ (Function.update ψ c s p) (Function.update ψ c s q) else 1) *
          (if R then 1 else σ (Function.update ψ d t p) (Function.update ψ d t q)) := by
        by_cases h : R
        · rw [if_pos h, if_pos h, mul_one, hφ, Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2)]
        · rw [if_neg h, if_neg h, one_mul]
          have h' := hroot.resolve_left h
          have e1 : ∀ a, c ≠ a → φ a = Function.update ψ d t a := by
            intro a ha
            rw [hφ]
            by_cases had : a = d
            · rw [had, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne had, Function.update_of_ne had, Function.update_of_ne ha.symm]
          rw [e1 p h'.1, e1 q h'.2]
      have hP : ∏ e ∈ T, adjE H φ e = (∏ e ∈ T.filter (fun e => d ∉ e), adjE H (Function.update ψ c s) e) *
          ∏ e ∈ T.filter (fun e => d ∈ e), adjE H (Function.update ψ d t) e := by
        rw [← prod_filter_mul_prod_filter_not T (fun e => d ∉ e)]
        simp only [not_not]
        congr 1
        · refine prod_congr rfl fun e he => ?_
          exact adjE_update H _ e (mem_filter.1 he).2 t
        · refine prod_congr rfl fun e he => ?_
          obtain ⟨heT, hde⟩ := mem_filter.1 he
          have hce : c ∉ e := by
            intro hce
            have := (Sym2.mem_and_mem_iff hcd).1 ⟨hce, hde⟩
            exact hT (this ▸ heT)
          rw [hφ, Function.update_comm hcd]
          exact adjE_update H _ e hce s
      rw [hg]; dsimp only
      rw [hσ', hYst, hP, hα, hβ]; ring
    simp only [key]
    exact bilin_le Y hα1 hβ1
  have h1 := sum_update_two c d hcd g
  have h2 : |(N : ℝ) ^ 2 * ∑ ψ, g ψ| ≤ (N : ℝ) ^ v * ((N : ℝ) * opNorm Y) := by
    rw [← h1]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun ψ _ => hinner ψ).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [abs_mul, abs_of_nonneg (by positivity)] at h2
  have h3 : (N : ℝ) ^ v * ((N : ℝ) * opNorm Y) = (N : ℝ) ^ 2 * ((N : ℝ) ^ (v - 1) * opNorm Y) := by
    have : (N : ℝ) ^ v * N = (N : ℝ) ^ 2 * (N : ℝ) ^ (v - 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [← mul_assoc, this, mul_assoc]
  rw [h3] at h2
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- The telescoping over the edges. -/
lemma telescope {H : SimpleGraph (Fin N)} {p0 : ℝ} (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) {p q : Fin v} (hpq : p ≠ q)
    {σ : Fin N → Fin N → ℝ} (hσ : ∀ u w, |σ u w| ≤ 1) (hN : 0 < N) (hv : 2 ≤ v) :
    ∀ T : Finset (Sym2 (Fin v)), (∀ e ∈ T, ¬e.IsDiag) → s(p, q) ∉ T →
      |∑ ψ : Fin v → Fin N, σ (ψ p) (ψ q) * ((∏ e ∈ T, adjE H ψ e) - p0 ^ T.card)| ≤
        T.card * ((N : ℝ) ^ (v - 1) * opNorm (adj H - p0 • of fun _ _ : Fin N => (1 : ℝ))) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | insert e T he ih =>
    intro hd hr
    have ih' := ih (fun e' h => hd e' (mem_insert_of_mem h)) (fun h => hr (mem_insert_of_mem h))
    induction e using Sym2.ind with
    | _ c d =>
      have hcd : c ≠ d := fun h => hd _ (mem_insert_self _ _) (Sym2.mk_isDiag_iff.2 h)
      have hse := single_edge (H := H) (p0 := p0) hcd hpq (fun h => hr (h ▸ mem_insert_self _ _)) T he
        (fun e' h => hd e' (mem_insert_of_mem h)) hσ hN hv
      have e1 : ∑ ψ : Fin v → Fin N, σ (ψ p) (ψ q) * ((∏ e ∈ insert s(c, d) T, adjE H ψ e) - p0 ^ (insert s(c, d) T).card) =
          (∑ ψ : Fin v → Fin N, σ (ψ p) (ψ q) * (adj H (ψ c) (ψ d) - p0) * ∏ e ∈ T, adjE H ψ e) +
            p0 * ∑ ψ : Fin v → Fin N, σ (ψ p) (ψ q) * ((∏ e ∈ T, adjE H ψ e) - p0 ^ T.card) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun ψ _ => ?_
        rw [prod_insert he, card_insert_of_notMem he, adjE_mk, pow_succ]; ring
      rw [e1, card_insert_of_notMem he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h0]
      have h2 := mul_le_mul h1 ih' (abs_nonneg _) zero_le_one
      push_cast
      linarith

/-- The maps with `p ↦ u`, `q ↦ w` sending the edges of `E` into `H`. -/
def homR (H : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin v))) (p q : Fin v) (u w : Fin N) : Finset (Fin v → Fin N) :=
  univ.filter fun ψ => ψ p = u ∧ ψ q = w ∧ ∀ e ∈ E, adjE H ψ e = 1

lemma card_two_fixed {p q : Fin v} (hpq : p ≠ q) (u w : Fin N) :
    (univ.filter fun ψ : Fin v → Fin N => ψ p = u ∧ ψ q = w).card = N ^ (v - 2) := by
  set P : Fin v → Finset (Fin N) := fun a => if a = p then {u} else if a = q then {w} else univ with hP
  have e : (univ.filter fun ψ : Fin v → Fin N => ψ p = u ∧ ψ q = w) = Fintype.piFinset P := by
    ext ψ
    rw [mem_filter, Fintype.mem_piFinset]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ a
      rw [hP]; dsimp only
      split_ifs with c1 c2
      · rw [c1, h1]; exact mem_singleton_self _
      · rw [c2, h2]; exact mem_singleton_self _
      · exact mem_univ _
    · intro h
      constructor
      · have := h p; rw [hP] at this; simpa using this
      · have := h q; rw [hP] at this; simpa [hpq.symm] using this
  rw [e, Fintype.card_piFinset]
  have h1 : ∀ a, (P a).card = if a ∈ ({p, q} : Finset (Fin v)) then 1 else N := by
    intro a
    rw [hP]; dsimp only
    simp only [mem_insert, mem_singleton]
    by_cases c1 : a = p
    · simp [c1]
    · by_cases c2 : a = q
      · simp [c2, hpq.symm]
      · simp [c1, c2]
  rw [prod_congr rfl fun a _ => h1 a, prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have : univ.filter (fun a => a ∉ ({p, q} : Finset (Fin v))) = ({p, q} : Finset (Fin v))ᶜ := by ext a; simp
  rw [this, card_compl, Fintype.card_fin, card_pair hpq]

/-- **Rooted homomorphism counts.** -/
theorem rooted_hom_bound {H : SimpleGraph (Fin N)} {p0 : ℝ} (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) {p q : Fin v} (hpq : p ≠ q)
    (hN : 0 < N) (hv : 2 ≤ v) (E : Finset (Sym2 (Fin v))) (hE : ∀ e ∈ E, ¬e.IsDiag) (hr : s(p, q) ∉ E) :
    ∑ u, ∑ w, |((homR H E p q u w).card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ E.card| ≤
      E.card * ((N : ℝ) ^ (v - 1) * opNorm (adj H - p0 • of fun _ _ : Fin N => (1 : ℝ))) := by
  set σ : Fin N → Fin N → ℝ := fun u w =>
    if 0 ≤ ((homR H E p q u w).card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ E.card then 1 else -1 with hσ
  have hσ1 : ∀ u w, |σ u w| ≤ 1 := fun u w => by rw [hσ]; dsimp only; split_ifs <;> simp
  have habs : ∀ u w, |((homR H E p q u w).card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ E.card| =
      σ u w * (((homR H E p q u w).card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ E.card) := by
    intro u w
    rw [hσ]; dsimp only
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  have hfib : ∀ u w, ((homR H E p q u w).card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ E.card =
      ∑ ψ ∈ univ.filter (fun ψ : Fin v → Fin N => ψ p = u ∧ ψ q = w), ((∏ e ∈ E, adjE H ψ e) - p0 ^ E.card) := by
    intro u w
    rw [sum_sub_distrib, sum_const, card_two_fixed hpq, nsmul_eq_mul]
    push_cast
    congr 1
    have e : ∀ ψ : Fin v → Fin N, ∏ e ∈ E, adjE H ψ e = if ∀ e ∈ E, adjE H ψ e = 1 then 1 else 0 := by
      intro ψ
      split_ifs with h
      · exact prod_eq_one h
      · push Not at h
        obtain ⟨e, he, hne⟩ := h
        refine prod_eq_zero he ?_
        induction e using Sym2.ind with
        | _ a b =>
          rw [adjE_mk] at hne ⊢
          unfold adj at hne ⊢
          rw [Matrix.of_apply] at hne ⊢
          split_ifs at hne ⊢ with h
          · exact absurd rfl hne
          · rfl
    rw [sum_congr rfl fun ψ _ => e ψ, sum_boole, filter_filter]
    congr 2
    unfold homR
    refine filter_congr fun ψ _ => ?_
    exact and_assoc.symm
  have htot : ∑ u, ∑ w, |((homR H E p q u w).card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ E.card| =
      ∑ ψ : Fin v → Fin N, σ (ψ p) (ψ q) * ((∏ e ∈ E, adjE H ψ e) - p0 ^ E.card) := by
    set f : (Fin v → Fin N) → ℝ := fun ψ => σ (ψ p) (ψ q) * ((∏ e ∈ E, adjE H ψ e) - p0 ^ E.card) with hf
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun ψ : Fin v → Fin N => (ψ p, ψ q))
      (fun _ _ => mem_univ _) f, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    rw [habs, hfib, mul_sum]
    refine sum_congr ?_ fun ψ hψ => ?_
    · refine filter_congr fun ψ _ => ?_
      rw [Prod.mk.injEq]
    · obtain ⟨-, h⟩ := mem_filter.1 hψ
      obtain ⟨h2, h3⟩ := Prod.mk.injEq .. ▸ h
      rw [hf]; dsimp only; rw [h2, h3]
  rw [htot]
  exact (le_abs_self _).trans (telescope h0 h1 hpq hσ1 hN hv E hE hr)

/-- The maps with `p ↦ u`, `q ↦ w` which are not injective are few. -/
lemma card_noninj {p q : Fin v} (hpq : p ≠ q) (hv : 3 ≤ v) (u w : Fin N) (huw : u ≠ w) :
    (univ.filter fun ψ : Fin v → Fin N => ψ p = u ∧ ψ q = w ∧ ¬Function.Injective ψ).card ≤ v ^ 2 * N ^ (v - 3) := by
  set T : Fin v × Fin v → Finset (Fin v → Fin N) := fun ab => univ.filter fun ψ =>
    ψ p = u ∧ ψ q = w ∧ ab.1 ≠ ab.2 ∧ ab.2 ≠ p ∧ ab.2 ≠ q ∧ ψ ab.1 = ψ ab.2 with hT
  have hsub : (univ.filter fun ψ : Fin v → Fin N => ψ p = u ∧ ψ q = w ∧ ¬Function.Injective ψ) ⊆ univ.biUnion T := by
    intro ψ hψ
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hψ
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 h3
    have : ∃ a b : Fin v, a ≠ b ∧ b ≠ p ∧ b ≠ q ∧ ψ a = ψ b := by
      by_cases hb : b ≠ p ∧ b ≠ q
      · exact ⟨a, b, hne, hb.1, hb.2, hab⟩
      by_cases ha : a ≠ p ∧ a ≠ q
      · exact ⟨b, a, hne.symm, ha.1, ha.2, hab.symm⟩
      exfalso
      have ha' : a = p ∨ a = q := by tauto
      have hb' : b = p ∨ b = q := by tauto
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact hne rfl
      · exact huw (h1.symm.trans (hab.trans h2))
      · exact huw (h1.symm.trans (hab.symm.trans h2))
      · exact hne rfl
    obtain ⟨a, b, c1, c2, c3, c4⟩ := this
    exact mem_biUnion.2 ⟨(a, b), mem_univ _, mem_filter.2 ⟨mem_univ _, h1, h2, c1, c2, c3, c4⟩⟩
  have hbd : ∀ ab, (T ab).card ≤ N ^ (v - 3) := by
    rintro ⟨a, b⟩
    rcases (T (a, b)).eq_empty_or_nonempty with h | ⟨ψ0, h0⟩
    · rw [h]; simp
    obtain ⟨-, -, -, hab, hbp, hbq, -⟩ := mem_filter.1 h0
    set R : Finset (Fin v) := {p, q, b} with hR
    have hR3 : R.card = 3 := by
      rw [hR, card_insert_of_notMem, card_pair hbq.symm]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hpq, hbp.symm⟩
    have h1 : (T (a, b)).card ≤ (univ : Finset ({x // x ∉ R} → Fin N)).card := by
      refine card_le_card_of_injOn (fun ψ x => ψ x.1) (fun _ _ => mem_coe.2 (mem_univ _)) (fun ψ hψ ψ' hψ' h => ?_)
      obtain ⟨-, e1, e2, -, -, -, e3⟩ := mem_filter.1 (mem_coe.1 hψ)
      obtain ⟨-, f1, f2, -, -, -, f3⟩ := mem_filter.1 (mem_coe.1 hψ')
      have hout : ∀ x, x ∉ R → ψ x = ψ' x := fun x hx => congrFun h ⟨x, hx⟩
      have hpx : ψ p = ψ' p := e1.trans f1.symm
      have hqx : ψ q = ψ' q := e2.trans f2.symm
      funext x
      by_cases hx : x ∈ R
      swap
      · exact hout x hx
      rw [hR, mem_insert, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hpx
      · exact hqx
      · rw [← e3, ← f3]
        by_cases ha : a ∈ R
        swap
        · exact hout a ha
        rw [hR, mem_insert, mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hpx
        · exact hqx
        · exact absurd rfl hab
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, hR3] at h1
    exact h1
  refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum fun ab _ => hbd ab).trans_eq ?_))
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, sq]

/-- **The injective rooted counts** are on average `N^(v-2) p^(e-1)`. -/
theorem rt_sum_bound {M : SimpleGraph (Fin v)} {H : SimpleGraph (Fin N)} {p0 : ℝ} (h0 : 0 ≤ p0) (h1 : p0 ≤ 1)
    {p q : Fin v} (hpq : M.Adj p q) (hedges : M.edgeFinset.card = v) (hN : 0 < N) (hv : 3 ≤ v) :
    ∑ u, ∑ w, (if u = w then 0 else |((rt M p q H u w).card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ (v - 1)|) ≤
      (v : ℝ) * ((N : ℝ) ^ (v - 1) * opNorm (adj H - p0 • of fun _ _ : Fin N => (1 : ℝ))) +
        (v : ℝ) ^ 2 * (N : ℝ) ^ (v - 1) := by
  set E := M.edgeFinset.erase s(p, q) with hEdef
  have hEc : E.card = v - 1 := by
    rw [hEdef, card_erase_of_mem (SimpleGraph.mem_edgeFinset.2 hpq), hedges]
  have hEd : ∀ e ∈ E, ¬e.IsDiag := fun e he =>
    M.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 (mem_erase.1 he).2)
  have hh := rooted_hom_bound (H := H) h0 h1 hpq.ne hN (by omega) E hEd (notMem_erase _ _)
  rw [hEc] at hh
  have hadj : ∀ (ψ : Fin v → Fin N) a b, adj H (ψ a) (ψ b) = 1 ↔ H.Adj (ψ a) (ψ b) := by
    intro ψ a b
    unfold adj
    rw [Matrix.of_apply]
    split_ifs with h <;> simp [h]
  have hmem : ∀ (ψ : Fin v → Fin N), (∀ e ∈ E, adjE H ψ e = 1) ↔
      ∀ a b, M.Adj a b → s(a, b) ≠ s(p, q) → H.Adj (ψ a) (ψ b) := by
    intro ψ
    constructor
    · intro h a b hab hne
      have := h s(a, b) (mem_erase.2 ⟨hne, SimpleGraph.mem_edgeFinset.2 hab⟩)
      rwa [adjE_mk, hadj] at this
    · intro h e he
      obtain ⟨h2, h3⟩ := mem_erase.1 he
      induction e using Sym2.ind with
      | _ a b =>
        rw [adjE_mk, hadj]
        exact h a b (SimpleGraph.mem_edgeFinset.1 h3) h2
  have hdiff : ∀ u w, u ≠ w → |((rt M p q H u w).card : ℝ) - ((homR H E p q u w).card : ℝ)| ≤
      (v : ℝ) ^ 2 * (N : ℝ) ^ (v - 3) := by
    intro u w huw
    have hsub : ((rt M p q H u w).map ⟨fun φ : Fin v ↪ Fin N => (φ : Fin v → Fin N), DFunLike.coe_injective⟩) =
        (homR H E p q u w).filter Function.Injective := by
      ext ψ
      rw [mem_map, mem_filter]
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 hφ
        exact ⟨mem_filter.2 ⟨mem_univ _, a1, a2, (hmem _).2 a3⟩, φ.injective⟩
      · rintro ⟨hψ, hinj⟩
        obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 hψ
        exact ⟨⟨ψ, hinj⟩, mem_filter.2 ⟨mem_univ _, a1, a2, (hmem ψ).1 a3⟩, rfl⟩
    have h2 : (rt M p q H u w).card = ((homR H E p q u w).filter Function.Injective).card := by
      rw [← hsub, card_map]
    have h3 := card_filter_add_card_filter_not (s := homR H E p q u w) Function.Injective
    have h4 : ((homR H E p q u w).filter fun ψ => ¬Function.Injective ψ).card ≤ v ^ 2 * N ^ (v - 3) := by
      refine le_trans (card_le_card fun ψ hψ => ?_) (card_noninj hpq.ne hv u w huw)
      obtain ⟨h5, h6⟩ := mem_filter.1 hψ
      obtain ⟨-, a1, a2, -⟩ := mem_filter.1 h5
      exact mem_filter.2 ⟨mem_univ _, a1, a2, h6⟩
    rw [h2, ← h3]
    push_cast
    rw [sub_add_cancel_left, abs_neg, Nat.abs_cast]
    exact_mod_cast h4
  have hpt : ∀ u w, (if u = w then 0 else |((rt M p q H u w).card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ (v - 1)|) ≤
      |((homR H E p q u w).card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ (v - 1)| + (v : ℝ) ^ 2 * (N : ℝ) ^ (v - 3) := by
    intro u w
    split_ifs with h
    · positivity
    · have := abs_sub_le ((rt M p q H u w).card : ℝ) ((homR H E p q u w).card : ℝ) ((N : ℝ) ^ (v - 2) * p0 ^ (v - 1))
      linarith [hdiff u w h]
  refine (sum_le_sum fun u _ => sum_le_sum fun w _ => hpt u w).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : (N : ℝ) * ((N : ℝ) * ((v : ℝ) ^ 2 * (N : ℝ) ^ (v - 3))) = (v : ℝ) ^ 2 * (N : ℝ) ^ (v - 1) := by
    have : (N : ℝ) ^ (v - 1) = (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ (v - 3)) := by
      rw [← pow_succ', ← pow_succ']; congr 1; omega
    rw [this]; ring
  rw [e1]
  refine add_le_add (hh.trans ?_) le_rfl
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (opNorm_nonneg _))
  exact_mod_cast Nat.sub_le v 1

/-! ## One step of an alternating walk -/

/-- A function of the step `r`, summed over all walks of a biregular alternating system. -/
lemma walk_sum (X : ℕ → Matrix (Fin N) (Fin N) ℝ) (h : ℕ → ℝ) (hrow : ∀ i u, ∑ w, X i u w = h i)
    (hcol : ∀ i w, ∑ u, X i u w = h i) (f : Fin N → Fin N → ℝ) : ∀ (n i : ℕ) (r : Fin (n + 1)),
    h (i + r) * ∑ x, ∑ y, ∑ z : Fin n → Fin N, pe X n i x z y * f (cyc x z y r.castSucc) (cyc x z y r.succ) =
      (∏ j ∈ range (n + 1), h (i + j)) * ∑ u, ∑ w, X (i + r) u w * f u w := by
  have htot : ∀ (n i : ℕ) (x : Fin N), ∑ y, ∑ z : Fin n → Fin N, pe X n i x z y = ∏ j ∈ range (n + 1), h (i + j) := by
    intro n
    induction n with
    | zero => intro i x; simp [pe, hrow]
    | succ n ih =>
      intro i x
      have e : ∀ y, ∑ z : Fin (n + 1) → Fin N, pe X (n + 1) i x z y =
          ∑ a, X i x a * ∑ z : Fin n → Fin N, pe X n (i + 1) a z y := by
        intro y
        rw [Switch.sum_cons]
        simp only [pe_cons, ← mul_sum]
      rw [sum_congr rfl fun y _ => e y, sum_comm]
      simp only [← mul_sum, ih]
      rw [← sum_mul, hrow, prod_range_succ' _ (n + 1), mul_comm]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      congr 1; omega
  have hcyc : ∀ (n : ℕ) (x a y : Fin N) (z : Fin n → Fin N),
      cyc x (Fin.cons a z : Fin (n + 1) → Fin N) y = Fin.cons x (cyc a z y) := by
    intro n x a y z
    unfold cyc
    rw [← Fin.cons_snoc_eq_snoc_cons]
  intro n
  induction n with
  | zero =>
    intro i r
    have hr : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    subst hr
    have e : ∀ x y : Fin N, ∑ z : Fin 0 → Fin N, pe X 0 i x z y * f (cyc x z y (0 : Fin 1).castSucc)
        (cyc x z y (0 : Fin 1).succ) = X i x y * f x y := by
      intro x y
      rw [Fintype.sum_unique]
      rfl
    simp only [e, Fin.val_zero, add_zero]
    rw [prod_range_one, add_zero]
  | succ n ih =>
    intro i r
    have e : ∑ x, ∑ y, ∑ z : Fin (n + 1) → Fin N, pe X (n + 1) i x z y * f (cyc x z y r.castSucc) (cyc x z y r.succ) =
        ∑ x, ∑ a, ∑ y, ∑ z : Fin n → Fin N, X i x a * pe X n (i + 1) a z y *
          f ((Fin.cons x (cyc a z y) : Fin (n + 3) → Fin N) r.castSucc)
            ((Fin.cons x (cyc a z y) : Fin (n + 3) → Fin N) r.succ) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm (s := univ) (t := univ) (f := fun a y => ∑ z : Fin n → Fin N, _)]
      refine sum_congr rfl fun y _ => ?_
      rw [Switch.sum_cons]
      refine sum_congr rfl fun a _ => sum_congr rfl fun z _ => ?_
      rw [pe_cons, hcyc]
    rw [e]
    induction r using Fin.cases with
    | zero =>
      have e2 : ∀ x a : Fin N, ∑ y, ∑ z : Fin n → Fin N, X i x a * pe X n (i + 1) a z y *
          f ((Fin.cons x (cyc a z y) : Fin (n + 3) → Fin N) (0 : Fin (n + 2)).castSucc)
            ((Fin.cons x (cyc a z y) : Fin (n + 3) → Fin N) (0 : Fin (n + 2)).succ) =
          (X i x a * f x a) * ∏ j ∈ range (n + 1), h (i + 1 + j) := by
        intro x a
        have e3 : ∀ (y : Fin N) (z : Fin n → Fin N), X i x a * pe X n (i + 1) a z y *
            f ((Fin.cons x (cyc a z y) : Fin (n + 3) → Fin N) (0 : Fin (n + 2)).castSucc)
              ((Fin.cons x (cyc a z y) : Fin (n + 3) → Fin N) (0 : Fin (n + 2)).succ) =
            (X i x a * f x a) * pe X n (i + 1) a z y := by
          intro y z
          rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, cyc_zero]; ring
        simp only [e3, ← mul_sum]
        rw [htot]
      simp only [e2, ← sum_mul]
      rw [Fin.val_zero, add_zero, prod_range_succ' _ (n + 1), add_zero]
      have e4 : ∏ j ∈ range (n + 1), h (i + (j + 1)) = ∏ j ∈ range (n + 1), h (i + 1 + j) :=
        prod_congr rfl fun j _ => by congr 1; omega
      rw [e4]; ring
    | succ r =>
      have e2 : ∀ x a y : Fin N, ∀ z : Fin n → Fin N, X i x a * pe X n (i + 1) a z y *
          f ((Fin.cons x (cyc a z y) : Fin (n + 3) → Fin N) r.succ.castSucc)
            ((Fin.cons x (cyc a z y) : Fin (n + 3) → Fin N) r.succ.succ) =
          X i x a * (pe X n (i + 1) a z y * f (cyc a z y r.castSucc) (cyc a z y r.succ)) := by
        intro x a y z
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]; ring
      simp only [e2, ← mul_sum]
      rw [sum_comm]
      simp only [← sum_mul, hcol]
      rw [← mul_sum]
      have h1 := ih (i + 1) r
      have e5 : i + (r.succ : ℕ) = i + 1 + r := by rw [Fin.val_succ]; omega
      rw [e5, mul_left_comm, h1, prod_range_succ' _ (n + 1), add_zero]
      have e4 : ∏ j ∈ range (n + 1), h (i + (j + 1)) = ∏ j ∈ range (n + 1), h (i + 1 + j) :=
        prod_congr rfl fun j _ => by congr 1; omega
      rw [e4]; ring

end

end DenseHost.Motifs
