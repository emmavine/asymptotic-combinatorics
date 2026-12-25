module

public import BoundedDegree.Local.Cleaning.Switching
public import BoundedDegree.Local.Cleaning.Degrees

@[expose] public section

/-!
# Invariant laws on regular graphs and their centred moments (Lemmas II.1–II.3)
-/

namespace BoundedDegree.Local

open Finset BoundedDegree
open scoped Classical

noncomputable section

variable {N k : ℕ}

/-- A relabelling invariant positive weight on the `k`-regular graphs. -/
structure Law (N k : ℕ) where
  w : SimpleGraph (Fin N) → ℝ
  pos : ∀ A, 0 < w A
  inv : ∀ (σ : Equiv.Perm (Fin N)) (A : SimpleGraph (Fin N)), w (A.comap σ) = w A
  ne : (regs N k).Nonempty
  hN : 8 ≤ N
  hk : 1 ≤ k
  hk2 : 2 * k ≤ N - 1

namespace Law

variable (W : Law N k)

def Z : ℝ := ∑ A ∈ regs N k, W.w A

/-- Expectation. -/
def Ex (f : SimpleGraph (Fin N) → ℝ) : ℝ := (∑ A ∈ regs N k, W.w A * f A) / W.Z

/-- The edge density `π_*`. -/
def p (_ : Law N k) : ℝ := k / ((N - 1 : ℕ) : ℝ)

lemma Z_pos : 0 < W.Z := sum_pos (fun A _ => W.pos A) W.ne

lemma cast_N1 (W : Law N k) : ((N - 1 : ℕ) : ℝ) = N - 1 := by
  have := W.hN
  rw [Nat.cast_sub (by omega)]; simp

lemma N8 (W : Law N k) : (8 : ℝ) ≤ N := by exact_mod_cast W.hN

lemma N1_pos (W : Law N k) : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
  rw [W.cast_N1]; linarith [W.N8]

lemma p_pos : 0 < W.p := by
  have : (0 : ℝ) < k := by exact_mod_cast W.hk
  exact div_pos this W.N1_pos

lemma p_le : W.p ≤ 1 / 2 := by
  rw [p, div_le_iff₀ W.N1_pos]
  have : (2 : ℝ) * k ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast W.hk2
  linarith

lemma Ex_add (f g : SimpleGraph (Fin N) → ℝ) : W.Ex (fun A => f A + g A) = W.Ex f + W.Ex g := by
  simp only [Ex, mul_add, sum_add_distrib, add_div]

lemma Ex_sub (f g : SimpleGraph (Fin N) → ℝ) : W.Ex (fun A => f A - g A) = W.Ex f - W.Ex g := by
  simp only [Ex, mul_sub, sum_sub_distrib, sub_div]

lemma Ex_const_mul (c : ℝ) (f : SimpleGraph (Fin N) → ℝ) : W.Ex (fun A => c * f A) = c * W.Ex f := by
  simp only [Ex, mul_left_comm _ c, ← mul_sum, mul_div_assoc]

lemma Ex_sum {α : Type*} (s : Finset α) (f : α → SimpleGraph (Fin N) → ℝ) :
    W.Ex (fun A => ∑ i ∈ s, f i A) = ∑ i ∈ s, W.Ex (f i) := by
  simp only [Ex, mul_sum]
  rw [sum_comm, sum_div]

lemma Ex_const (c : ℝ) : W.Ex (fun _ => c) = c := by
  unfold Ex
  rw [← sum_mul, mul_comm]
  exact mul_div_cancel_right₀ c W.Z_pos.ne'

lemma Ex_mono {f g : SimpleGraph (Fin N) → ℝ} (h : ∀ A ∈ regs N k, f A ≤ g A) : W.Ex f ≤ W.Ex g :=
  div_le_div_of_nonneg_right (sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (h A hA) (W.pos A).le)
    W.Z_pos.le

lemma Ex_congr {f g : SimpleGraph (Fin N) → ℝ} (h : ∀ A ∈ regs N k, f A = g A) : W.Ex f = W.Ex g := by
  unfold Ex
  rw [sum_congr rfl fun A hA => by rw [h A hA]]

lemma abs_Ex_le (f : SimpleGraph (Fin N) → ℝ) : |W.Ex f| ≤ W.Ex (fun A => |f A|) := by
  unfold Ex
  rw [abs_div, abs_of_pos W.Z_pos]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) W.Z_pos.le
  exact sum_congr rfl fun A _ => by rw [abs_mul, abs_of_pos (W.pos A)]

lemma regs_comap {A : SimpleGraph (Fin N)} (hA : A ∈ regs N k) (σ : Equiv.Perm (Fin N)) :
    A.comap σ ∈ regs N k := by
  rw [mem_regs, isRegular_iff_nb] at hA ⊢
  intro v
  rw [← hA (σ v)]
  refine card_bij' (fun u _ => σ u) (fun u _ => σ.symm u) ?_ ?_ (fun u _ => σ.symm_apply_apply u)
    (fun u _ => σ.apply_symm_apply u)
  · intro u hu
    have := mem_nb.1 hu
    exact mem_nb.2 this
  · intro u hu
    refine mem_nb.2 ?_
    show A.Adj (σ v) (σ (σ.symm u))
    rw [σ.apply_symm_apply]; exact mem_nb.1 hu

/-- **Invariance.** -/
lemma Ex_comap (σ : Equiv.Perm (Fin N)) (f : SimpleGraph (Fin N) → ℝ) :
    W.Ex f = W.Ex (fun A => f (A.comap σ)) := by
  unfold Ex
  congr 1
  have back : ∀ A : SimpleGraph (Fin N), (A.comap σ.symm).comap σ = A := fun A => by
    ext a b; simp
  have back' : ∀ A : SimpleGraph (Fin N), (A.comap σ).comap σ.symm = A := fun A => by
    ext a b; simp
  refine sum_bij' (fun A _ => A.comap σ.symm) (fun A _ => A.comap σ) (fun A hA => regs_comap hA _)
    (fun A hA => regs_comap hA _) (fun A _ => back A) (fun A _ => back' A) fun A _ => ?_
  rw [W.inv]
  simp only [back]

/-! ## Centred indicators -/

def ind (A : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) : ℝ := if e ∈ A.edgeSet then 1 else 0

def Y (A : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) : ℝ := ind A e - W.p

def Yp (A : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) : ℝ := ∏ e ∈ E, W.Y A e

/-- The normalised centred moment of the edge set `E`. -/
def M (E : Finset (Sym2 (Fin N))) : ℝ := W.Ex (fun A => W.Yp A E) / W.p ^ E.card

/-- All the pairs of `E` are pairs of distinct vertices. -/
def ND (E : Finset (Sym2 (Fin N))) : Prop := ∀ e ∈ E, ¬e.IsDiag

lemma Ex_Yp (E : Finset (Sym2 (Fin N))) : W.Ex (fun A => W.Yp A E) = W.p ^ E.card * W.M E := by
  unfold M
  rw [mul_div_cancel₀ _ (pow_ne_zero _ W.p_pos.ne')]

lemma M_empty : W.M ∅ = 1 := by
  simp [M, Yp, W.Ex_const]

lemma ind_nonneg (A : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) : 0 ≤ ind A e := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (A : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) : ind A e ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma abs_Y_le (A : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) : |W.Y A e| ≤ ind A e + W.p := by
  have h := ind_nonneg A e
  have := W.p_pos
  unfold Y
  rw [abs_le]; constructor <;> linarith

lemma ind_comap (σ : Equiv.Perm (Fin N)) (A : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) :
    ind (A.comap σ) e = ind A (e.map σ) := by
  unfold ind
  induction e using Sym2.ind with
  | _ a b => exact if_congr Iff.rfl rfl rfl

lemma Yp_comap (σ : Equiv.Perm (Fin N)) (A : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) :
    W.Yp (A.comap σ) E = W.Yp A (E.image (Sym2.map σ)) := by
  unfold Yp
  rw [prod_image fun a _ b _ h => Sym2.map.injective σ.injective h]
  exact prod_congr rfl fun e _ => by rw [Y, Y, ind_comap]

/-- Moments are invariant under relabelling. -/
lemma M_image (σ : Equiv.Perm (Fin N)) (E : Finset (Sym2 (Fin N))) : W.M (E.image (Sym2.map σ)) = W.M E := by
  unfold M
  rw [card_image_of_injective _ (Sym2.map.injective σ.injective), W.Ex_comap σ (fun A => W.Yp A E)]
  simp only [Yp_comap]

lemma Yp_insert {e : Sym2 (Fin N)} {E : Finset (Sym2 (Fin N))} (h : e ∉ E) (A : SimpleGraph (Fin N)) :
    W.Yp A (insert e E) = W.Y A e * W.Yp A E := prod_insert h

lemma Y_sq (A : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) :
    W.Y A e * W.Y A e = (1 - 2 * W.p) * W.Y A e + W.p * (1 - W.p) := by
  unfold Y ind; split_ifs <;> ring

/-- The rows of `Y` have sum zero. -/
lemma row_sum {A : SimpleGraph (Fin N)} (hA : A ∈ regs N k) (x : Fin N) :
    ∑ z ∈ univ.erase x, W.Y A s(x, z) = 0 := by
  unfold Y
  have h1 : ∑ z ∈ univ.erase x, ind A s(x, z) = k := by
    unfold ind
    simp only [SimpleGraph.mem_edgeSet]
    rw [sum_boole]
    have e : (univ.erase x).filter (A.Adj x) = nb A x := by
      ext z
      rw [mem_filter, mem_erase, mem_nb]
      exact ⟨fun h => h.2, fun h => ⟨⟨h.ne', mem_univ _⟩, h⟩⟩
    rw [e, isRegular_iff_nb.1 (mem_regs.1 hA) x]
  rw [sum_sub_distrib, h1, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul, p, mul_div_cancel₀ _ W.N1_pos.ne', sub_self]

/-- `Y` has total sum zero. -/
lemma total_sum {A : SimpleGraph (Fin N)} (hA : A ∈ regs N k) : ∑ e ∈ Ed N, W.Y A e = 0 := by
  unfold Y
  have h1 : ∑ e ∈ Ed N, ind A e = A.edgeFinset.card := by
    unfold ind
    rw [sum_boole]
    congr 2
    ext e
    rw [mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    exact SimpleGraph.edgeFinset_mono (le_top : A ≤ ⊤) (SimpleGraph.mem_edgeFinset.2 h)
  have h2 : (A.edgeFinset.card : ℝ) * 2 = N * k := by
    have := A.sum_degrees_eq_twice_card_edges
    simp only [← nb_card_eq_degree, isRegular_iff_nb.1 (mem_regs.1 hA), sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] at this
    have : A.edgeFinset.card * 2 = N * k := by omega
    exact_mod_cast this
  have h3 : ((Ed N).card : ℝ) * 2 = N * (N - 1) := by
    have : ((Ed N).card : ℝ) * 2 = N * ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (card_Ed_two (N := N))
    rwa [W.cast_N1] at this
  have h4 : W.p * (N - 1) = k := by
    rw [p, ← W.cast_N1, div_mul_cancel₀ _ W.N1_pos.ne']
  rw [sum_sub_distrib, h1, sum_const, nsmul_eq_mul]
  have : ((Ed N).card : ℝ) * W.p * 2 = A.edgeFinset.card * 2 := by
    rw [mul_right_comm, h3, h2, ← h4]; ring
  linarith

/-! ## Lemma II.1 -/

lemma edNe {u v : Fin N} (h : s(u, v) ∈ Ed N) : u ≠ v := by
  rw [Ed, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h
  exact h.ne

lemma edMem {u v : Fin N} (h : u ≠ v) : s(u, v) ∈ Ed N := by
  rw [Ed, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact h

lemma exists_perm {n : ℕ} (f g : Fin n → Fin N) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, σ (f i) = g i := by
  obtain ⟨σ, h⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨σ, h⟩

lemma inj3 {a b c : Fin N} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Function.Injective ![a, b, c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢
  all_goals first | exact absurd h ‹_› | exact absurd h.symm ‹_›

lemma inj4 {a b c d : Fin N} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢
  all_goals first | exact absurd h ‹_› | exact absurd h.symm ‹_›

lemma one_edge (e : Sym2 (Fin N)) (he : ¬e.IsDiag) : W.M {e} = 0 := by
  have same : ∀ f ∈ Ed N, W.M {f} = W.M {e} := by
    intro f hf
    induction e using Sym2.ind with
    | _ a b =>
      induction f using Sym2.ind with
      | _ c d =>
        have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.2 h)
        have hcd : c ≠ d := edNe hf
        have inj2 : ∀ u v : Fin N, u ≠ v → Function.Injective ![u, v] := fun u v h i j e => by
          fin_cases i <;> fin_cases j <;> simp at e ⊢
          exacts [h e, h e.symm]
        obtain ⟨σ, hσ⟩ := exists_perm ![a, b] ![c, d] (inj2 _ _ hab) (inj2 _ _ hcd)
        have h0 : σ a = c := hσ 0
        have h1 : σ b = d := hσ 1
        rw [← W.M_image σ {s(a, b)}, image_singleton, Sym2.map_mk, h0, h1]
  have tot : ∑ f ∈ Ed N, W.Ex (fun A => W.Yp A {f}) = 0 := by
    rw [← W.Ex_sum, ← W.Ex_const 0]
    refine W.Ex_congr fun A hA => ?_
    simp only [Yp, prod_singleton]
    exact W.total_sum hA
  have : ∑ f ∈ Ed N, W.Ex (fun A => W.Yp A {f}) = (Ed N).card * (W.p * W.M {e}) := by
    rw [sum_congr rfl fun f hf => by rw [W.Ex_Yp, card_singleton, pow_one, same f hf], sum_const, nsmul_eq_mul]
  rw [this] at tot
  have c0 : ((Ed N).card : ℝ) ≠ 0 := by
    induction e using Sym2.ind with
    | _ a b =>
      have : s(a, b) ∈ Ed N := edMem (fun h => he (Sym2.mk_isDiag_iff.2 h))
      exact_mod_cast (card_pos.2 ⟨_, this⟩).ne'
  rcases mul_eq_zero.1 tot with h | h
  · exact absurd h c0
  · exact (mul_eq_zero.1 h).resolve_left W.p_pos.ne'

lemma Ex_Y (e : Sym2 (Fin N)) (he : ¬e.IsDiag) : W.Ex (fun A => W.Y A e) = 0 := by
  have := W.Ex_Yp {e}
  rw [W.one_edge e he, mul_zero] at this
  simpa [Yp] using this

lemma Ex_Ysq (e : Sym2 (Fin N)) (he : ¬e.IsDiag) :
    W.Ex (fun A => W.Y A e * W.Y A e) = W.p * (1 - W.p) := by
  simp only [Y_sq]
  rw [W.Ex_add, W.Ex_const_mul, W.Ex_Y e he, W.Ex_const, mul_zero, zero_add]

/-- The covariance of two adjacent pairs. -/
lemma cov_adj {x y z : Fin N} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    W.Ex (fun A => W.Y A s(x, y) * W.Y A s(x, z)) * (N - 2) = -(W.p * (1 - W.p)) := by
  have same : ∀ u ∈ (univ.erase x).erase y, W.Ex (fun A => W.Y A s(x, y) * W.Y A s(x, u))
      = W.Ex (fun A => W.Y A s(x, y) * W.Y A s(x, z)) := by
    intro u hu
    rw [mem_erase, mem_erase] at hu
    obtain ⟨σ, hσ⟩ := exists_perm ![x, y, z] ![x, y, u] (inj3 hxy hxz hyz) (inj3 hxy hu.2.1.symm hu.1.symm)
    have h0 : σ x = x := hσ 0
    have h1 : σ y = y := hσ 1
    have h2 : σ z = u := hσ 2
    conv_rhs => rw [W.Ex_comap σ]
    refine W.Ex_congr fun A _ => ?_
    simp only [Y, ind_comap, Sym2.map_mk, h0, h1, h2]
  have tot : W.Ex (fun A => W.Y A s(x, y) * ∑ u ∈ univ.erase x, W.Y A s(x, u)) = 0 := by
    rw [← W.Ex_const 0]
    exact W.Ex_congr fun A hA => by rw [W.row_sum hA, mul_zero]
  simp only [mul_sum] at tot
  rw [W.Ex_sum, ← add_sum_erase _ _ (mem_erase.2 ⟨hxy.symm, mem_univ y⟩), sum_congr rfl same, sum_const,
    card_erase_of_mem (mem_erase.2 ⟨hxy.symm, mem_univ y⟩), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, nsmul_eq_mul,
    W.Ex_Ysq _ (fun h => hxy (Sym2.mk_isDiag_iff.1 h))] at tot
  have c : ((N - 1 - 1 : ℕ) : ℝ) = N - 2 := by
    have := W.hN
    rw [show N - 1 - 1 = N - 2 by omega, Nat.cast_sub (by omega)]; simp
  rw [c] at tot
  linear_combination tot

/-- The covariance of two disjoint pairs. -/
lemma cov_disj {x y z t : Fin N} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ t) (h4 : y ≠ z) (h5 : y ≠ t)
    (h6 : z ≠ t) :
    W.Ex (fun A => W.Y A s(x, y) * W.Y A s(z, t)) * ((N - 2) * (N - 3)) = 2 * (W.p * (1 - W.p)) := by
  set c := W.Ex (fun A => W.Y A s(x, y) * W.Y A s(z, t)) with hc
  set R := (univ.erase x).erase y with hR
  have hRm : ∀ u, u ∈ R ↔ u ≠ y ∧ u ≠ x := by
    intro u; simp [hR]
  have cR : R.card = N - 2 := by
    rw [hR, card_erase_of_mem (mem_erase.2 ⟨h1.symm, mem_univ y⟩), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    omega
  -- the three kinds of pairs
  set DP := R.powersetCard 2 with hDP
  set f1 : Fin N → Sym2 (Fin N) := fun u => s(x, u) with hf1
  set f2 : Fin N → Sym2 (Fin N) := fun u => s(y, u) with hf2
  have dec : Ed N = insert s(x, y) ((R.image f1) ∪ (R.image f2) ∪ (Ed N).filter (fun e => x ∉ e ∧ y ∉ e)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_insert, mem_union, mem_union, mem_image, mem_image, mem_filter]
      constructor
      · intro h
        have hab := edNe h
        by_cases ax : a = x
        · subst ax
          by_cases bpy : b = y
          · exact Or.inl (by rw [bpy])
          exact Or.inr (Or.inl (Or.inl ⟨b, (hRm b).2 ⟨bpy, hab.symm⟩, rfl⟩))
        by_cases bx : b = x
        · subst bx
          by_cases apy : a = y
          · exact Or.inl (by rw [apy, Sym2.eq_swap])
          exact Or.inr (Or.inl (Or.inl ⟨a, (hRm a).2 ⟨apy, ax⟩, Sym2.eq_swap⟩))
        by_cases ay : a = y
        · subst ay
          exact Or.inr (Or.inl (Or.inr ⟨b, (hRm b).2 ⟨hab.symm, bx⟩, rfl⟩))
        by_cases bpy : b = y
        · subst bpy
          exact Or.inr (Or.inl (Or.inr ⟨a, (hRm a).2 ⟨hab, ax⟩, Sym2.eq_swap⟩))
        refine Or.inr (Or.inr ⟨h, ?_, ?_⟩)
        · rw [Sym2.mem_iff, not_or]; exact ⟨Ne.symm ax, Ne.symm bx⟩
        · rw [Sym2.mem_iff, not_or]; exact ⟨Ne.symm ay, Ne.symm bpy⟩
      · rintro (h | (⟨u, hu, h⟩ | ⟨u, hu, h⟩) | h)
        · rw [h]; exact edMem h1
        · rw [← h]; exact edMem ((hRm u).1 hu).2.symm
        · rw [← h]; exact edMem ((hRm u).1 hu).1.symm
        · exact h.1
  set D := (Ed N).filter (fun e => x ∉ e ∧ y ∉ e) with hD
  have n1 : s(x, y) ∉ (R.image f1) ∪ (R.image f2) ∪ D := by
    rw [mem_union, mem_union, not_or, not_or, mem_image, mem_image]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨u, hu, e⟩
      exact ((hRm u).1 hu).1 (Sym2.congr_right.1 e)
    · rintro ⟨u, hu, e⟩
      rcases Sym2.eq_iff.1 e with ⟨a, _⟩ | ⟨_, b⟩
      · exact h1 a.symm
      · exact ((hRm u).1 hu).2 b
    · intro h
      exact (mem_filter.1 h).2.1 (Sym2.mem_mk_left _ _)
  have d12 : Disjoint (R.image f1) (R.image f2) := by
    rw [disjoint_left]
    rintro e a b
    obtain ⟨u, hu, rfl⟩ := mem_image.1 a
    obtain ⟨v, hv, e⟩ := mem_image.1 b
    rcases Sym2.eq_iff.1 e with ⟨a, _⟩ | ⟨a, _⟩
    · exact h1 a.symm
    · exact ((hRm u).1 hu).1 a.symm
  have d3 : Disjoint (R.image f1 ∪ R.image f2) D := by
    rw [disjoint_left]
    intro e a b
    have b' := (mem_filter.1 b).2
    rcases mem_union.1 a with a | a <;> obtain ⟨u, _, rfl⟩ := mem_image.1 a
    · exact b'.1 (Sym2.mem_mk_left _ _)
    · exact b'.2 (Sym2.mem_mk_left _ _)
  have cD : (D.card : ℝ) * 2 = (N - 2) * (N - 3) := by
    have h := card_Ed_two (N := N)
    have e := congrArg card dec
    rw [card_insert_of_notMem n1, card_union_of_disjoint d3, card_union_of_disjoint d12,
      card_image_of_injective _ (fun a b h => Sym2.congr_right.1 h),
      card_image_of_injective _ (fun a b h => Sym2.congr_right.1 h), cR] at e
    have h8 := W.hN
    have hh : ((Ed N).card : ℝ) * 2 = N * (N - 1) := by
      have : ((Ed N).card : ℝ) * 2 = N * ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h
      rwa [W.cast_N1] at this
    have ee : ((Ed N).card : ℝ) = ((N - 2 : ℕ) : ℝ) + ((N - 2 : ℕ) : ℝ) + D.card + 1 := by exact_mod_cast e
    have e2 : ((N - 2 : ℕ) : ℝ) = N - 2 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [ee, e2] at hh
    linear_combination hh
  have sameD : ∀ e ∈ D, W.Ex (fun A => W.Y A s(x, y) * W.Y A e) = c := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [hD, mem_filter, Sym2.mem_iff, Sym2.mem_iff, not_or, not_or] at he
      obtain ⟨hab, ⟨xa, xb⟩, ya, yb⟩ := he
      have hab := edNe hab
      obtain ⟨σ, hσ⟩ := exists_perm ![x, y, z, t] ![x, y, a, b] (inj4 h1 h2 h3 h4 h5 h6)
        (inj4 h1 xa xb ya yb hab)
      have s0 : σ x = x := hσ 0
      have s1 : σ y = y := hσ 1
      have s2 : σ z = a := hσ 2
      have s3 : σ t = b := hσ 3
      rw [hc]
      conv_rhs => rw [W.Ex_comap σ]
      refine W.Ex_congr fun A _ => ?_
      simp only [Y, ind_comap, Sym2.map_mk, s0, s1, s2, s3]
  have adj1 : ∀ u ∈ R, W.Ex (fun A => W.Y A s(x, y) * W.Y A (f1 u)) * (N - 2) = -(W.p * (1 - W.p)) := by
    intro u hu
    exact W.cov_adj h1 ((hRm u).1 hu).2.symm ((hRm u).1 hu).1.symm
  have adj2 : ∀ u ∈ R, W.Ex (fun A => W.Y A s(x, y) * W.Y A (f2 u)) * (N - 2) = -(W.p * (1 - W.p)) := by
    intro u hu
    have := W.cov_adj h1.symm ((hRm u).1 hu).1.symm ((hRm u).1 hu).2.symm
    rw [show s(y, x) = s(x, y) from Sym2.eq_swap] at this
    exact this
  have tot : W.Ex (fun A => W.Y A s(x, y) * ∑ e ∈ Ed N, W.Y A e) = 0 := by
    rw [← W.Ex_const 0]
    exact W.Ex_congr fun A hA => by rw [W.total_sum hA, mul_zero]
  simp only [mul_sum] at tot
  rw [W.Ex_sum, dec, sum_insert n1, sum_union d3, sum_union d12,
    sum_image (fun a _ b _ h => Sym2.congr_right.1 h), sum_image (fun a _ b _ h => Sym2.congr_right.1 h),
    W.Ex_Ysq _ (fun h => h1 (Sym2.mk_isDiag_iff.1 h)), sum_congr rfl sameD, sum_const, nsmul_eq_mul] at tot
  have S1 : (∑ u ∈ R, W.Ex (fun A => W.Y A s(x, y) * W.Y A (f1 u))) * (N - 2) = (N - 2) * -(W.p * (1 - W.p)) := by
    rw [sum_mul, sum_congr rfl adj1, sum_const, cR, nsmul_eq_mul]
    have := W.hN
    rw [Nat.cast_sub (by omega)]; simp
  have S2 : (∑ u ∈ R, W.Ex (fun A => W.Y A s(x, y) * W.Y A (f2 u))) * (N - 2) = (N - 2) * -(W.p * (1 - W.p)) := by
    rw [sum_mul, sum_congr rfl adj2, sum_const, cR, nsmul_eq_mul]
    have := W.hN
    rw [Nat.cast_sub (by omega)]; simp
  have N2 : (N : ℝ) - 2 ≠ 0 := by linarith [W.N8]
  have e1 : (∑ u ∈ R, W.Ex (fun A => W.Y A s(x, y) * W.Y A (f1 u))) = -(W.p * (1 - W.p)) :=
    mul_right_cancel₀ N2 (by rw [S1]; ring)
  have e2 : (∑ u ∈ R, W.Ex (fun A => W.Y A s(x, y) * W.Y A (f2 u))) = -(W.p * (1 - W.p)) :=
    mul_right_cancel₀ N2 (by rw [S2]; ring)
  rw [e1, e2] at tot
  linear_combination 2 * tot - c * cD

/-! ## Step 0 -/

/-- Inclusion probabilities of at most `R` pairs. -/
def Incl (R : ℕ) : Prop := ∀ F : Finset (Sym2 (Fin N)), ND F → F.card ≤ R →
  W.Ex (fun A => ∏ e ∈ F, ind A e) ≤ (8 * W.p) ^ F.card

lemma abs_Yp_le (A : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) :
    |W.Yp A E| ≤ ∑ T ∈ E.powerset, (∏ e ∈ T, ind A e) * W.p ^ (E.card - T.card) := by
  unfold Yp
  rw [abs_prod]
  refine (prod_le_prod₀ (fun e _ => abs_nonneg _) fun e _ => W.abs_Y_le A e).trans (le_of_eq ?_)
  rw [prod_add]
  refine sum_congr rfl fun T hT => ?_
  rw [prod_const, card_sdiff_of_subset (mem_powerset.1 hT)]

lemma abs_M_le {R : ℕ} (hI : W.Incl R) {E : Finset (Sym2 (Fin N))} (hE : ND E) (hR : E.card ≤ R) :
    |W.M E| ≤ 9 ^ E.card := by
  have hp := W.p_pos
  have h : |W.Ex (fun A => W.Yp A E)| ≤ (9 * W.p) ^ E.card := by
    refine (W.abs_Ex_le _).trans ((W.Ex_mono fun A _ => W.abs_Yp_le A E).trans ?_)
    rw [W.Ex_sum]
    have each : ∀ T ∈ E.powerset, W.Ex (fun A => (∏ e ∈ T, ind A e) * W.p ^ (E.card - T.card))
        ≤ (8 * W.p) ^ T.card * W.p ^ (E.card - T.card) := by
      intro T hT
      have hT' := mem_powerset.1 hT
      simp only [mul_comm _ (W.p ^ (E.card - T.card))]
      rw [W.Ex_const_mul]
      exact mul_le_mul_of_nonneg_left (hI T (fun e he => hE e (hT' he)) ((card_le_card hT').trans hR))
        (pow_nonneg hp.le _)
    refine (sum_le_sum each).trans (le_of_eq ?_)
    rw [show 9 * W.p = 8 * W.p + W.p by ring, ← prod_const, prod_add]
    refine sum_congr rfl fun T hT => ?_
    rw [prod_const, prod_const, card_sdiff_of_subset (mem_powerset.1 hT)]
  rw [W.Ex_Yp, abs_mul, abs_of_nonneg (pow_nonneg hp.le _), mul_pow, mul_comm (9 ^ E.card)] at h
  exact le_of_mul_le_mul_left h (pow_pos hp _)

/-! ## Lemma II.3 -/

/-- The vertices of the pairs of `E`. -/
def Vs (E : Finset (Sym2 (Fin N))) : Finset (Fin N) := E.biUnion fun e => e.toFinset

lemma mem_Vs {E : Finset (Sym2 (Fin N))} {v : Fin N} : v ∈ Vs E ↔ ∃ e ∈ E, v ∈ e := by
  simp [Vs, Sym2.mem_toFinset]

lemma card_Vs_le (E : Finset (Sym2 (Fin N))) : (Vs E).card ≤ 2 * E.card := by
  unfold Vs
  refine card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun e _ => ?_
  rw [Sym2.card_toFinset]
  split_ifs <;> omega

/-- A graph with a vertex of degree one. -/
def Leaf (E : Finset (Sym2 (Fin N))) : Prop := ∃ w, (E.filter fun e => w ∈ e).card = 1

/-- **Lemma II.3.** -/
lemma leaf_bound {E : Finset (Sym2 (Fin N))} (hE : ND E) (hleaf : Leaf E) (hN : 4 * E.card ≤ N)
    {B1 B2 B3 : ℝ} (b1 : 0 ≤ B1) (b2 : 0 ≤ B2) (b3 : 0 ≤ B3)
    (h1 : ∀ F, ND F → F.card = E.card → |W.M F| ≤ B1)
    (h2 : ∀ F, ND F → F.card + 1 = E.card → |W.M F| ≤ B2)
    (h3 : ∀ F, ND F → F.card + 2 = E.card → |W.M F| ≤ B3) :
    |W.M E| ≤ 4 * E.card / N * (B1 + (B2 + B3) / W.p) := by
  have hp := W.p_pos
  have hp2 := W.p_le
  obtain ⟨w, hw⟩ := hleaf
  obtain ⟨e0, he0⟩ := card_eq_one.1 hw
  have he0E : e0 ∈ E ∧ w ∈ e0 := by
    have : e0 ∈ E.filter fun e => w ∈ e := by rw [he0]; exact mem_singleton_self _
    exact mem_filter.1 this
  obtain ⟨x, hx⟩ : ∃ x, e0 = s(x, w) := by
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 he0E.2
    exact ⟨y, by rw [hy, Sym2.eq_swap]⟩
  subst hx
  have hxw : x ≠ w := fun h => hE _ he0E.1 (Sym2.mk_isDiag_iff.2 h)
  set E0 := E.erase s(x, w) with hE0
  have hcard : E0.card + 1 = E.card := card_erase_add_one he0E.1
  have hE0E : E0 ⊆ E := erase_subset _ _
  have hE0nd : ND E0 := fun e he => hE e (hE0E he)
  have wE0 : ∀ e ∈ E0, w ∉ e := by
    intro e he hwe
    have : e ∈ E.filter fun e => w ∈ e := mem_filter.2 ⟨hE0E he, hwe⟩
    rw [he0, mem_singleton] at this
    exact (mem_erase.1 he).1 this
  set Vw := (Vs E).erase w with hVw
  have xVw : x ∈ Vw := mem_erase.2 ⟨hxw, mem_Vs.2 ⟨_, he0E.1, Sym2.mem_mk_left _ _⟩⟩
  set Wf := univ \ Vw with hWf
  have wW : w ∈ Wf := mem_sdiff.2 ⟨mem_univ _, fun h => (mem_erase.1 h).1 rfl⟩
  have EE : E = insert s(x, w) E0 := (insert_erase he0E.1).symm
  have n0 : s(x, w) ∉ E0 := notMem_erase _ _
  -- every vertex of `Wf` plays the role of `w`
  have same : ∀ w' ∈ Wf, W.Ex (fun A => W.Y A s(x, w') * W.Yp A E0) = W.Ex (fun A => W.Yp A E) := by
    intro w' hw'
    have hw'V := (mem_sdiff.1 hw').2
    have xw' : x ≠ w' := fun h => hw'V (h ▸ xVw)
    set σ := Equiv.swap w w' with hσ
    have sx : σ x = x := Equiv.swap_apply_of_ne_of_ne hxw xw'
    have fix : ∀ e ∈ E0, Sym2.map σ e = e := by
      intro e he
      refine (Sym2.map_congr (g := id) fun a ha => ?_).trans (congrFun Sym2.map_id e)
      have aw : a ≠ w := fun h => wE0 e he (h ▸ ha)
      have aw' : a ≠ w' := fun h => hw'V (mem_erase.2 ⟨h ▸ aw, mem_Vs.2 ⟨e, hE0E he, h ▸ ha⟩⟩)
      exact Equiv.swap_apply_of_ne_of_ne aw aw'
    rw [W.Ex_comap σ (fun A => W.Yp A E)]
    refine W.Ex_congr fun A _ => ?_
    have : W.Yp (A.comap σ) E0 = W.Yp A E0 := by
      refine prod_congr rfl fun e he => ?_
      rw [Y, Y, ind_comap, fix e he]
    conv_rhs => rw [EE, W.Yp_insert n0, this]
    congr 1
    rw [Y, Y, ind_comap, Sym2.map_mk, sx, hσ, Equiv.swap_apply_left]
  have split : univ.erase x = Wf ∪ Vw.erase x := by
    ext z
    rw [mem_erase, mem_union, mem_erase, hWf, mem_sdiff]
    simp only [mem_univ, true_and, and_true]
    constructor
    · intro h
      by_cases c : z ∈ Vw
      exacts [Or.inr ⟨h, c⟩, Or.inl c]
    · rintro (h | h)
      exacts [fun c => h (c ▸ xVw), h.1]
  have dis : Disjoint Wf (Vw.erase x) :=
    disjoint_left.2 fun a h h' => (mem_sdiff.1 h).2 (mem_erase.1 h').2
  have key : (Wf.card : ℝ) * W.Ex (fun A => W.Yp A E)
      = -∑ z ∈ Vw.erase x, W.Ex (fun A => W.Y A s(x, z) * W.Yp A E0) := by
    have tot : ∑ z ∈ univ.erase x, W.Ex (fun A => W.Y A s(x, z) * W.Yp A E0) = 0 := by
      rw [← W.Ex_sum, ← W.Ex_const 0]
      refine W.Ex_congr fun A hA => ?_
      rw [← sum_mul, W.row_sum hA, zero_mul]
    rw [split, sum_union dis, sum_congr rfl same, sum_const, nsmul_eq_mul] at tot
    linear_combination tot
  set h := E.card with hh
  set Q := B1 + (B2 + B3) / W.p with hQ
  have Q0 : 0 ≤ Q := add_nonneg b1 (div_nonneg (add_nonneg b2 b3) hp.le)
  have term : ∀ z ∈ Vw.erase x, |W.Ex (fun A => W.Y A s(x, z) * W.Yp A E0)| ≤ W.p ^ h * Q := by
    intro z hz
    have xz : x ≠ z := (mem_erase.1 hz).1.symm
    have nd : ¬(s(x, z)).IsDiag := fun c => xz (Sym2.mk_isDiag_iff.1 c)
    by_cases c : s(x, z) ∈ E0
    · set E1 := E0.erase s(x, z) with hE1
      have c1 : E1.card + 1 = E0.card := card_erase_add_one c
      have e1 : W.Ex (fun A => W.Y A s(x, z) * W.Yp A E0)
          = (1 - 2 * W.p) * W.Ex (fun A => W.Yp A E0) + W.p * (1 - W.p) * W.Ex (fun A => W.Yp A E1) := by
        rw [← W.Ex_const_mul, ← W.Ex_const_mul, ← W.Ex_add]
        refine W.Ex_congr fun A _ => ?_
        have : W.Yp A E0 = W.Y A s(x, z) * W.Yp A E1 := by
          rw [← W.Yp_insert (notMem_erase _ _), insert_erase c]
        rw [this, ← mul_assoc, W.Y_sq]
        ring
      rw [e1, W.Ex_Yp, W.Ex_Yp]
      have m0 := h2 E0 hE0nd hcard
      have m1 := h3 E1 (fun e he => hE0nd e (mem_of_mem_erase he)) (by omega)
      have eh : h = E1.card + 2 := by omega
      have e0 : E0.card = E1.card + 1 := c1.symm
      have a1 : |1 - 2 * W.p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have a2 : |W.p * (1 - W.p)| ≤ W.p := by
        rw [abs_of_nonneg (mul_nonneg hp.le (by linarith))]
        exact mul_le_of_le_one_right hp.le (by linarith)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul (W.p ^ E1.card), abs_of_nonneg (pow_nonneg hp.le E0.card),
        abs_of_nonneg (pow_nonneg hp.le E1.card)]
      have t1 : |1 - 2 * W.p| * (W.p ^ E0.card * |W.M E0|) ≤ W.p ^ E0.card * B2 := by
        refine (mul_le_of_le_one_left (mul_nonneg (pow_nonneg hp.le _) (abs_nonneg _)) a1).trans ?_
        exact mul_le_mul_of_nonneg_left m0 (pow_nonneg hp.le _)
      have t2 : |W.p * (1 - W.p)| * (W.p ^ E1.card * |W.M E1|) ≤ W.p * (W.p ^ E1.card * B3) :=
        mul_le_mul a2 (mul_le_mul_of_nonneg_left m1 (pow_nonneg hp.le _))
          (mul_nonneg (pow_nonneg hp.le _) (abs_nonneg _)) hp.le
      refine (add_le_add t1 t2).trans ?_
      have : W.p ^ h * Q = W.p ^ h * B1 + W.p ^ (E1.card + 1) * (B2 + B3) := by
        rw [hQ, eh, pow_succ W.p (E1.card + 1)]; field_simp
      rw [this, e0, pow_succ' W.p E1.card]
      have := mul_nonneg (pow_nonneg hp.le h) b1
      linarith
    · have e1 : W.Ex (fun A => W.Y A s(x, z) * W.Yp A E0) = W.Ex (fun A => W.Yp A (insert s(x, z) E0)) :=
        W.Ex_congr fun A _ => (W.Yp_insert c A).symm
      have ci : (insert s(x, z) E0).card = h := by
        rw [card_insert_of_notMem c]; exact hcard
      rw [e1, W.Ex_Yp, ci, abs_mul, abs_of_nonneg (pow_nonneg hp.le _)]
      refine mul_le_mul_of_nonneg_left ((h1 _ ?_ ci).trans ?_) (pow_nonneg hp.le _)
      · intro e he
        rcases mem_insert.1 he with rfl | he
        exacts [nd, hE0nd e he]
      · exact le_add_of_nonneg_right (div_nonneg (add_nonneg b2 b3) hp.le)
  have sumb : (Wf.card : ℝ) * (W.p ^ h * |W.M E|) ≤ (2 * h : ℕ) * (W.p ^ h * Q) := by
    have : (Wf.card : ℝ) * (W.p ^ h * |W.M E|) = |(Wf.card : ℝ) * W.Ex (fun A => W.Yp A E)| := by
      rw [W.Ex_Yp, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp.le _), Nat.abs_cast]
    rw [this, key, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ term).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (mul_nonneg (pow_nonneg hp.le _) Q0)
    refine (card_erase_le).trans ((card_erase_le).trans (card_Vs_le E))
  have Wc : (N : ℝ) / 2 ≤ Wf.card := by
    have c1 : Vw.card ≤ 2 * h := card_erase_le.trans (card_Vs_le E)
    have c2 : Wf.card = N - Vw.card := by
      rw [hWf, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have : N ≤ 2 * Wf.card := by omega
    have : (N : ℝ) ≤ 2 * Wf.card := by exact_mod_cast this
    linarith
  have N0 : (0 : ℝ) < N := by linarith [W.N8]
  have fin : (N : ℝ) / 2 * |W.M E| ≤ 2 * h * Q := by
    have h1' : (Wf.card : ℝ) * |W.M E| ≤ 2 * h * Q := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hp h)
      push_cast at sumb
      linarith only [sumb]
    exact (mul_le_mul_of_nonneg_right Wc (abs_nonneg _)).trans h1'
  rw [div_mul_eq_mul_div, le_div_iff₀ N0]
  linarith only [fin]

end Law

end

end BoundedDegree.Local
