module

public import BoundedDegree.Local.Boundary.Reinsert
public import BoundedDegree.Local.CentralPlan
public import BoundedDegree.Local.Coefficients.Exact
public import BoundedDegree.Local.Polymers.Theorem
public import BoundedDegree.Local.Zones.Main
public import BoundedDegree.Local.Motifs.Final
public import BoundedDegree.Local.Cleaning.Main

@[expose] public section

/-!
# `BoundaryStep` from Proposition XVII with removed vertices, and the assembly of `LocalSteps`

`BoundaryCore` is Proposition XVII of the article (the upper bound, for the selections inside the kept
set with modified demands `a - l_v`); it is proved in `Local/Core`. Lemmas IX.1 to IX.4(a), (c) are proved here.
-/

namespace BoundedDegree.Local.Boundary

open Finset Real Filter BoundedDegree
open scoped Classical Topology

noncomputable section

variable {N : ℕ}

/-- The graph `G[C]`, `C = Sᶜ`. -/
def GC (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ u ∉ S ∧ v ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The edges which meet `S`. -/
def Gm (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ (u ∈ S ∨ v ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `Σ p^|K| q^(e(G[C]) - |K|)` over the subgraphs `K` of `G[C]` with degrees `h`. -/
def core (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (p : ℝ) (h : Fin N → ℕ) : ℝ :=
  ∑ K ∈ sub (GC G S) h, p ^ K.edgeFinset.card * (1 - p) ^ ((GC G S).edgeFinset.card - K.edgeFinset.card)

def dlt (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (a j : ℕ) (l : Fin N → ℕ) (v : Fin N) : ℝ :=
  if v ∈ S then 0 else l v + a * rdeg G S v / j

/-- **Proposition XVII** (upper bound), in the form needed by the reinsertion. `M` is the matrix `K'`. -/
def BoundaryCore (L Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ C ≥ (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
    ∀ G ∈ regs N j, ∀ S : Finset (Fin N), Clean j rho0 G S →
      ∃ M : Fin N → Fin N → ℝ, (∀ u v, M u v = M v u) ∧ (∀ u v, 0 ≤ M u v) ∧ (∀ u, ∑ v, M u v ≤ C) ∧
        (∀ v, M v v ≤ C / j) ∧
        ∀ l : Fin N → ℕ, (∀ v ∈ S, l v = 0) → (∀ v, l v ≤ a) → ∑ v, l v ≤ a * S.card →
          Even (∑ v ∈ Sᶜ, (a - l v)) →
            core G S (a / j) (fun v => if v ∈ S then 0 else a - l v)
                / ∏ v ∈ Sᶜ, theta (a / j) (j - rdeg G S v) (a - l v)
              ≤ 2 * I0 L G j a c0 * Real.exp (C * (S.card * (j : ℝ) ^ (-(10 * rho0))
                  + (∑ u, ∑ v, dlt G S a j l u * M u v * dlt G S a j l v) / a + 1 / (N : ℝ) ^ 4))

/-! ## IX.1(a) -/

lemma theta_ratio {j a r l : ℕ} (hl : l ≤ a) (hr : l ≤ r) (har : a + r ≤ j) (h2r : 2 * r ≤ j)
    (h2a : 2 * a < j) (ha : 1 ≤ a) :
    theta (a / j) (j - r) (a - l) ≤ theta (a / j) j a * Real.exp (2 * l * ((r : ℝ) / j)) := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  set p : ℝ := a / j with hp
  have p0 : 0 < p := div_pos a0 j0
  have p1 : p < 1 := by
    rw [hp, div_lt_one j0]; exact_mod_cast (by omega : a < j)
  have q0 : 0 < 1 - p := by linarith
  have jp : (j : ℝ) * p = a := by rw [hp]; field_simp
  have c0 : (0 : ℝ) < j.choose a := by exact_mod_cast Nat.choose_pos (by omega : a ≤ j)
  -- the ratio of binomial coefficients
  have fac : (j - r).choose (a - l) * j.descFactorial r
      = j.choose a * (a.descFactorial l * (j - a).descFactorial (r - l)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show a - l ≤ j - r by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show a ≤ j by omega)
    have h3 := Nat.factorial_mul_descFactorial (show r ≤ j by omega)
    have h4 := Nat.factorial_mul_descFactorial hl
    have h5 := Nat.factorial_mul_descFactorial (show r - l ≤ j - a by omega)
    have e : j - r - (a - l) = j - a - (r - l) := by omega
    rw [e] at h1
    have pos : 0 < (a - l).factorial * (j - a - (r - l)).factorial :=
      mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right pos ?_
    calc (j - r).choose (a - l) * j.descFactorial r * ((a - l).factorial * (j - a - (r - l)).factorial)
        = ((j - r).choose (a - l) * (a - l).factorial * (j - a - (r - l)).factorial) * j.descFactorial r := by
          ring
      _ = j.factorial := by rw [h1, h3]
      _ = j.choose a * a.factorial * (j - a).factorial := h2.symm
      _ = j.choose a * ((a - l).factorial * a.descFactorial l)
            * ((j - a - (r - l)).factorial * (j - a).descFactorial (r - l)) := by rw [h4, h5]
      _ = _ := by ring
  have b1 : (a.descFactorial l : ℝ) ≤ (j : ℝ) ^ l * p ^ l := by
    rw [← mul_pow, jp]; exact_mod_cast Nat.descFactorial_le_pow a l
  have b2 : ((j - a).descFactorial (r - l) : ℝ) ≤ (j.descFactorial (r - l) : ℝ) * (1 - p) ^ (r - l) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod,
      show (1 - p) ^ (r - l) = ∏ _i ∈ range (r - l), (1 - p) by rw [prod_const, card_range],
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [Nat.cast_sub (show i ≤ j - a by omega), Nat.cast_sub (show a ≤ j by omega),
      Nat.cast_sub (show i ≤ j by omega)]
    have : (0 : ℝ) ≤ i * p := mul_nonneg (Nat.cast_nonneg _) p0.le
    have e : ((j : ℝ) - i) * (1 - p) = (j : ℝ) - a - i + i * p := by
      linear_combination -jp
    rw [e]; linarith
  have b3 : (j.descFactorial r : ℝ) = j.descFactorial (r - l) * ((j - (r - l)).descFactorial l : ℕ) := by
    have h1 := Nat.factorial_mul_descFactorial (show r ≤ j by omega)
    have h2 := Nat.factorial_mul_descFactorial (show r - l ≤ j by omega)
    have h3 := Nat.factorial_mul_descFactorial (show l ≤ j - (r - l) by omega)
    have e : j - (r - l) - l = j - r := by omega
    rw [e] at h3
    have : j.descFactorial r = j.descFactorial (r - l) * (j - (r - l)).descFactorial l := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (j - r)) ?_
      calc (j - r).factorial * j.descFactorial r = j.factorial := h1
        _ = (j - (r - l)).factorial * j.descFactorial (r - l) := h2.symm
        _ = _ := by rw [← h3]; ring
    exact_mod_cast this
  have b4 : ((j : ℝ) - r) ^ l ≤ ((j - (r - l)).descFactorial l : ℕ) := by
    have h := Nat.pow_sub_le_descFactorial (j - (r - l)) l
    have e : j - (r - l) + 1 - l = j - r + 1 := by omega
    rw [e] at h
    have h' : (j - r) ^ l ≤ (j - (r - l)).descFactorial l := (Nat.pow_le_pow_left (by omega) _).trans h
    have := (Nat.cast_le (α := ℝ)).2 h'
    rwa [Nat.cast_pow, Nat.cast_sub (show r ≤ j by omega)] at this
  set w : ℝ := r / j with hw
  have w0 : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) j0.le
  have w2 : w ≤ 1 / 2 := by
    rw [hw, div_le_iff₀ j0]
    have : (2 : ℝ) * r ≤ j := by exact_mod_cast h2r
    linarith
  have ew : 1 ≤ Real.exp (2 * w) * (1 - w) := by
    have h1 := Real.add_one_le_exp (2 * w)
    have h2 : 1 ≤ (2 * w + 1) * (1 - w) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have b5 : (j : ℝ) ^ l ≤ ((j : ℝ) - r) ^ l * Real.exp (2 * l * w) := by
    have e : Real.exp (2 * l * w) = Real.exp (2 * w) ^ l := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e, ← mul_pow]
    refine pow_le_pow_left₀ j0.le ?_ l
    have e2 : (j : ℝ) - r = j * (1 - w) := by rw [hw]; field_simp
    rw [e2]
    have := mul_le_mul_of_nonneg_left ew j0.le
    nlinarith
  have dpos : (0 : ℝ) < j.descFactorial r := by
    exact_mod_cast Nat.descFactorial_pos.2 (by omega : r ≤ j)
  have key : ((j - r).choose (a - l) : ℝ)
      ≤ j.choose a * (p ^ l * (1 - p) ^ (r - l) * Real.exp (2 * l * w)) := by
    refine le_of_mul_le_mul_right ?_ dpos
    have facR : ((j - r).choose (a - l) : ℝ) * j.descFactorial r
        = j.choose a * (a.descFactorial l * (j - a).descFactorial (r - l)) := by exact_mod_cast fac
    rw [facR, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0.le
    refine (mul_le_mul b1 b2 (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg j0.le _) (pow_nonneg p0.le _))).trans ?_
    rw [b3]
    have h := b5.trans (mul_le_mul_of_nonneg_right b4 (Real.exp_pos _).le)
    have P : 0 ≤ p ^ l * (1 - p) ^ (r - l) * (j.descFactorial (r - l) : ℝ) :=
      mul_nonneg (mul_nonneg (pow_nonneg p0.le _) (pow_nonneg q0.le _)) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_right h P
    linear_combination this
  unfold theta
  have e1 : j - r - (a - l) + (r - l) = j - a := by omega
  have e2 : (a - l) + l = a := by omega
  calc ((j - r).choose (a - l) : ℝ) * p ^ (a - l) * (1 - p) ^ (j - r - (a - l))
      ≤ (j.choose a * (p ^ l * (1 - p) ^ (r - l) * Real.exp (2 * l * w))) * p ^ (a - l)
          * (1 - p) ^ (j - r - (a - l)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key (pow_nonneg p0.le _))
          (pow_nonneg q0.le _)
    _ = (j.choose a : ℝ) * p ^ ((a - l) + l) * (1 - p) ^ (j - r - (a - l) + (r - l))
          * Real.exp (2 * l * w) := by rw [pow_add, pow_add]; ring
    _ = _ := by rw [e1, e2]

/-! ## Edge counts -/

lemma card_split (F : SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    (Gm F S).edgeFinset.card + (GC F S).edgeFinset.card = F.edgeFinset.card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.edgeFinset, mem_union, Set.mem_toFinset, SimpleGraph.mem_edgeSet]
      change (F.Adj u v ∧ (u ∈ S ∨ v ∈ S)) ∨ (F.Adj u v ∧ u ∉ S ∧ v ∉ S) ↔ F.Adj u v
      tauto
  · rw [disjoint_left]
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.edgeFinset, Set.mem_toFinset, SimpleGraph.mem_edgeSet]
      change (F.Adj u v ∧ (u ∈ S ∨ v ∈ S)) → ¬(F.Adj u v ∧ u ∉ S ∧ v ∉ S)
      tauto

lemma deg_card (F : SimpleGraph (Fin N)) (v : Fin N) :
    F.degree v = (univ.filter fun w => F.Adj v w).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp

lemma deg_split (F : SimpleGraph (Fin N)) (S : Finset (Fin N)) (v : Fin N) :
    (Gm F S).degree v + (GC F S).degree v = F.degree v := by
  rw [deg_card, deg_card, deg_card, ← card_union_of_disjoint]
  · congr 1
    ext w
    simp only [mem_union, mem_filter, mem_univ, true_and]
    change (F.Adj v w ∧ (v ∈ S ∨ w ∈ S)) ∨ (F.Adj v w ∧ v ∉ S ∧ w ∉ S) ↔ F.Adj v w
    tauto
  · rw [disjoint_left]
    intro w h h'
    have h1 : F.Adj v w ∧ (v ∈ S ∨ w ∈ S) := (mem_filter.1 h).2
    have h2 : F.Adj v w ∧ v ∉ S ∧ w ∉ S := (mem_filter.1 h').2
    tauto

/-- `e(G) - e(G[C]) = j n_S - e(S)`. -/
lemma card_Gm {G : SimpleGraph (Fin N)} {j : ℕ} (hG : IsRegular G j) (S : Finset (Fin N)) :
    (Gm G S).edgeFinset.card + eS G S = j * S.card := by
  have hGm : GS (Gm G S) S = GS G S := by
    ext u v
    change (G.Adj u v ∧ (u ∈ S ∨ v ∈ S)) ∧ u ∈ S ∧ v ∈ S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S
    tauto
  have hF : Gm G S ∈ Sig G S j := by
    refine mem_filter.2 ⟨mem_univ _, fun u v h => h.1, fun u v h => h.2, fun u hu => ?_⟩
    rw [deg_card]
    refine Eq.trans ?_ (nbr_card hG u)
    exact congrArg card (filter_congr fun w _ => by simp [Gm, hu])
  have h := two_eS G S j hF
  have e1 : eS (Gm G S) S = eS G S := by
    unfold eS
    refine congrArg card (Finset.ext fun e => ?_)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, hGm]
  have h2 := (Gm G S).sum_degrees_eq_twice_card_edges
  have h3 : ∑ v, (Gm G S).degree v = j * S.card + ∑ v, lF S (Gm G S) v := by
    have e : ∀ v, (Gm G S).degree v = (if v ∈ S then j else 0) + lF S (Gm G S) v := by
      intro v
      unfold lF
      split_ifs with hv
      · rw [add_zero]; exact (mem_filter.1 hF).2.2.2 v hv
      · rw [zero_add]
    simp only [e, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm j]
  rw [e1] at h
  omega

/-! ## The decomposition of the factors -/

lemma decomposition {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {a j : ℕ} {p : ℝ} (p0 : 0 ≤ p)
    (p1 : p ≤ 1) (hG : IsRegular G j) :
    ∑ F ∈ factorsOf G a, p ^ F.edgeFinset.card * (1 - p) ^ (G.edgeFinset.card - F.edgeFinset.card)
      ≤ ∑ F ∈ Sig G S a with ∀ v, lF S F v ≤ a,
          p ^ F.edgeFinset.card * (1 - p) ^ ((Gm G S).edgeFinset.card - F.edgeFinset.card)
            * core G S p (fun v => if v ∈ S then 0 else a - lF S F v) := by
  have q0 : 0 ≤ 1 - p := by linarith
  unfold core
  simp only [mul_sum]
  rw [sum_sigma']
  have deg : ∀ F ∈ factorsOf G a, ∀ v, F.degree v = a := by
    intro F hF v
    have := (mem_filter.1 hF).2.2 v
    rwa [ncard_nbr] at this
  have mem : ∀ F ∈ factorsOf G a, (⟨Gm F S, GC F S⟩ : Σ _ : SimpleGraph (Fin N), SimpleGraph (Fin N))
      ∈ ((Sig G S a).filter fun F => ∀ v, lF S F v ≤ a).sigma
          (fun F => sub (GC G S) (fun v => if v ∈ S then 0 else a - lF S F v)) := by
    intro F hF
    have hle : F ≤ G := (mem_filter.1 hF).2.1
    have dS : ∀ v ∈ S, (Gm F S).degree v = a := by
      intro v hv
      rw [deg_card]
      refine Eq.trans ?_ (deg F hF v)
      rw [deg_card]
      exact congrArg card (filter_congr fun w _ => by simp [Gm, hv])
    have lle : ∀ v, lF S (Gm F S) v ≤ a := by
      intro v
      unfold lF
      split_ifs
      · exact Nat.zero_le _
      · have := deg_split F S v
        have := deg F hF v
        omega
    refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun u v h => hle h.1,
      fun u v h => h.2, dS⟩, lle⟩, ?_⟩
    refine mem_filter.2 ⟨mem_univ _, fun u v h => ⟨hle h.1, h.2⟩, fun v => ?_⟩
    dsimp only
    split_ifs with hv
    · rw [deg_card, card_eq_zero, filter_eq_empty_iff]
      exact fun w _ h => h.2.1 hv
    · have h1 := deg_split F S v
      have h2 := deg F hF v
      unfold lF
      rw [if_neg hv]
      omega
  set f : (Σ _ : SimpleGraph (Fin N), SimpleGraph (Fin N)) → ℝ := fun x =>
    p ^ x.1.edgeFinset.card * (1 - p) ^ ((Gm G S).edgeFinset.card - x.1.edgeFinset.card)
      * (p ^ x.2.edgeFinset.card * (1 - p) ^ ((GC G S).edgeFinset.card - x.2.edgeFinset.card)) with hf
  have val : ∀ F ∈ factorsOf G a,
      p ^ F.edgeFinset.card * (1 - p) ^ (G.edgeFinset.card - F.edgeFinset.card) = f ⟨Gm F S, GC F S⟩ := by
    intro F hF
    have hle : F ≤ G := (mem_filter.1 hF).2.1
    have l1 : (Gm F S).edgeFinset.card ≤ (Gm G S).edgeFinset.card :=
      card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.2 fun u v h => ⟨hle h.1, h.2⟩)
    have l2 : (GC F S).edgeFinset.card ≤ (GC G S).edgeFinset.card :=
      card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.2 fun u v h => ⟨hle h.1, h.2⟩)
    have s1 := card_split F S
    have s2 := card_split G S
    have e : G.edgeFinset.card - F.edgeFinset.card
        = ((Gm G S).edgeFinset.card - (Gm F S).edgeFinset.card)
          + ((GC G S).edgeFinset.card - (GC F S).edgeFinset.card) := by omega
    simp only [hf]
    rw [e, ← s1, pow_add, pow_add]
    ring
  rw [sum_congr rfl val]
  have inj : Set.InjOn (fun F : SimpleGraph (Fin N) =>
      (⟨Gm F S, GC F S⟩ : Σ _ : SimpleGraph (Fin N), SimpleGraph (Fin N))) (factorsOf G a) := by
    intro F _ F' _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    ext u v
    have h1 := congrArg (fun H : SimpleGraph (Fin N) => H.Adj u v) h.1
    have h2 := congrArg (fun H : SimpleGraph (Fin N) => H.Adj u v) h.2
    simp only [Gm, GC, eq_iff_iff] at h1 h2
    tauto
  rw [← sum_image (f := f) inj]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => ?_
  · rw [mem_image] at hx
    obtain ⟨F, hF, rfl⟩ := hx
    exact mem F hF
  · simp only [hf]
    exact mul_nonneg (mul_nonneg (pow_nonneg p0 _) (pow_nonneg q0 _))
      (mul_nonneg (pow_nonneg p0 _) (pow_nonneg q0 _))

/-! ## The weight of a numbered version -/

lemma weight_identity {j a n k e E m : ℕ} (hj : 2 * a < j) (ha : 1 ≤ a) (hm : m + k = a * n)
    (hE : E + e = j * n) (hL : 2 * k ≤ a * n) (hke : m ≤ E) :
    ((a : ℝ) / j) ^ m * (1 - (a : ℝ) / j) ^ (E - m) / theta (a / j) j a ^ n
      = ((j : ℝ) ^ a / j.descFactorial a) ^ n / (1 - (a : ℝ) / j) ^ e * (1 - (a : ℝ) / j) ^ k
          * ((a.factorial : ℝ) ^ n * (((a * j : ℝ)⁻¹) ^ k * ((j : ℝ)⁻¹) ^ (a * n - 2 * k))) := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  set p : ℝ := a / j with hp
  have p0 : 0 < p := div_pos a0 j0
  have q0 : 0 < 1 - p := by
    rw [sub_pos, hp, div_lt_one j0]; exact_mod_cast (by omega : a < j)
  have c0 : (0 : ℝ) < j.choose a := by exact_mod_cast Nat.choose_pos (by omega : a ≤ j)
  have df : (j.descFactorial a : ℝ) = a.factorial * j.choose a := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose j a
  have nat1 : (j - a) * n + a * n = j * n := by
    rw [← add_mul, Nat.sub_add_cancel (by omega : a ≤ j)]
  have eq1 : (E - m) + e = (j - a) * n + k := by omega
  have th : theta p j a ^ n = (j.choose a : ℝ) ^ n * p ^ (a * n) * (1 - p) ^ ((j - a) * n) := by
    unfold theta; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have q1 : (1 - p) ^ (E - m) * (1 - p) ^ e = (1 - p) ^ ((j - a) * n) * (1 - p) ^ k := by
    rw [← pow_add, ← pow_add, eq1]
  have p1 : p ^ m * p ^ k = p ^ (a * n) := by rw [← pow_add, hm]
  have pk : ((a * j : ℝ)⁻¹) ^ k * ((j : ℝ)⁻¹) ^ (a * n - 2 * k) * (j : ℝ) ^ (a * n) * p ^ k = 1 := by
    have e1 : (j : ℝ) ^ (a * n) = (j : ℝ) ^ (a * n - 2 * k) * (j : ℝ) ^ k * (j : ℝ) ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have e2 : (a * j : ℝ)⁻¹ * j * p = 1 / j := by rw [hp]; field_simp
    have e3 : (j : ℝ)⁻¹ ^ (a * n - 2 * k) * (j : ℝ) ^ (a * n - 2 * k) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ j0.ne', one_pow]
    have e4 : ((a * j : ℝ)⁻¹) ^ k * (j : ℝ) ^ k * (j : ℝ) ^ k * p ^ k = 1 := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      have : (a * j : ℝ)⁻¹ * j * j * p = 1 := by rw [hp]; field_simp
      rw [this, one_pow]
    rw [e1]
    linear_combination ((a * j : ℝ)⁻¹) ^ k * (j : ℝ) ^ k * (j : ℝ) ^ k * p ^ k * e3 + e4
  have pw : ((j : ℝ) ^ a) ^ n = (j : ℝ) ^ (a * n) := by rw [← pow_mul]
  rw [th, div_pow ((j : ℝ) ^ a), pw, df, mul_pow]
  have f0 : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have qe : (1 - p) ^ e ≠ 0 := (pow_pos q0 _).ne'
  have c1 : (j.choose a : ℝ) ^ n ≠ 0 := (pow_pos c0 _).ne'
  have f1 : (a.factorial : ℝ) ^ n ≠ 0 := (pow_pos f0 _).ne'
  have p2 : p ^ (a * n) ≠ 0 := (pow_pos p0 _).ne'
  have q2 : (1 - p) ^ ((j - a) * n) ≠ 0 := (pow_pos q0 _).ne'
  set W : ℝ := ((a * j : ℝ)⁻¹) ^ k * ((j : ℝ)⁻¹) ^ (a * n - 2 * k) with hW
  have r : ((j : ℝ) ^ (a * n) / ((a.factorial : ℝ) ^ n * (j.choose a : ℝ) ^ n)) / (1 - p) ^ e
        * (1 - p) ^ k * ((a.factorial : ℝ) ^ n * W)
      = (j : ℝ) ^ (a * n) * W * (1 - p) ^ k / ((j.choose a : ℝ) ^ n * (1 - p) ^ e) := by
    field_simp
  rw [r, div_eq_div_iff (mul_ne_zero (mul_ne_zero c1 p2) q2) (mul_ne_zero c1 qe)]
  have pk' : W * (j : ℝ) ^ (a * n) * p ^ k = 1 := pk
  linear_combination ((j.choose a : ℝ) ^ n * p ^ m) * q1
    + ((j.choose a : ℝ) ^ n * (1 - p) ^ ((j - a) * n) * (1 - p) ^ k * (j : ℝ) ^ (a * n) * W) * p1
    - ((j.choose a : ℝ) ^ n * (1 - p) ^ ((j - a) * n) * (1 - p) ^ k * p ^ m) * pk'

/-! ## Lemmas IX.1(b), IX.2, IX.3: the bound for one graph -/

def wS (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (v : Fin N) : ℝ :=
  if v ∈ S then 0 else (rdeg G S v : ℝ) / j

set_option maxHeartbeats 4000000 in
/-- **Proposition IX.4(a)**, in logarithmic form and before comparing with `L_S`. -/
lemma reinsert {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {Δ j a : ℕ} {C I E : ℝ}
    {M : Fin N → Fin N → ℝ} (hG : IsRegular G j) (ha : 1 ≤ a) (haΔ : a ≤ Δ) (hja : 2 * a < j)
    (haj : 5 ≤ a * j) (hNa : Even (N * a)) (hNj : Even (N * j)) (C0 : 0 ≤ C) (I0' : 0 ≤ I)
    (Ms : ∀ u v, M u v = M v u) (M0 : ∀ u v, 0 ≤ M u v) (Mrow : ∀ u, ∑ v, M u v ≤ C)
    (Md : ∀ v, M v v ≤ C / j)
    (hw : ∀ v ∉ S, (rdeg G S v : ℝ) / j ≤ 1 / 2)
    (hw1 : ∀ v ∉ S, Real.exp 1 * Δ * ((rdeg G S v : ℝ) / j) ≤ 1 / 4)
    (hw2 : ∀ v ∉ S, 2 * Real.exp (Δ * (2 + 5 * C ^ 2)) * (Real.exp 1 * Δ * ((rdeg G S v : ℝ) / j)) ≤ 1)
    (hcore : ∀ l : Fin N → ℕ, (∀ v ∈ S, l v = 0) → (∀ v, l v ≤ a) → ∑ v, l v ≤ a * S.card →
      Even (∑ v ∈ Sᶜ, (a - l v)) →
        core G S (a / j) (fun v => if v ∈ S then 0 else a - l v)
            / ∏ v ∈ Sᶜ, theta (a / j) (j - rdeg G S v) (a - l v)
          ≤ 2 * I * Real.exp (E + C * (∑ u, ∑ v, dlt G S a j l u * M u v * dlt G S a j l v) / a)) :
    cc * (Zf G a : ℝ) / Bf N j a
      ≤ 2 * I * Real.exp E * ((j : ℝ) ^ a / j.descFactorial a) ^ S.card / (1 - (a : ℝ) / j) ^ eS G S
          * Hb G S a j
          * Real.exp (C ^ 2 * Δ * ∑ v, wS G S j v ^ 2
              + 2 * Δ * Real.exp (Δ * (2 + 5 * C ^ 2))
                  * (Real.exp 1 * Δ * (2 * ∑ v, wS G S j v ^ 2 + 2 * C ^ 2 * ∑ v, wS G S j v ^ 2
                      + C ^ 2 * S.card / j))
              + 2 * (2 * Δ * Real.exp (Δ * (2 + 5 * C ^ 2))) ^ 2
                  * (Real.exp 1 ^ 2 * Δ * C ^ 2 * ∑ v, wS G S j v ^ 2)) := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have Δa : (a : ℝ) ≤ Δ := by exact_mod_cast haΔ
  set p : ℝ := a / j with hp
  have p0 : 0 < p := div_pos a0 j0
  have p1 : p < 1 := by rw [hp, div_lt_one j0]; exact_mod_cast (by omega : a < j)
  have q0 : 0 < 1 - p := by linarith
  set n := S.card with hn
  set th : ℝ := theta p j a with hth
  have th0 : 0 < th := theta_pos p0 p1 (by omega)
  set w : Fin N → ℝ := wS G S j with hwd
  have w0 : ∀ v, 0 ≤ w v := by
    intro v; simp only [hwd, wS]; split_ifs
    exacts [le_rfl, div_nonneg (Nat.cast_nonneg _) j0.le]
  have w1 : ∀ v, w v ≤ 1 / 2 := by
    intro v; simp only [hwd, wS]; split_ifs with h
    exacts [by norm_num, hw v h]
  set M' : Fin N → Fin N → ℝ := fun u v => if u ∉ S ∧ v ∉ S then M u v else 0 with hM'
  have M'0 : ∀ u v, 0 ≤ M' u v := by
    intro u v; simp only [hM']; split_ifs; exacts [M0 _ _, le_rfl]
  have M'le : ∀ u v, M' u v ≤ M u v := by
    intro u v; simp only [hM']; split_ifs; exacts [le_rfl, M0 _ _]
  have M's : ∀ u v, M' u v = M' v u := by
    intro u v; simp only [hM', Ms u v, and_comm]
  have M'row : ∀ u, ∑ v, M' u v ≤ C := fun u => (sum_le_sum fun v _ => M'le u v).trans (Mrow u)
  have dltM : ∀ l : Fin N → ℕ, (∀ v ∈ S, l v = 0) →
      ∑ u, ∑ v, dlt G S a j l u * M u v * dlt G S a j l v
        = ∑ u, ∑ v, M' u v * (l u + a * w u) * (l v + a * w v) := by
    intro l lS
    have e : ∀ v ∉ S, dlt G S a j l v = l v + a * w v := by
      intro v hv
      simp only [dlt, if_neg hv, hwd, wS, mul_div_assoc]
    have z : ∀ v ∈ S, dlt G S a j l v = 0 ∧ (l v : ℝ) + a * w v = 0 := by
      intro v hv
      refine ⟨by simp [dlt, hv], ?_⟩
      simp [lS v hv, hwd, wS, hv]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hu : u ∈ S
    · rw [(z u hu).1, (z u hu).2]; ring
    by_cases hv : v ∈ S
    · rw [(z v hv).1, (z v hv).2]; ring
    rw [e u hu, e v hv]
    simp only [hM', if_pos (And.intro hu hv)]
    ring
  set Q : (Fin N → ℕ) → ℝ := fun l => ∑ v, (2 * w v) * l v
    + ∑ u, ∑ v, (C / a * M' u v) * ((l u + a * w u) * (l v + a * w v)) with hQ
  have QM : Mul Q := by
    refine Mul.add (Mul.sum _ _ fun v _ => (mul_const (mul_nonneg zero_le_two (w0 v))).mul (mul_coord v))
      (Mul.sum _ _ fun u _ => Mul.sum _ _ fun v _ => (mul_const (mul_nonneg (div_nonneg C0 a0.le) (M'0 u v))).mul ?_)
    exact ((mul_coord u).add (mul_const (mul_nonneg a0.le (w0 u)))).mul
      ((mul_coord v).add (mul_const (mul_nonneg a0.le (w0 v))))
  -- the sum over the selections at S
  have lF0 : ∀ F : SimpleGraph (Fin N), ∀ v ∈ S, lF S F v = 0 := fun F v hv => by simp [lF, hv]
  set F0 := (Sig G S a).filter (fun F => ∀ v, lF S F v ≤ a) with hF0
  set K : ℝ := 2 * I * Real.exp E * th ^ N * (((j : ℝ) ^ a / j.descFactorial a) ^ n / (1 - p) ^ eS G S) with hK
  have df0 : (0 : ℝ) < j.descFactorial a := by
    exact_mod_cast Nat.descFactorial_pos.2 (by omega : a ≤ j)
  have K00 : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two I0') (Real.exp_pos _).le)
    (pow_nonneg th0.le _)) (div_nonneg (pow_nonneg (div_nonneg (pow_nonneg j0.le _) df0.le) _)
      (pow_nonneg q0.le _))
  have term : ∀ F ∈ F0, p ^ F.edgeFinset.card * (1 - p) ^ ((Gm G S).edgeFinset.card - F.edgeFinset.card)
        * core G S p (fun v => if v ∈ S then 0 else a - lF S F v)
      ≤ K * ((a.factorial : ℝ) ^ n * wF S a j F * Real.exp (Q (lF S F))) := by
    intro F hF
    obtain ⟨hFS, lle⟩ := mem_filter.1 hF
    obtain ⟨-, hFle, hFm, hFd⟩ := mem_filter.1 hFS
    set l := lF S F with hl
    have two := two_eS G S a hFS
    rw [← hl, ← hn] at two
    have lsum : ∑ v, l v ≤ a * n := by omega
    -- parity
    have FG : F ≤ Gm G S := fun u v h => ⟨hFle h, hFm u v h⟩
    have Fc : F.edgeFinset.card + eS F S = a * n := by
      have h2 := F.sum_degrees_eq_twice_card_edges
      have h3 : ∑ v, F.degree v = a * n + ∑ v, l v := by
        have e : ∀ v, F.degree v = (if v ∈ S then a else 0) + l v := by
          intro v
          simp only [hl, lF]
          split_ifs with hv
          · rw [add_zero]; exact hFd v hv
          · rw [zero_add]
        simp only [e, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, ← hn, mul_comm a]
      omega
    have ev : Even (∑ v ∈ Sᶜ, (a - l v)) := by
      have h1 : ∑ v ∈ Sᶜ, (a - l v) + ∑ v ∈ Sᶜ, l v = a * (N - n) := by
        rw [← sum_add_distrib, sum_congr rfl (g := fun _ => a) (fun v _ => Nat.sub_add_cancel (lle v)),
          sum_const, card_compl, Fintype.card_fin, smul_eq_mul, mul_comm, hn]
      have h2 : ∑ v ∈ Sᶜ, l v = ∑ v, l v := by
        refine sum_subset (subset_univ _) fun v _ hv => ?_
        rw [mem_compl, not_not] at hv
        simp [hl, lF, hv]
      have nN : n ≤ N := by rw [hn]; simpa using card_le_univ S
      have h3 : a * (N - n) + a * n = a * N := by rw [← mul_add, Nat.sub_add_cancel nN]
      have h4 : ∑ v ∈ Sᶜ, (a - l v) + 2 * ∑ v, l v + 2 * eS F S = a * N := by omega
      have h5 : Even (a * N) := by rwa [mul_comm]
      rw [← h4, Nat.even_add, Nat.even_add] at h5
      simpa [Nat.even_mul] using h5
    have hc := hcore l (lF0 F) lle lsum ev
    set P : ℝ := ∏ v ∈ Sᶜ, theta p (j - rdeg G S v) (a - l v) with hP
    have thv : ∀ v ∈ Sᶜ, 0 < theta p (j - rdeg G S v) (a - l v)
        ∧ theta p (j - rdeg G S v) (a - l v) ≤ th * Real.exp (2 * w v * l v) := by
      intro v hv
      have hv' := mem_compl.1 hv
      have r2 : 2 * rdeg G S v ≤ j := by
        have := hw v hv'
        rw [div_le_iff₀ j0] at this
        have h : (2 : ℝ) * rdeg G S v ≤ j := by linarith
        exact_mod_cast h
      have aj2 : 2 * a ≤ j := by omega
      have lr : l v ≤ rdeg G S v := by
        simp only [hl, lF, if_neg hv']
        rw [deg_card, rdeg_eq]
        refine card_le_card fun u hu => ?_
        have h := (mem_filter.1 hu).2
        exact mem_filter.2 ⟨(hFm v u h).resolve_left hv', hFle h⟩
      -- the degree of the removed set at a kept vertex is small compared with j - a
      have har : a + rdeg G S v ≤ j := by omega
      refine ⟨theta_pos p0 p1 (by omega), ?_⟩
      have h := theta_ratio (j := j) (a := a) (r := rdeg G S v) (l := l v) (lle v) lr har r2 hja ha
      have e : 2 * w v * (l v : ℝ) = 2 * (l v : ℝ) * ((rdeg G S v : ℝ) / j) := by
        simp only [hwd, wS, if_neg hv']; ring
      rw [e]; exact h
    have P0 : 0 < P := prod_pos fun v hv => (thv v hv).1
    have nN : n ≤ N := by rw [hn]; simpa using card_le_univ S
    have Pb : P ≤ th ^ (N - n) * Real.exp (∑ v, (2 * w v) * l v) := by
      refine (prod_le_prod₀ (fun v hv => (thv v hv).1.le) fun v hv => (thv v hv).2).trans (le_of_eq ?_)
      rw [prod_mul_distrib, prod_const, card_compl, Fintype.card_fin, ← hn, ← Real.exp_sum]
      congr 2
      refine sum_subset (subset_univ _) fun v _ hv => ?_
      rw [mem_compl, not_not] at hv
      simp [hl, lF, hv]
    have cb : core G S p (fun v => if v ∈ S then 0 else a - l v)
        ≤ th ^ (N - n) * (2 * I * Real.exp E) * Real.exp (Q l) := by
      rw [div_le_iff₀ P0] at hc
      refine hc.trans ?_
      refine (mul_le_mul_of_nonneg_left Pb (mul_nonneg (mul_nonneg zero_le_two I0') (Real.exp_pos _).le)).trans
        (le_of_eq ?_)
      have eQ : Q l = ∑ v, (2 * w v) * l v
          + C * (∑ u, ∑ v, dlt G S a j l u * M u v * dlt G S a j l v) / a := by
        rw [dltM l (lF0 F), hQ]
        dsimp only
        congr 1
        rw [mul_sum, sum_div]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum, sum_div]
        exact sum_congr rfl fun v _ => by ring
      rw [eQ, Real.exp_add, Real.exp_add]
      ring
    have EG := card_Gm hG S
    rw [← hn] at EG
    have Fle : F.edgeFinset.card ≤ (Gm G S).edgeFinset.card :=
      card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.2 FG)
    have kk : 2 * eS F S ≤ a * n := by omega
    have wi := weight_identity (j := j) (a := a) (n := n) (k := eS F S) (e := eS G S)
      (E := (Gm G S).edgeFinset.card) (m := F.edgeFinset.card) hja ha Fc EG kk Fle
    rw [← hp, ← hth] at wi
    have wFe : wF S a j F = ((a * j : ℝ)⁻¹) ^ eS F S * ((j : ℝ)⁻¹) ^ (a * n - 2 * eS F S) := by
      unfold wF
      rw [← hl]
      congr 2
      omega
    rw [← wFe] at wi
    have wF0 : 0 ≤ wF S a j F := by rw [wFe]; positivity
    rw [div_eq_iff (pow_ne_zero _ th0.ne')] at wi
    refine (mul_le_mul_of_nonneg_left cb (mul_nonneg (pow_nonneg p0.le _) (pow_nonneg q0.le _))).trans ?_
    rw [wi]
    have thN : th ^ (N - n) * th ^ n = th ^ N := by rw [← pow_add, Nat.sub_add_cancel nN]
    have qk : (1 - p) ^ eS F S ≤ 1 := pow_le_one₀ q0.le (by linarith)
    have X0 : 0 ≤ K * ((a.factorial : ℝ) ^ n * wF S a j F * Real.exp (Q l)) :=
      mul_nonneg K00 (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) wF0) (Real.exp_pos _).le)
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left X0 qk)
    rw [hK, ← thN]
    ring
  have muv1 : ∀ v, muv G S a j v ≤ Real.exp 1 * Δ * w v := by
    intro v
    simp only [muv, hwd, wS]
    split_ifs with h
    · simp
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Δa (Real.exp_pos _).le)
        (div_nonneg (Nat.cast_nonneg _) j0.le)
  have muv4 : ∀ v, muv G S a j v ≤ 1 / 4 := by
    intro v
    refine (muv1 v).trans ?_
    simp only [hwd, wS]
    split_ifs with h
    exacts [by norm_num, hw1 v h]
  have Hb0 : 0 ≤ Hb G S a j := (Real.exp_pos _).le
  have dom := domination (Conf G S a) (wt j) (fun c => lc c) (a := a) (H := Hb G S a j) (muv G S a j)
    (fun c _ => wt_nonneg j c) Hb0 (muv_nonneg G S a j) muv4 (moments hG ha haj) Q QM
  have expn := expansion (G := G) (S := S) (a := a) (j := j) (fun l => Real.exp (Q l)) (fun _ => (Real.exp_pos _).le)
  -- the average of exp(Q)
  set W2 : ℝ := ∑ v, w v ^ 2 with hW2
  have wsum : ∑ v, w v ≤ n := by
    have h1 : ∑ v, w v = (∑ v ∈ Sᶜ, (rdeg G S v : ℝ)) / j := by
      rw [sum_div]
      refine (sum_subset (subset_univ (Sᶜ)) fun v _ hv => ?_).symm.trans (sum_congr rfl fun v hv => ?_)
      · rw [mem_compl, not_not] at hv; simp [hwd, wS, hv]
      · simp only [hwd, wS, if_neg (mem_compl.1 hv)]
    have h2 : ∑ v ∈ Sᶜ, rdeg G S v ≤ j * n := by
      have e1 : ∑ v, rdeg G S v = ∑ u ∈ S, j := by
        have h : ∀ v, rdeg G S v = ∑ u ∈ S, (if G.Adj v u then 1 else 0) := fun v => by
          rw [rdeg_eq, card_filter]
        simp only [h]
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [← card_filter]
        refine Eq.trans ?_ (nbr_card hG u)
        exact congrArg card (filter_congr fun v _ => G.adj_comm _ _)
      rw [sum_const, smul_eq_mul, ← hn, mul_comm] at e1
      exact (sum_le_sum_of_subset (subset_univ _)).trans_eq e1
    rw [h1, div_le_iff₀ j0, mul_comm]
    exact_mod_cast h2
  have schur : ∑ u, ∑ v, M' u v * w u * w v ≤ C * W2 := by
    have pt : ∀ u v, M' u v * w u * w v ≤ M' u v * w u ^ 2 / 2 + M' u v * w v ^ 2 / 2 := by
      intro u v
      have := mul_nonneg (M'0 u v) (sq_nonneg (w u - w v))
      nlinarith
    have h1 : ∑ u, ∑ v, M' u v * w u ^ 2 ≤ C * W2 := by
      rw [hW2, mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (M'row u) (sq_nonneg _)
    have h2 : ∑ u, ∑ v, M' u v * w v ^ 2 ≤ C * W2 := by
      rw [sum_comm]
      exact (sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [M's]).trans_le h1
    refine (sum_le_sum fun u _ => sum_le_sum fun v _ => pt u v).trans ?_
    simp only [sum_add_distrib, ← sum_div]
    linarith
  set b : Fin N → ℝ := fun v => 2 * w v + 2 * C * ∑ u, M' v u * w u with hb
  set KK : Fin N → Fin N → ℝ := fun u v => C / a * M' u v with hKK
  set c0 : ℝ := C * a * ∑ u, ∑ v, M' u v * w u * w v with hc0
  have Qx : ∀ x : Fin N → ℕ, Q x = c0 + (∑ v, b v * x v + ∑ u, ∑ v, KK u v * x u * x v) := by
    intro x
    have t : ∀ u v, C / a * M' u v * ((x u + a * w u) * (x v + a * w v))
        = C * a * (M' u v * w u * w v) + (C * (M' u v * w v) * x u + C * (M' u v * w u) * x v)
          + C / a * M' u v * x u * x v := by
      intro u v
      field_simp
      ring
    have s1 : ∑ u, ∑ v, C * (M' u v * w v) * (x u : ℝ) = ∑ u, (C * ∑ v, M' u v * w v) * x u := by
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, sum_mul]
    have s2 : ∑ u, ∑ v, C * (M' u v * w u) * (x v : ℝ) = ∑ u, (C * ∑ v, M' u v * w v) * x u := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun u _ => by rw [M's]
    have s3 : ∑ v, b v * (x v : ℝ) = ∑ v, (2 * w v) * x v
        + (∑ u, (C * ∑ v, M' u v * w v) * x u + ∑ u, (C * ∑ v, M' u v * w v) * x u) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by simp only [hb]; ring
    rw [hQ, s3, hc0]
    dsimp only
    simp only [t, sum_add_distrib, s1, s2, hKK, ← mul_sum]
    ring
  set B : ℝ := 2 + 5 * C ^ 2 with hB
  have row0 : ∀ v, 0 ≤ ∑ u, M' v u * w u := fun v => sum_nonneg fun u _ => mul_nonneg (M'0 _ _) (w0 _)
  have row1 : ∀ v, ∑ u, M' v u * w u ≤ C := by
    intro v
    refine le_trans (sum_le_sum fun u _ => ?_) (M'row v)
    exact mul_le_of_le_one_right (M'0 _ _) (by have := w1 u; linarith)
  have Mdiag : ∀ v, M' v v ≤ C / j := fun v => (M'le v v).trans (Md v)
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have aK : ∀ v, (a : ℝ) * KK v v = C * M' v v := by
    intro v; simp only [hKK]; field_simp
  have inv : ∀ v, b v + a * KK v v + 2 * a * ∑ u, KK v u ≤ B := by
    intro v
    have h1 : b v ≤ 1 + 2 * C ^ 2 := by
      simp only [hb]
      have := mul_le_mul_of_nonneg_left (row1 v) (mul_nonneg zero_le_two C0)
      have := w1 v
      nlinarith
    have h2 : (a : ℝ) * KK v v ≤ C ^ 2 := by
      rw [aK, sq]
      refine mul_le_mul_of_nonneg_left ((Mdiag v).trans ?_) C0
      exact div_le_self C0 j1
    have h3 : 2 * (a : ℝ) * ∑ u, KK v u ≤ 2 * C ^ 2 := by
      have e : 2 * (a : ℝ) * ∑ u, KK v u = 2 * C * ∑ u, M' v u := by
        simp only [hKK, ← mul_sum]; field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left (M'row v) (mul_nonneg zero_le_two C0)
      nlinarith
    rw [hB]; nlinarith
  have μe : ∀ v, 2 * Real.exp (a * B) * muv G S a j v ≤ 1 := by
    intro v
    have B0 : 0 ≤ B := by positivity
    have h1 : Real.exp (a * B) ≤ Real.exp (Δ * B) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right Δa B0)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) (muv1 v) (muv_nonneg ..)
      (by positivity)).trans ?_
    simp only [hwd, wS]
    split_ifs with h
    exacts [by simp, hw2 v h]
  have quad := quad_bound (a := a) (B := B) N b (muv G S a j) KK
    (fun v => add_nonneg (mul_nonneg zero_le_two (w0 v)) (mul_nonneg (mul_nonneg zero_le_two C0) (row0 v)))
    (fun u v => mul_nonneg (div_nonneg C0 a0.le) (M'0 u v)) (fun u v => by simp only [hKK, M's u v])
    (muv_nonneg G S a j) muv4 μe inv
  have Exeq : Ex a (muv G S a j) (fun l => Real.exp (Q l))
      = Real.exp c0 * Ex a (muv G S a j)
          (fun x => Real.exp (∑ v, b v * x v + ∑ u, ∑ v, KK u v * x u * x v)) := by
    unfold Ex
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [Qx, Real.exp_add]; ring
  have W20 : 0 ≤ W2 := sum_nonneg fun _ _ => sq_nonneg _
  set κ : ℝ := 2 * Δ * Real.exp (Δ * B) with hκ
  set κ' : ℝ := 2 * a * Real.exp (a * B) with hκ'
  have κ'le : κ' ≤ κ := mul_le_mul (mul_le_mul_of_nonneg_left Δa zero_le_two)
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right Δa (by positivity))) (Real.exp_pos _).le (by positivity)
  have κ'0 : 0 ≤ κ' := by positivity
  have wM : ∑ v, w v * ∑ u, M' v u * w u = ∑ u, ∑ v, M' u v * w u * w v := by
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by ring
  have lin : ∑ v, muv G S a j v * (b v + a * KK v v)
      ≤ Real.exp 1 * Δ * (2 * W2 + 2 * C ^ 2 * W2 + C ^ 2 * n / j) := by
    have pt : ∀ v, muv G S a j v * (b v + a * KK v v)
        ≤ Real.exp 1 * Δ * (2 * w v ^ 2 + 2 * C * (w v * ∑ u, M' v u * w u) + C ^ 2 / j * w v) := by
      intro v
      have h1 : b v + a * KK v v ≤ 2 * w v + 2 * C * (∑ u, M' v u * w u) + C ^ 2 / j := by
        rw [aK]
        simp only [hb]
        have := mul_le_mul_of_nonneg_left (Mdiag v) C0
        have e : C * (C / j) = C ^ 2 / j := by ring
        linarith
      have nn : 0 ≤ b v + a * KK v v := by
        rw [aK]
        exact add_nonneg (add_nonneg (mul_nonneg zero_le_two (w0 v))
          (mul_nonneg (mul_nonneg zero_le_two C0) (row0 v))) (mul_nonneg C0 (M'0 _ _))
      refine (mul_le_mul (muv1 v) h1 nn (mul_nonneg (by positivity) (w0 v))).trans (le_of_eq ?_)
      ring
    refine (sum_le_sum fun v _ => pt v).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← hW2, wM]
    have h1 := mul_le_mul_of_nonneg_left schur (mul_nonneg zero_le_two C0)
    have h2 := mul_le_mul_of_nonneg_left wsum (show 0 ≤ C ^ 2 / j by positivity)
    have e1 : 2 * C * (C * W2) = 2 * C ^ 2 * W2 := by ring
    have e2 : C ^ 2 / j * n = C ^ 2 * n / j := by ring
    linarith
  have quadr : ∑ u, ∑ v, KK u v * muv G S a j u * muv G S a j v
      ≤ Real.exp 1 ^ 2 * Δ * C ^ 2 * W2 := by
    have pt : ∀ u v, KK u v * muv G S a j u * muv G S a j v
        ≤ Real.exp 1 ^ 2 * Δ * C * (M' u v * w u * w v) := by
      intro u v
      have m1 : ∀ v, muv G S a j v ≤ Real.exp 1 * a * w v := by
        intro v
        simp only [muv, hwd, wS]
        split_ifs
        · simp
        · rw [mul_div_assoc]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left (m1 u) (show 0 ≤ KK u v from
        mul_nonneg (div_nonneg C0 a0.le) (M'0 u v))) (m1 v) (muv_nonneg ..)
        (mul_nonneg (mul_nonneg (div_nonneg C0 a0.le) (M'0 u v))
          (mul_nonneg (by positivity) (w0 u)))
      refine h.trans ?_
      have e : KK u v * (Real.exp 1 * a * w u) * (Real.exp 1 * a * w v)
          = Real.exp 1 ^ 2 * a * C * (M' u v * w u * w v) := by
        simp only [hKK]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Δa (sq_nonneg _)) C0)
        (mul_nonneg (mul_nonneg (M'0 _ _) (w0 _)) (w0 _))
    refine (sum_le_sum fun u _ => sum_le_sum fun v _ => pt u v).trans ?_
    simp only [← mul_sum]
    refine (mul_le_mul_of_nonneg_left schur (by positivity)).trans (le_of_eq ?_)
    ring
  have c0le : c0 ≤ C ^ 2 * Δ * W2 := by
    have h := mul_le_mul_of_nonneg_left schur (mul_nonneg C0 a0.le)
    refine h.trans ?_
    have e : C * a * (C * W2) = C ^ 2 * a * W2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Δa (sq_nonneg _)) W20
  have Exb : Ex a (muv G S a j) (fun l => Real.exp (Q l))
      ≤ Real.exp (C ^ 2 * Δ * W2 + κ * (Real.exp 1 * Δ * (2 * W2 + 2 * C ^ 2 * W2 + C ^ 2 * n / j))
          + 2 * κ ^ 2 * (Real.exp 1 ^ 2 * Δ * C ^ 2 * W2)) := by
    rw [Exeq]
    refine (mul_le_mul_of_nonneg_left quad (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, add_assoc]
    refine add_le_add c0le (add_le_add ?_ ?_)
    · refine mul_le_mul κ'le lin (sum_nonneg fun v _ => mul_nonneg (muv_nonneg ..) ?_) (by positivity)
      rw [aK]
      exact add_nonneg (add_nonneg (mul_nonneg zero_le_two (w0 v))
        (mul_nonneg (mul_nonneg zero_le_two C0) (row0 v))) (mul_nonneg C0 (M'0 _ _))
    · refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ κ'0 κ'le 2) zero_le_two) quadr
        (sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (mul_nonneg
          (mul_nonneg (div_nonneg C0 a0.le) (M'0 u v)) (muv_nonneg ..)) (muv_nonneg ..)) (by positivity)
  -- assembly
  have Zb : cc * (Zf G a : ℝ) / Bf N j a
      = (∑ F ∈ factorsOf G a, p ^ F.edgeFinset.card * (1 - p) ^ (G.edgeFinset.card - F.edgeFinset.card))
          / th ^ N := by
    have h1 := localMoment_eq_Bf G hG ha hja hNa hNj
    have h2 := localMoment_eq G hG ha hja hNa
    have h3 : cc * (Zf G a : ℝ) / Bf N j a
        = (Zf G a : ℝ) * (p ^ (N * a / 2) * (1 - p) ^ (N * (j - a) / 2)) / th ^ N := by
      have h := h1.symm.trans h2
      rw [hp, hth, hp]
      exact_mod_cast h
    have card : ∀ (F : SimpleGraph (Fin N)) (d : ℕ), (∀ v, F.degree v = d) → F.edgeFinset.card = N * d / 2 := by
      intro F d hF
      have := F.sum_degrees_eq_twice_card_edges
      simp only [hF, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
    have dG : ∀ v, G.degree v = j := fun v => by rw [← hG v, ncard_nbr]
    have each : ∀ F ∈ factorsOf G a,
        p ^ F.edgeFinset.card * (1 - p) ^ (G.edgeFinset.card - F.edgeFinset.card)
          = p ^ (N * a / 2) * (1 - p) ^ (N * (j - a) / 2) := by
      intro F hF
      have dF : ∀ v, F.degree v = a := by
        intro v
        have := (mem_filter.1 hF).2.2 v
        rwa [ncard_nbr] at this
      have c1 := card F a dF
      have c2 := card G j dG
      have e : G.edgeFinset.card - F.edgeFinset.card = N * (j - a) / 2 := by
        have h1 : N * (j - a) = N * j - N * a := Nat.mul_sub N j a
        have h2 : N * a ≤ N * j := Nat.mul_le_mul_left _ (by omega)
        obtain ⟨x, hx⟩ := hNa
        obtain ⟨y, hy⟩ := hNj
        omega
      rw [c1] at e ⊢
      rw [e]
    rw [h3, sum_congr rfl each, sum_const, nsmul_eq_mul]
    rfl
  rw [Zb, div_le_iff₀ (pow_pos th0 _)]
  refine (decomposition (S := S) p0.le p1.le hG).trans ?_
  rw [← hF0]
  refine (sum_le_sum term).trans ?_
  rw [← mul_sum]
  have chain : ∑ F ∈ F0, (a.factorial : ℝ) ^ n * wF S a j F * Real.exp (Q (lF S F))
      ≤ Hb G S a j * Real.exp (C ^ 2 * Δ * W2
          + κ * (Real.exp 1 * Δ * (2 * W2 + 2 * C ^ 2 * W2 + C ^ 2 * n / j))
          + 2 * κ ^ 2 * (Real.exp 1 ^ 2 * Δ * C ^ 2 * W2)) := by
    have h := dom.trans (mul_le_mul_of_nonneg_left Exb Hb0)
    rw [hF0, hn]
    refine expn.trans (le_trans (le_of_eq ?_) (hn ▸ h))
    refine sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [mem_filter]
  refine (mul_le_mul_of_nonneg_left chain K00).trans (le_of_eq ?_)
  rw [hK, hκ, hB]
  ring

end

end BoundedDegree.Local.Boundary
