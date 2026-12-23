module

public import Tours.Relabel
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integer potentials, and the number of new arcs (Lemma 5.1, existence)

The section on potentials is adapted from
the formalization in the folder `random-assignment` of the repository. The number of new
arcs of an optimal permutation is bounded through the level sets of the potentials instead of
augmenting paths.
-/

@[expose] public section

open Finset

namespace Tours

section Potential

variable {α : Type*} [Fintype α] [DecidableEq α] (ℓ : α → α → ℤ) (adj : α → α → Prop)

/-- Length of a path. -/
def plen : List α → ℤ
  | a :: b :: l => ℓ a b + plen (b :: l)
  | _ => 0

lemma plen_append (p : List α) (i : α) (q : List α) :
    plen ℓ (p ++ i :: q) = plen ℓ (p ++ [i]) + plen ℓ (i :: q) := by
  induction p with
  | nil => simp [plen]
  | cons a p ih =>
    cases p with
    | nil => simp [plen]
    | cons b p =>
      simp only [List.cons_append, plen] at ih ⊢
      rw [ih]; ring

lemma plen_eq_zipWith : ∀ l : List α, plen ℓ l = (List.zipWith ℓ l l.tail).sum
  | [] => by simp [plen]
  | [_] => by simp [plen]
  | a :: b :: l => by
    have := plen_eq_zipWith (b :: l)
    simp only [List.tail_cons] at this ⊢
    simp [plen, this]

lemma map_formPerm_eq_rotate (c : List α) (hc : c.Nodup) :
    c.map c.formPerm = c.rotate 1 := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_rotate, List.formPerm_apply_getElem _ hc]

/-- The sum over the cycle of the permutation associated with a path. -/
lemma sum_formPerm (hℓ : ∀ x, ℓ x x = 0) (a : α) (t : List α) (hc : (a :: t).Nodup) :
    ∑ x, ℓ x ((a :: t).formPerm x) = plen ℓ (a :: t ++ [a]) := by
  set c := a :: t with hcdef
  have h1 : ∑ x, ℓ x (c.formPerm x) = ∑ x ∈ c.toFinset, ℓ x (c.formPerm x) := by
    refine (sum_subset (subset_univ _) fun x _ hx => ?_).symm
    rw [List.formPerm_apply_of_notMem (by simpa using hx), hℓ]
  rw [h1, List.sum_toFinset _ hc, plen_eq_zipWith]
  have h2 : c.map (fun x => ℓ x (c.formPerm x)) = List.zipWith ℓ c (c.map c.formPerm) := by
    rw [List.zipWith_map_right, List.zipWith_self]
  rw [h2, map_formPerm_eq_rotate c hc]
  have h3 : c.rotate 1 = t ++ [a] := by simp [hcdef]
  have h4 : (c ++ [a]).tail = t ++ [a] := by simp [hcdef]
  rw [h3, h4]
  congr 1
  have h5 : c.length = (t ++ [a]).length := by simp [hcdef]
  conv_rhs => rw [← List.append_nil (t ++ [a])]
  rw [List.zipWith_append h5]
  simp

/-- If there is no negative cycle then there are potentials. -/
lemma exists_potential
    (hcyc : ∀ a t, (a :: t).Nodup → (a :: t ++ [a]).IsChain adj → 0 ≤ plen ℓ (a :: t ++ [a])) :
    ∃ f : α → ℤ, ∀ k i, adj k i → f i ≤ f k + ℓ k i := by
  classical
  set paths : α → Finset {l : List α // l.Nodup} := fun i =>
    {l | l.1.IsChain adj ∧ l.1.getLast? = some i} with hpaths
  have hne : ∀ i, (paths i).Nonempty := fun i =>
    ⟨⟨[i], List.nodup_singleton i⟩, by simp [hpaths]⟩
  set f : α → ℤ := fun i => (paths i).inf' (hne i) fun l => plen ℓ l.1 with hf
  refine ⟨f, fun k i hki => ?_⟩
  obtain ⟨⟨p, hp⟩, hpk, hmin⟩ := exists_mem_eq_inf' (hne k) fun l => plen ℓ l.1
  simp only [hpaths, mem_filter, mem_univ, true_and] at hpk
  have hfk : f k = plen ℓ p := hmin
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 hpk.2
  have hle : ∀ l : List α, l.Nodup → l.IsChain adj → l.getLast? = some i → f i ≤ plen ℓ l :=
    fun l h1 h2 h3 => inf'_le (fun l : {l : List α // l.Nodup} => plen ℓ l.1)
      (b := ⟨l, h1⟩) (by simp [hpaths, h2, h3])
  by_cases hi : i ∈ q ++ [k]
  · obtain ⟨p1, p2, hsplit⟩ := List.append_of_mem hi
    have hchain : (p1 ++ i :: p2).IsChain adj := hsplit ▸ hpk.1
    have hnd : (p1 ++ i :: p2).Nodup := hsplit ▸ hp
    have hpre : p1 ++ i :: p2 = (p1 ++ [i]) ++ p2 := by simp
    have h1 : f i ≤ plen ℓ (p1 ++ [i]) := by
      refine hle _ ?_ ?_ (by simp)
      · rw [hpre] at hnd; exact hnd.of_append_left
      · rw [hpre] at hchain; exact hchain.left_of_append
    have hlast : (i :: p2).getLast? = some k := by
      have : (p1 ++ i :: p2).getLast? = some k := by rw [← hsplit]; simp
      rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
    have h2 : 0 ≤ plen ℓ (i :: p2 ++ [i]) := by
      refine hcyc i p2 hnd.of_append_right ?_
      refine List.IsChain.append hchain.right_of_append (List.isChain_singleton _) ?_
      intro x hx y hy
      rw [hlast] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx hy
      exact hki
    have h3 : plen ℓ (i :: p2 ++ [i]) = plen ℓ (i :: p2) + ℓ k i := by
      obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.1 hlast
      rw [hr, List.append_assoc, List.singleton_append, plen_append]
      simp [plen]
    have h4 : plen ℓ (q ++ [k]) = plen ℓ (p1 ++ [i]) + plen ℓ (i :: p2) := by
      rw [hsplit, plen_append]
    omega
  · have h1 : f i ≤ plen ℓ (q ++ [k] ++ [i]) := by
      refine hle _ ?_ ?_ (by rw [List.getLast?_concat])
      · refine List.Nodup.append hp (List.nodup_singleton i) ?_
        exact List.disjoint_singleton.2 hi
      · refine List.IsChain.append hpk.1 (List.isChain_singleton _) ?_
        intro x hx y hy
        rw [List.getLast?_concat] at hx
        simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
        subst hx hy
        exact hki
    have h2 : plen ℓ (q ++ [k] ++ [i]) = plen ℓ (q ++ [k]) + ℓ k i := by
      rw [List.append_assoc, List.singleton_append, plen_append]
      simp [plen]
    omega

end Potential


variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Potentials of a permutation of least cost. -/
theorem exists_dual (c : V → V → ℕ) (σ : Equiv.Perm V)
    (hσ : ∀ τ : Equiv.Perm V, ∑ u, c u (σ u) ≤ ∑ u, c u (τ u)) :
    ∃ a b : V → ℕ, (∀ u v, a u ≤ b v + c u v) ∧ ∀ u, a u = b (σ u) + c u (σ u) := by
  set ℓ : V → V → ℤ := fun k i => (c i (σ k) : ℤ) - c k (σ k) with hℓ
  have hℓ0 : ∀ x, ℓ x x = 0 := fun x => sub_self _
  obtain ⟨f, hf⟩ := exists_potential ℓ (fun _ _ => True) (by
    intro a t hnd _
    set π := (a :: t).formPerm with hπ
    have hopt := hσ (π.symm.trans σ)
    have hre : ∑ i, c i ((π.symm.trans σ) i) = ∑ x, c (π x) (σ x) := by
      rw [← Equiv.sum_comp π fun i => c i ((π.symm.trans σ) i)]
      exact sum_congr rfl fun x _ => by simp
    rw [← sum_formPerm ℓ hℓ0 a t hnd, ← hπ]
    have h5 : ∑ x, ℓ x (π x) = ((∑ x, c (π x) (σ x) : ℕ) : ℤ) - ((∑ i, c i (σ i) : ℕ) : ℤ) := by
      push_cast
      rw [← sum_sub_distrib]
    rw [h5]
    rw [hre] at hopt
    omega)
  have hf' : ∀ k i, f i ≤ f k + ℓ k i := fun k i => hf k i trivial
  -- shift to natural numbers
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ v, 0 ≤ f v - c v (σ v) + M := by
    obtain ⟨M, hM⟩ := (univ.image fun v => f v - (c v (σ v) : ℤ)).bddBelow
    refine ⟨-M, fun v => ?_⟩
    have := hM (mem_coe.2 (mem_image_of_mem _ (mem_univ v)))
    linarith
  refine ⟨fun u => (f u + M).toNat,
    fun v => (f (σ.symm v) - c (σ.symm v) v + M).toNat, fun u v => ?_, fun u => ?_⟩
  · have h1 := hf' (σ.symm v) u
    have h2 := hM (σ.symm v)
    have h3 := hM u
    simp only [hℓ, σ.apply_symm_apply] at h1 h2
    simp only; omega
  · have h2 := hM u
    simp only [σ.symm_apply_apply]; omega

lemma card_level_sum (a : V → ℕ) (H : ℕ) (hH : ∀ u, a u ≤ H) :
    ∑ u, a u = ∑ i ∈ range H, #{u | i + 1 ≤ a u} := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← card_filter]
  have : (range H).filter (fun i => i + 1 ≤ a u) = range (a u) := by
    ext i; simp only [mem_filter, mem_range]; have := hH u; omega
  rw [this, card_range]

/-- The auxiliary function `3 m log(1 + x/m)`. -/
noncomputable def psi (m x : ℝ) : ℝ := 3 * m * Real.log (1 + x / m)

lemma psi_mono {m : ℝ} (hm : 0 < m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : psi m x ≤ psi m y := by
  unfold psi
  have : 0 ≤ x / m := by positivity
  gcongr

lemma psi_step {m : ℝ} (hm : 0 < m) {x y d : ℝ} (hy : 0 ≤ y) (hyx : 4 * y ≤ x) (h1 : d ≤ m)
    (h2 : d ≤ x) : d ≤ psi m x - psi m y := by
  have hx : 0 ≤ x := by linarith
  have h3 : psi m y ≤ psi m (x/4) := psi_mono hm hy (by linarith)
  refine le_trans ?_ (sub_le_sub_left h3 _)
  unfold psi
  have a1 : 0 < 1 + x / m := by positivity
  have a2 : 0 < 1 + x / 4 / m := by positivity
  rw [← mul_sub, ← Real.log_div a1.ne' a2.ne']
  have h4 := Real.one_sub_inv_le_log_of_pos (div_pos a1 a2)
  have h5 : 1 - ((1 + x / m) / (1 + x / 4 / m))⁻¹ = 3 / 4 * x / (m + x) := by
    field_simp; ring
  rw [h5] at h4
  have h6 : d ≤ 3 * m * (3 / 4 * x / (m + x)) := by
    have hmx : 0 < m + x := by linarith
    rw [show 3 * m * (3 / 4 * x / (m + x)) = 9 / 4 * m * x / (m + x) by ring, le_div_iff₀ hmx]
    rcases le_total d 0 with h | h
    · have : d * (m + x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hmx.le
      have : 0 ≤ 9/4 * m * x := by positivity
      linarith
    · have b1 : d * x ≤ m * x := mul_le_mul_of_nonneg_right h1 hx
      have b2 : d * m ≤ x * m := mul_le_mul_of_nonneg_right h2 hm.le
      have : 0 ≤ m * x := by positivity
      nlinarith
  exact h6.trans (mul_le_mul_of_nonneg_left h4 (by linarith))

/-- The expansion properties of the set `J` of cheap arcs, for sets of at most `h` vertices. -/
structure Expand (J : V → V → Prop) (h : ℝ) : Prop where
  row : ∀ R : Finset V, (#R : ℝ) ≤ h → ∀ T : Finset V, (∀ u ∈ R, ∀ v, J u v → v ∈ T) →
    4 * #R ≤ #T
  col : ∀ R : Finset V, (#R : ℝ) ≤ h → ∀ T : Finset V, (∀ v ∈ R, ∀ u, J u v → u ∈ T) →
    4 * #R ≤ #T
  big : ∀ R T : Finset V, h < #R → h < #T → ∃ u ∈ R, ∃ v ∈ T, J u v

/-- **Few new arcs.** -/
theorem few_new {Q : Equiv.Perm V} {F : Finset V} {J : V → V → Prop} {h m : ℝ}
    (hJ : Expand J h) (hm : 0 < m) (hF : (#F : ℝ) ≤ m) (c : V → V → ℕ)
    (hc0 : ∀ u v, isP Q F u v → c u v = 0) (hc1 : ∀ u v, J u v → c u v ≤ 1)
    (σ : Equiv.Perm V) (hσ : ∀ τ : Equiv.Perm V, ∑ u, c u (σ u) ≤ ∑ u, c u (τ u)) :
    ((∑ u, c u (σ u) : ℕ) : ℝ) ≤ 6 * m * Real.log (1 + Fintype.card V / m) := by
  obtain ⟨a, b, hab, haσ⟩ := exists_dual c σ hσ
  obtain ⟨H, hHa, hHb⟩ : ∃ H, (∀ u, a u ≤ H) ∧ ∀ v, b v ≤ H := by
    refine ⟨univ.sup a + univ.sup b, fun u => ?_, fun v => ?_⟩
    · exact (le_sup (f := a) (mem_univ u)).trans (Nat.le_add_right _ _)
    · exact (le_sup (f := b) (mem_univ v)).trans (Nat.le_add_left _ _)
  set n := Fintype.card V with hn
  set x : ℕ → ℕ := fun i => #{u | i + 1 ≤ a u} with hx
  set B : ℕ → ℕ := fun i => #{v | i + 1 ≤ b v} with hB
  set y : ℕ → ℕ := fun i => #{v | b v < i} with hy
  have hsum : ((∑ u, c u (σ u) : ℕ) : ℝ) = ∑ i ∈ range H, ((x i : ℝ) - B i) := by
    have h1 : ∑ u, a u = ∑ v, b v + ∑ u, c u (σ u) := by
      rw [← Equiv.sum_comp σ b, ← sum_add_distrib]; exact sum_congr rfl fun u _ => haσ u
    rw [sum_sub_distrib]
    have h2 := card_level_sum a H hHa
    have h3 := card_level_sum b H hHb
    have h4 : (∑ i ∈ range H, (x i : ℝ)) = ((∑ u, a u : ℕ) : ℝ) := by rw [h2]; push_cast; rfl
    have h5 : (∑ i ∈ range H, (B i : ℝ)) = ((∑ v, b v : ℕ) : ℝ) := by rw [h3]; push_cast; rfl
    rw [h4, h5, h1]; push_cast; ring
  have hyB : ∀ i, y (i+1) + B i = n := fun i => by
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => b v < i + 1)
    simp only [not_lt] at this
    rw [card_univ] at this; exact this
  have hxA : ∀ i, x i + #{u | a u < i + 1} = n := fun i => by
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun u => i + 1 ≤ a u)
    simp only [not_le] at this
    rw [card_univ] at this; exact this
  have hdm : ∀ i, (x i : ℝ) - B i ≤ m := by
    intro i
    have h1 : x i ≤ #F + B i := by
      have h2 : ({u | i + 1 ≤ a u} : Finset V) ⊆ F ∪ (univ.filter fun u => i + 1 ≤ b (Q u)) := by
        intro u hu
        by_cases huF : u ∈ F
        · exact mem_union_left _ huF
        · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
          have h3 := hab u (Q u)
          rw [hc0 u (Q u) ⟨huF, rfl⟩] at h3
          have := (mem_filter.1 hu).2; omega
      refine (card_le_card h2).trans ((card_union_le _ _).trans ?_)
      refine Nat.add_le_add_left ?_ _
      refine card_le_card_of_injOn Q (fun u hu => ?_) Q.injective.injOn
      simpa using hu
    have h2 : (x i : ℝ) ≤ #F + B i := by exact_mod_cast h1
    linarith
  -- the main inequality, level by level
  have hlev : ∀ i, (x i : ℝ) - B i
      ≤ (psi m (x i) - psi m (x (i+1))) + (psi m (y (i+1)) - psi m (y i)) := by
    intro i
    have hxm : x (i+1) ≤ x i := card_le_card fun u hu => by
      simp only [mem_filter, mem_univ, true_and] at hu ⊢; omega
    have hym : y i ≤ y (i+1) := card_le_card fun u hu => by
      simp only [mem_filter, mem_univ, true_and] at hu ⊢; omega
    have p1 : 0 ≤ psi m (x i) - psi m (x (i+1)) :=
      sub_nonneg.2 (psi_mono hm (Nat.cast_nonneg _) (by exact_mod_cast hxm))
    have p2 : 0 ≤ psi m (y (i+1)) - psi m (y i) :=
      sub_nonneg.2 (psi_mono hm (Nat.cast_nonneg _) (by exact_mod_cast hym))
    rcases le_total ((x i : ℝ) - B i) 0 with hneg | hpos
    · linarith
    by_cases h1 : (x (i+1) : ℝ) ≤ h
    · have h2 := hJ.row {u | i + 1 + 1 ≤ a u} h1 {v | i + 1 ≤ b v} (fun u hu v hJv => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        have := hab u v; have := hc1 u v hJv; omega)
      have h3 : (4 * x (i+1) : ℝ) ≤ B i := by exact_mod_cast h2
      have := psi_step hm (d := (x i : ℝ) - B i) (x := x i) (y := x (i+1)) (Nat.cast_nonneg _)
        (by linarith) (hdm i) (by linarith [(Nat.cast_nonneg (B i) : (0:ℝ) ≤ B i)])
      linarith
    · by_cases h4 : (y i : ℝ) ≤ h
      · have h2 := hJ.col {v | b v < i} h4 {u | a u < i + 1} (fun v hv u hJv => by
          simp only [mem_filter, mem_univ, true_and] at hv ⊢
          have := hab u v; have := hc1 u v hJv; omega)
        set A := #{u | a u < i + 1} with hA
        have h3 : (4 * y i : ℝ) ≤ A := by exact_mod_cast h2
        have e1 : (y (i+1) : ℝ) + B i = n := by exact_mod_cast hyB i
        have e2 : (x i : ℝ) + A = n := by exact_mod_cast hxA i
        have := psi_step hm (d := (x i : ℝ) - B i) (x := y (i+1)) (y := y i) (Nat.cast_nonneg _)
          (by linarith) (hdm i) (by linarith [(Nat.cast_nonneg A : (0:ℝ) ≤ A)])
        linarith
      · exfalso
        obtain ⟨u, hu, v, hv, hJv⟩ := hJ.big {u | i + 1 + 1 ≤ a u} {v | b v < i}
          (not_le.1 h1) (not_le.1 h4)
        simp only [mem_filter, mem_univ, true_and] at hu hv
        have := hab u v; have := hc1 u v hJv; omega
  rw [hsum]
  refine (sum_le_sum fun i _ => hlev i).trans ?_
  rw [sum_add_distrib, sum_range_sub' (fun i => psi m (x i)),
    sum_range_sub (fun i => psi m (y i))]
  have hle : ∀ k : ℕ, k ≤ n → psi m k ≤ psi m n := fun k hk =>
    psi_mono hm (Nat.cast_nonneg _) (by exact_mod_cast hk)
  have q1 := hle (x 0) ((card_le_univ _))
  have q2 := hle (y H) ((card_le_univ _))
  have q3 : ∀ k : ℕ, 0 ≤ psi m k := fun k => by
    have := psi_mono hm le_rfl (Nat.cast_nonneg (α := ℝ) k)
    simpa [psi] using this
  have q4 := q3 (x H); have q5 := q3 (y 0)
  have q6 : 6 * m * Real.log (1 + n / m) = 2 * psi m n := by unfold psi; ring
  rw [q6]; linarith

end Tours
