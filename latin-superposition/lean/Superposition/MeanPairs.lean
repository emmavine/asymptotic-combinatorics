module

public import Superposition.Prescribe
public import Superposition.MainVar

/-!
# The mean of the number of ordered pairs of coincidences

For two permutations `g`, `f` without fixed point, `E w (w - 1)` is an exact sum of three terms, according to the
coincidences between `x, z, g x, g z`.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

theorem inj2 {a b : Fin n} (h : a ≠ b) : Function.Injective ![a, b] := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e h | exact absurd e h.symm

theorem inj3 {a b c : Fin n} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Function.Injective ![a, b, c] := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact absurd e h1 | exact absurd e h1.symm | exact absurd e h2 | exact absurd e h2.symm
    | exact absurd e h3 | exact absurd e h3.symm

theorem inj4 {a b c d : Fin n} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact absurd e h1 | exact absurd e h1.symm | exact absurd e h2 | exact absurd e h2.symm
    | exact absurd e h3 | exact absurd e h3.symm | exact absurd e h4 | exact absurd e h4.symm
    | exact absurd e h5 | exact absurd e h5.symm | exact absurd e h6 | exact absurd e h6.symm

/-- The number of points of the 2-cycles. -/
def two (f : Perm (Fin n)) : ℕ := (univ.filter fun u => f (f u) = u).card

/-- The free pairs. -/
def free (f : Perm (Fin n)) : ℕ := (univ.filter fun u : Fin n × Fin n => u.1 ≠ u.2 ∧ f u.1 ≠ u.2 ∧ f u.2 ≠ u.1).card

theorem two_le (f : Perm (Fin n)) : two f ≤ n := (card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])

theorem not_two (f : Perm (Fin n)) : (univ.filter fun u => f (f u) ≠ u).card + two f = n := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun u => f (f u) = u
  rw [card_univ, Fintype.card_fin] at this
  unfold two; rw [add_comm]; exact this

theorem free_eq {f : Perm (Fin n)} (hf : ∀ x, f x ≠ x) : free f + 3 * n = n ^ 2 + two f := by
  have h : ∀ u : Fin n, (univ.filter fun v => u ≠ v ∧ f u ≠ v ∧ f v ≠ u).card + 3 =
      n + if f (f u) = u then 1 else 0 := by
    intro u
    have c : (univ.filter fun v => u ≠ v ∧ f u ≠ v ∧ f v ≠ u) = ({u, f u, f.symm u} : Finset (Fin n))ᶜ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_compl, mem_insert, mem_singleton, not_or]
      refine and_congr ne_comm (and_congr ne_comm (not_congr ?_))
      rw [eq_symm_apply]
    have k := card_add_card_compl ({u, f u, f.symm u} : Finset (Fin n))
    rw [Fintype.card_fin] at k
    rw [c]
    have n1 : u ≠ f u := (hf u).symm
    have n2 : u ≠ f.symm u := fun e => hf u (by rw [eq_symm_apply] at e; exact e)
    split_ifs with t
    · have e : f u = f.symm u := by rw [eq_symm_apply]; exact t
      have : ({u, f u, f.symm u} : Finset (Fin n)).card = 2 := by
        rw [← e, pair_eq_singleton]; exact card_pair n1
      omega
    · have n3 : f u ≠ f.symm u := fun e => t (by rw [eq_symm_apply] at e; exact e)
      have : ({u, f u, f.symm u} : Finset (Fin n)).card = 3 := card_eq_three.2 ⟨u, f u, f.symm u, n1, n2, n3, rfl⟩
      omega
  have s : free f = ∑ u : Fin n, (univ.filter fun v => u ≠ v ∧ f u ≠ v ∧ f v ≠ u).card := by
    unfold free
    simp only [card_filter]
    rw [← univ_product_univ, sum_product]
  have t : ∑ u : Fin n, ((univ.filter fun v => u ≠ v ∧ f u ≠ v ∧ f v ≠ u).card + 3) =
      ∑ u : Fin n, (n + if f (f u) = u then 1 else 0) := sum_congr rfl fun u _ => h u
  rw [sum_add_distrib, sum_add_distrib, ← s, sum_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul, ← card_filter] at t
  unfold two
  rw [sq]; omega

/-- Both `x` and `z` are coincidences. -/
noncomputable def both (g f : Perm (Fin n)) (x z : Fin n) : ℝ :=
  av fun U => if U (g x) = f (U x) ∧ U (g z) = f (U z) then (1 : ℝ) else 0

theorem both_free {g f : Perm (Fin n)} (hg : ∀ x, g x ≠ x) (hf : ∀ x, f x ≠ x) {x z : Fin n} (h1 : x ≠ z)
    (h2 : g x ≠ z) (h3 : g z ≠ x) : both g f x z = free f * (1 / (n.descFactorial 4 : ℝ)) := by
  have hp : Function.Injective ![x, z, g x, g z] := by
    exact inj4 h1 (hg x).symm h3.symm h2.symm (hg z).symm fun e => h1 (g.injective e)
  have e : ∀ U : Perm (Fin n), (if U (g x) = f (U x) ∧ U (g z) = f (U z) then (1 : ℝ) else 0) =
      ∑ u : Fin n × Fin n, if ∀ i, U (![x, z, g x, g z] i) = ![u.1, u.2, f u.1, f u.2] i then (1 : ℝ) else 0 := by
    intro U
    rw [sum_eq_single (U x, U z)]
    · refine if_congr ⟨fun h i => ?_, fun h => ⟨h 2, h 3⟩⟩ rfl rfl
      fin_cases i
      · rfl
      · rfl
      · exact h.1
      · exact h.2
    · intro u _ ne
      exact if_neg fun h => ne (Prod.ext (h 0).symm (h 1).symm)
    · intro h; exact absurd (mem_univ _) h
  unfold both
  simp only [e]
  rw [av_sum]
  change ∑ u : Fin n × Fin n, pre _ _ = _
  have v : ∀ u : Fin n × Fin n, pre ![x, z, g x, g z] ![u.1, u.2, f u.1, f u.2] =
      if u.1 ≠ u.2 ∧ f u.1 ≠ u.2 ∧ f u.2 ≠ u.1 then 1 / (n.descFactorial 4 : ℝ) else 0 := by
    intro u
    split_ifs with h
    · refine pre_eq hp ?_
      obtain ⟨a, b, c⟩ := h
      exact inj4 a (hf u.1).symm c.symm b.symm (hf u.2).symm fun e => a (f.injective e)
    · refine pre_eq_zero hp fun inj => h ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · exact absurd (@inj 0 1 e) (by decide)
      · exact absurd (@inj 2 1 e) (by decide)
      · exact absurd (@inj 3 0 e) (by decide)
  rw [sum_congr rfl fun u _ => v u, ← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem both_chain {g f : Perm (Fin n)} (hg : ∀ x, g x ≠ x) (hf : ∀ x, f x ≠ x) {x : Fin n}
    (h : g (g x) ≠ x) : both g f x (g x) = ((n : ℝ) - two f) * (1 / (n.descFactorial 3 : ℝ)) := by
  have hp : Function.Injective ![x, g x, g (g x)] := by
    exact inj3 (hg x).symm (Ne.symm h) (hg (g x)).symm
  have e : ∀ U : Perm (Fin n), (if U (g x) = f (U x) ∧ U (g (g x)) = f (U (g x)) then (1 : ℝ) else 0) =
      ∑ u : Fin n, if ∀ i, U (![x, g x, g (g x)] i) = ![u, f u, f (f u)] i then (1 : ℝ) else 0 := by
    intro U
    rw [sum_eq_single (U x)]
    · refine if_congr ⟨fun h i => ?_, fun h => ?_⟩ rfl rfl
      · fin_cases i
        · rfl
        · exact h.1
        · exact h.2.trans (congrArg f h.1)
      · have h1 : U (g x) = f (U x) := h 1
        have h2 : U (g (g x)) = f (f (U x)) := h 2
        exact ⟨h1, by rw [h2, h1]⟩
    · intro u _ ne
      exact if_neg fun h => ne (h 0).symm
    · intro h; exact absurd (mem_univ _) h
  unfold both
  simp only [e]
  rw [av_sum]
  change ∑ u : Fin n, pre _ _ = _
  have v : ∀ u : Fin n, pre ![x, g x, g (g x)] ![u, f u, f (f u)] =
      if f (f u) ≠ u then 1 / (n.descFactorial 3 : ℝ) else 0 := by
    intro u
    split_ifs with k
    · refine pre_eq hp ?_
      exact inj3 (hf u).symm (Ne.symm k) (hf (f u)).symm
    · exact pre_eq_zero hp fun inj => k fun e => absurd (@inj 2 0 e) (by decide)
  rw [sum_congr rfl fun u _ => v u, ← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  have := not_two f
  rw [eq_sub_iff_add_eq]; exact_mod_cast this

theorem both_cycle {g f : Perm (Fin n)} (hg : ∀ x, g x ≠ x) (hf : ∀ x, f x ≠ x) {x : Fin n}
    (h : g (g x) = x) : both g f x (g x) = two f * (1 / (n.descFactorial 2 : ℝ)) := by
  have hp : Function.Injective ![x, g x] := by
    exact inj2 (hg x).symm
  have e : ∀ U : Perm (Fin n), (if U (g x) = f (U x) ∧ U (g (g x)) = f (U (g x)) then (1 : ℝ) else 0) =
      ∑ u ∈ univ.filter (fun u => f (f u) = u), if ∀ i, U (![x, g x] i) = ![u, f u] i then (1 : ℝ) else 0 := by
    intro U
    rw [h]
    by_cases c : U (g x) = f (U x) ∧ U x = f (U (g x))
    · rw [if_pos c, sum_eq_single (U x)]
      · refine (if_pos fun i => ?_).symm
        fin_cases i
        · rfl
        · exact c.1
      · intro u _ ne
        exact if_neg fun h => ne (h 0).symm
      · intro k
        exact absurd (mem_filter.2 ⟨mem_univ _, by rw [← c.1]; exact c.2.symm⟩) k
    · rw [if_neg c, eq_comm]
      refine sum_eq_zero fun u hu => if_neg fun k => c ?_
      have h0 : U x = u := k 0
      have h1 : U (g x) = f u := k 1
      exact ⟨by rw [h1, h0], by rw [h1, h0]; exact (mem_filter.1 hu).2.symm⟩
  unfold both
  simp only [e]
  rw [av_sum]
  change ∑ u ∈ _, pre _ _ = _
  have v : ∀ u : Fin n, pre ![x, g x] ![u, f u] = 1 / (n.descFactorial 2 : ℝ) := by
    intro u
    refine pre_eq hp ?_
    exact inj2 (hf u).symm
  rw [sum_congr rfl fun u _ => v u, sum_const, nsmul_eq_mul]
  rfl

theorem both_comm (g f : Perm (Fin n)) (x z : Fin n) : both g f x z = both g f z x := by
  unfold both; congr 1; funext U; exact if_congr and_comm rfl rfl

/-- **The exact mean of `w (w - 1)`.** -/
theorem av_tie2 {g f : Perm (Fin n)} (hg : ∀ x, g x ≠ x) (hf : ∀ x, f x ≠ x) :
    av (fun U => (tie g f U : ℝ) * (tie g f U - 1)) = (free g : ℝ) * free f / n.descFactorial 4 +
      2 * (((n : ℝ) - two g) * (n - two f)) / n.descFactorial 3 + (two g : ℝ) * two f / n.descFactorial 2 := by
  have e : ∀ U : Perm (Fin n), (tie g f U : ℝ) * (tie g f U - 1) =
      ∑ x, ∑ z, if x = z then 0 else if U (g x) = f (U x) ∧ U (g z) = f (U z) then (1 : ℝ) else 0 := by
    intro U
    set I : Fin n → ℝ := fun x => if U (g x) = f (U x) then (1 : ℝ) else 0 with hI
    have t : (tie g f U : ℝ) = ∑ x, I x := by unfold tie; simp only [hI]; rw [sum_boole]
    have idem : ∀ x, I x * I x = I x := fun x => by simp only [hI]; split_ifs <;> norm_num
    rw [t, mul_sub, mul_one, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_erase_add _ _ (mem_univ x), idem, add_sub_cancel_right,
      ← sum_erase_add (univ : Finset (Fin n)) (fun z => if x = z then (0 : ℝ) else _) (mem_univ x), if_pos rfl, add_zero]
    refine sum_congr rfl fun z hz => ?_
    rw [if_neg (ne_of_mem_erase hz).symm]
    simp only [hI]
    rw [ite_zero_mul_ite_zero, one_mul]
  simp only [e]
  rw [av_sum]
  simp only [av_sum]
  have cell : ∀ x z : Fin n, av (fun U : Perm (Fin n) => if x = z then (0 : ℝ) else
      if U (g x) = f (U x) ∧ U (g z) = f (U z) then 1 else 0) =
      (if x ≠ z ∧ g x ≠ z ∧ g z ≠ x then (free f : ℝ) / n.descFactorial 4 else 0) +
      ((if z = g x then (if g (g x) ≠ x then ((n : ℝ) - two f) / n.descFactorial 3 else 0) else 0) +
        (if x = g z then (if g (g z) ≠ z then ((n : ℝ) - two f) / n.descFactorial 3 else 0) else 0)) +
      (if z = g x then (if g (g x) = x then (two f : ℝ) / n.descFactorial 2 else 0) else 0) := by
    intro x z
    by_cases xz : x = z
    · subst xz
      have a := (hg x).symm
      simp [av_const, a]
    simp only [if_neg xz]
    change both g f x z = _
    by_cases c1 : z = g x
    · subst c1
      by_cases c2 : g (g x) = x
      · rw [both_cycle hg hf c2]
        have k : g (g (g x)) = g x := by rw [c2]
        simp [c2, div_eq_mul_inv]
      · rw [both_chain hg hf c2]
        have k : ¬x = g (g x) := fun e => c2 e.symm
        simp [c2, k, div_eq_mul_inv]
    · by_cases c2 : x = g z
      · subst c2
        have c1' : ¬g (g z) = z := fun e => c1 e.symm
        rw [both_comm, both_chain hg hf c1']
        simp [c1, c1', div_eq_mul_inv]
      · have h2 : g x ≠ z := fun e => c1 e.symm
        have h3 : g z ≠ x := fun e => c2 e.symm
        rw [both_free hg hf xz h2 h3]
        simp [xz, c1, c2, h2, h3, div_eq_mul_inv]
  simp only [cell, sum_add_distrib]
  have s1 : ∑ x, ∑ z, (if x ≠ z ∧ g x ≠ z ∧ g z ≠ x then (free f : ℝ) / n.descFactorial 4 else 0) =
      (free g : ℝ) * ((free f : ℝ) / n.descFactorial 4) := by
    rw [← sum_product', univ_product_univ, ← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have nt : ((univ.filter fun u => g (g u) ≠ u).card : ℝ) = (n : ℝ) - two g := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast not_two g
  have s2 : ∑ x, ∑ z, (if z = g x then (if g (g x) ≠ x then ((n : ℝ) - two f) / n.descFactorial 3 else 0) else 0) =
      ((n : ℝ) - two g) * (((n : ℝ) - two f) / n.descFactorial 3) := by
    simp only [sum_ite_eq', mem_univ, if_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, nt]
  have s3 : ∑ x, ∑ z, (if x = g z then (if g (g z) ≠ z then ((n : ℝ) - two f) / n.descFactorial 3 else 0) else 0) =
      ((n : ℝ) - two g) * (((n : ℝ) - two f) / n.descFactorial 3) := by
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, if_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, nt]
  have s4 : ∑ x, ∑ z, (if z = g x then (if g (g x) = x then (two f : ℝ) / n.descFactorial 2 else 0) else 0) =
      (two g : ℝ) * ((two f : ℝ) / n.descFactorial 2) := by
    simp only [sum_ite_eq', mem_univ, if_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [s1, s2, s3, s4]
  ring

/-! ## The sum over the pairs of pairs -/

/-- The sum of the points of the 2-cycles over the pairs of symbols is the number of ordered intercalates. -/
theorem sum_two {a : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) :
    ∑ c, ∑ d, (if c = d then 0 else two ((a d)⁻¹ * a c)) = quad a := by
  have h : quad a = ((univ : Finset (Fin n × Fin n)).sigma fun e => if e.1 = e.2 then ∅ else
      univ.filter fun x => ((a e.2)⁻¹ * a e.1) (((a e.2)⁻¹ * a e.1) x) = x).card := by
    unfold quad
    refine card_bij' (fun t _ => ⟨t.2, t.1.1⟩) (fun s _ => ((s.2, ((a s.1.2)⁻¹ * a s.1.1) s.2), s.1)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨x, x'⟩, c, d⟩ h
      obtain ⟨-, -, h2, h3, h4⟩ := mem_filter.1 h
      simp only at h2 h3 h4
      refine mem_sigma.2 ⟨mem_univ _, ?_⟩
      simp only [if_neg h2]
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      change (a d)⁻¹ (a c ((a d)⁻¹ (a c x))) = x
      have e : (a d)⁻¹ (a c x) = x' := by rw [Perm.inv_eq_iff_eq]; exact h3
      rw [e, Perm.inv_eq_iff_eq]; exact h4.symm
    · rintro ⟨⟨c, d⟩, x⟩ h
      have h := (mem_sigma.1 h).2
      by_cases cd : c = d
      · simp [cd] at h
      simp only [if_neg cd, mem_filter, mem_univ, true_and] at h
      refine mem_filter.2 ⟨mem_univ _, (shift_ne ha cd x).symm, cd, ?_, ?_⟩
      · simp only [Perm.mul_apply]; exact (apply_symm_apply (a d) _).symm
      · simp only
        have h' : (a d)⁻¹ (a c (((a d)⁻¹ * a c) x)) = x := h
        rw [Perm.inv_eq_iff_eq] at h'
        exact h'.symm
    · rintro ⟨⟨x, x'⟩, c, d⟩ h
      obtain ⟨-, -, h2, h3, h4⟩ := mem_filter.1 h
      simp only at h3
      simp only [Prod.mk.injEq, and_true, true_and, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; exact h3
    · rintro ⟨⟨c, d⟩, x⟩ _
      rfl
  rw [h, card_sigma, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only
  split_ifs
  · rfl
  · rfl

theorem sum_ne (r s : ℝ) (t : Fin n → Fin n → ℕ) (q : ℕ) (h : ∑ c, ∑ d, (if c = d then 0 else t c d) = q) :
    ∑ c, ∑ d, (if c = d then (0 : ℝ) else r + s * t c d) = ((n : ℝ) ^ 2 - n) * r + s * q := by
  have e : ∀ c d : Fin n, (if c = d then (0 : ℝ) else r + s * t c d) =
      (r - if c = d then r else 0) + s * ((if c = d then 0 else t c d : ℕ) : ℝ) := by
    intro c d; split_ifs <;> simp
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← h]; push_cast; ring

/-- The exact mean of `pairsH`. -/
theorem av_pairsH {a b : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) (hb : LatinSeq.IsLatinSquare b) :
    av (pairsH a b) =
      (((n : ℝ) ^ 2 - n) * ((n : ℝ) ^ 2 - 3 * n) + quad a) * (((n : ℝ) ^ 2 - n) * ((n : ℝ) ^ 2 - 3 * n) + quad b) /
        n.descFactorial 4 +
      2 * ((((n : ℝ) ^ 2 - n) * n - quad a) * (((n : ℝ) ^ 2 - n) * n - quad b)) / n.descFactorial 3 +
      (quad a : ℝ) * quad b / n.descFactorial 2 := by
  set ga : Fin n → Fin n → Perm (Fin n) := fun c d => (a d)⁻¹ * a c with hga
  set gb : Fin n → Fin n → Perm (Fin n) := fun i j => (b j)⁻¹ * b i with hgb
  have fr : ∀ {g : Perm (Fin n)}, (∀ x, g x ≠ x) → (free g : ℝ) = ((n : ℝ) ^ 2 - 3 * n) + 1 * two g := by
    intro g hg
    have := free_eq hg
    have h : (free g : ℝ) + 3 * n = (n : ℝ) ^ 2 + two g := by exact_mod_cast this
    linarith
  obtain ⟨A4, hA4⟩ : ∃ A : Fin n → Fin n → ℝ, A = fun c d => if c = d then (0 : ℝ) else ((n : ℝ) ^ 2 - 3 * n) +
    1 * two (ga c d) := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ A : Fin n → Fin n → ℝ, A = fun c d => if c = d then (0 : ℝ) else ((n : ℝ) ^ 2 - 3 * n) +
    1 * two (gb c d) := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A : Fin n → Fin n → ℝ, A = fun c d => if c = d then (0 : ℝ) else (n : ℝ) +
    (-1) * two (ga c d) := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ A : Fin n → Fin n → ℝ, A = fun c d => if c = d then (0 : ℝ) else (n : ℝ) +
    (-1) * two (gb c d) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : Fin n → Fin n → ℝ, A = fun c d => if c = d then (0 : ℝ) else (0 : ℝ) +
    1 * two (ga c d) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ A : Fin n → Fin n → ℝ, A = fun c d => if c = d then (0 : ℝ) else (0 : ℝ) +
    1 * two (gb c d) := ⟨_, rfl⟩
  have sa := sum_two ha
  have sb := sum_two hb
  have tA4 : ∑ c, ∑ d, A4 c d = ((n : ℝ) ^ 2 - n) * ((n : ℝ) ^ 2 - 3 * n) + 1 * quad a := by
    rw [hA4]; exact sum_ne _ _ (fun c d => two (ga c d)) _ sa
  have tB4 : ∑ c, ∑ d, B4 c d = ((n : ℝ) ^ 2 - n) * ((n : ℝ) ^ 2 - 3 * n) + 1 * quad b := by
    rw [hB4]; exact sum_ne _ _ (fun c d => two (gb c d)) _ sb
  have tA3 : ∑ c, ∑ d, A3 c d = ((n : ℝ) ^ 2 - n) * n + (-1) * quad a := by
    rw [hA3]; exact sum_ne _ _ (fun c d => two (ga c d)) _ sa
  have tB3 : ∑ c, ∑ d, B3 c d = ((n : ℝ) ^ 2 - n) * n + (-1) * quad b := by
    rw [hB3]; exact sum_ne _ _ (fun c d => two (gb c d)) _ sb
  have tA2 : ∑ c, ∑ d, A2 c d = ((n : ℝ) ^ 2 - n) * 0 + 1 * quad a := by
    rw [hA2]; exact sum_ne _ _ (fun c d => two (ga c d)) _ sa
  have tB2 : ∑ c, ∑ d, B2 c d = ((n : ℝ) ^ 2 - n) * 0 + 1 * quad b := by
    rw [hB2]; exact sum_ne _ _ (fun c d => two (gb c d)) _ sb
  have prod : ∀ A B : Fin n → Fin n → ℝ, ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, A p.1 q.1 * B p.2 q.2 =
      (∑ c, ∑ d, A c d) * ∑ i, ∑ j, B i j := by
    intro A B
    simp only [Fintype.sum_prod_type]
    rw [sum_mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
    rw [sum_mul_sum]
  have cell : ∀ p q : Fin n × Fin n, av (fun U => if p = q then (0 : ℝ) else
      (co (tg a b U p) (tg a b U q) : ℝ) * (co (tg a b U p) (tg a b U q) - 1)) =
      A4 p.1 q.1 * B4 p.2 q.2 / n.descFactorial 4 + 2 * (A3 p.1 q.1 * B3 p.2 q.2) / n.descFactorial 3 +
        A2 p.1 q.1 * B2 p.2 q.2 / n.descFactorial 2 := by
    intro p q
    simp only [hA4, hB4, hA3, hB3, hA2, hB2]
    by_cases pq : p = q
    · subst pq; simp [av_const]
    simp only [if_neg pq]
    by_cases h : p.1 = q.1 ∨ p.2 = q.2
    · simp only [(co_tg ha hb pq).1 h]
      rcases h with h | h <;> simp [h, av_const]
    push Not at h
    simp only [co_eq_tie, if_neg h.1, if_neg h.2]
    rw [av_tie2 (shift_ne ha h.1) (shift_ne hb h.2), fr (shift_ne ha h.1), fr (shift_ne hb h.2)]
    simp only [hga, hgb]
    ring
  unfold pairsH
  rw [av_sum]
  simp only [av_sum, cell, sum_add_distrib, ← sum_div, ← mul_sum, prod, tA4, tB4, tA3, tB3, tA2, tB2]
  ring

set_option maxHeartbeats 1600000 in
theorem meanH : MeanH := by
  refine ⟨30, by norm_num, 12, fun n hn a b ha hb => ?_⟩
  have n12 : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have qa : (quad a : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast quad_le ha
  have qb : (quad b : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast quad_le hb
  have qa0 : (0 : ℝ) ≤ quad a := Nat.cast_nonneg _
  have qb0 : (0 : ℝ) ≤ quad b := Nat.cast_nonneg _
  have c1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have c2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have c3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have d2 : (n.descFactorial 2 : ℝ) = (n : ℝ) * (n - 1) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]; push_cast; rw [c1]; ring
  have d3 : (n.descFactorial 3 : ℝ) = (n : ℝ) * (n - 1) * (n - 2) := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, d2, c2]; ring
  have d4 : (n.descFactorial 4 : ℝ) = (n : ℝ) * (n - 1) * (n - 2) * (n - 3) := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, d3, c3]; ring
  rw [av_pairsH ha hb, d2, d3, d4]
  generalize (quad a : ℝ) = u at qa qa0 ⊢
  generalize (quad b : ℝ) = v at qb qb0 ⊢
  generalize (n : ℝ) = N at n12 n0 qa qb ⊢
  have N2 : 0 < N ^ 2 := by positivity
  have N3 : 0 < N ^ 3 := by positivity
  have N4 : 0 < N ^ 4 := by positivity
  -- the first term
  set X := (N ^ 2 - N) * (N ^ 2 - 3 * N) with hX
  have X1 : N ^ 4 - 4 * N ^ 3 ≤ X := by rw [hX]; nlinarith
  have X2 : X + N ^ 3 ≤ N ^ 4 := by
    rw [hX]; nlinarith [mul_nonneg N2.le (show 0 ≤ N - 1 by linarith)]
  have L0 : 0 ≤ N ^ 4 - 4 * N ^ 3 := by nlinarith [mul_nonneg N3.le (show 0 ≤ N - 4 by linarith)]
  have D41 : N ^ 4 - 6 * N ^ 3 ≤ N * (N - 1) * (N - 2) * (N - 3) := by nlinarith
  have D42 : N * (N - 1) * (N - 2) * (N - 3) ≤ N ^ 4 := by nlinarith [mul_nonneg N2.le (show 0 ≤ N - 2 by linarith)]
  have D40 : 0 < N ^ 4 - 6 * N ^ 3 := by nlinarith [mul_pos N3 (show 0 < N - 6 by linarith)]
  have D4 : 0 < N * (N - 1) * (N - 2) * (N - 3) := lt_of_lt_of_le D40 D41
  have T1 : |(X + u) * (X + v) / (N * (N - 1) * (N - 2) * (N - 3)) - N ^ 4| ≤ 12 * N ^ 3 := by
    rw [abs_le]
    constructor
    · have : N ^ 4 - 8 * N ^ 3 ≤ (X + u) * (X + v) / (N * (N - 1) * (N - 2) * (N - 3)) := by
        rw [le_div_iff₀ D4]
        have a : (N ^ 4 - 4 * N ^ 3) * (N ^ 4 - 4 * N ^ 3) ≤ (X + u) * (X + v) :=
          mul_le_mul (by linarith) (by linarith) L0 (by linarith)
        refine le_trans ?_ a
        rcases le_or_gt 0 (N ^ 4 - 8 * N ^ 3) with h | h
        · refine (mul_le_mul_of_nonneg_left D42 h).trans ?_
          nlinarith [mul_nonneg N3.le N3.le]
        · exact (mul_nonpos_of_nonpos_of_nonneg h.le D4.le).trans (mul_self_nonneg _)
      linarith
    · have : (X + u) * (X + v) / (N * (N - 1) * (N - 2) * (N - 3)) ≤ N ^ 4 + 12 * N ^ 3 := by
        rw [div_le_iff₀ D4]
        have a : (X + u) * (X + v) ≤ N ^ 4 * N ^ 4 :=
          mul_le_mul (by linarith) (by linarith) (by linarith) N4.le
        refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_left D41 (by positivity)))
        have : (N ^ 4 + 12 * N ^ 3) * (N ^ 4 - 6 * N ^ 3) = N ^ 4 * N ^ 4 + 6 * (N ^ 3 * N ^ 3) * (N - 12) := by ring
        rw [this]
        have := mul_nonneg (show 0 ≤ 6 * (N ^ 3 * N ^ 3) by positivity) (show 0 ≤ N - 12 by linarith)
        linarith
      linarith
  -- the second term
  have D3 : N ^ 3 / 2 ≤ N * (N - 1) * (N - 2) := by
    have : N * (N - 1) * (N - 2) - N ^ 3 / 2 = N * (N * (N - 6) / 2 + 2) := by ring
    have h := mul_nonneg n0.le (add_nonneg (div_nonneg (mul_nonneg n0.le (show 0 ≤ N - 6 by linarith)) zero_le_two)
      zero_le_two)
    linarith
  have Y : ∀ w, 0 ≤ w → w ≤ N ^ 3 → |(N ^ 2 - N) * N - w| ≤ N ^ 3 := by
    intro w w0 w1
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg N2.le (show 0 ≤ N - 1 by linarith)]
  have T2 : |2 * (((N ^ 2 - N) * N - u) * ((N ^ 2 - N) * N - v)) / (N * (N - 1) * (N - 2))| ≤ 4 * N ^ 3 := by
    have D30 : 0 < N * (N - 1) * (N - 2) := lt_of_lt_of_le (by positivity) D3
    rw [abs_div, abs_of_pos D30, div_le_iff₀ D30, abs_mul, abs_mul, abs_two]
    have a := mul_le_mul (Y u qa0 qa) (Y v qb0 qb) (abs_nonneg _) N3.le
    have b := mul_le_mul_of_nonneg_left D3 (show 0 ≤ 4 * N ^ 3 by positivity)
    nlinarith
  -- the third term
  have T3 : |u * v / (N * (N - 1)) - N ^ 4 * (u / N ^ 3 * (v / N ^ 3))| ≤ 2 * N ^ 3 := by
    have M1 : 0 < N - 1 := by linarith
    have e : u * v / (N * (N - 1)) - N ^ 4 * (u / N ^ 3 * (v / N ^ 3)) = u * v / (N ^ 2 * (N - 1)) := by
      field_simp; ring
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have a := mul_le_mul qa qb qb0 N3.le
    refine a.trans ?_
    have : 2 * N ^ 3 * (N ^ 2 * (N - 1)) = N ^ 3 * N ^ 3 + N ^ 5 * (N - 2) := by ring
    rw [this]
    have := mul_nonneg (show 0 ≤ N ^ 5 by positivity) (show 0 ≤ N - 2 by linarith)
    linarith
  have f : (X + u) * (X + v) / (N * (N - 1) * (N - 2) * (N - 3)) +
      2 * (((N ^ 2 - N) * N - u) * ((N ^ 2 - N) * N - v)) / (N * (N - 1) * (N - 2)) + u * v / (N * (N - 1)) -
      N ^ 4 * (1 + u / N ^ 3 * (v / N ^ 3)) =
      ((X + u) * (X + v) / (N * (N - 1) * (N - 2) * (N - 3)) - N ^ 4) +
      2 * (((N ^ 2 - N) * N - u) * ((N ^ 2 - N) * N - v)) / (N * (N - 1) * (N - 2)) +
      (u * v / (N * (N - 1)) - N ^ 4 * (u / N ^ 3 * (v / N ^ 3))) := by ring
  rw [f]
  refine (abs_add_three _ _ _).trans ?_
  linarith

end Superposition
