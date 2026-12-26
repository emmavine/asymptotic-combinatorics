module

public import LatinSeq.Steps
public import OneFactorizations.ColourNorm.ZeroReduction

@[expose] public section

/-!
# Averages over regular graphs, `Wpoly` at `1`, copies of a pattern
-/

namespace LatinSeq.DenseCase

open Finset Filter Equiv Polynomial
open scoped Classical Topology

noncomputable section

variable {n j v w : ℕ}

/-! ## Averages -/

lemma card_pos' (h : j ≤ n) : (0 : ℝ) < (regs n j).card := by
  exact_mod_cast (regs_nonempty h).card_pos

lemma Emu_le {f g : Bip n → ℝ} (h : ∀ G ∈ regs n j, f G ≤ g G) : Emu n j f ≤ Emu n j g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma Emu_add (f g : Bip n → ℝ) : Emu n j (fun G => f G + g G) = Emu n j f + Emu n j g := by
  simp only [Emu, sum_add_distrib, add_div]

lemma Emu_sub (f g : Bip n → ℝ) : Emu n j (fun G => f G - g G) = Emu n j f - Emu n j g := by
  simp only [Emu, sum_sub_distrib, sub_div]

lemma Emu_mul (c : ℝ) (f : Bip n → ℝ) : Emu n j (fun G => c * f G) = c * Emu n j f := by
  simp only [Emu, ← mul_sum, mul_div_assoc]

lemma Emu_const (h : j ≤ n) (c : ℝ) : Emu n j (fun _ => c) = c := by
  unfold Emu
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (card_pos' h).ne']

lemma Emu_nonneg {f : Bip n → ℝ} (h : ∀ G ∈ regs n j, 0 ≤ f G) : 0 ≤ Emu n j f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

lemma abs_Emu_le (f : Bip n → ℝ) : |Emu n j f| ≤ Emu n j fun G => |f G| := by
  unfold Emu
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- A graph of `regs n j` avoids an event of probability `< 1`. -/
lemma exists_good {P : Bip n → Prop} (h : j ≤ n) (hP : Emu n j (fun G => if P G then 0 else 1) < 1) :
    ∃ G ∈ regs n j, P G := by
  by_contra hc
  push Not at hc
  have : Emu n j (fun G => if P G then (0 : ℝ) else 1) = Emu n j fun _ => 1 := by
    unfold Emu
    rw [sum_congr rfl fun G hG => if_neg (hc G hG)]
  rw [this, Emu_const h] at hP
  exact lt_irrefl _ hP

lemma Emu_abs_le_sqrt (h : j ≤ n) (f : Bip n → ℝ) :
    (Emu n j fun G => |f G|) ≤ Real.sqrt (Emu n j fun G => f G ^ 2) := by
  have hc := card_pos' (n := n) h
  refine Real.le_sqrt_of_sq_le ?_
  unfold Emu
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  have h1 := sq_sum_le_card_mul_sum_sq (s := regs n j) (f := fun G => |f G|)
  simp only [sq_abs] at h1
  have := mul_le_mul_of_nonneg_right h1 hc.le
  refine this.trans_eq ?_
  ring

/-! ## `W` at `1` -/

lemma W_eval_one (hj : 0 < j) (hjn : j ≤ n) (G : Bip n) :
    (Wpoly G (pdens n j)).eval 1 = (Z G : ℝ) / (n.factorial * pdens n j ^ n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hj hjn
  have hp : 0 < pdens n j := div_pos (by exact_mod_cast hj) hn0
  have h1 : ∀ σ : Perm (Fin n), ∏ c, (1 + Ymat G (pdens n j) c (σ c)) =
      (pdens n j)⁻¹ ^ n * (if ∀ c, G c (σ c) then 1 else 0) := by
    intro σ
    have e : ∀ c, 1 + Ymat G (pdens n j) c (σ c) = (pdens n j)⁻¹ * (if G c (σ c) then 1 else 0) := by
      intro c
      unfold Ymat
      split_ifs <;> ring
    simp only [e, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_boole, mem_univ,
      true_implies]
  unfold Wpoly
  rw [eval_mul, eval_C, eval_finsetSum]
  simp only [eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, mul_one, h1]
  rw [← mul_sum, sum_boole]
  unfold Z
  rw [inv_pow]
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

lemma W_eval_zero (G : Bip n) (p : ℝ) : (Wpoly G p).eval 0 = 1 := by
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp [Wpoly, eval_finsetSum, eval_prod, Fintype.card_perm, h]

lemma natDegree_W_le (G : Bip n) (p : ℝ) : (Wpoly G p).natDegree ≤ n := by
  unfold Wpoly
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun c _ => ?_).trans ?_
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · simp

/-- A zero-free disc of radius `R ≥ 2` gives `W(1) > 0` and `|log W(1)| ≤ n`. -/
lemma W_pos_log (hj : 0 < j) (hjn : j ≤ n) (G : Bip n) {R : ℝ} (hR : 2 ≤ R)
    (hz : ∀ t : ℂ, ‖t‖ ≤ R → aeval t (Wpoly G (pdens n j)) ≠ 0) :
    0 < (Wpoly G (pdens n j)).eval 1 ∧ |Real.log ((Wpoly G (pdens n j)).eval 1)| ≤ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hj hjn
  refine ⟨lt_of_le_of_ne ?_ (Ne.symm ?_), ?_⟩
  · rw [W_eval_one hj hjn]
    have : 0 < pdens n j := div_pos (by exact_mod_cast hj) hn0
    positivity
  · intro h
    refine hz 1 (by rw [norm_one]; linarith) ?_
    have : aeval ((1 : ℝ) : ℂ) (Wpoly G (pdens n j)) = (((Wpoly G (pdens n j)).eval 1 : ℝ) : ℂ) := by
      rw [aeval_def]
      exact eval₂_at_apply (algebraMap ℝ ℂ) 1
    rw [Complex.ofReal_one] at this
    rw [this, h, Complex.ofReal_zero]
  · have h := OneFactorizations.log_eval_one_approx _ (W_eval_zero G (pdens n j)) R hR hz 0
    rw [show Icc 1 0 = (∅ : Finset ℕ) from rfl, sum_empty, sub_zero, zero_add, pow_one] at h
    refine h.trans ?_
    have h1 : R⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hR
    have h2 : ((Wpoly G (pdens n j)).natDegree : ℝ) ≤ n := by exact_mod_cast natDegree_W_le _ _
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two) h1 (by positivity) (by positivity)
    linarith

/-! ## Copies of a pattern -/

/-- The edge relation read from the side `s`. -/
def Rel (G : Bip n) (s : Bool) (i k : Fin n) : Prop := if s then G k i else G i k

lemma card_Rel {G : Bip n} (hG : G ∈ regs n j) (s : Bool) (i : Fin n) :
    (univ.filter (Rel G s i)).card = j := by
  have h := (mem_filter.1 hG).2
  cases s
  · have h1 := h.1 i
    unfold Rel
    simp only [Bool.false_eq_true, if_false]
    convert h1
  · have h1 := h.2 i
    unfold Rel
    simp only [if_true]
    convert h1

/-- Homomorphisms of a graph with two sides: one free choice per component, at most `j` for every other
vertex. -/
lemma card_hom_le {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (side : V → Bool)
    {G : Bip n} (hG : G ∈ regs n j) (S : Finset (V → Fin n))
    (hS : ∀ x ∈ S, ∀ a b, F.Adj a b → Rel G (side a) (x a) (x b)) :
    S.card ≤ n ^ Nat.card F.ConnectedComponent * j ^ (Fintype.card V - Nat.card F.ConnectedComponent) := by
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  set r : V → V := fun a => (F.connectedComponentMk a).out with hr
  have hout : ∀ c : F.ConnectedComponent, F.connectedComponentMk c.out = c := fun c => c.out_eq
  have hreach : ∀ a, F.Reachable a (r a) := fun a =>
    (SimpleGraph.ConnectedComponent.exact (hout _)).symm
  have hpar : ∀ a, a ≠ r a → ∃ u, F.Adj u a ∧ F.dist (r a) u < F.dist (r a) a ∧ r u = r a := by
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, b = r a := ⟨_, rfl⟩
    have hrb := hreach a
    rw [← hb] at hrb ha ⊢
    obtain ⟨p, hp⟩ := hrb.exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl ha
    | @cons _ u _ hadj q =>
      refine ⟨u, hadj.symm, ?_, ?_⟩
      · have h1 : F.dist u b ≤ q.length := SimpleGraph.dist_le q
        rw [SimpleGraph.dist_comm (u := b) (v := u), SimpleGraph.dist_comm (u := b) (v := a)]
        rw [SimpleGraph.Walk.length_cons] at hp
        omega
      · rw [hb]
        exact congrArg Quot.out (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable)
  choose! par hadj hdist hroot using hpar
  -- the code of a homomorphism
  set N := univ.filter fun a => a ≠ r a with hN
  have hNc : N.card = Fintype.card V - Nat.card F.ConnectedComponent := by
    have h1 : (univ.filter fun a => a = r a).card = Fintype.card F.ConnectedComponent := by
      refine card_bij' (fun a _ => F.connectedComponentMk a) (fun c _ => c.out)
        (fun _ _ => mem_univ _) (fun c _ => mem_filter.2 ⟨mem_univ _, ?_⟩) (fun a ha => ?_)
        (fun c _ => hout c)
      · simp only [hr, hout]
      · exact ((mem_filter.1 ha).2).symm
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun a => a = r a)
    rw [h1, card_univ] at h2
    rw [Nat.card_eq_fintype_card]
    have e : (univ.filter fun a => ¬a = r a) = N := rfl
    rw [e] at h2
    omega
  have henum : ∀ x ∈ S, ∀ a ∈ N, ∃ k : Fin j,
      (univ.filter (Rel G (side (par a)) (x (par a)))).orderEmbOfFin (card_Rel hG _ _) k = x a := by
    intro x hx a ha
    have ha' := (mem_filter.1 ha).2
    have hmem : x a ∈ univ.filter (Rel G (side (par a)) (x (par a))) :=
      mem_filter.2 ⟨mem_univ _, hS x hx _ _ (hadj a ha')⟩
    have := (univ.filter (Rel G (side (par a)) (x (par a)))).range_orderEmbOfFin (card_Rel hG _ _)
    rw [← mem_coe, ← this] at hmem
    exact hmem
  rcases S.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · simp [h0]
  let code : (V → Fin n) → (F.ConnectedComponent → Fin n) × (N → Option (Fin j)) := fun x =>
    (fun c => x c.out, fun a =>
      if h : ∃ k : Fin j, (univ.filter (Rel G (side (par a.1)) (x (par a.1)))).orderEmbOfFin
        (card_Rel hG _ _) k = x a.1 then some h.choose else none)
  let T : Finset ((F.ConnectedComponent → Fin n) × (N → Option (Fin j))) :=
    (univ : Finset (F.ConnectedComponent → Fin n)) ×ˢ
      Fintype.piFinset fun _ : N => (univ : Finset (Fin j)).image some
  have hmaps : ∀ x ∈ S, code x ∈ T := by
    intro x hx
    refine mem_product.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun a => ?_⟩
    have h := henum x hx a.1 a.2
    simp only [code, dif_pos h]
    exact mem_image_of_mem _ (mem_univ _)
  have hinj : Set.InjOn code S := by
    intro x hx y hy h
    have h1 : ∀ c : F.ConnectedComponent, x c.out = y c.out := fun c => congrFun (congrArg Prod.fst h) c
    have key : ∀ m a, F.dist (r a) a = m → x a = y a := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro a hm
        by_cases ha : a = r a
        · rw [ha]; exact h1 _
        have haN : a ∈ N := mem_filter.2 ⟨mem_univ _, ha⟩
        have hp : x (par a) = y (par a) := by
          refine ih (F.dist (r a) (par a)) (hm ▸ hdist a ha) (par a) ?_
          rw [hroot a ha]
        have h2 := congrFun (congrArg Prod.snd h) ⟨a, haN⟩
        have ex := henum x hx a haN
        have ey := henum y hy a haN
        simp only [code, dif_pos ex, dif_pos ey, Option.some.injEq] at h2
        have e1 := ex.choose_spec
        have e2 := ey.choose_spec
        rw [← e1, ← e2, h2]
        simp only [hp]
    funext a
    exact key _ a rfl
  refine (card_le_card_of_injOn code hmaps hinj).trans_eq ?_
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_piFinset,
    prod_const, card_image_of_injective _ (Option.some_injective _), card_univ, card_univ,
    Fintype.card_coe, Fintype.card_fin, hNc, Nat.card_eq_fintype_card]

lemma inj_le (H : Pat v w) {G : Bip n} (hG : G ∈ regs n j) :
    inj H G ≤ (n : ℝ) ^ comps H * (j : ℝ) ^ (v + w - comps H) := by
  have h : (univ.filter fun f : (Fin v ↪ Fin n) × (Fin w ↪ Fin n) => IsCopy H f.1 f.2 G).card ≤
      n ^ comps H * j ^ (v + w - comps H) := by
    set S := univ.filter fun f : (Fin v ↪ Fin n) × (Fin w ↪ Fin n) => IsCopy H f.1 f.2 G with hS
    set g : (Fin v ↪ Fin n) × (Fin w ↪ Fin n) → (Fin v ⊕ Fin w → Fin n) := fun f => Sum.elim f.1 f.2
    have hg : Set.InjOn g S := by
      intro a _ b _ h
      refine Prod.ext (DFunLike.ext _ _ fun i => ?_) (DFunLike.ext _ _ fun i => ?_)
      · exact congrFun h (.inl i)
      · exact congrFun h (.inr i)
    have h1 := card_hom_le H.graph Sum.isRight hG (S.image g) (by
      intro x hx a b hab
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hx
      have hc := (mem_filter.1 hf).2
      simp only [Pat.graph, SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
      · exact hc e he
      · exact hc e he)
    rw [card_image_of_injOn hg, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    exact h1
  unfold inj
  exact_mod_cast h

end

end LatinSeq.DenseCase
