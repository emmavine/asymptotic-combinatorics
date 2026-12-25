module

public import HyperTours.Layers
public import HyperTours.Basic

/-!
# Short cycles through an edge (article, inequality (4.1))
-/

@[expose] public section

open MeasureTheory Finset Filter

namespace HyperTours

namespace Cyc

variable {d : ℕ}

lemma flipAt_apply (c j : Fin d) (a : Cube d) :
    flipAt c a j = if j = c then !a j else a j := by
  unfold flipAt
  by_cases h : j = c
  · subst h; simp
  · rw [if_neg h]; exact Function.update_of_ne h _ _

lemma adj_flipAt (c : Fin d) (a : Cube d) : (Q d).Adj a (flipAt c a) :=
  (adj_iff_update _ _).2 ⟨c, rfl⟩

/-! ## Weighted words -/

variable (R : Finset (Sym2 (Cube d))) (p x : ℝ)

/-- Weight of the walk from `a` along the directions of `l`. -/
def wWt : Cube d → List (Fin d) → ℝ
  | _, [] => 1
  | a, c :: l => (if s(a, flipAt c a) ∈ R then x else p) * wWt (flipAt c a) l

/-- The edges of this walk. -/
def wEdges : Cube d → List (Fin d) → List (Sym2 (Cube d))
  | _, [] => []
  | a, c :: l => s(a, flipAt c a) :: wEdges (flipAt c a) l

/-- No two consecutive reserved steps; `f` says that the previous step was reserved. -/
def Adm : Bool → Cube d → List (Fin d) → Prop
  | _, _, [] => True
  | f, a, c :: l => (s(a, flipAt c a) ∈ R → f = false) ∧
      Adm (decide (s(a, flipAt c a) ∈ R)) (flipAt c a) l

/-- The total weight of the admissible walks of `n` steps. -/
noncomputable def G : ℕ → Cube d → Bool → ℝ
  | 0, _, _ => 1
  | n + 1, a, f => ∑ c, if s(a, flipAt c a) ∈ R then
        (if f then 0 else x * G n (flipAt c a) true)
      else p * G n (flipAt c a) false

variable {R p x}

lemma wWt_nonneg (hp : 0 ≤ p) (hx : 0 ≤ x) (a : Cube d) (l : List (Fin d)) :
    0 ≤ wWt R p x a l := by
  induction l generalizing a with
  | nil => exact zero_le_one
  | cons c l ih =>
    refine mul_nonneg ?_ (ih _)
    split_ifs
    exacts [hx, hp]

lemma G_nonneg (hp : 0 ≤ p) (hx : 0 ≤ x) (n : ℕ) (a : Cube d) (f : Bool) :
    0 ≤ G R p x n a f := by
  induction n generalizing a f with
  | zero => exact zero_le_one
  | succ n ih =>
    refine sum_nonneg fun c _ => ?_
    split_ifs
    exacts [le_rfl, mul_nonneg hx (ih _ _), mul_nonneg hp (ih _ _)]

lemma sum_wWt_le (hp : 0 ≤ p) (hx : 0 ≤ x) (n : ℕ) (a : Cube d) (f : Bool)
    (S : Finset (List (Fin d))) (hS : ∀ l ∈ S, l.length = n ∧ Adm R f a l) :
    ∑ l ∈ S, wWt R p x a l ≤ G R p x n a f := by
  induction n generalizing a f S with
  | zero =>
    have h : S ⊆ {[]} := fun l hl => by
      rw [mem_singleton]; exact List.length_eq_zero_iff.1 (hS l hl).1
    refine (sum_le_sum_of_subset_of_nonneg h fun l _ _ => wWt_nonneg hp hx a l).trans ?_
    simp [wWt, G]
  | succ n ih =>
    set T : Fin d → Finset (List (Fin d)) := fun c =>
      (S.filter fun l => l.head? = some c).image List.tail with hT
    have hsplit : ∑ l ∈ S, wWt R p x a l
        = ∑ c, ∑ l ∈ S.filter (fun l => l.head? = some c), wWt R p x a l := by
      have h1 : ∀ l ∈ S, ∑ c, (if l.head? = some c then wWt R p x a l else 0) = wWt R p x a l := by
        intro l hl
        obtain ⟨c, t, rfl⟩ := List.exists_cons_of_length_eq_add_one (hS l hl).1
        simp
      rw [← sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun c _ => (sum_filter _ _).symm
    rw [hsplit]
    refine sum_le_sum fun c _ => ?_
    have hcons : ∀ l ∈ S.filter (fun l => l.head? = some c), l = c :: l.tail := by
      intro l hl
      obtain ⟨-, h⟩ := mem_filter.1 hl
      cases l with
      | nil => simp at h
      | cons e t => simp at h; rw [h]; rfl
    have hsum : ∑ l ∈ S.filter (fun l => l.head? = some c), wWt R p x a l
        = (if s(a, flipAt c a) ∈ R then x else p) * ∑ t ∈ T c, wWt R p x (flipAt c a) t := by
      rw [hT, sum_image, mul_sum]
      · refine sum_congr rfl fun l hl => ?_
        conv_lhs => rw [hcons l hl]
        rfl
      · intro l hl m hm h
        rw [hcons l hl, hcons m hm, h]
    have hmem : ∀ t ∈ T c, c :: t ∈ S := by
      intro t ht
      obtain ⟨l, hl, rfl⟩ := mem_image.1 ht
      rw [← hcons l hl]
      exact (mem_filter.1 hl).1
    have hTp : ∀ t ∈ T c, t.length = n ∧
        Adm R (decide (s(a, flipAt c a) ∈ R)) (flipAt c a) t := by
      intro t ht
      have h := hS _ (hmem t ht)
      exact ⟨by simpa using h.1, h.2.2⟩
    have h0 : 0 ≤ ∑ t ∈ T c, wWt R p x (flipAt c a) t :=
      sum_nonneg fun _ _ => wWt_nonneg hp hx _ _
    rw [hsum]
    by_cases hr : s(a, flipAt c a) ∈ R
    · rw [if_pos hr, if_pos hr]
      split_ifs with hf
      · have : T c = ∅ := by
          refine eq_empty_of_forall_notMem fun t ht => ?_
          have h := (hS _ (hmem t ht)).2.1 hr
          rw [hf] at h
          exact Bool.noConfusion h
        rw [this, sum_empty, mul_zero]
      · refine mul_le_mul_of_nonneg_left (ih _ _ _ fun t ht => ?_) hx
        have := hTp t ht
        rwa [decide_eq_true hr] at this
    · rw [if_neg hr, if_neg hr]
      refine mul_le_mul_of_nonneg_left (ih _ _ _ fun t ht => ?_) hp
      have := hTp t ht
      rwa [decide_eq_false hr] at this

/-! ### The bound of the article, count (b) -/

/-- The recursion for walks whose first step is ordinary. -/
lemma G_bound (hp : 0 ≤ p) (hx : 0 ≤ x) {q : ℝ} (hq : 1 ≤ q) {D : ℝ}
    (hm : ∀ v, #{e ∈ R | v ∈ e} ≤ 1)
    (hD : ∀ a : Cube d, (#{c | flipAt c a ∈ vertsOf R} : ℝ) ≤ D)
    (h1 : p * d ≤ q) (h2 : p * x * D ≤ q) (n : ℕ) :
    ∀ a : Cube d, G R p x n a true ≤ (2 * q) ^ n := by
  have hfalse : ∀ n (a : Cube d), G R p x (n+1) a false
      = G R p x (n+1) a true
        + ∑ c, if s(a, flipAt c a) ∈ R then x * G R p x n (flipAt c a) true else 0 := by
    intro n a
    simp only [G]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp_all
  have htrue : ∀ n (a : Cube d), G R p x (n+1) a true
      ≤ ∑ c, p * G R p x n (flipAt c a) false := by
    intro n a
    simp only [G]
    refine sum_le_sum fun c _ => ?_
    split_ifs
    · exact mul_nonneg hp (G_nonneg hp hx _ _ _)
    · exact le_rfl
  have h2q : (1:ℝ) ≤ 2 * q := by linarith
  have hsum_d : ∀ a : Cube d, ∀ B : ℝ, ∑ _c : Fin d, p * B = p * d * B := by
    intro a B; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    match n with
    | 0 => simp [G]
    | 1 =>
      refine (htrue 0 a).trans ?_
      simp only [G]
      rw [hsum_d a]
      linarith
    | m + 2 =>
      refine (htrue (m+1) a).trans ?_
      have hstep : ∀ c, p * G R p x (m+1) (flipAt c a) false
          ≤ p * (2 * q) ^ (m+1) + if flipAt c a ∈ vertsOf R then p * x * (2 * q) ^ m else 0 := by
        intro c
        set u := flipAt c a
        have hB : 0 ≤ (2 * q) ^ m := pow_nonneg (by linarith) _
        have hres : (∑ c', if s(u, flipAt c' u) ∈ R then x * G R p x m (flipAt c' u) true else 0)
            ≤ if u ∈ vertsOf R then x * (2 * q) ^ m else 0 := by
          rw [← sum_filter]
          split_ifs with hu
          · have hcard : #{c' | s(u, flipAt c' u) ∈ R} ≤ 1 := by
              refine card_le_one.2 fun c1 hc1 c2 hc2 => ?_
              rw [mem_filter] at hc1 hc2
              have := card_le_one.1 (hm u) s(u, flipAt c1 u)
                (mem_filter.2 ⟨hc1.2, Sym2.mem_mk_left _ _⟩) s(u, flipAt c2 u)
                (mem_filter.2 ⟨hc2.2, Sym2.mem_mk_left _ _⟩)
              have h := Sym2.congr_right.1 this
              by_contra hne
              have h' := congrFun h c1
              rw [flipAt_apply, flipAt_apply, if_pos rfl, if_neg hne] at h'
              revert h'; cases u c1 <;> simp
            refine (sum_le_card_nsmul _ _ (x * (2 * q) ^ m) fun c' _ =>
              mul_le_mul_of_nonneg_left (ih m (by omega) _) hx).trans ?_
            rw [nsmul_eq_mul]
            exact mul_le_of_le_one_left (mul_nonneg hx hB) (by exact_mod_cast hcard)
          · refine le_of_eq (sum_eq_zero fun c' hc' => absurd ?_ hu)
            rw [mem_filter] at hc'
            exact mem_filter.2 ⟨mem_univ _, _, hc'.2, Sym2.mem_mk_left _ _⟩
        have h := (hfalse m u).le.trans (add_le_add (ih (m+1) (by omega) u) hres)
        refine (mul_le_mul_of_nonneg_left h hp).trans_eq ?_
        rw [mul_add, mul_ite, mul_zero]
        congr 1
        split_ifs <;> ring
      refine (sum_le_sum fun c _ => hstep c).trans ?_
      rw [sum_add_distrib, hsum_d a, ← sum_filter, sum_const, nsmul_eq_mul]
      have hA : 0 ≤ (2 * q) ^ m := pow_nonneg (by linarith) _
      have e1 : p * d * (2 * q) ^ (m+1) ≤ q * (2 * q) ^ (m+1) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)
      have e2 : (#{c | flipAt c a ∈ vertsOf R} : ℝ) * (p * x * (2 * q) ^ m) ≤ q * (2 * q) ^ m := by
        have h3 : (#{c | flipAt c a ∈ vertsOf R} : ℝ) * (p * x) ≤ q :=
          (mul_le_mul_of_nonneg_right (hD a) (mul_nonneg hp hx)).trans (by linarith)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 hA
      refine (add_le_add e1 e2).trans ?_
      have e3 : q * (2 * q) ^ m ≤ q * (2 * q) ^ (m+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2q (Nat.le_succ m)) (by linarith)
      refine (add_le_add le_rfl e3).trans_eq ?_
      rw [pow_succ (2 * q) (m+1)]; ring

/-- Walks whose first step may be reserved. -/
lemma G_bound' (hp : 0 ≤ p) (hx : 0 ≤ x) {q : ℝ} (hq : 1 ≤ q) {D : ℝ}
    (hm : ∀ v, #{e ∈ R | v ∈ e} ≤ 1)
    (hD : ∀ a : Cube d, (#{c | flipAt c a ∈ vertsOf R} : ℝ) ≤ D)
    (h1 : p * d ≤ q) (h2 : p * x * D ≤ q) (n : ℕ) (a : Cube d) :
    G R p x n a false ≤ (1 + x) * (2 * q) ^ n := by
  have hB := G_bound hp hx hq hm hD h1 h2
  have h2q : (1:ℝ) ≤ 2 * q := by linarith
  cases n with
  | zero => simp [G, hx]
  | succ m =>
    have h : G R p x (m+1) a false = G R p x (m+1) a true
        + ∑ c, if s(a, flipAt c a) ∈ R then x * G R p x m (flipAt c a) true else 0 := by
      simp only [G]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      split_ifs <;> simp_all
    have hcard : #{c | s(a, flipAt c a) ∈ R} ≤ 1 := by
      refine card_le_one.2 fun c1 hc1 c2 hc2 => ?_
      rw [mem_filter] at hc1 hc2
      have := card_le_one.1 (hm a) s(a, flipAt c1 a)
        (mem_filter.2 ⟨hc1.2, Sym2.mem_mk_left _ _⟩) s(a, flipAt c2 a)
        (mem_filter.2 ⟨hc2.2, Sym2.mem_mk_left _ _⟩)
      have h := Sym2.congr_right.1 this
      by_contra hne
      have h' := congrFun h c1
      rw [flipAt_apply, flipAt_apply, if_pos rfl, if_neg hne] at h'
      revert h'; cases a c1 <;> simp
    have hres : (∑ c, if s(a, flipAt c a) ∈ R then x * G R p x m (flipAt c a) true else 0)
        ≤ x * (2 * q) ^ m := by
      rw [← sum_filter]
      refine (sum_le_card_nsmul _ _ (x * (2 * q) ^ m) fun c _ =>
        mul_le_mul_of_nonneg_left (hB m _) hx).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (mul_nonneg hx (pow_nonneg (by linarith) _))
        (by exact_mod_cast hcard)
    rw [h]
    refine (add_le_add (hB _ _) (hres.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h2q (Nat.le_succ m)) hx))).trans_eq ?_
    simp only [Nat.succ_eq_add_one]; ring

/-! ## Words in which every letter occurs twice, count (a) -/

lemma card_even_words {n m : ℕ} (c₀ : Fin d) (hm : 1 ≤ m) (hmd : m ≤ d) (hmn : m - 1 ≤ n)
    (S : Finset (Fin n → Fin d))
    (hS : ∀ w ∈ S, #((insert c₀ (univ.image w)).erase c₀) ≤ m - 1) :
    #S ≤ 2 ^ n * (d ^ (m - 1) * m ^ (n - (m - 1))) := by
  -- the letter at a position outside `F`: `c₀` or the letter at a position of `F`
  set look : (F : Finset (Fin n)) → (F → Fin d) → Fin m → Fin d := fun F f k =>
    if h : 0 < (k:ℕ) ∧ (k:ℕ) - 1 < #F then f (F.equivFin.symm ⟨(k:ℕ) - 1, h.2⟩) else c₀ with hlook
  set code : (F : Finset (Fin n)) → (F → Fin d) × ((Fᶜ : Finset (Fin n)) → Fin m) →
      (Fin n → Fin d) := fun F q i =>
    if h : i ∈ F then q.1 ⟨i, h⟩ else look F q.1 (q.2 ⟨i, mem_compl.2 h⟩) with hcode
  set Fs : Finset (Finset (Fin n)) := univ.filter fun F => #F ≤ m - 1 with hFs
  have h : S ⊆ Fs.biUnion fun F => univ.image (code F) := by
    intro w hw
    set T := (insert c₀ (univ.image w)).erase c₀ with hT
    have hTm : #T ≤ m - 1 := hS w hw
    have hpick : ∀ c : T, ∃ i, w i = c.1 := by
      intro c
      have h := mem_erase.1 c.2
      rcases mem_insert.1 h.2 with h' | h'
      · exact absurd h' h.1
      · obtain ⟨i, -, hi⟩ := mem_image.1 h'
        exact ⟨i, hi⟩
    choose pick hpick using hpick
    have hinj : Function.Injective pick := fun x y hxy =>
      Subtype.ext (by rw [← hpick x, ← hpick y, hxy])
    set F := univ.image pick with hF
    have hFT : #F ≤ m - 1 := by
      rw [hF, card_image_of_injective _ hinj, card_univ, Fintype.card_coe]; exact hTm
    rw [mem_biUnion]
    refine ⟨F, mem_filter.2 ⟨mem_univ _, hFT⟩, mem_image.2 ?_⟩
    have hcov : ∀ i, ∃ k : Fin m, look F (fun j => w j.1) k = w i := by
      intro i
      by_cases hwi : w i = c₀
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hwi, hlook]
        exact dif_neg fun h => lt_irrefl 0 h.1
      · have hmem : w i ∈ T := by
          rw [hT, mem_erase]
          exact ⟨hwi, mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))⟩
        have hj : pick ⟨w i, hmem⟩ ∈ F := by
          rw [hF]; exact mem_image_of_mem _ (mem_univ _)
        set r := F.equivFin ⟨_, hj⟩ with hr
        have hr1 : (r:ℕ) < #F := r.2
        refine ⟨⟨r + 1, by omega⟩, ?_⟩
        have hc : 0 < (r:ℕ) + 1 ∧ (r:ℕ) + 1 - 1 < #F := ⟨Nat.succ_pos _, by omega⟩
        rw [hlook]
        refine (dif_pos hc).trans ?_
        have e : (⟨(r:ℕ) + 1 - 1, hc.2⟩ : Fin #F) = r := Fin.ext (by simp)
        rw [e, hr, Equiv.symm_apply_apply]
        exact hpick _
    choose g hg using hcov
    refine ⟨(fun j => w j.1, fun j => g j.1), mem_univ _, funext fun i => ?_⟩
    rw [hcode]
    beta_reduce
    split_ifs with h
    · rfl
    · exact hg i
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  have hF : ∀ F ∈ Fs, #(univ.image (code F)) ≤ d ^ (m - 1) * m ^ (n - (m - 1)) := by
    intro F hF
    have hk : #F ≤ m - 1 := (mem_filter.1 hF).2
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
    simp only [Fintype.card_fin, Fintype.card_coe, card_compl]
    have e1 : d ^ (m-1) = d ^ #F * d ^ (m - 1 - #F) := by
      rw [← pow_add]; congr 1; omega
    have e2 : m ^ (n - #F) = m ^ (m - 1 - #F) * m ^ (n - (m - 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [e1, e2, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmd _))
  refine (sum_le_card_nsmul _ _ _ hF).trans ?_
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq ?_)
  rw [Fintype.card_finset, Fintype.card_fin]

end Cyc

end HyperTours
