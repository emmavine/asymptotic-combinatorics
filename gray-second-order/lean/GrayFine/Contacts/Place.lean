module

public import GrayFine.Contacts.Field
public import GrayFine.Contacts.Conf

/-!
# Placing the contacts in the core subcubes

The dimension is `(k + 1) + e`; the first `k + 1` directions are the core directions. A vertex is given by its core subcube
`hi v`, by the parity of its core part, and by the core coordinates except the first one, `tl v`. The contacts are chosen
independently for every core subcube and every parity.
-/

@[expose] public section

open Finset
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Contact

variable {k e m r : ℕ}

/-- The core subcube of a vertex. -/
def hi (v : V (k + 1 + e)) : V e := fun j => v (Fin.natAdd (k + 1) j)

/-- The core coordinates except the first one. -/
def tl (v : V (k + 1 + e)) : V k := fun i => v (Fin.castAdd e i.succ)

/-- The parity of the core part. -/
def par (v : V (k + 1 + e)) : Bool := decide (cs (k + 1) v = 1)

/-- The place of a vertex. -/
abbrev Slot (e : ℕ) := V e × Bool

def slot (v : V (k + 1 + e)) : Slot e := (hi v, par v)

def loc (v : V (k + 1 + e)) : Slot e × V k := (slot v, tl v)

lemma cs_val (κ : ℕ) {d : ℕ} (v : V d) : cs κ v = 1 ∨ cs κ v = -1 := by
  have h := cs_mul_self κ v
  rcases mul_self_eq_one_iff.mp h with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma loc_injective : Function.Injective (loc : V (k + 1 + e) → Slot e × V k) := by
  intro u v h
  have h1 : hi u = hi v := congrArg (fun x => x.1.1) h
  have h2 : par u = par v := congrArg (fun x => x.1.2) h
  have h3 : tl u = tl v := congrArg Prod.snd h
  let z : Fin (k + 1 + e) := Fin.castAdd e 0
  have h4 : ∀ i, i ≠ z → u i = v i := by
    intro i hi'
    refine Fin.addCases (fun i hi' => ?_) (fun j _ => ?_) i hi'
    · refine Fin.cases (fun hi' => absurd rfl hi') (fun i _ => ?_) i hi'
      exact congrFun h3 i
    · exact congrFun h1 j
  by_cases hz : u z = v z
  · funext i
    by_cases hi' : i = z
    · rw [hi', hz]
    · exact h4 i hi'
  · exfalso
    have h5 : u = bitFlip z v := by
      funext i
      by_cases hi' : i = z
      · rw [hi', RuskeySavage.flip_apply_self]
        cases h : u z <;> cases h' : v z <;> simp_all
      · rw [RuskeySavage.flip_apply_ne hi', h4 i hi']
    have h6 : cs (k + 1) u = - cs (k + 1) v := by
      rw [h5]
      exact cs_flip v (by simp [z])
    unfold par at h2
    rw [h6] at h2
    rcases cs_val (k + 1) v with h | h <;> rw [h] at h2 <;> norm_num at h2

lemma card_V (n : ℕ) : Fintype.card (V n) = 2 ^ n := by simp [Fintype.card_bool]

lemma loc_bijective : Function.Bijective (loc : V (k + 1 + e) → Slot e × V k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨loc_injective, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod, card_V, card_V, card_V, Fintype.card_bool]
  ring

def locE : V (k + 1 + e) ≃ Slot e × V k := Equiv.ofBijective loc loc_bijective

lemma sum_loc (F : Slot e → V k → ℝ) : ∑ v : V (k + 1 + e), F (slot v) (tl v) = ∑ p, ∑ x, F p x := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (locE (k := k) (e := e))]
  rfl

/-! ### Flips -/

lemma hi_flip (v : V (k + 1 + e)) (j : Fin e) : hi (bitFlip (Fin.natAdd (k + 1) j) v) = bitFlip j (hi v) := by
  funext i
  unfold hi
  by_cases h : i = j
  · subst h
    rw [RuskeySavage.flip_apply_self, RuskeySavage.flip_apply_self]
  · rw [RuskeySavage.flip_apply_ne h, RuskeySavage.flip_apply_ne]
    exact fun h' => h (Fin.natAdd_injective _ _ h')

lemma tl_flip (v : V (k + 1 + e)) (j : Fin e) : tl (bitFlip (Fin.natAdd (k + 1) j) v) = tl v := by
  funext i
  unfold tl
  rw [RuskeySavage.flip_apply_ne]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma par_flip (v : V (k + 1 + e)) (j : Fin e) : par (bitFlip (Fin.natAdd (k + 1) j) v) = par v := by
  have h : cs (k + 1) (bitFlip (Fin.natAdd (k + 1) j) v) = cs (k + 1) v := by
    unfold cs
    refine prod_congr rfl fun i _ => ?_
    split
    · next hi =>
      rw [RuskeySavage.flip_apply_ne]
      intro h
      rw [h] at hi
      simp at hi
      omega
    · rfl
  unfold par
  rw [h]

/-! ### The contacts -/

/-- The sets of contacts given by the choices in the core subcubes. -/
def placed (ω : Slot e → Conf m r (V k)) (i : Fin m) : Finset (V (k + 1 + e)) :=
  univ.filter fun v => tl v ∈ (ω (slot v)).1 i

lemma mem_union (ω : Slot e → Conf m r (V k)) (I : Finset (Fin m)) (v : V (k + 1 + e)) :
    v ∈ I.biUnion (placed ω) ↔ ω (slot v) ∈ covers I (tl v) := by
  simp [placed, covers, cover]

lemma placed_injective : Function.Injective (placed : (Slot e → Conf m r (V k)) → Fin m → Finset (V (k + 1 + e))) := by
  intro ω ω' h
  funext p
  apply Subtype.ext
  funext i
  ext x
  obtain ⟨v, hv⟩ := loc_bijective.2 (p, x)
  have h1 : slot v = p := congrArg Prod.fst hv
  have h2 : tl v = x := congrArg Prod.snd hv
  have h3 : v ∈ placed ω i ↔ v ∈ placed ω' i := by rw [h]
  simpa [placed, h1, h2] using h3

lemma placed_disjoint (ω : Slot e → Conf m r (V k)) {i j : Fin m} (h : i ≠ j) : Disjoint (placed ω i) (placed ω j) := by
  rw [disjoint_left]
  intro v hv hv'
  exact disjoint_left.mp ((ω (slot v)).2.2 i j h) (mem_filter.mp hv).2 (mem_filter.mp hv').2

lemma placed_card (ω : Slot e → Conf m r (V k)) (i : Fin m) : (placed ω i).card = 2 ^ (e + 1) * r := by
  have h1 : ((placed ω i).card : ℝ) = ∑ v : V (k + 1 + e), (if tl v ∈ (ω (slot v)).1 i then (1 : ℝ) else 0) := by
    rw [placed, sum_boole]
  rw [sum_loc (fun p x => if x ∈ (ω p).1 i then (1 : ℝ) else 0)] at h1
  have h2 (p : Slot e) : ∑ x, (if x ∈ (ω p).1 i then (1 : ℝ) else 0) = r := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter, (ω p).2.1 i]
  simp_rw [h2] at h1
  rw [sum_const, card_univ, Fintype.card_prod, card_V, Fintype.card_bool, nsmul_eq_mul] at h1
  rw [pow_succ]
  exact_mod_cast h1

/-- The holes are balanced in every core subcube. -/
lemma placed_balanced (ω : Slot e → Conf m r (V k)) (I : Finset (Fin m)) (v : V (k + 1 + e)) :
    ∑ u ∈ cell (k + 1) v, cs (k + 1) u * ind (I.biUnion (placed ω)) u = 0 := by
  have h1 (u : V (k + 1 + e)) : u ∈ cell (k + 1) v ↔ hi u = hi v := by
    constructor
    · intro h
      funext j
      exact (mem_filter.mp h).2 (Fin.natAdd (k + 1) j) (by simp)
    · intro h
      refine mem_filter.mpr ⟨mem_univ _, fun i hi' => ?_⟩
      refine Fin.addCases (fun i hi' => ?_) (fun j _ => ?_) i hi'
      · have := i.isLt
        simp at hi'
        omega
      · exact congrFun h j
  have h2 (u : V (k + 1 + e)) : cs (k + 1) u = if par u then 1 else -1 := by
    unfold par
    rcases cs_val (k + 1) u with h | h <;> rw [h] <;> norm_num
  let F : Slot e → V k → ℝ := fun p x => if p.1 = hi v then (if p.2 then 1 else -1) * (if x ∈ cover I (ω p).1 then 1 else 0) else 0
  have h3 : ∑ u ∈ cell (k + 1) v, cs (k + 1) u * ind (I.biUnion (placed ω)) u = ∑ u : V (k + 1 + e), F (slot u) (tl u) := by
    have h5 : ∑ u ∈ cell (k + 1) v, cs (k + 1) u * ind (I.biUnion (placed ω)) u =
        ∑ u, if u ∈ cell (k + 1) v then cs (k + 1) u * ind (I.biUnion (placed ω)) u else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [h5]
    refine sum_congr rfl fun u _ => ?_
    have h6 : ind (I.biUnion (placed ω)) u = if tl u ∈ cover I (ω (slot u)).1 then 1 else 0 := by
      unfold ind
      congr 1
      rw [mem_union]
      simp [covers]
    rw [h2, h6]
    simp only [h1]
    rfl
  rw [h3, sum_loc]
  have h4 (p : Slot e) : ∑ x, F p x = if p.1 = hi v then (if p.2 then 1 else -1) * ((I.card : ℝ) * r) else 0 := by
    simp only [F]
    split
    · rw [← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter, cover_card I (ω p).2]
      push_cast
      rfl
    · exact sum_const_zero
  simp_rw [h4]
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun y _ => ?_
  rw [Fintype.sum_bool]
  split
  · simp
  · simp

/-! ### Averages of the indicator -/

/-- Number of neighbors in `H`. -/
lemma avV_ind {d : ℕ} (H : Finset (V d)) (v : V d) : avV (ind H) v = (nbrs H v).card / d := by
  unfold avV ind nbrs
  rw [sum_boole]

/-- The number of neighbors, in terms of the noncore directions. -/
lemma nbrs_le (H : Finset (V (k + 1 + e))) (v : V (k + 1 + e)) :
    ((nbrs H v).card : ℝ) ≤ k + 1 + ∑ j : Fin e, ind H (bitFlip (Fin.natAdd (k + 1) j) v) := by
  have h : ((nbrs H v).card : ℝ) = ∑ i, ind H (bitFlip i v) := by
    unfold nbrs ind
    rw [sum_boole]
  rw [h, Fin.sum_univ_add]
  refine add_le_add ?_ le_rfl
  refine (sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
  · unfold ind
    split <;> norm_num
  · simp

/-- The pairs of distinct noncore directions. -/
def pairs (e : ℕ) : Finset (Fin e × Fin e) := univ.filter fun q => q.1 < q.2

/-- The double sum over the directions, with the noncore pairs separated. -/
lemma double_sum (H : Finset (V (k + 1 + e))) {η M : ℝ} (hη : 0 ≤ η) (hM : ∀ v, ((nbrs H v).card : ℝ) ≤ M)
    (v : V (k + 1 + e)) {lam : ℝ}
    (hl : |∑ q ∈ pairs e, (ind H (bitFlip (Fin.natAdd (k + 1) q.1) (bitFlip (Fin.natAdd (k + 1) q.2) v)) - η)| ≤ lam) :
    |∑ i, ∑ j, (ind H (bitFlip i (bitFlip j v)) - η)| ≤
      2 * lam + 2 * (k + 1) * M + ((k + 1 + e : ℕ) : ℝ) * ind H v + 3 * (k + 1) * ((k + 1 + e : ℕ) : ℝ) * η := by
  generalize hd : ((k + 1 + e : ℕ) : ℝ) = D
  have hD : (k : ℝ) + 1 + e = D := by rw [← hd]; push_cast; ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hD0 : 0 ≤ D := by linarith
  have hi0 (u : V (k + 1 + e)) : 0 ≤ ind H u := by unfold ind; split <;> norm_num
  have hd1 : ((k : ℝ) + 1) ≤ D := by linarith
  -- a row with a core direction
  have hrow (u : V (k + 1 + e)) : |∑ j, (ind H (bitFlip j u) - η)| ≤ M + D * η := by
    have h1 : ∑ j, ind H (bitFlip j u) = (nbrs H u).card := by
      unfold nbrs ind
      rw [sum_boole]
    rw [sum_sub_distrib, h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hd]
    have h2 := hM u
    have h3 : (0 : ℝ) ≤ (nbrs H u).card := Nat.cast_nonneg _
    have h4 : 0 ≤ D * η := by positivity
    rw [abs_le]
    constructor <;> linarith
  -- the noncore square
  have hsq : ∑ a : Fin e, ∑ b : Fin e, (ind H (bitFlip (Fin.natAdd (k + 1) a) (bitFlip (Fin.natAdd (k + 1) b) v)) - η) =
      2 * ∑ q ∈ pairs e, (ind H (bitFlip (Fin.natAdd (k + 1) q.1) (bitFlip (Fin.natAdd (k + 1) q.2) v)) - η) +
        e * (ind H v - η) := by
    set F : Fin e → Fin e → ℝ := fun a b => ind H (bitFlip (Fin.natAdd (k + 1) a) (bitFlip (Fin.natAdd (k + 1) b) v)) - η
    have hs (a b : Fin e) : F a b = F b a := by simp only [F]; rw [flip_swap]
    have h1 : ∑ a, ∑ b, F a b = ∑ a, ∑ b, ((if a < b then F a b else 0) + (if b < a then F a b else 0) + (if a = b then F a b else 0)) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.not_gt, h.ne]
      · simp [h]
      · simp [h, h.not_gt, h.ne']
    have h2 : ∑ q ∈ pairs e, F q.1 q.2 = ∑ a, ∑ b, if a < b then F a b else 0 := by
      rw [pairs, sum_filter, Fintype.sum_prod_type]
    have h3 : ∑ a, ∑ b, (if b < a then F a b else 0) = ∑ a, ∑ b, if a < b then F a b else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hs]
    have h4 : ∑ a, ∑ b, (if a = b then F a b else 0) = e * (ind H v - η) := by
      simp only [sum_ite_eq, mem_univ, ite_true]
      have : ∀ a, F a a = ind H v - η := fun a => by simp only [F]; rw [RuskeySavage.flip_flip]
      simp_rw [this]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1]
    simp only [sum_add_distrib]
    rw [h3, h4, ← h2]
    ring
  -- the split
  have hsplit : ∑ i, ∑ j, (ind H (bitFlip i (bitFlip j v)) - η) =
      ∑ a : Fin (k + 1), ∑ j, (ind H (bitFlip (Fin.castAdd e a) (bitFlip j v)) - η) +
      (∑ a : Fin e, ∑ b : Fin (k + 1), (ind H (bitFlip (Fin.natAdd (k + 1) a) (bitFlip (Fin.castAdd e b) v)) - η) +
      ∑ a : Fin e, ∑ b : Fin e, (ind H (bitFlip (Fin.natAdd (k + 1) a) (bitFlip (Fin.natAdd (k + 1) b) v)) - η)) := by
    rw [Fin.sum_univ_add]
    congr 1
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => Fin.sum_univ_add _
  have p1 : |∑ a : Fin (k + 1), ∑ j, (ind H (bitFlip (Fin.castAdd e a) (bitFlip j v)) - η)| ≤ (k + 1) * (M + D * η) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (M + D * η) fun a _ => ?_).trans ?_)
    · have := hrow (bitFlip (Fin.castAdd e a) v)
      refine le_trans (le_of_eq ?_) this
      congr 1
      exact sum_congr rfl fun j _ => by rw [flip_swap]
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact le_rfl
  have p2 : |∑ a : Fin e, ∑ b : Fin (k + 1), (ind H (bitFlip (Fin.natAdd (k + 1) a) (bitFlip (Fin.castAdd e b) v)) - η)| ≤
      (k + 1) * (M + D * η) := by
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (M + D * η) fun b _ => ?_).trans ?_)
    · set u := bitFlip (Fin.castAdd e b) v
      have h1 : ∑ a : Fin e, ind H (bitFlip (Fin.natAdd (k + 1) a) u) ≤ M := by
        refine le_trans ?_ (hM u)
        have h2 : ((nbrs H u).card : ℝ) = ∑ i, ind H (bitFlip i u) := by
          unfold nbrs ind
          rw [sum_boole]
        rw [h2, Fin.sum_univ_add]
        exact le_add_of_nonneg_left (sum_nonneg fun _ _ => hi0 _)
      have h3 : 0 ≤ ∑ a : Fin e, ind H (bitFlip (Fin.natAdd (k + 1) a) u) := sum_nonneg fun _ _ => hi0 _
      have h4 : (e : ℝ) * η ≤ D * η := mul_le_mul_of_nonneg_right (by linarith) hη
      have h5 : 0 ≤ e * η := by positivity
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, abs_le]
      constructor <;> linarith
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact le_rfl
  have p3 : |∑ a : Fin e, ∑ b : Fin e, (ind H (bitFlip (Fin.natAdd (k + 1) a) (bitFlip (Fin.natAdd (k + 1) b) v)) - η)| ≤
      2 * lam + D * ind H v + D * η := by
    rw [hsq]
    have h1 := abs_le.mp hl
    have h2 : (e : ℝ) ≤ D := by linarith
    have h3 : (e : ℝ) * ind H v ≤ D * ind H v := mul_le_mul_of_nonneg_right h2 (hi0 v)
    have h4 : (e : ℝ) * η ≤ D * η := mul_le_mul_of_nonneg_right h2 hη
    have h5 : 0 ≤ (e : ℝ) * ind H v := mul_nonneg (Nat.cast_nonneg _) (hi0 v)
    have h6 : 0 ≤ (e : ℝ) * η := by positivity
    rw [abs_le]
    constructor <;> linarith
  rw [hsplit]
  have h1 := (abs_add_le _ _).trans (add_le_add p1 ((abs_add_le _ _).trans (add_le_add p2 p3)))
  have h2 : D * η ≤ (k + 1) * (D * η) := le_mul_of_one_le_left (by positivity) (by linarith)
  linarith

/-- The third average of the indicator is almost constant. -/
theorem third_average (H : Finset (V (k + 1 + e))) {η M lam : ℝ} (hη : 0 ≤ η)
    (hM : ∀ v, ((nbrs H v).card : ℝ) ≤ M)
    (hl : ∀ v : V (k + 1 + e),
      |∑ q ∈ pairs e, (ind H (bitFlip (Fin.natAdd (k + 1) q.1) (bitFlip (Fin.natAdd (k + 1) q.2) v)) - η)| ≤ lam)
    (v : V (k + 1 + e)) :
    |avV (avV (avV (ind H))) v - η| ≤
      (2 * lam + 2 * (k + 1) * M + M + 3 * (k + 1) * ((k + 1 + e : ℕ) : ℝ) * η) / ((k + 1 + e : ℕ) : ℝ) ^ 2 := by
  have hds := double_sum H hη hM
  generalize hd' : ((k + 1 + e : ℕ) : ℝ) = D at *
  have hd : 0 < D := by rw [← hd']; positivity
  have h2 (u : V (k + 1 + e)) : avV (avV (ind H)) u - η = (∑ i, ∑ j, (ind H (bitFlip i (bitFlip j u)) - η)) / D ^ 2 := by
    have h3 : ∑ i : Fin (k + 1 + e), ∑ j : Fin (k + 1 + e), (ind H (bitFlip i (bitFlip j u)) - η) =
        ∑ i : Fin (k + 1 + e), ∑ j : Fin (k + 1 + e), ind H (bitFlip j (bitFlip i u)) - D ^ 2 * η := by
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hd']
      rw [sum_comm]
      ring
    rw [h3]
    unfold avV
    rw [← sum_div, hd']
    field_simp
  have h4' (g : V (k + 1 + e) → ℝ) : avV g v - η = (∑ i, (g (bitFlip i v) - η)) / D := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hd']
    unfold avV
    rw [hd']
    field_simp
  have h4 := h4' (avV (avV (ind H)))
  rw [h4, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  set K := 2 * lam + 2 * (k + 1) * M + 3 * (k + 1) * D * η
  have h5 (i : Fin (k + 1 + e)) : |avV (avV (ind H)) (bitFlip i v) - η| ≤ (K + D * ind H (bitFlip i v)) / D ^ 2 := by
    rw [h2, abs_div, abs_of_pos (show 0 < D ^ 2 by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := hds (bitFlip i v) (hl _)
    simp only [K]
    linarith
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h5 i).trans ?_)
  rw [← sum_div, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hd']
  have h6 : ∑ i, ind H (bitFlip i v) = (nbrs H v).card := by
    unfold nbrs ind
    rw [sum_boole]
  rw [h6, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left (hM v) hd.le
  simp only [K]
  linarith

end GrayFine.Contact
