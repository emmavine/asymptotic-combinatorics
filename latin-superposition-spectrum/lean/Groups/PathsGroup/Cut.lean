module

public import Groups.PathsGroup.Defs

/-!
# The cut experiment

`T w σ τ t x`: the vertex number `t` of the path with the colours `w` whose vertex number `τ` is `x`. If the colours of one segment
`f_s, …, f_(s+L-1)` are chosen last, the number of choices for which the path closes is the number of words of the walk on pairs
(`cut_iff`). Hence an event which does not depend on the segment can be counted with a free vertex in the middle (`cut_count`).
-/

@[expose] public section

namespace Groups.PG

open Finset

variable {G : Type} [Group G]

/-- One step along the colour `z` from the side `s`. -/
def stE (s : Fin 2) (z : G) : G ≃ G where
  toFun x := if s = 0 then x⁻¹ * z else z * x⁻¹
  invFun y := if s = 0 then z * y⁻¹ else y⁻¹ * z
  left_inv x := by dsimp only; split_ifs <;> group
  right_inv y := by dsimp only; split_ifs <;> group

lemma stE_inj {s : Fin 2} {z z' x : G} (h : stE s z x = stE s z' x) : z = z' := by
  change (if s = 0 then x⁻¹ * z else z * x⁻¹) = (if s = 0 then x⁻¹ * z' else z' * x⁻¹) at h
  split_ifs at h
  exacts [mul_left_cancel h, mul_right_cancel h]

lemma stE_symm_inj {s : Fin 2} {z z' x : G} (h : (stE s z).symm x = (stE s z').symm x) : z = z' := by
  change (if s = 0 then z * x⁻¹ else x⁻¹ * z) = (if s = 0 then z' * x⁻¹ else x⁻¹ * z') at h
  split_ifs at h
  exacts [mul_right_cancel h, mul_left_cancel h]

/-- From the vertex `0` to the vertex `t`. -/
def Ph (w : ℕ → G) (σ : Fin 2) : ℕ → (G ≃ G)
  | 0 => Equiv.refl G
  | t + 1 => (Ph w σ t).trans (stE (side σ t) (w t))

/-- From the vertex `τ` to the vertex `t`. -/
def T (w : ℕ → G) (σ : Fin 2) (τ t : ℕ) : G ≃ G := (Ph w σ τ).symm.trans (Ph w σ t)

section T

variable (w : ℕ → G) (σ : Fin 2)

@[simp] lemma T_self (t : ℕ) (x : G) : T w σ t t x = x := by simp [T]

lemma T_trans (τ t r : ℕ) (x : G) : T w σ t r (T w σ τ t x) = T w σ τ r x := by simp [T]

lemma T_eq_iff {τ t : ℕ} {x y : G} : T w σ τ t x = y ↔ x = T w σ t τ y := by
  constructor
  · rintro rfl; rw [T_trans, T_self]
  · rintro rfl; rw [T_trans, T_self]

lemma T_succ (τ t : ℕ) (x : G) : T w σ τ (t + 1) x = stE (side σ t) (w t) (T w σ τ t x) := rfl

lemma T_back (τ t : ℕ) (x : G) : T w σ τ t x = (stE (side σ t) (w t)).symm (T w σ τ (t + 1) x) := by
  rw [T_succ, Equiv.symm_apply_apply]

variable {w}

lemma T_congr_le {w' : ℕ → G} {τ t : ℕ} (h : τ ≤ t) (hw : ∀ j, τ ≤ j → j < t → w j = w' j) (x : G) : T w σ τ t x = T w' σ τ t x := by
  induction t, h using Nat.le_induction with
  | base => rw [T_self, T_self]
  | succ t ht ih => rw [T_succ, T_succ, ih fun j h1 h2 => hw j h1 (by omega), hw t ht (by omega)]

/-- A vertex depends only on the colours between. -/
lemma T_congr {w' : ℕ → G} {τ t : ℕ} (hw : ∀ j, min τ t ≤ j → j < max τ t → w j = w' j) (x : G) : T w σ τ t x = T w' σ τ t x := by
  rcases le_total τ t with h | h
  · exact T_congr_le σ h (fun j h1 h2 => hw j (by omega) (by omega)) x
  · rw [T_eq_iff, T_congr_le σ h (fun j h1 h2 => hw j (by omega) (by omega)), T_trans, T_self]

end T

lemma side_add {σ : Fin 2} {t : ℕ} (h : Even t) : side σ t = σ := by unfold side; rw [if_pos (Nat.even_iff.1 h)]

lemma side_step (σ : Fin 2) (t : ℕ) : side σ (t + 1) = 1 - side σ t := by
  unfold side
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg (by omega)]
    fin_cases σ <;> rfl

lemma vert_eq {m : ℕ} (D : Data G) (c : Fin (m + 2) → G) (t : ℕ) : vert D c t = T (word D c) D.σ 0 t D.u := by
  induction t with
  | zero => rw [T_self]; rfl
  | succ t ih => rw [T_succ, ← ih]; rfl

/-! ## Two paths at the same time -/

/-- The row first. -/
def pairOf (s : Fin 2) (a b : G) : G × G := if s = 0 then (a, b) else (b, a)

lemma pairOf_inj {s : Fin 2} {a b a' b' : G} : pairOf s a b = pairOf s a' b' ↔ a = a' ∧ b = b' := by
  unfold pairOf
  split_ifs <;> simp [and_comm]

lemma walk_pairOf (s : Fin 2) (z a b : G) : walk (pairOf s a b) z = pairOf (1 - s) (stE s z a) (stE (1 - s) z b) := by
  fin_cases s <;> simp [walk, pairOf, stE]

lemma walks_nil (z : Fin 0 → G) (p : G × G) : walks z p = p := by simp [walks]

lemma walks_succ {m : ℕ} (z : Fin (m + 1) → G) (p : G × G) : walks z p = walks (fun i => z i.succ) (walk p (z 0)) := by
  unfold walks
  rw [List.ofFn_succ, List.foldl_cons]

/-- Two paths with the same colours, starting on opposite sides. -/
lemma walks_paths (w w' : ℕ → G) (σ : Fin 2) (L : ℕ) : ∀ (p q : ℕ) (a b : G) (y : Fin L → G), (∀ k : Fin L, w (p + k) = y k) →
    (∀ k : Fin L, w' (q + k) = y k) → side σ q = 1 - side σ p →
    walks y (pairOf (side σ p) a b) = pairOf (side σ (p + L)) (T w σ p (p + L) a) (T w' σ q (q + L) b) := by
  induction L with
  | zero => intro p q a b y _ _ _; rw [walks_nil, add_zero, add_zero, T_self, T_self]
  | succ L ih =>
    intro p q a b y h1 h2 h3
    have e1 : w p = y 0 := h1 0
    have e2 : w' q = y 0 := h2 0
    rw [walks_succ, walk_pairOf, ← side_step, ih (p + 1) (q + 1)]
    · have h4 : side σ q = side σ (p + 1) := by rw [side_step, h3]
      have g1 : stE (side σ p) (y 0) a = T w σ p (p + 1) a := by rw [T_succ, T_self, e1]
      have g2 : stE (side σ (p + 1)) (y 0) b = T w' σ q (q + 1) b := by rw [T_succ, T_self, h4, e2]
      rw [g1, g2, T_trans, T_trans, show p + 1 + L = p + (L + 1) by ring, show q + 1 + L = q + (L + 1) by ring]
    · intro k
      rw [← h1 k.succ, Fin.val_succ]; congr 1; ring
    · intro k
      rw [← h2 k.succ, Fin.val_succ]; congr 1; ring
    · rw [side_step, side_step, h3]

/-! ## Change of the colours of a segment -/

section Rep

variable {m : ℕ} (s L : ℕ)

/-- The colours `2 + s, …, 2 + s + L - 1` are replaced by `y`. -/
def rep (c : Fin (m + 2) → G) (y : Fin L → G) : Fin (m + 2) → G := fun i =>
  if h : 2 + s ≤ i.1 ∧ i.1 < 2 + s + L then y ⟨i.1 - (2 + s), by omega⟩ else c i

/-- The edges of the segment. -/
def Seg (m s L t : ℕ) : Prop := (2 + s ≤ t ∧ t < 2 + s + L) ∨ (m + 5 + s ≤ t ∧ t < m + 5 + s + L)

variable (D : Data G) {s L}

lemma word_mid (c : Fin (m + 2) → G) {t : ℕ} (h : t < m + 2) : word D c t = c ⟨t, h⟩ := by
  unfold word
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · rfl

lemma word_mid' (c : Fin (m + 2) → G) {t : ℕ} (h : m + 5 ≤ t) (h' : t < 2 * m + 5) : word D c t = c ⟨t - (m + 3), by omega⟩ := by
  unfold word
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    dif_pos (by omega)]

lemma word_a (c : Fin (m + 2) → G) : word D c (m + 2) = D.a := by
  unfold word
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_pos rfl]

lemma word_d (c : Fin (m + 2) → G) : word D c (m + 3) = D.d := by
  unfold word
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos rfl]

lemma word_mu (c : Fin (m + 2) → G) : word D c (m + 4) = D.mu := by
  unfold word
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma word_lam (c : Fin (m + 2) → G) : word D c (2 * m + 5) = D.lam := by
  unfold word
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    dif_neg (by omega), if_pos rfl]

lemma word_h' (c : Fin (m + 2) → G) : word D c (2 * m + 6) = c 1 := by
  unfold word
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    dif_neg (by omega), if_neg (by omega), if_pos rfl]

lemma word_h (c : Fin (m + 2) → G) {t : ℕ} (h : 2 * m + 7 ≤ t) : word D c t = c 0 := by
  unfold word
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    dif_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- Two words agree at `t` if the colours used at `t` agree. -/
lemma word_congr {c c' : Fin (m + 2) → G} {t : ℕ} (h1 : ∀ h : t < m + 2, c ⟨t, h⟩ = c' ⟨t, h⟩)
    (h2 : ∀ (h : m + 5 ≤ t) (h' : t < 2 * m + 5), c ⟨t - (m + 3), by omega⟩ = c' ⟨t - (m + 3), by omega⟩)
    (h3 : t = 2 * m + 6 → c 1 = c' 1) (h4 : 2 * m + 7 ≤ t → c 0 = c' 0) : word D c t = word D c' t := by
  rcases lt_or_ge t (m + 2) with h | h
  · rw [word_mid D c h, word_mid D c' h, h1]
  · rcases (by omega : t = m + 2 ∨ t = m + 3 ∨ t = m + 4 ∨ (m + 5 ≤ t ∧ t < 2 * m + 5) ∨ t = 2 * m + 5 ∨ t = 2 * m + 6 ∨ 2 * m + 7 ≤ t)
      with rfl | rfl | rfl | ⟨h, h'⟩ | rfl | rfl | h
    · rw [word_a, word_a]
    · rw [word_d, word_d]
    · rw [word_mu, word_mu]
    · rw [word_mid' D c h h', word_mid' D c' h h', h2 h h']
    · rw [word_lam, word_lam]
    · rw [word_h', word_h', h3 rfl]
    · rw [word_h D c h, word_h D c' h, h4 h]

lemma rep_out {c : Fin (m + 2) → G} {y : Fin L → G} {i : Fin (m + 2)} (h : ¬(2 + s ≤ i.1 ∧ i.1 < 2 + s + L)) :
    rep s L c y i = c i := dif_neg h

lemma word_rep (hs : s + L ≤ m) (c : Fin (m + 2) → G) (y : Fin L → G) {t : ℕ} (h : ¬Seg m s L t) :
    word D (rep s L c y) t = word D c t := by
  unfold Seg at h
  refine word_congr D (fun h1 => rep_out ?_) (fun h1 h2 => rep_out ?_) (fun _ => rep_out ?_) fun _ => rep_out ?_
  · dsimp only; omega
  · dsimp only; omega
  · rw [Fin.val_one]; omega
  · rw [Fin.val_zero]; omega

lemma word_rep1 (hs : s + L ≤ m) (c : Fin (m + 2) → G) (y : Fin L → G) (k : Fin L) : word D (rep s L c y) (2 + s + k) = y k := by
  have hk := k.2
  rw [word_mid D _ (by omega : 2 + s + k.1 < m + 2)]
  unfold rep
  rw [dif_pos (by dsimp only; omega)]
  congr 1
  exact Fin.ext (by dsimp only; omega)

lemma word_rep2 (hs : s + L ≤ m) (c : Fin (m + 2) → G) (y : Fin L → G) (k : Fin L) : word D (rep s L c y) (m + 5 + s + k) = y k := by
  have hk := k.2
  rw [word_mid' D _ (by omega) (by omega)]
  unfold rep
  rw [dif_pos (by dsimp only; omega)]
  congr 1
  exact Fin.ext (by dsimp only; omega)

variable (s L)

/-- The two pairs between which the segment must lead. -/
def pIn (c : Fin (m + 2) → G) (g : G) : G × G :=
  pairOf D.σ (T (word D c) D.σ 0 (2 + s) D.u) (T (word D c) D.σ (m + 2) (m + 5 + s) g)

def pOut (c : Fin (m + 2) → G) (g : G) : G × G :=
  pairOf D.σ (T (word D c) D.σ (m + 2) (2 + s + L) g) (T (word D c) D.σ (2 * m + 8) (m + 5 + s + L) D.v)

variable {s L}

/-- **The cut**: the path closes, with the vertex `g` in the middle, if and only if the segment leads from pair to pair. -/
theorem cut_iff (hs : s + L ≤ m) (es : Even s) (eL : Even L) (em : Even m) (c : Fin (m + 2) → G) (y : Fin L → G) (g : G) :
    (vert D (rep s L c y) (2 * m + 8) = D.v ∧ vert D (rep s L c y) (m + 2) = g) ↔ walks y (pIn s D c g) = pOut s L D c g := by
  set w := word D c with hw
  set w' := word D (rep s L c y) with hw'
  have loc : ∀ τ t, (∀ j, min τ t ≤ j → j < max τ t → ¬Seg m s L j) → ∀ x, T w D.σ τ t x = T w' D.σ τ t x := fun τ t h x =>
    T_congr D.σ (fun j h1 h2 => (word_rep D hs c y (h j h1 h2)).symm) x
  have s1 : side D.σ (2 + s) = D.σ := side_add (even_two.add es)
  have s2 : side D.σ (m + 5 + s) = 1 - D.σ := by
    have : side D.σ (m + 4 + s) = D.σ := side_add ((em.add (by decide)).add es)
    rw [show m + 5 + s = m + 4 + s + 1 by ring, side_step, this]
  have s3 : side D.σ (2 + s + L) = D.σ := side_add ((even_two.add es).add eL)
  have h1 : walks y (pIn s D c g) = pairOf D.σ (T w' D.σ 0 (2 + s + L) D.u) (T w' D.σ (m + 2) (m + 5 + s + L) g) := by
    unfold pIn
    rw [← hw, loc 0 (2 + s) (fun j h1 h2 => by unfold Seg; omega), loc (m + 2) (m + 5 + s) (fun j h1 h2 => by unfold Seg; omega)]
    have := walks_paths w' w' D.σ L (2 + s) (m + 5 + s) (T w' D.σ 0 (2 + s) D.u) (T w' D.σ (m + 2) (m + 5 + s) g) y
      (word_rep1 D hs c y) (word_rep2 D hs c y) (by rw [s1, s2])
    rw [s1, s3, T_trans, T_trans] at this
    exact this
  rw [h1]
  unfold pOut
  rw [← hw, loc (m + 2) (2 + s + L) (fun j h1 h2 => by unfold Seg; omega),
    loc (2 * m + 8) (m + 5 + s + L) (fun j h1 h2 => by unfold Seg; omega), pairOf_inj, vert_eq, vert_eq, ← hw']
  have g1 : T w' D.σ 0 (2 + s + L) D.u = T w' D.σ (m + 2) (2 + s + L) g ↔ T w' D.σ 0 (m + 2) D.u = g := by
    rw [← T_trans w' D.σ 0 (m + 2) (2 + s + L)]
    exact (T w' D.σ (m + 2) (2 + s + L)).injective.eq_iff
  have g2 : T w' D.σ (m + 2) (m + 5 + s + L) g = T w' D.σ (2 * m + 8) (m + 5 + s + L) D.v ↔ T w' D.σ (m + 2) (2 * m + 8) g = D.v := by
    rw [← T_trans w' D.σ (m + 2) (2 * m + 8) (m + 5 + s + L)]
    exact (T w' D.σ (2 * m + 8) (m + 5 + s + L)).injective.eq_iff
  rw [g1, g2]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨h3, by rw [← h3, T_trans]; exact h2⟩
  · rintro ⟨h2, h3⟩
    exact ⟨by rw [← T_trans w' D.σ 0 (m + 2), h2]; exact h3, h2⟩

variable [Fintype G] [DecidableEq G]

/-- Double counting: the segment can be chosen again. -/
lemma sum_rep (hs : s + L ≤ m) (Q : (Fin (m + 2) → G) → Prop) [DecidablePred Q] :
    Fintype.card G ^ L * (univ.filter Q).card = ∑ c : Fin (m + 2) → G, (univ.filter fun y : Fin L → G => Q (rep s L c y)).card := by
  let seg : (Fin (m + 2) → G) → (Fin L → G) := fun c k => c ⟨2 + s + k, by have := k.2; omega⟩
  have inv : Function.Involutive fun q : (Fin (m + 2) → G) × (Fin L → G) => (rep s L q.1 q.2, seg q.1) := by
    rintro ⟨c, y⟩
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · simp only [rep, seg]
      split_ifs with h
      · congr 1; exact Fin.ext (by dsimp only; omega)
      · rfl
    · have := k.2
      simp only [rep, seg]
      rw [dif_pos (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
  have h1 : ∑ c : Fin (m + 2) → G, (univ.filter fun y : Fin L → G => Q (rep s L c y)).card =
      ∑ q : (Fin (m + 2) → G) × (Fin L → G), if Q (rep s L q.1 q.2) then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun c _ => by rw [card_filter]
  have h2 : (∑ q : (Fin (m + 2) → G) × (Fin L → G), if Q (rep s L q.1 q.2) then 1 else 0) =
      ∑ q : (Fin (m + 2) → G) × (Fin L → G), if Q q.1 then 1 else 0 :=
    Equiv.sum_comp inv.toPerm fun q : (Fin (m + 2) → G) × (Fin L → G) => if Q q.1 then 1 else 0
  rw [h1, h2, Fintype.sum_prod_type]
  rw [card_filter, Finset.mul_sum]
  exact sum_congr rfl fun c _ => by
    change _ = ∑ _y : Fin L → G, if Q c then 1 else 0
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]

/-- **Counting an event with a cut.** -/
theorem cut_count (hs : s + L ≤ m) (es : Even s) (eL : Even L) (em : Even m) {B : ℝ}
    (hB : ∀ p p' : G × G, ((univ.filter fun y : Fin L → G => walks y p = p').card : ℝ) ≤ B)
    (E' : (Fin (m + 2) → G) → Prop) [DecidablePred E'] (E : (Fin (m + 2) → G) → G → Prop) [∀ c g, Decidable (E c g)]
    (h1 : ∀ c, vert D c (2 * m + 8) = D.v → E' c → E c (vert D c (m + 2))) (h2 : ∀ c y g, E (rep s L c y) g → E c g) :
    (Fintype.card G : ℝ) ^ L * (((closing D m).filter E').card : ℝ) ≤ B * ∑ g, ((univ.filter fun c => E c g).card : ℝ) := by
  have a1 : ((closing D m).filter E').card ≤
      ∑ g, (univ.filter fun c => (vert D c (2 * m + 8) = D.v ∧ vert D c (m + 2) = g) ∧ E c g).card := by
    rw [card_eq_sum_card_fiberwise (f := fun c => vert D c (m + 2)) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    refine sum_le_sum fun g _ => card_le_card fun c hc => ?_
    obtain ⟨hc, h3⟩ := mem_filter.1 hc
    obtain ⟨hc, h4⟩ := mem_filter.1 hc
    have h5 := (mem_filter.1 hc).2
    exact mem_filter.2 ⟨mem_univ _, ⟨h5, h3⟩, h3 ▸ h1 c h5 h4⟩
  have a2 : ∀ g, ((Fintype.card G ^ L * (univ.filter fun c => (vert D c (2 * m + 8) = D.v ∧ vert D c (m + 2) = g) ∧ E c g).card : ℕ) : ℝ) ≤
      B * ((univ.filter fun c => E c g).card : ℝ) := by
    intro g
    rw [sum_rep hs, Nat.cast_sum]
    have a3 : ∀ c, ((univ.filter fun y : Fin L → G => (vert D (rep s L c y) (2 * m + 8) = D.v ∧ vert D (rep s L c y) (m + 2) = g) ∧
        E (rep s L c y) g).card : ℝ) ≤ if E c g then B else 0 := by
      intro c
      split_ifs with h
      · refine le_trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)) (hB (pIn s D c g) (pOut s L D c g))
        exact mem_filter.2 ⟨mem_univ _, (cut_iff D hs es eL em c y g).1 (mem_filter.1 hy).2.1⟩
      · rw [filter_eq_empty_iff.2 fun y _ hy => h (h2 c y g hy.2), card_empty, Nat.cast_zero]
    refine (sum_le_sum fun c _ => a3 c).trans_eq ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  calc (Fintype.card G : ℝ) ^ L * (((closing D m).filter E').card : ℝ)
      ≤ (Fintype.card G : ℝ) ^ L * ((∑ g, (univ.filter fun c => (vert D c (2 * m + 8) = D.v ∧ vert D c (m + 2) = g) ∧ E c g).card : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.2 a1) (by positivity)
    _ = ∑ g, ((Fintype.card G ^ L * (univ.filter fun c => (vert D c (2 * m + 8) = D.v ∧ vert D c (m + 2) = g) ∧ E c g).card : ℕ) : ℝ) := by
        push_cast; rw [Finset.mul_sum]
    _ ≤ _ := by rw [Finset.mul_sum]; exact sum_le_sum fun g _ => a2 g

/-- **The number of closing words**, from below. -/
theorem closing_count (em : Even m) {B : ℝ}
    (hB : ∀ (c : Fin (m + 2) → G) (g : G), B ≤ ((univ.filter fun y : Fin m → G => walks y (pIn 0 D c g) = pOut 0 m D c g).card : ℝ)) :
    B * (Fintype.card G : ℝ) ^ (m + 3) ≤ (Fintype.card G : ℝ) ^ m * ((closing D m).card : ℝ) := by
  have a1 : (closing D m).card = ∑ g, (univ.filter fun c : Fin (m + 2) → G => vert D c (2 * m + 8) = D.v ∧ vert D c (m + 2) = g).card := by
    rw [card_eq_sum_card_fiberwise (f := fun c => vert D c (m + 2)) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    refine sum_congr rfl fun g _ => ?_
    unfold closing
    rw [filter_filter]
  have a2 : ∀ g, B * (Fintype.card G : ℝ) ^ (m + 2) ≤
      ((Fintype.card G ^ m * (univ.filter fun c : Fin (m + 2) → G => vert D c (2 * m + 8) = D.v ∧ vert D c (m + 2) = g).card : ℕ) : ℝ) := by
    intro g
    rw [sum_rep (s := 0) (L := m) (by omega), Nat.cast_sum]
    refine le_trans (le_of_eq ?_) (card_nsmul_le_sum univ _ B fun c _ => ?_)
    · rw [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    · refine (hB c g).trans (le_of_eq ?_)
      congr 2
      ext y
      simp only [mem_filter, mem_univ, true_and]
      exact (cut_iff D (by omega) (by decide) em em c y g).symm
  rw [a1]
  push_cast
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (card_nsmul_le_sum univ _ (B * (Fintype.card G : ℝ) ^ (m + 2)) fun g _ => ?_)
  · rw [card_univ, nsmul_eq_mul]; ring
  · have := a2 g; push_cast at this; exact this

end Rep

end Groups.PG
