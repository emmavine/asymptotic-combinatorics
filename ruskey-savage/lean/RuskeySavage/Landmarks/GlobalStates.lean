module

public import RuskeySavage.Statements.Landmarks
public import RuskeySavage.Tools.DispersionOfProducts

@[expose] public section

/-!
# The landmark theorem: abstract circuit interface on global states

A state is the permutation `w` of the pieces (landmarks included). A circuit `c` acts by `w ↦ w * sg c`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Frame (n k : ℕ) where
  P : ι → ι → ℝ
  ex : ι → Prop
  en : ι → Prop
  lev : ι → ZMod k
  Om : Finset (Equiv.Perm ι)
  mu : Equiv.Perm ι → ℝ
  K : Equiv.Perm ι → κ → ℝ
  sg : κ → Equiv.Perm ι
  rows : κ → Finset ι
  rev : κ → κ
  U : κ → Finset ι
  lvl : κ → ZMod k
  L : ℕ
  N : ℕ
  C₂ : ℝ
  C₂0 : 0 ≤ C₂
  P0 : ∀ x y, 0 ≤ P x y
  Pex : ∀ x y, P x y ≠ 0 → ¬ ex x ∧ ¬ en y
  row : ∀ x, ∑ y, P x y = 1 ∨ ex x ∧ ∑ y, P x y = 0
  row1 : ∀ x, ¬ ex x → ∑ y, P x y = 1
  col : ∀ y, ∑ x, P x y ≤ 1
  col1 : ∀ y, ¬ en y → ∑ x, P x y = 1
  levw : ∀ w ∈ Om, ∀ x, lev (w x) = lev x + 1
  exen : ∀ w ∈ Om, ∀ x, ex x ↔ en (w x)
  mu_pos : ∀ w ∈ Om, 0 < mu w
  K0 : ∀ w c, 0 ≤ K w c
  sg_out : ∀ c x, x ∉ rows c → sg c x = x
  sg_in : ∀ c x, x ∈ rows c → sg c x ∈ rows c
  rows_lev : ∀ c, ∀ x ∈ rows c, lev x = lvl c
  rows_free : ∀ c, ∀ x ∈ rows c, ¬ ex x
  U_lev : ∀ c, ∀ x ∈ U c, lev x = lvl c
  K_adm : ∀ w c, K w c ≠ 0 → (rows c).card = 1 ∨ (L ≤ (rows c).card ∧ (rows c).card ≤ 2 * L)
  rows_U : ∀ c, ((rows c).card = 1 ∨ (L ≤ (rows c).card ∧ (rows c).card ≤ 2 * L)) → rows c ⊆ U c
  mem_act : ∀ w ∈ Om, ∀ c, K w c ≠ 0 → w * sg c ∈ Om
  sg_rev : ∀ c, sg (rev c) = (sg c)⁻¹
  rows_rev : ∀ c, rows (rev c) = rows c
  lvl_rev : ∀ c, lvl (rev c) = lvl c
  U_rev : ∀ c, U (rev c) = U c
  rev_rev : ∀ c, rev (rev c) = c
  balance : ∀ w ∈ Om, ∀ c, mu w * K w c = mu (w * sg c) * K (w * sg c) (rev c)
  U_card : ∀ c, (U c).card ≤ N
  K_loc : ∀ w ∈ Om, ∀ w' ∈ Om, ∀ c, (∀ x ∈ U c, w x = w' x) → K w c = K w' c
  near : ι → Finset ι
  near_card : ∀ x, (near x).card ≤ N
  near_spec : ∀ x c, x ∈ U c → ∃ u ∈ near x, u ∈ rows c
  sum_le : ∀ w ∈ Om, ∀ u, ∑ c ∈ univ.filter (fun c => u ∈ rows c), K w c ≤ C₂
  step_le : ∀ w ∈ Om, ∀ u v, ∑ c ∈ univ.filter (fun c => u ∈ rows c ∧ sg c u = v), K w c ≤ C₂ * P u (w v)

variable {ι κ} {n k : ℕ} (F : Frame ι κ n k)

/-! ## Words of circuits -/

/-- All words of length `r`. -/
def words (κ : Type) [Fintype κ] [DecidableEq κ] : ℕ → Finset (List κ)
  | 0 => {[]}
  | r + 1 => (univ ×ˢ words κ r).image fun p => p.1 :: p.2

lemma mem_words {r : ℕ} {l : List κ} : l ∈ words κ r ↔ l.length = r := by
  induction r generalizing l with
  | zero => simp [words]
  | succ r ih =>
    simp only [words, mem_image, mem_product, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨c, l', h, rfl⟩
      simp [ih.1 h]
    · intro h
      cases l with
      | nil => simp at h
      | cons c l' => exact ⟨c, l', ih.2 (by simpa using h), rfl⟩

lemma sum_words_succ (r : ℕ) (f : List κ → ℝ) :
    ∑ l ∈ words κ (r + 1), f l = ∑ c, ∑ l ∈ words κ r, f (c :: l) := by
  rw [words, sum_image, sum_product]
  intro a _ b _ h
  simp only [List.cons.injEq] at h
  exact Prod.ext h.1 h.2

/-- Product of the permutations of a word. -/
def tl (l : List κ) : Equiv.Perm ι := (l.map F.sg).prod

/-- Weight of a word in the state `w`. -/
def wt (w : Equiv.Perm ι) (l : List κ) : ℝ := (l.map (F.K w)).prod

@[simp] lemma tl_nil : tl F [] = 1 := rfl
@[simp] lemma tl_cons (c : κ) (l : List κ) : tl F (c :: l) = F.sg c * tl F l := by simp [tl]
@[simp] lemma wt_nil (w) : wt F w [] = 1 := rfl
@[simp] lemma wt_cons (w) (c : κ) (l : List κ) : wt F w (c :: l) = F.K w c * wt F w l := by simp [wt]

lemma wt_nonneg (w) (l : List κ) : 0 ≤ wt F w l := by
  induction l with
  | nil => simp
  | cons c l ih => rw [wt_cons]; exact mul_nonneg (F.K0 w c) ih

lemma tl_notmem {l : List κ} {x : ι} (h : ∀ c ∈ l, x ∉ F.rows c) : tl F l x = x := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [tl_cons, Equiv.Perm.mul_apply, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    exact F.sg_out c x (h c List.mem_cons_self)

lemma tl_level {l : List κ} (hl : (l.map F.lvl).Nodup) {c : κ} (hc : c ∈ l) {x : ι}
    (hx : F.lev x = F.lvl c) : tl F l x = F.sg c x := by
  induction l with
  | nil => simp at hc
  | cons d l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [tl_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.1 hc with rfl | hc'
    · rw [tl_notmem]
      intro e he hxe
      exact hl.1 (List.mem_map.2 ⟨e, he, by rw [← F.rows_lev e x hxe, hx]⟩)
    · have hne : F.lvl c ≠ F.lvl d := fun h => hl.1 (List.mem_map.2 ⟨c, hc', h⟩)
      rw [ih hl.2 hc']
      apply F.sg_out
      intro hmem
      have h1 : F.lev (F.sg c x) = F.lvl c := by
        by_cases hr : x ∈ F.rows c
        · exact F.rows_lev c _ (F.sg_in c x hr)
        · rw [F.sg_out c x hr, hx]
      exact hne (h1.symm.trans (F.rows_lev d _ hmem))

lemma map_lvl_rev (l : List κ) : (l.map F.rev).map F.lvl = l.map F.lvl := by
  rw [List.map_map]; exact List.map_congr_left fun c _ => F.lvl_rev c

lemma tl_rev_cancel {l : List κ} (hl : (l.map F.lvl).Nodup) (x : ι) :
    tl F l (tl F (l.map F.rev) x) = x := by
  have hl' : ((l.map F.rev).map F.lvl).Nodup := by rwa [map_lvl_rev]
  by_cases h : ∃ c ∈ l, F.lvl c = F.lev x
  · obtain ⟨c, hc, he⟩ := h
    have h1 := tl_level F hl' (List.mem_map_of_mem hc) (x := x) (by rw [F.lvl_rev, he])
    rw [h1, F.sg_rev]
    have h2 : F.lev ((F.sg c)⁻¹ x) = F.lvl c := by
      by_cases hr : (F.sg c)⁻¹ x ∈ F.rows c
      · exact F.rows_lev c _ hr
      · have := F.sg_out c _ hr
        rw [show F.sg c ((F.sg c)⁻¹ x) = x from (F.sg c).apply_symm_apply x] at this
        rw [← this, he]
    rw [tl_level F hl hc h2]
    exact (F.sg c).apply_symm_apply x
  · have h0 : ∀ c ∈ l, x ∉ F.rows c := fun c hc hr => h ⟨c, hc, (F.rows_lev c x hr).symm⟩
    rw [tl_notmem F (l := l.map F.rev), tl_notmem F h0]
    intro d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
    rw [F.rows_rev]; exact h0 c hc

/-- Reversibility for a word of circuits at distinct levels. -/
lemma word_balance (l : List κ) (hl : (l.map F.lvl).Nodup) :
    ∀ w ∈ F.Om, (∀ c ∈ l, F.K w c ≠ 0) → w * tl F l ∈ F.Om ∧
      F.mu w * wt F w l = F.mu (w * tl F l) * wt F (w * tl F l) (l.map F.rev) := by
  induction l with
  | nil => intro w hw _; simpa using hw
  | cons c l ih =>
    intro w hw hK
    rw [List.map_cons, List.nodup_cons] at hl
    have hc := hK c List.mem_cons_self
    have hw1 := F.mem_act w hw c hc
    have hfix : ∀ d ∈ l, ∀ x ∈ F.U d, (w * F.sg c) x = w x := by
      intro d hd x hx
      rw [Equiv.Perm.mul_apply, F.sg_out c x]
      intro hr
      exact hl.1 (List.mem_map.2 ⟨d, hd, by rw [← F.U_lev d x hx, F.rows_lev c x hr]⟩)
    have hKl : ∀ d ∈ l, F.K (w * F.sg c) d = F.K w d := fun d hd =>
      F.K_loc _ hw1 _ hw d (hfix d hd)
    have hwt : wt F (w * F.sg c) l = wt F w l := by
      unfold wt; rw [List.map_congr_left hKl]
    obtain ⟨hz, hb⟩ := ih hl.2 _ hw1 fun d hd => by
      rw [hKl d hd]; exact hK d (List.mem_cons_of_mem _ hd)
    have e : w * tl F (c :: l) = w * F.sg c * tl F l := by rw [tl_cons, mul_assoc]
    rw [e]
    refine ⟨hz, ?_⟩
    have hrc : F.K (w * F.sg c * tl F l) (F.rev c) = F.K (w * F.sg c) (F.rev c) := by
      refine F.K_loc _ hz _ hw1 _ fun x hx => ?_
      rw [F.U_rev] at hx
      rw [Equiv.Perm.mul_apply (w * F.sg c), tl_notmem]
      intro d hd hr
      exact hl.1 (List.mem_map.2 ⟨d, hd, by rw [← F.rows_lev d x hr, F.U_lev c x hx]⟩)
    rw [List.map_cons, wt_cons, wt_cons, hrc, ← mul_assoc, F.balance w hw c, ← hwt, mul_right_comm,
      hb]
    ring

/-! ## Chain sums -/

/-- End of the path that starts at `u` and follows the circuits, in the state `w`. -/
def walk (w : Equiv.Perm ι) : List κ → ι → ι
  | [], u => u
  | c :: l, u => walk w l (w (F.sg c u))

/-- The path goes through the circuits. -/
def ok (w : Equiv.Perm ι) : List κ → ι → Prop
  | [], _ => True
  | c :: l, u => u ∈ F.rows c ∧ ok w l (w (F.sg c u))

open Classical in
lemma chain_le {w : Equiv.Perm ι} (hw : w ∈ F.Om) (r : ℕ) (g : ι → ℝ) (g0 : ∀ x, 0 ≤ g x) (u : ι) :
    ∑ l ∈ words κ r, (if ok F w l u then wt F w l * g (walk F w l u) else 0) ≤
      F.C₂ ^ r * iterP F.P r g u := by
  induction r generalizing u with
  | zero => simp [words, ok, walk, iterP]
  | succ r ih =>
    have it0 : ∀ x, 0 ≤ iterP F.P r g x := by
      clear ih
      induction r with
      | zero => exact g0
      | succ r ih => exact fun x => sum_nonneg fun y _ => mul_nonneg (F.P0 x y) (ih y)
    set H : ι → ℝ := fun x => F.C₂ ^ r * iterP F.P r g x with hH
    have H0 : ∀ x, 0 ≤ H x := fun x => mul_nonneg (pow_nonneg F.C₂0 _) (it0 x)
    have h1 : ∑ l ∈ words κ (r + 1), (if ok F w l u then wt F w l * g (walk F w l u) else 0) ≤
        ∑ c ∈ univ.filter (fun c => u ∈ F.rows c), F.K w c * H (w (F.sg c u)) := by
      rw [sum_words_succ, sum_filter]
      refine sum_le_sum fun c _ => ?_
      by_cases hu : u ∈ F.rows c
      · rw [if_pos hu]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ih (w (F.sg c u))) (F.K0 w c))
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        simp only [ok, walk, wt_cons, hu, true_and]
        split_ifs <;> ring
      · rw [if_neg hu]
        exact le_of_eq (sum_eq_zero fun l _ => if_neg fun h => hu h.1)
    refine h1.trans ?_
    have h2 : ∑ c ∈ univ.filter (fun c => u ∈ F.rows c), F.K w c * H (w (F.sg c u)) =
        ∑ v, (∑ c ∈ univ.filter (fun c => u ∈ F.rows c ∧ F.sg c u = v), F.K w c) * H (w v) := by
      rw [← sum_fiberwise (univ.filter fun c => u ∈ F.rows c) (fun c => F.sg c u)]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_mul, filter_filter]
      refine sum_congr rfl fun c hc => ?_
      rw [(mem_filter.1 hc).2.2]
    rw [h2]
    refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (F.step_le w hw u v) (H0 _)) ?_
    have h3 : ∑ v, F.C₂ * F.P u (w v) * H (w v) = ∑ x, F.C₂ * F.P u x * H x :=
      Equiv.sum_comp w (fun x => F.C₂ * F.P u x * H x)
    rw [h3]
    refine le_of_eq ?_
    change _ = F.C₂ ^ (r + 1) * ∑ v, F.P u v * iterP F.P r g v
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by simp only [hH, pow_succ]; ring

/-! ## Sequential choices -/

lemma seq_sum_fin {β : Type*} [Fintype β] [DecidableEq β] (K : β → ℝ) (K0 : ∀ c, 0 ≤ K c) (m : ℕ)
    (Q : Fin m → (Fin m → β) → β → Prop) [∀ i c x, Decidable (Q i c x)]
    (dep : ∀ i c c', (∀ j < i, c j = c' j) → ∀ x, Q i c x → Q i c' x)
    (b : Fin m → ℝ) (b0 : ∀ i, 0 ≤ b i) (hb : ∀ i c, ∑ x ∈ univ.filter (Q i c), K x ≤ b i) :
    ∑ c ∈ univ.filter (fun c : Fin m → β => ∀ i, Q i c (c i)), ∏ i, K (c i) ≤ ∏ i, b i := by
  induction m with
  | zero => simp [filter_true_of_mem]
  | succ m ih =>
    rcases isEmpty_or_nonempty β with hβ | ⟨⟨d₀⟩⟩
    · have : (univ : Finset (Fin (m + 1) → β)) = ∅ :=
        univ_eq_empty_iff.2 ⟨fun c => hβ.false (c 0)⟩
      rw [this, filter_empty, sum_empty]
      exact prod_nonneg fun i _ => b0 i
    · set ext : (Fin m → β) → Fin (m + 1) → β := fun c => Fin.snoc c d₀ with hext
      set Q' : Fin m → (Fin m → β) → β → Prop := fun i c x => Q i.castSucc (ext c) x with hQ'
      have dep' : ∀ i c c', (∀ j < i, c j = c' j) → ∀ x, Q' i c x → Q' i c' x := by
        intro i c c' h x hx
        refine dep _ _ _ (fun j hj => ?_) x hx
        have hjm : (j : ℕ) < m := lt_trans (show (j : ℕ) < i from hj) i.2
        have : j = Fin.castSucc ⟨j, hjm⟩ := rfl
        rw [this, hext]
        simp only [Fin.snoc_castSucc]
        exact h _ hj
      have hih := ih Q' dep' (fun i => b i.castSucc) (fun i => b0 _) (fun i c => hb _ _)
      have key : ∀ (c : Fin m → β) (x : β), (∀ i, Q i (Fin.snoc c x) ((Fin.snoc c x : Fin (m+1) → β) i)) ↔
          (∀ i, Q' i c (c i)) ∧ Q (Fin.last m) (ext c) x := by
        intro c x
        have hdep : ∀ (i : Fin (m + 1)) (y : β), Q i (Fin.snoc c x) y ↔ Q i (ext c) y := by
          intro i y
          have h : ∀ j < i, (Fin.snoc c x : Fin (m+1) → β) j = ext c j := by
            intro j hj
            have hjm : (j : ℕ) < m := lt_of_lt_of_le (show (j : ℕ) < i from hj) (Nat.le_of_lt_succ i.2)
            have : j = Fin.castSucc ⟨j, hjm⟩ := rfl
            rw [this, hext]; simp only [Fin.snoc_castSucc]
          exact ⟨dep i _ _ h y, dep i _ _ (fun j hj => (h j hj).symm) y⟩
        rw [Fin.forall_fin_succ']
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hdep, hQ']
      have split : ∑ c ∈ univ.filter (fun c : Fin (m+1) → β => ∀ i, Q i c (c i)), ∏ i, K (c i) =
          ∑ c ∈ univ.filter (fun c : Fin m → β => ∀ i, Q' i c (c i)),
            (∏ i, K (c i)) * ∑ x ∈ univ.filter (Q (Fin.last m) (ext c)), K x := by
        rw [sum_filter, sum_filter,
          ← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (m+1) => β), Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [sum_filter, mul_sum]
        have e : ∀ x, (Fin.snocEquiv fun _ : Fin (m+1) => β) (x, c) = Fin.snoc c x := fun x => rfl
        simp only [e, key, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        by_cases h : ∀ i, Q' i c (c i)
        · rw [if_pos h]
          exact sum_congr rfl fun x _ => by simp only [h, implies_true, true_and, mul_ite, mul_zero]
        · simp [h]
      rw [split, Fin.prod_univ_castSucc]
      refine le_trans (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hb _ (ext c))
        (prod_nonneg fun i _ => K0 _)) ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hih (b0 _)

/-- Sequential choices: `Q j c x` reads `c` only at the positions of smaller rank. -/
lemma seq_sum {β J : Type*} [Fintype β] [DecidableEq β] [Fintype J] [DecidableEq J] (K : β → ℝ)
    (K0 : ∀ c, 0 ≤ K c) (rk : J → ℕ) (rk_inj : Function.Injective rk)
    (Q : J → (J → β) → β → Prop) [∀ i c x, Decidable (Q i c x)]
    (dep : ∀ j c c', (∀ j', rk j' < rk j → c j' = c' j') → ∀ x, Q j c x → Q j c' x)
    (b : J → ℝ) (b0 : ∀ j, 0 ≤ b j) (hb : ∀ j c, ∑ x ∈ univ.filter (Q j c), K x ≤ b j) :
    ∑ c ∈ univ.filter (fun c : J → β => ∀ j, Q j c (c j)), ∏ j, K (c j) ≤ ∏ j, b j := by
  set f := (Fintype.equivFin J).symm with hf
  set σ := Tuple.sort (rk ∘ f) with hσ
  set e : Fin (Fintype.card J) ≃ J := σ.trans f with he
  have mono : StrictMono (rk ∘ e) :=
    (Tuple.monotone_sort (rk ∘ f)).strictMono_of_injective (rk_inj.comp e.injective)
  set E : (Fin (Fintype.card J) → β) ≃ (J → β) := Equiv.arrowCongr e (Equiv.refl β) with hE
  have Ee : ∀ c i, E c (e i) = c i := fun c i => by simp [hE, Equiv.arrowCongr]
  have h := seq_sum_fin K K0 _ (fun i c x => Q (e i) (E c) x)
    (fun i c c' hcc x hx => dep (e i) (E c) (E c') (fun j' hj' => by
      obtain ⟨i', rfl⟩ := e.surjective j'
      rw [Ee, Ee]; exact hcc i' (mono.lt_iff_lt.1 hj')) x hx)
    (fun i => b (e i)) (fun i => b0 _) (fun i c => hb _ _)
  rw [← e.prod_comp b]
  refine le_trans (le_of_eq ?_) h
  rw [sum_filter, sum_filter, ← E.sum_comp]
  refine sum_congr rfl fun c => fun _ => ?_
  have h1 : (∀ j, Q j (E c) (E c j)) ↔ ∀ i, Q (e i) (E c) (c i) := by
    constructor
    · intro h i
      have := h (e i)
      rwa [Ee] at this
    · intro h j
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [Ee]
      exact h i
  have h2 : ∏ j, K (E c j) = ∏ i, K (c i) := by
    rw [← e.prod_comp (fun j => K (E c j))]
    exact prod_congr rfl fun i _ => by rw [Ee]
  simp only [h1, h2]

end

end Combined.Landmarks
