module

public import RuskeySavage.Landmarks.SegmentActions

@[expose] public section

/-!
# The landmark theorem: availability of the windows, the kernel on segment actions
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n k : ℕ}
  (F : Frame ι κ n k) (A Z : Finset ι)

def ind (X : Finset ι) : ι → ℝ := fun x => if x ∈ X then 1 else 0

/-- `P` restricted to arrivals outside `F0`. -/
def restr (P : ι → ι → ℝ) (F0 : Finset ι) (x y : ι) : ℝ := if y ∈ F0 then 0 else P x y

/-! ## Chains of circuits -/

def fok (w : Equiv.Perm ι) (S : Finset ι) : List κ → Finset ι → ι → Prop
  | [], _, u => u ∈ A
  | c :: l, T, u => u ∈ F.rows c ∧ F.K w c ≠ 0 ∧ (∀ v ∈ F.rows c, v ∈ S → v ∈ T) ∧
      fok w S l ∅ (w (F.sg c u))

def bok (w : Equiv.Perm ι) (S : Finset ι) : List κ → Finset ι → ι → Prop
  | [], _, x => x ∈ Z
  | c :: l, T, x => w⁻¹ x ∈ F.rows c ∧ F.K w c ≠ 0 ∧ (∀ v ∈ F.rows c, v ∈ S → v ∈ T) ∧
      bok w S l ∅ ((F.sg c)⁻¹ (w⁻¹ x))

lemma al_shift (w : Equiv.Perm ι) (a : ℕ → κ) (g : ι) (s : ℕ) :
    al F w a g (s + 1) = al F w (fun j => a (j + 1)) (w (F.sg (a 0) g)) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change w (F.sg (a (s + 1)) (al F w a g (s + 1))) = _
    rw [ih]; rfl

lemma be_shift (w : Equiv.Perm ι) (b : ℕ → κ) (d : ι) (s : ℕ) :
    be F w b d (s + 1) = be F w (fun j => b (j + 1)) ((F.sg (b 0))⁻¹ (w⁻¹ d)) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change (F.sg (b (s + 1)))⁻¹ (w⁻¹ (be F w b d (s + 1))) = _
    rw [ih]; rfl

lemma al_congr (w : Equiv.Perm ι) (a a' : ℕ → κ) (g : ι) (s : ℕ) (h : ∀ j < s, a j = a' j) :
    al F w a g s = al F w a' g s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [al, al, ih fun j hj => h j (by omega), h s (by omega)]

lemma be_congr (w : Equiv.Perm ι) (b b' : ℕ → κ) (d : ι) (s : ℕ) (h : ∀ j < s, b j = b' j) :
    be F w b d s = be F w b' d s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [be, be, ih fun j hj => h j (by omega), h s (by omega)]

lemma fok_spec (w : Equiv.Perm ι) (S : Finset ι) (m : ℕ) (a : ℕ → κ) (T : Finset ι) (g : ι)
    (h : fok F A w S (List.ofFn fun j : Fin m => a j) T g) :
    (∀ s < m, al F w a g s ∈ F.rows (a s) ∧ F.K w (a s) ≠ 0 ∧
      ∀ v ∈ F.rows (a s), v ∈ S → s = 0 ∧ v ∈ T) ∧ al F w a g m ∈ A := by
  induction m generalizing a T g with
  | zero => exact ⟨fun s hs => absurd hs (Nat.not_lt_zero _), by simpa [fok, al] using h⟩
  | succ m ih =>
    rw [List.ofFn_succ] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨i1, i2⟩ := ih (fun j => a (j + 1)) ∅ (w (F.sg (a 0) g)) h4
    refine ⟨fun s hs => ?_, by rw [al_shift]; exact i2⟩
    cases s with
    | zero => exact ⟨h1, h2, fun v hv hvS => ⟨rfl, h3 v hv hvS⟩⟩
    | succ s =>
      obtain ⟨j1, j2, j3⟩ := i1 s (by omega)
      refine ⟨by rw [al_shift]; exact j1, j2, fun v hv hvS => ?_⟩
      exact absurd (j3 v hv hvS).2 (notMem_empty v)

lemma bok_spec (w : Equiv.Perm ι) (S : Finset ι) (m : ℕ) (b : ℕ → κ) (T : Finset ι) (d : ι)
    (h : bok F Z w S (List.ofFn fun j : Fin m => b j) T d) :
    (∀ s < m, w⁻¹ (be F w b d s) ∈ F.rows (b s) ∧ F.K w (b s) ≠ 0 ∧
      ∀ v ∈ F.rows (b s), v ∈ S → s = 0 ∧ v ∈ T) ∧ be F w b d m ∈ Z := by
  induction m generalizing b T d with
  | zero => exact ⟨fun s hs => absurd hs (Nat.not_lt_zero _), by simpa [bok, be] using h⟩
  | succ m ih =>
    rw [List.ofFn_succ] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨i1, i2⟩ := ih (fun j => b (j + 1)) ∅ ((F.sg (b 0))⁻¹ (w⁻¹ d)) h4
    refine ⟨fun s hs => ?_, by rw [be_shift]; exact i2⟩
    cases s with
    | zero => exact ⟨h1, h2, fun v hv hvS => ⟨rfl, h3 v hv hvS⟩⟩
    | succ s =>
      obtain ⟨j1, j2, j3⟩ := i1 s (by omega)
      refine ⟨by rw [be_shift]; exact j1, j2, fun v hv hvS => ?_⟩
      exact absurd (j3 v hv hvS).2 (notMem_empty v)

/-! ## Lower bounds -/

section Lower

variable {w : Equiv.Perm ι} {S Ex F0 : Finset ι} {c : ℝ} (c0 : 0 ≤ c)
  (hcirc : ∀ u, ¬ F.ex u → u ∉ Ex → ∀ v, v ∉ Ex → c * F.P u (w v) ≤
    ∑ e ∈ univ.filter (fun e => u ∈ F.rows e ∧ F.sg e u = v ∧
      ∀ y ∈ F.rows e, y ∈ S → y = u ∨ y = v), F.K w e)
  (hE : Ex ⊆ F0) (hwE : Ex.image w ⊆ F0) (hS : S ⊆ F0) (hwS : S.image w ⊆ F0)

include c0 hcirc hE hwE hS hwS

open Classical in
lemma fwd_lower (m : ℕ) (T : Finset ι) (u : ι) (hu : u ∉ Ex) (huS : u ∈ S → u ∈ T) :
    c ^ m * iterP (restr F.P F0) m (ind A) u ≤
      ∑ l ∈ words κ m, if fok F A w S l T u then wt F w l else 0 := by
  induction m generalizing T u with
  | zero =>
    refine le_of_eq ?_
    simp only [words, sum_singleton, fok, iterP, ind, wt_nil, pow_zero, one_mul]
    by_cases h : u ∈ A <;> simp [h]
  | succ m ih =>
    have rhs0 : 0 ≤ ∑ l ∈ words κ (m + 1), if fok F A w S l T u then wt F w l else 0 :=
      sum_nonneg fun l _ => by
        split_ifs
        · exact wt_nonneg F _ _
        · exact le_rfl
    by_cases hex : F.ex u
    · have : iterP (restr F.P F0) (m + 1) (ind A) u = 0 := by
        refine sum_eq_zero fun y _ => ?_
        have h0 : F.P u y = 0 := by
          by_contra h; exact (F.Pex u y h).1 hex
        simp [restr, h0]
      rw [this, mul_zero]; exact rhs0
    set H : Finset (ι) := univ.filter fun v => w v ∉ F0 with hH
    -- one step towards `w v`
    have step : ∀ v ∈ H, c * F.P u (w v) * (c ^ m * iterP (restr F.P F0) m (ind A) (w v)) ≤
        ∑ e ∈ univ.filter (fun e => (u ∈ F.rows e ∧ F.K w e ≠ 0 ∧ ∀ y ∈ F.rows e, y ∈ S → y ∈ T) ∧
          F.sg e u = v), F.K w e * ∑ l ∈ words κ m,
            if fok F A w S l ∅ (w (F.sg e u)) then wt F w l else 0 := by
      intro v hv
      have hwv := (mem_filter.1 hv).2
      have vE : v ∉ Ex := fun h => hwv (hwE (mem_image_of_mem _ h))
      have vS : v ∉ S := fun h => hwv (hwS (mem_image_of_mem _ h))
      have IH := ih ∅ (w v) (fun h => hwv (hE h)) (fun h => absurd (hS h) hwv)
      set X : ℝ := ∑ l ∈ words κ m, if fok F A w S l ∅ (w v) then wt F w l else 0 with hX
      have X0 : 0 ≤ X := sum_nonneg fun l _ => by
        split_ifs
        · exact wt_nonneg F _ _
        · exact le_rfl
      have C : c * F.P u (w v) ≤ ∑ e ∈ univ.filter (fun e => (u ∈ F.rows e ∧ F.K w e ≠ 0 ∧
          ∀ y ∈ F.rows e, y ∈ S → y ∈ T) ∧ F.sg e u = v), F.K w e := by
        refine (hcirc u hex hu v vE).trans ?_
        rw [← sum_filter_ne_zero]
        refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ => F.K0 _ _)
        obtain ⟨he, hk⟩ := mem_filter.1 he
        obtain ⟨_, hr, hs, ha⟩ := mem_filter.1 he
        refine mem_filter.2 ⟨mem_univ _, ⟨hr, hk, fun y hy hyS => ?_⟩, hs⟩
        rcases ha y hy hyS with rfl | rfl
        · exact huS hyS
        · exact absurd hyS vS
      have e : ∀ e ∈ univ.filter (fun e => (u ∈ F.rows e ∧ F.K w e ≠ 0 ∧
          ∀ y ∈ F.rows e, y ∈ S → y ∈ T) ∧ F.sg e u = v), F.K w e * ∑ l ∈ words κ m,
            (if fok F A w S l ∅ (w (F.sg e u)) then wt F w l else 0) = F.K w e * X := by
        intro e he
        rw [(mem_filter.1 he).2.2]
      rw [sum_congr rfl e, ← sum_mul]
      refine mul_le_mul C IH ?_ (sum_nonneg fun _ _ => F.K0 _ _)
      exact mul_nonneg (pow_nonneg c0 _) (iterP_nn (fun x y => by
        unfold restr; split_ifs
        · exact le_rfl
        · exact F.P0 x y) (fun x => by unfold ind; split_ifs <;> norm_num) m _)
    have lhs : c ^ (m + 1) * iterP (restr F.P F0) (m + 1) (ind A) u =
        ∑ v ∈ H, c * F.P u (w v) * (c ^ m * iterP (restr F.P F0) m (ind A) (w v)) := by
      change c ^ (m + 1) * ∑ y, restr F.P F0 u y * iterP (restr F.P F0) m (ind A) y = _
      rw [← Equiv.sum_comp w, mul_sum, hH, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      unfold restr
      by_cases h : w v ∈ F0
      · rw [if_pos h, if_neg (not_not.2 h)]; ring
      · rw [if_neg h, if_pos h, pow_succ]; ring
    rw [lhs]
    refine (sum_le_sum step).trans ?_
    rw [sum_words_succ]
    have rw1 : ∀ e : κ, (∑ l ∈ words κ m, if fok F A w S (e :: l) T u then wt F w (e :: l) else 0) =
        if u ∈ F.rows e ∧ F.K w e ≠ 0 ∧ ∀ y ∈ F.rows e, y ∈ S → y ∈ T then
          F.K w e * ∑ l ∈ words κ m, (if fok F A w S l ∅ (w (F.sg e u)) then wt F w l else 0)
        else 0 := by
      intro e
      split_ifs with h
      · rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_ite, mul_zero, wt_cons]
        refine if_congr ?_ rfl rfl
        exact ⟨fun g => g.2.2.2, fun g => ⟨h.1, h.2.1, h.2.2, g⟩⟩
      · exact sum_eq_zero fun l _ => if_neg fun g => h ⟨g.1, g.2.1, g.2.2.1⟩
    rw [sum_congr rfl fun e _ => rw1 e, ← sum_filter]
    refine le_trans (le_of_eq (sum_congr rfl fun v _ => by rw [← filter_filter])) ?_
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => ?_
    refine mul_nonneg (F.K0 _ _) (sum_nonneg fun l _ => ?_)
    split_ifs
    · exact wt_nonneg F _ _
    · exact le_rfl

open Classical in
lemma bwd_lower (m : ℕ) (T : Finset ι) (x : ι) (hx : w⁻¹ x ∉ Ex) (hxS : w⁻¹ x ∈ S → w⁻¹ x ∈ T) :
    c ^ m * iterP (restr (fun a b => F.P b a) F0) m (ind Z) x ≤
      ∑ l ∈ words κ m, if bok F Z w S l T x then wt F w l else 0 := by
  induction m generalizing T x with
  | zero =>
    refine le_of_eq ?_
    simp only [words, sum_singleton, bok, iterP, ind, wt_nil, pow_zero, one_mul]
    by_cases h : x ∈ Z <;> simp [h]
  | succ m ih =>
    set r := w⁻¹ x with hr
    have wr : w r = x := w.apply_symm_apply x
    set H : Finset ι := univ.filter fun u => u ∉ F0 with hH
    have step : ∀ u ∈ H, c * F.P u x * (c ^ m * iterP (restr (fun a b => F.P b a) F0) m (ind Z) u) ≤
        ∑ e ∈ univ.filter (fun e => (r ∈ F.rows e ∧ F.K w e ≠ 0 ∧ ∀ y ∈ F.rows e, y ∈ S → y ∈ T) ∧
          (F.sg e)⁻¹ r = u), F.K w e * ∑ l ∈ words κ m,
            if bok F Z w S l ∅ ((F.sg e)⁻¹ r) then wt F w l else 0 := by
      intro u hu
      have huF := (mem_filter.1 hu).2
      have rhs0 : 0 ≤ ∑ e ∈ univ.filter (fun e => (r ∈ F.rows e ∧ F.K w e ≠ 0 ∧
          ∀ y ∈ F.rows e, y ∈ S → y ∈ T) ∧ (F.sg e)⁻¹ r = u), F.K w e * ∑ l ∈ words κ m,
            (if bok F Z w S l ∅ ((F.sg e)⁻¹ r) then wt F w l else 0) :=
        sum_nonneg fun e _ => mul_nonneg (F.K0 _ _) (sum_nonneg fun l _ => by
          split_ifs
          · exact wt_nonneg F _ _
          · exact le_rfl)
      by_cases hex : F.ex u
      · have h0 : F.P u x = 0 := by
          by_contra h; exact (F.Pex u x h).1 hex
        rw [h0, mul_zero, zero_mul]; exact rhs0
      have uE : u ∉ Ex := fun h => huF (hE h)
      have uS : u ∉ S := fun h => huF (hS h)
      have e1 : w⁻¹ u ∉ Ex := fun h => huF (hwE (mem_image.2 ⟨_, h, w.apply_symm_apply u⟩))
      have e2 : w⁻¹ u ∉ S := fun h => huF (hwS (mem_image.2 ⟨_, h, w.apply_symm_apply u⟩))
      have IH := ih ∅ u e1 (fun h => absurd h e2)
      set X : ℝ := ∑ l ∈ words κ m, if bok F Z w S l ∅ u then wt F w l else 0 with hX
      have C : c * F.P u x ≤ ∑ e ∈ univ.filter (fun e => (r ∈ F.rows e ∧ F.K w e ≠ 0 ∧
          ∀ y ∈ F.rows e, y ∈ S → y ∈ T) ∧ (F.sg e)⁻¹ r = u), F.K w e := by
        rw [← wr]
        refine (hcirc u hex uE r hx).trans ?_
        rw [← sum_filter_ne_zero]
        refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ => F.K0 _ _)
        obtain ⟨he, hk⟩ := mem_filter.1 he
        obtain ⟨_, hur, hs, ha⟩ := mem_filter.1 he
        have hrr : r ∈ F.rows e := hs ▸ F.sg_in _ _ hur
        refine mem_filter.2 ⟨mem_univ _, ⟨hrr, hk, fun y hy hyS => ?_⟩, ?_⟩
        · rcases ha y hy hyS with rfl | rfl
          · exact absurd hyS uS
          · exact hxS hyS
        · rw [← hs]; exact (F.sg e).symm_apply_apply u
      have e3 : ∀ e ∈ univ.filter (fun e => (r ∈ F.rows e ∧ F.K w e ≠ 0 ∧
          ∀ y ∈ F.rows e, y ∈ S → y ∈ T) ∧ (F.sg e)⁻¹ r = u), F.K w e * ∑ l ∈ words κ m,
            (if bok F Z w S l ∅ ((F.sg e)⁻¹ r) then wt F w l else 0) = F.K w e * X := by
        intro e he
        rw [(mem_filter.1 he).2.2]
      rw [sum_congr rfl e3, ← sum_mul]
      refine mul_le_mul C IH ?_ (sum_nonneg fun _ _ => F.K0 _ _)
      exact mul_nonneg (pow_nonneg c0 _) (iterP_nn (fun a b => by
        unfold restr; split_ifs
        · exact le_rfl
        · exact F.P0 b a) (fun x => by unfold ind; split_ifs <;> norm_num) m _)
    have lhs : c ^ (m + 1) * iterP (restr (fun a b => F.P b a) F0) (m + 1) (ind Z) x =
        ∑ u ∈ H, c * F.P u x * (c ^ m * iterP (restr (fun a b => F.P b a) F0) m (ind Z) u) := by
      change c ^ (m + 1) * ∑ u, restr (fun a b => F.P b a) F0 x u *
        iterP (restr (fun a b => F.P b a) F0) m (ind Z) u = _
      rw [mul_sum, hH, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      unfold restr
      by_cases h : v ∈ F0
      · rw [if_pos h, if_neg (not_not.2 h)]; ring
      · rw [if_neg h, if_pos h, pow_succ]; ring
    rw [lhs]
    refine (sum_le_sum step).trans ?_
    rw [sum_words_succ]
    have rw1 : ∀ e : κ, (∑ l ∈ words κ m, if bok F Z w S (e :: l) T x then wt F w (e :: l) else 0) =
        if r ∈ F.rows e ∧ F.K w e ≠ 0 ∧ ∀ y ∈ F.rows e, y ∈ S → y ∈ T then
          F.K w e * ∑ l ∈ words κ m, (if bok F Z w S l ∅ ((F.sg e)⁻¹ r) then wt F w l else 0)
        else 0 := by
      intro e
      split_ifs with h
      · rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_ite, mul_zero, wt_cons]
        refine if_congr ?_ rfl rfl
        exact ⟨fun g => g.2.2.2, fun g => ⟨h.1, h.2.1, h.2.2, g⟩⟩
      · exact sum_eq_zero fun l _ => if_neg fun g => h ⟨g.1, g.2.1, g.2.2.1⟩
    rw [sum_congr rfl fun e _ => rw1 e, ← sum_filter]
    refine le_trans (le_of_eq (sum_congr rfl fun u _ => by rw [← filter_filter])) ?_
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => ?_
    refine mul_nonneg (F.K0 _ _) (sum_nonneg fun l _ => ?_)
    split_ifs
    · exact wt_nonneg F _ _
    · exact le_rfl

end Lower

end

end Combined.Landmarks
