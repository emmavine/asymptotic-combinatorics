module

public import Groups.Greedy.Coupled

/-!
# The random greedy procedure

The history is a list of `Option F`: the edge selected at each step, if there is one. `alive h`: the vertices not yet covered.
`cnt c A h`: the total weight of the objects `o` all of whose vertices `A o` are alive. The degrees and the test sets are both
of this form, with three vertices or one vertex for each object.
-/

@[expose] public section

namespace Groups.Grd

open Finset Schedules

variable {V F : Type} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] (X : Hyp V F)

/-- The four vertices of an edge. -/
def vs (f : F) : Finset V := univ.image (X.inc f)

theorem mem_vs {f : F} {u : V} : u ∈ vs X f ↔ ∃ i, X.inc f i = u := by simp [vs]

theorem card_vs (f : F) : (vs X f).card = 4 := by
  unfold vs
  rw [card_image_of_injective _ (X.inj f), card_univ, Fintype.card_fin]

theorem vs_lin {f f' : F} (h : f ≠ f') {u v : V} (h1 : u ∈ vs X f) (h2 : u ∈ vs X f') (h3 : v ∈ vs X f) (h4 : v ∈ vs X f') :
    u = v := by
  obtain ⟨i, rfl⟩ := (mem_vs X).1 h1
  obtain ⟨i', e⟩ := (mem_vs X).1 h2
  obtain ⟨j, rfl⟩ := (mem_vs X).1 h3
  obtain ⟨j', e'⟩ := (mem_vs X).1 h4
  rw [X.lin f f' h i i' j j' e.symm e'.symm]

/-- The vertices which are not covered. -/
def alive (h : List (Option F)) : Finset V := univ.filter fun u => ∀ f, some f ∈ h → u ∉ vs X f

theorem mem_alive {h : List (Option F)} {u : V} : u ∈ alive X h ↔ ∀ f, some f ∈ h → u ∉ vs X f := by simp [alive]

theorem alive_nil : alive X [] = univ := by simp [alive]

theorem alive_none (h : List (Option F)) : alive X (h ++ [none]) = alive X h := by
  ext u; simp [mem_alive]

theorem alive_some (h : List (Option F)) (f : F) : alive X (h ++ [some f]) = alive X h \ vs X f := by
  ext u
  rw [mem_sdiff, mem_alive, mem_alive]
  constructor
  · exact fun H => ⟨fun g hg => H g (List.mem_append_left _ hg), H f (by simp)⟩
  · rintro ⟨H, h'⟩ g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact H g hg
    · rw [Option.some.inj (List.mem_singleton.1 hg)]; exact h'

section Cnt

variable {O : Type} [Fintype O] (c : O → ℝ) (A : O → Finset V)

/-- The weight of the objects all of whose vertices are alive. -/
def cnt (h : List (Option F)) : ℝ := ∑ o, if A o ⊆ alive X h then c o else 0

theorem cnt_nonneg (c0 : ∀ o, 0 ≤ c o) (h : List (Option F)) : 0 ≤ cnt X c A h :=
  sum_nonneg fun o _ => by split_ifs <;> [exact c0 o; exact le_rfl]

theorem cnt_none (h : List (Option F)) : cnt X c A (h ++ [none]) = cnt X c A h := by unfold cnt; rw [alive_none]

/-- The loss when `f` is selected. -/
def loss (h : List (Option F)) (f : F) : ℝ := ∑ o, if A o ⊆ alive X h ∧ ¬Disjoint (A o) (vs X f) then c o else 0

theorem cnt_some (h : List (Option F)) (f : F) : cnt X c A (h ++ [some f]) = cnt X c A h - loss X c A h f := by
  unfold cnt loss
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun o _ => ?_
  have e : A o ⊆ alive X (h ++ [some f]) ↔ A o ⊆ alive X h ∧ Disjoint (A o) (vs X f) := by rw [alive_some, subset_sdiff]
  by_cases h1 : A o ⊆ alive X h <;> by_cases h2 : Disjoint (A o) (vs X f) <;> simp [e, h1, h2]

theorem loss_nonneg (c0 : ∀ o, 0 ≤ c o) (h : List (Option F)) (f : F) : 0 ≤ loss X c A h f :=
  sum_nonneg fun o _ => by split_ifs <;> [exact c0 o; exact le_rfl]

end Cnt

/-! ## The rates -/

variable (w : F → ℝ) (η : ℝ)

/-- `p_j = 1 - j η`: the proportion of the vertices which are alive. -/
def pj (j : ℕ) : ℝ := 1 - j * η

/-- The probability of selecting `f`. -/
noncomputable def rate (h : List (Option F)) (f : F) : ℝ :=
  if vs X f ⊆ alive X h then η * w f / pj η h.length ^ 4 else 0

theorem rate_nonneg (w0 : ∀ f, 0 ≤ w f) (η0 : 0 ≤ η) (h : List (Option F)) (f : F) : 0 ≤ rate X w η h f := by
  unfold rate
  split_ifs
  · exact div_nonneg (mul_nonneg η0 (w0 f)) (by positivity)
  · exact le_rfl

/-- The probability of removing the vertex `v`. -/
noncomputable def rem (h : List (Option F)) (v : V) : ℝ := ∑ f, if v ∈ vs X f then rate X w η h f else 0

/-- The probability of hitting the set `A`. -/
noncomputable def hit (h : List (Option F)) (A : Finset V) : ℝ := ∑ f, if ¬Disjoint A (vs X f) then rate X w η h f else 0

variable {X w η}

/-- At most one edge contains two given vertices. -/
theorem pair_le {ω : ℝ} (ω0 : 0 ≤ ω) {g : F → ℝ} (hg : ∀ f, g f ≤ ω) {u v : V} (uv : u ≠ v) :
    ∑ f, (if u ∈ vs X f ∧ v ∈ vs X f then g f else 0) ≤ ω := by
  by_cases e : ∃ f, u ∈ vs X f ∧ v ∈ vs X f
  · obtain ⟨f, hf⟩ := e
    rw [sum_eq_single f, if_pos hf]
    · exact hg f
    · intro f' _ ne
      exact if_neg fun hf' => uv (vs_lin X ne hf'.1 hf.1 hf'.2 hf.2)
    · exact fun h => absurd (mem_univ f) h
  · push Not at e
    rw [sum_eq_zero fun f _ => if_neg fun hf => e f hf.1 hf.2]
    exact ω0

theorem rate_le {ω : ℝ} (hw : ∀ f, w f ≤ ω) (ω0 : 0 ≤ ω) (η0 : 0 ≤ η) (h : List (Option F)) (f : F) :
    rate X w η h f ≤ η * ω / pj η h.length ^ 4 := by
  unfold rate
  split_ifs
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw f) η0) (by positivity)
  · positivity

theorem hit_le (w0 : ∀ f, 0 ≤ w f) (η0 : 0 ≤ η) (h : List (Option F)) (A : Finset V) :
    hit X w η h A ≤ ∑ v ∈ A, rem X w η h v := by
  unfold hit rem
  rw [sum_comm]
  refine sum_le_sum fun f _ => ?_
  have r := rate_nonneg X w η w0 η0 h f
  have z : ∀ v ∈ A, 0 ≤ if v ∈ vs X f then rate X w η h f else 0 := fun v _ => by
    split_ifs <;> [exact r; exact le_rfl]
  by_cases d : Disjoint A (vs X f)
  · rw [if_neg (not_not.2 d)]; exact sum_nonneg z
  · rw [if_pos d]
    obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 d
    exact (le_of_eq (if_pos hv').symm).trans (single_le_sum z hv)

theorem le_hit {ω : ℝ} (hw : ∀ f, w f ≤ ω) (w0 : ∀ f, 0 ≤ w f) (ω0 : 0 ≤ ω) (η0 : 0 ≤ η) (h : List (Option F))
    (A : Finset V) (hA : A.card ≤ 3) :
    ∑ v ∈ A, rem X w η h v ≤ hit X w η h A + 9 * (η * ω / pj η h.length ^ 4) := by
  have q0 : 0 ≤ η * ω / pj η h.length ^ 4 := by positivity
  have pairs : ∑ f, ∑ q ∈ A.offDiag, (if q.1 ∈ vs X f ∧ q.2 ∈ vs X f then rate X w η h f else 0) ≤
      9 * (η * ω / pj η h.length ^ 4) := by
    rw [sum_comm]
    refine (sum_le_sum fun q hq => pair_le q0 (rate_le hw ω0 η0 h) (mem_offDiag.1 hq).2.2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ q0
    have : A.offDiag.card ≤ 9 := by
      rw [offDiag_card]
      have := Nat.mul_le_mul hA hA
      omega
    exact_mod_cast this
  refine le_trans ?_ (add_le_add le_rfl pairs)
  unfold hit rem
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  have r := rate_nonneg X w η w0 η0 h f
  set I := A ∩ vs X f with hI
  have e1 : ∑ v ∈ A, (if v ∈ vs X f then rate X w η h f else 0) = I.card * rate X w η h f := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]
  have e2 : (I.offDiag.card : ℝ) * rate X w η h f ≤
      ∑ q ∈ A.offDiag, (if q.1 ∈ vs X f ∧ q.2 ∈ vs X f then rate X w η h f else 0) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ r
    exact_mod_cast card_le_card fun q hq => by
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hq
      exact mem_filter.2 ⟨mem_offDiag.2 ⟨(mem_inter.1 h1).1, (mem_inter.1 h2).1, h3⟩, (mem_inter.1 h1).2, (mem_inter.1 h2).2⟩
  rw [e1]
  refine le_trans ?_ (add_le_add le_rfl e2)
  by_cases d : Disjoint A (vs X f)
  · have : I.card = 0 := by rw [hI, disjoint_iff_inter_eq_empty.1 d, card_empty]
    rw [if_neg (not_not.2 d), this]
    have : (0 : ℝ) ≤ (I.offDiag.card : ℝ) * rate X w η h f := by positivity
    push_cast; linarith
  · have i1 : 1 ≤ I.card := by
      obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 d
      exact card_pos.2 ⟨v, mem_inter.2 ⟨hv, hv'⟩⟩
    have i2 : (I.card : ℝ) ≤ 1 + I.offDiag.card := by
      rw [offDiag_card]
      have : I.card ≤ 1 + (I.card * I.card - I.card) := by
        rcases Nat.exists_eq_add_of_le i1 with ⟨k, hk⟩
        rw [hk]
        have : (1 + k) * (1 + k) = (1 + k) + (k + k * k) := by ring
        omega
      exact_mod_cast this
    rw [if_pos d]
    nlinarith

/-! ## The kernel -/

section Kernel

variable {κ : Type} (Y : κ → List (Option F) → ℝ) (δ : ℝ)

/-- The procedure goes on as long as all the coordinates `Y` are within `δ` of their initial values. -/
def Go (X : Hyp V F) (w : F → ℝ) (η : ℝ) (h : List (Option F)) : Prop := Coup.Gd Y δ h ∧ ∑ f, rate X w η h f ≤ 1

open scoped Classical in
noncomputable def ker (X : Hyp V F) (w : F → ℝ) (η : ℝ) (w0 : ∀ f, 0 ≤ w f) (η0 : 0 ≤ η) : Kern (Option F) where
  p h
    | none => if Go Y δ X w η h then 1 - ∑ f, rate X w η h f else 1
    | some f => if Go Y δ X w η h then rate X w η h f else 0
  nonneg h a := by
    rcases a with _ | f
    · dsimp only
      split_ifs with g
      · linarith [g.2]
      · exact zero_le_one
    · dsimp only
      split_ifs
      · exact rate_nonneg X w η w0 η0 h f
      · exact le_rfl
  sum_one h := by
    rw [Fintype.sum_option]
    dsimp only
    split_ifs
    · ring
    · simp

variable {Y δ} (w0 : ∀ f, 0 ≤ w f) (η0 : 0 ≤ η)

theorem mean_ker {h : List (Option F)} (g : Go Y δ X w η h) (φ : Option F → ℝ) :
    (ker Y δ X w η w0 η0).mean φ h = φ none + ∑ f, rate X w η h f * (φ (some f) - φ none) := by
  unfold Kern.mean
  rw [Fintype.sum_option]
  simp only [ker, if_pos g, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- The mean of a count after one step. -/
theorem mean_cnt {h : List (Option F)} (g : Go Y δ X w η h) {O : Type} [Fintype O] (c : O → ℝ) (A : O → Finset V) :
    (ker Y δ X w η w0 η0).mean (fun a => cnt X c A (h ++ [a])) h =
      cnt X c A h - ∑ o, if A o ⊆ alive X h then c o * hit X w η h (A o) else 0 := by
  rw [mean_ker w0 η0 g, cnt_none]
  have e : ∑ f, rate X w η h f * (cnt X c A (h ++ [some f]) - cnt X c A h) =
      -∑ o, if A o ⊆ alive X h then c o * hit X w η h (A o) else 0 := by
    simp only [cnt_some, sub_sub_cancel_left, mul_neg, sum_neg_distrib]
    congr 1
    unfold loss hit
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    by_cases h1 : A o ⊆ alive X h
    · rw [if_pos h1]
      refine sum_congr rfl fun f _ => ?_
      by_cases h2 : Disjoint (A o) (vs X f)
      · rw [if_neg fun q => q.2 h2, if_neg (not_not.2 h2)]; ring
      · rw [if_pos ⟨h1, h2⟩, if_pos h2]; ring
    · rw [if_neg h1]
      exact sum_eq_zero fun f _ => by rw [if_neg fun q => h1 q.1, mul_zero]
  rw [e]; ring

end Kernel

end Groups.Grd
