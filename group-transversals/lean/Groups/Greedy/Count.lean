module

public import Groups.Greedy.All

/-!
# Counting the results of the greedy procedure

A given set of edges is the result with a small probability, so there are many possible results.
-/

@[expose] public section

namespace Groups.Grd

open Finset Schedules

variable {V F : Type} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

/-- The selected edges. -/
def sel (h : List (Option F)) : Finset F := univ.filter fun f => some f ∈ h

theorem mem_sel {h : List (Option F)} {f : F} : f ∈ sel h ↔ some f ∈ h := by simp [sel]

theorem sel_nil : sel ([] : List (Option F)) = ∅ := by simp [sel]

theorem sel_none (h : List (Option F)) : sel (h ++ [none]) = sel h := by ext f; simp [mem_sel]

theorem sel_some (h : List (Option F)) (f : F) : sel (h ++ [some f]) = insert f (sel h) := by
  ext g; simp [mem_sel, or_comm]

theorem desc_succ (n k : ℕ) : (k + 1) * n.descFactorial k + n.descFactorial (k + 1) = (n + 1).descFactorial (k + 1) := by
  rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
  rcases Nat.lt_or_ge n k with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
  · rw [← add_mul]; congr 1; omega

theorem desc_le (n k : ℕ) : n.descFactorial k ≤ n.factorial := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; exact Nat.zero_le _
  · rw [← Nat.factorial_mul_descFactorial h]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

section Kernel

variable (K : Kern (Option F))

theorem E_option (n : ℕ) (f : List (Option F) → ℝ) (h : List (Option F)) :
    K.E (n + 1) f h = K.p h none * K.E n f (h ++ [none]) + ∑ g, K.p h (some g) * K.E n f (h ++ [some g]) := by
  simp only [Kern.E, smul_eq_mul, Fintype.sum_option]

theorem p_le_one (h : List (Option F)) (a : Option F) : K.p h a ≤ 1 := by
  rw [← K.sum_one h]; exact single_le_sum (fun a _ => K.nonneg h a) (mem_univ a)

/-- The probability of a given result. -/
theorem result_le {N : ℕ} {c : ℝ} (c0 : 0 ≤ c) {s : ℕ → ℝ} (s1 : ∀ j, 1 ≤ s j)
    (hp : ∀ h : List (Option F), h.length < N → ∀ f, K.p h (some f) ≤ c * s h.length)
    (hsel : ∀ h : List (Option F), h.length < N → ∀ f ∈ sel h, K.p h (some f) = 0) (M : Finset F) (n : ℕ) :
    ∀ h : List (Option F), h.length + n ≤ N → K.E n (fun h => if sel h = M then (1 : ℝ) else 0) h ≤
      if sel h ⊆ M then c ^ (M \ sel h).card * (n.descFactorial (M \ sel h).card : ℝ) * ∏ i ∈ range n, s (h.length + i)
      else 0 := by
  have s0 : ∀ j, 0 ≤ s j := fun j => zero_le_one.trans (s1 j)
  induction n with
  | zero =>
    intro h _
    rw [Kern.E_zero]
    by_cases e : sel h = M
    · simp [e]
    · rw [if_neg e]
      split_ifs
      · exact mul_nonneg (mul_nonneg (pow_nonneg c0 _) (Nat.cast_nonneg _)) (prod_nonneg fun _ _ => s0 _)
      · exact le_rfl
  | succ n ih =>
    intro h hh
    have hlt : h.length < N := by omega
    have len : ∀ a : Option F, (h ++ [a]).length = h.length + 1 := fun a => by simp
    rw [E_option]
    have in' := ih (h ++ [none]) (by rw [len]; omega)
    rw [sel_none, len] at in'
    have is : ∀ f, _ := fun f => ih (h ++ [some f]) (by rw [len]; omega)
    simp only [sel_some, len] at is
    have pos : ∀ h, 0 ≤ K.E n (fun h => if sel h = M then (1 : ℝ) else 0) h := fun h =>
      K.E_nonneg fun h' => by split_ifs <;> norm_num
    by_cases sub : sel h ⊆ M
    · rw [if_pos sub] at in' ⊢
      set r := (M \ sel h).card with hr
      set R' := ∏ i ∈ range n, s (h.length + 1 + i) with hR
      have R0 : 0 ≤ R' := prod_nonneg fun _ _ => s0 _
      have eR : ∏ i ∈ range (n + 1), s (h.length + i) = s h.length * R' := by
        rw [prod_range_succ', mul_comm]
        congr 1
        exact prod_congr rfl fun i _ => by congr 1; omega
      rw [eR]
      have t1 : K.p h none * K.E n (fun h => if sel h = M then (1 : ℝ) else 0) (h ++ [none]) ≤
          c ^ r * (n.descFactorial r : ℝ) * (s h.length * R') := by
        have z : 0 ≤ c ^ r * (n.descFactorial r : ℝ) := mul_nonneg (pow_nonneg c0 _) (Nat.cast_nonneg _)
        calc _ ≤ 1 * K.E n (fun h => if sel h = M then (1 : ℝ) else 0) (h ++ [none]) :=
              mul_le_mul_of_nonneg_right (p_le_one K h none) (pos _)
          _ ≤ c ^ r * (n.descFactorial r : ℝ) * R' := by rw [one_mul]; exact in'
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left R0 (s1 _)) z
      have t2 : ∑ f, K.p h (some f) * K.E n (fun h => if sel h = M then (1 : ℝ) else 0) (h ++ [some f]) ≤
          r * (c * s h.length * (c ^ (r - 1) * (n.descFactorial (r - 1) : ℝ) * R')) := by
        have : ∀ f, K.p h (some f) * K.E n (fun h => if sel h = M then (1 : ℝ) else 0) (h ++ [some f]) ≤
            if f ∈ M \ sel h then c * s h.length * (c ^ (r - 1) * (n.descFactorial (r - 1) : ℝ) * R') else 0 := by
          intro f
          have i := is f
          split_ifs with q
          · obtain ⟨q1, q2⟩ := mem_sdiff.1 q
            rw [if_pos (insert_subset q1 sub)] at i
            have : (M \ insert f (sel h)).card = r - 1 := by
              rw [sdiff_insert, card_erase_of_mem q]
            rw [this] at i
            exact mul_le_mul (hp h hlt f) i (pos _) (mul_nonneg c0 (s0 _))
          · by_cases q2 : f ∈ sel h
            · rw [hsel h hlt f q2, zero_mul]
            · have q1 : f ∉ M := fun q1 => q (mem_sdiff.2 ⟨q1, q2⟩)
              rw [if_neg fun z => q1 (z (mem_insert_self _ _))] at i
              exact mul_nonpos_of_nonneg_of_nonpos (K.nonneg _ _) i
        refine (sum_le_sum fun f _ => this f).trans (le_of_eq ?_)
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      refine (add_le_add t1 t2).trans (le_of_eq ?_)
      rcases Nat.eq_zero_or_pos r with z | z
      · rw [z]; simp
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' z
        have hk : r = k + 1 := hk
        rw [hk, Nat.add_sub_cancel]
        have := desc_succ n k
        have this : ((k : ℝ) + 1) * (n.descFactorial k : ℝ) + (n.descFactorial (k + 1) : ℝ) =
            ((n + 1).descFactorial (k + 1) : ℝ) := by exact_mod_cast this
        rw [← this]; push_cast; ring
    · rw [if_neg sub] at in' ⊢
      refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos (K.nonneg _ _) in') (sum_nonpos fun f _ => ?_)
      have i := is f
      rw [if_neg fun z => sub ((subset_insert _ _).trans z)] at i
      exact mul_nonpos_of_nonneg_of_nonpos (K.nonneg _ _) i

/-- Comparison of expectations along the histories which satisfy an invariant. -/
theorem E_mono_inv {I : List (Option F) → Prop} (step : ∀ h a, I h → K.p h a ≠ 0 → I (h ++ [a])) {f g : List (Option F) → ℝ}
    (n : ℕ) : ∀ h : List (Option F), I h → (∀ h' : List (Option F), h'.length = h.length + n → I h' → f h' ≤ g h') →
      K.E n f h ≤ K.E n g h := by
  induction n with
  | zero => intro h ih H; exact H h rfl ih
  | succ n hn =>
    intro h ih H
    simp only [Kern.E, smul_eq_mul]
    refine sum_le_sum fun a _ => ?_
    rcases eq_or_ne (K.p h a) 0 with z | z
    · rw [z, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (hn _ (step h a ih z) fun h' l i => H h' ?_ i) (K.nonneg h a)
      rw [l, List.length_append, List.length_singleton]; omega

end Kernel

/-! ## The results -/

variable {X : Hyp V F} {σ : Type} {w : F → ℝ} {S : σ → Finset V} {m : σ → ℝ} {η ω κ ε δ ps : ℝ} {N : ℕ}

theorem covers_iff {h : List (Option F)} {u : V} : ¬X.Covers (sel h) u ↔ u ∈ alive X h := by
  rw [mem_alive]
  unfold Hyp.Covers
  push Not
  constructor
  · intro H f hf hu
    obtain ⟨i, hi⟩ := (mem_vs X).1 hu
    exact H f (mem_sel.2 hf) i hi
  · intro H f hf i hi
    exact H f (mem_sel.1 hf) ((mem_vs X).2 ⟨i, hi⟩)

/-- The invariant of the histories of positive probability. -/
def Legal (X : Hyp V F) (w : F → ℝ) (h : List (Option F)) : Prop := X.Matching (sel h) ∧ ∀ f ∈ sel h, w f ≠ 0

theorem legal_nil : Legal X w [] := by
  constructor
  · intro f hf; rw [sel_nil] at hf; exact absurd hf (notMem_empty f)
  · intro f hf; rw [sel_nil] at hf; exact absurd hf (notMem_empty f)

theorem ker_some {κ' : Type} {Y : κ' → List (Option F) → ℝ} (w0 : ∀ f, 0 ≤ w f) (η0 : 0 ≤ η) {h : List (Option F)} {f : F}
    (hf : (ker Y δ X w η w0 η0).p h (some f) ≠ 0) : vs X f ⊆ alive X h ∧ w f ≠ 0 := by
  simp only [ker] at hf
  split_ifs at hf
  · unfold rate at hf
    split_ifs at hf with q
    · refine ⟨q, fun z => hf ?_⟩
      rw [z]; simp
    · exact absurd rfl hf
  · exact absurd rfl hf

theorem legal_step {κ' : Type} {Y : κ' → List (Option F) → ℝ} (w0 : ∀ f, 0 ≤ w f) (η0 : 0 ≤ η) (h : List (Option F))
    (a : Option F) (l : Legal X w h) (ha : (ker Y δ X w η w0 η0).p h a ≠ 0) : Legal X w (h ++ [a]) := by
  rcases a with _ | f
  · unfold Legal; rw [sel_none]; exact l
  · obtain ⟨q1, q2⟩ := ker_some w0 η0 ha
    unfold Legal
    rw [sel_some]
    have dis : ∀ g ∈ sel h, ∀ i j, X.inc f i ≠ X.inc g j := by
      intro g hg i j e
      exact (mem_alive X).1 (q1 ((mem_vs X).2 ⟨i, rfl⟩)) g (mem_sel.1 hg) ((mem_vs X).2 ⟨j, e.symm⟩)
    constructor
    · intro g hg g' hg' ne i j
      rcases mem_insert.1 hg with e | hg <;> rcases mem_insert.1 hg' with e' | hg'
      · exact absurd (e.trans e'.symm) ne
      · rw [e]; exact dis g' hg' i j
      · rw [e']; exact (dis g hg j i).symm
      · exact l.1 g hg g' hg' ne i j
    · intro g hg
      rcases mem_insert.1 hg with e | hg
      · rw [e]; exact q2
      · exact l.2 g hg

theorem card_alive (h : List (Option F)) : (Fintype.card V : ℝ) ≤ (alive X h).card + 4 * (sel h).card := by
  have e : (univ : Finset V) ⊆ alive X h ∪ (sel h).biUnion (vs X) := by
    intro u _
    by_cases q : u ∈ alive X h
    · exact mem_union_left _ q
    · refine mem_union_right _ ?_
      rw [← covers_iff, not_not] at q
      obtain ⟨f, hf, i, hi⟩ := q
      exact mem_biUnion.2 ⟨f, hf, (mem_vs X).2 ⟨i, hi⟩⟩
  have c := (card_le_card e).trans (card_union_le _ _)
  have d : ((sel h).biUnion (vs X)).card ≤ (sel h).card * 4 := card_biUnion_le_card_mul _ _ _ fun f _ => (card_vs X f).le
  rw [card_univ] at c
  have : Fintype.card V ≤ (alive X h).card + 4 * (sel h).card := by omega
  exact_mod_cast this

open scoped Classical in
/-- **Many matchings.** -/
theorem Par.many [Fintype σ] [Nonempty V] (P : Par X w S m η ω κ ε δ ps N) (ω0 : 0 ≤ ω) (c1 : η * ω ≤ 1)
    (good : (ker (YY X w η S m) δ X w η P.w0 P.η0.le).pr N (fun h => ¬Coup.Gd (YY X w η S m) δ h) ≤ 1 / 2)
    {s₀ : σ} (hs : S s₀ = univ) {ℓ : ℕ} (hℓ : 4 * (ℓ : ℝ) + (1 + δ) * m s₀ * pj η N ≤ Fintype.card V) :
    ∃ 𝓜 : Finset (Finset F),
      1 / 2 ≤ (𝓜.card : ℝ) * ((η * ω) ^ ℓ * (N.factorial : ℝ) * ∏ j ∈ range N, ((pj η j)⁻¹) ^ 4) ∧
      ∀ Q ∈ 𝓜, X.Matching Q ∧ ℓ ≤ Q.card ∧ (∀ f ∈ Q, w f ≠ 0) ∧
        ∀ s, ((univ.filter fun u => u ∈ S s ∧ ¬X.Covers Q u).card : ℝ) ≤ (1 + δ) * m s * pj η N := by
  classical
  set K := ker (YY X w η S m) δ X w η P.w0 P.η0.le with hK
  have c0 : 0 ≤ η * ω := mul_nonneg P.η0.le ω0
  have pN := P.ps0.trans_le (P.pj_ge le_rfl)
  let Good : Finset F → Prop := fun Q => X.Matching Q ∧ ℓ ≤ Q.card ∧ (∀ f ∈ Q, w f ≠ 0) ∧
    ∀ s, ((univ.filter fun u => u ∈ S s ∧ ¬X.Covers Q u).card : ℝ) ≤ (1 + δ) * m s * pj η N
  refine ⟨univ.filter Good, ?_, fun Q hQ => (mem_filter.1 hQ).2⟩
  set 𝓜 := univ.filter Good with h𝓜
  set s : ℕ → ℝ := fun j => max 1 (((pj η j)⁻¹) ^ 4) with hsdef
  have se : ∀ j ≤ N, s j = ((pj η j)⁻¹) ^ 4 := fun j hj => by
    refine max_eq_right (one_le_pow₀ ?_)
    exact (one_le_inv₀ (P.ps0.trans_le (P.pj_ge hj))).2 (P.pj_le j)
  -- the end of a good history
  have fin : ∀ h : List (Option F), h.length = N → Legal X w h → Coup.Gd (YY X w η S m) δ h → sel h ∈ 𝓜 := by
    intro h hh l g
    have now : ∀ s, ((S s ∩ alive X h).card : ℝ) ≤ (1 + δ) * m s * pj η N := by
      intro s
      have a := (abs_le.1 (g h.length le_rfl (.inr s))).2
      rw [List.take_length] at a
      have b : YY X w η S m (.inr s) h ≤ 1 + δ := by linarith [(P.init_inr s).2]
      rw [YY_inr, hh, div_le_iff₀ pN, div_le_iff₀ (P.m0 s)] at b
      linarith
    refine mem_filter.2 ⟨mem_univ _, l.1, ?_, l.2, fun s => ?_⟩
    · have a := now s₀
      rw [hs, univ_inter] at a
      have b := card_alive (X := X) h
      have : (ℓ : ℝ) ≤ (sel h).card := by linarith
      exact_mod_cast this
    · have : (univ.filter fun u => u ∈ S s ∧ ¬X.Covers (sel h) u) = S s ∩ alive X h := by
        ext u; rw [mem_filter, mem_inter, covers_iff]; simp
      rw [this]; exact now s
  -- the total probability
  have one : (1 : ℝ) ≤ K.pr N (fun h => ¬Coup.Gd (YY X w η S m) δ h) + ∑ M ∈ 𝓜, K.pr N (fun h => sel h = M) := by
    have e : (1 : ℝ) = K.E N (fun _ => 1) [] := (K.E_const N 1 []).symm
    rw [e]
    unfold Kern.pr
    rw [← K.E_sum, ← K.E_add]
    refine E_mono_inv K (I := Legal X w) (fun h a l z => legal_step P.w0 P.η0.le h a l z) N [] legal_nil fun h hh l => ?_
    have hh : h.length = N := by simpa using hh
    by_cases g : Coup.Gd (YY X w η S m) δ h
    · rw [if_neg (not_not.2 g), zero_add]
      refine le_trans ?_ (single_le_sum (fun M _ => ?_) (fin h hh l g))
      · simp
      · split_ifs <;> norm_num
    · rw [if_pos g]; exact le_add_of_nonneg_right (sum_nonneg fun M _ => by split_ifs <;> norm_num)
  have each : ∀ M ∈ 𝓜, K.pr N (fun h => sel h = M) ≤
      (η * ω) ^ ℓ * (N.factorial : ℝ) * ∏ j ∈ range N, ((pj η j)⁻¹) ^ 4 := by
    intro M hM
    have r := result_le K c0 (s := s) (N := N) (fun j => le_max_left _ _) (fun h hh f => ?_) (fun h hh f hf => ?_) M N []
      (by simp)
    · rw [sel_nil, if_pos (empty_subset _), sdiff_empty] at r
      have pr : ∏ i ∈ range N, s (([] : List (Option F)).length + i) = ∏ j ∈ range N, ((pj η j)⁻¹) ^ 4 :=
        prod_congr rfl fun j hj => by
          rw [List.length_nil, zero_add]; exact se j (mem_range.1 hj).le
      rw [pr] at r
      unfold Kern.pr
      refine le_trans (le_of_eq ?_) (r.trans ?_)
      · refine K.E_congr fun h _ => ?_
        congr
      · refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j hj => by positivity)
        exact mul_le_mul (pow_le_pow_of_le_one c0 c1 (mem_filter.1 hM).2.2.1) (by exact_mod_cast desc_le _ _)
          (Nat.cast_nonneg _) (pow_nonneg c0 _)
    · have q : K.p h (some f) ≤ rate X w η h f := by
        rw [hK]; simp only [ker]
        split_ifs
        · exact le_rfl
        · exact rate_nonneg X w η P.w0 P.η0.le h f
      refine q.trans ((rate_le P.hw ω0 P.η0.le h f).trans ?_)
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) c0
    · by_contra z
      obtain ⟨q, _⟩ := ker_some P.w0 P.η0.le z
      exact (mem_alive X).1 (q ((mem_vs X).2 ⟨0, rfl⟩)) f (mem_sel.1 hf) ((mem_vs X).2 ⟨0, rfl⟩)
  have tot := sum_le_sum each
  rw [sum_const, nsmul_eq_mul] at tot
  linarith

end Groups.Grd
