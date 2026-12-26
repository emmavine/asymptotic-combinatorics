module

public import Groups.Steps

/-!
# Weights with prescribed margins (`Weights`, lemma 4.1 of the article)
-/

@[expose] public section

namespace Groups.WeightsProof

open Finset Filter Topology
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Two different names of a cell determine the cell. -/
theorem bij (M : Model) {k k' : Fin 3} (ne : k ≠ k') :
    Function.Bijective fun e : M.Cell => (M.na e k, M.na e k') := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have r : ∀ {x y y'}, M.L x y = M.L x y' → y = y' := fun h => (M.row _).injective h
  have c : ∀ {x x' y}, M.L x y = M.L x' y → x = x' := fun h => (M.col _).injective h
  fin_cases k <;> fin_cases k' <;> first
    | exact absurd rfl ne
    | (simp only [Model.na, nm] at h1 h2
       simp at h1 h2
       first
        | (subst h1; subst h2; rfl)
        | (subst h1; rw [r h2])
        | (subst h2; rw [r h1])
        | (subst h1; rw [c h2])
        | (subst h2; rw [c h1]))

/-- A sum over the cells, written on two of the three names. -/
theorem sum_two (M : Model) {k k' : Fin 3} (ne : k ≠ k') (F : M.α → M.α → ℝ) :
    ∑ e : M.Cell, F (M.na e k) (M.na e k') = ∑ a, ∑ b, F a b := by
  rw [← Fintype.sum_prod_type' F]
  exact (bij M ne).sum_comp fun p => F p.1 p.2

theorem other (k : Fin 3) : ∃ k' : Fin 3, k' ≠ k := by
  fin_cases k
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

/-- Sum over the cells which contain the name `(k, x)`, of a function of another name. -/
theorem sum_cont (M : Model) {k k' : Fin 3} (ne : k ≠ k') (x : M.α) (g : M.α → ℝ) :
    ∑ e ∈ univ.filter (fun e : M.Cell => M.na e k = x), g (M.na e k') = ∑ b, g b := by
  rw [sum_filter, sum_two M ne fun a b => if a = x then g b else 0, sum_comm]
  exact sum_congr rfl fun b _ => by rw [sum_ite_eq', if_pos (mem_univ _)]

theorem card_cont (M : Model) (k : Fin 3) (x : M.α) :
    ∑ _e ∈ univ.filter (fun e : M.Cell => M.na e k = x), (1 : ℝ) = M.n := by
  obtain ⟨k', ne⟩ := other k
  rw [sum_cont M ne.symm x fun _ => 1]
  simp [Model.n]

/-- The margins. -/
noncomputable def marg (w : ι × M.Cell → ℝ) : Res M ι → ℝ
  | .inl e => ∑ i, w (i, e)
  | .inr (i, v) => ∑ e ∈ univ.filter (fun e : M.Cell => M.na e v.1 = v.2), w (i, e)

theorem res_succ (f : ι × M.Cell) (k : Fin 3) : res M f k.succ = .inr (f.1, (k, M.na f.2 k)) := rfl

theorem res_zero (f : ι × M.Cell) : res M f 0 = .inl f.2 := rfl

theorem sum_res (w : ι × M.Cell → ℝ) (u : Res M ι) :
    ∑ f ∈ univ.filter (fun f => ∃ k, res M f k = u), w f = marg w u := by
  rcases u with c | ⟨i, k, x⟩
  · have e : univ.filter (fun f : ι × M.Cell => ∃ k, res M f k = .inl c) = univ.image fun i => (i, c) := by
      ext ⟨j, d⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨k, hk⟩
        refine Fin.cases (motive := fun k => res M (j, d) k = .inl c → _) (fun h => ?_) (fun k h => ?_) k hk
        · rw [res_zero] at h
          exact ⟨j, rfl, (Sum.inl.inj h).symm⟩
        · rw [res_succ] at h; exact absurd h (by simp)
      · rintro ⟨a, -, rfl⟩
        exact ⟨0, rfl⟩
    rw [e, sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
    rfl
  · have e : univ.filter (fun f : ι × M.Cell => ∃ k', res M f k' = .inr (i, (k, x))) =
        (univ.filter fun e : M.Cell => M.na e k = x).image fun e => (i, e) := by
      ext ⟨j, d⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨k', hk⟩
        refine Fin.cases (motive := fun k' => res M (j, d) k' = .inr (i, (k, x)) → _) (fun h => ?_)
          (fun k' h => ?_) k' hk
        · rw [res_zero] at h; exact absurd h (by simp)
        · rw [res_succ] at h
          have h := Sum.inr.inj h
          simp only [Prod.mk.injEq] at h
          obtain ⟨hj, hk', hx⟩ := h
          exact ⟨d, by rw [← hk']; exact hx, hj.symm, rfl⟩
      · rintro ⟨a, ha, rfl, rfl⟩
        refine ⟨k.succ, ?_⟩
        rw [res_succ]
        simp only [ha]
    rw [e, sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    rfl

theorem marg_add (w w' : ι × M.Cell → ℝ) (u : Res M ι) : marg (w + w') u = marg w u + marg w' u := by
  rcases u with c | ⟨i, v⟩ <;> exact sum_add_distrib

theorem marg_sub (w w' : ι × M.Cell → ℝ) (u : Res M ι) : marg (w - w') u = marg w u - marg w' u := by
  rcases u with c | ⟨i, v⟩ <;> exact sum_sub_distrib _ _

/-- `D_v(h) = ∑_i h_{i,v} - ∑_{e ∋ v} h_e`. -/
noncomputable def Dv (h : Res M ι → ℝ) (v : M.Nam) : ℝ :=
  ∑ i : ι, h (.inr (i, v)) - ∑ e ∈ univ.filter (fun e : M.Cell => M.na e v.1 = v.2), h (.inl e)

/-- `h_{i,k} = ∑_x h_{i,(k,x)}`. -/
noncomputable def hk (h : Res M ι → ℝ) (i : ι) (k : Fin 3) : ℝ := ∑ x : M.α, h (.inr (i, (k, x)))

/-- `hbar_v = ∑_{e ∋ v} h_e`. -/
noncomputable def hb (h : Res M ι → ℝ) (v : M.Nam) : ℝ :=
  ∑ e ∈ univ.filter (fun e : M.Cell => M.na e v.1 = v.2), h (.inl e)

noncomputable def hbar (h : Res M ι → ℝ) : ℝ := ∑ e : M.Cell, h (.inl e)

/-- The correction. -/
noncomputable def Lop (h : Res M ι → ℝ) (f : ι × M.Cell) : ℝ :=
  h (.inl f.2) / M.n + (∑ k : Fin 3, (h (.inr (f.1, (k, M.na f.2 k))) - hb h (k, M.na f.2 k) / M.n)) / M.n -
    2 / (M.n : ℝ) ^ 2 * (hk h f.1 0 - hbar h / M.n)

theorem sum_names (M : Model) (k : Fin 3) (g : M.α → ℝ) :
    ∑ e : M.Cell, g (M.na e k) = M.n * ∑ a, g a := by
  obtain ⟨k', ne⟩ := other k
  rw [sum_two M ne.symm fun a _ => g a]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]

theorem sum_hb (h : Res M ι → ℝ) (k : Fin 3) : ∑ x : M.α, hb h (k, x) = hbar h := by
  unfold hb hbar
  exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

theorem err_cell (h : Res M ι → ℝ) (card : Fintype.card ι = M.n) (n0 : 0 < M.n) (c : M.Cell) :
    marg (Lop h) (.inl c) - h (.inl c) =
      (∑ k : Fin 3, Dv h (k, M.na c k)) / M.n -
        2 / (M.n : ℝ) ^ 2 * ∑ x : M.α, Dv h (0, x) := by
  have nz : (M.n : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  have s : ∑ x : M.α, Dv h (0, x) = ∑ i : ι, hk h i 0 - hbar h := by
    unfold Dv
    rw [sum_sub_distrib, sum_comm, ← sum_hb h 0]
    rfl
  have D : ∀ k, Dv h (k, M.na c k) = ∑ i : ι, h (.inr (i, (k, M.na c k))) - hb h (k, M.na c k) := fun _ => rfl
  rw [s]
  change ∑ i : ι, Lop h (i, c) - _ = _
  have cι : ∀ a : ℝ, ∑ _i : ι, a = M.n * a := by
    intro a; rw [sum_const, card_univ, card, nsmul_eq_mul]
  have T : ∑ i : ι, Lop h (i, c) = h (.inl c) +
      (∑ k : Fin 3, Dv h (k, M.na c k)) / M.n - 2 / (M.n : ℝ) ^ 2 * (∑ i : ι, hk h i 0 - hbar h) := by
    simp only [Lop]
    rw [sum_sub_distrib, sum_add_distrib, cι, ← mul_sum, sum_sub_distrib, cι, ← sum_div, sum_comm]
    have e : ∑ k : Fin 3, ∑ i : ι, (h (.inr (i, (k, M.na c k))) - hb h (k, M.na c k) / M.n) =
        ∑ k : Fin 3, Dv h (k, M.na c k) := by
      refine sum_congr rfl fun k _ => ?_
      rw [D, sum_sub_distrib, cι, mul_div_cancel₀ _ nz]
    rw [e, mul_div_cancel₀ _ nz, mul_div_cancel₀ _ nz]
  rw [T]; ring

theorem err_pair (h : Res M ι → ℝ) (n0 : 0 < M.n) (i : ι) (k : Fin 3) (x : M.α) :
    marg (Lop h) (.inr (i, (k, x))) - h (.inr (i, (k, x))) =
      (∑ k' : Fin 3, (hk h i k' - hk h i 0) - (hk h i k - hk h i 0)) / M.n := by
  have nz : (M.n : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  set S := univ.filter (fun e : M.Cell => M.na e k = x) with hS
  have card : ∀ a : ℝ, ∑ _e ∈ S, a = M.n * a := by
    intro a
    have := card_cont M k x
    rw [← hS] at this
    rw [sum_const, nsmul_eq_mul]
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [this]
  have one : ∀ k' : Fin 3, ∑ e ∈ S, (h (.inr (i, (k', M.na e k'))) - hb h (k', M.na e k') / M.n) =
      (hk h i k' - hbar h / M.n) +
        if k' = k then (M.n : ℝ) * (h (.inr (i, (k, x))) - hb h (k, x) / M.n) - (hk h i k - hbar h / M.n) else 0 := by
    intro k'
    split_ifs with q
    · subst q
      have : ∑ e ∈ S, (h (.inr (i, (k', M.na e k'))) - hb h (k', M.na e k') / M.n) =
          ∑ _e ∈ S, (h (.inr (i, (k', x))) - hb h (k', x) / M.n) :=
        sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]
      rw [this, card]; ring
    · rw [add_zero, hS, sum_cont M (Ne.symm q) x fun b => h (.inr (i, (k', b))) - hb h (k', b) / M.n,
        sum_sub_distrib, ← sum_div, sum_hb]
      rfl
  have T : ∑ e ∈ S, Lop h (i, e) = hb h (k, x) / M.n +
      ((∑ k' : Fin 3, (hk h i k' - hbar h / M.n)) +
        ((M.n : ℝ) * (h (.inr (i, (k, x))) - hb h (k, x) / M.n) - (hk h i k - hbar h / M.n))) / M.n -
      2 / (M.n : ℝ) * (hk h i 0 - hbar h / M.n) := by
    simp only [Lop]
    rw [sum_sub_distrib, sum_add_distrib, card, ← sum_div, ← sum_div, sum_comm, sum_congr rfl fun k' _ => one k',
      sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
    have e : ∑ e ∈ S, h (.inl e) = hb h (k, x) := rfl
    rw [e]
    field_simp
  change ∑ e ∈ S, Lop h (i, e) - _ = _
  rw [T]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

/-- `‖L h‖ ≤ 11 ‖h‖ / n`. -/
theorem Lop_le (h : Res M ι → ℝ) (card : Fintype.card ι = M.n) (n0 : 0 < M.n) {B : ℝ} (hB : ∀ u, |h u| ≤ B)
    (f : ι × M.Cell) : |Lop h f| ≤ 11 * B / M.n := by
  have n0' : (0 : ℝ) < M.n := by exact_mod_cast n0
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB (.inl f.2))
  have sumle : ∀ {α : Type} [Fintype α] (s : Finset α) (g : α → ℝ), (∀ a, |g a| ≤ B) →
      |∑ a ∈ s, g a| ≤ s.card * B := by
    intro α _ s g hg
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hg a).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul]
  have cc : ∀ v : M.Nam, ((univ.filter fun e : M.Cell => M.na e v.1 = v.2).card : ℝ) = M.n := by
    intro v
    have := card_cont M v.1 v.2
    simpa only [sum_const, nsmul_eq_mul, mul_one] using this
  have hbv : ∀ v : M.Nam, |hb h v| ≤ M.n * B := by
    intro v
    refine (sumle _ _ fun e => hB _).trans (le_of_eq ?_)
    rw [cc]
  have hbar_le : |hbar h| ≤ (M.n : ℝ) ^ 2 * B := by
    refine (sumle univ _ fun e => hB _).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_prod]
    push_cast; unfold Model.n; ring
  have hk_le : |hk h f.1 0| ≤ M.n * B := by
    refine (sumle univ _ fun x => hB _).trans (le_of_eq ?_)
    rfl
  have a : |h (.inl f.2) / M.n| ≤ B / M.n := by
    rw [abs_div, abs_of_pos n0']
    exact div_le_div_of_nonneg_right (hB _) n0'.le
  have b : |(∑ k : Fin 3, (h (.inr (f.1, (k, M.na f.2 k))) - hb h (k, M.na f.2 k) / M.n)) / M.n| ≤ 6 * B / M.n := by
    rw [abs_div, abs_of_pos n0']
    refine div_le_div_of_nonneg_right ?_ n0'.le
    have one : ∀ k : Fin 3, |h (.inr (f.1, (k, M.na f.2 k))) - hb h (k, M.na f.2 k) / M.n| ≤ 2 * B := by
      intro k
      have q : |hb h (k, M.na f.2 k) / M.n| ≤ B := by
        rw [abs_div, abs_of_pos n0', div_le_iff₀ n0', mul_comm]; exact hbv _
      exact (abs_sub _ _).trans (by linarith [hB (.inr (f.1, (k, M.na f.2 k)))])
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => one k).trans (le_of_eq ?_))
    simp; ring
  have c : |2 / (M.n : ℝ) ^ 2 * (hk h f.1 0 - hbar h / M.n)| ≤ 4 * B / M.n := by
    have q : |hbar h / M.n| ≤ M.n * B := by
      rw [abs_div, abs_of_pos n0', div_le_iff₀ n0']
      exact hbar_le.trans (le_of_eq (by ring))
    have d : |hk h f.1 0 - hbar h / M.n| ≤ 2 * (M.n * B) := (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (M.n : ℝ) ^ 2)]
    refine (mul_le_mul_of_nonneg_left d (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  unfold Lop
  have t1 := abs_sub (h (.inl f.2) / M.n +
    (∑ k : Fin 3, (h (.inr (f.1, (k, M.na f.2 k))) - hb h (k, M.na f.2 k) / M.n)) / M.n)
    (2 / (M.n : ℝ) ^ 2 * (hk h f.1 0 - hbar h / M.n))
  have t2 := abs_add_le (h (.inl f.2) / M.n)
    ((∑ k : Fin 3, (h (.inr (f.1, (k, M.na f.2 k))) - hb h (k, M.na f.2 k) / M.n)) / M.n)
  have e : 11 * B / (M.n : ℝ) = B / M.n + 6 * B / M.n + 4 * B / M.n := by ring
  rw [e]
  linarith

/-- `‖marg (L h) - h‖ ≤ 5 ξ` if the defects of `h` are at most `ξ n`. -/
theorem err_le (h : Res M ι → ℝ) (card : Fintype.card ι = M.n) (n0 : 0 < M.n) {ξ : ℝ} (hD : ∀ v, |Dv h v| ≤ ξ * M.n)
    (hK : ∀ i k k', |hk h i k - hk h i k'| ≤ ξ * M.n) (u : Res M ι) : |marg (Lop h) u - h u| ≤ 5 * ξ := by
  have n0' : (0 : ℝ) < M.n := by exact_mod_cast n0
  have xa : Nonempty M.α := Fintype.card_pos_iff.1 n0
  obtain ⟨x0⟩ := xa
  have xi0 : 0 ≤ ξ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hD (0, x0))) n0'
  rcases u with c | ⟨i, k, x⟩
  · rw [err_cell h card n0]
    have a : |(∑ k : Fin 3, Dv h (k, M.na c k)) / M.n| ≤ 3 * ξ := by
      rw [abs_div, abs_of_pos n0', div_le_iff₀ n0']
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => hD _).trans (le_of_eq ?_))
      simp; ring
    have b : |2 / (M.n : ℝ) ^ 2 * ∑ x : M.α, Dv h (0, x)| ≤ 2 * ξ := by
      have s : |∑ x : M.α, Dv h (0, x)| ≤ M.n * (ξ * M.n) := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hD _).trans (le_of_eq ?_))
        rw [sum_const, card_univ, nsmul_eq_mul]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (M.n : ℝ) ^ 2)]
      refine (mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq ?_)
      field_simp
    exact (abs_sub _ _).trans (by linarith)
  · rw [err_pair h n0, abs_div, abs_of_pos n0', div_le_iff₀ n0']
    have b : |∑ k' : Fin 3, (hk h i k' - hk h i 0) - (hk h i k - hk h i 0)| ≤ 2 * (ξ * M.n) := by
      have p : 0 ≤ ξ * M.n := mul_nonneg xi0 n0'.le
      simp only [Fin.sum_univ_three]
      have h1 := abs_le.1 (hK i 1 0)
      have h2 := abs_le.1 (hK i 2 0)
      rw [abs_le]
      fin_cases k <;> simp <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine b.trans ?_
    nlinarith

theorem weights : Weights := by
  refine ⟨44, fun M ι _ _ ϑ ξ S xi0 xiθ θ50 card deg defv defk => ?_⟩
  rcases Nat.eq_zero_or_pos M.n with n0 | n0
  · have e : IsEmpty M.α := Fintype.card_eq_zero_iff.1 n0
    refine ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun f => isEmptyElim f.2.1, fun u _ => ?_⟩
    rcases u with c | ⟨i, k, x⟩
    · exact isEmptyElim c.1
    · exact isEmptyElim x
  have n0' : (0 : ℝ) < M.n := by exact_mod_cast n0
  have θ0 : 0 ≤ ϑ := xi0.le.trans xiθ
  set h : Res M ι → ℝ := fun u => if u ∈ S then 1 else 0 with hh
  set E : ι × M.Cell → Prop := fun f => ∀ k, res M f k ∈ S with hE
  set Rst : (ι × M.Cell → ℝ) → ι × M.Cell → ℝ := fun w f => if E f then w f else 0 with hPi
  set w0 : ι × M.Cell → ℝ := Rst (fun _ => 1 / M.n) with hw0
  set step : (ι × M.Cell → ℝ) → ι × M.Cell → ℝ := fun w => w + Rst (Lop (h - marg w)) with hstep
  set W : ℕ → ι × M.Cell → ℝ := fun m => step^[m] w0 with hW
  have Wsucc : ∀ m, W (m + 1) = W m + Rst (Lop (h - marg (W m))) := by
    intro m; simp only [hW, Function.iterate_succ_apply', hstep]
  have vanish : ∀ m f, ¬E f → W m f = 0 := by
    intro m f hf
    induction m with
    | zero => exact if_neg hf
    | succ m ih =>
      rw [Wsucc, Pi.add_apply, ih, zero_add]
      exact if_neg hf
  have zero_off : ∀ (w : ι × M.Cell → ℝ), (∀ f, ¬E f → w f = 0) → ∀ u ∉ S, marg w u = 0 := by
    intro w hw u hu
    rw [← sum_res]
    refine sum_eq_zero fun f hf => hw f fun c => ?_
    obtain ⟨k, hk⟩ := (mem_filter.1 hf).2
    exact hu (hk ▸ c k)
  -- the survivors at a remaining resource
  have count : ∀ u ∈ S, (1 - ϑ) * M.n ≤ ((univ.filter fun f => ∃ k, res M f k = u).filter E).card ∧
      (univ.filter fun f => ∃ k, res M f k = u).card = M.n := by
    intro u hu
    constructor
    · refine (deg u hu).trans (le_of_eq ?_)
      rw [filter_filter]
    · have s := sum_res (M := M) (ι := ι) (fun _ => 1) u
      simp only [sum_const, nsmul_eq_mul, mul_one] at s
      have t : marg (M := M) (ι := ι) (fun _ => (1 : ℝ)) u = M.n := by
        rcases u with c | ⟨i, k, x⟩
        · simp only [marg, sum_const, card_univ, card, nsmul_eq_mul, mul_one]
        · exact card_cont M k x
      rw [t] at s
      exact_mod_cast s
  have r0 : ∀ u, |(h - marg w0) u| ≤ ϑ := by
    intro u
    rw [Pi.sub_apply]
    by_cases hu : u ∈ S
    swap
    · rw [zero_off w0 (fun f hf => if_neg hf) u hu, hh]
      simp only [if_neg hu, sub_zero, abs_zero]
      exact θ0
    obtain ⟨lo, al⟩ := count u hu
    have m : marg w0 u = ((univ.filter fun f => ∃ k, res M f k = u).filter E).card / M.n := by
      rw [← sum_res]
      simp only [hw0, hPi]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    have hi : (((univ.filter fun f => ∃ k, res M f k = u).filter E).card : ℝ) ≤ M.n := by
      exact_mod_cast (card_filter_le _ _).trans al.le
    have h1 : h u = 1 := if_pos hu
    rw [m, h1, abs_le]
    have a : (((univ.filter fun f => ∃ k, res M f k = u).filter E).card : ℝ) / M.n ≤ 1 := by
      rw [div_le_one n0']; exact hi
    have b : 1 - ϑ ≤ (((univ.filter fun f => ∃ k, res M f k = u).filter E).card : ℝ) / M.n := by
      rw [le_div_iff₀ n0']; exact lo
    exact ⟨by linarith, by linarith⟩
  -- one step
  have contract : ∀ w : ι × M.Cell → ℝ, (∀ f, ¬E f → w f = 0) → (∀ f, ¬E f → (0 : ℝ) = 0) → ∀ B : ℝ, 11 * ξ ≤ B →
      (∀ u, |(h - marg w) u| ≤ B) → ∀ u, |(h - marg (w + Rst (Lop (h - marg w)))) u| ≤ 3 / 4 * B := by
    intro w hw _ B hB hr u
    set ρ := h - marg w with hρ
    have B0 : 0 ≤ B := le_trans (by linarith) hB
    by_cases hu : u ∈ S
    swap
    · rw [Pi.sub_apply, zero_off (w + Rst (Lop ρ)) (fun f hf => by
        rw [Pi.add_apply, hw f hf, zero_add]; exact if_neg hf) u hu]
      have h0 : h u = 0 := if_neg hu
      rw [h0, sub_zero, abs_zero]
      positivity
    -- defects of the residual are those of `h`
    have good : ∀ u', |marg (Lop ρ) u' - ρ u'| = |marg (Lop h) u' - h u'| := by
      intro u'
      have key : ∀ u', marg (Lop (marg w)) u' = marg w u' := by
        have D0 : ∀ v, Dv (marg w) v = 0 := by
          intro v
          unfold Dv marg
          rw [sub_eq_zero]
          exact sum_comm
        have K0 : ∀ i k k', hk (marg w) i k - hk (marg w) i k' = 0 := by
          intro i k k'
          have one : ∀ k, hk (marg w) i k = ∑ e : M.Cell, w (i, e) := by
            intro k
            unfold hk marg
            exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
          rw [one, one, sub_self]
        intro u'
        have e := err_le (marg w) card n0 (ξ := 0) (fun v => by rw [D0, abs_zero, zero_mul])
          (fun i k k' => by rw [K0, abs_zero, zero_mul]) u'
        rw [mul_zero] at e
        exact sub_eq_zero.1 (abs_nonpos_iff.1 e)
      have lin : Lop ρ = Lop h - Lop (marg w) := by
        funext f
        have a : ∀ v, hb ρ v = hb h v - hb (marg w) v := fun v => sum_sub_distrib _ _
        have b : hbar ρ = hbar h - hbar (marg w) := sum_sub_distrib _ _
        have c : hk ρ f.1 0 = hk h f.1 0 - hk (marg w) f.1 0 := sum_sub_distrib _ _
        have d : ∀ u, ρ u = h u - marg w u := fun _ => rfl
        simp only [Lop, Pi.sub_apply, a, b, c, d, Fin.sum_univ_three]
        ring
      rw [lin, marg_sub, key]
      congr 1
      rw [hρ, Pi.sub_apply]; ring
    have dv : ∀ v, |Dv h v| ≤ ξ * M.n := by
      intro v
      have a : ∑ i : ι, h (.inr (i, v)) = ((univ.filter fun i : ι => (.inr (i, v) : Res M ι) ∈ S).card : ℝ) := by
        simp only [hh, sum_boole]
      have b : ∑ e ∈ univ.filter (fun e : M.Cell => M.na e v.1 = v.2), h (.inl e) =
          ((univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ (.inl e : Res M ι) ∈ S).card : ℝ) := by
        simp only [hh, sum_boole, filter_filter]
      unfold Dv
      rw [a, b]
      exact defv v
    have dk : ∀ i k k', |hk h i k - hk h i k'| ≤ ξ * M.n := by
      intro i k k'
      have a : ∀ k, hk h i k = ((univ.filter fun x : M.α => (.inr (i, (k, x)) : Res M ι) ∈ S).card : ℝ) := by
        intro k; unfold hk; simp only [hh, sum_boole]
      rw [a, a]
      exact defk i k k'
    have e1 : |ρ u - marg (Lop ρ) u| ≤ 5 * ξ := by
      rw [abs_sub_comm, good]
      exact err_le h card n0 dv dk u
    have e2 : |marg (Lop ρ) u - marg (Rst (Lop ρ)) u| ≤ ϑ * M.n * (11 * B / M.n) := by
      rw [← marg_sub, ← sum_res]
      set F := univ.filter (fun f => ∃ k, res M f k = u) with hF
      have z : ∑ f ∈ F, (Lop ρ - Rst (Lop ρ)) f = ∑ f ∈ F.filter (fun f => ¬E f), Lop ρ f := by
        rw [sum_filter (fun f => ¬E f)]
        refine sum_congr rfl fun f _ => ?_
        simp only [Pi.sub_apply, hPi]
        split_ifs <;> ring
      rw [z]
      obtain ⟨lo, al⟩ := count u hu
      rw [← hF] at lo al
      have few : ((F.filter fun f => ¬E f).card : ℝ) ≤ ϑ * M.n := by
        have s := card_filter_add_card_filter_not (s := F) E
        rw [al] at s
        have s' : (((F.filter E).card : ℕ) : ℝ) + (F.filter fun f => ¬E f).card = M.n := by exact_mod_cast s
        linarith
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f _ => Lop_le ρ card n0 hr f).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right few (by positivity)
    have e3 : ϑ * M.n * (11 * B / M.n) = 11 * ϑ * B := by
      have := n0'.ne'
      field_simp
    have split : (h - marg (w + Rst (Lop ρ))) u =
        (ρ u - marg (Lop ρ) u) + (marg (Lop ρ) u - marg (Rst (Lop ρ)) u) := by
      rw [Pi.sub_apply, marg_add, hρ, Pi.sub_apply]; ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    have m := mul_le_mul_of_nonneg_right θ50 B0
    rw [e3] at e2
    linarith
  -- the number of steps
  have ex : ∃ m, (3 / 4 : ℝ) ^ m * ϑ ≤ 11 * ξ := by
    have t : Tendsto (fun m : ℕ => (3 / 4 : ℝ) ^ m * ϑ) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)).mul_const ϑ
      simpa using this
    obtain ⟨m, hm⟩ := (t.eventually_lt_const (show (0 : ℝ) < 11 * ξ by positivity)).exists
    exact ⟨m, hm.le⟩
  set K := Nat.find ex with hK
  have inv : ∀ m ≤ K, (∀ u, |(h - marg (W m)) u| ≤ max (11 * ξ) ((3 / 4) ^ m * ϑ)) ∧
      ∀ f, E f → |W m f - 1 / M.n| ≤ 44 * (ϑ - (3 / 4) ^ m * ϑ) / M.n := by
    intro m
    induction m with
    | zero =>
      intro _
      constructor
      · intro u
        refine (r0 u).trans (le_trans (le_of_eq ?_) (le_max_right _ _))
        ring
      · intro f hf
        have e : W 0 f = 1 / M.n := if_pos hf
        rw [e, sub_self, abs_zero, pow_zero, one_mul, sub_self, mul_zero, zero_div]
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have big : 11 * ξ < (3 / 4) ^ m * ϑ := not_le.1 (Nat.find_min ex (show m < Nat.find ex by omega))
      have ih1' : ∀ u, |(h - marg (W m)) u| ≤ (3 / 4) ^ m * ϑ := fun u =>
        (ih1 u).trans (max_le big.le le_rfl)
      constructor
      · intro u
        rw [Wsucc]
        refine (contract (W m) (vanish m) (fun _ _ => rfl) _ big.le ih1' u).trans (le_trans (le_of_eq ?_)
          (le_max_right _ _))
        rw [pow_succ]; ring
      · intro f hf
        have d : |Lop (h - marg (W m)) f| ≤ 11 * ((3 / 4) ^ m * ϑ) / M.n := Lop_le _ card n0 ih1' f
        have e : W (m + 1) f - 1 / M.n = (W m f - 1 / M.n) + Lop (h - marg (W m)) f := by
          rw [Wsucc, Pi.add_apply]
          have : Rst (Lop (h - marg (W m))) f = Lop (h - marg (W m)) f := if_pos hf
          rw [this]; ring
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add (ih2 f hf) d).trans (le_of_eq ?_))
        rw [pow_succ]; ring
  obtain ⟨fin1, fin2⟩ := inv K le_rfl
  have small : (3 / 4 : ℝ) ^ K * ϑ ≤ 11 * ξ := Nat.find_spec ex
  have close : ∀ f, E f → |(M.n : ℝ) * W K f - 1| ≤ 44 * ϑ := by
    intro f hf
    have a := fin2 f hf
    have p : 0 ≤ (3 / 4 : ℝ) ^ K * ϑ := mul_nonneg (by positivity) θ0
    have e : (M.n : ℝ) * W K f - 1 = M.n * (W K f - 1 / M.n) := by
      have := n0'.ne'
      field_simp
    rw [e, abs_mul, abs_of_pos n0']
    refine (mul_le_mul_of_nonneg_left a n0'.le).trans ?_
    rw [mul_div_cancel₀ _ n0'.ne']
    linarith
  refine ⟨W K, fun f => ?_, fun f hf => vanish K f hf, close, fun u hu => ?_⟩
  · by_cases hf : E f
    swap
    · rw [vanish K f hf]
    have a := (abs_le.1 (close f hf)).1
    have b : 0 ≤ (M.n : ℝ) * W K f := by linarith
    exact nonneg_of_mul_nonneg_right b n0'
  · rw [sum_res]
    have a := (fin1 u).trans (max_le le_rfl small)
    have h1 : h u = 1 := if_pos hu
    rw [Pi.sub_apply, h1, abs_sub_comm] at a
    exact a

end Groups.WeightsProof
