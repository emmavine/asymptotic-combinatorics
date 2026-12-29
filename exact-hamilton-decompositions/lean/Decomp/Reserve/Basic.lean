module

public import Decomp.Reserve.Skeleton

@[expose] public section

/-!
# Elementary consequences of `Skel`

Disjointness of the parts, the total degree, the sizes of the levels and the parity of their numbers.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Decomp.Sector Decomp.Thin Decomp.Place Decomp.Net Decomp.Extract

noncomputable section

variable {V U : Type} {T : ℕ} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] {L : Layout T} [NeZero L.K] {cell : V → L.Cell}
  {levU : U → Fin L.K × Word T} {G : SimpleGraph V} {mt : Fin 3 → V → V} {e : ℕ} {z₀ : Word T} {h b p : ℕ} {fd : Fin T → ℕ}
  {a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ : ℝ} {nn : ℕ → ℕ} {n : ℕ} {S : Sk V U p}

lemma IsWin.ge {s : ℕ} (H : Geo L e z₀) (hs : IsWin L s) : 2 * T + 20 ≤ s ∧ s + 1 < L.K := by
  obtain ⟨j, h1, h2⟩ := hs
  have := H.win j; have := L.wa_end j; omega

namespace Skel

variable (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S)
include H

lemma K2 : 2 ≤ L.K := by have := H.geo.big; omega

lemma skp_stage {x y : V} (hs : S.skp x y) : ((cell x).1 : ℕ) = T + 1 ∧ ((cell y).1 : ℕ) = T + 2 + e ∧ (cell x).2.1 = z₀ ∧ (cell y).2.1 = z₀ := by
  obtain ⟨h1, rfl⟩ := hs
  exact ⟨(H.P_lv x h1).1, (H.f_lv x h1).1, (H.P_lv x h1).2, (H.f_lv x h1).2⟩

lemma det_stage {x y : V} (hd : S.det x y) : (cell y).1 = (cell x).1 + 1 := congrArg Prod.fst (H.det_lv x y hd)

lemma det_word {x y : V} (hd : S.det x y) : (cell y).2.1 = passE (cell x).1 (cell x).2.1 := congrArg Prod.snd (H.det_lv x y hd)

lemma skp_not_det {x y : V} (hs : S.skp x y) : ¬ S.det x y := by
  intro hd
  obtain ⟨h1, h2, -⟩ := H.skp_stage hs
  have h3 := congrArg Fin.val (H.det_stage hd)
  have := H.geo.e12; have := H.geo.big
  rw [val_next' H.K2 (by omega)] at h3
  omega

lemma des_win {x y : V} (hd : S.des x y) : IsWin L (cell x).1 := by
  obtain ⟨j, c, h1, -⟩ := (H.des_iff x y).1 hd
  exact ⟨j, h1⟩

lemma ds_not_des {x y : V} (hs : S.ds x y) : ¬ S.des x y := by
  intro hd
  rcases hs with hs | hs
  · exact H.det_des x y hs hd
  · have := (H.des_win hd).ge H.geo; have := (H.skp_stage hs).1; omega

lemma ds_not_fre {x y : V} (hs : S.ds x y) : ¬ S.fre x y := by
  intro hd
  rcases hs with hs | hs
  · exact H.det_fre x y hs hd
  · obtain ⟨j, h1, -⟩ := H.fre_lv x y hd
    have := (H.skp_stage hs).1; have := j.2; omega

lemma des_not_fre {x y : V} (hs : S.des x y) : ¬ S.fre x y := by
  intro hd
  obtain ⟨j, h1, -⟩ := H.fre_lv x y hd
  have := (H.des_win hs).ge H.geo; have := j.2; omega

/-- The colours of the private entries. -/
lemma ds_not_bck {x y : V} (hs : S.ds x y) : ¬ S.bck x y := H.fwd_bck x y (.inl hs)

/-- The number of the designated arcs. -/
lemma des_out (N : ∀ j v, InW cell j v → Function.Injective fun c => mt c v) (x : V) (hx : IsWin L (cell x).1) : {y | S.des x y}.ncard = 3 := by
  obtain ⟨j, hj⟩ := hx
  have : {y | S.des x y} = Set.range fun c => mt c x := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_range, H.des_iff]
    exact ⟨fun ⟨_, c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨j, c, hj, h⟩⟩
  rw [this, Decomp.ncard_range_injective (N j x hj), Nat.card_fin]

lemma des_none (x : V) (hx : ¬ IsWin L (cell x).1) : {y | S.des x y} = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hy => hx (H.des_win hy)

lemma fre_none (x : V) (hx : T ≤ (cell x).1) : {y | S.fre x y} = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun y hy => by
    obtain ⟨j, h1, -⟩ := H.fre_lv x y hy
    have := j.2; omega

/-- **The out-degree of the reserve.** -/
theorem all_out (N : ∀ j v, InW cell j v → Function.Injective fun c => mt c v) (hf : ∀ j, fd j ≤ h) (h3 : 3 ≤ h) (x : V) : {y | S.all x y}.ncard = h + b := by
  have e1 : {y | S.all x y} = ({y | S.ds x y} ∪ ({y | S.fre x y} ∪ {y | S.des x y})) ∪ {y | S.bck x y} := rfl
  have dj : Disjoint {y | S.ds x y} ({y | S.fre x y} ∪ {y | S.des x y}) := by
    rw [Set.disjoint_left]
    rintro y hy (hy' | hy')
    exacts [H.ds_not_fre hy hy', H.ds_not_des hy hy']
  rw [e1, Set.ncard_union_eq (Set.disjoint_left.2 fun y hy hy' => H.fwd_bck x y hy hy') (Set.toFinite _) (Set.toFinite _), H.bck_out,
    Set.ncard_union_eq dj (Set.toFinite _) (Set.toFinite _), H.ds_out]
  congr 1
  unfold wd
  split_ifs with c1 c2
  · rw [H.des_none x fun hw => by have := hw.ge H.geo; omega, Set.union_empty, H.fre_out x ⟨_, c1⟩ rfl]
    have := hf ⟨_, c1⟩; omega
  · rw [H.fre_none x (by omega), Set.empty_union, H.des_out N x c2]; omega
  · rw [H.fre_none x (by omega), H.des_none x c2]; simp

/-- The arcs of the reserve have no loop and are arcs of `G`. -/
lemma all_ne {x y : V} (hs : S.all x y) : x ≠ y := (H.adj x y hs).ne

/-- The sizes of the levels. -/
lemma size' (x : Fin L.K × Word T) : (#{v | lv cell v = x} : ℤ) = 30 * L.u - (if x ∈ L.Sh then (L.t : ℤ) else 0) := by
  have := H.size x
  split_ifs at this ⊢ <;> omega

/-- The balance of the skips. -/
lemma short_step (x : Fin L.K × Word T) : ((if (x.1 : ℕ) = T + 1 ∧ x.2 = z₀ then (1 : ℤ) else 0) - if ((nx x).1 : ℕ) = T + 2 + e ∧ (nx x).2 = z₀ then 1 else 0) =
    (if nx x ∈ L.Sh then 1 else 0) - if x ∈ L.Sh then 1 else 0 := by
  have g1 := H.geo.big
  have g2 := H.geo.e12
  have v := val_next H.K2 x.1
  have hs := x.1.2
  rw [nx_apply]
  simp only [H.geo.sh, v]
  by_cases hT : T ≤ (x.1 : ℕ)
  · rw [passE_ord hT, Equiv.Perm.one_apply]
    by_cases hz : x.2 = z₀
    · simp only [hz, and_true]
      split_ifs <;> omega
    · simp [hz]
  · have h1 : ¬ (x.1 : ℕ) + 1 = L.K := by omega
    simp only [if_neg h1]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end Skel

/-- A function which does not change along a circuit is constant. -/
lemma const_of_circuit {X Z : Type} {τ : Equiv.Perm X} (h : Decomp.IsCircuit τ) (φ : X → Z) (hφ : ∀ x, φ (τ x) = φ x) (x y : X) : φ x = φ y := by
  obtain ⟨k, hk⟩ := h x y
  rw [← hk]
  have h1 : ∀ (j : ℕ) z, φ ((τ ^ j) z) = φ z := by
    intro j
    induction j with
    | zero => intro z; simp
    | succ j ih => intro z; rw [pow_succ', Equiv.Perm.mul_apply, hφ, ih]
  cases k with
  | ofNat k => simp [h1]
  | negSucc k =>
    rw [zpow_negSucc]
    have := h1 (k + 1) ((τ ^ (k + 1))⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
    exact this

/-- **The parity of the number of a level** is the parity of the stage, up to a constant, if the number of stages is even. -/
lemma number_parity {K k : ℕ} [NeZero K] (hT : T < K) (hK : Even K) (h2 : 2 ≤ K) (ν : Fin K × Word T ≃ Fin (k + 1)) (hk : k + 1 = K * 3 ^ T) (hν : ∀ x, ν (nx x) = ν x + 1)
    (x y : Fin K × Word T) : ((ν x : ℕ) + x.1) % 2 = ((ν y : ℕ) + y.1) % 2 := by
  refine const_of_circuit (isCircuit_nx hT) (fun x => ((ν x : ℕ) + (x.1 : ℕ)) % 2) (fun x => ?_) x y
  have ek : (k + 1) % 2 = 0 := by rw [hk]; exact Nat.even_iff.1 (hK.mul_right _)
  have eK := Nat.even_iff.1 hK
  have h1 : 2 ≤ k + 1 := by rw [hk]; exact h2.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have e1 : (ν (nx x) : ℕ) = if (ν x : ℕ) + 1 = k + 1 then 0 else (ν x : ℕ) + 1 := by rw [hν, val_next h1]
  have e2 : ((nx x).1 : ℕ) = if (x.1 : ℕ) + 1 = K then 0 else (x.1 : ℕ) + 1 := val_next h2 _
  simp only [e1, e2]
  split_ifs <;> omega

end

end Decomp.Reserve
