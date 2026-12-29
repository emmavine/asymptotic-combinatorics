module

public import Decomp.Reserve.Basic

@[expose] public section

/-!
# The first phase: the absorption theorem applied to the reserve

`first_phase`: for every balanced graph `Q` in the rest of the host there are `p` disjoint Hamilton circuits, whose arcs are in `Q`, in the backward graph, in the
deterministic part or among the skips, such that every vertex keeps all but `p - (q + b)` of the deterministic arcs and skips.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Decomp.Sector Decomp.Thin Decomp.Place Decomp.Net Decomp.Extract Decomp.Absorb Decomp.Color

noncomputable section

/-- The numerical conditions of the first phase. -/
structure NumA (a₂ β θ C₀ : ℝ) (n Lev cU t q b p h : ℕ) : Prop where
  qb : q ≤ b
  ap : q + b ≤ p
  ph : p - (q + b) ≤ h
  low : (n : ℝ) ^ (1 / 2 : ℝ) ≤ p
  high : (p : ℝ) ≤ (n : ℝ) ^ (2 : ℝ)
  dens1 : C₀⁻¹ * (n : ℝ) ^ (-β) * p ≤ (q + b : ℕ)
  dens2 : ((q + b : ℕ) : ℝ) ≤ C₀ * (n : ℝ) ^ (-β) * p
  lev : (Lev : ℝ) ≤ C₀ * (n : ℝ) ^ θ
  virt : (cU : ℝ) ≤ C₀ * (n : ℝ) ^ θ
  skips : (t : ℝ) ≤ C₀ * (n : ℝ) ^ θ
  C4 : 4 ≤ C₀

variable {V U : Type} {T : ℕ} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] {L : Layout T} [NeZero L.K] {cell : V → L.Cell}
  {levU : U → Fin L.K × Word T} {G : SimpleGraph V} {mt : Fin 3 → V → V} {e : ℕ} {z₀ : Word T} {h b p : ℕ} {fd : Fin T → ℕ}
  {a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ : ℝ} {nn : ℕ → ℕ} {n : ℕ} {S : Sk V U p}

/-- The arcs which must be absorbed. -/
def forced (S : Sk V U p) (Q : V → V → Prop) (x y : V) : Prop := Q x y ∨ S.bck x y

/-- The union of `Q` and of the reserve has no edge in both directions. -/
lemma union_anti (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S) {q : ℕ} {Q : V → V → Prop} (hQ : Balanced (without G S.all) q Q) {x y : V}
    (h1 : Q x y ∨ S.all x y) : ¬ (Q y x ∨ S.all y x) := by
  rintro (h2 | h2) <;> rcases h1 with h1 | h1
  · exact hQ.anti _ _ h1 h2
  · exact (hQ.sub _ _ h2).2.2 h1
  · exact (hQ.sub _ _ h1).2.2 h2
  · exact H.anti _ _ h1 h2

lemma pair_eq (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S) {q : ℕ} {Q : V → V → Prop} (hQ : Balanced (without G S.all) q Q) {x y x' y' : V}
    (h1 : Q x y ∨ S.all x y) (h2 : Q x' y' ∨ S.all x' y') (he : s(x, y) = s(x', y')) : x = x' ∧ y = y' := by
  rcases Sym2.eq_iff.1 he with h | ⟨rfl, rfl⟩
  · exact h
  · exact absurd h2 (union_anti H hQ h1)

set_option maxHeartbeats 1000000 in
theorem first_phase (a₂ B₂ D₂ F₂ β θ C₀ : ℝ) (ha : 0 < a₂) (ha1 : a₂ ≤ 1 / 4) (hB : 0 ≤ B₂) (hD : 0 < D₂) (hF : 0 ≤ F₂) (hβ : 0 < β) (hβa : β < a₂ / 1000) (hθ : 0 ≤ θ)
    (hθβ : θ < β) (nn : ℕ → ℕ) (hC₀ : 4 ≤ C₀) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V U : Type) (T : ℕ) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] (L : Layout T) [NeZero L.K] (cell : V → L.Cell) (levU : U → Fin L.K × Word T)
      (G : SimpleGraph V) (mt : Fin 3 → V → V) (e : ℕ) (z₀ : Word T) (h b p q : ℕ) (fd : Fin T → ℕ) (a₃ B₃ D₃ F₃ : ℝ) (S : Sk V U p),
      Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S → NumA a₂ β θ C₀ n (L.K * 3 ^ T) (Fintype.card U) L.t q b p h →
      ∀ Q, Balanced (without G S.all) q Q → ∃ σ : Fin p → Equiv.Perm V, (∀ c, Decomp.IsCircuit (σ c)) ∧ (∀ x, Function.Injective fun c => σ c x) ∧
        (∀ c x, Q x (σ c x) ∨ S.bck x (σ c x) ∨ S.ds x (σ c x)) ∧
        (∀ x, {y | S.ds x y ∧ ∀ c, σ c x ≠ y}.ncard + (p - (q + b)) = {y | S.ds x y}.ncard) ∧
        ∀ y, {x | S.ds x y ∧ ∀ c, σ c x ≠ y}.ncard + (p - (q + b)) = {x | S.ds x y}.ncard := by
  classical
  obtain ⟨n₀, hn₀⟩ := absorption a₂ B₂ D₂ F₂ β θ C₀ ha ha1 hB hD hF hβ hβa hθ hθβ (by linarith) nn
  refine ⟨n₀, fun n hn V U T _ _ _ _ L _ cell levU G mt e z₀ h b p q fd a₃ B₃ D₃ F₃ S H N Q hQ => ?_⟩
  obtain ⟨k, ν, hk, hν⟩ := exists_number (K := L.K) (T := T) (by have := H.geo.big; omega)
  -- the oriented graph to be absorbed
  let E := {z : V × V // forced S Q z.1 z.2}
  have fW : ∀ {x y : V}, forced S Q x y → Q x y ∨ S.all x y := fun h => h.imp id fun h => .inr h
  let O : OGraph V E :=
    { tail := fun z => z.1.1
      head := fun z => z.1.2
      ne := fun z => z.2.elim (fun h => (hQ.sub _ _ h).1.ne) fun h => H.all_ne (.inr h)
      simple := fun z z' h => Subtype.ext (by
        have : s(z.1.1, z.1.2) = s(z'.1.1, z'.1.2) := Sym2.eq_iff.2 h
        obtain ⟨h1, h2⟩ := pair_eq H hQ (fW z.2) (fW z'.2) this
        exact Prod.ext h1 h2) }
  -- the skips
  set w := p - (q + b) with hw
  let Sx := Fin w × Fin L.t
  have cs : Fintype.card Sx ≤ Fintype.card S.P := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, H.P_card]
    exact Nat.mul_le_mul_right _ N.ph
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le cs
  let tl : Sx → V := fun s => ι s
  let hd : Sx → V := fun s => S.f (ι s)
  let sc : Sx → Fin p := fun s => ⟨s.1, by have := s.1.2; omega⟩
  have hskp : ∀ s, S.skp (tl s) (hd s) := fun s => ⟨(ι s).2, rfl⟩
  have tl_inj : Function.Injective tl := fun s s' h => ι.injective (Subtype.ext h)
  have hd_inj : Function.Injective hd := fun s s' h => tl_inj (H.f_inj (ι s).2 (ι s').2 h)
  have privW : ∀ {c x y}, S.Y c (.inl x) (.inl y) ≠ 0 → S.ds x y := fun h => .inl (H.priv_det _ _ _ h)
  have dsW : ∀ {x y : V}, S.ds x y → Q x y ∨ S.all x y := fun h => .inr (.inl (.inl h))
  have ds_forced : ∀ {x y : V}, S.ds x y → ¬ forced S Q x y := fun h h' => h'.elim (fun h' => (hQ.sub _ _ h').2.1 (.inl (.inl h))) (H.ds_not_bck h)
  let lev : V ⊕ U → Fin (k + 1) := fun u => ν (Sum.elim (lv cell) levU u)
  have lev_iff : ∀ (u : V ⊕ U) i, lev u = i ↔ Sum.elim (lv cell) levU u = ν.symm i := fun u i => by simp only [lev]; rw [Equiv.eq_symm_apply]
  have next : ∀ i, ν.symm (i + 1) = nx (ν.symm i) := fun i => by rw [Equiv.symm_apply_eq, hν, Equiv.apply_symm_apply]
  have cardW : ∀ i, Fintype.card {u // lev u = i} = 30 * L.u := fun i => by
    rw [← H.priv_size (ν.symm i)]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => lev_iff u i)
  have main : Absorbable a₂ B₂ D₂ F₂ β θ C₀ nn n k lev O (q + b) tl hd sc S.Y := by
    refine ⟨?_, ?_, N.virt, fun x => ?_, fun x => ?_, ?_, ?_, fun i => ?_, ?_, fun c => ?_, fun i => ?_, fun hJ => ?_, fun c x y hxy => ?_, fun c i => ?_, ?_⟩
    · have := H.K2
      have h3 : 1 ≤ 3 ^ T := Nat.one_le_pow _ _ (by norm_num)
      have := Nat.le_mul_of_pos_right L.K (show 0 < 3 ^ T by omega)
      omega
    · rw [hk]; exact N.lev
    · -- the out-degrees
      have e1 : #{z : E | O.tail z = x} = {y | forced S Q x y}.ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr (fun z _ => z.1.2) (fun z hz => ?_) (fun z z' hz hz' h => ?_) fun y hy => ⟨⟨(x, y), hy⟩, by simp [O], rfl⟩
        · have : z.1.1 = x := by simpa [O] using hz
          change forced S Q x z.1.2; rw [← this]; exact z.2
        · have a1 : z.1.1 = x := by simpa [O] using hz
          have a2 : z'.1.1 = x := by simpa [O] using hz'
          exact Subtype.ext (Prod.ext (a1.trans a2.symm) h)
      rw [e1, ← hQ.out x, ← H.bck_out x]
      exact Set.ncard_union_eq (s := {y | Q x y}) (t := {y | S.bck x y}) (Set.disjoint_left.2 fun y h1 h2 => (hQ.sub _ _ h1).2.1 (.inr h2)) (Set.toFinite _) (Set.toFinite _)
    · have e1 : #{z : E | O.head z = x} = {y | forced S Q y x}.ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr (fun z _ => z.1.1) (fun z hz => ?_) (fun z z' hz hz' h => ?_) fun y hy => ⟨⟨(y, x), hy⟩, by simp [O], rfl⟩
        · have : z.1.2 = x := by simpa [O] using hz
          change forced S Q z.1.1 x; rw [← this]; exact z.2
        · have a1 : z.1.2 = x := by simpa [O] using hz
          have a2 : z'.1.2 = x := by simpa [O] using hz'
          exact Subtype.ext (Prod.ext h (a1.trans a2.symm))
      rw [e1, ← hQ.inn x, ← H.bck_in x]
      exact Set.ncard_union_eq (s := {y | Q y x}) (t := {y | S.bck y x}) (Set.disjoint_left.2 fun y h1 h2 => (hQ.sub _ _ h1).2.1 (.inr h2)) (Set.toFinite _) (Set.toFinite _)
    · rw [Fintype.card_fin]; exact ⟨N.low, N.high⟩
    · rw [Fintype.card_fin]; exact ⟨N.dens1, N.dens2⟩
    · -- backward arcs
      rw [cardW]
      have h1 := H.bck_many (ν.symm i)
      have h2 : {z : V × V | S.bck z.1 z.2 ∧ lv cell z.1 = nx (ν.symm i) ∧ lv cell z.2 = ν.symm i}.ncard ≤ #{z : E | lev (.inl (O.tail z)) = i + 1 ∧ lev (.inl (O.head z)) = i} := by
        have h3 : #{z : E | lev (.inl (O.tail z)) = i + 1 ∧ lev (.inl (O.head z)) = i} =
            {z : V × V | forced S Q z.1 z.2 ∧ lv cell z.1 = nx (ν.symm i) ∧ lv cell z.2 = ν.symm i}.ncard := by
          rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun z : V × V => forced S Q z.1 z.2))]
          congr 1; ext z
          simp only [lev_iff, next, coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_setOf_eq, Subtype.exists, exists_and_right, exists_eq_right, O, Sum.elim_inl]
          exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
        rw [h3]
        exact Set.ncard_le_ncard (fun z hz => ⟨.inr hz.1, hz.2⟩) (Set.toFinite _)
      have h4 : (q + b) * (30 * L.u) ≤ 4 * #{z : E | lev (.inl (O.tail z)) = i + 1 ∧ lev (.inl (O.head z)) = i} := by
        calc (q + b) * (30 * L.u) ≤ 2 * (b * (30 * L.u)) := by rw [← mul_assoc 2 b]; exact Nat.mul_le_mul_right _ (by have := N.qb; omega)
          _ ≤ _ := by omega
      refine le_trans (b := ((4 * #{z : E | lev (.inl (O.tail z)) = i + 1 ∧ lev (.inl (O.head z)) = i} : ℕ) : ℝ)) (by exact_mod_cast h4) ?_
      push_cast
      exact mul_le_mul_of_nonneg_right hC₀ (Nat.cast_nonneg _)
    · -- the ends of the skips
      rintro (s | s) (s' | s') hs
      · exact congrArg _ (tl_inj hs)
      · have h1 := (H.skp_stage (hskp s)).1
        have h2 := (H.skp_stage (hskp s')).2.1
        have h3 : tl s = hd s' := hs
        rw [h3] at h1; omega
      · have h1 := (H.skp_stage (hskp s')).1
        have h2 := (H.skp_stage (hskp s)).2.1
        have h3 : hd s = tl s' := hs
        rw [← h3] at h1; omega
      · exact congrArg _ (hd_inj hs)
    · -- at most `t` skips for one colour
      refine le_trans ?_ N.skips
      have : #{s : Sx | sc s = c} ≤ #(univ : Finset (Fin L.t)) := by
        refine card_le_card_of_injOn (fun s => s.2) (fun _ _ => mem_univ _) fun s hs s' hs' h => ?_
        have a1 := (mem_filter.1 hs).2
        have a2 := (mem_filter.1 hs').2
        exact Prod.ext (Fin.ext (congrArg (fun c : Fin p => (c : ℕ)) (a1.trans a2.symm))) h
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    · -- the balance
      have c1 : (#{s : Sx | lev (.inl (tl s)) = i} : ℤ) = if ((ν.symm i).1 : ℕ) = T + 1 ∧ (ν.symm i).2 = z₀ then (w * L.t : ℤ) else 0 := by
        have hx : ∀ s, lev (.inl (tl s)) = i ↔ (((ν.symm i).1 : ℕ) = T + 1 ∧ (ν.symm i).2 = z₀) := fun s => by
          obtain ⟨a1, -, a2, -⟩ := H.skp_stage (hskp s)
          rw [lev_iff]
          change lv cell (tl s) = _ ↔ _
          constructor
          · intro h; rw [← h]; exact ⟨a1, a2⟩
          · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext (a1.trans h1.symm)) (a2.trans h2.symm)
        simp only [hx]
        split_ifs with h
        · rw [filter_true_of_mem fun _ _ => h, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
        · rw [filter_false_of_mem fun _ _ => h]; rfl
      have c2 : (#{s : Sx | lev (.inl (hd s)) = i + 1} : ℤ) = if ((nx (ν.symm i)).1 : ℕ) = T + 2 + e ∧ (nx (ν.symm i)).2 = z₀ then (w * L.t : ℤ) else 0 := by
        have hx : ∀ s, lev (.inl (hd s)) = i + 1 ↔ (((nx (ν.symm i)).1 : ℕ) = T + 2 + e ∧ (nx (ν.symm i)).2 = z₀) := fun s => by
          obtain ⟨-, a1, -, a2⟩ := H.skp_stage (hskp s)
          rw [lev_iff, next]
          change lv cell (hd s) = _ ↔ _
          constructor
          · intro h; rw [← h]; exact ⟨a1, a2⟩
          · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext (a1.trans h1.symm)) (a2.trans h2.symm)
        simp only [hx]
        split_ifs with h
        · rw [filter_true_of_mem fun _ _ => h, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
        · rw [filter_false_of_mem fun _ _ => h]; rfl
      have sz : ∀ i, (#{x : V | lev (.inl x) = i} : ℤ) = 30 * L.u - (if ν.symm i ∈ L.Sh then (L.t : ℤ) else 0) := fun i => by
        rw [← H.size' (ν.symm i)]; simp only [lev_iff, Sum.elim_inl]
      rw [c1, c2, sz, sz, next, Fintype.card_fin]
      have key := H.short_step (ν.symm i)
      have ew : (p : ℤ) - ((q + b : ℕ) : ℤ) = w := by have := N.ap; omega
      rw [ew]
      split_ifs at key ⊢ <;> first | omega | (ring_nf) | linarith
    · -- parity
      have hK : Even L.K := by
        rw [hk, Nat.even_mul] at hJ
        exact hJ.resolve_right (Nat.not_even_iff_odd.2 ((by decide : Odd 3).pow))
      obtain ⟨sd1, sd2⟩ := H.side hK
      have par := number_parity (K := L.K) (T := T) (by have := H.geo.big; omega) hK H.K2 ν hk hν
      have par' : ∀ x y : V, (lev (.inl x) : ℕ) % 2 = (lev (.inl y) : ℕ) % 2 ↔ ((cell x).1 : ℕ) % 2 = ((cell y).1 : ℕ) % 2 := fun x y => by
        have h1 := par (lv cell x) (lv cell y)
        have h2 : (lv cell x).1 = (cell x).1 := rfl
        have h3 : (lv cell y).1 = (cell y).1 := rfl
        rw [h2, h3] at h1
        change (ν (lv cell x) : ℕ) % 2 = (ν (lv cell y) : ℕ) % 2 ↔ _
        omega
      refine ⟨fun z => ?_, fun s => ?_, ?_⟩
      · rw [par']; exact sd1 _ _ (z.2.elim (fun h => (hQ.sub _ _ h).1) fun h => H.adj _ _ (.inr h))
      · rw [par']; exact sd1 _ _ (H.adj _ _ (.inl (.inl (.inr (hskp s)))))
      · rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
        · simp
        · have h0 := par (lv cell x₀)
          have cc : ∀ r r' : ℕ, (∀ x : V, (lev (.inl x) : ℕ) % 2 = r ↔ ((cell x).1 : ℕ) % 2 = r') → #{x : V | (lev (.inl x) : ℕ) % 2 = r} = #{x : V | ((cell x).1 : ℕ) % 2 = r'} := by
            intro r r' h; congr 1; ext x; simp only [mem_filter, mem_univ, true_and, h]
          have h1 : ∀ x : V, ((lev (.inl x₀) : ℕ) + (cell x₀).1) % 2 = ((lev (.inl x) : ℕ) + (cell x).1) % 2 := fun x => h0 (lv cell x)
          by_cases c : ((lev (.inl x₀) : ℕ) + (cell x₀).1) % 2 = 0
          · rw [cc 0 0 fun x => by have := h1 x; omega, cc 1 1 fun x => by have := h1 x; omega, sd2]
          · rw [cc 0 1 fun x => by have := h1 x; omega, cc 1 0 fun x => by have := h1 x; omega, sd2]
    · change ν _ = ν _ + 1
      rw [H.priv_lv c x y hxy, hν]
    · have h1 := (H.priv_sec c (ν.symm i)).reindex (Equiv.subtypeEquivRight fun u => lev_iff u i)
        (Equiv.subtypeEquivRight fun u => (lev_iff u (i + 1)).trans (by rw [next]))
      exact h1
    · -- the physical edges
      have skpds : ∀ s, S.ds (tl s) (hd s) := fun s => .inr (hskp s)
      rintro (z | s | ⟨⟨c, x, y⟩, hz⟩) (z' | s' | ⟨⟨c', x', y'⟩, hz'⟩) heq
      · obtain ⟨h1, h2⟩ := pair_eq H hQ (fW z.2) (fW z'.2) heq
        exact congrArg _ (Subtype.ext (Prod.ext h1 h2))
      · obtain ⟨h1, h2⟩ := pair_eq H hQ (fW z.2) (dsW (skpds s')) heq
        exact absurd (by rw [h1, h2]; exact skpds s') (fun h => ds_forced h z.2)
      · obtain ⟨h1, h2⟩ := pair_eq H hQ (fW z.2) (dsW (privW hz')) heq
        exact absurd (by rw [h1, h2]; exact privW hz') (fun h => ds_forced h z.2)
      · obtain ⟨h1, h2⟩ := pair_eq H hQ (dsW (skpds s)) (fW z'.2) heq
        exact absurd (by rw [← h1, ← h2]; exact skpds s) (fun h => ds_forced h z'.2)
      · obtain ⟨h1, h2⟩ := pair_eq H hQ (dsW (skpds s)) (dsW (skpds s')) heq
        rw [tl_inj h1]
      · obtain ⟨h1, h2⟩ := pair_eq H hQ (dsW (skpds s)) (dsW (privW hz')) heq
        exact absurd (H.priv_det _ _ _ hz') (H.skp_not_det (by have := hskp s; rw [h1, h2] at this; exact this))
      · obtain ⟨h1, h2⟩ := pair_eq H hQ (dsW (privW hz)) (fW z'.2) heq
        exact absurd (by rw [← h1, ← h2]; exact privW hz) (fun h => ds_forced h z'.2)
      · obtain ⟨h1, h2⟩ := pair_eq H hQ (dsW (privW hz)) (dsW (skpds s')) heq
        exact absurd (H.priv_det _ _ _ hz) (H.skp_not_det (by have := hskp s'; rw [← h1, ← h2] at this; exact this))
      · obtain ⟨h1, h2⟩ := pair_eq H hQ (dsW (privW hz)) (dsW (privW hz')) heq
        simp only at h1 h2
        subst h1; subst h2
        have := H.priv_dis _ _ _ _ hz hz'
        subst this; rfl
  obtain ⟨σ, A⟩ := hn₀ n hn V U E Sx (Fin p) k lev O (q + b) tl hd sc S.Y main
  refine ⟨σ, A.circuit, fun x c c' h => (A.edges c c' x x (by simp only at h; rw [h])).1, fun c x => ?_, fun x => ?_, fun y => ?_⟩
  · rcases A.other c x with ⟨z, h1, h2⟩ | ⟨s, -, h1, h2⟩ | h1
    · have : forced S Q x (σ c x) := by have := z.2; rwa [show z.1.1 = x from h1, show z.1.2 = σ c x from h2] at this
      exact this.elim .inl fun h => .inr (.inl h)
    · exact .inr (.inr (.inr (by have := hskp s; rwa [h1, h2] at this)))
    · exact .inr (.inr (privW h1))
  · have := rest_out main A x (fun y => S.ds x y) (fun c y h => privW h) (fun s hs => by rw [← hs]; exact .inr (hskp s))
      fun z hz h => ds_forced h (by have := z.2; rw [show z.1.1 = x from hz] at this; exact this)
    rwa [Fintype.card_fin] at this
  · have := rest_in main A y (fun x => S.ds x y) (fun c y h => privW h) (fun s hs => by rw [← hs]; exact .inr (hskp s))
      fun z hz h => ds_forced h (by have := z.2; rw [show z.1.2 = y from hz] at this; exact this)
    rwa [Fintype.card_fin] at this

end

end Decomp.Reserve
