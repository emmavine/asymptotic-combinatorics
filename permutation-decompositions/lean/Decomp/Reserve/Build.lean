module

public import Decomp.Reserve.Passages
public import Decomp.Reserve.Factors

@[expose] public section

/-!
# Construction of the reserve

`build`: from the placement, the network and the disjoint supports to `Skel`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Place Decomp.Net Decomp.Commutator Decomp.Thin Realization Realization.Slicing

noncomputable section

/-- The numerical conditions of the construction. -/
structure NumS {T : ℕ} (L : Layout T) (a κ γ : ℝ) (n h b p : ℕ) (fd k : Fin T → ℕ) : Prop where
  low : ∀ s < L.K, 2 ≤ wd L h fd s
  up : ∀ s < L.K, (wd L h fd s : ℝ) * (2 / m0 n κ) ≤ 1 / 6
  blow : 2 ≤ b
  bup : (b : ℝ) * (2 / m0 n κ) ≤ 1 / 6
  t : (L.t : ℝ) ≤ (n : ℝ) ^ (a4 a / 4)
  pn : (p : ℝ) ≤ n
  pg : p * (n : ℝ) ^ γ * (2 / m0 n κ) ≤ 1
  priv : ∀ s < L.K, 2 * p * (n : ℝ) ^ γ ≤ wd L h fd s / 20
  skips : (h + b) * L.t ≤ 30 * L.u
  k1 : ∀ j, (n : ℝ) ^ (κ / 11) ≤ k j
  k2 : ∀ j, (k j : ℝ) * (2 / m0 n κ) ≤ (n : ℝ) ^ (-κ)
  fd : ∀ j, fd j = 2 * 3 ^ (j : ℕ) * k j
  e1 : (n : ℝ) ^ (-a / 20) ≤ 1
  e2 : (n : ℝ) ^ (-a / 10) ≤ 1

/-- The virtual places. -/
abbrev Vir {V : Type} {T : ℕ} {L : Layout T} (vt : Fin L.K × Word T → Finset V) : Type := {z : (Fin L.K × Word T) × V // z.2 ∈ vt z.1}

set_option maxHeartbeats 2000000 in
theorem build (a β D κ γ : ℝ) (T : ℕ) (ha : 0 < a) (hβ : 0 ≤ β) (hD : 0 < D) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) (hγ : 0 < γ) (hγ4 : γ ≤ 4) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V σ' : Type) [Fintype V] [DecidableEq V] [Fintype σ'] [DecidableEq σ'] (Cₑ : ℝ) (M : ℕ) (G : SimpleGraph V) (I J : Finset V) (sd : ℕ → σ') (i₀ j₀ : σ') (pt : V → σ')
      (μ : (Vertex → V) → ℝ) (L : Layout T) [NeZero L.K] (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (vt : Fin L.K × Word T → Finset V) (mt : Fin 3 → V → V)
      (l : Fin T) (e : ℕ) (z₀ : Word T) (h b p : ℕ) (fd k : Fin T → ℕ), Base a β D κ Cₑ nn n M G I J sd i₀ j₀ pt μ L cell copies vt mt l e z₀ → NumS L a κ γ n h b p fd k →
      Fintype.card (Vir vt) ≤ 2 * L.t ∧ ∃ S : Sk V (Vir vt) p, (∀ x y, S.bck x y → (cell x).1 = (cell y).1 + 1 ∨ (((cell y).1 : ℕ) = T + 1 ∧ ((cell x).1 : ℕ) = T + 2 + e)) ∧ Skel L cell (fun z => z.1.1) G mt e z₀ h b p fd (min (a4 a / 2) (γ / 16)) (β + a + 2) D 5 (a5 a κ / 2) (β + a + 3) (D + 1) 5 nn n S := by
  classical
  obtain ⟨n₁, h₁⟩ := supports a β D κ T ha hβ hD hκ hκ1 nn
  obtain ⟨n₂, h₂⟩ := free_part a β D κ T ha hβ hD hκ nn
  obtain ⟨n₃, h₃⟩ := privates (a4 a) (β + a + 1) D γ (a4_pos ha) (by linarith) hD hγ hγ4 nn
  obtain ⟨n₄, h₄⟩ := fill (a4 a) (β + a + 1) D (a4_pos ha) (by linarith) hD nn
  refine ⟨max (max n₁ n₂) (max (max n₃ n₄) 1), fun n hn V σ' _ _ _ _ Cₑ M G I J sd i₀ j₀ pt μ L _ cell copies vt mt l e z₀ h b p fd k H N => ?_⟩
  have n1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have g1 := H.geo.big
  have g2 := H.geo.e12
  have K2 : 2 ≤ L.K := by omega
  obtain ⟨W, w1, w2⟩ := h₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) V σ' Cₑ M G I J sd i₀ j₀ pt μ L cell copies vt mt l e z₀ H
  obtain ⟨fre, f1, f2, f3, f4, f5⟩ := h₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) V σ' Cₑ M G I J sd i₀ j₀ pt μ L cell copies vt mt l e z₀ W k H w1 N.k1 N.k2
  obtain ⟨f, hf⟩ := H.skip_matching ha N.e1 N.e2 n1
  -- the private sectors
  choose Yp y1 y2 y3 y4 using fun x : Fin L.K × Word T => h₃ n ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))) V G (Des cell mt)
    (Ex cell vt x) (Ex cell vt (nx x)) (2 / m0 n κ) (W (dem 0 x)) p (w1 (dem 0 x)) N.pn N.pg
  have hfill := fun X X' => h₄ n ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))) V G (Des cell mt) X X' (2 / m0 n κ)
  -- the tails of the skips
  let X : Fin L.K × Word T := (⟨T + 1, by omega⟩, z₀)
  have hX : X ∉ L.Sh := fun h => by have h1 : T + 2 ≤ T + 1 := ((H.geo.sh _).1 h).1.1; omega
  have cX : #(lvl cell X) = 30 * L.u := by have := lvl_card H.placed.placed X; rwa [if_neg hX, add_zero] at this
  obtain ⟨P₀, p1, p2⟩ := exists_subset_card_eq (s := lvl cell X) (n := (h + b) * L.t) (by rw [cX]; exact N.skips)
  obtain ⟨P₁, q1, q2⟩ := exists_subset_card_eq (s := P₀) (n := h * L.t) (by rw [p2]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  set P₂ := P₀ \ P₁ with hP₂
  have q3 : #P₂ = b * L.t := by rw [hP₂, card_sdiff_of_subset q1, p2, q2, add_mul]; omega
  have inX : ∀ v ∈ P₀, ((cell v).1 : ℕ) = T + 1 ∧ (cell v).2.1 = z₀ := fun v hv => by
    have := mem_lvl.1 (p1 hv)
    exact ⟨congrArg (fun x : Fin L.K × Word T => (x.1 : ℕ)) this, congrArg Prod.snd this⟩
  have in1 : ∀ v ∈ P₁, ((cell v).1 : ℕ) = T + 1 ∧ (cell v).2.1 = z₀ := fun v hv => inX v (q1 hv)
  have in2 : ∀ v ∈ P₂, ((cell v).1 : ℕ) = T + 1 ∧ (cell v).2.1 = z₀ := fun v hv => inX v (mem_sdiff.1 hv).1
  have wdh : ∀ s : ℕ, T ≤ s → s < 2 * T + 20 → wd L h fd s = h := fun s h1 h2 => (wd_at H.geo s).2.1 h1 fun h => by have := h.ge H.geo; omega
  -- the deterministic passages and the backward ones
  obtain ⟨det, d1, d2, d3, d4⟩ := H.passages w1 hfill 0 (wd L h fd) h N.low N.up (wdh _ (by omega) (by omega)) (wdh _ (by omega) (by omega)) N.t (fun x v w => ∃ c, Yp x c v w ≠ 0)
    (fun x v w ⟨c, hc⟩ => y1 x c v w hc) (fun x f => (y4 x f).trans (mul_le_mul_of_nonneg_right (N.priv _ x.1.2) (En_nonneg (fun _ _ => (w1 (dem 0 x)).nonneg _ _) f))) hf in1 q2
  obtain ⟨g, b1, -, b3, b4⟩ := H.passages w1 hfill 2 (fun _ => b) b (fun _ _ => N.blow) (fun _ _ => N.bup) rfl rfl N.t (fun _ _ _ => False) (fun _ _ _ h => h.elim)
    (fun x f => by
      have : En (ones fun (v : {v // v ∈ Ex cell vt x}) (w : {w // w ∈ Ex cell vt (nx x)}) => False) f = 0 := by unfold En ones; simp
      rw [this]; exact mul_nonneg (by positivity) (En_nonneg (fun _ _ => (w1 (dem 2 x)).nonneg _ _) f)) hf in2 q3
  let lev : V ⊕ Vir vt → Fin L.K × Word T := Sum.elim (lv cell) fun z => z.1.1
  let val : V ⊕ Vir vt → V := Sum.elim id fun z => z.1.2
  let S : Sk V (Vir vt) p :=
    { det := det
      fre := fre
      des := fun x y => ∃ j c, InW cell j x ∧ mt c x = y
      bck := fun x y => g y x ∨ (y ∈ P₂ ∧ f y = x)
      P := P₁
      f := f
      Y := fun c u v => if nx (lev u) = lev v then Yp (lev u) c (val u) (val v) else 0 }
  -- the stages of the ends of the arcs
  let Fw : V → V → Prop := fun x y => (cell y).1 = (cell x).1 + 1
  let Sp : V → V → Prop := fun x y => ((cell x).1 : ℕ) = T + 1 ∧ ((cell y).1 : ℕ) = T + 2 + e
  have fwv : ∀ {x y}, Fw x y → ((cell y).1 : ℕ) = if ((cell x).1 : ℕ) + 1 = L.K then 0 else ((cell x).1 : ℕ) + 1 := fun h => (congrArg Fin.val h).trans (val_next K2 _)
  have ff : ∀ {x y}, Fw x y → ¬ Fw y x := fun h h' => by
    have h1 := fwv h; have h2 := fwv h'
    split_ifs at h1 h2 <;> omega
  have fs : ∀ {x y}, Fw x y → ¬ Sp x y := fun h h' => by
    have h1 := fwv h; have h2 := h'.1; have h3 := h'.2
    split_ifs at h1 <;> omega
  have fs' : ∀ {x y}, Fw x y → ¬ Sp y x := fun h h' => by
    have h1 := fwv h; have h2 := h'.1; have h3 := h'.2
    split_ifs at h1 <;> omega
  have ss : ∀ {x y}, Sp x y → ¬ Sp y x := fun h h' => by have h1 := h.1; have h2 := h'.2; omega
  have det_fw : ∀ {x y}, det x y → Fw x y := fun h => congrArg Prod.fst (d1 _ _ h).2
  have g_fw : ∀ {x y}, g x y → Fw x y := fun h => congrArg Prod.fst (b1 _ _ h).2
  have fre_fw : ∀ {x y}, fre x y → Fw x y := fun {x y} h => by
    obtain ⟨j, h1, h2, -⟩ := f2 _ _ h
    have := j.2
    exact Fin.ext (by rw [val_next' K2 (by omega), h1, h2])
  have des_fw : ∀ {x y}, S.des x y → Fw x y := fun {x y} ⟨j, c, h1, h2⟩ => by
    have h3 : sg' cell (mt c x) = sg' cell x + 1 := H.net.stage j x h1 c
    have := (show IsWin L (cell x).1 from ⟨j, h1⟩).ge H.geo
    rw [h2] at h3
    exact Fin.ext (by rw [val_next' K2 (by omega)]; exact h3)
  have des_Des : ∀ {x y}, S.des x y → Des cell mt x y := fun ⟨j, c, h1, h2⟩ => ⟨j, c, .inl ⟨h1, h2⟩⟩
  have skp_sp : ∀ {x y}, S.skp x y → Sp x y := fun {x y} ⟨h1, h2⟩ => ⟨(in1 x h1).1, by rw [← h2]; exact (hf x (in1 x h1).1 (in1 x h1).2).1.2.1⟩
  have sk2_sp : ∀ {x y}, x ∈ P₂ ∧ f x = y → Sp x y := fun {x y} ⟨h1, h2⟩ => ⟨(in2 x h1).1, by rw [← h2]; exact (hf x (in2 x h1).1 (in2 x h1).2).1.2.1⟩
  have fwd_dir : ∀ {x y}, S.fwd x y → Fw x y ∨ Sp x y := by
    rintro x y ((h | h) | h | h)
    exacts [.inl (det_fw h), .inr (skp_sp h), .inl (fre_fw h), .inl (des_fw h)]
  have bck_dir : ∀ {x y}, S.bck x y → Fw y x ∨ Sp y x := by
    rintro x y (h | h)
    exacts [.inl (g_fw h), .inr (sk2_sp h)]
  have clash : ∀ {x y}, (Fw x y ∨ Sp x y) → ¬ (Fw y x ∨ Sp y x) := by
    rintro x y (h | h) (h' | h')
    exacts [ff h h', fs' h h', fs' h' h, ss h h']
  -- an arc of `D` is not an arc of the backward graph in the other direction
  have opp : ∀ {x y}, S.fwd x y → ¬ S.bck y x := by
    intro x y h1 h2
    have kind : ∀ {k : Dem L}, W k x y ≠ 0 → k.2.2.2 ≠ 2 → g x y → False := fun {k} h3 h4 h5 => by
      have := (w2 _ _ _ _ _ _ h3 (b1 _ _ h5).1 rfl).1
      rw [this] at h4; exact h4 rfl
    rcases h2 with h2 | h2
    · rcases h1 with (h | h) | h | h
      · exact kind (d1 _ _ h).1 (show (0 : Fin 3) ≠ 2 by decide) h2
      · exact fs (g_fw h2) (skp_sp h)
      · obtain ⟨s, z, z', h3⟩ := f1 _ _ h
        exact kind h3 (show (1 : Fin 3) ≠ 2 by decide) h2
      · exact (w1 _).des _ _ (b1 _ _ h2).1 (des_Des h)
    · rcases h1 with (h | h) | h | h
      · exact fs (det_fw h) (sk2_sp h2)
      · exact (mem_sdiff.1 h2.1).2 h.1
      · exact fs (fre_fw h) (sk2_sp h2)
      · exact fs (des_fw h) (sk2_sp h2)
  have adj : ∀ x y, S.all x y → G.Adj x y := by
    rintro x y (((h | h) | h | h) | h | h)
    · exact (w1 _).adj _ _ (d1 _ _ h).1
    · rw [← h.2]; exact (hf x (in1 x h.1).1 (in1 x h.1).2).1.1
    · obtain ⟨s, z, z', h3⟩ := f1 _ _ h; exact (w1 _).adj _ _ h3
    · obtain ⟨j, c, h1, rfl⟩ := h; exact H.net.adj j x h1 c
    · exact ((w1 _).adj _ _ (b1 _ _ h).1).symm
    · rw [← h.2]; exact (hf y (in2 y h.1).1 (in2 y h.1).2).1.1.symm
  have cardSh : #L.Sh ≤ 2 := by
    have : #L.Sh ≤ #(univ : Finset (Fin 2)) := by
      refine card_le_card_of_injOn (fun x => (⟨((x.1 : ℕ) - (T + 2)) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)) (fun _ _ => mem_univ _) fun x hx y hy hxy => ?_
      obtain ⟨h1, h2⟩ := (H.geo.sh x).1 hx
      obtain ⟨h3, h4⟩ := (H.geo.sh y).1 hy
      have h5 := congrArg Fin.val hxy
      simp only at h5
      exact Prod.ext (Fin.ext (by omega)) (h2.trans h4.symm)
    simpa using this
  refine ⟨?_, S, fun x y h => bck_dir h, ?_⟩
  · -- the number of virtual places
    have h1 : Fintype.card (Vir vt) = ∑ x, #(vt x) := by
      rw [Fintype.card_subtype, card_eq_sum_card_fiberwise (f := fun z => z.1) (t := univ) fun _ _ => mem_univ _]
      refine sum_congr rfl fun x _ => ?_
      refine (card_bij (fun v _ => (x, v)) (fun v hv => by simp [hv]) (fun _ _ _ _ h => (Prod.mk.inj h).2) fun z hz => ?_).symm
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z.2, by rw [← hz.2]; exact hz.1, Prod.ext hz.2.symm rfl⟩
    rw [h1, sum_congr rfl fun x _ => H.vt_card x, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (le_trans (card_le_card fun x hx => (mem_filter.1 hx).2) cardSh)
  -- the levels with their virtual places
  have levE : ∀ x, ∃ er : {w // lev w = x} ≃ {v // v ∈ Ex cell vt x}, ∀ w, (er w : V) = val w := by
    intro x
    have mem : ∀ w : {w // lev w = x}, val w ∈ Ex cell vt x := by
      rintro ⟨w | z, hw⟩
      · exact (H.real_iff.2 hw).1
      · have hz := z.2
        have hw : z.1.1 = x := hw
        rw [hw] at hz; exact mem_union_right _ hz
    refine ⟨Equiv.ofBijective (fun w => ⟨val w, mem w⟩) ⟨?_, ?_⟩, fun _ => rfl⟩
    · rintro ⟨w | z, hw⟩ ⟨w' | z', hw'⟩ hh
      · have : w = w' := congrArg Subtype.val hh
        subst this; rfl
      · exfalso
        have hz := z'.2
        have h1 : w = z'.1.2 := congrArg Subtype.val hh
        have hw : lv cell w = x := hw
        have hw' : z'.1.1 = x := hw'
        exact H.vt_not hz (by rw [← h1, hw, hw'])
      · exfalso
        have hz := z.2
        have h1 : z.1.2 = w' := congrArg Subtype.val hh
        have hw : z.1.1 = x := hw
        have hw' : lv cell w' = x := hw'
        exact H.vt_not hz (by rw [h1, hw', hw])
      · have h1 : z.1.2 = z'.1.2 := congrArg Subtype.val hh
        have hw : z.1.1 = x := hw
        have hw' : z'.1.1 = x := hw'
        have : z = z' := Subtype.ext (Prod.ext (hw.trans hw'.symm) h1)
        subst this; rfl
    · rintro ⟨v, hv⟩
      by_cases c : v ∈ vt x
      · exact ⟨⟨.inr ⟨(x, v), c⟩, rfl⟩, rfl⟩
      · exact ⟨⟨.inl v, H.real_iff.1 ⟨hv, c⟩⟩, rfl⟩
  refine
    { geo := H.geo
      size := fun x => ?_
      adj := adj
      anti := fun x y h1 h2 => ?_
      fwd_bck := fun x y h1 h2 => clash (fwd_dir h1) (bck_dir h2)
      det_des := fun x y h1 h2 => (w1 _).des _ _ (d1 _ _ h1).1 (des_Des h2)
      det_fre := fun x y h1 h2 => ?_
      des_iff := fun x y => Iff.rfl
      det_lv := fun x y h1 => (d1 _ _ h1).2
      ds_out := fun x => ?_
      ds_in := fun y s hy => ?_
      fre_lv := f2
      fre_out := fun x j hx => by rw [N.fd]; exact f3 x j hx
      fre_in := fun y j hy => by rw [N.fd]; exact f4 y j hy
      fre_sec := fun j s => by rw [N.fd]; exact f5 j s
      bck_out := fun x => ?_
      bck_in := fun y => ?_
      bck_many := fun x => ?_
      P_card := q2
      P_lv := in1
      f_lv := fun x hx => (hf x (in1 x hx).1 (in1 x hx).2).1.2
      f_inj := fun x hx y hy hxy => (hf x (in1 x hx).1 (in1 x hx).2).2 y (in1 y hy).1 (in1 y hy).2 hxy
      priv_det := fun c x y hh => ?_
      priv_dis := fun c c' x y h1 h2 => ?_
      priv_lv := fun c x y hh => ?_
      priv_size := fun x => ?_
      priv_sec := fun c x => ?_
      side := fun hK => ?_ }
  · have := lvl_card H.placed.placed x
    exact this
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact clash (fwd_dir h1) (fwd_dir h2)
    · exact opp h1 h2
    · exact opp h2 h1
    · exact clash (bck_dir h1) (bck_dir h2)
  · obtain ⟨s, z, z', h3⟩ := f1 _ _ h2
    have := (w2 _ _ _ _ _ _ (d1 _ _ h1).1 h3 rfl).1
    exact absurd (congrArg (fun k : Dem L => k.2.2.2) this) (by change (0 : Fin 3) ≠ 1; decide)
  · -- the out-degrees of the deterministic part and of the skips
    rw [← d3 x]
    have e1 : {y | S.ds x y} = {y | det x y} ∪ {y | S.skp x y} := rfl
    have e2 : {y | S.skp x y} = if x ∈ P₁ then {f x} else ∅ := by
      split_ifs with c
      · ext y; exact ⟨fun h => h.2.symm, fun h => ⟨c, (show y = f x from h).symm⟩⟩
      · exact Set.eq_empty_iff_forall_notMem.2 fun y hy => c hy.1
    rw [e1, Set.ncard_union_eq (Set.disjoint_left.2 fun y h1 h2 => fs (det_fw h1) (skp_sp h2)) (Set.toFinite _) (Set.toFinite _), e2]
    split_ifs <;> simp
  · rw [← d4 y s hy]
    have e1 : {x | S.ds x y} = {x | det x y} ∪ {x | S.skp x y} := rfl
    have e2 : {x | S.skp x y}.ncard = if y ∈ P₁.image f then 1 else 0 := by
      split_ifs with c
      · obtain ⟨x, hx, hxy⟩ := mem_image.1 c
        rw [Set.ncard_eq_one]
        refine ⟨x, ?_⟩
        ext x'
        constructor
        · rintro ⟨h1, h2⟩; exact (hf x' (in1 x' h1).1 (in1 x' h1).2).2 x (in1 x hx).1 (in1 x hx).2 (h2.trans hxy.symm)
        · rintro rfl; exact ⟨hx, hxy⟩
      · rw [Set.ncard_eq_zero]; exact Set.eq_empty_iff_forall_notMem.2 fun x hx => c (mem_image.2 ⟨x, hx.1, hx.2⟩)
    rw [e1, Set.ncard_union_eq (Set.disjoint_left.2 fun x h1 h2 => fs (det_fw h1) (skp_sp h2)) (Set.toFinite _) (Set.toFinite _), e2]
  · -- the degrees of the backward graph
    rw [← b4 x ((cell x).1 - 1) (by rw [sub_add_cancel])]
    have e1 : {y | S.bck x y} = {y | g y x} ∪ {y | y ∈ P₂ ∧ f y = x} := rfl
    have e2 : {y | y ∈ P₂ ∧ f y = x}.ncard = if x ∈ P₂.image f then 1 else 0 := by
      split_ifs with c
      · obtain ⟨y, hy, hxy⟩ := mem_image.1 c
        rw [Set.ncard_eq_one]
        refine ⟨y, ?_⟩
        ext y'
        constructor
        · rintro ⟨h1, h2⟩; exact (hf y' (in2 y' h1).1 (in2 y' h1).2).2 y (in2 y hy).1 (in2 y hy).2 (h2.trans hxy.symm)
        · rintro rfl; exact ⟨hy, hxy⟩
      · rw [Set.ncard_eq_zero]; exact Set.eq_empty_iff_forall_notMem.2 fun y hy => c (mem_image.2 ⟨y, hy.1, hy.2⟩)
    rw [e1, Set.ncard_union_eq (Set.disjoint_left.2 fun y h1 h2 => fs (g_fw h1) (sk2_sp h2)) (Set.toFinite _) (Set.toFinite _), e2]
  · rw [← b3 y]
    have e1 : {x | S.bck x y} = {x | g y x} ∪ {x | y ∈ P₂ ∧ f y = x} := rfl
    have e2 : {x | y ∈ P₂ ∧ f y = x} = if y ∈ P₂ then {f y} else ∅ := by
      split_ifs with c
      · ext x; exact ⟨fun h => h.2.symm, fun h => ⟨c, (show x = f y from h).symm⟩⟩
      · exact Set.eq_empty_iff_forall_notMem.2 fun x hx => c hx.1
    rw [e1, Set.ncard_union_eq (Set.disjoint_left.2 fun x h1 h2 => fs (g_fw h1) (sk2_sp h2)) (Set.toFinite _) (Set.toFinite _), e2]
    split_ifs <;> simp
  · -- many backward arcs
    have h1 : {z : V × V | S.bck z.1 z.2 ∧ lv cell z.1 = nx x ∧ lv cell z.2 = x} ⊇ (fun z : V × V => (z.2, z.1)) '' ((univ.filter fun z : V × V => lv cell z.1 = x ∧ g z.1 z.2 : Finset (V × V)) : Set (V × V)) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_filter.1 hz).2
      exact ⟨.inl h2, by rw [← h1]; exact (b1 _ _ h2).2, h1⟩
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ (fun z z' h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1), Set.ncard_coe_finset,
      card_eq_sum_card_fiberwise (f := fun z : V × V => z.1) (t := lvl cell x) (fun z hz => mem_lvl.2 (mem_filter.1 hz).2.1)] at h2
    have h3 : ∀ v ∈ lvl cell x, #((univ.filter fun z : V × V => lv cell z.1 = x ∧ g z.1 z.2).filter fun z => z.1 = v) + (if v ∈ P₂ then 1 else 0) = b := by
      intro v hv
      rw [← b3 v]
      congr 1
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun z _ => z.2) (fun z hz => ?_) (fun z z' hz hz' h => ?_) fun w hw => ⟨(v, w), ?_, rfl⟩
      · have hz := mem_filter.1 hz
        have := (mem_filter.1 hz.1).2.2
        rw [hz.2] at this; exact this
      · exact Prod.ext ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm) h
      · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, mem_lvl.1 hv, hw⟩, rfl⟩
    have h4 := sum_congr rfl h3
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one] at h4
    have h5 := lvl_card H.placed.placed x
    have h6 : #((lvl cell x).filter fun v => v ∈ P₂) ≤ if x ∈ L.Sh then 0 else b * L.t := by
      split_ifs with c
      · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro v hv hv2
        have h7 := mem_lvl.1 hv
        have h8 := (in2 v hv2).1
        have h9 := ((H.geo.sh x).1 c).1.1
        rw [← h7] at h9
        change T + 2 ≤ ((cell v).1 : ℕ) at h9
        omega
      · rw [← q3]; exact card_le_card fun v hv => (mem_filter.1 hv).2
    have h7 := L.t_le
    set SS := ∑ v ∈ lvl cell x, #((univ.filter fun z : V × V => lv cell z.1 = x ∧ g z.1 z.2).filter fun z => z.1 = v)
    set F₀ := #((lvl cell x).filter fun v => v ∈ P₂)
    have h8 : b * (30 * L.u) ≤ SS + b * L.t := by
      rw [← h5, mul_add]
      split_ifs at h6 ⊢ <;> nlinarith
    have h9 : 2 * (b * L.t) ≤ b * L.u := by nlinarith
    have h10 : b * L.u ≤ b * (30 * L.u) := Nat.mul_le_mul_left _ (by omega)
    omega
  · -- the private entries between real places
    have hh : (if nx (lv cell x) = lv cell y then Yp (lv cell x) c x y else 0) ≠ 0 := hh
    split_ifs at hh with h1
    · exact d2 x y ⟨c, hh⟩ h1.symm
    · exact absurd rfl hh
  · have h1 : (if nx (lv cell x) = lv cell y then Yp (lv cell x) c x y else 0) ≠ 0 := h1
    have h2 : (if nx (lv cell x) = lv cell y then Yp (lv cell x) c' x y else 0) ≠ 0 := h2
    split_ifs at h1 h2 with h3
    · exact y2 _ _ _ _ _ h1 h2
    · exact absurd rfl h1
  · by_contra c'
    exact hh (if_neg fun h => c' h.symm)
  · obtain ⟨er, -⟩ := levE x
    have := Fintype.card_congr er
    refine Eq.trans ?_ (this.trans ((Fintype.card_coe _).trans (ext_card H.placed.placed H.virt H.choice x)))
    exact Fintype.card_congr (Equiv.refl _)
  · obtain ⟨er, hr⟩ := levE x
    obtain ⟨ec, hc⟩ := levE (nx x)
    refine (congrArg _ ?_).mp (((y3 x c).reindex er ec).mono n1 le_rfl (show β + a + 1 + 1 ≤ β + a + 2 by linarith) le_rfl le_rfl)
    funext u v
    change Yp x c (er u) (ec v) = if nx (lev u) = lev v then Yp (lev u) c (val u) (val v) else 0
    rw [hr, hc, u.2, v.2, if_pos rfl]
  · -- the two parts
    have hp := (H.parts.resolve_left fun h => h.1 hK).2.1
    have sdI : ∀ v : V, pt v = i₀ ↔ ((cell v).1 : ℕ) % 2 = 0 := fun v => by
      have h1 : sd (cell v).1 = pt v := H.placed.placed.side v
      rw [← h1, H.alt, ← Nat.even_iff]
      by_cases c : Even ((cell v).1 : ℕ)
      · simp [c]
      · simp [c, hp.symm]
    have sdJ : ∀ v : V, pt v = j₀ ↔ ((cell v).1 : ℕ) % 2 = 1 := fun v => by
      have h1 : sd (cell v).1 = pt v := H.placed.placed.side v
      rw [← h1, H.alt, ← Nat.odd_iff, ← Nat.not_even_iff_odd]
      by_cases c : Even ((cell v).1 : ℕ)
      · simp [c, hp]
      · simp [c]
    refine ⟨fun x y hxy hh => ?_, ?_⟩
    · rcases H.frame.cover x with h1 | h1
      · have h2 := (sdJ y).1 ((H.frame.mem_J y).1 (H.frame.adj x y hxy h1))
        have h3 := (sdI x).1 ((H.frame.mem_I x).1 h1)
        omega
      · have h2 := (sdI y).1 ((H.frame.mem_I y).1 (H.frame.adj' x y hxy h1))
        have h3 := (sdJ x).1 ((H.frame.mem_J x).1 h1)
        omega
    · rw [show (univ.filter fun x : V => ((cell x).1 : ℕ) % 2 = 0) = univ.filter fun x => pt x = i₀ from filter_congr fun x _ => (sdI x).symm,
        show (univ.filter fun x : V => ((cell x).1 : ℕ) % 2 = 1) = univ.filter fun x => pt x = j₀ from filter_congr fun x _ => (sdJ x).symm, H.frame.part, H.frame.part]

end

end Decomp.Reserve
