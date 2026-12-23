module

public import RuskeySavage.Crossing.Tests
public import RuskeySavage.Tools.Choice.Main
public import RuskeySavage.Paths.OneRegion

@[expose] public section

/-!
# The crossing proposition: the last draw (the choice theorem, one graph per region) and the final data
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage Ctx
open Combined.Proofs

variable {n : ℕ} {a B : ℝ} {M F P : Finset (Sym2 (V n))} {Z : Sym2 (V n) → ℝ} {s : Fin n}

/-- A gap on all positions gives a gap on the positions that carry the weight. -/
lemma hasGap_subtype {α : Type*} [Fintype α] [DecidableEq α] {Q : α → Prop} [DecidablePred Q]
    {X : Sym2 α → ℝ} (hX : ∀ u v, X s(u, v) ≠ 0 → Q u) {c : ℝ} (hg : HasGap X c) :
    HasGap (fun e : Sym2 {v // Q v} => X (e.map Subtype.val)) c := by
  intro g
  obtain ⟨a, ha⟩ := hg fun v => if h : Q v then g ⟨v, h⟩ else 0
  refine ⟨a, ?_⟩
  set g' : α → ℝ := fun v => if h : Q v then g ⟨v, h⟩ else 0 with hg'
  have hgv : ∀ p : {v // Q v}, g' p.1 = g p := fun p => by rw [hg']; simp only [dif_pos p.2]
  have h0 : ∀ u v, ¬ Q u → X s(u, v) = 0 := fun u v hu => by
    by_contra hne; exact hu (hX u v hne)
  have h0' : ∀ u v, ¬ Q v → X s(u, v) = 0 := fun u v hv => by
    rw [Sym2.eq_swap]; exact h0 v u hv
  have hd : ∀ p : {v // Q v}, wdeg (fun e : Sym2 {v // Q v} => X (e.map Subtype.val)) p = wdeg X p.1 :=
    fun p => Pl.sum_subtype_of_zero (f := fun v => X s(p.1, v)) fun v hv => h0' _ v hv
  have h1 : ∑ p : {v // Q v}, wdeg (fun e : Sym2 {v // Q v} => X (e.map Subtype.val)) p *
      (g p - a) ^ 2 = ∑ v, wdeg X v * (g' v - a) ^ 2 := by
    simp only [hd, ← hgv]
    exact Pl.sum_subtype_of_zero (f := fun v => wdeg X v * (g' v - a) ^ 2) fun v hv => by
      rw [show wdeg X v = 0 from sum_eq_zero fun u _ => h0 v u hv, zero_mul]
  have h2 : energy (fun e : Sym2 {v // Q v} => X (e.map Subtype.val)) g = energy X g' := by
    have h3 := two_mul_energy (fun e : Sym2 {v // Q v} => X (e.map Subtype.val)) g
    have h4 := two_mul_energy X g'
    have h5 : ∑ p : {v // Q v}, ∑ q : {v // Q v}, X s(p.1, q.1) * (g' p.1 - g' q.1) ^ 2 =
        ∑ u, ∑ v, X s(u, v) * (g' u - g' v) ^ 2 := by
      rw [← Pl.sum_subtype_of_zero (P := Q) (f := fun u => ∑ v, X s(u, v) * (g' u - g' v) ^ 2)
        fun u hu => sum_eq_zero fun v _ => by rw [h0 u v hu, zero_mul]]
      exact sum_congr rfl fun p _ =>
        Pl.sum_subtype_of_zero (f := fun v => X s(p.1, v) * (g' p.1 - g' v) ^ 2) fun v hv => by
          rw [h0' _ v hv, zero_mul]
    have h6 : ∑ p : {v // Q v}, ∑ q : {v // Q v},
        (fun e : Sym2 {v // Q v} => X (e.map Subtype.val)) s(p, q) * (g p - g q) ^ 2 =
        ∑ p : {v // Q v}, ∑ q : {v // Q v}, X s(p.1, q.1) * (g' p.1 - g' q.1) ^ 2 :=
      sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [hgv, hgv]; rfl
    rw [h6, h5, h4] at h3
    linarith
  rw [h1, h2]; exact ha

/-- A weight of degrees `2 - deg_Q`, spread evenly over the places, has degree one at every place. -/
lemma splitW_one {Q R : Finset (Sym2 (V n))} {Y : Sym2 (V n) → ℝ} (hY : IsWeight R Y)
    (hQ : ∀ v, deg Q v ≤ 2) (hdeg : ∀ v, wdeg Y v = 2 - (deg Q v : ℝ)) {p : Place n}
    (hp : Active Q p) : wdeg (splitW Q Y) p = 1 := by
  have h1 : 1 ≤ wdeg Y p.1 := by
    rw [hdeg]
    have : (deg Q p.1 : ℝ) ≤ 1 := by exact_mod_cast hp.deg_le_one
    linarith
  unfold wdeg
  rw [Fintype.sum_prod_type]
  have : ∀ v : V n, ∑ c : Bool, splitW Q Y s(p, (v, c)) = Y s(p.1, v) / wdeg Y p.1 := by
    intro v
    have e1 : ∑ c : Bool, splitW Q Y s(p, (v, c)) =
        ((univ.filter fun c : Bool => Active Q (v, c)).card : ℝ) *
          (Y s(p.1, v) / (wdeg Y p.1 * wdeg Y v)) := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun c _ => ?_
      rw [splitW_mk]
      simp [hp]
    have e2 : ((univ.filter fun c : Bool => Active Q (v, c)).card : ℝ) = wdeg Y v := by
      have := hQ v
      rw [card_active this, hdeg v, Nat.cast_sub this]; norm_num
    rw [e1, e2]
    by_cases hz' : wdeg Y v = 0
    · have : Y s(p.1, v) = 0 := le_antisymm
        ((by rw [Sym2.eq_swap]; exact (hY.le_wdeg v p.1).trans hz'.le)) (hY.nonneg _)
      rw [this, hz']; simp
    · field_simp
  rw [sum_congr rfl fun v _ => this v, ← sum_div]
  exact div_self (by change wdeg Y p.1 ≠ 0; linarith)

namespace Ctx

variable (c : Ctx a B M F P Z s)

include c

/-- Chords of a smaller admissible set are chords of the larger one. -/
lemma chord_mono {S T : Finset (V n)} (hS : Ctx.Adm P Z s S) (hT : Ctx.Adm P Z s T) (hTS : T ⊆ S)
    {x y : V n} (hc : Chord s P Z T x y) : Chord s P Z S x y := by
  obtain ⟨u, hu, hxu, -⟩ := c.chord_owner hT hc
  have hsame : ∀ w, deg (QS s P T) w ≤ 1 → Att P s w u → deg (QS s P S) w ≤ 1 := by
    intro w hw hwu
    rw [c.deg_QS hT] at hw
    rw [c.deg_QS hS]
    by_cases hwS : w ∈ S
    · have h1 := hS.free w hwS u (hTS hu) w (Or.inl (Reachable.refl _)) hwu
      have h2 : w ∈ T := by
        rcases base_eq h1.symm with rfl | rfl
        · exact hu
        · exact (hT.sym u).2 hu
      rw [if_pos h2] at hw
      rwa [if_pos hwS]
    · rw [if_neg hwS]
      split_ifs at hw <;> omega
  have hyu := c.chord_att hT hc hu hxu
  exact ⟨hc.ne, hsame x hc.left hxu, hsame y hc.right hyu,
    Combined.Proofs.Pl.reach_mono (union_subset_union subset_rfl (image_subset_image hTS)) hc.reach,
    hc.weight⟩

end Ctx

/-- A weight on the positions that satisfy `Q`, extended by zero. -/
noncomputable def liftW {n : ℕ} {Q : V n → Prop} [DecidablePred Q] (W : Sym2 {x // Q x} → ℝ) :
    Sym2 (V n) → ℝ :=
  Sym2.lift ⟨fun x y => if h : Q x ∧ Q y then W s(⟨x, h.1⟩, ⟨y, h.2⟩) else 0, fun x y => by
    dsimp only
    by_cases h : Q x ∧ Q y
    · rw [dif_pos h, dif_pos h.symm, Sym2.eq_swap]
    · rw [dif_neg h, dif_neg fun h' => h h'.symm]⟩

lemma liftW_mk {Q : V n → Prop} [DecidablePred Q] (W : Sym2 {x // Q x} → ℝ) (u v : {x // Q x}) :
    liftW W s(u.1, v.1) = W s(u, v) := by
  unfold liftW
  rw [Sym2.lift_mk]
  exact dif_pos ⟨u.2, v.2⟩

lemma liftW_ne {Q : V n → Prop} [DecidablePred Q] {W : Sym2 {x // Q x} → ℝ} {x y : V n}
    (h : liftW W s(x, y) ≠ 0) : ∃ u v : {x // Q x}, u.1 = x ∧ v.1 = y ∧ W s(u, v) ≠ 0 := by
  unfold liftW at h
  rw [Sym2.lift_mk] at h
  change (dite _ _ _) ≠ 0 at h
  split_ifs at h with h'
  · exact ⟨⟨x, h'.1⟩, ⟨y, h'.2⟩, rfl, rfl, h⟩
  · exact absurd rfl h

lemma liftW_nonneg {Q : V n → Prop} [DecidablePred Q] {W : Sym2 {x // Q x} → ℝ} (h : ∀ e, 0 ≤ W e)
    (e : Sym2 (V n)) : 0 ≤ liftW W e := by
  induction e using Sym2.ind with
  | h x y =>
    unfold liftW
    rw [Sym2.lift_mk]
    change 0 ≤ dite _ _ _
    split_ifs
    · exact h _
    · exact le_rfl

lemma wdeg_liftW {Q : V n → Prop} [DecidablePred Q] (W : Sym2 {x // Q x} → ℝ) (u : {x // Q x}) :
    wdeg (liftW W) u.1 = wdeg W u := by
  unfold wdeg
  rw [← Pl.sum_subtype_of_zero (P := Q) (f := fun v => liftW W s(u.1, v)) fun v hv => by
    by_contra h'
    obtain ⟨-, w, -, hw, -⟩ := liftW_ne h'
    exact hv (hw ▸ w.2)]
  exact sum_congr rfl fun v _ => liftW_mk W u v

lemma wdeg_liftW_out {Q : V n → Prop} [DecidablePred Q] (W : Sym2 {x // Q x} → ℝ) {x : V n}
    (hx : ¬ Q x) : wdeg (liftW W) x = 0 :=
  sum_eq_zero fun v _ => by
    by_contra h'
    obtain ⟨u, -, hu, -, -⟩ := liftW_ne h'
    exact hx (hu ▸ u.2)

/-- The thresholds of the last draw. -/
structure FNum (a B cm C₀ e ech Bo Kc θ : ℝ) (n L : ℕ) : Prop where
  tnum : TNum cm 12 n
  L24 : 24 ≤ L
  Ln : L ≤ n
  Llog : (L : ℝ) ≤ Real.log n + 1
  big : 24 ≤ cm * (n : ℝ) ^ (7 / 10 : ℝ)
  C₀0 : 0 ≤ C₀
  C₀n : (n : ℝ) ^ (-C₀) ≤ cm / 2 * (n : ℝ) ^ (-(1 / 5) : ℝ)
  floor : (n : ℝ) ^ (-C₀) ≤ θ * (n : ℝ) ^ (-B) / 64
  quot : 2 * (n : ℝ) ^ (-e) ≤ (n : ℝ) ^ (-ech)
  rel : Kc * (n : ℝ) ^ (-(ech / 4)) ≤ 1 / 2
  maxw : 48 * (n : ℝ) ^ (-e) ≤ (n : ℝ) ^ (-(a / 2))
  minw : 4 * (n : ℝ) ^ (-(B + 1)) ≤ θ * (n : ℝ) ^ (-B) / 128
  gap : (n : ℝ) ^ (-Bo) ≤ (n : ℝ) ^ (-(2 * C₀ + 7)) / 4

set_option maxHeartbeats 1000000 in
theorem final_draw (c : Ctx a B M F P Z s) {cm C₀ e ech Bo Kc θ : ℝ} {L n₁ : ℕ}
    {Kp : Finset (V n × Fin n)} {m : V n → ℕ} {Y : Sym2 (V n) → ℝ}
    (hchoice : ∀ n ≥ n₁, ∀ (α G : Type) (_ : Fintype α) (_ : DecidableEq α)
      (_ : Fintype G) (_ : DecidableEq G) (S : ChoiceSys n α (G × Bool)) (τ : Type) (_ : Fintype τ)
      (bad : τ → S.Pr.Outcome → Prop) (cr : G → Prop) (m : G → ℝ),
      ChoiceData ech 1 12 S.pos S.E S.Y S.Pr S.ix S.el S.cc →
      (Fintype.card G : ℝ) ≤ (n : ℝ) ^ (12 : ℝ) →
      (∀ u v, s(u, v) ∈ S.E → (S.lab u).1 = (S.lab v).1) →
      (∀ v, ∃ x, ∀ u, s(v, u) ∈ S.E → S.lab u ≠ S.lab v → S.pos u = x) →
      (∀ ω γ, ∑ v ∈ univ.filter (fun v => (S.lab v).1 = γ), sgn (S.pos v) * S.D ω v = 0) →
      TestFamily 12 n S.Pr bad →
      (∀ γ, ¬ cr γ → (∀ u v, s(u, v) ∈ S.E → (S.lab u).1 = γ → S.lab u = S.lab v) ∧
        ∀ ω, S.bal γ ω = 0) →
      (∀ γ, cr γ → S.Crossed 12 γ (m γ)) →
      (∀ ω, (∀ t, ¬ bad t ω) → (∀ v, wdeg (S.Z ω) v ≤ 2 * S.D ω v) →
        (∀ l, HasGap (restrictTo (S.Z ω) (univ.filter fun v => S.lab v = l)) ((n : ℝ) ^ (-Bo))) ∧
        ∀ γ, cr γ → m γ * (n : ℝ) ^ (-(12 : ℝ)) ≤ crossMass (S.Z ω) S.lab γ) →
      ∃ (ω : S.Pr.Outcome) (W : Sym2 α → ℝ), (∀ t, ¬ bad t ω) ∧
        (∀ v, wdeg (S.Z ω) v ≤ 2 * S.D ω v) ∧ IsWeight S.E W ∧ (∀ v, wdeg W v = S.D ω v) ∧
        ∀ e, |W e - S.Z ω e| ≤ Kc * (n : ℝ) ^ (-(ech / 4)) * S.Z ω e)
    (hn : n₁ ≤ n) (hN : FNum a B cm C₀ e ech Bo Kc θ n L) (hθ : 0 ≤ θ)
    (hMk : Marks cm M (some s) (marked M F) Kp) (hL : Last s P Z (1 / (L : ℝ)) m Y e θ) :
    ∃ (D : Finset (Sym2 (V n))) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n)) (priv : V n → Bool)
      (A : V n → Finset (V n)), D ⊆ freeVert M (some s) ∧
      Wiring (a / 2) (B + 1) (cm / 4 * (n : ℝ) ^ (7 / 10 : ℝ))
        (cm / 4 * regSize (some s) * (n : ℝ) ^ (-(1 / 5) : ℝ)) M (some s) (P ∪ D) W Prot priv A ∧
      CouplesReady s Kp W Prot priv := by
  classical
  have hn40 := hN.tnum.n40
  have hcm := hN.tnum.cm0
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL24 := hN.L24
  have hL0 : 0 < L := by omega
  have hLR : (24 : ℝ) ≤ L := by exact_mod_cast hL24
  have hLne : (L : ℝ) ≠ 0 := by linarith
  set h : ℝ := 1 / (L : ℝ) with hh
  have h0 : 0 < h := by rw [hh]; positivity
  have h24 : h ≤ 1 / 24 := by rw [hh]; exact one_div_le_one_div_of_le (by norm_num) hLR
  have hhL : h * L = 1 := by rw [hh]; exact one_div_mul_cancel hLne
  set S' := univ.filter fun x => m x ≠ 0 with hS'
  have hS'mem : ∀ x, x ∈ S' ↔ m x ≠ 0 := fun x => by simp [hS']
  have hadm : Ctx.Adm P Z s S' := hL.adm
  set U := marked M F with hU
  have hY := hL.weight
  have hm2 : ∀ x, m x ≤ 2 := fun x => (hL.le x).trans one_le_two
  have hmb : ∀ x, m (base s x) = m x := fun x => sym_base hL.sym x
  -- the signed count is a multiple of `L`
  set N : ℤ := ∑ x ∈ region (some s) false, isgn x * (2 - (deg P x : ℤ)) with hNdef
  have hbet : ∑ x ∈ region (some s) false, sgn x * bet P x = N := by
    rw [hNdef]; push_cast
    exact sum_congr rfl fun x _ => by rw [sgn_isgn]; rfl
  have hYbal : ∀ j, ∑ x ∈ region (some s) j, sgn x * wdeg Y x = 0 := by
    intro j
    set X := restrictTo Y (region (some s) j) with hX
    have hXw : IsWeight (cubeHor (some s)) X := by
      refine ⟨fun d => ?_, fun d hd => ?_⟩
      · induction d using Sym2.ind with
        | h x y => rw [hX, restrictTo_mk]; split_ifs <;> [exact hY.nonneg _; exact le_rfl]
      · induction d using Sym2.ind with
        | h x y => rw [hX, restrictTo_mk, hY.off _ hd]; simp
    have h5 := signed_sum_wdeg hXw (σ := sgn) fun x y hxy => by
      unfold cubeHor at hxy
      exact sgn_adj (mem_filter.1 hxy).2.1
    have h6 : ∑ x ∈ region (some s) j, sgn x * wdeg X x = ∑ x, sgn x * wdeg X x := by
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      have : wdeg X x = 0 := sum_eq_zero fun u _ => by rw [hX, restrictTo_mk, if_neg fun h => hx h.1]
      rw [this, mul_zero]
    rw [← h6] at h5
    rw [← h5]
    refine sum_congr rfl fun x hx => ?_
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [hX, restrictTo_mk]
    split_ifs with h4
    · rfl
    by_contra hne
    have h7 := c.horiz (hL.supp _ hne)
    exact h4 ⟨hx, mem_reg.2 (h7.1 ▸ mem_reg.1 hx)⟩
  have hcount : scount s m = L * N := by
    have h1 := hYbal false
    have e1 : ∀ x, sgn x * wdeg Y x = sgn x * bet P x - sgn x * vw h m x := fun x => by
      rw [hL.deg]; ring
    rw [sum_congr rfl fun x _ => e1 x, sum_sub_distrib, hbet, sum_sgn_vw] at h1
    have h2 : (scount s m : ℝ) = L * N := by
      have h3 : (L : ℝ) * ((N : ℝ) - h * scount s m) = 0 := by rw [h1, mul_zero]
      rw [mul_sub, ← mul_assoc, mul_comm (L : ℝ) h, hhL, one_mul] at h3
      linarith
    exact_mod_cast h2
  have hones : ∑ x ∈ ones s m, isgn x = L * N := by
    rw [← hcount, scount_split hm2]
    have : (region (some s) false).filter (fun x => m x = 2) = ∅ :=
      filter_eq_empty_iff.2 fun x _ => by have := hL.le x; omega
    rw [this, sum_empty, mul_zero, zero_add]
  -- the design of the draw
  obtain ⟨g, idx, hg⟩ := final_design (L := L) (by omega) isgn (ones s m) (fun x _ => isgn_or x)
    (by rw [hones]; exact dvd_mul_right _ _)
  set d : Draw n L s :=
    { M := M, S := ones s m, g := g, idx := idx, hL := hL0, hM := c.hM,
      hS := fun x hx => (mem_ones.1 hx).1, hg := hg } with hd
  have hdS : ∀ x, base s x ∈ d.S ↔ m x = 1 := fun x => by
    change base s x ∈ ones s m ↔ _
    rw [mem_ones, hmb]
    exact ⟨fun h => h.2, fun h => ⟨base_at s x, h⟩⟩
  have hselm : ∀ ω x, d.sel ω x → m x = 1 := fun ω x h => (hdS x).1 h.1
  have hselfl : ∀ ω x, d.sel ω (fl s x) ↔ d.sel ω x := fun ω x => by
    unfold Draw.sel; rw [base_fl]
  have hixfl : ∀ x, d.ix (fl s x) = d.ix x := fun x => by unfold Draw.ix; rw [base_fl]
  have hchosen : ∀ ω, (L : ℤ) * ∑ x ∈ (ones s m).filter (fun x => d.val ω (g x) = idx x), isgn x =
      ∑ x ∈ ones s m, isgn x := by
    intro ω
    have hfib : ∀ t : V n → Fin L, ∑ x ∈ (ones s m).filter (fun x => t (g x) = idx x), isgn x =
        ∑ r, ∑ x ∈ (ones s m).filter (fun x => g x = r ∧ idx x = t r), isgn x := by
      intro t
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := g) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun r _ => sum_congr ?_ fun _ _ => rfl
      rw [filter_filter]
      refine filter_congr fun x _ => ?_
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← h1, h2]⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2], h1⟩
    have hconst : ∀ t : Fin L, ∑ x ∈ (ones s m).filter (fun x => idx x = t), isgn x =
        ∑ x ∈ (ones s m).filter (fun x => d.val ω (g x) = idx x), isgn x := by
      intro t
      rw [hfib (d.val ω), show (ones s m).filter (fun x => idx x = t) =
        (ones s m).filter (fun x => (fun _ => t) (g x) = idx x) from
          filter_congr fun x _ => eq_comm, hfib fun _ => t]
      exact sum_congr rfl fun r _ => hg.const r _ _
    have h1 : ∑ t : Fin L, ∑ x ∈ (ones s m).filter (fun x => idx x = t), isgn x =
        ∑ x ∈ ones s m, isgn x :=
      sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    rw [sum_congr rfl fun t _ => hconst t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have hselsum : ∀ ω, ∑ x ∈ region (some s) false, sgn x * (if d.sel ω x then (1 : ℝ) else 0) = N := by
    intro ω
    have h1 := hchosen ω
    rw [hones] at h1
    have h2 := mul_left_cancel₀ (show (L : ℤ) ≠ 0 by omega) h1
    have h3 : (region (some s) false).filter (fun x => d.sel ω x) =
        (ones s m).filter (fun x => d.val ω (g x) = idx x) := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hx, h4⟩
        have hb := base_self (mem_reg.1 hx)
        unfold Draw.sel at h4
        rw [hb] at h4
        exact ⟨h4.1, h4.2⟩
      · rintro ⟨hx, h4⟩
        have hx0 := (mem_ones.1 hx).1
        refine ⟨mem_reg.2 hx0, ?_⟩
        unfold Draw.sel
        rw [base_self hx0]
        exact ⟨hx, h4⟩
    rw [← h2]
    push_cast
    rw [← h3, sum_filter]
    exact sum_congr rfl fun x _ => by rw [sgn_isgn]; split_ifs <;> simp
  have hbalD : ∀ ω j, ∑ x ∈ region (some s) j, sgn x *
      (bet P x - if d.sel ω x then 1 else 0) = 0 := by
    intro ω j
    have e1 : ∀ x, sgn x * (bet P x - if d.sel ω x then 1 else 0) =
        sgn x * wdeg Y x + sgn x * (vw h m x - if d.sel ω x then 1 else 0) := fun x => by
      rw [hL.deg]; ring
    rw [sum_congr rfl fun x _ => e1 x, sum_add_distrib, hYbal j, zero_add]
    refine sum_sgn_sym s (f := fun x => vw h m x - if d.sel ω x then 1 else 0) (fun x => ?_) j ?_
    · simp only [vw, hL.sym]
      rw [if_congr (hselfl ω x) rfl rfl]
    · simp only [mul_sub, sum_sub_distrib]
      rw [sum_sgn_vw, hselsum, hcount]
      push_cast
      rw [← mul_assoc, hhL, one_mul, sub_self]
  -- the graph on the active positions
  set α := {x : V n // deg P x ≤ 1} with hα
  set Yα : Sym2 α → ℝ := fun e => Y (e.map Subtype.val) with hYα
  set Eα : Finset (Sym2 α) := univ.filter fun e => Yα e ≠ 0 with hEα
  have hact : ∀ u v, Y s(u, v) ≠ 0 → deg P u ≤ 1 := fun u v h' =>
    c.deg_of_Z (c.Z_of_hz (hL.supp _ h'))
  have hrdeg : ∀ u : α, wdeg Yα u = bet P u.1 - vw h m u.1 := fun u => by
    rw [← hL.deg]
    exact Pl.sum_subtype_of_zero (P := fun v => deg P v ≤ 1) (f := fun v => Y s(u.1, v)) fun v hv => by
      by_contra h'
      exact hv (hact v u.1 (by rwa [Sym2.eq_swap]))
  have hvw : ∀ x, 0 ≤ vw h m x ∧ vw h m x ≤ h := fun x => by
    have h1 : (m x : ℝ) ≤ 1 := by exact_mod_cast hL.le x
    have h2 := mul_le_mul_of_nonneg_left h1 h0.le
    exact ⟨mul_nonneg h0.le (Nat.cast_nonneg _), by unfold vw; linarith⟩
  have hr : ∀ u : α, 1 / 2 ≤ wdeg Yα u := fun u => by
    rw [hrdeg]
    have := one_le_bet u.2
    have := (hvw u.1).2
    linarith
  have hr0 : ∀ u : α, wdeg Yα u ≠ 0 := fun u => by have := hr u; intro h'; rw [h'] at this; norm_num at this
  set el : α → d.Pr.Outcome → ℝ := fun u ω =>
    (bet P u.1 - if d.sel ω u.1 then 1 else 0) / wdeg Yα u with hel
  have hD : ∀ (u : α) ω, wdeg Yα u * el u ω = bet P u.1 - if d.sel ω u.1 then 1 else 0 :=
    fun u ω => by simp only [hel]; exact mul_div_cancel₀ _ (hr0 u)
  have hbetN : ∀ u : α, bet P u.1 = 1 ∨ bet P u.1 = 2 := fun u => by
    have : deg P u.1 = 0 ∨ deg P u.1 = 1 := by have := u.2; omega
    unfold bet
    rcases this with h' | h' <;> rw [h'] <;> norm_num
  have hD012 : ∀ (u : α) ω, (bet P u.1 - if d.sel ω u.1 then (1 : ℝ) else 0) = 0 ∨
      1 ≤ (bet P u.1 - if d.sel ω u.1 then (1 : ℝ) else 0) := fun u ω => by
    rcases hbetN u with h' | h' <;> rw [h'] <;> split_ifs <;> norm_num
  have hD2 : ∀ (u : α) ω, 0 ≤ (bet P u.1 - if d.sel ω u.1 then (1 : ℝ) else 0) ∧
      (bet P u.1 - if d.sel ω u.1 then (1 : ℝ) else 0) ≤ 2 := fun u ω => by
    rcases hbetN u with h' | h' <;> rw [h'] <;> split_ifs <;> norm_num
  have hel0 : ∀ u ω, 0 ≤ el u ω := fun u ω =>
    div_nonneg (hD2 u ω).1 ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hr u))
  have hel4 : ∀ u ω, el u ω ≤ 4 := fun u ω => by
    simp only [hel]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hr u))]
    have := (hD2 u ω).2
    have := hr u
    linarith
  have heldep : ∀ u, d.Pr.DependsOn (el u) {d.ix u.1} := by
    intro u ω η he
    have h1 := d.sel_dep (ω := ω) (η := η) (z := u.1) (he _ rfl)
    simp only [hel]
    rw [if_congr h1 rfl rfl]
  have helmean : ∀ u : α, d.Pr.expect (el u) = 1 := by
    intro u
    have hsel : d.Pr.expect (fun ω => if d.sel ω u.1 then (1 : ℝ) else 0) = vw h m u.1 := by
      have h1 := hL.le u.1
      have h2 : m u.1 = 0 ∨ m u.1 = 1 := by omega
      rcases h2 with h2 | h2
      · have : ∀ ω, (if d.sel ω u.1 then (1 : ℝ) else 0) = 0 := fun ω =>
          if_neg fun h' => by have := hselm ω u.1 h'; omega
        rw [d.Pr.expect_congr this, d.Pr.expect_const]
        simp [vw, h2]
      · have : ∀ ω, (if d.sel ω u.1 then (1 : ℝ) else 0) =
            if d.val ω (d.g (base s u.1)) = d.idx (base s u.1) then 1 else 0 := fun ω =>
          if_congr ⟨fun h' => h'.2, fun h' => ⟨(hdS _).2 h2, h'⟩⟩ rfl rfl
        rw [d.Pr.expect_congr this, d.expect_val]
        simp [vw, h2, hh]
    have h3 : d.Pr.expect (el u) = (wdeg Yα u)⁻¹ *
        (bet P u.1 - d.Pr.expect (fun ω => if d.sel ω u.1 then (1 : ℝ) else 0)) := by
      unfold FinProd.expect
      have e1 : ∀ ω, d.Pr.weight ω * el u ω = (wdeg Yα u)⁻¹ * (bet P u.1 * d.Pr.weight ω) -
          (wdeg Yα u)⁻¹ * (d.Pr.weight ω * if d.sel ω u.1 then (1 : ℝ) else 0) := fun ω => by
        simp only [hel]; ring
      rw [sum_congr rfl fun ω _ => e1 ω, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        d.Pr.sum_weight, mul_one, mul_sub]
    rw [h3, hsel, ← hrdeg]
    exact inv_mul_cancel₀ (hr0 u)
  set cc : Sym2 α → ℝ := fun e => if Yα e = 0 then 1 else
    Sym2.lift ⟨fun u v => d.Pr.expect (fun ω => el u ω * el v ω), fun u v =>
      d.Pr.expect_congr fun ω => mul_comm _ _⟩ e with hcc
  have hccmk : ∀ u v, Yα s(u, v) ≠ 0 → cc s(u, v) = d.Pr.expect (fun ω => el u ω * el v ω) :=
    fun u v h' => by simp only [hcc, if_neg h', Sym2.lift_mk]
  have hindep : ∀ u v : α, d.ix u.1 ≠ d.ix v.1 → d.Pr.expect (fun ω => el u ω * el v ω) = 1 := by
    intro u v hne
    rw [d.Pr.expect_independent (S := {d.ix u.1}) (T := {d.ix v.1}) (by simpa using heldep u)
      (by simpa using heldep v) (disjoint_singleton.2 hne), helmean, helmean, one_mul]
  have hone : ∀ u : α, m u.1 = 0 → ∀ ω, el u ω = 1 := by
    intro u hu ω
    have h1 : ¬ d.sel ω u.1 := fun h' => by have := hselm ω u.1 h'; omega
    simp only [hel]
    rw [if_neg h1, sub_zero, hrdeg]
    simp [vw, hu]
    have := one_le_bet u.2
    intro h'
    rw [h'] at this
    norm_num at this
  have hccge : ∀ u v, Yα s(u, v) ≠ 0 → 1 ≤ d.Pr.expect (fun ω => el u ω * el v ω) := by
    intro u v h'
    by_cases hix : d.ix u.1 = d.ix v.1
    swap
    · exact (hindep u v hix).ge
    have h1 := hL.le u.1
    have h2 := hL.le v.1
    by_cases hu : m u.1 = 0
    · rw [d.Pr.expect_congr (g := el v) fun ω => by rw [hone u hu, one_mul], helmean]
    by_cases hv : m v.1 = 0
    · rw [d.Pr.expect_congr (g := el u) fun ω => by rw [hone v hv, mul_one], helmean]
    have hu1 : m u.1 = 1 := by omega
    have hv1 : m v.1 = 1 := by omega
    have huS := (hdS u.1).2 hu1
    have hvS := (hdS v.1).2 hv1
    have hgg : d.g (base s u.1) = d.g (base s v.1) := by
      unfold Draw.ix at hix
      rwa [if_pos huS, if_pos hvS] at hix
    have hhor := c.horiz (hL.supp _ h')
    have hsg : isgn (base s u.1) ≠ isgn (base s v.1) := by
      have h3 : sgn (base s u.1) = -sgn (base s v.1) := by
        unfold base
        rw [← hhor.1]
        split_ifs
        · rw [sgn_fl, sgn_fl, hhor.2]
        · exact hhor.2
      intro h4
      rw [sgn_isgn, sgn_isgn, h4] at h3
      rcases isgn_or (base s v.1) with h5 | h5 <;> rw [h5] at h3 <;> norm_num at h3
    have hidx : d.idx (base s u.1) = d.idx (base s v.1) := hg.opp _ huS _ hvS hgg hsg
    have hsame : ∀ ω, d.sel ω v.1 ↔ d.sel ω u.1 := fun ω => by
      unfold Draw.sel
      rw [hgg, hidx]
      exact ⟨fun h' => ⟨huS, h'.2⟩, fun h' => ⟨hvS, h'.2⟩⟩
    set β1 := bet P u.1 with hβ1
    set β2 := bet P v.1 with hβ2
    have hE : d.Pr.expect (fun ω => if d.sel ω u.1 then (1 : ℝ) else 0) = h := by
      have : ∀ ω, (if d.sel ω u.1 then (1 : ℝ) else 0) =
          if d.val ω (d.g (base s u.1)) = d.idx (base s u.1) then 1 else 0 := fun ω =>
        if_congr ⟨fun h' => h'.2, fun h' => ⟨huS, h'⟩⟩ rfl rfl
      rw [d.Pr.expect_congr this, d.expect_val]
    have hr1 : wdeg Yα u = β1 - h := by rw [hrdeg]; simp [vw, hu1, hβ1]
    have hr2 : wdeg Yα v = β2 - h := by rw [hrdeg]; simp [vw, hv1, hβ2]
    have hb1 : 1 ≤ β1 := one_le_bet u.2
    have hb2 : 1 ≤ β2 := one_le_bet v.2
    have hprod : d.Pr.expect (fun ω => el u ω * el v ω) =
        (β1 * β2 - (β1 + β2) * h + h) / ((β1 - h) * (β2 - h)) := by
      have e1 : ∀ ω, el u ω * el v ω = ((β1 - h) * (β2 - h))⁻¹ * (β1 * β2) +
          ((β1 - h) * (β2 - h))⁻¹ * (1 - β1 - β2) * (if d.sel ω u.1 then (1 : ℝ) else 0) := by
        intro ω
        simp only [hel]
        rw [if_congr (hsame ω) rfl rfl, hr1, hr2, div_mul_div_comm]
        split_ifs <;> ring
      rw [d.Pr.expect_congr e1, d.expect_add', d.Pr.expect_const]
      have e2 : ∀ (k : ℝ) (f : d.Pr.Outcome → ℝ),
          d.Pr.expect (fun ω => k * f ω) = k * d.Pr.expect f := fun k f => by
        unfold FinProd.expect; rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
      rw [e2, hE]; ring
    rw [hprod, le_div_iff₀ (mul_pos (by linarith) (by linarith)), one_mul]
    have : h * h ≤ h := by
      have := mul_le_mul_of_nonneg_left (show h ≤ 1 by linarith) h0.le
      linarith
    nlinarith
  have hcc16 : ∀ u v, Yα s(u, v) ≠ 0 → cc s(u, v) ≤ 16 := by
    intro u v h'
    rw [hccmk u v h']
    have h1 := d.expect_le (f := fun ω => el u ω * el v ω) (g := fun _ => 16) fun ω =>
      (mul_le_mul (hel4 u ω) (hel4 v ω) (hel0 v ω) (by norm_num)).trans_eq (by norm_num)
    rwa [d.Pr.expect_const] at h1
  -- the system of the choice theorem
  set Sys : ChoiceSys n α (Bool × Bool) :=
    { pos := Subtype.val, E := Eα, Y := Yα, Pr := d.Pr, ix := fun u => d.ix u.1, el := el, cc := cc,
      lab := fun u => (u.1 s, false), c := fun _ => false } with hSys
  have hmemE : ∀ u v : α, s(u, v) ∈ Eα ↔ Y s(u.1, v.1) ≠ 0 := fun u v => by
    rw [hEα, mem_filter]; simp [hYα]
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h12 : (n : ℝ) ^ (12 : ℝ) = (n : ℝ) ^ 12 := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hn12 : (n : ℝ) ≤ (n : ℝ) ^ (12 : ℝ) := by
    rw [h12]; exact le_self_pow₀ hn1R (by norm_num)
  have h40R : (40 : ℝ) ≤ n := by exact_mod_cast hn40
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1R
  have hixcard : ∀ i, (univ.filter fun u : α => d.ix u.1 = i).card ≤ 2 * L := by
    intro i
    have h1 : (univ.filter fun u : α => d.ix u.1 = i).card ≤
        (univ.filter fun z : V n => d.ix z = i).card :=
      card_le_card_of_injOn Subtype.val (fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩)
        Subtype.val_injective.injOn
    refine h1.trans ?_
    set G := d.S.filter fun x => d.g x = i with hG
    by_cases hGe : G = ∅
    · have h2 : (univ.filter fun z : V n => d.ix z = i) ⊆ {i, fl s i} := by
        intro z hz
        have h3 := (mem_filter.1 hz).2
        unfold Draw.ix at h3
        split_ifs at h3 with h4
        · have : base s z ∈ G := mem_filter.2 ⟨h4, h3⟩
          rw [hGe] at this
          exact absurd this (notMem_empty _)
        · rcases base_or s z with e1 | e1
          · rw [e1] at h3; rw [h3]; exact mem_insert_self _ _
          · rw [e1] at h3
            rw [← h3, fl_fl']
            exact mem_insert_of_mem (mem_singleton_self _)
      exact (card_le_card h2).trans (card_le_two.trans (by omega))
    · have h2 : (univ.filter fun z : V n => d.ix z = i) ⊆ G ∪ G.image (fl s) := by
        intro z hz
        have h3 := (mem_filter.1 hz).2
        unfold Draw.ix at h3
        split_ifs at h3 with h4
        · have h5 : base s z ∈ G := mem_filter.2 ⟨h4, h3⟩
          rcases base_or s z with e1 | e1
          · rw [e1] at h5; exact mem_union_left _ h5
          · exact mem_union_right _ (mem_image.2 ⟨_, h5, by rw [e1, fl_fl']⟩)
        · obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hGe
          obtain ⟨hyS, hyi⟩ := mem_filter.1 hy
          have h6 := d.hg.rep y hyS
          rw [hyi, ← h3] at h6
          exact absurd h6 h4
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      have h4 := card_image_le (s := G) (f := fl s)
      have h5 : G.card ≤ L := d.hg.fib i
      omega
  have hL2n : (2 * L : ℝ) ≤ (n : ℝ) ^ (12 : ℝ) := by
    have h1 : (L : ℝ) ≤ n := by exact_mod_cast hN.Ln
    have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 12 := pow_le_pow_right₀ hn1R (by norm_num)
    have h3 : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) hn0.le
    rw [h12]; linarith
  have hData : ChoiceData ech 1 12 Sys.pos Sys.E Sys.Y Sys.Pr Sys.ix Sys.el Sys.cc := by
    change ChoiceData ech 1 12 (Subtype.val : α → V n) Eα Yα d.Pr (fun u : α => d.ix u.1) el cc
    refine
      { pos_law := fun _ _ => by
          change (0 : ℝ) < 1 / L
          positivity
        edges := fun u v h' => ?_
        degree := fun u => ?_
        copies := fun x => ?_
        weight := ⟨fun e => hY.nonneg _, fun e he => ?_⟩
        deg_low := fun u => ?_
        quot := fun u v => ?_
        el_dep := heldep
        el_nonneg := hel0
        el_mean := helmean
        dem_low := fun u ω => ?_
        dem_pos := fun x ω => ?_
        dem_var := fun i ω => ?_
        var_card := fun i => ?_
        cc_eq := fun u v h' => ?_
        cc_off := fun e he => by simp only [hcc, if_pos he]
        cc_ne := fun u v h' => ?_ }
    · have h1 := (hmemE u v).1 h'
      exact (mem_freeE.1 (c.free_of_Z (c.Z_of_hz (hL.supp _ h1)))).1
    · refine le_trans (Nat.cast_le.2 ?_) hn12
      unfold deg
      have h1 : (Eα.filter fun e => u ∈ e).card ≤ (univ.image fun i : Fin n => fl i u.1).card := by
        refine card_le_card_of_injOn (fun e => if h : u ∈ e then (Sym2.Mem.other h).1 else u.1)
          (fun e he => ?_) fun e he e' he' hee => ?_
        · obtain ⟨he, hu⟩ := mem_filter.1 he
          dsimp only
          rw [dif_pos hu]
          have h2 := Sym2.other_spec hu
          rw [← h2] at he
          have h3 := (hmemE _ _).1 he
          obtain ⟨i, hi⟩ := adj_iff_flip.1 (mem_freeE.1 (c.free_of_Z (c.Z_of_hz (hL.supp _ h3)))).1
          exact mem_image.2 ⟨i, mem_univ _, hi.symm⟩
        · obtain ⟨-, hu⟩ := mem_filter.1 he
          obtain ⟨-, hu'⟩ := mem_filter.1 he'
          dsimp only at hee
          rw [dif_pos hu, dif_pos hu'] at hee
          rw [← Sym2.other_spec hu, ← Sym2.other_spec hu', Subtype.ext hee]
      exact h1.trans (card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin]))
    · have h1 : (univ.filter fun v : α => v.1 = x).card ≤ 1 := card_le_one.2 fun u hu v hv =>
        Subtype.ext (by rw [(mem_filter.1 hu).2, (mem_filter.1 hv).2])
      refine le_trans ?_ (hn1R.trans hn12)
      exact_mod_cast h1
    · by_contra h'
      exact he (mem_filter.2 ⟨mem_univ _, h'⟩)
    · rw [Real.rpow_neg_one]
      have h1 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact h1.trans (hr u)
    · have h1 : Y s(u.1, v.1) ≤ (n : ℝ) ^ (-e) * wdeg Y u.1 := hL.trans _ _
      have h2 : wdeg Y u.1 = wdeg Yα u := by rw [hL.deg, hrdeg]
      have h3 := hr v
      have h4 := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hr u)
      have h5 := Real.rpow_nonneg hn0.le (-e)
      have h6 := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * wdeg Yα v by linarith) (mul_nonneg h5 h4)
      have h7 := mul_le_mul_of_nonneg_right hN.quot (mul_nonneg h4 (show 0 ≤ wdeg Yα v by linarith))
      change Y s(u.1, v.1) ≤ _
      rw [h2] at h1
      nlinarith
    · rw [hD, Real.rpow_neg_one]
      rcases hD012 u ω with h' | h'
      · exact Or.inl h'
      · refine Or.inr (le_trans ?_ h')
        exact inv_le_one_of_one_le₀ hn1R
    · have h1 : (univ.filter fun v : α => v.1 = x).card ≤ 1 := card_le_one.2 fun u hu v hv =>
        Subtype.ext (by rw [(mem_filter.1 hu).2, (mem_filter.1 hv).2])
      have h2 : ∑ v ∈ univ.filter (fun v : α => v.1 = x), wdeg Yα v * el v ω ≤
          (univ.filter fun v : α => v.1 = x).card * 2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun v _ => by rw [hD]; exact (hD2 v ω).2
      have h3 : ((univ.filter fun v : α => v.1 = x).card : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    · have h2 : ∑ v ∈ univ.filter (fun v : α => d.ix v.1 = i), wdeg Yα v * el v ω ≤
          (univ.filter fun v : α => d.ix v.1 = i).card * 2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun v _ => by rw [hD]; exact (hD2 v ω).2
      have h3 : ((univ.filter fun v : α => d.ix v.1 = i).card : ℝ) ≤ 2 * L := by
        exact_mod_cast hixcard i
      have h4 : 1 + Real.log n ≤ (1 + Real.log n) ^ (12 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 1 + Real.log n) (by linarith)
          (show (1 : ℝ) ≤ 12 by norm_num)
        rwa [Real.rpow_one] at this
      have h5 := hN.Llog
      linarith
    · have h3 : ((univ.filter fun v : α => d.ix v.1 = i).card : ℝ) ≤ 2 * L := by
        exact_mod_cast hixcard i
      exact h3.trans hL2n
    · exact ⟨hccmk u v h', by rw [hccmk u v h']; exact hccge u v h'⟩
    · by_contra hne
      refine h' ?_
      by_cases hY0 : Yα s(u, v) = 0
      · exact if_pos hY0
      · rw [hccmk u v hY0, hindep u v hne]
  have hsumD : ∀ ω (γ : Bool), ∑ v ∈ univ.filter (fun v : α => v.1 s = γ),
      sgn v.1 * (wdeg Yα v * el v ω) = 0 := by
    intro ω γ
    rw [sum_congr rfl fun v _ => by rw [hD v ω]]
    rw [sum_filter]
    rw [Pl.sum_subtype_of_zero (P := fun v => deg P v ≤ 1)
      (f := fun x => if x s = γ then sgn x * (bet P x - if d.sel ω x then 1 else 0) else 0)
      fun x hx => ?_]
    · rw [← sum_filter]
      have : univ.filter (fun x : V n => x s = γ) = region (some s) γ := by
        ext x; rw [mem_filter, mem_reg]; simp
      rw [this]; exact hbalD ω γ
    · have h2 : deg P x = 2 := by have := c.hS.forest.2.1 x; omega
      have h3 : ¬ d.sel ω x := fun h' => by
        have h4 := hselm ω x h'
        exact hx (c.deg_of_Z (hadm.cand x ((hS'mem x).2 (by omega))))
      rw [if_neg h3, sub_zero]
      unfold bet; rw [h2]; norm_num
  -- the tests
  have hgood : ∀ {q : ℕ} {T : Finset (Fin n)}, cm * (n : ℝ) ^ (7 / 10 : ℝ) ≤ T.card →
      T.card ≤ q → cm * (n : ℝ) ^ (7 / 10 : ℝ) ≤ q := fun h1 h2 => h1.trans (by exact_mod_cast h2)
  have hl1 : ∀ x, cm * (n : ℝ) ^ (7 / 10 : ℝ) ≤ (L1 d.M s U x).card := fun x => by
    refine (hMk.l1 x).trans (le_of_eq ?_)
    unfold L1; congr!
  have hl2 : ∀ i x, GoodPair d.M (some s) i x →
      cm * (n : ℝ) ^ (7 / 10 : ℝ) ≤ (L2 d.M s U i x).card := fun i x hg' => by
    refine (hMk.l2 i x hg').trans (le_of_eq ?_)
    unfold L2; rw [if_pos hg']
  have hl3 : ∀ x i i', i ≠ i' → Detour d.M (some s) i x → Detour d.M (some s) i' x →
      cm * (n : ℝ) ^ (7 / 10 : ℝ) ≤ (L3 d.M s U x i i').card := fun x i i' h1 h2 h3 => by
    refine (hMk.l3 x i i' h1 h2 h3).trans (le_of_eq ?_)
    unfold L3; rw [if_pos (show i ≠ i' ∧ Detour M (some s) i x ∧ Detour M (some s) i' x from
      ⟨h1, h2, h3⟩)]
  have hdir : (hdirs (some s)).card = n - 1 := by
    have : hdirs (some s) = univ.erase s := by
      ext i; simp [hdirs, eq_comm]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hreg : (regSize (some s) : ℝ) = 2 ^ (n - 1) := by
    unfold regSize; rw [hdir]; push_cast; rfl
  have hl4 : ∀ j, ∀ i ∈ hdirs (some s),
      cm * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ (-(1 / 5) : ℝ) ≤ (L4 d.M s U j i).card := fun j i hi => by
    rw [← hreg]
    refine (hMk.l4 j i hi).trans (le_of_eq ?_)
    unfold L4; rw [if_pos hi]
  have hfam : TestFamily 12 n d.Pr (fun t : TIx n => d.Bad (rowsT d.M s U t)) :=
    testFamily d hN.tnum hL24 hN.Ln U hl1 hl2 hl3 hl4
  -- positions after the draw
  have hgoodrow : ∀ ω (z : V n), ¬ d.touched ω z → z ∈ U → z ∈ U.filter fun z => ¬ d.touched ω z :=
    fun ω z h1 h2 => mem_filter.2 ⟨h2, h1⟩
  have hchordbound : ∀ x (T : Finset (Fin n)) (f : Fin n → V n), Function.Injective f →
      (T.filter fun i => Chord s P Z S' x (f i)).card ≤ 1 := by
    intro x T f hf
    refine card_le_one.2 fun i hi k hk => hf ?_
    exact c.chord_unique hadm (mem_filter.1 hi).2 (mem_filter.1 hk).2
  have hinj : ∀ x : V n, Function.Injective fun i => fl i x := fun x i k h' => flip_inj_left h'
  have hbig := hN.big
  -- good rows of a list that passed its test
  have hrows : ∀ ω, (∀ t : TIx n, ¬ d.Bad (rowsT d.M s U t) ω) → ∀ {β : Type} [DecidableEq β]
      (t : TIx n) (T : Finset β) (f : β → Finset (V n)), rowsT d.M s U t = T.image f →
      (rowsT d.M s U t).card = T.card → T.card ≤ 2 * (T.filter fun b => ∀ z ∈ f b,
        ¬ d.touched ω z).card := by
    intro ω hω β _ t T f hT hc'
    have h1 := d.not_bad_good (hω t)
    rw [hc', hT, filter_image] at h1
    exact h1.trans (Nat.mul_le_mul_left _ card_image_le)
  have hhalf : ∀ {T G : ℕ} {x : ℝ}, x ≤ T → T ≤ 2 * G → x / 2 ≤ G := fun {T G x} h1 h2 => by
    have : (T : ℝ) ≤ 2 * G := by exact_mod_cast h2
    linarith
  set q7 : ℝ := cm * (n : ℝ) ^ (7 / 10 : ℝ) with hq7
  have hg1 : ∀ ω, (∀ t : TIx n, ¬ d.Bad (rowsT d.M s U t) ω) → ∀ x,
      q7 / 2 ≤ ((L1 M s U x).filter fun i => ¬ d.touched ω (fl i x)).card := by
    intro ω hω x
    have h1 := hrows ω hω (.inl (.inl x)) (L1 M s U x) (line1' x) rfl (card_rows1 _ _ _ x)
    refine hhalf (hl1 x) (h1.trans_eq ?_)
    congr 2
    exact filter_congr fun i _ => by simp [line1']
  have hg2 : ∀ ω, (∀ t : TIx n, ¬ d.Bad (rowsT d.M s U t) ω) → ∀ i x, GoodPair M (some s) i x →
      q7 / 2 ≤ ((L2 M s U i x).filter fun j => ¬ d.touched ω (fl j x) ∧
        ¬ d.touched ω (fl i (fl j x))).card := by
    intro ω hω i x hg'
    have h1 := hrows ω hω (.inl (.inr (.inl (i, x)))) (L2 M s U i x) (line2 i x) rfl
      (card_rows2 _ _ _ i x)
    refine hhalf (hl2 i x hg') (h1.trans_eq ?_)
    congr 2
    exact filter_congr fun j _ => by simp [line2]
  have hg3 : ∀ ω, (∀ t : TIx n, ¬ d.Bad (rowsT d.M s U t) ω) → ∀ x i i', i ≠ i' →
      Detour M (some s) i x → Detour M (some s) i' x →
      q7 / 2 ≤ ((L3 M s U x i i').filter fun j => ¬ d.touched ω (fl j (fl i x)) ∧
        ¬ d.touched ω (fl j x) ∧ ¬ d.touched ω (fl j (fl i' x))).card := by
    intro ω hω x i i' h2 h3 h4
    have h1 := hrows ω hω (.inl (.inr (.inr (x, i, i')))) (L3 M s U x i i') (line3 i i' x) rfl
      (card_rows3 _ _ _ x i i')
    refine hhalf (hl3 x i i' h2 h3 h4) (h1.trans_eq ?_)
    congr 2
    exact filter_congr fun j _ => by simp [line3]
  have hg4 : ∀ ω, (∀ t : TIx n, ¬ d.Bad (rowsT d.M s U t) ω) → ∀ j, ∀ i ∈ hdirs (some s),
      cm * regSize (some s) * (n : ℝ) ^ (-(1 / 5) : ℝ) / 2 ≤
        ((L4 M s U j i).filter fun x => ¬ d.touched ω x ∧ ¬ d.touched ω (fl i x)).card := by
    intro ω hω j i hi
    have h1 := hrows ω hω (.inr (j, i)) (L4 M s U j i) (line4 i) rfl (card_rows4 _ _ _ j i)
    rw [hreg]
    refine hhalf (hl4 j i hi) (h1.trans_eq ?_)
    congr 2
    exact filter_congr fun x _ => by simp [line4]
  -- members of the lists
  have m1 : ∀ x i, i ∈ L1 M s U x → Detour M (some s) i x ∧ fl i x ∈ U := fun x i hi => by
    unfold L1 at hi
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    exact ⟨mem_list1.1 h1, h2⟩
  have m2 : ∀ i x j, j ∈ L2 M s U i x → j ∈ list2 M (some s) i x ∧ fl j x ∈ U ∧
      fl i (fl j x) ∈ U := fun i x j hj => by
    refine ⟨sub2 M s U i x hj, ?_⟩
    unfold L2 at hj
    split_ifs at hj
    · exact (mem_filter.1 hj).2
    · exact absurd hj (notMem_empty _)
  have m3 : ∀ x i i' j, j ∈ L3 M s U x i i' → j ∈ list3 M (some s) i i' x ∧ fl j (fl i x) ∈ U ∧
      fl j x ∈ U ∧ fl j (fl i' x) ∈ U := fun x i i' j hj => by
    refine ⟨sub3 M s U x i i' hj, ?_⟩
    unfold L3 at hj
    split_ifs at hj
    · exact (mem_filter.1 hj).2
    · exact absurd hj (notMem_empty _)
  have m4 : ∀ j i x, x ∈ L4 M s U j i → x ∈ list4 M (some s) j i ∧ x ∈ U ∧ fl i x ∈ U :=
    fun j i x hx => by
      refine ⟨sub4 M s U j i hx, ?_⟩
      unfold L4 at hx
      split_ifs at hx
      · exact (mem_filter.1 hx).2
      · exact absurd hx (notMem_empty _)
  -- floor of the weight of the choice theorem
  have hfloorZ : ∀ ω (u v : α), s(u.1, v.1) ∈ freeHor M (some s) →
      ¬ Chord s P Z S' u.1 v.1 → (u.1 ∈ U ∨ v.1 ∈ U) →
      1 ≤ bet P u.1 - (if d.sel ω u.1 then 1 else 0) →
      1 ≤ bet P v.1 - (if d.sel ω v.1 then 1 else 0) →
      θ * (n : ℝ) ^ (-B) / 64 ≤ Sys.Z ω s(u, v) := by
    intro ω u v he hnc hUm hDu hDv
    obtain ⟨hfree, hnd⟩ := mem_filter.1 he
    have hZf : (n : ℝ) ^ (-B) ≤ Z s(u.1, v.1) := by
      rcases hUm with h' | h'
      · have h1 := c.floor_marked (u := v.1) (y := u.1) (by rwa [Sym2.eq_swap]) v.2 h'
        rwa [Sym2.eq_swap]
      · exact c.floor_marked hfree u.2 h'
    have hhz : hz s Z s(u.1, v.1) = Z s(u.1, v.1) := by
      unfold hz; rw [if_neg (hnd s rfl)]
    have hhz0 : hz s Z s(u.1, v.1) ≠ 0 := by
      rw [hhz]
      exact ((Real.rpow_pos_of_pos hn0 _).trans_le hZf).ne'
    have hYlow := hL.low u.1 v.1 hhz0 hnc
    rw [hhz] at hYlow
    have hY1 : θ * (n : ℝ) ^ (-B) ≤ Yα s(u, v) := (mul_le_mul_of_nonneg_left hZf hθ).trans hYlow
    have h64 : 0 ≤ θ * (n : ℝ) ^ (-B) := mul_nonneg hθ (Real.rpow_nonneg hn0.le _)
    by_cases hY0 : Yα s(u, v) = 0
    · have : θ * (n : ℝ) ^ (-B) = 0 := le_antisymm (hY0 ▸ hY1) h64
      rw [this, zero_div]
      unfold ChoiceSys.Z choiceZ
      change 0 ≤ Yα s(u, v) * _ / _
      rw [hY0, zero_mul, zero_div]
    have hel2 : ∀ w : α, 1 ≤ bet P w.1 - (if d.sel ω w.1 then 1 else 0) → 1 / 2 ≤ el w ω := by
      intro w hw
      have h1 : wdeg Yα w ≤ 2 := by
        rw [hrdeg]
        have := bet_le P w.1
        have := (hvw w.1).1
        linarith
      simp only [hel]
      rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) (hr w))]
      linarith
    have hcc1 : 1 ≤ cc s(u, v) := by rw [hccmk u v hY0]; exact hccge u v hY0
    have hcc2 := hcc16 u v hY0
    change _ ≤ Yα s(u, v) * (el u ω * el v ω) / cc s(u, v)
    rw [le_div_iff₀ (by linarith)]
    have h1 := mul_le_mul (hel2 u hDu) (hel2 v hDv) (by norm_num) (hel0 u ω)
    have h2 := mul_le_mul hY1 h1 (by norm_num) (hY.nonneg _ : 0 ≤ Yα s(u, v))
    have h3 := mul_le_mul_of_nonneg_left hcc2 (div_nonneg h64 (by norm_num : (0 : ℝ) ≤ 64))
    linarith
  have hZnn : ∀ ω e', 0 ≤ Sys.Z ω e' := by
    intro ω e'
    induction e' using Sym2.ind with
    | h u v =>
      change 0 ≤ Yα s(u, v) * (el u ω * el v ω) / cc s(u, v)
      refine div_nonneg (mul_nonneg (hY.nonneg _) (mul_nonneg (hel0 u ω) (hel0 v ω))) ?_
      by_cases hY0 : Yα s(u, v) = 0
      · simp only [hcc, if_pos hY0]; norm_num
      · rw [hccmk u v hY0]; exact zero_le_one.trans (hccge u v hY0)
  have hZne : ∀ ω (u v : α), Sys.Z ω s(u, v) ≠ 0 → Y s(u.1, v.1) ≠ 0 ∧
      bet P u.1 - (if d.sel ω u.1 then 1 else 0) ≠ 0 := by
    intro ω u v h'
    change Yα s(u, v) * (el u ω * el v ω) / cc s(u, v) ≠ 0 at h'
    refine ⟨fun h1 => h' (by change Yα s(u, v) = 0 at h1; rw [h1, zero_mul, zero_div]),
      fun h1 => h' ?_⟩
    have : el u ω = 0 := by simp only [hel]; rw [h1, zero_div]
    rw [this, zero_mul, mul_zero, zero_div]
  -- the gap after the draw, from the rows that are not spoiled
  have hgap_main : ∀ ω, (∀ t : TIx n, ¬ d.Bad (rowsT d.M s U t) ω) →
      (∀ v, wdeg (Sys.Z ω) v ≤ 2 * Sys.D ω v) → ∀ γ,
      HasGap (restrictTo (liftW (Sys.Z ω)) (region (some s) γ))
        ((n : ℝ) ^ (-(2 * C₀ + 7)) / 4) := by
    intro ω hω hdeg γ
    set act' := univ.filter fun x => deg P x ≤ 1 ∧
      1 ≤ bet P x - (if d.sel ω x then 1 else 0) with hact''
    have hXne : ∀ x y, liftW (Sys.Z ω) s(x, y) ≠ 0 → x ∈ act' := by
      intro x y h'
      obtain ⟨u, v, rfl, rfl, h1⟩ := liftW_ne h'
      have h2 := (hZne ω u v h1).2
      exact mem_filter.2 ⟨mem_univ _, u.2, (hD012 u ω).resolve_left h2⟩
    set Prot := U.filter fun x => ¬ d.touched ω x with hProt
    have hPr1 : ∀ v ∈ Prot, deg P v ≤ 1 ∧ 1 ≤ bet P v - (if d.sel ω v then 1 else 0) := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      have h3 : ¬ d.sel ω v := fun h' => h2 (Or.inl h')
      have h4 := (c.hS.active_marked c.hM h1).deg_le_one
      exact ⟨h4, by rw [if_neg h3, sub_zero]; exact one_le_bet h4⟩
    have hPrU : ∀ z ∈ Prot, z ∈ U := fun z hz => (mem_filter.1 hz).1
    have hPr : ∀ z, z ∈ U → ¬ d.touched ω z → z ∈ Prot := fun z h1 h2 => mem_filter.2 ⟨h1, h2⟩
    have hlow : ∀ x y, s(x, y) ∈ freeHor M (some s) → ¬ Chord s P Z S' x y → y ∈ Prot →
        deg P x ≤ 1 → 1 ≤ bet P x - (if d.sel ω x then 1 else 0) →
        (n : ℝ) ^ (-C₀) ≤ liftW (Sys.Z ω) s(x, y) := by
      intro x y he hnc hy hx hDx
      obtain ⟨hy1, hy2⟩ := hPr1 y hy
      have h1 := hfloorZ ω ⟨x, hx⟩ ⟨y, hy1⟩ he hnc (Or.inr (hPrU y hy)) hDx hy2
      rw [show liftW (Sys.Z ω) s(x, y) = Sys.Z ω s(⟨x, hx⟩, ⟨y, hy1⟩) from
        liftW_mk (Sys.Z ω) ⟨x, hx⟩ ⟨y, hy1⟩]
      exact hN.floor.trans h1
    have h12 : (24 : ℝ) ≤ q7 := hbig
    refine gap_of_excluded (by omega) c.hM hN.C₀0 (liftW_nonneg (hZnn ω)) (act := act')
      (prot := Prot) (ex := fun x y => Chord s P Z S' x y) hXne
      (fun v hv => mem_filter.2 ⟨mem_univ _, hPr1 v hv⟩)
      (fun u i hu hdet hy hex => by
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hu
        exact hlow u _ (mem_freeHor_mk.2 ⟨hdet.2.1, hdet.1⟩) hex hy h1 h2)
      (fun u hu v hv he => hlow u v he
        (fun h' => c.chord_not_marked hadm h' (hPrU u hu) (hPrU v hv)) hv (hPr1 u hu).1 (hPr1 u hu).2)
      (fun x => by
        by_cases hx : deg P x ≤ 1
        · rw [wdeg_liftW (Sys.Z ω) ⟨x, hx⟩]
          refine (hdeg _).trans ?_
          have h1 : Sys.D ω ⟨x, hx⟩ ≤ 2 := by
            change wdeg Yα ⟨x, hx⟩ * el ⟨x, hx⟩ ω ≤ 2
            rw [hD]; exact (hD2 _ ω).2
          linarith
        · rw [wdeg_liftW_out (Sys.Z ω) hx]; norm_num)
      γ
      (fun x => by
        have h1 := hg1 ω hω x
        set T := (L1 M s U x).filter fun i => ¬ d.touched ω (fl i x) with hT
        have h3 := hchordbound x T _ (hinj x)
        have h4 : 1 < T.card := by
          have : (1 : ℝ) < T.card := by linarith
          exact_mod_cast this
        obtain ⟨i, hi, hni⟩ : ∃ i ∈ T, ¬ Chord s P Z S' x (fl i x) := by
          by_contra hn'
          push Not at hn'
          rw [filter_true_of_mem hn'] at h3
          omega
        obtain ⟨hi1, ht⟩ := mem_filter.1 hi
        obtain ⟨hdet, hiU⟩ := m1 x i hi1
        exact ⟨i, mem_list1.2 hdet, hPr _ hiU ht, hni⟩)
      (fun x i hg' => by
        have h1 := hg2 ω hω i x hg'
        set T := (L2 M s U i x).filter fun j => ¬ d.touched ω (fl j x) ∧
          ¬ d.touched ω (fl i (fl j x)) with hT
        have h3 := hchordbound x T _ (hinj x)
        have h3' := hchordbound (fl i x) T _ (hinj (fl i x))
        have h4 : 2 < T.card := by
          have : (2 : ℝ) < T.card := by linarith
          exact_mod_cast this
        obtain ⟨j, hj, hnj⟩ : ∃ j ∈ T, ¬ (Chord s P Z S' x (fl j x) ∨
            Chord s P Z S' (fl i x) (fl j (fl i x))) := by
          by_contra hn'
          push Not at hn'
          have h5 : (T.filter fun j => Chord s P Z S' x (fl j x) ∨
              Chord s P Z S' (fl i x) (fl j (fl i x))).card ≤ 2 := by
            rw [filter_or]; exact (card_union_le _ _).trans (by omega)
          rw [filter_true_of_mem hn'] at h5
          omega
        push Not at hnj
        obtain ⟨hj1, ht1, ht2⟩ := mem_filter.1 hj
        obtain ⟨hl, hU1, hU2⟩ := m2 i x j hj1
        refine ⟨j, hl, fun z hz' => ?_, hnj.1, hnj.2⟩
        simp only [line2, mem_insert, mem_singleton] at hz'
        rcases hz' with rfl | rfl
        exacts [hPr _ hU1 ht1, hPr _ hU2 ht2])
      (fun x i i' hne hi hi' => by
        have h1 := hg3 ω hω x i i' hne hi hi'
        have h4 : 0 < ((L3 M s U x i i').filter fun j => ¬ d.touched ω (fl j (fl i x)) ∧
            ¬ d.touched ω (fl j x) ∧ ¬ d.touched ω (fl j (fl i' x))).card := by
          have : (0 : ℝ) < ((L3 M s U x i i').filter fun j => ¬ d.touched ω (fl j (fl i x)) ∧
              ¬ d.touched ω (fl j x) ∧ ¬ d.touched ω (fl j (fl i' x))).card := by linarith
          exact_mod_cast this
        obtain ⟨j, hj⟩ := card_pos.1 h4
        obtain ⟨hj1, ht1, ht2, ht3⟩ := mem_filter.1 hj
        obtain ⟨hl, hU1, hU2, hU3⟩ := m3 x i i' j hj1
        refine ⟨j, hl, fun z hz' => ?_⟩
        simp only [line3, mem_insert, mem_singleton] at hz'
        rcases hz' with rfl | rfl | rfl
        exacts [hPr _ hU1 ht1, hPr _ hU2 ht2, hPr _ hU3 ht3])
      (fun j i hi => by
        have h1 := hg4 ω hω j i hi
        have h2 : (n : ℝ) ^ (-C₀) * regSize (some s) ≤
            cm * regSize (some s) * (n : ℝ) ^ (-(1 / 5) : ℝ) / 2 := by
          have := mul_le_mul_of_nonneg_right hN.C₀n (Nat.cast_nonneg (regSize (some s)) : (0 : ℝ) ≤ _)
          refine this.trans_eq (by ring)
        refine h2.trans (h1.trans (Nat.cast_le.2 (card_le_card fun x hx => ?_)))
        obtain ⟨hx1, ht1, ht2⟩ := mem_filter.1 hx
        obtain ⟨hl, hU1, hU2⟩ := m4 j i x hx1
        refine mem_filter.2 ⟨hl, fun z hz' => ?_⟩
        simp only [line4, mem_insert, mem_singleton] at hz'
        rcases hz' with rfl | rfl
        exacts [hPr _ hU1 ht1, hPr _ hU2 ht2])
  -- the application of the choice theorem
  obtain ⟨ω, Wc, hω, -, hWc, hWdeg, hWclose⟩ := hchoice n hn α Bool inferInstance inferInstance
    inferInstance inferInstance Sys (TIx n) inferInstance
    (fun t ω => d.Bad (rowsT d.M s U t) ω) (fun _ => False) (fun _ => 0) hData
    (by
      rw [Fintype.card_bool]
      exact le_trans (by push_cast; linarith) hn12)
    (fun u v h' => by
      have h1 := (hmemE u v).1 h'
      exact (c.horiz (hL.supp _ h1)).1)
    (fun v => ⟨v.1, fun u h' hne => by
      have h1 := (hmemE v u).1 h'
      exact absurd (show Sys.lab u = Sys.lab v from
        Prod.ext (c.horiz (hL.supp _ h1)).1.symm rfl) hne⟩)
    (fun ω γ => by
      refine Eq.trans ?_ (hsumD ω γ)
      exact sum_congr (by ext; simp [hSys]) fun v _ => rfl)
    hfam
    (fun γ _ => ⟨fun u v h' _ => by
      have h1 := (hmemE u v).1 h'
      exact Prod.ext (c.horiz (hL.supp _ h1)).1 rfl, fun ω => by
      refine Eq.trans ?_ (hsumD ω γ)
      unfold ChoiceSys.bal
      exact sum_congr (by ext; simp [hSys, Prod.ext_iff]) fun v _ => rfl⟩)
    (fun _ h => h.elim)
    (fun ω hω hdeg => by
      refine ⟨fun l => ?_, fun _ h => h.elim⟩
      obtain ⟨γ, b⟩ := l
      cases b
      swap
      · have h1 : univ.filter (fun v : α => Sys.lab v = (γ, true)) = ∅ :=
          filter_eq_empty_iff.2 fun v _ h => Bool.noConfusion (congrArg Prod.snd h)
        rw [h1]
        have h2 : restrictTo (Sys.Z ω) ∅ = fun _ => 0 := by
          funext e'
          induction e' using Sym2.ind with
          | h u v => simp [restrictTo_mk]
        rw [h2]
        intro f
        exact ⟨0, by simp [wdeg, energy]⟩
      set X : Sym2 (V n) → ℝ := liftW (Sys.Z ω) with hX
      set S'' := univ.filter fun x => d.sel ω x with hS''
      have hsub := hgap_main ω hω hdeg γ
      have h2 : restrictTo (Sys.Z ω) (univ.filter fun v : α => Sys.lab v = (γ, false)) =
          fun e' => restrictTo X (region (some s) γ) (e'.map Subtype.val) := by
        funext e'
        induction e' using Sym2.ind with
        | h u v =>
          change _ = restrictTo X (region (some s) γ) s(u.1, v.1)
          rw [restrictTo_mk, restrictTo_mk]
          refine if_congr (and_congr ?_ ?_) (liftW_mk _ u v).symm rfl
          · rw [mem_filter, mem_reg]; simp [hSys, Prod.ext_iff]
          · rw [mem_filter, mem_reg]; simp [hSys, Prod.ext_iff]
      rw [h2]
      refine hasGap_subtype (Q := fun x => deg P x ≤ 1) (fun u v h' => ?_)
        (hsub.mono hN.gap (restrict_wdeg_nonneg (liftW_nonneg (hZnn ω)) _))
      rw [restrictTo_mk] at h'
      split_ifs at h'
      · obtain ⟨p, -, hp, -, -⟩ := liftW_ne h'
        exact hp ▸ p.2
      · exact absurd rfl h')
  -- the final data
  set S'' := univ.filter fun x => d.sel ω x with hS''
  have hS''mem : ∀ x, x ∈ S'' ↔ d.sel ω x := fun x => by simp [hS'']
  have hS''S' : S'' ⊆ S' := fun x hx => by
    have := hselm ω x ((hS''mem x).1 hx)
    exact (hS'mem x).2 (by omega)
  have hadm'' : Ctx.Adm P Z s S'' := hadm.mono hS''S' fun x => by rw [hS''mem, hS''mem, hselfl]
  set D := DS s S'' with hDdef
  set Q := P ∪ D with hQ
  have hQdeg : ∀ x, deg Q x = deg P x + if d.sel ω x then 1 else 0 := fun x => by
    have h1 := c.deg_QS hadm'' x
    unfold QS at h1
    rw [hQ, hDdef, h1]
    exact congrArg _ (if_congr (hS''mem x) rfl rfl)
  have hQforest : IsLinearForest Q := c.QS_forest hadm''
  have hQD : ∀ x, bet P x - (if d.sel ω x then 1 else 0) = 2 - (deg Q x : ℝ) := fun x => by
    rw [hQdeg]; unfold bet; push_cast; ring
  have hQP : ∀ x, deg Q x ≤ 1 → deg P x ≤ 1 := fun x h' => by rw [hQdeg] at h'; omega
  have hDQ : ∀ x, bet P x - (if d.sel ω x then 1 else 0) ≠ 0 → deg Q x ≤ 1 := fun x h' => by
    rw [hQD] at h'
    have h1 := hQforest.2.1 x
    by_contra h2
    have h3 : deg Q x = 2 := by omega
    exact h' (by rw [h3]; norm_num)
  have hQD1 : ∀ x, deg Q x ≤ 1 → 1 ≤ bet P x - (if d.sel ω x then 1 else 0) := fun x h' => by
    rw [hQD]
    have : (deg Q x : ℝ) ≤ 1 := by exact_mod_cast h'
    linarith
  set Wp : Sym2 (V n) → ℝ := liftW Wc with hWp
  have hWpnn : ∀ e', 0 ≤ Wp e' := liftW_nonneg hWc.nonneg
  have hWpw : IsWeight univ Wp := ⟨hWpnn, fun e' h' => absurd (mem_univ e') h'⟩
  have hWpdeg : ∀ v, wdeg Wp v = 2 - (deg Q v : ℝ) := by
    intro v
    by_cases hv : deg P v ≤ 1
    · rw [hWp, wdeg_liftW Wc ⟨v, hv⟩, hWdeg, ← hQD]
      exact hD ⟨v, hv⟩ ω
    · rw [hWp, wdeg_liftW_out Wc hv]
      have h2 : deg P v = 2 := by have := c.hS.forest.2.1 v; omega
      have h3 : ¬ d.sel ω v := fun h' => by
        have h4 := hselm ω v h'
        exact hv (c.deg_of_Z (hadm.cand v ((hS'mem v).2 (by omega))))
      rw [← hQD, if_neg h3]; unfold bet; rw [h2]; norm_num
  have hbounds : ∀ u v : α, Sys.Z ω s(u, v) / 2 ≤ Wc s(u, v) ∧
      Wc s(u, v) ≤ 3 / 2 * Sys.Z ω s(u, v) := by
    intro u v
    have h1 := hWclose s(u, v)
    have h2 := mul_le_mul_of_nonneg_right hN.rel (hZnn ω s(u, v))
    have h3 := abs_le.1 (h1.trans h2)
    constructor <;> linarith [h3.1, h3.2]
  have hWpne : ∀ x y, Wp s(x, y) ≠ 0 → Y s(x, y) ≠ 0 ∧ deg Q x ≤ 1 ∧ deg Q y ≤ 1 := by
    intro x y h'
    obtain ⟨u, v, rfl, rfl, h1⟩ := liftW_ne h'
    have h2 : Sys.Z ω s(u, v) ≠ 0 := fun h3 => by
      have h4 := hbounds u v
      rw [h3] at h4
      exact h1 (le_antisymm (by linarith [h4.2]) (hWc.nonneg _))
    have h3 := hZne ω u v h2
    have h4 := hZne ω v u (by rwa [Sym2.eq_swap])
    exact ⟨h3.1, hDQ _ h3.2, hDQ _ h4.2⟩
  have hlink : ∀ x y, s(x, y) ∈ freeHor M (some s) → ¬ Chord s P Z S' x y → (x ∈ U ∨ y ∈ U) →
      deg Q x ≤ 1 → deg Q y ≤ 1 → Wp s(x, y) ≠ 0 := by
    intro x y he hnc hUm hx hy
    have h1 := hfloorZ ω ⟨x, hQP x hx⟩ ⟨y, hQP y hy⟩ he hnc hUm (hQD1 x hx) (hQD1 y hy)
    have h2 := (hbounds ⟨x, hQP x hx⟩ ⟨y, hQP y hy⟩).1
    have h3 : 0 < (n : ℝ) ^ (-C₀) := Real.rpow_pos_of_pos hn0 _
    have h4 := hN.floor
    have h5 : Wp s(x, y) = Wc s(⟨x, hQP x hx⟩, ⟨y, hQP y hy⟩) :=
      liftW_mk Wc ⟨x, hQP x hx⟩ ⟨y, hQP y hy⟩
    rw [h5]
    intro h6
    linarith
  set Prot := U.filter fun x => ¬ d.touched ω x with hProt
  set A : V n → Finset (V n) := fun x => univ.filter fun y =>
    y ∈ Prot ∧ (∃ i, y = fl i x ∧ Detour M (some s) i x) ∧ ¬ Chord s P Z S' x y with hAdef
  have hProtQ : ∀ v ∈ Prot, deg Q v ≤ 1 := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    have h3 : ¬ d.sel ω v := fun h' => h2 (Or.inl h')
    rw [hQdeg, if_neg h3, add_zero]
    exact (c.hS.active_marked c.hM h1).deg_le_one
  have hAmem : ∀ x i, Detour M (some s) i x → fl i x ∈ Prot → ¬ Chord s P Z S' x (fl i x) →
      fl i x ∈ A x := fun x i h1 h2 h3 =>
    mem_filter.2 ⟨mem_univ _, h2, ⟨i, rfl, h1⟩, h3⟩
  have hPr : ∀ z, z ∈ U → ¬ d.touched ω z → z ∈ Prot := fun z h1 h2 => mem_filter.2 ⟨h1, h2⟩
  have hPrU : ∀ z ∈ Prot, z ∈ U := fun z hz => (mem_filter.1 hz).1
  have hnm : ∀ x y, x ∈ Prot → y ∈ Prot → ¬ Chord s P Z S' x y := fun x y hx hy h' =>
    c.chord_not_marked hadm h' (hPrU x hx) (hPrU y hy)
  have hsplit : ∀ x y, deg Q x ≤ 1 → deg Q y ≤ 1 → Wp s(x, y) ≠ 0 →
      splitW Q Wp s((x, false), (y, false)) ≠ 0 := by
    intro x y hx hy h'
    have h1 : 1 ≤ wdeg Wp x := by
      rw [hWpdeg]; have : (deg Q x : ℝ) ≤ 1 := by exact_mod_cast hx
      linarith
    have h2 : 1 ≤ wdeg Wp y := by
      rw [hWpdeg]; have : (deg Q y : ℝ) ≤ 1 := by exact_mod_cast hy
      linarith
    rw [splitW_mk, if_pos ⟨by unfold Active; simpa using hx, by unfold Active; simpa using hy⟩]
    exact div_ne_zero h' (mul_pos (by linarith) (by linarith)).ne'
  have hlinkP : ∀ x y, x ∈ Prot → y ∈ Prot → s(x, y) ∈ freeHor M (some s) →
      splitW Q Wp s((x, false), (y, false)) ≠ 0 := fun x y hx hy he =>
    hsplit x y (hProtQ x hx) (hProtQ y hy)
      (hlink x y he (hnm x y hx hy) (Or.inl (hPrU x hx)) (hProtQ x hx) (hProtQ y hy))
  have hpdeg : ∀ v, deg Q v ≤ 1 → 1 ≤ wdeg Wp v ∧ wdeg Wp v ≤ 2 := fun v hv => by
    have h1 : (deg Q v : ℝ) ≤ 1 := by exact_mod_cast hv
    have h2 : (0 : ℝ) ≤ deg Q v := Nat.cast_nonneg _
    rw [hWpdeg]; constructor <;> linarith
  have htouchM : ∀ v w, s(v, w) ∈ M → ¬ d.touched ω v → ¬ d.touched ω w := by
    intro v w hvw hv h'
    refine hv ?_
    rcases h' with h' | ⟨u, hu, h'⟩
    · exact Or.inr ⟨w, hvw, h'⟩
    · have h1 : u = v := by
        rw [Sym2.eq_swap] at hvw
        have h2 := eq_of_deg_le_one (c.hM w) hu hvw (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        exact Sym2.congr_right.1 h2
      exact Or.inl (h1 ▸ h')
  have hcomp : ∀ v ∈ Prot, ∀ w, Reach Q v w → w = v ∨ s(v, w) ∈ M := by
    intro v hv w hr
    obtain ⟨hvU, hvt⟩ := mem_filter.1 hv
    have hr' : Reach (QS s P S'') v w := hr
    rcases c.reachQ hadm'' hr' with h1 | ⟨u, hu, h1, -⟩
    · exact block_marked c.hM hvU (c.hS.block _ _ h1)
    exfalso
    have key : ∀ u', d.sel ω u' → Reach P v u' → False := by
      intro u' hs hru
      rcases block_marked c.hM hvU (c.hS.block _ _ hru) with h2 | h2
      · exact hvt (Or.inl (h2 ▸ hs))
      · exact hvt (Or.inr ⟨u', h2, hs⟩)
    have hsu := (hS''mem u).1 hu
    rcases h1 with h1 | h1
    · exact key u hsu h1
    · exact key _ ((hselfl ω u).2 hsu) h1
  have hq12 : (24 : ℝ) ≤ q7 := hbig
  have hcount1 : ∀ x, q7 / 4 ≤ (((L1 M s U x).filter fun i => ¬ d.touched ω (fl i x)).filter
      fun i => ¬ Chord s P Z S' x (fl i x)).card := by
    intro x
    have h1 := hg1 ω hω x
    set T := (L1 M s U x).filter fun i => ¬ d.touched ω (fl i x) with hT
    have h2 := card_filter_add_card_filter_not (s := T) (fun i => Chord s P Z S' x (fl i x))
    have h3 := hchordbound x T _ (hinj x)
    have h4 : T.card ≤ (T.filter fun i => ¬ Chord s P Z S' x (fl i x)).card + 1 := by omega
    have h5 : (T.card : ℝ) ≤ (T.filter fun i => ¬ Chord s P Z S' x (fl i x)).card + 1 := by
      exact_mod_cast h4
    linarith
  have hcount2 : ∀ i x, GoodPair M (some s) i x → q7 / 4 ≤
      (((L2 M s U i x).filter fun j => ¬ d.touched ω (fl j x) ∧
        ¬ d.touched ω (fl i (fl j x))).filter fun j => ¬ (Chord s P Z S' x (fl j x) ∨
          Chord s P Z S' (fl i x) (fl j (fl i x)))).card := by
    intro i x hg'
    have h1 := hg2 ω hω i x hg'
    set T := (L2 M s U i x).filter fun j => ¬ d.touched ω (fl j x) ∧
      ¬ d.touched ω (fl i (fl j x)) with hT
    have h2 := card_filter_add_card_filter_not (s := T)
      (fun j => Chord s P Z S' x (fl j x) ∨ Chord s P Z S' (fl i x) (fl j (fl i x)))
    have h3 := hchordbound x T _ (hinj x)
    have h3' := hchordbound (fl i x) T _ (hinj (fl i x))
    have h6 : (T.filter fun j => Chord s P Z S' x (fl j x) ∨
        Chord s P Z S' (fl i x) (fl j (fl i x))).card ≤ 2 := by
      rw [filter_or]; exact (card_union_le _ _).trans (by omega)
    have h4 : T.card ≤ (T.filter fun j => ¬ (Chord s P Z S' x (fl j x) ∨
        Chord s P Z S' (fl i x) (fl j (fl i x)))).card + 2 := by omega
    have h5 : (T.card : ℝ) ≤ (T.filter fun j => ¬ (Chord s P Z S' x (fl j x) ∨
        Chord s P Z S' (fl i x) (fl j (fl i x)))).card + 2 := by exact_mod_cast h4
    linarith
  refine ⟨D, splitW Q Wp, Prot, fun _ => false, A, fun e' he' => ?_, ?_, fun κ hκ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_DS.1 he'
    have h1 := c.free_of_Z (hadm''.cand x hx)
    unfold freeVert
    exact mem_filter.2 ⟨h1, s, rfl, x, rfl⟩
  · refine
      { sub := fun e' he' => mem_union_left _ (c.hS.sub he'), le := c.QS_le hadm'',
        forest := hQforest, nonneg := ?_, link := ?_, deg_one := ?_, max_le := ?_, floor := ?_,
        prot_active := fun v hv => by unfold Active; simpa using hProtQ v hv,
        prot_piece := ?_, prot_pair := ?_, A_sub := ?_, A_card := ?_, A_link := ?_, list2 := ?_,
        list3 := ?_, list4 := ?_ }
    · intro e'
      induction e' using Sym2.ind with
      | h p q =>
        rw [splitW_mk]
        split_ifs
        · exact div_nonneg (hWpnn _) (mul_nonneg (hWpw.wdeg_nonneg _) (hWpw.wdeg_nonneg _))
        · exact le_rfl
    · intro p q hpq
      rw [splitW_mk] at hpq
      split_ifs at hpq with hact'
      swap
      · exact absurd rfl hpq
      have h1 : Wp s(p.1, q.1) ≠ 0 := fun h' => hpq (by rw [h', zero_div])
      obtain ⟨hY0, hx, hy⟩ := hWpne _ _ h1
      have h2 := hL.supp _ hY0
      have h3 := c.Z_of_hz h2
      have h4 : ¬ IsDir s s(p.1, q.1) := fun h' => h2 (by unfold hz; rw [if_pos h'])
      refine ⟨hact'.1, hact'.2, ?_, fun hs => ?_⟩
      · unfold freeHor
        exact mem_filter.2 ⟨c.free_of_Z h3, fun t ht => by cases ht; exact h4⟩
      · have hch : Chord s P Z S'' p.1 q.1 := ⟨c.ne_of_Z h3, hx, hy, hs.2.2.2, h2⟩
        exact hY0 (hL.chord _ _ (c.chord_mono hadm hadm'' hS''S' hch))
    · intro p hp
      exact splitW_one hWpw hQforest.2.1 hWpdeg hp
    · intro e'
      induction e' using Sym2.ind with
      | h p q =>
        rw [splitW_mk]
        split_ifs with hact'
        swap
        · exact Real.rpow_nonneg hn0.le _
        have e1 := (hpdeg _ hact'.1.deg_le_one).1
        have e2 := (hpdeg _ hact'.2.deg_le_one).1
        rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
        have h1 : Wp s(p.1, q.1) ≤ (n : ℝ) ^ (-(a / 2)) := by
          by_cases h0' : Wp s(p.1, q.1) = 0
          · rw [h0']; exact Real.rpow_nonneg hn0.le _
          obtain ⟨u, v, hu, hv, -⟩ := liftW_ne h0'
          rw [← hu, ← hv, hWp, liftW_mk]
          have h2 := (hbounds u v).2
          have h3 : Sys.Z ω s(u, v) ≤ 32 * (n : ℝ) ^ (-e) := by
            change Yα s(u, v) * (el u ω * el v ω) / cc s(u, v) ≤ _
            by_cases hY0 : Yα s(u, v) = 0
            · rw [hY0, zero_mul, zero_div]
              exact mul_nonneg (by norm_num) (Real.rpow_nonneg hn0.le _)
            have hcc1 : 1 ≤ cc s(u, v) := by rw [hccmk u v hY0]; exact hccge u v hY0
            have h4 : Yα s(u, v) ≤ (n : ℝ) ^ (-e) * 2 := by
              refine (hL.trans u.1 v.1).trans (mul_le_mul_of_nonneg_left ?_
                (Real.rpow_nonneg hn0.le _))
              rw [hL.deg]
              have := bet_le P u.1
              have := (hvw u.1).1
              linarith
            have h5 : el u ω * el v ω ≤ 16 :=
              (mul_le_mul (hel4 u ω) (hel4 v ω) (hel0 v ω) (by norm_num)).trans_eq (by norm_num)
            have h6 := mul_le_mul h4 h5 (mul_nonneg (hel0 u ω) (hel0 v ω))
              (mul_nonneg (Real.rpow_nonneg hn0.le _) (by norm_num))
            refine (div_le_self (mul_nonneg (hY.nonneg _)
              (mul_nonneg (hel0 u ω) (hel0 v ω))) hcc1).trans (h6.trans_eq (by ring))
          have := hN.maxw
          linarith
        refine h1.trans (le_mul_of_one_le_right (Real.rpow_nonneg hn0.le _) ?_)
        have := mul_le_mul e1 e2 (by norm_num) (by linarith)
        linarith
    · intro e' he'
      induction e' using Sym2.ind with
      | h p q =>
        rw [splitW_mk] at he' ⊢
        split_ifs at he' ⊢ with hact'
        swap
        · exact absurd rfl he'
        have h1 : Wp s(p.1, q.1) ≠ 0 := fun h' => he' (by rw [h', zero_div])
        obtain ⟨hY0, hx, hy⟩ := hWpne _ _ h1
        have h3 := c.Z_of_hz (hL.supp _ hY0)
        have hhz := hL.supp _ hY0
        have hnd : ¬ IsDir s s(p.1, q.1) := fun h' => hhz (by unfold hz; rw [if_pos h'])
        have hfree : s(p.1, q.1) ∈ freeHor M (some s) := by
          unfold freeHor
          exact mem_filter.2 ⟨c.free_of_Z h3, fun t ht => by cases ht; exact hnd⟩
        have hnc : ¬ Chord s P Z S' p.1 q.1 := fun h' => hY0 (hL.chord _ _ h')
        have hZf : (n : ℝ) ^ (-B) ≤ Z s(p.1, q.1) :=
          c.hS.floor _ _ (c.free_of_Z h3) (c.block_of_Z h3) (hQP _ hx) (hQP _ hy)
        set u : α := ⟨p.1, hQP _ hx⟩ with hu
        set v : α := ⟨q.1, hQP _ hy⟩ with hv
        have hhzZ : hz s Z s(p.1, q.1) = Z s(p.1, q.1) := by unfold hz; rw [if_neg hnd]
        have hYlow : θ * (n : ℝ) ^ (-B) ≤ Yα s(u, v) := by
          have h4 := hL.low p.1 q.1 hhz hnc
          rw [hhzZ] at h4
          exact (mul_le_mul_of_nonneg_left hZf hθ).trans h4
        have hW0 : θ * (n : ℝ) ^ (-B) / 128 ≤ Wp s(p.1, q.1) := by
          have h5 : Wp s(p.1, q.1) = Wc s(u, v) := liftW_mk Wc u v
          have h2 := (hbounds u v).1
          have h4 : θ * (n : ℝ) ^ (-B) / 64 ≤ Sys.Z ω s(u, v) := by
            have hY0' : Yα s(u, v) ≠ 0 := hY0
            have hcc1 : 1 ≤ cc s(u, v) := by rw [hccmk u v hY0']; exact hccge u v hY0'
            have hcc2 := hcc16 u v hY0'
            have hel2 : ∀ w : α, deg Q w.1 ≤ 1 → 1 / 2 ≤ el w ω := by
              intro w hw
              have h6 : wdeg Yα w ≤ 2 := by
                rw [hrdeg]
                have := bet_le P w.1
                have := (hvw w.1).1
                linarith
              have h7 := hQD1 w.1 hw
              simp only [hel]
              rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) (hr w))]
              linarith
            change _ ≤ Yα s(u, v) * (el u ω * el v ω) / cc s(u, v)
            rw [le_div_iff₀ (by linarith)]
            have h64 : 0 ≤ θ * (n : ℝ) ^ (-B) := mul_nonneg hθ (Real.rpow_nonneg hn0.le _)
            have h6 := mul_le_mul (hel2 u hx) (hel2 v hy) (by norm_num) (hel0 u ω)
            have h7 := mul_le_mul hYlow h6 (by norm_num) (hY.nonneg _ : 0 ≤ Yα s(u, v))
            have h8 := mul_le_mul_of_nonneg_left hcc2
              (div_nonneg h64 (by norm_num : (0 : ℝ) ≤ 64))
            linarith
          rw [h5]; linarith
        have e3 := hpdeg _ hx
        have e4 := hpdeg _ hy
        rw [le_div_iff₀ (mul_pos (by linarith [e3.1]) (by linarith [e4.1]))]
        have h5 : wdeg Wp p.1 * wdeg Wp q.1 ≤ 4 :=
          (mul_le_mul e3.2 e4.2 (by linarith [e4.1]) (by norm_num)).trans_eq (by norm_num)
        have h6 := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hn0.le (-(B + 1)))
        have h7 := hN.minw
        linarith
    · intro p q hpq hpP
      rcases hcomp _ hpP _ hpq.2.2.2 with h' | h'
      · rw [h']; exact hpP
      · obtain ⟨h1, h2⟩ := mem_filter.1 hpP
        exact mem_filter.2 ⟨marked_partner c.hM h1 h', htouchM _ _ h' h2⟩
    · intro v hv v' _ hne _ hr'
      exact (hcomp v hv v' hr').resolve_left fun h' => hne h'.symm
    · intro x y hy
      obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hy
      exact ⟨h1, h2⟩
    · intro x
      refine le_trans (le_of_eq (by rw [hq7]; ring)) ((hcount1 x).trans (Nat.cast_le.2 ?_))
      refine card_le_card_of_injOn (fun i => fl i x) (fun i hi => ?_) (hinj x).injOn
      obtain ⟨hi1, hch⟩ := mem_filter.1 (mem_coe.1 hi)
      obtain ⟨hi2, ht⟩ := mem_filter.1 hi1
      obtain ⟨hdet, hiU⟩ := m1 x i hi2
      exact mem_coe.2 (hAmem x i hdet (hPr _ hiU ht) hch)
    · intro p hp y hy
      obtain ⟨-, hyP, ⟨i, rfl, hdet⟩, hch⟩ := mem_filter.1 hy
      have he : s(p.1, fl i p.1) ∈ freeHor M (some s) := mem_freeHor_mk.2 ⟨hdet.2.1, hdet.1⟩
      have h1 := hlink p.1 (fl i p.1) he hch (Or.inr (hPrU _ hyP)) hp.deg_le_one (hProtQ _ hyP)
      have h2 := (hpdeg _ hp.deg_le_one).1
      have h3 := (hpdeg _ (hProtQ _ hyP)).1
      rw [splitW_mk, if_pos ⟨hp, by unfold Active; simpa using hProtQ _ hyP⟩]
      exact div_ne_zero h1 (mul_pos (by linarith) (by linarith)).ne'
    · intro i x hg'
      refine le_trans (le_of_eq (by rw [hq7]; ring)) ((hcount2 i x hg').trans (Nat.cast_le.2
        (card_le_card fun j hj => ?_)))
      obtain ⟨hj1, hch⟩ := mem_filter.1 hj
      obtain ⟨hj2, ht1, ht2⟩ := mem_filter.1 hj1
      obtain ⟨hl, hU1, hU2⟩ := m2 i x j hj2
      push Not at hch
      obtain ⟨-, d1, d2, hfr⟩ := mem_list2.1 hl
      have p1 := hPr _ hU1 ht1
      have p2 := hPr _ hU2 ht2
      refine mem_filter.2 ⟨hl, hAmem x j d1 p1 hch.1, ?_,
        hlinkP _ _ p1 p2 (mem_freeHor_mk.2 ⟨hfr, hg'.1⟩)⟩
      rw [fl_comm i j]
      exact hAmem (fl i x) j d2 (by rwa [fl_comm j i]) hch.2
    · intro x i i' hne hA hA'
      have hdet : ∀ k, fl k x ∈ A x → Detour M (some s) k x := by
        intro k hk
        obtain ⟨-, -, ⟨k', hk', h1⟩, -⟩ := mem_filter.1 hk
        rwa [fl_inj hk']
      have h1 := hg3 ω hω x i i' hne (hdet i hA) (hdet i' hA')
      refine le_trans (le_of_eq (by rw [hq7]; ring)) (le_trans (by linarith : q7 / 4 ≤ q7 / 2)
        (h1.trans (Nat.cast_le.2 (card_le_card fun j hj => ?_))))
      obtain ⟨hj1, ht1, ht2, ht3⟩ := mem_filter.1 hj
      obtain ⟨hl, hU1, hU2, hU3⟩ := m3 x i i' j hj1
      obtain ⟨hjh, -, -, e1, e2, e3, e4⟩ := mem_list3.1 hl
      have p1 := hPr _ hU1 ht1
      have p2 := hPr _ hU2 ht2
      have p3 := hPr _ hU3 ht3
      have pa : fl i x ∈ Prot := (mem_filter.1 hA).2.1
      have pb : fl i' x ∈ Prot := (mem_filter.1 hA').2.1
      have hor : ∀ u v, s(u, v) ∈ freeE M → u s = v s → u ≠ v → s(u, v) ∈ freeHor M (some s) := by
        intro u v h2 h3 h4
        unfold freeHor
        refine mem_filter.2 ⟨h2, fun t ht hd => ?_⟩
        cases ht
        obtain ⟨w, hw⟩ := hd
        have h5 : (RuskeySavage.flip s w) s = !w s := fl_at s w
        have h6 : ∀ b : Bool, b ≠ !b := by decide
        rcases Sym2.eq_iff.1 hw with ⟨e1', e2'⟩ | ⟨e1', e2'⟩
        · rw [e1', e2', h5] at h3; exact h6 _ h3
        · rw [e1', e2', h5] at h3; exact h6 _ h3.symm
      have hsame : ∀ (k : Fin n) (w : V n), k ∈ hdirs (some s) → fl k w s = w s := by
        intro k w hk
        exact regBit_fl (o := some s) hk w
      have hjh' : j ∈ hdirs (some s) := hjh
      have hii : i ∈ hdirs (some s) := (hdet i hA).1
      have hii' : i' ∈ hdirs (some s) := (hdet i' hA').1
      have hne' : ∀ u v : V n, s(u, v) ∈ freeE M → u ≠ v := fun u v h2 h3 => by
        have := (mem_freeE.1 h2).1
        rw [h3] at this
        exact SimpleGraph.irrefl _ ((mem_edgeSet _).1 this)
      have mk : ∀ u v, u ∈ Prot → v ∈ Prot → s(u, v) ∈ freeE M → u s = v s →
          splitW Q Wp s((u, false), (v, false)) ≠ 0 := fun u v hu hv h2 h3 =>
        hlinkP u v hu hv (hor u v h2 h3 (hne' u v h2))
      refine mem_filter.2 ⟨hl, ⟨p1, p2, p3⟩, mk _ _ pa p1 e1 ?_, mk _ _ p1 p2 e2 ?_,
        mk _ _ p2 p3 e3 ?_, mk _ _ p3 pb e4 ?_⟩
      · rw [hsame j _ hjh']
      · rw [hsame j _ hjh', hsame i _ hii, hsame j _ hjh']
      · rw [hsame j _ hjh', hsame j _ hjh', hsame i' _ hii']
      · rw [hsame j _ hjh']
    · intro j i hi
      have h1 := hg4 ω hω j i hi
      have h0' : (0 : ℝ) ≤ cm * regSize (some s) * (n : ℝ) ^ (-(1 / 5) : ℝ) :=
        mul_nonneg (mul_nonneg hcm.le (Nat.cast_nonneg _)) (Real.rpow_nonneg hn0.le _)
      refine le_trans (le_of_eq (by ring : _ = cm * regSize (some s) * (n : ℝ) ^ (-(1 / 5) : ℝ) / 4))
        (le_trans (by linarith) (h1.trans (Nat.cast_le.2 (card_le_card fun x hx => ?_))))
      obtain ⟨hx1, ht1, ht2⟩ := mem_filter.1 hx
      obtain ⟨hl, hU1, hU2⟩ := m4 j i x hx1
      have p1 := hPr _ hU1 ht1
      have p2 := hPr _ hU2 ht2
      exact mem_filter.2 ⟨hl, p1, p2,
        hlinkP _ _ p1 p2 (mem_freeHor_mk.2 ⟨(mem_list4.1 hl).2.2, hi⟩)⟩
  · obtain ⟨hks, hk0, hsubU, hM1, hM2⟩ := hMk.two_couple s rfl κ hκ
    set v := κ.1 with hv
    set k := κ.2 with hk
    have hkd : k ∈ hdirs (some s) := mem_filter.2 ⟨mem_univ _, fun h' => hks (Option.some.inj h').symm⟩
    have hmem : ∀ z, z ∈ couplePos s κ → s(z, fl s z) ∈ M → z ∈ Prot := by
      intro z hz hzM
      have hzU := hsubU hz
      have hnsel : ∀ w, s(w, fl s w) ∈ M → ¬ d.sel ω w := by
        intro w hw h'
        have h1 := hadm''.cand w ((hS''mem w).2 h')
        exact (mem_freeE.1 (c.free_of_Z h1)).2 hw
      refine hPr z hzU fun h' => ?_
      rcases h' with h' | ⟨w, hw, h'⟩
      · exact hnsel z hzM h'
      have hwz : w = fl s z := by
        have h2 := eq_of_deg_le_one (c.hM z) hw hzM (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        exact Sym2.congr_right.1 h2
      refine hnsel w ?_ h'
      rw [hwz, fl_fl', Sym2.eq_swap]; exact hzM
    have pos1 : v ∈ couplePos s κ := by simp [couplePos, hv]
    have pos2 : fl s v ∈ couplePos s κ := by simp [couplePos, hv]
    have pos3 : fl k v ∈ couplePos s κ := by simp [couplePos, hv, hk]
    have pos4 : fl s (fl k v) ∈ couplePos s κ := by simp [couplePos, hv, hk]
    have p1 := hmem v pos1 hM1
    have p2 := hmem (fl s v) pos2 (by rw [fl_fl', Sym2.eq_swap]; exact hM1)
    have p3 := hmem (fl k v) pos3 hM2
    have p4 := hmem (fl s (fl k v)) pos4 (by rw [fl_fl', Sym2.eq_swap]; exact hM2)
    have hfree : ∀ w, s(w, fl s w) ∈ M → s(w, fl k w) ∈ freeHor M (some s) := by
      intro w hw
      refine mem_freeHor_mk.2 ⟨mem_freeE.2 ⟨adj_iff_flip.2 ⟨k, rfl⟩, fun h' => ?_⟩, hkd⟩
      have h2 := eq_of_deg_le_one (c.hM w) h' hw (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      exact hks (fl_inj (Sym2.congr_right.1 h2))
    refine ⟨fun z hz => ?_, hlinkP _ _ p1 p3 (hfree v hM1), ?_⟩
    · simp only [couplePos, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [p1, p2, p3, p4]
    · have h1 := hfree (fl s v) (by rw [fl_fl', Sym2.eq_swap]; exact hM1)
      rw [fl_comm k s] at h1
      exact hlinkP _ _ p2 p4 h1

end Combined.Proofs.Cr
