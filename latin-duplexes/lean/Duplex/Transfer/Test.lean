module

public import Duplex.Transfer.Plane
public import Duplex.Transfer.Output

@[expose] public section

/-!
# The short tests

For a short integer combination of the list, the sums of the remaining degrees and of the weights differ by at most one eighth of a turn.
The combination is small on the whole domain, hence its phase is read on the signatures, and the patch preserves the signatures.
-/

namespace Duplex.Transfer
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Duplex.Signature Scales

noncomputable section

variable {n : ℕ} {L : Square n}

/-- Membership, for all instances of decidability. -/
theorem mem_part {α : Type} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := mem_filter

/-- **The sum of a member of the plane at a letter**, by the charge of the letter. -/
theorem sum_le_charge {E : Exps} {η Q c v s : ℝ} {J : ℕ} {W : Layer n E η Q c v J s} (b : Basis W) {z : Cell n → ℝ}
    (hz : z ∈ W.space) (x : Letter n) :
    ∑ e ∈ W.F.C with x ∈ latin W.F.L e, |z e| ≤ 3 * qnorm W.F.L W.F.C z * b.charge x := by
  rw [← b.span] at hz
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  set q := qnorm W.F.L W.F.C (∑ i, a i • W.F.sect (icomb W.δ W.p (b.a i)))
  have h1 (j : Fin b.d) : |a j| * b.t j ≤ 3 * q := b.coef a j
  calc _ ≤ ∑ e ∈ W.F.C with x ∈ latin W.F.L e, ∑ j, |a j| * |b.z j e| := sum_le_sum fun e _ => by
        rw [Finset.sum_apply]
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => ?_)
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        rfl
    _ = ∑ j, |a j| * b.t j * ((b.t j)⁻¹ * ∑ e ∈ W.F.C with x ∈ latin W.F.L e, |b.z j e|) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        have h2 := (b.t_pos j).ne'
        rw [← mul_sum]
        field_simp
    _ ≤ ∑ j, 3 * q * ((b.t j)⁻¹ * ∑ e ∈ W.F.C with x ∈ latin W.F.L e, |b.z j e|) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (h1 j) (mul_nonneg (inv_nonneg.mpr (b.t_pos j).le) (sum_nonneg fun _ _ => abs_nonneg _))
    _ = _ := by rw [← mul_sum, Basis.charge]

/-- A member of the plane is its own section: its norm one. -/
theorem norm_of_plane {E : Exps} {η Q c v s : ℝ} {J : ℕ} (W : Layer n E η Q c v J s) {z : Cell n → ℝ} (hz : z ∈ W.space) :
    norm₁ W.F.C z ≤ n ^ᵣ (v + η) * qnorm W.F.L W.F.C z := by
  have h1 := W.stage.sect_one z
  rwa [W.stage.valid.sect_plane hz] at h1

variable {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} (O : Selection.Output K hL E η Q J h F₀ I) (b : Basis O.layers.last)
  (hQ : E.top + 1000 ≤ Q) {f : Cell n} {T : Finset (Cell n)}

/-- The patch of a centre, for the grid of the signatures. -/
def Patched (f : Cell n) (T : Finset (Cell n)) : Prop :=
  Patch.IsPatch (Layers.grid b hQ).site (lost L (dom K O.last) f) E n O.sel.m T

theorem last_dom : O.sel.dom O.sel.m = dom K O.last := by
  rw [← O.layers.dom O.sel.m le_rfl, O.frame_eq, frame_C]

/-- The cells replaced by the patch, in the form of the demands of the centre. -/
theorem request_lost (g : Exchange.Grid O.sel b.G) (kept : Finset (Cell n)) : (g.request f kept).O = lost L (dom K O.last) f := by
  ext e
  have h1 : e ∈ (g.request f kept).O ↔ e ∉ O.sel.dom O.sel.m ∧ ¬ Disjoint (latin L e) (latin L f) := by
    exact mem_part.trans (and_iff_right (mem_univ _))
  rw [h1, last_dom, lost, mem_filter]
  exact (and_iff_right (mem_univ _)).symm

variable {O b hQ}

namespace Patched

variable (hT : Patched O b hQ f T)
include hT

theorem deg_eq (v : Letter n) : (Layers.grid b hQ).site.deg T v = deg L T v := by
  unfold Patch.Site.deg deg
  congr 1
  ext e
  rw [mem_part, mem_filter]
  rfl

theorem few : (#(full L O.last.X T) : ℝ) ≤ n ^ᵣ (E.s O.sel.m - E.b / 10) := by
  refine le_trans (Nat.cast_le.mpr (card_le_card fun v hv => ?_)) hT.full
  obtain ⟨h1, h2⟩ := mem_full.mp hv
  refine mem_part.mpr ⟨mem_univ _, ?_, (hT.deg_eq v).trans h2⟩
  change v ∉ O.sel.Xs
  rwa [O.X_eq]

theorem hole (H : Setting K E η Q J h) : Hole L O.last.X T where
  deg_le v := (hT.deg_eq v).symm.trans_le (hT.deg_le v)
  deg_X v hv := (hT.deg_eq v).symm.trans (hT.deg_X v (by change v ∈ O.sel.Xs; rwa [O.X_eq]))
  card := hT.card
  few := hT.few.trans (H.large.mono (by have := E.s_le O.sel.m; expo E))

theorem charge_le : ∑ x ∈ touched L O.last.X T, b.charge x ≤ n ^ᵣ (-(E.b / 30)) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => b.charge_nonneg v)
    (hT.charge.trans_eq (by rw [neg_div]))
  obtain ⟨h1, h2⟩ := mem_touched.mp hv
  refine mem_part.mpr ⟨mem_univ _, ?_, h2.trans_eq (hT.deg_eq v).symm⟩
  change v ∉ O.sel.Xs
  rwa [O.X_eq]

theorem disj : Disjoint T (dom K O.last) := by
  rw [← last_dom]
  exact disjoint_left.mpr fun e h1 h2 => disjoint_left.mp hT.disjoint h1 h2

theorem signature_mem : ∑ e ∈ T, cellSum (latin L) b.sig e - ∑ e ∈ lost L (dom K O.last) f, cellSum (latin L) b.sig e ∈
    (Layers.grid b hQ).gauge.ball (n ^ᵣ (-1 - E.b / 30)) := hT.signature

end Patched

/-- **The short tests are almost integers.** -/
theorem short_test (H : Setting K E η Q J h) (hf : f ∈ O.last.F) (hT : Patched O b hQ f T) {p : Cell n → ℝ}
    (hp : ∀ z ∈ O.final.space, |∑ e ∈ dom K O.last, (phi L f e - p e) * z e| ≤
      n ^ᵣ (-1 - E.b / 40) * qnorm L (dom K O.last) z) (a : Fin O.final.p → ℤ)
    (ha : qnorm L (trim L (dom K O.last) (full L O.last.X T)) (icomb O.final.δ O.final.p a) < n ^ᵣ (1 + E.γ) / 4) :
    ‖∑ i, a i • (∑ v, cap L T v • O.final.F.corr (O.final.φ i) (O.final.δ i) v -
      ((∑ e ∈ dom K O.last, p e * O.final.F.sect (O.final.δ i) e : ℝ) : UnitAddCircle))‖ ≤ 1 / 8 := by
  have hη := H.margin
  have hη0 := H.eta
  have hn := H.large
  set F := O.final.F with hFdef
  have hF : F = frame K O.last := O.frame_eq
  have hFL : F.L = L := by rw [hF, frame_L]
  have hFC : F.C = dom K O.last := by rw [hF, frame_C]
  set B := n ^ᵣ (1 + E.γ) with hB
  have hB0 : 0 < B := hn.pos _
  set d := qnorm L (dom K O.last) (icomb O.final.δ O.final.p a) with hd
  have hd1 : d ≤ B := by
    have h1 : d ≤ 2 * qnorm L (trim L (dom K O.last) (full L O.last.X T)) (icomb O.final.δ O.final.p a) :=
      O.resist _ hT.few fun i => (a i : ℝ)
    linarith
  have hd' : qnorm F.L F.C (icomb O.final.δ O.final.p a) = d := by rw [hFL, hFC]
  -- the phase of the combination, and its lift
  let θ : Phase n := ∑ i, a i • F.corr (O.final.φ i) (O.final.δ i)
  let z : Cell n → ℝ := ∑ i, (a i : ℝ) • F.sect (O.final.δ i)
  have hz : z = F.sect (icomb O.final.δ O.final.p a) := by
    rw [icomb_apply, map_sum]
    exact sum_congr rfl fun i _ => (map_smul _ _ _).symm
  have hlift : IsLift L (dom K O.last) θ z := by
    have h1 : IsLift F.L F.C θ z := IsLift.comb univ
      (θ := fun i : Fin O.final.p => F.corr (O.final.φ i) (O.final.δ i)) (z := fun i => F.sect (O.final.δ i))
      (fun i _ => O.final.stage.valid.corr_lift (O.final.stage.isLift i i.2)) a
    rwa [hFL, hFC] at h1
  have hmem : z ∈ O.final.space := by
    rw [hz]
    exact Frame.sect_mem_plane (hd'.trans_le hd1)
  have hqz : qnorm L (dom K O.last) z = d := by
    have h1 := Frame.qnorm_sect (F := F) (icomb O.final.δ O.final.p a)
    rwa [← hz, hFL, hFC] at h1
  have h1 : ∑ i, a i • (∑ v, cap L T v • F.corr (O.final.φ i) (O.final.δ i) v -
      ((∑ e ∈ dom K O.last, p e * F.sect (O.final.δ i) e : ℝ) : UnitAddCircle)) =
      ∑ v, cap L T v • θ v - ((∑ e ∈ dom K O.last, p e * z e : ℝ) : UnitAddCircle) := by
    simp only [smul_sub, sum_sub_distrib]
    congr 1
    · simp only [smul_sum, θ, Finset.sum_apply, Pi.smul_apply]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => smul_comm _ _ _
    · have h2 : ∑ e ∈ dom K O.last, p e * z e = ∑ i, (a i : ℝ) * ∑ e ∈ dom K O.last, p e * F.sect (O.final.δ i) e := by
        simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by ring
      rw [h2, coe_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  have hfm : f ∈ dom K O.last := main_sub_dom (O.sizes.centre_main H hf)
  rw [h1, sum_cap_smul hL (fun v => (hT.hole H).deg_le v) hfm hlift p]
  -- the difference of the weights
  have h2 : ‖((∑ e ∈ dom K O.last, (phi L f e - p e) * z e : ℝ) : UnitAddCircle)‖ ≤ 1 / 16 := by
    refine (norm_coe_le _).trans ((hp z hmem).trans ?_)
    rw [hqz, show (1 / 16 : ℝ) = (16 : ℝ)⁻¹ by norm_num]
    refine (hn.le_mul (c := E.γ - E.b / 40) le_rfl hd1 (apply_nonneg _ _) (by linarith)).trans ?_
    exact hn.le_inv_const (by linarith [H.Q_large]) (by norm_num) (by expo E)
  -- the difference of the signatures
  obtain ⟨χ, k, γ, h3, h4, h5⟩ := Layers.exists_read_word b a (hd'.trans_le hd1)
  have h6 : ∑ e ∈ lost L (dom K O.last) f, cellSum (latin L) θ e - ∑ e ∈ T, cellSum (latin L) θ e =
      -b.chr χ k (∑ e ∈ T, cellSum (latin L) b.sig e - ∑ e ∈ lost L (dom K O.last) f, cellSum (latin L) b.sig e) := by
    rw [← sum_read (X := O.last.X) (b.chr χ k) h3 (fun v hv => ?_) (fun v hv => ⟨?_, ?_⟩) fun v hv => ?_, neg_sub]
    · rw [← h5 v (by rwa [O.X_eq])]
      simp only [θ, Finset.sum_apply, Pi.smul_apply]
      rfl
    · simp only [θ, Finset.sum_apply, Pi.smul_apply]
      refine sum_eq_zero fun i _ => ?_
      rw [Frame.corr_off, smul_zero]
      rw [hF, frame_act, frame_sup, live_union]
      exact not_not.mpr hv
    · exact Layers.sig_X b (by rwa [O.X_eq])
    · rw [(hT.hole H).deg_X v hv, deg_lost hL hfm fun e he h7 => dom_letter he h7 hv]
  have h7 : ‖∑ e ∈ lost L (dom K O.last) f, cellSum (latin L) θ e - ∑ e ∈ T, cellSum (latin L) θ e‖ ≤ 1 / 16 := by
    rw [h6, norm_neg]
    have h8 := Layers.chr_le b hQ (D := 3 * B) (hn.pos (-1 - E.b / 30)).le (by positivity) hT.signature_mem χ (h := k)
      fun j => (h4 j).trans (by
        have h9 : qnorm O.layers.last.F.L O.layers.last.F.C (icomb O.layers.last.δ O.layers.last.p a) ≤ B := hd'.trans_le hd1
        linarith)
    refine h8.trans ?_
    rw [show 2 * (n ^ᵣ (-1 - E.b / 30) * (3 * B)) = 6 * (n ^ᵣ (-1 - E.b / 30) * B) by ring, hB, hn.mul]
    have h9 := hn.absorb (C := 96) (a := -1 - E.b / 30 + (1 + E.γ)) (b := 0) (by linarith [H.Q_large]) (by expo E)
    rw [Real.rpow_zero] at h9
    linarith
  exact (norm_add_le _ _).trans (by linarith)

end

end Duplex.Transfer
