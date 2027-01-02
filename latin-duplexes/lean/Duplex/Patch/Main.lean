module

public import Duplex.Patch.Bounds
public import Duplex.Patch.Signature

@[expose] public section

/-!
# The cells which replace the cells off the domain

The tasks are realised first, then the roles of `X₀` off all the letters which have been used.
-/

namespace Duplex.Patch
open Finset Scales
open scoped Classical

noncomputable section

variable {V Cell G : Type*} [AddCommGroup G] [Fintype V] [Fintype Cell]
variable {T : Site V Cell G} {D : Request V Cell} {E : Exps} {n m : ℕ} {η Q : ℝ}

/-- **Main result.** The demands of a retained centre are replaced by a set of distinct cells off the domain. -/
theorem exists_patch (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 100 ≤ Q) (hT : T.Valid E n)
    (hD : D.Valid T E n m) (hI : D.Initial T E n) : ∃ P, IsPatch T D.O E n m P := by
  have ht : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  have c0 := hT.c_nonneg
  obtain ⟨J, F⟩ := exists_filling h hη hQ hT hD hI.kept_card
  set P' := D.cells T J
  set W := T.letters J D.tasks
  have hs := E.s_le m
  -- number of cells and of letters
  have hcost : ∑ δ ∈ D.tasks, D.cost E n δ ≤ n ^ᵣ (0.34 + 4 * E.b) := by
    have h1 := cells_le h hη hQ hD 0.34
    rwa [filter_true_of_mem fun δ _ => ?_] at h1
    cases δ with
    | inl q =>
      simp only [Request.stage]
      split_ifs
      · expo E
      · exact E.s_le _
    | inr p => exact E.s_le _
  have hW : (#W : ℝ) ≤ n ^ᵣ 0.35 := (F.letters_card hT Subset.rfl).trans
    (h.le_const_mul (by linarith) hcost (sum_nonneg fun δ _ => cost_nonneg δ) (by expo E))
  have hcard : (#P' : ℝ) ≤ n ^ᵣ (0.34 + 4 * E.b) := by
    refine le_trans ?_ hcost
    have h1 : #P' ≤ ∑ δ ∈ D.tasks, #(J δ) := card_biUnion_le.trans (sum_le_sum_of_subset (D.used_sub T J))
    calc (#P' : ℝ) ≤ ∑ δ ∈ D.tasks, (#(J δ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := sum_le_sum fun δ hδ => F.card δ hδ
  -- the kept demands do not meet the cells of the tasks
  obtain ⟨P₁, hk₁, -, -, -, -, hoff₁, -⟩ := hI.fill ∅ (by simpa using (h.pos _).le) (disjoint_empty_left _) fun _ _ => disjoint_empty_right _
  have hkept : ∀ e ∈ D.kept, Disjoint (T.A e) W := fun e he => by
    refine disjoint_left.mpr fun v hv hvW => ?_
    obtain ⟨δ, hδ, e', he', hv'⟩ := mem_letters.mp hvW
    by_cases ho : v ∈ D.ownT δ
    · cases δ with
      | inl q => exact hD.pivot_init q (mem_need_tasks.mp hδ) v ho e (hI.kept_sub he) hv
      | inr p =>
        obtain ⟨q, hp, -⟩ := mem_place_tasks.mp hδ
        have h1 := hD.place_marks _ _ q hp
        rw [← mem_singleton.mp ho] at h1
        exact (hoff₁ e (hk₁ he) v hv h1.2.1).1 h1.1
    · refine F.guest hδ he' hv' ho ?_
      simp only [Request.base, mem_union]
      exact .inl (.inl (.inl (.inl (mem_biUnion.mpr ⟨e, he, hv⟩))))
  have hWX : Disjoint W T.X₀ := disjoint_left.mpr fun v hv => by
    obtain ⟨δ, hδ, e, he, hv⟩ := mem_letters.mp hv
    exact disjoint_left.mp (F.off_X₀ hD hT hδ he).2 hv
  obtain ⟨P₀, hk, hC, h2, h1, hav, hoff, hP₀, hsig⟩ := hI.fill W hW hWX hkept
  have hdisW : ∀ e ∈ P₀, Disjoint (T.A e) W := fun e he => by
    by_cases hek : e ∈ D.kept
    · exact hkept e hek
    · exact hav e he hek
  have hlet : ∀ {e}, e ∈ P' → ∃ δ ∈ D.tasks, e ∈ J δ := fun he => by
    obtain ⟨δ, hδ, he⟩ := mem_biUnion.mp he
    exact ⟨δ, D.used_sub T J hδ, he⟩
  have hPP : Disjoint P₀ P' := disjoint_left.mpr fun e he he' => by
    obtain ⟨δ, hδ, he'⟩ := hlet he'
    obtain ⟨v, hv⟩ : (T.A e).Nonempty := card_pos.mp (by rw [hT.three e]; norm_num)
    exact disjoint_left.mp (hdisW e he) hv (mem_letters.mpr ⟨δ, hδ, e, he', hv⟩)
  have hdeg : ∀ v, T.deg (P₀ ∪ P') v = T.deg P₀ v + T.deg P' v := fun v => by
    unfold Site.deg
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hPP)]
  have hexcl : ∀ v, 0 < T.deg P₀ v → T.deg P' v = 0 := fun v hv => by
    by_contra h0
    obtain ⟨e, he⟩ := card_pos.mp hv
    obtain ⟨he, hve⟩ := mem_filter.mp he
    exact disjoint_left.mp (hdisW e he) hve (F.letter_of_deg hD hT (Nat.pos_of_ne_zero h0))
  have hX₀ : ∀ v ∈ T.X₀, T.deg P' v = 0 := fun v hv => F.deg_X₀ hD hT hv
  have hmark : ∀ v ∈ T.marks, v ∉ T.X₀ → T.deg P₀ v = 0 := fun v hv h0 => by
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun {e} he hve => (hoff e he v hve h0).1 hv)
  refine ⟨P₀ ∪ P', ?_, ?_, fun v => ?_, fun v hv => ?_, ?_, ?_, ?_⟩
  · refine disjoint_union_left.mpr ⟨hC, disjoint_left.mpr fun e he => ?_⟩
    obtain ⟨δ, hδ, he⟩ := hlet he
    exact (F.off_X₀ hD hT hδ he).1
  · have h3 : (#(P₀ ∪ P') : ℝ) ≤ #P₀ + #P' := by exact_mod_cast card_union_le _ _
    exact h3.trans (h.le_add hP₀ hcard (by expo E) (by expo E))
  · rw [hdeg]
    have h3 : T.deg P' v ≤ 2 := F.deg_le hD hT v
    by_cases hv : 0 < T.deg P₀ v
    · rw [hexcl v hv]
      by_cases h0 : v ∈ T.X₀
      · rw [h2 v h0]
      · have := h1 v h0; omega
    · omega
  · rw [hdeg]
    by_cases h0 : v ∈ T.X₀
    · rw [h2 v h0, hX₀ v h0]
    · rw [hmark v (hT.X_sub hv) h0, F.deg_X hD hT hv h0]
  · -- letters of degree two
    have h3 : ({v | v ∉ T.X ∧ T.deg (P₀ ∪ P') v = 2} : Finset V) ⊆
        ({v | v ∉ T.X ∧ T.deg P' v = 2} : Finset V) := fun v hv => by
      obtain ⟨hX, hv⟩ := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨mem_univ _, hX, ?_⟩
      rw [hdeg] at hv
      have h4 := h1 v fun h0 => hX (hT.X₀_sub h0)
      have h5 := hexcl v
      omega
    have h4 := (card_le_card (h3.trans (F.full_sub hD hT))).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have h5 : (#(T.letters J (D.early E m)) : ℝ) ≤ n ^ᵣ (E.s m - E.b + η) := by
      refine (F.letters_card hT (filter_subset _ _)).trans ?_
      refine h.le_const_mul (by linarith) (cells_le h hη hQ hD (E.s m - 5 * E.b))
        (sum_nonneg fun δ _ => cost_nonneg δ) (by linarith)
    have hsm := E.le_s m
    have h6 := h.le_add (c := E.s m - E.b / 4) hD.pivot_double hD.dup (by expo E) (by expo E)
    have h7 := h.le_add (c := E.s m - E.b / 10) h6 h5 (by expo E) (by expo E)
    refine le_trans ?_ h7
    exact_mod_cast h4
  · -- charge
    have h3 : ({v | v ∉ T.X ∧ 0 < T.deg (P₀ ∪ P') v} : Finset V) ⊆
        ({v | 0 < T.deg P' v} : Finset V) ∪ (P₀.biUnion fun e => T.A e \ T.X₀) := fun v hv => by
      obtain ⟨hX, hv⟩ := (mem_filter.mp hv).2
      rw [hdeg] at hv
      by_cases h4 : 0 < T.deg P' v
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
      · obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < T.deg P₀ v)
        obtain ⟨he, hve⟩ := mem_filter.mp he
        exact mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_sdiff.mpr ⟨hve, fun h0 => hX (hT.X₀_sub h0)⟩⟩)
    have h4 : ∑ v ∈ P₀.biUnion (fun e => T.A e \ T.X₀), T.c v ≤ 3 * (#P₀ * n ^ᵣ (-0.46)) := by
      refine (sum_biUnion_le _ _ c0).trans ?_
      refine (sum_le_sum (g := fun _ => 3 * n ^ᵣ (-0.46)) fun e he => ?_).trans_eq (by
        rw [sum_const, nsmul_eq_mul]; ring)
      refine (sum_le_card_nsmul _ _ (n ^ᵣ (-0.46)) fun v hv => ?_).trans ?_
      · obtain ⟨hv, h0⟩ := mem_sdiff.mp hv
        exact (hoff e he v hv h0).2
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (h.pos _).le
        exact_mod_cast (card_le_card sdiff_subset).trans (hT.three e).le
    have h5 : 3 * ((#P₀ : ℝ) * n ^ᵣ (-0.46)) ≤ n ^ᵣ (-E.b) :=
      h.le_const_mul (by linarith) (h.le_mul (c := -0.02 + 2 * E.Δ) hP₀ le_rfl (h.pos _).le (by linarith))
        (mul_nonneg (Nat.cast_nonneg _) (h.pos _).le) (by expo E)
    have h6 : 3 * ∑ δ ∈ D.tasks, D.cost E n δ * n ^ᵣ (-D.stage E δ - 6 * E.b) ≤ n ^ᵣ (-E.b) :=
      h.le_const_mul (by linarith) (charges_le h hη hQ hD)
        (sum_nonneg fun δ _ => mul_nonneg (cost_nonneg δ) (h.pos _).le) (by expo E)
    have h7 := h.le_add (c := -E.b / 4) (le_refl (n ^ᵣ (-E.b / 2))) h6 (by expo E) (by expo E)
    have h8 := h.le_add (c := -E.b / 30) h7 h5 (by expo E) (by expo E)
    have h9 := F.charge_cells hD hT
    have h10 := sum_union_inter (s₁ := ({v | 0 < T.deg P' v} : Finset V))
      (s₂ := P₀.biUnion fun e => T.A e \ T.X₀) (f := T.c)
    have h11 : 0 ≤ ∑ v ∈ ({v | 0 < T.deg P' v} : Finset V) ∩ (P₀.biUnion fun e => T.A e \ T.X₀), T.c v :=
      sum_nonneg fun v _ => c0 v
    have h12 := sum_le_sum_of_subset_of_nonneg h3 fun v _ _ => c0 v
    linarith
  · -- signature
    have h3 := F.signature hD hT
    have h4 := T.gauge.add_mem hsig h3
    have h5 : ∑ e ∈ P₀ ∪ P', T.sig e - ∑ e ∈ D.O, T.sig e = (∑ e ∈ P₀, T.sig e - ∑ e ∈ D.init, T.sig e) +
        (∑ e ∈ P', T.sig e - (∑ q ∈ D.free, T.sig q + ∑ v, ∑ k, T.osig (D.place v k))) := by
      rw [sum_union hPP, hD.sum_O]; abel
    rw [h5]
    exact T.gauge.mono (h.le_add le_rfl (errors_le h hη hQ hD) (by expo E) (by expo E)) h4

end

end Duplex.Patch
