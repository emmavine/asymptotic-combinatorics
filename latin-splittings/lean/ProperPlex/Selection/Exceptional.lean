module

public import ProperPlex.Selection.Rank

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n k K : ℕ} {ok : ℕ → Prop}
  {D G : Finset E} {θ : ι → V → ℝ} {δ : ι → E → ℝ}

def crowded (A : E → Finset V) (n r : ℕ) (B : Finset E) : Finset V :=
  univ.filter fun v => n < degree A B v * r^3

theorem crowded_bound (ht : triples A) (B : Finset E) (n r : ℕ) :
    (crowded A n r B).card * n ≤ 3 * B.card * r^3 := by
  have he : ∑ v, degree A B v = 3 * B.card := by
    have h := swap_incidence A B (fun _ _ => (1 : ℕ))
    unfold triples at ht
    simpa [ht,degree,mul_comm] using h.symm
  calc
    _ = ∑ _v ∈ crowded A n r B, n := by simp
    _ ≤ ∑ v ∈ crowded A n r B, degree A B v * r^3 :=
      sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v, degree A B v * r^3 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = _ := by rw [← sum_mul,he]

theorem crowded_small {r : ℕ} (ht : triples A) (B : Finset E)
    (hn : 0 < n) (hr : 48 ≤ r) (hB : B.card ≤ r^3 * (16 * n * r^10)) :
    (crowded A n r B).card ≤ r^21 := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ _ := crowded_bound ht B n r
    _ ≤ 3 * (r^3 * (16 * n * r^10)) * r^3 := by gcongr
    _ = 48 * r^16 * n := by ring
    _ ≤ r * r^16 * n := by gcongr
    _ = r^17 * n := by ring
    _ ≤ _ := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by omega) (by decide))

theorem retain_loss {r : ℕ} {X : Finset V} {B : Finset E} {v : V}
    (hl : LinearTriples A) (hX : crowded A n r B ⊆ X) (hv : v ∉ X) :
    (star A v \ retained A X B).card ≤ X.card + degree A B v ∧
      degree A B v * r^3 ≤ n := by
  have cover : star A v \ retained A X B ⊆
      X.biUnion (fun u => (star A v).filter fun e => u ∈ A e) ∪
        B.filter (fun e => v ∈ A e) := by
    intro e he
    obtain ⟨he,hne⟩ := mem_sdiff.mp he
    by_cases hb : e ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,mem_star.mp he⟩)
    have hd : ¬Disjoint (A e) X := fun hd => hne (mem_retained.mpr ⟨hd,hb⟩)
    obtain ⟨u,hu,hx⟩ := not_disjoint_iff.mp hd
    exact mem_union_left _ (mem_biUnion.mpr ⟨u,hx,mem_filter.mpr ⟨he,hu⟩⟩)
  constructor
  · apply (card_le_card cover).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    refine card_biUnion_le.trans ?_
    have he := sum_le_sum (s := X) (fun u hu => hl v u (by rintro rfl; contradiction))
    simpa [codegree] using he
  · exact le_of_not_gt fun h => hv (hX (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem find_exceptions {r : ℕ} {X : Finset V} {B : Finset E} {U : ℝ}
    (ht : triples A) (hr : regular A ρ) (hw : WeightLaw A q w)
    (hq : q ≤ n) (hρ : ρ ≤ n) (hd : ∀ i, Lifts A (θ i) (δ i))
    (hbad : ¬Stable A q (active A X) (retained A X B) δ (r^10 : ℝ) U) :
    ∃ B' : Finset E, B ⊆ B' ∧ B'.card ≤ B.card + 16 * n * r^10 ∧
      ∀ X', X ⊆ X' → relDim A q (retained A X B) δ < relDim A q (retained A X' B') δ := by
  unfold Stable at hbad
  simp only [not_forall] at hbad
  obtain ⟨a,hbad⟩ := hbad
  obtain ⟨_,hbad⟩ := hbad
  obtain ⟨b,hbad⟩ := hbad
  obtain ⟨hb,hne⟩ := hbad
  have hl := mix_lifts hd a
  obtain ⟨T,_,ht',_,hc⟩ := common_value (retained A X B)
    (psi A q (combination δ a)) (fun f _ => hl.psi_turns hw f) (w * ∑ v, b v)
  have he := (retained_supported ht X B q).defect hw ht hr hq hρ hb.le
  have hc' : T.card ≤ 16 * n * r^10 := by
    have hh : (T.card : ℝ) ≤ 16 * n * (r : ℝ)^10 := by linarith
    exact_mod_cast hh
  refine ⟨B ∪ T,subset_union_left, (card_union_le _ _).trans (Nat.add_le_add_left hc' _),?_⟩
  intro X' hX
  have hsub : retained A X' (B ∪ T) ⊆ retained A X B := retained_anti hX subset_union_left
  apply relDim_step hsub hne
  intro f hf g hg
  exact hc f (hsub hf) (fun h => (mem_retained.mp hf).2 (mem_union_right _ h))
    g (hsub hg) (fun h => (mem_retained.mp hg).2 (mem_union_right _ h))

end

end ProperPlex.Selection
