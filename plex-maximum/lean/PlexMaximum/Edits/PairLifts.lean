module

public import PlexMaximum.Edits.Basic

@[expose] public section

/-! The exact multiplicity of a pair of prescribed cells, and a union bound over slots. -/

namespace PlexMaximum.Edits

open Finset LatinPlexes LatinPlexes.Fibres
open NearTransversals (Entry)
open scoped Classical

noncomputable section

variable {n r : ℕ} {L : Square n} {D : Finset (Entry (r*n))}

/-- Only the projections of the two entries are prescribed here. -/
def selected (L : Square n) (r : ℕ) (u v : Cell n) :=
  (simple L r (r*n)).filter fun D => u ∈ D.image cell ∧ v ∈ D.image cell

theorem selected_card (L : Square n) (r : ℕ) (u v : Cell n) :
    (selected L r u v).card = throughTwo L r u v * r.factorial^(3*n) := by
  let P := (plexes L r (r*n)).filter fun S => u ∈ S ∧ v ∈ S
  have hp : ∀ D ∈ selected L r u v, D.image cell ∈ P := by
    intro D hd
    obtain ⟨hl,huv⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Lifts.projection_mem hl,huv⟩
  have hs : ∀ S ∈ P, (∑ _D ∈ (selected L r u v).filter (fun D => D.image cell = S),
      (1:ℕ)) = r.factorial^(3*n) := by
    intro S hS
    obtain ⟨hP,huv⟩ := mem_filter.mp hS
    have he : (selected L r u v).filter (fun D => D.image cell = S) =
        (simple L r (r*n)).filter (fun D => D.image cell = S) := by
      ext D
      simp only [selected,mem_filter]
      by_cases h : D.image cell = S
      · simp [h,huv]
      · simp [h]
    have hc := Deficits.small_cost (h:=0) (Nat.zero_le _) (by simpa using hP) (by decide)
    rw [he,← hc]
    exact Lifts.fiber_sum hP
  have he := sum_fiberwise_of_maps_to (g := fun D : Finset (Entry (r*n)) => D.image cell)
    hp (fun _ => (1:ℕ))
  rw [sum_congr rfl hs] at he
  simpa only [P,throughTwo,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using he.symm

/-- A choice of the three slots gives an entry over the base cell. -/
def copied (L : Square n) (u : Cell n) (a : Entry r) : Entry (r*n) :=
  (copies n r (a.1,u.1),copies n r (a.2.1,u.2),copies n r (a.2.2,L u.1 u.2))

theorem copied_cell (L : Square n) (u : Cell n) (a : Entry r) :
    cell (copied L u a) = u := by simp [cell,copied]

theorem copied_above (L : Square n) (u : Cell n) (a : Entry r) :
    above L (copied L u a) := by simp [above,copied]

theorem copied_slots {e : Entry (r*n)} (h : above L e) :
    copied L (cell e) (slots e) = e := by
  change L (base e.1) (base e.2.1) = base e.2.2 at h
  simp [copied,cell,slots,h]

theorem copied_mem (hd : D ∈ simple L r (r*n)) {u : Cell n} (hu : u ∈ D.image cell) :
    ∃ a : Entry r, copied L u a ∈ D := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hu
  exact ⟨slots e,by rw [copied_slots ((mem_lift.mp (mem_simple.mp hd).1).2.2 _ he)]; exact he⟩

/-- Both individual entries are prescribed here. -/
def pinned (L : Square n) (r : ℕ) (x y : Entry (r*n)) :=
  (simple L r (r*n)).filter fun D => x ∈ D ∧ y ∈ D

theorem selected_cover (L : Square n) (r : ℕ) (u v : Cell n) :
    selected L r u v ⊆ univ.biUnion (fun a : Entry r × Entry r =>
      pinned L r (copied L u a.1) (copied L v a.2)) := by
  intro D hd
  obtain ⟨hs,hu,hv⟩ := mem_filter.mp hd
  obtain ⟨a,ha⟩ := copied_mem hs hu
  obtain ⟨b,hb⟩ := copied_mem hs hv
  exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨hs,ha,hb⟩⟩

theorem selected_bound (u v : Cell n) {B : ℝ}
    (h : ∀ a b : Entry r, ((pinned L r (copied L u a) (copied L v b)).card : ℝ) ≤ B) :
    (throughTwo L r u v : ℝ) * (r.factorial : ℝ)^(3*n) ≤ (r:ℝ)^6 * B := by
  calc
    _ = ((selected L r u v).card:ℝ) := by rw [selected_card,Nat.cast_mul,Nat.cast_pow]
    _ ≤ ∑ a : Entry r × Entry r, ((pinned L r (copied L u a.1) (copied L v a.2)).card:ℝ) := by
      exact_mod_cast (card_le_card (selected_cover L r u v)).trans card_biUnion_le
    _ ≤ ∑ _a : Entry r × Entry r, B := sum_le_sum fun _ _ => h _ _
    _ = _ := by
      simp only [Entry,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin]
      push_cast
      ring

end

end PlexMaximum.Edits

