module

public import Duplex.Initial.Flexible

@[expose] public section

/-!
# Roles filled with the help of runs of cells

A run is a sequence of cells off `X` whose partial sums are distinct. A cell of a role can be replaced by another one of the same role
if the difference of the values is the sum of a segment of the run. For each run, this leaves few possibilities for few cells only.
-/

namespace Duplex.Initial
open Finset
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Exchange.Table V Cell n}

namespace Roles

variable (D : Roles B) {A : Type} [AddCommGroup A] (κ : Cell → A) (T N : ℕ) {ν ℓ : ℕ} (c : Fin ν → Fin ℓ → Cell)

/-- The partial sums of a run. -/
def part (s : Fin ν) (j : Fin (ℓ + 1)) : A := ∑ l : Fin ℓ with l.val < j.val, κ (c s l)

/-- The cells of a segment. -/
def seg (s : Fin ν) (i j : Fin (ℓ + 1)) : Finset Cell := ({l | i.val ≤ l.val ∧ l.val < j.val} : Finset (Fin ℓ)).image (c s)

/-- The runs are disjoint from each other, from `X` and from the allowed cells. -/
structure Separate : Prop where
  off_X : ∀ s l, ∀ w ∈ B.A (c s l), w ∉ D.X
  off_R : ∀ s l, ∀ w ∈ B.A (c s l), ∀ e ∈ D.R, w ∉ B.A e
  apart : ∀ s l s' l', ∀ w, w ∈ B.A (c s l) → w ∈ B.A (c s' l') → s = s' ∧ l = l'
  distinct : ∀ s, Function.Injective (part κ c s)

/-- The cells which can replace `e` with a segment of the run `s`. -/
def usable (s : Fin ν) (e : Cell) : Finset Cell :=
  {e' ∈ D.R | D.ρ e' = D.ρ e ∧ ∃ i j : Fin (ℓ + 1), i ≤ j ∧ κ e - κ e' = part κ c s j - part κ c s i}

/-- The cells with few possibilities for more than half of the runs. -/
def hard : Finset Cell := {e ∈ D.R | ν < 2 * #{s | #(D.usable κ c s e) < T}}

variable {D κ T N c}

theorem card_poor (hc : D.Separate κ c) [Fintype A] (s : Fin ν) (v : V) :
    #{e ∈ D.R | D.ρ e = v ∧ #(D.usable κ c s e) < T} * (ℓ + 1) ≤ Fintype.card A * T := by
  let S : Finset (Cell × Fin (ℓ + 1)) := ({e ∈ D.R | D.ρ e = v ∧ #(D.usable κ c s e) < T} : Finset Cell) ×ˢ univ
  have h1 : #S = #{e ∈ D.R | D.ρ e = v ∧ #(D.usable κ c s e) < T} * (ℓ + 1) := by rw [card_product, card_univ, Fintype.card_fin]
  rw [← h1, mul_comm]
  refine (card_le_mul_card_image (f := fun p => κ p.1 - part κ c s p.2) S T fun a ha => ?_).trans
    (Nat.mul_le_mul_left _ (card_le_univ _))
  obtain ⟨p₁, hp₁, h2⟩ := mem_image.mp ha
  obtain ⟨p₀, hp₀, hmax⟩ := exists_max_image ({p ∈ S | κ p.1 - part κ c s p.2 = a}) (fun p => p.2) ⟨p₁, mem_filter.mpr ⟨hp₁, h2⟩⟩
  obtain ⟨h3, h4⟩ := mem_filter.mp hp₀
  obtain ⟨h5, h6, h7⟩ := mem_filter.mp (mem_product.mp h3).1
  refine le_trans (card_le_card_of_injOn (t := D.usable κ c s p₀.1) Prod.fst (fun p hp => ?_) fun p hp p' hp' he => ?_) h7.le
  · obtain ⟨h8, h9⟩ := mem_filter.mp hp
    obtain ⟨b1, b2, -⟩ := mem_filter.mp (mem_product.mp h8).1
    refine mem_filter.mpr ⟨b1, b2.trans h6.symm, p.2, p₀.2, hmax p hp, ?_⟩
    rw [sub_eq_iff_eq_add] at h4 h9
    rw [h4, h9]
    abel
  · have h8 := (mem_filter.mp hp).2
    have h9 := (mem_filter.mp hp').2
    have he' : p.1 = p'.1 := he
    rw [← h9, he'] at h8
    exact Prod.ext he' (hc.distinct s (sub_right_injective h8))

/-- **Few hard cells.** -/
theorem card_hard (hc : D.Separate κ c) [Fintype A] (hν : 0 < ν) : #(D.hard κ T c) * (ℓ + 1) ≤ #D.X * (2 * (Fintype.card A * T)) := by
  have h1 : #(D.hard κ T c) * ν ≤ 2 * ∑ s : Fin ν, ∑ v ∈ D.X, #{e ∈ D.R | D.ρ e = v ∧ #(D.usable κ c s e) < T} := by
    calc #(D.hard κ T c) * ν ≤ ∑ e ∈ D.hard κ T c, 2 * #{s | #(D.usable κ c s e) < T} := by
          rw [← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun e he => (mem_filter.mp he).2.le
      _ ≤ ∑ e ∈ D.R, 2 * #{s | #(D.usable κ c s e) < T} := sum_le_sum_of_subset (filter_subset _ _)
      _ = 2 * ∑ s : Fin ν, #{e ∈ D.R | #(D.usable κ c s e) < T} := by
          rw [← mul_sum]
          simp only [card_filter]
          rw [sum_comm]
      _ ≤ _ := by
          refine Nat.mul_le_mul_left _ (sum_le_sum fun s _ => ?_)
          rw [card_eq_sum_card_fiberwise (f := D.ρ) (t := D.X) fun e he => D.role_X e (mem_filter.mp he).1]
          refine sum_le_sum fun v _ => card_le_card fun e he => ?_
          obtain ⟨he, h2⟩ := mem_filter.mp he
          obtain ⟨he, h3⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨he, h2, h3⟩
  refine Nat.le_of_mul_le_mul_left ?_ hν
  calc ν * (#(D.hard κ T c) * (ℓ + 1)) = #(D.hard κ T c) * ν * (ℓ + 1) := by ring
    _ ≤ (2 * ∑ s : Fin ν, ∑ v ∈ D.X, #{e ∈ D.R | D.ρ e = v ∧ #(D.usable κ c s e) < T}) * (ℓ + 1) := Nat.mul_le_mul_right _ h1
    _ = 2 * ∑ s : Fin ν, ∑ v ∈ D.X, #{e ∈ D.R | D.ρ e = v ∧ #(D.usable κ c s e) < T} * (ℓ + 1) := by
        rw [mul_assoc, sum_mul]
        simp only [sum_mul]
    _ ≤ 2 * ∑ _s : Fin ν, ∑ _v ∈ D.X, Fintype.card A * T :=
        Nat.mul_le_mul_left _ (sum_le_sum fun s _ => sum_le_sum fun v _ => card_poor hc s v)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

theorem run_injective (hc : D.Separate κ c) (s : Fin ν) : Function.Injective (c s) := fun l l' h => by
  obtain ⟨w, hw⟩ := card_pos.mp (by rw [B.three]; norm_num : 0 < #(B.A (c s l)))
  exact (hc.apart s l s l' w hw (h ▸ hw)).2

theorem sum_seg (hc : D.Separate κ c) (s : Fin ν) {i j : Fin (ℓ + 1)} (hij : i ≤ j) :
    ∑ e ∈ seg c s i j, κ e = part κ c s j - part κ c s i := by
  rw [seg, sum_image fun _ _ _ _ h => run_injective hc s h, eq_sub_iff_add_eq, part, part, ← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext l
    have hij : i.val ≤ j.val := hij
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  · rw [disjoint_filter]
    intro l _ h
    omega

/-- **The roles of cells which are not hard are filled**, off every short list of letters. -/
theorem exists_runs (hc : D.Separate κ c) (hN : N < T) (Q : Finset Cell) (hQ : ∀ e ∈ Q, e ∈ D.R ∧ e ∉ D.hard κ T c) (W : Finset V)
    (hW : 2 * (#W + #Q) < ν) (hW' : #W + 2 * #Q ≤ N) : ∃ P ⊆ D.R, ∃ (U : Finset (Fin ν)) (P' : Finset Cell), #U ≤ #Q ∧
      P' ⊆ U.biUnion (fun s => univ.image (c s)) ∧ P.val.map D.ρ = Q.val.map D.ρ ∧ D.Clean P W ∧
      (∀ s ∈ U, ∀ l, ∀ w ∈ B.A (c s l), w ∉ W) ∧ ∑ e ∈ P, κ e + ∑ e ∈ P', κ e = ∑ e ∈ Q, κ e := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, ∅, ∅, by simp, by simp, by simp, ⟨by simp, by simp⟩, by simp, by simp⟩
  | insert e Q he ih =>
    rw [card_insert_of_notMem he] at hW hW'
    obtain ⟨P, h1, U, P', h2, h3, h4, h5, h6, h7⟩ := ih (fun e he => hQ e (mem_insert_of_mem he)) (by omega) (by omega)
    obtain ⟨he1, he2⟩ := hQ e (mem_insert_self _ _)
    -- the run
    obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s, s ∉ U ∧ T ≤ #(D.usable κ c s e) ∧ ∀ l, ∀ w ∈ B.A (c s l), w ∉ W := by
      by_contra! hn
      have h8 : (univ : Finset (Fin ν)) ⊆ U ∪ (univ.filter (fun s => #(D.usable κ c s e) < T) ∪ univ.filter fun s => ∃ l, ∃ w ∈ B.A (c s l), w ∈ W) := fun s _ => by
        by_cases h9 : s ∈ U
        · exact mem_union_left _ h9
        by_cases h10 : T ≤ #(D.usable κ c s e)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hn s h9 h10⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, not_le.mp h10⟩))
      have h9 : #{s | ∃ l, ∃ w ∈ B.A (c s l), w ∈ W} ≤ #W := by
        have h10 : ∀ s ∈ ({s | ∃ l, ∃ w ∈ B.A (c s l), w ∈ W} : Finset (Fin ν)), ∃ w ∈ W, ∃ l, w ∈ B.A (c s l) := fun s hs => by
          obtain ⟨-, l, w, hw, hw'⟩ := mem_filter.mp hs
          exact ⟨w, hw', l, hw⟩
        rcases isEmpty_or_nonempty V with hV | hV
        · rw [card_eq_zero.mpr (eq_empty_of_forall_notMem fun s hs => hV.elim (h10 s hs).choose)]
          exact Nat.zero_le _
        choose! w hw hl using h10
        refine card_le_card_of_injOn w hw fun s hs s' hs' h => ?_
        obtain ⟨l, h11⟩ := hl s hs
        obtain ⟨l', h12⟩ := hl s' hs'
        exact (hc.apart s l s' l' _ h11 (h ▸ h12)).1
      have h10 : ¬ ν < 2 * #{s | #(D.usable κ c s e) < T} := fun h => he2 (mem_filter.mpr ⟨he1, h⟩)
      have h11 := (card_le_card h8).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      rw [card_univ, Fintype.card_fin] at h11
      omega
    -- the cell
    have h8 := (card_union_le W (D.out P)).trans (Nat.add_le_add_left (card_out h1) _)
    have h9 : #P = #Q := by
      have := congrArg Multiset.card h4
      rwa [Multiset.card_map, Multiset.card_map] at this
    obtain ⟨e', he', h10⟩ := Patch.exists_avoid (A := B.A) (F := D.usable κ c s e) (own := D.X) (W := W ∪ D.out P)
      (fun a ha a' ha' hne w hw => by
        by_contra hX
        obtain ⟨a1, a2, -⟩ := mem_filter.mp ha
        obtain ⟨a1', a2', -⟩ := mem_filter.mp ha'
        exact hne (same_role a1 a1' (a2.trans a2'.symm) (mem_inter.mp hw).1 (mem_inter.mp hw).2 hX)) (by omega)
    obtain ⟨b1, b2, i, j, hij, b3⟩ := mem_filter.mp he'
    have h11 : ({e'} : Finset Cell) ⊆ D.R := singleton_subset_iff.mpr b1
    have h12 : D.Clean {e'} (W ∪ D.out P) := ⟨fun a ha w hw hX hw' => by
      obtain rfl := mem_singleton.mp ha
      exact hX (h10 (mem_inter.mpr ⟨hw, hw'⟩)), fun a ha a' ha' hne => by
      rw [mem_singleton.mp ha, mem_singleton.mp ha'] at hne
      exact (hne rfl).elim⟩
    obtain ⟨h13, h14⟩ := h5.union h1 h12
    have h15 : Disjoint P' (seg c s i j) := disjoint_left.mpr fun a ha ha' => by
      obtain ⟨s', hs', ha⟩ := mem_biUnion.mp (h3 ha)
      obtain ⟨l', -, rfl⟩ := mem_image.mp ha
      obtain ⟨l, -, h⟩ := mem_image.mp ha'
      obtain ⟨w, hw⟩ := card_pos.mp (by rw [B.three]; norm_num : 0 < #(B.A (c s' l')))
      obtain ⟨rfl, -⟩ := hc.apart s' l' s l w hw (h ▸ hw)
      exact hs1 hs'
    refine ⟨P ∪ {e'}, union_subset h1 h11, insert s U, P' ∪ seg c s i j, ?_, ?_, ?_, h14, fun s' hs' => ?_, ?_⟩
    · rw [card_insert_of_notMem hs1, card_insert_of_notMem he]
      omega
    · refine union_subset (h3.trans (biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _))) fun a ha => ?_
      obtain ⟨l, -, rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨s, mem_insert_self _ _, mem_image_of_mem _ (mem_univ _)⟩
    · rw [← disjUnion_eq_union _ _ h13, disjUnion_val, Multiset.map_add, h4, singleton_val, Multiset.map_singleton, b2,
        insert_val_of_notMem he, Multiset.map_cons, add_comm, Multiset.singleton_add]
    · rcases mem_insert.mp hs' with rfl | hs'
      · exact hs3
      · exact h6 s' hs'
    · rw [sum_union h13, sum_union h15, sum_seg hc s hij, ← b3, sum_singleton, sum_insert he, ← h7]
      abel

/-- The same statement, with the cells of the runs listed. -/
theorem exists_segments (hc : D.Separate κ c) (hN : N < T) (Q : Finset Cell) (hQ : ∀ e ∈ Q, e ∈ D.R ∧ e ∉ D.hard κ T c) (W : Finset V)
    (hW : 2 * (#W + #Q) < ν) (hW' : #W + 2 * #Q ≤ N) : ∃ P ⊆ D.R, ∃ P' : Finset Cell, #P' ≤ #Q * ℓ ∧
      (∀ e ∈ P', (∃ s l, e = c s l) ∧ ∀ w ∈ B.A e, w ∉ W) ∧ P.val.map D.ρ = Q.val.map D.ρ ∧ D.Clean P W ∧
      ∑ e ∈ P, κ e + ∑ e ∈ P', κ e = ∑ e ∈ Q, κ e := by
  obtain ⟨P, h1, U, P', h2, h3, h4, h5, h6, h7⟩ := exists_runs hc hN Q hQ W hW hW'
  refine ⟨P, h1, P', ?_, fun e he => ?_, h4, h5, h7⟩
  · refine (card_le_card h3).trans ((card_biUnion_le_card_mul _ _ ℓ fun s _ => card_image_le.trans (by simp)).trans ?_)
    exact Nat.mul_le_mul_right _ h2
  · obtain ⟨s, hs, he⟩ := mem_biUnion.mp (h3 he)
    obtain ⟨l, -, rfl⟩ := mem_image.mp he
    exact ⟨⟨s, l, rfl⟩, h6 s hs l⟩

end Roles

end

end Duplex.Initial
