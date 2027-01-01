module

public import PlexMaximum.Stability.Reverse
public import PerfectCovers.Maximum.Branches

@[expose] public section

/-! Admissible degrees and the exact reduction to tables, following PerfectCovers.Maximum.Reduction. -/

namespace PlexMaximum.Maximum

open NearTransversals Finset
open scoped Classical

noncomputable section

open PerfectCovers (Isotope editDistance)
open LatinPlexes (full)

variable {r n : ℕ} {L : Square n}

theorem even_admissible (hr : Even r) (h : Isotope L) : Admissible r L := by
  obtain ⟨G,hG,a,b,c,hc⟩ := h
  let _ := Fintype.ofEquiv (Fin n) a
  refine ⟨G,hG,a,b,c,hc,?_⟩
  have hh : (2:ℕ) • (∑ i, a i) = 0 := by
    have ht : (∑ i, a i) = ∑ x : G, x := a.sum_comp id
    rw [ht]
    exact PerfectCovers.Groups.total_twice G
  obtain ⟨j,hj⟩ := hr
  rw [hj, ← mul_two,mul_smul,hh,smul_zero]

theorem odd_admissible (hr : Odd r) : Admissible r L ↔ PerfectCovers.Admissible L := by
  constructor
  · rintro ⟨G,hG,a,b,c,hc,hr'⟩
    let _ := Fintype.ofEquiv (Fin n) a
    refine ⟨G,hG,a,b,c,hc,?_⟩
    have hh : (2:ℕ) • (∑ i, a i) = 0 := by
      have ht : (∑ i, a i) = ∑ x : G, x := a.sum_comp id
      rw [ht]
      exact PerfectCovers.Groups.total_twice G
    obtain ⟨j,hj⟩ := hr
    rw [hj,add_smul,one_smul,mul_comm 2 j,mul_smul,hh,smul_zero,zero_add] at hr'
    exact hr'
  · rintro ⟨G,hG,a,b,c,hc,he⟩
    exact ⟨G,hG,a,b,c,hc,by rw [he,smul_zero]⟩

theorem available (hn : 0 < n) (h : Even r ∨ Odd n ∨ 4 ∣ n) :
    ∃ L : Square n, Admissible r L := by
  rcases h with hr|hc
  · let _ : NeZero n := ⟨hn.ne'⟩
    let a := (Fintype.equivFinOfCardEq (ZMod.card n)).symm
    exact ⟨fun i j => a.symm (a i + a j),
      even_admissible hr ⟨ZMod n,inferInstance,a,a,a,fun _ _ => a.apply_symm_apply _⟩⟩
  · obtain ⟨L,G,hG,a,b,c,he,hs⟩ := PerfectCovers.Groups.available n hn hc
    exact ⟨L,G,hG,a,b,c,he,by rw [hs,smul_zero]⟩

theorem unavailable (hr : Odd r) (hn : n % 4 = 2) : ¬ Admissible r L :=
  fun h => PerfectCovers.no_admissible_two_mod_four n hn L ((odd_admissible hr).mp h)

def NearExample (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Even r ∨ Odd n ∨ 4 ∣ n →
    ∃ L : Square n, IsLatin L ∧ (1-δ)*top n r ≤ (full L r:ℝ)

theorem example_of_sharp (h : Sharp r) : NearExample r := by
  intro δ hd
  obtain ⟨N,hN,h⟩ := h δ hd
  refine ⟨N,hN,?_⟩
  intro m hm ha
  obtain ⟨S,hS⟩ := available (hN.trans hm) ha
  exact ⟨S,hS.isotope.latin,by linarith [(abs_le.mp (h m hm S hS)).1]⟩

theorem maximal_exists (r : ℕ) (hL : IsLatin L) : ∃ A : Square n, Maximizes r A := by
  let S := (univ : Finset (Square n)).filter IsLatin
  have h : S.Nonempty := ⟨L,mem_filter.mpr ⟨mem_univ _,hL⟩⟩
  obtain ⟨A,ha,hm⟩ := S.exists_max_image (fun M => full M r) h
  exact ⟨A,(mem_filter.mp ha).2,fun M hM => hm M (mem_filter.mpr ⟨mem_univ _,hM⟩)⟩

theorem exact_reduction {j : ℕ} (hl : NearExample j) (hf : Forward j) (hs : StrictLoss j) :
    AdmissibleMaximizers j := by
  obtain ⟨r,hr,M,hM,g⟩ := hs
  obtain ⟨η,he,_,N,hN,h⟩ := hf r hr
  obtain ⟨P,hP,k⟩ := hl η he
  refine ⟨max M (max N P),by omega,?_⟩
  intro m hm ha
  obtain ⟨S,hS,hb⟩ := k m (by omega) ha
  refine ⟨maximal_exists j hS,?_⟩
  intro T hT
  have hc : (full S j:ℝ) ≤ (full T j:ℝ) := by exact_mod_cast hT.2 S hS
  obtain ⟨A,hA,hD⟩ := h m (by omega) T hT.1 (hb.trans hc)
  rcases Nat.eq_zero_or_pos (editDistance T A) with ht|ht
  · rw [PerfectCovers.Maximum.zero_distance ht]
    exact hA
  · exact False.elim ((not_lt.mpr (hT.2 A hA.isotope.latin)) (g m (by omega) T A hT.1 hA ht hD))

end

end PlexMaximum.Maximum
