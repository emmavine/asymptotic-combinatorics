module

public import SteinerMaxima.Rigid.Normal

@[expose] public section

/-! The order identifies the prime, dimension and omitted point. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [fg : Fintype G]
  {s : H → Column n} {a : Fin n → G} {C : G}

variable {p r k : ℕ} {o : Bool} {b : Fin n → G}

theorem order_ne (hn : 10 ≤ n) (h3 : n = 3^r) (h2 : n+1 = 2^k) : False := by
  have hk : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at h2 <;> omega
  have ht : 8 ∣ n+1 := by
    rw [h2]
    exact pow_dvd_pow 2 hk
  have hr (m : ℕ) : 3^m % 8 = 1 ∨ 3^m % 8 = 3 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have := hr r
  omega

theorem Normal.size (h : Normal d E a C p o b) :
    n + (if o then 1 else 0) = Fintype.card G := by
  have hc : (univ.image b).card = n := by
    rw [card_image_of_injective _ h.inj,card_univ,Fintype.card_fin]
  cases o with
  | false =>
    have hh : univ.image b = univ := by ext x; simp [h.cover]
    rw [hh,card_univ] at hc
    simp [hc]
  | true =>
    have hh : univ.image b = univ.erase 0 := by ext x; simp [h.cover]
    rw [hh,card_erase_of_mem (mem_univ _),card_univ] at hc
    have := Fintype.card_pos (α := G)
    simp
    omega

theorem vector_equiv (K A : Type) [Field K] [AddCommGroup A] [Fintype A] [Module K A] :
    ∃ k, Nonempty (A ≃+ (Fin k → K)) :=
  ⟨Module.finrank K A,⟨(Module.finBasis K A).equivFun.toAddEquiv⟩⟩

include fg in
theorem Normal.vector (h : Normal d E a C p o b) :
    ∃ k, (n + (if o then 1 else 0) = p^k) ∧ Nonempty (G ≃+ (Fin k → ZMod p)) := by
  have hp : Fact p.Prime := by
    rcases h.kind with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> exact ⟨by decide⟩
  let mG : Module (ZMod p) G := AddCommGroup.zmodModule h.exp
  obtain ⟨k,⟨e⟩⟩ := vector_equiv (ZMod p) G
  refine ⟨k,?_,⟨e⟩⟩
  rw [h.size,Fintype.card_congr e.toEquiv,Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem parameters {p' : ℕ} {o' : Bool} (hn : 10 ≤ n) (hf : Family d p r n o)
    (hk : Kind d p' o') (hc : n + (if o' then 1 else 0) = p'^k) :
    p' = p ∧ k = r ∧ o' = o := by
  rcases hf with ⟨rfl,rfl,h3,rfl⟩|⟨rfl,rfl,h2,_,rfl⟩|⟨rfl,rfl,h4,rfl⟩
  · rcases hk with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨hh,_⟩
    · simp at hc
      exact ⟨rfl,(pow_right_strictMono₀ (by decide : 1 < (3:ℕ))).injective
        (hc.symm.trans h3),rfl⟩
    · exact (order_ne hn h3 hc).elim
    · omega
  · rcases hk with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨hh,_⟩
    · exact (order_ne hn hc h2).elim
    · exact ⟨rfl,(pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
        (hc.symm.trans h2),rfl⟩
    · omega
  · rcases hk with ⟨hh,_⟩|⟨hh,_⟩|⟨_,rfl,rfl⟩
    · omega
    · omega
    · exact ⟨rfl,(pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
        (hc.symm.trans h4),rfl⟩

theorem Normal.coordinates (h : Normal d E a C p o b) (e : G ≃+ (Fin r → ZMod p)) :
    Coordinates o (e ∘ b) := by
  refine ⟨e.injective.comp h.inj,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have hv : e x ≠ 0 ↔ x ≠ 0 := by rw [← map_zero e,e.injective.ne_iff]
  simpa only [Function.comp_apply,e.injective.eq_iff,hv] using h.cover x

theorem Normal.model (h : Normal d E a C p o b) (he : IsDesign d E)
    (e : G ≃+ (Fin r → ZMod p)) :
    ∃ F : System n, Model d p r o F ∧ (E \ F).card ≤ (errors E a C).card := by
  refine ⟨blocks d (e ∘ b),⟨e ∘ b,h.coordinates e,rfl⟩,card_le_card ?_⟩
  intro B hB
  obtain ⟨hb,hf⟩ := mem_sdiff.mp hB
  refine mem_filter.mpr ⟨hb,?_⟩
  intro hs
  apply hf
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,he.1 _ hb⟩,?_⟩
  simp only [Function.comp_apply,← map_sum,h.good B hb hs,map_zero]

theorem classify : Classify := by
  intro d n p r o δ h hf E he G hG hF a C hl
  obtain ⟨p',o',b,hb⟩ := normalize h he hl
  obtain ⟨k,hk,⟨e⟩⟩ := hb.vector
  obtain ⟨rfl,rfl,rfl⟩ := parameters (by have := h.size; omega) hf hb.kind hk
  exact hb.model he e

end

end SteinerMaxima.Rigid
