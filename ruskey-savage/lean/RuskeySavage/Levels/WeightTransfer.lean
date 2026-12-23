module

public import RuskeySavage.Levels.CountingEnds

@[expose] public section

/-!
# Weights on the vertices and weights on the places

`toPl γ Z`: a weight `Z` on the vertices, read on the places in the sector `γ`. `gap_transfer`: a spectral gap read on
the places gives one on the vertices of the sector.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

/-! ## Transfer of the gap along an injection -/

/-- `Z` lives on `A₀`, where `π` is injective and carries `Z` to `Q`. -/
theorem gap_transfer {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Z : Sym2 α → ℝ}
    {Q : Sym2 β → ℝ} (π : α → β) (A₀ : Finset α) (h1 : ∀ u v, Z s(u, v) ≠ 0 → u ∈ A₀ ∧ v ∈ A₀)
    (h2 : ∀ u ∈ A₀, ∀ v ∈ A₀, Z s(u, v) = Q s(π u, π v)) (h3 : Set.InjOn π A₀)
    (h4 : ∀ p q, Q s(p, q) ≠ 0 → (∃ u ∈ A₀, π u = p) ∧ ∃ v ∈ A₀, π v = q) {c : ℝ} (hQ : HasGap Q c) :
    HasGap Z c := by
  -- sums over `A₀`
  have hs : ∀ F : α → ℝ, (∀ u, u ∉ A₀ → F u = 0) → ∀ G : β → ℝ, (∀ p, G p ≠ 0 → ∃ u ∈ A₀, π u = p) →
      (∀ u ∈ A₀, F u = G (π u)) → ∑ u, F u = ∑ p, G p := by
    intro F hF G hG hFG
    rw [← sum_subset (subset_univ A₀) fun u _ hu => hF u hu, sum_congr rfl hFG, ← sum_image h3]
    refine sum_subset (subset_univ _) fun p _ hp => ?_
    by_contra h0
    obtain ⟨u, hu, rfl⟩ := hG p h0
    exact hp (mem_image_of_mem _ hu)
  have hZ0 : ∀ u, u ∉ A₀ → ∀ v, Z s(u, v) = 0 := fun u hu v => by
    by_contra h0; exact hu (h1 u v h0).1
  have hdeg : ∀ u ∈ A₀, wdeg Z u = wdeg Q (π u) := by
    intro u hu
    unfold wdeg
    exact hs _ (fun v hv => by by_contra h0; exact hv (h1 u v h0).2) _ (fun q hq => (h4 _ _ hq).2)
      fun v hv => h2 u hu v hv
  have hdegZ : ∀ u, u ∉ A₀ → wdeg Z u = 0 := fun u hu => sum_eq_zero fun v _ => hZ0 u hu v
  have hdegQ : ∀ p, wdeg Q p ≠ 0 → ∃ u ∈ A₀, π u = p := by
    intro p hp
    obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hp
    exact (h4 p q hq).1
  intro g
  let g' : β → ℝ := fun p => if h : ∃ u ∈ A₀, π u = p then g h.choose else 0
  have hg : ∀ u ∈ A₀, g' (π u) = g u := by
    intro u hu
    have h : ∃ v ∈ A₀, π v = π u := ⟨u, hu, rfl⟩
    simp only [g', dif_pos h]
    rw [h3 h.choose_spec.1 hu h.choose_spec.2]
  obtain ⟨a, ha⟩ := hQ g'
  refine ⟨a, ?_⟩
  have e1 : ∑ u, wdeg Z u * (g u - a) ^ 2 = ∑ p, wdeg Q p * (g' p - a) ^ 2 :=
    hs _ (fun u hu => by rw [hdegZ u hu, zero_mul]) _ (fun p hp => hdegQ p (left_ne_zero_of_mul hp))
      fun u hu => by rw [hdeg u hu, hg u hu]
  have e2 : energy Z g = energy Q g' := by
    have h5 := two_mul_energy Z g
    have h6 := two_mul_energy Q g'
    have h7 : ∑ u, ∑ v, Z s(u, v) * (g u - g v) ^ 2 = ∑ p, ∑ q, Q s(p, q) * (g' p - g' q) ^ 2 := by
      refine hs _ (fun u hu => sum_eq_zero fun v _ => by rw [hZ0 u hu v, zero_mul]) _ (fun p hp => ?_) fun u hu => ?_
      · obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hp
        exact (h4 p q (left_ne_zero_of_mul hq)).1
      · exact hs _ (fun v hv => by
          rw [show Z s(u, v) = 0 by by_contra h0; exact hv (h1 u v h0).2, zero_mul]) _
          (fun q hq => (h4 _ _ (left_ne_zero_of_mul hq)).2) fun v hv => by
            rw [h2 u hu v hv, hg u hu, hg v hv]
    linarith
  rw [e1, e2]; exact ha

/-! ## Reading on the places -/

variable {n : ℕ} {k : ℕ}

section Defs

variable {o : Option (Fin n)} {P : Finset (Sym2 (V n))}

/-- The place `p` is a vertex in the sector `γ`. -/
def InV (o : Option (Fin n)) (P : Finset (Sym2 (V n))) (γ : Sct k) (p : Place n) : Prop :=
  Active P p ∧ regBit o p.1 = γ.2.1

/-- The weight `Z` in the sector `γ`, on the places. -/
noncomputable def toPl (γ : Sct k) (Z : Sym2 (Vx o P k) → ℝ) : Sym2 (Place n) → ℝ :=
  Sym2.lift ⟨fun p q => if h : InV o P γ p ∧ InV o P γ q then Z s(⟨(γ, p), h.1⟩, ⟨(γ, q), h.2⟩) else 0, fun p q => by
    show (if h : InV o P γ p ∧ InV o P γ q then Z s(⟨(γ, p), h.1⟩, ⟨(γ, q), h.2⟩) else 0) =
      if h : InV o P γ q ∧ InV o P γ p then Z s(⟨(γ, q), h.1⟩, ⟨(γ, p), h.2⟩) else 0
    by_cases h : InV o P γ p ∧ InV o P γ q
    · rw [dif_pos h, dif_pos h.symm, Sym2.eq_swap]
    · rw [dif_neg h, dif_neg fun h' => h h'.symm]⟩

lemma toPl_mk (γ : Sct k) (Z : Sym2 (Vx o P k) → ℝ) (p q : Place n) : toPl γ Z s(p, q) =
    if h : InV o P γ p ∧ InV o P γ q then Z s(⟨(γ, p), h.1⟩, ⟨(γ, q), h.2⟩) else 0 := rfl

lemma toPl_vx (Z : Sym2 (Vx o P k) → ℝ) (u v : Vx o P k) (h : u.1.1 = v.1.1) :
    toPl u.1.1 Z s(u.1.2, v.1.2) = Z s(u, v) := by
  obtain ⟨⟨γ, p⟩, hu⟩ := u
  obtain ⟨⟨γ', q⟩, hv⟩ := v
  simp only at h
  subst h
  rw [toPl_mk, dif_pos ⟨hu, hv⟩]

lemma toPl_ne {γ : Sct k} {Z : Sym2 (Vx o P k) → ℝ} {p q : Place n} (h : toPl γ Z s(p, q) ≠ 0) :
    ∃ (hp : InV o P γ p) (hq : InV o P γ q), Z s(⟨(γ, p), hp⟩, ⟨(γ, q), hq⟩) ≠ 0 ∧
      toPl γ Z s(p, q) = Z s(⟨(γ, p), hp⟩, ⟨(γ, q), hq⟩) := by
  rw [toPl_mk] at h
  by_cases h' : InV o P γ p ∧ InV o P γ q
  · rw [dif_pos h'] at h
    exact ⟨h'.1, h'.2, h, by rw [toPl_mk, dif_pos h']⟩
  · rw [dif_neg h'] at h; exact absurd rfl h

/-- Degrees. -/
lemma toPl_deg [NeZero k] {γ : Sct k} {Z : Sym2 (Vx o P k) → ℝ}
    (hZ : ∀ u v : Vx o P k, Z s(u, v) ≠ 0 → u.1.1 = v.1.1) {p : Place n} (hp : InV o P γ p) :
    wdeg (toPl γ Z) p = wdeg Z ⟨(γ, p), hp⟩ := by
  unfold wdeg
  let F : Sct k × Place n → ℝ := fun q => if q.1 = γ then toPl γ Z s(p, q.2) else 0
  have h1 : ∀ v : Vx o P k, Z s(⟨(γ, p), hp⟩, v) = F v.1 := by
    intro v
    simp only [F]
    by_cases h : v.1.1 = γ
    · rw [if_pos h]
      exact (toPl_vx Z ⟨(γ, p), hp⟩ v h.symm).symm
    · rw [if_neg h]; by_contra h0; exact h (hZ _ _ h0).symm
  rw [sum_congr rfl fun v _ => h1 v]
  refine Eq.symm ((sum_vx (o := o) (P := P) (k := k) F).trans ?_)
  rw [sum_eq_single γ]
  · refine sum_congr rfl fun q _ => ?_
    show (if Active P q ∧ regBit o q.1 = γ.2.1 then (if γ = γ then toPl γ Z s(p, q) else 0) else 0) = _
    rw [if_pos (rfl : γ = γ)]
    split_ifs with h
    · rfl
    · by_contra h0
      obtain ⟨-, h2, -⟩ := toPl_ne (Ne.symm h0)
      exact h h2
  · intro γ' _ hne
    refine sum_eq_zero fun q _ => ?_
    split_ifs with h1
    · exact if_neg hne
    · rfl
  · exact fun h => absurd (mem_univ _) h

lemma toPl_nonneg {γ : Sct k} {Z : Sym2 (Vx o P k) → ℝ} (hZ : ∀ e, 0 ≤ Z e) (e : Sym2 (Place n)) :
    0 ≤ toPl γ Z e := by
  induction e using Sym2.ind with
  | h p q => rw [toPl_mk]; split_ifs; exacts [hZ _, le_rfl]

end Defs

end Combined.Lev
