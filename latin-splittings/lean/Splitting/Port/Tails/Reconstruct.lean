module

/- Adapted from ProperPlex/Tails/Reconstruct.lean of the library ProperPlex. -/

public import Splitting.Port.Tails.Cost

/-! # A charged reconstruction for every point outside a translated box -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem Classes.reconstruction (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n)
    (hu : u ∈ s.centers) (hh : width n r / 4 ≤ h) (hh' : h ≤ width n r)
    {a : Domain b V (modulus n)}
    (hs' : a ∈ s.members u \ shiftSet u (box Γ b (modulus n) h)) :
    ∃ j ∈ Icc 1 (Fintype.card V), ∃ g ∈ gaugeSet Γ b (modulus n),
      ∃ c : Records b V (modulus n) j, ∃ y ∈ box Γ b (modulus n) (width n r),
        a = u + decode c + y + g ∧
          gridWeight A k p a ≤ Real.exp (1 - α ^ 2 * j * (r : ℝ) ^ 4 / 16384) * gridWeight A k p y := by
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hs'
  obtain ⟨g, hgg, hnear⟩ := s.near u hu a hm
  obtain ⟨L, z, y, he, t⟩ := Sparse.exists_split (tailOrder_C hr) hnear h
    (by linarith only [hh, (growth_of_scale hs).width_pos])
  have hl : 1 ≤ L.card := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    have hz' : z = 0 := by
      funext a
      exact t.support a.1 a.2 (by simp [card_eq_zero.mp hz])
    rw [hz', zero_add] at he
    exact hn (mem_shiftSet.mpr (mem_box.mpr ⟨g, hgg, by rw [he]; exact t.light⟩))
  obtain ⟨c, hcode⟩ := exists_records (j := L.card) rfl t.support
  have he' : a = u + z + y + g := by rw [add_assoc u z y, ← he]; abel
  refine ⟨L.card, mem_Icc.mpr ⟨hl, card_le_univ _⟩, g, mem_gaugeSet.mpr hgg, c, y,
    mem_box_of_abs Γ (fun i v => (t.light i v).trans hh'), by rwa [hcode], ?_⟩
  rw [he', gridWeight_gauge hgg hk, mul_comm (Real.exp _)]
  refine (t.weight s hu hs (tailOrder_m hr) hv hg hc ha hp hh hh' (tailOrder_alpha ha hr)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (gridWeight_nonneg _ _ _ _)
  rw [Real.exp_le_exp]
  linarith only [action_nonneg hp.nonneg A (active A X) (angles u)]

end ProperPlex.Fourier

end
