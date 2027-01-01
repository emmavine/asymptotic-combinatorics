module

public import LatinPlexes.Characters.Weights

@[expose] public section

/-! Reindexing the stationary equations and translating the first and third blocks. -/

namespace LatinPlexes.Characters

open NearTransversals PerfectCovers Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

variable {G : Type} [Group G] {n r : ℕ} {e : G ≃ Fin n} {T : Array3 (r*n)}

section Reindex

variable {N : ℕ} {S : Array3 N} {u : Point N} {lam : ℝ}

def reindex (σ : Fin 3 → Equiv.Perm (Fin N)) (u : Point N) : Point N :=
  fun p => u (p.1,σ p.1 p.2)

theorem contract_reindex (σ : Fin 3 → Equiv.Perm (Fin N))
    (hσ : ∀ t, raw S (fun j => σ j (t j)) = raw S t) (u : Point N)
    (i : Fin 3) (x : Fin N) :
    contract S (reindex σ u) i x = contract S u i (σ i x) := by
  have hw (y z : Fin N) :
      wheel S i (σ i x) (σ (i+1) y) (σ (i+2) z) = wheel S i x y z := by
    have hh := put_all i (fun j => σ j (put i x y z j))
    simp only [put_first,put_second,put_third] at hh
    rw [wheel,hh,hσ]
    rfl
  unfold contract
  symm
  rw [← Equiv.sum_comp (σ (i+1))]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (σ (i+2))]
  simp only [hw,reindex]

theorem stationary_reindex (σ : Fin 3 → Equiv.Perm (Fin N))
    (hσ : ∀ t, raw S (fun j => σ j (t j)) = raw S t) (hu : Stationary S u lam) :
    Stationary S (reindex σ u) lam := by
  refine ⟨?_,hu.2.1,hu.2.2.1,?_⟩
  · intro i
    exact (Equiv.sum_comp (σ i) (fun x => ‖u (i,x)‖^2)).trans (hu.1 i)
  · intro i x
    have he := hu.2.2.2 i (σ i x)
    rw [form_coord] at he
    rw [form_coord,contract_reindex σ hσ,he]
    rfl

end Reindex

def move (e : G ≃ Fin n) (r : ℕ) (g : G) : Equiv.Perm (Fin (r*n)) :=
  (copies n r).symm.trans ((Equiv.prodCongr (Equiv.refl (Fin r))
    (e.symm.trans ((Equiv.mulLeft g).trans e))).trans (copies n r))

theorem move_letter (e : G ≃ Fin n) (g : G) (x : Fin (r*n)) :
    letter e (move e r g x) = g * letter e x := by
  simp [letter,base,move]

def translate (e : G ≃ Fin n) (r : ℕ) (g : G) : Fin 3 → Equiv.Perm (Fin (r*n)) :=
  ![move e r g,Equiv.refl _,move e r g]

theorem raw_translate (e : G ≃ Fin n) (g : G) (t : Box (r*n)) :
    raw (flat (table e) r) (fun j => translate e r g j (t j)) = raw (flat (table e) r) t := by
  change flat (table e) r (move e r g (t 0)) (t 1) (move e r g (t 2)) =
    flat (table e) r (t 0) (t 1) (t 2)
  simp only [flat,support_iff,move_letter,mul_assoc,mul_right_inj]

variable {ε : ℝ} {u : Point (r*n)}

theorem left_phase (hr : 0 < r) (he : 0 ≤ ε) (hs : ε ≤ 1/10000)
    (hu : Peak (flat (table e) r) ε u) (g : G) :
    ∃ c : Circle, ∀ x, u (0,move e r g x) = (c:ℂ) * u (0,x) := by
  have hn := order_pos e hr
  let v := reindex (translate e r g) u
  have hv : Peak (flat (table e) r) ε v :=
    peak_of_stationary hn (stationary_reindex (translate e r g) (raw_translate e g) hu.2) hu.1.2
  have hnot : ¬ Apart ε u v := by
    intro h
    have h1 := h 1
    have hh : overlap u v 1 = 1 := overlap_self hu.1.1 1
    rw [hh,norm_one] at h1
    linarith
  obtain ⟨a,ha,_,hh⟩ := (Directions.unique (flat_poly e hr) hn he hs _ _ hu hv).mp hnot
  exact ⟨⟨a 0,mem_sphere_zero_iff_norm.mpr (ha 0)⟩,hh 0⟩

end

end LatinPlexes.Characters
