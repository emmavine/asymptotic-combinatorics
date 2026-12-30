module

public import PermutationDecompositions.CayleyEnergy.Paths
public import PermutationDecompositions.Words.Bound

@[expose] public section

/-! Signed walk estimates averaged over all left translates. -/

namespace PermutationDecompositions.CayleyEnergy

open Finset
open scoped Classical

variable {s n : ℕ} {Γ : Type} [Group Γ] {T : Finset Γ}
variable {ι : Γ →* Equiv.Perm (Fin n)}

private theorem from_word (h : Sparse s ι T) (x : Γ) (l : List Γ)
    (hl : ∀ t ∈ l, t ∈ T) :
    ∃ p : (cayley T).Walk x (x * l.prod), p.length = l.length := by
  induction l generalizing x with
  | nil =>
    rw [List.prod_nil, mul_one]
    exact ⟨.nil, rfl⟩
  | cons t l ih =>
    have ht := hl t (List.mem_cons_self ..)
    have ha : (cayley T).Adj x (x * t) := by
      refine ⟨?_, .inl (by simpa using ht)⟩
      intro he
      have ht1 : t = 1 := mul_left_cancel (he.symm.trans (mul_one x).symm)
      exact h.one (ht1 ▸ ht)
    obtain ⟨p, hp⟩ := ih (x*t) fun u hu => hl _ (List.mem_cons_of_mem _ hu)
    rw [List.prod_cons, ← mul_assoc]
    exact ⟨.cons ha p, by simp [hp]⟩

private theorem left_translate {u v : Γ} (ha : (cayley T).Adj u v) (x : Γ) :
    (cayley T).Adj (x*u) (x*v) := by
  refine ⟨fun h => ha.ne (mul_left_cancel h), ?_⟩
  simpa [mul_assoc] using ha.2

variable [Fintype Γ] [DecidableEq Γ]

theorem paths (hs : 2 ≤ s) (hn : s+5 ≤ n) (h : Sparse s ι T) :
    Energy.ShortPaths (cayley T) ((n : ℝ)^(2*s+5)) := by
  intro x y
  obtain ⟨l, hl, he, hk⟩ := Words.bound hs hn h (x⁻¹*y)
  have hw := from_word h x l hl
  rw [he, mul_inv_cancel_left] at hw
  obtain ⟨p, hp⟩ := hw
  exact ⟨p, by rw [hp]; exact_mod_cast hk⟩

private theorem step (σ : ℝ) (f : Γ → ℝ) (u v : Γ) (ha : (cayley T).Adj u v) :
    ∑ x, (f (x*u) - σ * f (x*v))^2 ≤ energy (cayley T) σ f := by
  let row := fun a => ∑ b, if (cayley T).Adj a b then (f a - σ * f b)^2 else 0
  calc
    _ ≤ ∑ x, row (x*u) := by
      refine sum_le_sum fun x _ => ?_
      unfold row
      have hh := single_le_sum (s := univ)
        (f := fun b => if (cayley T).Adj (x*u) b then (f (x*u) - σ * f b)^2 else 0)
        (fun _ _ => by split <;> positivity) (mem_univ (x*v))
      rwa [if_pos (left_translate ha x)] at hh
    _ = ∑ a, row a := Fintype.sum_equiv (Equiv.mulRight u) _ _ fun _ => rfl
    _ = _ := rfl

theorem of_paths {m : ℝ} (hm : 0 ≤ m) (hp : Energy.ShortPaths (cayley T) m) :
    Control (cayley T) ((2*m+1)^2) := by
  refine ⟨sq_nonneg _, ?_, ?_⟩
  · intro f
    have hE := Energy.nonneg (cayley T) 1 f
    have hpoint (u : Γ) :
        ∑ x, (f x - f (x*u))^2 ≤ (2*m+1)^2 * energy (cayley T) 1 f := by
      obtain ⟨p, hl⟩ := hp 1 u
      have hw := Energy.walk_bound (fun a x => f (x*a)) (by norm_num : (1:ℝ)^2 = 1)
        hE (step _ f) p hl
      simp only [one_pow, one_mul, mul_one] at hw
      exact hw.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hm (by linarith : m ≤ 2*m+1) _) hE)
    apply Energy.center
    calc
      _ = ∑ x, ∑ u, (f x - f (x*u))^2 := by
        refine sum_congr rfl fun x _ => ?_
        exact (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl).symm
      _ = ∑ u, ∑ x, (f x - f (x*u))^2 := sum_comm
      _ ≤ ∑ _u : Γ, (2*m+1)^2 * energy (cayley T) 1 f :=
        sum_le_sum fun u _ => hpoint u
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  · intro hn f
    have hw := Energy.signless hp hn (fun a x => f (x*a))
      (Energy.nonneg (cayley T) (-1) f) (step _ f) 1
    simpa only [mul_one] using hw

theorem bound {s n : ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {ι : Γ →* Equiv.Perm (Fin n)} {T : Finset Γ} (hs : 2 ≤ s) (hn : s+5 ≤ n)
    (h : Sparse s ι T) :
    Control (cayley T) ((2 * (n:ℝ)^(2*s+5) + 1)^2) :=
  of_paths (by positivity) (paths hs hn h)

end PermutationDecompositions.CayleyEnergy
