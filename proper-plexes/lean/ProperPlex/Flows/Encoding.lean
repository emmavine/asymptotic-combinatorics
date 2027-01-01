module

public import ProperPlex.Flows.Statement
public import ProperPlex.Final.Existence

@[expose] public section

namespace ProperPlex.Flows

open Finset

variable {n ρ a s : ℕ} {B : System n}

/-- The order matters. Neither set has to avoid the other one. -/
def encode (B : System n) (p : Finset B × Finset B) (e : B) : FlowValue :=
  ⟨(if e ∈ p.1 then (1 : ℤ) else 0) + 3 * (if e ∈ p.2 then 1 else 0) - 2, by
    split_ifs <;> decide⟩

theorem recover (B : System n) : Function.Injective (encode B) := by
  intro p q eq
  have h (e : B) : (e ∈ p.1 ↔ e ∈ q.1) ∧ (e ∈ p.2 ↔ e ∈ q.2) := by
    have hu := congrArg Subtype.val (congrFun eq e)
    simp only [encode] at hu
    split_ifs at hu <;> first | omega | simp_all
  exact Prod.ext (Finset.ext fun e => (h e).1) (Finset.ext fun e => (h e).2)

theorem indicator_sum {P : Finset B} (hp : Plex (steiner B) a P) (v : Fin n) :
    (∑ e ∈ star (steiner B) v, if e ∈ P then (1 : ℤ) else 0) = (a : ℤ) := by
  have h : (star (steiner B) v).filter (· ∈ P) =
      P.filter (fun e => v ∈ steiner B e) := by ext; simp [and_comm]
  rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hp v

theorem zero_stars (hB : regular (steiner B) ρ) (hs : a + 3*s = 2*ρ)
    (p : Finset B × Finset B) (hp : Plex (steiner B) a p.1)
    (hq : Plex (steiner B) s p.2) : IsFlow B (encode B p) := by
  intro v
  change (∑ e ∈ star (steiner B) v,
    ((if e ∈ p.1 then (1 : ℤ) else 0) + 3 * (if e ∈ p.2 then 1 else 0) - 2)) = 0
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, indicator_sum hp, indicator_sum hq,
    sum_const, hB v, nsmul_eq_mul]
  omega

theorem count_ge_product (hB : regular (steiner B) ρ) (hs : a + 3*s = 2*ρ) :
    plexCount (steiner B) a * plexCount (steiner B) s ≤ flowCount B := by
  unfold plexCount flowCount
  rw [← card_product]
  apply card_le_card_of_injOn (encode B) _ (recover B).injOn
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_univ _, zero_stars hB hs p (mem_filter.mp h₁).2 (mem_filter.mp h₂).2⟩

theorem count_le_all (B : System n) : flowCount B ≤ 4 ^ B.card := by
  have hc : Fintype.card FlowValue = 4 := by rw [Fintype.card_coe]; decide
  unfold flowCount
  apply (card_filter_le _ _).trans
  rw [card_univ, Fintype.card_fun, hc, Fintype.card_coe]

end ProperPlex.Flows
