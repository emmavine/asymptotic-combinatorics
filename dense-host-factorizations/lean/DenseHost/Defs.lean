module

public import DenseHost.Hosts
public import OneFactorizations.Common.Matchings
public import OneFactorizations.Sequential.Colour
public import OneFactorizations.Sequential.Templates

@[expose] public section

/-!
# The objects of the proof for a host

Everything is expressed with the objects of the library for the complete graph (`regs`, `Z`, `Col`, `zbar`, `Pz`, `ff`,
`inj`, `Ptaylor`, ...); new here: the `j`-factors of the host, their uniform law, subgraph counts normalised at degree `j`
and their reference values.
-/

namespace DenseHost

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {N : ℕ}

/-- The `j`-factors of `G`: the `j`-regular spanning subgraphs. -/
def factors (G : SimpleGraph (Fin N)) (j : ℕ) : Finset (SimpleGraph (Fin N)) := (regs N j).filter fun H => H ≤ G

/-- `E_{ν_j}`: mean over the uniform `j`-factor of `G`. -/
def Enu (G : SimpleGraph (Fin N)) (j : ℕ) (f : SimpleGraph (Fin N) → ℝ) : ℝ :=
  (∑ H ∈ factors G j, f H) / (factors G j).card

/-- `C_k(G)`: ordered `k`-tuples of disjoint perfect matchings of `G`. -/
def tuples (G : SimpleGraph (Fin N)) (k : ℕ) : ℕ :=
  (univ.filter fun σ : Fin k → Perm (Fin N) => IsPartial σ ∧ ∀ i v, G.Adj v (σ i v)).card

/-- The exponent `κ` of the block size, small in terms of `δ` (Section 6 asks for `κ < min (1/200, δ/(2 · 10^6))`). -/
def kap (δ : ℝ) : ℝ := δ / 10 ^ 7

/-- The block size `b = ⌈N^κ⌉`. -/
def blk (δ : ℝ) (n : ℕ) : ℕ := ⌈((2 * n : ℕ) : ℝ) ^ kap δ⌉₊

/-- `γ(G) = log (Z(G)/z_g)`. -/
def gam (n g : ℕ) (G : SimpleGraph (Fin (2 * n))) : ℝ := Real.log (Z G / zbar (2 * n) g)

/-- `r_j = z_j e^γ`. -/
def rref (n g : ℕ) (G : SimpleGraph (Fin (2 * n))) (j : ℕ) : ℝ := zbar (2 * n) j * Real.exp (gam n g G)

/-! ## Subgraph counts -/

/-- The number of pairs of adjacent edges. -/
def iota {v : ℕ} (F : SimpleGraph (Fin v)) : ℝ := ∑ x, ((F.degree x).choose 2 : ℝ)

/-- The family `𝒞` of Section 8: connected graphs with a cycle and at most `L` edges (every isomorphism class occurs, some of
them several times). -/
abbrev Motif (L : ℕ) :=
  {F : Σ v : Fin (L + 1), SimpleGraph (Fin v.val) // F.2.Connected ∧ ¬F.2.IsAcyclic ∧ F.2.edgeFinset.card ≤ L}

instance (L : ℕ) : Fintype (Motif L) := Fintype.ofFinite _

/-- `T_F(H) = inj(F, H)/j^e`. -/
def Tm {v : ℕ} (F : SimpleGraph (Fin v)) (j : ℕ) (H : SimpleGraph (Fin N)) : ℝ :=
  inj F H / (j : ℝ) ^ F.edgeFinset.card

/-- `t*_F(j) = inj(F, G)/g^e (1 - ι (1/j - 1/g))`. -/
def tref {v : ℕ} (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) (g j : ℕ) : ℝ :=
  inj F G / (g : ℝ) ^ F.edgeFinset.card * (1 - iota F * (1 / j - 1 / g))

/-- `Δ(H) = ∑_{F ∈ 𝒞} |T_F(H) - t*_F(j)|`. -/
def Dev (L : ℕ) (G : SimpleGraph (Fin N)) (g j : ℕ) (H : SimpleGraph (Fin N)) : ℝ :=
  ∑ F : Motif L, |Tm F.1.2 j H - tref F.1.2 G g j|

/-! ## Elementary facts -/

theorem mem_factors {G H : SimpleGraph (Fin N)} {j : ℕ} : H ∈ factors G j ↔ H ∈ regs N j ∧ H ≤ G := by
  simp [factors]

/-- A regular subgraph of the same degree is the whole graph. -/
theorem eq_of_le_of_regular {G H : SimpleGraph (Fin N)} {g : ℕ} (hG : G ∈ regs N g) (hH : H ∈ regs N g) (h : H ≤ G) :
    H = G := by
  simp only [regs, mem_filter, mem_univ, true_and] at hG hH
  ext u v
  refine ⟨fun e => h e, fun e => ?_⟩
  have hs : univ.filter (H.Adj u) ⊆ univ.filter (G.Adj u) := fun w hw => by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact h hw
  have he := eq_of_subset_of_card_le hs (by rw [hG u, hH u])
  have : v ∈ univ.filter (H.Adj u) := he ▸ mem_filter.2 ⟨mem_univ _, e⟩
  exact (mem_filter.1 this).2

/-- At the top degree the only factor is the host. -/
theorem factors_top {G : SimpleGraph (Fin N)} {g : ℕ} (hG : G ∈ regs N g) : factors G g = {G} := by
  ext H
  rw [mem_factors, mem_singleton]
  exact ⟨fun h => eq_of_le_of_regular hG h.1 h.2, by rintro rfl; exact ⟨hG, le_rfl⟩⟩

/-- For the complete graph the factors are all regular graphs: `ν_j = μ_j`. -/
theorem Enu_complete (j : ℕ) (f : SimpleGraph (Fin N) → ℝ) : Enu ⊤ j f = Emu N j f := by
  unfold Enu Emu factors
  simp

/-- At the top degree the deviation vanishes. -/
theorem Dev_top (L : ℕ) (G : SimpleGraph (Fin N)) (g : ℕ) : Dev L G g g G = 0 := by
  unfold Dev Tm tref
  simp

end

end DenseHost
