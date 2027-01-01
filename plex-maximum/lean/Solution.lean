module

public import PlexMaximum.Main

@[expose] public section

/-!
# Maximizing the number of plexes in a Latin square

A square has three independently labelled copies of the alphabet.
The degree bound is tight by counting the chosen cells.
All logarithms are natural. The two file entry points have matching types
and definitions. Only the solution imports the proof library.
-/

namespace PlexExtrema

open Finset Filter Topology
open scoped Classical ComplexConjugate

noncomputable section

abbrev Square (n : ℕ) := Fin n → Fin n → Fin n
abbrev Cell (n : ℕ) := Fin n × Fin n

def IsLatin {n : ℕ} (L : Square n) : Prop :=
  (∀ i, Function.Bijective fun j => L i j) ∧ (∀ j, Function.Bijective fun i => L i j)

instance {n : ℕ} : DecidablePred (IsLatin (n := n)) := fun _ => by
  unfold IsLatin
  infer_instance

/-- The three labels are the row, the column and the symbol. -/
def label {n : ℕ} (L : Square n) (i : Fin 3) (e : Cell n) : Fin n :=
  ![e.1, e.2, L e.1 e.2] i

def degree {n : ℕ} (L : Square n) (S : Finset (Cell n)) (i : Fin 3) (x : Fin n) : ℕ :=
  (S.filter fun e => label L i e = x).card

/-- At most r incidences per row, per column and per symbol. -/
def Bounded {n : ℕ} (L : Square n) (r : ℕ) (S : Finset (Cell n)) : Prop :=
  ∀ i x, degree L S i x ≤ r

instance {n : ℕ} (L : Square n) (r : ℕ) : DecidablePred (Bounded L r) := by
  intro S
  unfold Bounded
  infer_instance

/-- The selected cells form an unordered set, with no repetitions. -/
def plexes {n : ℕ} (L : Square n) (r k : ℕ) : Finset (Finset (Cell n)) :=
  (univ.powersetCard k).filter (Bounded L r)

def count {n : ℕ} (L : Square n) (r k : ℕ) : ℕ := (plexes L r k).card

/-- At size r * n, all three sets of degree bounds must be tight. -/
def full {n : ℕ} (L : Square n) (r : ℕ) : ℕ := count L r (r*n)

def correction (r : ℕ) : ℝ :=
  Real.exp (-(1 + ((r : ℝ)-1)^3) / (2*r))

def fullScale (n r : ℕ) : ℝ :=
  (↑((r*n).factorial) : ℝ)^2 /
    ((n : ℝ)^(r*n) * (r.factorial : ℝ)^(3*n)) * correction r

/-- A multiplication table labelled by the elements of Fin n. -/
def table {n : ℕ} {G : Type} [Group G] (e : G ≃ Fin n) : Square n :=
  fun i j => e (e.symm i * e.symm j)

variable {n : ℕ}

def editDistance (L M : Square n) : ℕ :=
  (univ.filter fun c : Cell n => L c.1 c.2 ≠ M c.1 c.2).card

def Isotope (L : Square n) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (a b c : Fin n ≃ G),
    ∀ i j, c (L i j) = a i + b j

def Balanced (L : Square n) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (a b c : Fin n ≃ G),
    (∀ i j, c (L i j) = a i + b j) ∧ (∑ i, a i) = 0

/-- The reference count includes the exponential correction. -/
def top (n r : ℕ) : ℝ := n * fullScale n r

/-- The supremum runs over all labelled Latin squares of the given order. -/
def maximumCount (n r : ℕ) : ℕ :=
  (univ.filter (fun L : Square n => IsLatin L)).sup (fun L => full L r)

/-- Independent labellings of rows, columns and symbols.
The group sum need only vanish after multiplication by the index. -/
def Admissible (r : ℕ) (L : Square n) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (a b c : Fin n ≃ G),
    (∀ i j, c (L i j) = a i + b j) ∧ r • (∑ i, a i) = 0

def Maximizes (r : ℕ) (L : Square n) : Prop :=
  IsLatin L ∧ ∀ M : Square n, IsLatin M → full M r ≤ full L r

/-- Every admissible table attains the reference count asymptotically. -/
def Sharp (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ A : Square n, Admissible r A →
    |(full A r : ℝ) - top n r| ≤ ε * top n r

/-- The positive gap above one half is fixed before the two constants. -/
def HalfStability (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n,
    IsLatin L → (1/2+δ) * top n r ≤ (full L r : ℝ) →
      ∃ A : Square n, Admissible r A ∧ (editDistance L A : ℝ) ≤ C*n

def AdmissibleMaximizers (r : ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Even r ∨ Odd n ∨ 4 ∣ n →
    (∃ L : Square n, Maximizes r L) ∧ ∀ L : Square n, Maximizes r L → Admissible r L

/-- The distance counts changed cells, with no division by the order. -/
def EditBound (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L M : Square n, IsLatin L → IsLatin M →
    |(full L r : ℝ) - full M r| ≤ C * editDistance L M / n * top n r

/-- A uniform expansion at every admissible table. -/
def EditCost (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible r A →
    |(full L r : ℝ) - (full A r : ℝ) * (1 - (r:ℝ) * editDistance L A / n)| ≤
      C * ((editDistance L A : ℝ) / n)^2 * full A r

def StrictLoss (r : ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible r A →
    0 < editDistance L A → (editDistance L A : ℝ) ≤ η * n → full L r < full A r

/-- The sum is in the abelianization and includes all elements with multiplicity. -/
def GroupCondition (r : ℕ) (G : Type) [Group G] [Fintype G] : Prop :=
  (∏ g : G, Abelianization.of g)^r = 1

/-- The reference scale for a group uses the actual order of its abelianization. -/
def GroupEstimate (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ (G : Type) [Group G] [Fintype G] (e : G ≃ Fin n), GroupCondition r G →
      let q := Nat.card (Abelianization G)
      |(full (table e) r : ℝ) - q * fullScale n r| ≤ ε * (q * fullScale n r)

def Forward (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, ∀ L : Square n, IsLatin L → (1-η)*top n r ≤ (full L r:ℝ) →
    ∃ A : Square n, Admissible r A ∧ (editDistance L A:ℝ) ≤ δ*n

def Reverse (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible r A →
      (editDistance L A : ℝ) ≤ η * n → |(full L r : ℝ) - top n r| ≤ δ * top n r

def AllOrders (j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    let c : ℝ := if Odd j ∧ n % 4 = 2 then 1/2 else 1
    (∀ L : Square n, IsLatin L → (full L j:ℝ) ≤ (c+ε)*top n j) ∧
    ∃ L : Square n, IsLatin L ∧ (c-ε)*top n j ≤ (full L j:ℝ)

namespace Binary

abbrev Layer (q : ℕ) := ZMod q × ZMod 2

def bit (q : ℕ) : Layer q := (0,1)

def step {q : ℕ} (S : Finset (ZMod q)) (s : ZMod q) : Layer q :=
  if s ∈ S then bit q else 0

def square {n q : ℕ} (a : Fin n ≃ Layer q) (S : Finset (ZMod q)) : Square n := fun i j =>
  a.symm (a i + a j + step S ((a j).1 - (a i).1))

def level (n d : ℕ) : ℝ := 1 - 4 * (d:ℝ) / n

def predictionAt (r n d : ℕ) : ℝ := (1 + (-1:ℝ)^r * (level n d ^ n)^r) / 2

def ApproximationAt (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, ∀ q : ℕ, Odd q → ∀ a : Fin n ≃ Layer q, ∀ S : Finset (ZMod q),
      4 * (S.card:ℝ) / n ≤ ε →
      |(full (square a S) r:ℝ) - predictionAt r n S.card * top n r| ≤ δ * top n r

end Binary

namespace Rare

abbrev Matching (m : ℕ) := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)
abbrev Weight (m : ℕ) := Fin m → Fin m → Fin m → ℝ

variable {m : ℕ}

def productAt (w : Weight m) (p : Matching m) : ℝ :=
  ∏ i, w i (p.1 i) (p.2 i)

def Regular (w : Weight m) (S : Finset (Matching m)) : Prop :=
  (∀ i j k, 0 ≤ w i j k) ∧ (∀ i, ∑ j, ∑ k, w i j k ≤ 2*(m:ℝ)) ∧
  (∀ i j, ∑ k, w i j k ≤ 4) ∧ (∀ i k, ∑ j, w i j k ≤ 4) ∧
  (∀ p ∈ S, ∀ i, ∑ j, w i (p.1 j) (p.2 j) ≤ 4) ∧
  ∀ p ∈ S, ∀ i, 0 < w i (p.1 i) (p.2 i)

/-- The priority of a row is uniform on the integers from one to m. -/
def budget (m : ℕ) : ℝ :=
  ∏ i ∈ range m, (2*(m:ℝ) * (((i:ℝ)+1)/m)^2 + 12)

def WeightedBound : Prop :=
  ∀ {m : ℕ}, 0 < m → ∀ {w : Weight m} {S : Finset (Matching m)}, Regular w S →
    ∑ p ∈ S, productAt w p ≤ budget m

abbrev Letter (q : ℕ) := ZMod q × ZMod 3

def twist {q : ℕ} (a : Fin (3*q) ≃ Letter q) : Square (3*q) :=
  fun i j => a.symm ((a i).1 + (a j).1 + if (a i).2 = 0 ∧ (a j).2 = 0 then 1 else 0,
    (a i).2 + (a j).2)

def reference (n : ℕ) : ℝ :=
  ((((2*n).factorial):ℝ)^2) / ((n:ℝ)^(2*n) * 2^(3*n))

end Rare

namespace Directions

abbrev Array3 (n : ℕ) := Fin n → Fin n → Fin n → ℝ
abbrev Point (n : ℕ) := Fin 3 × Fin n → ℂ

def graph (L : Square n) : Array3 n := fun i j z => if L i j = z then 1 else 0

def UnitBlocks (u : Point n) : Prop := ∀ i : Fin 3, ∑ x : Fin n, ‖u (i, x)‖ ^ 2 = 1

def form (w : Array3 n) (z : Point n) : ℂ :=
  (∑ x, ∑ y, ∑ t, (w x y t : ℂ) * z (0,x) * z (1,y) * z (2,t)) / (Real.sqrt n : ℂ)

def replaceBlock (u : Point n) (i : Fin 3) (v : Fin n → ℂ) : Point n :=
  fun p => if p.1 = i then v p.2 else u p

/-- The three equations obtained by varying the blocks one at a time. -/
def Stationary (w : Array3 n) (u : Point n) (lam : ℝ) : Prop :=
  UnitBlocks u ∧ 0 < lam ∧ lam ≤ 1 ∧
  ∀ (i : Fin 3) (x : Fin n), form w (replaceBlock u i (Pi.single x 1)) =
    (lam : ℂ) * conj (u (i,x))

def Peak (w : Array3 n) (ε : ℝ) (u : Point n) : Prop :=
  (UnitBlocks u ∧ 1-ε ≤ ‖form w u‖) ∧ Stationary w u ‖form w u‖

def Equivalent (u v : Point n) : Prop :=
  ∃ a : Fin 3 → ℂ, (∀ i, ‖a i‖ = 1) ∧ (∏ i, a i) = 1 ∧
    ∀ i x, v (i,x) = a i * u (i,x)

def Representatives (L : Square n) (ε : ℝ) (A : Finset (Point n)) : Prop :=
  (∀ u ∈ A, Peak (graph L) ε u) ∧
  (∀ u ∈ A, ∀ v ∈ A, Equivalent u v → u = v) ∧
  (∀ u, Peak (graph L) ε u → ∃ v ∈ A, Equivalent v u)

def weight (L : Square n) (u : Point n) : ℂ :=
  (‖form (graph L) u‖:ℂ)^n * conj (∏ i : Fin 3, ∏ x : Fin n, (Real.sqrt n : ℂ) * u (i,x))

/-- Sum of powers, before taking its real part. -/
def mass (r : ℕ) (L : Square n) (A : Finset (Point n)) : ℂ :=
  ∑ u ∈ A, (weight L u)^r

def PowerFormula (r : ℕ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
      (∃ A, Representatives L ε A) ∧
      ∀ A, Representatives L ε A →
        |(full L r : ℝ) / fullScale n r - (mass r L A).re| ≤ δ * n

end Directions

variable {r : ℕ}

theorem group_estimate (hr : 1 ≤ r) : GroupEstimate r :=
  PlexMaximum.group_estimate hr

theorem group_obstruction {n : ℕ} {G : Type} [Group G] [Fintype G]
    (e : G ≃ Fin n) (h : ¬ GroupCondition r G) : full (table e) r = 0 :=
  PlexMaximum.group_obstruction e h

theorem sharp (hr : 1 ≤ r) : Sharp r :=
  PlexMaximum.sharp hr

theorem edit_bound (hr : 1 ≤ r) : EditBound r :=
  PlexMaximum.edit_bound hr

theorem edit_cost (hr : 1 ≤ r) : EditCost r :=
  PlexMaximum.edit_cost hr

theorem strict_loss (hr : 1 ≤ r) : StrictLoss r :=
  PlexMaximum.strict_loss hr

theorem half_stability (hr : 1 ≤ r) : HalfStability r :=
  PlexMaximum.half_stability hr

theorem forward_stability (hr : 1 ≤ r) : Forward r :=
  PlexMaximum.forward_stability hr

theorem reverse_stability (hr : 1 ≤ r) : Reverse r :=
  PlexMaximum.reverse_stability hr

theorem stability_iff (hr : 1 ≤ r) {ι : Type*} {f : Filter ι} {m : ι → ℕ}
    (hm : Tendsto m f atTop) (L : ∀ i, Square (m i)) (hL : ∀ᶠ i in f, IsLatin (L i)) :
    Tendsto (fun i => (full (L i) r:ℝ) / top (m i) r) f (𝓝 1) ↔
      ∃ A : ∀ i, Square (m i), (∀ᶠ i in f, Admissible r (A i)) ∧
        Tendsto (fun i => (editDistance (L i) (A i):ℝ) / m i) f (𝓝 0) :=
  PlexMaximum.stability_iff hr hm L hL

theorem binary_approximation (hr : 1 ≤ r) : Binary.ApproximationAt r :=
  PlexMaximum.binary_approximation hr

theorem admissible_maximizers (hr : 1 ≤ r) : AdmissibleMaximizers r :=
  PlexMaximum.admissible_maximizers hr

theorem maximum_all_orders (hr : 1 ≤ r) : AllOrders r :=
  PlexMaximum.maximum_all_orders hr

theorem maximum_limit (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ => (maximumCount n r:ℝ) / top n r -
      (if Odd r ∧ n % 4 = 2 then 1/2 else 1)) atTop (𝓝 0) :=
  by
  have hm (n : ℕ) : maximumCount n r = PlexMaximum.maximumCount n r := rfl
  have ht (n : ℕ) : top n r = PlexMaximum.top n r := rfl
  simp_rw [hm,ht]
  exact PlexMaximum.maximum_limit hr

theorem rare_duplexes {q : ℕ} [NeZero q] (a : Fin (3*q) ≃ Rare.Letter q) (ho : Odd q) :
    IsLatin (Rare.twist a) ∧ 0 < full (Rare.twist a) 2 ∧
      (full (Rare.twist a) 2:ℝ) ≤ Rare.reference (3*q) *
        Real.exp (-Real.log (9/8)*(3*q:ℕ) + 41 * √((3*q:ℕ):ℝ) * Real.log 2) :=
  PlexMaximum.rare_duplexes a ho

theorem group_existence {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (G : Type) [Group G] [Fintype G] (e : G ≃ Fin n),
      0 < full (table e) r ↔ GroupCondition r G :=
  PlexMaximum.group_existence hr

theorem even_admissible {L : Square n} (hr : Even r) (h : Isotope L) : Admissible r L :=
  PlexMaximum.Maximum.even_admissible hr h

theorem odd_admissible {L : Square n} (hr : Odd r) : Admissible r L ↔ Balanced L :=
  PlexMaximum.Maximum.odd_admissible hr

theorem available (hn : 0 < n) (h : Even r ∨ Odd n ∨ 4 ∣ n) :
    ∃ L : Square n, Admissible r L :=
  PlexMaximum.Maximum.available hn h

theorem unavailable {L : Square n} (hr : Odd r) (hn : n % 4 = 2) : ¬ Admissible r L :=
  PlexMaximum.Maximum.unavailable hr hn

theorem weighted_bound : Rare.WeightedBound :=
  by
  rintro m hm w S ⟨ha,hb,hc,hd,he,hf⟩
  exact PlexMaximum.Rare.weighted_bound hm (w:=w) (S:=S) ⟨ha,hb,hc,hd,he,hf⟩

theorem power_formula (hr : 1 ≤ r) : Directions.PowerFormula r :=
  by
  obtain ⟨ε₀,h₀,h⟩ := PlexMaximum.power_formula hr
  refine ⟨ε₀,h₀,fun ε he hε δ hd => ?_⟩
  obtain ⟨N,hN,hf⟩ := h ε he hε δ hd
  refine ⟨N,hN,fun m hm L hL => ?_⟩
  obtain ⟨⟨A,hA⟩,hB⟩ := hf m hm L hL
  refine ⟨⟨A,fun u hu => (hA.good u hu).1,hA.distinct,fun u hu => hA.complete u hu trivial⟩,?_⟩
  rintro B ⟨hg,hs,hc⟩
  exact hB B ⟨fun u hu => ⟨hg u hu,trivial⟩,hs,fun u hu _ => hc u hu⟩

end

end PlexExtrema
