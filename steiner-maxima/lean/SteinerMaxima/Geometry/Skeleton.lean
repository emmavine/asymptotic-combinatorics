module

public import SteinerMaxima.Deletions
public import SteinerMaxima.Geometry.Basic

@[expose] public section

/-! Reduction of the local strict comparison to incidence counts and a factorial ratio. -/

namespace SteinerMaxima.Geometry

open Finset SteinerMatchings
open scoped BigOperators Classical

noncomputable section

variable {d n p r : ℕ} {o : Bool} {E F : System n}
  {x y : Fin n → Fin r → ZMod p}

def Existence : Prop :=
  ∀ {d n p r : ℕ} {o : Bool}, Family d p r n o → ∃ E : System n, Model d p r o E

def Designs : Prop :=
  ∀ {d n p r : ℕ} {o : Bool}, Family d p r n o →
    ∀ {E : System n}, Model d p r o E → IsDesign d E

def Transport : Prop :=
  ∀ {d n p r : ℕ} {o : Bool}, Family d p r n o →
    ∀ {E F : System n}, Model d p r o E → Model d p r o F → classes d E = classes d F

theorem sufficient (hex : Existence) (hd : Designs) (ht : Transport) : Models := by
  refine ⟨0,?_⟩
  intro m hm b q k u hf
  exact ⟨hex hf,fun _ => hd hf,fun _ _ => ht hf⟩

def oneCost (d n : ℕ) := mainTerm d n d (n/d-1)
def twoCost (d n : ℕ) := mainTerm d n (2*d) (n/d-2)

def Single (d : ℕ) (E : System n) : Prop :=
  ∀ B ∈ E, (n:ℝ) * oneCost d n / 10 ≤ count E B (n/d-1)

def Double (d n : ℕ) : Prop :=
  ∀ E : System n, IsDesign d E → ∀ H : Finset (Fin n), H.card = 2*d →
    (count E H (n/d-2) : ℝ) ≤ 1000000*n*twoCost d n

def Comparison : Prop :=
  ∀ {d n p r : ℕ} {o : Bool}, 16 ≤ n → Family d p r n o →
    ∀ {E G : System n}, IsDesign d E → IsDesign d G → Model d p r o G →
      Single d G → Double d n → classes d G ≤ classes d E →
      E = G ∨ (0 < (E \ G).card ∧
        ((E \ G).card:ℝ) * ((n:ℝ)*oneCost d n/10) ≤
          2*((E \ G).card:ℝ)^2*(1000000*n*twoCost d n))

def Ratio : Prop :=
  ∀ {d n : ℕ}, 3 ≤ d → d ≤ 4 → 16 ≤ n → d ∣ n →
    0 < oneCost d n ∧ 0 < twoCost d n ∧ (n:ℝ)^(d-2)*twoCost d n ≤ 384*oneCost d n

theorem numeric_loss {t N M U V : ℝ} (ht : 0 < t) (hn : 0 < N)
    (hm : 0 < M) (hu : 0 < U) (hv : V*U ≤ 384*M)
    (hs : t ≤ 1/1000000000000*V)
    (hc : t*(N*M/10) ≤ 2*t^2*(1000000*N*U)) : False := by
  have hh : t*U ≤ (1/1000000000000)*384*M := by
    linarith only [mul_le_mul_of_nonneg_right hs hu.le,hv]
  linarith only [hc,mul_le_mul_of_nonneg_left hh (mul_pos ht hn).le,
    mul_pos (mul_pos ht hn) hm]

theorem strict_of (hd : Designs) (hr : Ratio) (hc : Comparison) (h : Deletions) :
    Gap := by
  obtain ⟨N,hN⟩ := h
  refine ⟨1/1000000000000,by norm_num,max 16 N,?_⟩
  intro m hm b q k u hf A B hA hB ht hle
  obtain ⟨h16,hN'⟩ := max_le_iff.mp hm
  obtain ⟨hs,hu⟩ := hN m hN' b q k u hf
  rcases hc h16 hf hA (hd hf hB) hB (hs B hB) hu hle with he|⟨hp,hcost⟩
  · exact he
  obtain ⟨h1,h2,h12⟩ := hr hf.bounds.1 hf.bounds.2 h16 (hf.dvd (by omega))
  exact (numeric_loss (by exact_mod_cast hp) (by exact_mod_cast (show 0 < m by omega))
    h1 h2 h12 ht hcost).elim

end

end SteinerMaxima.Geometry
