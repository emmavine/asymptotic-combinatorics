module

public import SpectralFactors.Whole.Four

@[expose] public section

/-! A common ordinary row for both internal edges. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable (T : Rows.Survey P I f.A (tile R) f.k f.p (slack R))

lemma four_card (x y s t : V) : ({x,y,s,t} : Finset V).card ≤ 4 := by
  have hh := card_insert_le x ({y,s,t}:Finset V)
  have he := card_insert_le y ({s,t}:Finset V)
  have hu := card_insert_le s ({t}:Finset V)
  rw [card_singleton] at hu
  omega

lemma frequency (hi : Fintype.card I = Scale.rows R) (x y s t : V) :
    Guard P d 1 (fun ω => |(∑ i, f.success T x y s t i ω) -
      ∑ i, P.expect (f.success T x y s t i)| ≤ tolerance R*Fintype.card I) := by
  have z := f.scale
  have he (i : I) (ω : P.Outcome) :
      0 ≤ f.success T x y s t i ω ∧ f.success T x y s t i ω ≤ weight R :=
    binary z _
  have hs := line_data T _ _ (four_card x y s t) (f.success_local T x y s t) he
  have ht : 0 < (Fintype.card I:ℝ) := by rw [hi]; exact_mod_cast z.rows_pos
  apply Spread.aggregate z.large hs (mul_pos (z.tiny_pos 130) ht)
  apply z.cost (by norm_num)
  · rw [mul_one,hi,rows_cast]; exact z.monotone (by decide)
  · exact one_le_pow₀ (by exact_mod_cast z.large)

lemma joint_exists (hi : Fintype.card I = Scale.rows R)
    (hxy : x ≠ y) (hst : s ≠ t)
    (hx : x ∈ f.A) (hy : y ∈ f.A) (hs : s ∉ f.A) (ht : t ∉ f.A) :
    Guard P d 1 (fun ω => ∃ i, f.simultaneous T x y s t i ω) := by
  apply (f.frequency T hi x y s t).imp
  intro ω h
  by_contra! hh
  have he : (∑ i, f.success T x y s t i ω) = 0 :=
    sum_eq_zero fun i _ => if_neg (hh i)
  have hl := (abs_le.mp h).1
  rw [he] at hl
  have hp := sum_le_sum (s:=univ) (fun i _ => f.joint_prob T hxy hst hx hy hs ht i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hp
  have hc : tolerance R ≤ tiny R 5 := f.scale.decrease (by decide)
  have hn : (0:ℝ) < Fintype.card I := by rw [hi]; exact_mod_cast f.scale.rows_pos
  linarith only [hp,hl,mul_pos (f.scale.tiny_pos 5) hn,mul_le_mul_of_nonneg_right hc hn.le]

lemma matched (hi : Fintype.card I = Scale.rows R) (he : e ∈ f.X) (hg : g ∈ f.Y) :
    Guard P d 1 (fun ω => ∃ i, e ∈ apart f.X (f.realized T ω i) ∧
      g ∈ apart f.Y (f.realized T ω i)) := by
  obtain ⟨x,y,hxy,rfl⟩ := f.simpleX.pair he
  obtain ⟨s,t,hst,rfl⟩ := f.simpleY.pair hg
  obtain ⟨hx,hy⟩ := link_subset.mp (f.carriesX _ he)
  obtain ⟨hs,ht⟩ := link_subset.mp (f.carriesY _ hg)
  apply (f.joint_exists T hi hxy hst hx hy (f.mem_B.mp hs) (f.mem_B.mp ht)).imp
  rintro ω ⟨i,⟨hx',hy'⟩,hs',ht'⟩
  refine ⟨i,(apart_link hxy).mpr ⟨he,?_⟩,(apart_link hst).mpr ⟨hg,?_⟩⟩
  · simp [realized,hx',hy']
  · simp [realized,hs',ht']

end Zero.Frame

end

end SpectralFactors
