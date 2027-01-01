module

public import SpectralFactors.Pairs.Opposite

@[expose] public section

/-! Common eligible bridges for every prescribed pair of signs. -/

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

def bridge := Core.bridge G f.A f.b

lemma subBridge : f.bridge ⊆ f.D := Core.bridge_sub _ _ _
lemma inBridge : f.bridge ⊆ G := Core.bridge_in _ _ _
lemma simpleBridge : Simple f.bridge := f.simple.sub f.inBridge

def allowed (a : V → Bool) (v : Bool) := induced f.bridge (level a v)

lemma allowed_sub (a : V → Bool) (v : Bool) : f.allowed a v ⊆ f.bridge := induced_sub _ _

lemma allowed_link (he : link x y ∈ f.bridge) :
    link x y ∈ f.allowed a v ↔ a x = v ∧ a y = v := by
  simp only [allowed,mem_induced,he,true_and,link_subset,mem_level]

lemma bridge_count (a b : V → Bool) (v w : Bool) :
    (∑ e ∈ f.bridge, value (matchBoth (v,w)) (fun x => (a x,b x)) e) =
      ((f.allowed a v ∩ f.allowed b w).card:ℝ) := by
  apply count_test (inter_subset_left.trans (f.allowed_sub a v))
  intro e he
  obtain ⟨x,y,_,rfl⟩ := f.simpleBridge.pair he
  rw [(match_symm f.bridge _).link_value f.simpleBridge he]
  simp only [matchBoth,Prod.mk.injEq,mem_inter,f.allowed_link he,and_assoc,and_left_comm,and_comm]

def Bridges (a b : V → Bool) (v w : Bool) :=
  tiny R 6*(Fintype.card V*d:ℝ) ≤ (f.allowed a v ∩ f.allowed b w).card

lemma bridge_large :
    tiny R 6*(Fintype.card V*d:ℝ) + precision R*(Fintype.card V*d:ℝ) ≤
      2*tiny R 5*f.bridge.card := by
  have ha := f.scale.absorb (c:=25) (i:=5) (j:=6) (by norm_num) (by decide)
  have hb : precision R ≤ tiny R 6 := f.scale.decrease (by decide)
  have hx : (Fintype.card V:ℝ)*d/25 ≤ f.bridge.card := Core.bridge_lower f.base f.initial
  have he : 25*(tiny R 6+precision R) ≤ 2*tiny R 5 := by linarith only [ha,hb]
  have hu := mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (Fintype.card V*d:ℝ))
  have hl := mul_le_mul_of_nonneg_left hx (f.scale.tiny_pos 5).le
  linarith only [hl,hu]

lemma bridges [Nonempty V] (T : Rows.Survey P I f.A (tile R) f.k f.p (slack R))
    (hij : i ≠ j) (v w : Bool) :
    Guard P d 1 (fun ω => f.Bridges (f.realized T ω i) (f.realized T ω j) v w) := by
  let L := Letters.rows T f.margin i j hij
  have ht := sum_le_sum (s:=f.bridge) (fun e he =>
    f.match_low f.simpleBridge he (v,w))
  rw [sum_const,nsmul_eq_mul,mul_comm (f.bridge.card:ℝ)] at ht
  apply (Prepared.on_graph f.scale L f.simpleBridge (f.base.upper f.inBridge)
    (Core.bridge_upper f.base f.b) (Nat.cast_le.mpr f.base.order_ge)
    (match_bound f.scale _ (v,w))).imp
  intro ω h
  have he := (abs_le.mp h).1
  have hh : (∑ e ∈ f.bridge, value (matchBoth (v,w)) (fun x => L.word x ω) e) =
      ((f.allowed (f.realized T ω i) v ∩ f.allowed (f.realized T ω j) w).card:ℝ) :=
    f.bridge_count _ _ v w
  rw [hh] at he
  unfold Bridges
  linarith only [he,ht,f.bridge_large]

end Zero.Frame

end

end SpectralFactors
