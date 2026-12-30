module

public import ArrayPermanents.Coefficients.Centering
public import NearTransversals.ConstantWord

@[expose] public section

/-! One common perpendicular degree in every part at the constant point. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


open NearTransversals (projectedWord read_projected)

def token (f : Fin j → Fin n) : (Fin n → ℂ) → ℂ :=
  Sectors.word n (Laws.center n) univ f

def readToken (f : Fin j → Fin n) := reading (token f)

def piece (v : Rows d n j) (z : Point d n) :=
  ∏ i, token (column v i) (blocks z i)

def full (w : Weights d n) (j : ℕ) (z : Point d n) :=
  ∑ v : Rows d n j, (sample w v:ℂ) * piece v z

def mean (w : Weights d n) (j : ℕ) :=
  ∑ v : Rows d n j, (sample w v:ℂ) * ∏ i, readToken (column v i)

theorem token_poly (f : Fin j → Fin n) : Poly (token f) :=
  SteinerMatchings.Rows.word_poly _ _ _ _

theorem token_degree (hn : 0 < n) (f : Fin j → Fin n) :
    NearTransversals.OneBlock.Degree (NearTransversals.OneBlock.repeatPoint (Laws.center n))
      j (token f) := by
  unfold token
  simpa only [card_univ,Fintype.card_fin] using
    SteinerMatchings.Rows.word_degree n (Laws.center_energy hn) univ f

theorem token_eq (hn : 0 < n) (f : Fin j → Fin n) :
    token f = projectedWord (fun _ => 1) univ f := by
  funext z
  rw [← scaled_one hn]
  simp only [token,Sectors.word,projectedWord,Reading.scaled_cross hn,Reading.scaled_axial hn]

theorem readToken_eq (hn : 0 < n) (hj : j ≤ n) (f : Fin j → Fin n) :
    readToken f = NearTransversals.Words.projected n (fun _ => 1)
      (NearTransversals.Words.hist univ f) := by
  rw [readToken,token_eq hn,read_projected _ _ _ (by simpa using hj)]

theorem piece_eq (v : Rows d n j) (z : Point d n) :
    piece v z = (∏ t, ∏ i, cross (blocks z i) (v t i)) * free z^(n-j) := by
  simp only [piece,token,Sectors.word,card_univ,Fintype.card_fin,prod_mul_distrib,
    Bundles.origin_herm,prod_pow,free]
  rw [prod_comm]
  rfl

theorem piece_poly (v : Rows d n j) : Poly (piece v) :=
  product_poly (fun i => token (column v i)) (fun _ => token_poly _)

theorem full_poly (w : Weights d n) (j : ℕ) : Poly (full w j) := by
  unfold full
  apply Poly.sum
  exact fun v _ => (NearTransversals.Contour.Poly.const _).mul (piece_poly _)

theorem full_eq (w : Weights d n) (j : ℕ) (z : Point d n) :
    full w j z = active w z ^ j * free z ^ (n-j) := by
  rw [full,active,Fintype.sum_pow,sum_mul]
  exact sum_congr rfl fun v _ => by
    rw [piece_eq,prod_mul_distrib,sample,Complex.ofReal_prod,mul_assoc]

theorem piece_read (hd : 0 < d) (hn : 0 < n) (l : ℕ) (v : Rows d n j) :
    pair (piece v) (cut l (Bundles.origin d n)) =
      if j ≤ l then ∏ i, readToken (column v i) else 0 := by
  unfold piece
  rw [pair_cut (fun i => token (column v i)) _ l (fun _ => j) (Bundles.origin_unit d hn)
    (fun _ => token_poly _) (fun _ => token_degree hn _)]
  by_cases h : j ≤ l
  · simp [readToken,h]
  rw [if_neg h]
  exact prod_eq_zero (mem_univ ⟨0,hd⟩) (if_neg h)

theorem full_read (hd : 0 < d) (hn : 0 < n) (l : ℕ) (w : Weights d n) (j : ℕ) :
    pair (full w j) (cut l (Bundles.origin d n)) = if j ≤ l then mean w j else 0 := by
  unfold full
  rw [pair_sum _ piece _ (fun v _ => piece_poly v) (cut_poly _ _)]
  by_cases h : j ≤ l <;> simp [piece_read hd hn,h,mean]

theorem expansion (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (hk : k ≤ n) :
    power w k = fun z => ∑ j ∈ range (k+1), (k.choose j:ℂ) * full w j z := by
  funext z
  rw [power,main_split hd hn hw,add_pow,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [full_eq,show n-j = (k-j)+(n-k) by omega,pow_add]
  ring

theorem sector_eq (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (hk : k ≤ n) (l : ℕ) :
    sector w k l (Bundles.origin d n) =
      ∑ j ∈ range (k+1), if j ≤ l then (k.choose j:ℂ) * mean w j else 0 := by
  rw [sector,expansion hd hn hw hk,pair_sum _ (full w) _ (fun j _ => full_poly _ _) (cut_poly _ _)]
  simp [full_read hd hn,mul_ite]

end

end ArrayPermanents.Coefficients
