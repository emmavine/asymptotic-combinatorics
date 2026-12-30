module

public import SteinerMaxima.Pinned.Sum

@[expose] public section

/-! Propagation of the three-point estimate. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed

namespace Pinned

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z p q : Fin n} {a : Tail n}

def Y (u : Phase n) (t : Table n) (j : ℕ) := X u t 1 j 0

def prev (u : Phase n) (t : Table n) : ℕ → Field n
  | 0 => 0
  | j+1 => Y u t j

lemma Y_zero (u : Phase n) (t : Table n) : Y u t 0 = initial u := by
  simp [Y, X_zero]

lemma Y_children (u : Phase n) (t : Table n) (j : ℕ) :
    children (X u t 1) j 0 = fun _ => Y u t j :=
  funext fun a => X_one u t j (0+len a)

lemma Y_pin (h : Centered u t) (j : ℕ) (H S : Site n) (x : Fin n)
    (hx : x ∉ H) (hs : x ∈ S) :
    Y u t (j+1) H S = pinRow u t (fun _ => Y u t j) (insert x H) (S.erase x) x := by
  rw [Y, (recurrence h 1).pin j 0 H S x hx hs]
  rw [Y_children]

lemma Y_free (h : Centered u t) (j : ℕ) (H : Site n) :
    ((j:ℂ)+1) * Y u t (j+1) H ∅ = freeRow u t (fun _ => Y u t j) H ∅ := by
  rw [Y, (recurrence h 1).step]
  rw [Y_children]

lemma pick_pair (h : 2 ≤ S.card) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  have := card_erase_add_one hp
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (S.erase p).card by omega)
  exact ⟨p,hp,q,(mem_erase.mp hq).2,(mem_erase.mp hq).1.symm⟩

variable {T τ : ℝ} {j A : ℕ}

def increase (C T R : ℝ) : ℝ := 10^16 * ((1+11*T)*C+R+C)

lemma next_row (h : Small u (Y u t j) (L+4) C (C/n))
    (g : ∀ I : Site n, I.card ≤ L+4 → ‖prev u t j I ∅‖ ≤ C)
    (r : Resolved t (Y u t j) (prev u t j) (L+4) (R/(n:ℝ)^2))
    (ht : Centered u t) (hm : Control u t τ) (hf : FourBound t)
    (hT : (L:ℝ)+n*τ ≤ T) (hl : H.card+S.card ≤ L)
    (hd : p ≠ q) (hp : p ∈ S.erase x) (hq : q ∈ S.erase x)
    (hs : Disjoint S H) (hx : x ∈ S) :
    ‖Y u t (j+1) H S -
      (if S.erase x = {p,q} then 6 * three t x p q * Y u t j (S ∪ H) ∅ else 0)‖ ≤
      increase C T R / (n:ℝ)^2 := by
  have hx' := disjoint_left.mp hs hx
  have he := card_erase_add_one hx
  have hi := card_insert_of_notMem hx'
  have hs' : Disjoint (S.erase x) (insert x H) := by
    refine disjoint_left.mpr fun i hi' hm' => ?_
    exact (mem_insert.mp hm').elim (mem_erase.mp hi').1
      (disjoint_left.mp hs (mem_erase.mp hi').2)
  have he₁ : (S.erase x) ∪ insert x H = S ∪ H := by
    rw [union_insert, ← insert_union, insert_erase hx]
  have ha := anchor_estimate h g r ht hm.rows hf hd hp hq hs' (by omega) x
  rw [he₁] at ha
  rw [Y_pin ht j H S x hx' hx]
  refine ha.trans ?_
  have hτ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hm.pos
  have ha' := hm.loss_sum (insert x H) (T:=T) (by
    linarith only [hT, show ((insert x H).card:ℝ) ≤ L by exact_mod_cast (show (insert x H).card ≤ L by omega)])
  have hb' : ((S.erase x).card:ℝ) ≤ T := by
    linarith only [hT,hτ, show ((S.erase x).card:ℝ) ≤ L by exact_mod_cast (show (S.erase x).card ≤ L by omega)]
  have he₂ : 1+((S.erase x).card:ℝ)+(∑ i, loss u (insert x H) i) ≤ 1+11*T := by
    linarith only [ha',hb']
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he₂ h.pos)
      (Nat.cast_nonneg (α:=ℝ) n)) _) _) (by norm_num : (0:ℝ) ≤ 10^16)).trans ?_
  unfold increase
  exact le_of_eq (by ring)

lemma advance (h : Small u (Y u t j) (L+4) C (C/n))
    (g : ∀ I : Site n, I.card ≤ L+4 → ‖prev u t j I ∅‖ ≤ C)
    (r : Resolved t (Y u t j) (prev u t j) (L+4) (R/(n:ℝ)^2))
    (ht : Centered u t) (hm : Control u t τ) (hf : FourBound t)
    (hT : (L:ℝ)+n*τ ≤ T) (hr : 0 ≤ R) :
    Resolved t (Y u t (j+1)) (Y u t j) L (increase C T R/(n:ℝ)^2) := by
  have hc := h.nonneg
  have ht' : 0 ≤ T := (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hm.pos)).trans hT
  have hn : 0 ≤ increase C T R/(n:ℝ)^2 := by unfold increase; positivity
  refine ⟨hn, ?_, ?_⟩
  · intro H S hs hl
    by_cases hSH : Disjoint S H
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      have := card_erase_add_one hx
      obtain ⟨p,hp,q,hq,hd⟩ := pick_pair (S:=S.erase x) (by omega)
      have hne : S.erase x ≠ {p,q} := by
        intro he
        rw [he,card_pair hd] at this
        omega
      simpa only [if_neg hne, sub_zero] using next_row h g r ht hm hf hT hl hd hp hq hSH hx
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hSH
    rw [show Y u t (j+1) H S = 0 from X_compatible u t 1 (j+1) 0 H S x hx' hx, norm_zero]
    exact hn
  · intro H x y z hxy hxz hyz hx hy hz hl
    have hs : Disjoint ({x,y,z} : Site n) H := by simp [hx,hy,hz]
    have he : ({x,y,z} : Site n).erase x = {y,z} := by simp [hxy,hxz]
    have hl' : H.card+({x,y,z} : Site n).card ≤ L := by
      rw [card_insert_of_notMem (by simp [hxy,hxz]), card_pair hyz]
      exact hl
    have ha := next_row h g r ht hm hf hT hl' hyz (by rw [he]; simp) (by rw [he]; simp)
      hs (mem_insert_self _ _)
    simpa only [he, if_true, insert_union, singleton_union] using ha

end Pinned

end

end SteinerMaxima
