module

public import SteinerMatchings.PhaseGap
public import SteinerMatchings.Slices.Product

@[expose] public section

/-! Product densities with all proper marginals uniform. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox

namespace Laws

variable {d n r : ℕ}

abbrev Table (d n : ℕ) := Word d n → ℝ

/-- Densities relative to the product of the uniform distributions. -/
structure Balanced (w : Table d n) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  line : ∀ (i : Fin d) (x : Word d n), ∑ t, w (Function.update x i t) = (n:ℝ)

def Symmetric (w : Table d n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) x, w (x ∘ σ) = w x

def density (w : Table d n) (x : Word d n) : ℝ := w x / (n:ℝ)^d

def cons (i : Fin n) (y : Word d n) : Word (d+1) n := Fin.cons i y

@[simp] theorem cons_zero (i : Fin n) (y : Word d n) : cons i y 0 = i := rfl
@[simp] theorem cons_succ (i : Fin n) (y : Word d n) (j : Fin d) :
    cons i y j.succ = y j := Fin.cons_succ _ _ _

@[simp] theorem card_word (d n : ℕ) : Fintype.card (Word d n) = n^d := by
  simp [Word,Fintype.card_fun]

theorem sum_cons {M : Type*} [AddCommMonoid M] (f : Word (d+1) n → M) :
    ∑ x, f x = ∑ i, ∑ y : Word d n, f (cons i y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Fin n)) f,Fintype.sum_prod_type]
  rfl

theorem update_cons (i t : Fin n) (y : Word d n) :
    Function.update (cons i y) 0 t = cons t y := by
  ext j
  cases j using Fin.cases <;> simp

theorem cons_update (i t : Fin n) (y : Word d n) (j : Fin d) :
    Function.update (cons i y) j.succ t = cons i (Function.update y j t) := by
  ext k
  cases k using Fin.cases <;> simp [Function.update_apply,Ne.symm (Fin.succ_ne_zero j)]

variable {w : Table d n}

/-- Summing out any unused coordinate erases the density. -/
theorem Balanced.ignore (h : Balanced w) (i : Fin d) (f : Word d n → ℝ)
    (hf : ∀ x t, f (Function.update x i t) = f x) :
    ∑ x, w x * f x = ∑ x, f x := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Fin n) i) (fun x => w x * f x),
      ← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Fin n) i) f,
      Fintype.sum_prod_type,Fintype.sum_prod_type]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl ?_
    intro y _
    change (∑ t, w (i.insertNth t y) * f (i.insertNth t y)) =
      ∑ t, f (i.insertNth t y)
    by_cases hn : 0 < n
    · let u : Fin n := ⟨0,hn⟩
      have hh (t : Fin n) : f (i.insertNth t y) = f (i.insertNth u y) := by
        simpa only [Fin.update_insertNth] using hf (i.insertNth u y) t
      have hl := h.line i (i.insertNth u y)
      simp only [Fin.update_insertNth] at hl
      simp only [hh,← sum_mul,hl,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    · have h0 : n = 0 := by omega
      subst n
      simp

theorem Balanced.mass (h : Balanced w) (hd : 0 < d) :
    ∑ x, w x = (n:ℝ)^d := by
  simpa using h.ignore ⟨0,hd⟩ (fun _ => 1) (fun _ _ => rfl)

theorem Balanced.total (h : Balanced w) (hd : 0 < d) (hn : 0 < n) :
    ∑ x, density w x = 1 := by
  unfold density
  rw [← sum_div,h.mass hd,div_self (by positivity)]

theorem Balanced.head {w : Table (d+1) n} (h : Balanced w) (hn : 0 < n)
    (y : Word d n) : ∑ i, w (cons i y) = (n:ℝ) := by
  simpa only [update_cons] using h.line 0 (cons ⟨0,hn⟩ y)

theorem Balanced.tail {w : Table (d+1) n} (h : Balanced w) (i : Fin n) :
    Balanced (fun y : Word d n => w (cons i y)) where
  nonneg _ := h.nonneg _
  line j y := by simpa only [cons_update] using h.line j.succ (cons i y)

theorem Balanced.tail_sum {w : Table (d+1) n} (h : Balanced w) (hd : 0 < d)
    (i : Fin n) : ∑ y : Word d n, w (cons i y) = (n:ℝ)^d :=
  (h.tail i).mass hd

theorem Balanced.proper {w : Table d n} (h : Balanced w) (i : Fin d)
    (f : Word d n → ℂ) (hf : ∀ x t, f (Function.update x i t) = f x) :
    ∑ x, (w x:ℂ) * f x = ∑ x, f x := by
  apply Complex.ext
  · simpa [Complex.mul_re] using
      h.ignore i (fun x => (f x).re) (fun x t => by rw [hf])
  · simpa [Complex.mul_im] using
      h.ignore i (fun x => (f x).im) (fun x t => by rw [hf])

end Laws

end

end SteinerMatchings
