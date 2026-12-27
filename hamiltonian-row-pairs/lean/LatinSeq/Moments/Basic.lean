module

public import LatinSeq.Steps

@[expose] public section

/-!
# Centred edge variables: linear functionals, exact centring, switching

`cen j G e = 1_{e ∈ G} - p`. `Exch n j P`: the linear functional `P` only depends on the values on the `j`-regular
graphs and is invariant under the relabellings of the columns and of the symbols (`Emu n j` is the main example).
-/

namespace LatinSeq.Moments

open Finset Equiv
open scoped Classical

noncomputable section

variable {n j : ℕ}

/-- The centred edge variable. -/
def cen (j : ℕ) (G : Bip n) (e : Fin n × Fin n) : ℝ := (if G e.1 e.2 then 1 else 0) - pdens n j

/-- The product of the centred variables of `H`. -/
def aH (j : ℕ) (H : Finset (Fin n × Fin n)) (G : Bip n) : ℝ := ∏ e ∈ H, cen j G e

/-! ## Linear functionals on graphs -/

section Linear
variable (P : (Bip n → ℝ) →ₗ[ℝ] ℝ)

lemma P_add (f g : Bip n → ℝ) : P (fun G => f G + g G) = P f + P g := P.map_add f g
lemma P_sub (f g : Bip n → ℝ) : P (fun G => f G - g G) = P f - P g := P.map_sub f g
lemma P_neg (f : Bip n → ℝ) : P (fun G => -f G) = -P f := P.map_neg f
lemma P_mul (c : ℝ) (f : Bip n → ℝ) : P (fun G => c * f G) = c * P f := P.map_smul c f
lemma P_zero : P (fun _ => 0) = 0 := P.map_zero
lemma P_sum {ι : Type*} (s : Finset ι) (f : ι → Bip n → ℝ) :
    P (fun G => ∑ i ∈ s, f i G) = ∑ i ∈ s, P (f i) := by
  rw [← map_sum]; congr 1; ext G; rw [Finset.sum_apply]

end Linear

/-- `Emu n j` as a linear map. -/
def EL (n j : ℕ) : (Bip n → ℝ) →ₗ[ℝ] ℝ where
  toFun := Emu n j
  map_add' f g := by simp only [Emu, Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [Emu, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc, RingHom.id_apply]

lemma EL_apply (g : Bip n → ℝ) : EL n j g = Emu n j g := rfl

lemma EL_congr {f g : Bip n → ℝ} (h : ∀ G ∈ regs n j, f G = g G) : EL n j f = EL n j g := by
  rw [EL_apply, EL_apply, Emu, Emu, sum_congr rfl h]

lemma EL_mono {f g : Bip n → ℝ} (h : ∀ G ∈ regs n j, f G ≤ g G) : EL n j f ≤ EL n j g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma EL_const (hj : j ≤ n) (c : ℝ) : EL n j (fun _ => c) = c := by
  have : (0 : ℝ) < (regs n j).card := by exact_mod_cast card_pos.2 (regs_nonempty hj)
  rw [EL_apply, Emu, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ this.ne']

lemma EL_abs (f : Bip n → ℝ) : |EL n j f| ≤ EL n j fun G => |f G| := by
  rw [EL_apply, EL_apply, Emu, Emu, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma EL_abs_le (hj : j ≤ n) {f : Bip n → ℝ} {c : ℝ} (h : ∀ G ∈ regs n j, |f G| ≤ c) : |EL n j f| ≤ c :=
  (EL_abs f).trans ((EL_mono h).trans_eq (EL_const hj c))

/-! ## Relabellings -/

/-- Relabelling of the columns and of the symbols. -/
def rl (σ τ : Perm (Fin n)) (G : Bip n) : Bip n := fun c s => G (σ c) (τ s)

/-- Exchange of the columns and the symbols. -/
def tr (G : Bip n) : Bip n := fun c s => G s c

lemma rl_mem {G : Bip n} (hG : G ∈ regs n j) (σ τ : Perm (Fin n)) : rl σ τ G ∈ regs n j := by
  rw [mem_regs] at hG ⊢
  refine ⟨fun c => ?_, fun s => ?_⟩
  · rw [← hG.1 (σ c)]
    exact card_equiv τ fun i => by rw [mem_filter, mem_filter]; simp [rl]
  · rw [← hG.2 (τ s)]
    exact card_equiv σ fun i => by rw [mem_filter, mem_filter]; simp [rl]

lemma tr_mem {G : Bip n} (hG : G ∈ regs n j) : tr G ∈ regs n j := by
  rw [mem_regs] at hG ⊢
  exact ⟨hG.2, hG.1⟩

/-- A linear functional carried by the `j`-regular graphs and invariant under relabelling. -/
structure Exch (n j : ℕ) (P : (Bip n → ℝ) →ₗ[ℝ] ℝ) : Prop where
  congr : ∀ f g : Bip n → ℝ, (∀ G ∈ regs n j, f G = g G) → P f = P g
  rel : ∀ (σ τ : Perm (Fin n)) (f : Bip n → ℝ), P (fun G => f (rl σ τ G)) = P f

lemma exch_EL : Exch n j (EL n j) := by
  refine ⟨fun f g h => EL_congr h, fun σ τ f => ?_⟩
  rw [EL_apply, EL_apply, Emu, Emu]
  congr 1
  refine sum_nbij' (rl σ τ) (rl σ.symm τ.symm) (fun G hG => rl_mem hG _ _) (fun G hG => rl_mem hG _ _)
    (fun G _ => ?_) (fun G _ => ?_) (fun G _ => rfl) <;>
  · ext c s; simp [rl]

/-- Composition with the exchange of columns and symbols. -/
def flip (P : (Bip n → ℝ) →ₗ[ℝ] ℝ) : (Bip n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := P fun G => f (tr G)
  map_add' f g := P_add P _ _
  map_smul' c f := P_mul P c _

lemma Exch.flip {P : (Bip n → ℝ) →ₗ[ℝ] ℝ} (hP : Exch n j P) : Exch n j (Moments.flip P) :=
  ⟨fun _ _ h => hP.congr _ _ fun G hG => h _ (tr_mem hG), fun σ τ f => hP.rel τ σ fun G => f (tr G)⟩

/-! ## Centring -/

lemma pdens_nonneg : 0 ≤ pdens n j := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma pdens_le_one (h : j ≤ n) : pdens n j ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

lemma pdens_pos (hj : 1 ≤ j) (h : j ≤ n) : 0 < pdens n j :=
  div_pos (by exact_mod_cast hj) (by exact_mod_cast (by omega : 0 < n))

lemma abs_cen_le (h : j ≤ n) (G : Bip n) (e : Fin n × Fin n) : |cen j G e| ≤ 1 := by
  have h0 := pdens_nonneg (n := n) (j := j)
  have h1 := pdens_le_one h
  unfold cen
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

lemma abs_aH_le (h : j ≤ n) (H : Finset (Fin n × Fin n)) (G : Bip n) : |aH j H G| ≤ 1 := by
  rw [aH, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun e _ => abs_cen_le h G e

lemma cen_sq (G : Bip n) (e) :
    cen j G e * cen j G e = (1 - 2 * pdens n j) * cen j G e + pdens n j * (1 - pdens n j) := by
  unfold cen; split_ifs <;> ring

lemma aH_insert {H : Finset (Fin n × Fin n)} {e} (he : e ∉ H) (G : Bip n) :
    aH j (insert e H) G = aH j H G * cen j G e := by rw [aH, prod_insert he, mul_comm]; rfl

lemma aH_empty (G : Bip n) : aH j ∅ G = 1 := prod_empty

/-- The row sums vanish. -/
lemma sum_cen {G : Bip n} (hG : G ∈ regs n j) (x : Fin n) : ∑ y, cen j G (x, y) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos x).ne'
  unfold cen
  rw [sum_sub_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pdens]
  have := (mem_regs.1 hG).1 x
  simp only [this]
  field_simp
  ring

/-- `f` does not change under the relabellings of the symbols fixing `V`. -/
def InvR (V : Finset (Fin n)) (f : Bip n → ℝ) : Prop :=
  ∀ τ : Perm (Fin n), (∀ y ∈ V, τ y = y) → ∀ G, f (rl 1 τ G) = f G

/-- `f` does not change under the relabellings of the columns fixing `V`. -/
def InvL (V : Finset (Fin n)) (f : Bip n → ℝ) : Prop :=
  ∀ σ : Perm (Fin n), (∀ y ∈ V, σ y = y) → ∀ G, f (rl σ 1 G) = f G

lemma invR_aH {V : Finset (Fin n)} {H : Finset (Fin n × Fin n)} (h : ∀ e ∈ H, e.2 ∈ V) : InvR V (aH j H) :=
  fun τ hτ G => prod_congr rfl fun e he => by simp [cen, rl, hτ _ (h e he)]

lemma invL_aH {V : Finset (Fin n)} {H : Finset (Fin n × Fin n)} (h : ∀ e ∈ H, e.1 ∈ V) : InvL V (aH j H) :=
  fun τ hτ G => prod_congr rfl fun e he => by simp [cen, rl, hτ _ (h e he)]

variable {P : (Bip n → ℝ) →ₗ[ℝ] ℝ}

/-- Centring at a new symbol. -/
lemma Exch.centR (hP : Exch n j P) {V : Finset (Fin n)} {f : Bip n → ℝ} (hf : InvR V f) (x : Fin n) {y : Fin n}
    (hy : y ∉ V) :
    ((n : ℝ) - V.card) * P (fun G => f G * cen j G (x, y)) = -∑ z ∈ V, P fun G => f G * cen j G (x, z) := by
  have sym : ∀ z ∈ Vᶜ, P (fun G => f G * cen j G (x, z)) = P fun G => f G * cen j G (x, y) := by
    intro z hz
    rw [← hP.rel 1 (swap z y) fun G => f G * cen j G (x, y)]
    congr 1; ext G
    rw [hf (swap z y) fun w hw => swap_apply_of_ne_of_ne (fun h => mem_compl.1 hz (by rwa [← h]))
      fun h => hy (by rwa [← h])]
    simp [cen, rl]
  have total : ∑ z, P (fun G => f G * cen j G (x, z)) = 0 := by
    rw [← P_sum P univ fun z G => f G * cen j G (x, z), hP.congr _ (fun _ => 0), P_zero]
    intro G hG
    rw [← mul_sum, sum_cen hG, mul_zero]
  have hV : V.card ≤ n := (card_le_univ V).trans_eq (Fintype.card_fin n)
  rw [← sum_add_sum_compl V, sum_congr rfl sym, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hV] at total
  linarith

/-- Centring at a new column. -/
lemma Exch.centL (hP : Exch n j P) {V : Finset (Fin n)} {f : Bip n → ℝ} (hf : InvL V f) (y : Fin n) {x : Fin n}
    (hx : x ∉ V) :
    ((n : ℝ) - V.card) * P (fun G => f G * cen j G (x, y)) = -∑ z ∈ V, P fun G => f G * cen j G (z, y) :=
  hP.flip.centR (V := V) (f := fun G => f (tr G)) (fun τ hτ G => hf τ hτ (tr G)) y hx

/-! ## Moments of order at most two, exactly -/

lemma Exch.one (hP : Exch n j P) (e : Fin n × Fin n) : P (fun G => cen j G e) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos e.1).ne'
  have h := hP.centR (V := ∅) (f := fun _ => 1) (fun _ _ _ => rfl) e.1 (y := e.2) (notMem_empty _)
  simp only [card_empty, Nat.cast_zero, sub_zero, one_mul, sum_empty, neg_zero] at h
  exact (mul_eq_zero.1 h).resolve_left hn

lemma Exch.sq (hP : Exch n j P) (h1 : P (fun _ => 1) = 1) (e : Fin n × Fin n) :
    P (fun G => cen j G e * cen j G e) = pdens n j * (1 - pdens n j) := by
  simp only [cen_sq]
  rw [P_add P (fun G => (1 - 2 * pdens n j) * cen j G e) fun _ => pdens n j * (1 - pdens n j),
    P_mul P _ fun G => cen j G e, hP.one, mul_zero, zero_add]
  have := P_mul P (pdens n j * (1 - pdens n j)) fun _ => 1
  simpa [h1] using this

lemma Exch.row (hP : Exch n j P) (h1 : P (fun _ => 1) = 1) (hn : 2 ≤ n) (x : Fin n) {y z : Fin n} (h : y ≠ z) :
    P (fun G => cen j G (x, z) * cen j G (x, y)) = -(pdens n j * (1 - pdens n j)) / (n - 1) := by
  have hn' : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    intro h; linarith
  have h := hP.centR (V := {z}) (f := fun G => cen j G (x, z))
    (fun τ hτ G => by simp [cen, rl, hτ z (mem_singleton_self z)]) x (y := y) (by simpa using h)
  rw [card_singleton, Nat.cast_one, sum_singleton, hP.sq h1] at h
  rw [eq_div_iff hn', ← h, mul_comm]

lemma Exch.col (hP : Exch n j P) (h1 : P (fun _ => 1) = 1) (hn : 2 ≤ n) (y : Fin n) {x z : Fin n} (h : x ≠ z) :
    P (fun G => cen j G (z, y) * cen j G (x, y)) = -(pdens n j * (1 - pdens n j)) / (n - 1) :=
  hP.flip.row h1 hn y h

lemma Exch.disj (hP : Exch n j P) (h1 : P (fun _ => 1) = 1) (hn : 2 ≤ n) {x z y w : Fin n} (h : x ≠ z)
    (h' : y ≠ w) :
    P (fun G => cen j G (z, w) * cen j G (x, y)) = pdens n j * (1 - pdens n j) / (n - 1) ^ 2 := by
  have hn' : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    intro h; linarith
  have h := hP.centR (V := {w}) (f := fun G => cen j G (z, w))
    (fun τ hτ G => by simp [cen, rl, hτ w (mem_singleton_self w)]) x (y := y) (by simpa using h')
  rw [card_singleton, Nat.cast_one, sum_singleton, hP.col h1 hn w (by assumption)] at h
  field_simp at h ⊢
  linarith

/-! ## Switching -/

/-- The switching of the rows `u`, `a` at the symbols `v`, `b`. -/
def sw (u a v b : Fin n) (G : Bip n) : Bip n := fun c s => if c = u ∨ c = a then G c (swap v b s) else G c s

lemma sw_sw (u a v b : Fin n) (G : Bip n) : sw u a v b (sw u a v b G) = G := by
  ext c s; by_cases h : c = u ∨ c = a <;> simp [sw, h]

lemma sw_mem {u a v b : Fin n} {G : Bip n} (hG : G ∈ regs n j) (h1 : G u v ↔ G a b) (h2 : G u b ↔ G a v) :
    sw u a v b G ∈ regs n j := by
  rw [mem_regs] at hG ⊢
  refine ⟨fun c => ?_, fun s => ?_⟩
  · rw [← hG.1 c]
    by_cases h : c = u ∨ c = a
    · exact card_equiv (swap v b) fun i => by rw [mem_filter, mem_filter]; simp [sw, h]
    · exact congrArg card (filter_congr fun i _ => by simp [sw, h])
  · rw [← hG.2 s]
    by_cases h : s = v ∨ s = b
    · refine card_equiv (swap u a) fun c => ?_
      rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and, sw]
      by_cases hu : c = u
      · subst hu
        rcases h with rfl | rfl <;> simp [h1, h2]
      by_cases ha : c = a
      · subst ha
        rcases h with rfl | rfl <;> simp [h1, h2]
      · rw [if_neg (by tauto), swap_apply_of_ne_of_ne hu ha]
    · refine congrArg card (filter_congr fun i _ => ?_)
      have : swap v b s = s := swap_apply_of_ne_of_ne (fun e => h (Or.inl e)) fun e => h (Or.inr e)
      simp [sw, this]

/-- The switching identity; `f` must not depend on the four entries. -/
lemma switch {u a v b : Fin n} (hua : u ≠ a) (hvb : v ≠ b) (f : Bip n → ℝ)
    (hf : ∀ G, f (sw u a v b G) = f G) :
    EL n j (fun G => if (G u v ∧ G a b) ∧ ¬G u b ∧ ¬G a v then f G else 0) =
      EL n j fun G => if (G u b ∧ G a v) ∧ ¬G u v ∧ ¬G a b then f G else 0 := by
  rw [EL_apply, EL_apply, Emu, Emu, ← sum_filter, ← sum_filter]
  congr 1
  refine sum_nbij' (sw u a v b) (sw u a v b) (fun G hG => ?_) (fun G hG => ?_) (fun G _ => sw_sw _ _ _ _ G)
    (fun G _ => sw_sw _ _ _ _ G) fun G _ => (hf G).symm
  all_goals
    obtain ⟨h1, h2⟩ := mem_filter.1 hG
    refine mem_filter.2 ⟨sw_mem h1 (by tauto) (by tauto), ?_⟩
    simp only [sw, true_or, or_true, if_true, swap_apply_left, swap_apply_right]
    tauto

lemma aH_sw {u a v b : Fin n} {H : Finset (Fin n × Fin n)} (h1 : (u, v) ∉ H) (h2 : (a, b) ∉ H) (h3 : (u, b) ∉ H)
    (h4 : (a, v) ∉ H) (G : Bip n) : aH j H (sw u a v b G) = aH j H G := by
  refine prod_congr rfl fun e he => ?_
  obtain ⟨c, s⟩ := e
  have key : sw u a v b G c s = G c s := by
    unfold sw
    split_ifs with h
    · rw [swap_apply_of_ne_of_ne]
      · rintro rfl; rcases h with rfl | rfl <;> contradiction
      · rintro rfl; rcases h with rfl | rfl <;> contradiction
    · rfl
  simp only [cen, key]

/-- The switching identity in the centred variables. -/
lemma switch_centred {u a v b : Fin n} (hua : u ≠ a) (hvb : v ≠ b) {H : Finset (Fin n × Fin n)}
    (h1 : (u, v) ∉ H) (h2 : (a, b) ∉ H) (h3 : (u, b) ∉ H) (h4 : (a, v) ∉ H) :
    EL n j (fun G => aH j H G * (pdens n j * (1 - pdens n j) *
        (cen j G (u, v) + cen j G (a, b) - cen j G (u, b) - cen j G (a, v)) +
        (1 - 2 * pdens n j) * (cen j G (u, v) * cen j G (a, b) - cen j G (u, b) * cen j G (a, v)) +
        (cen j G (u, v) + cen j G (a, b)) * (cen j G (u, b) * cen j G (a, v)) -
        cen j G (u, v) * cen j G (a, b) * (cen j G (u, b) + cen j G (a, v)))) = 0 := by
  have h := switch (j := j) hua hvb (aH j H) (aH_sw h1 h2 h3 h4)
  rw [← sub_eq_zero, ← P_sub] at h
  rw [← h]
  congr 1; ext G
  have e1 : ∀ A B C D : Prop, (if (A ∧ B) ∧ ¬C ∧ ¬D then aH j H G else 0) - (if (C ∧ D) ∧ ¬A ∧ ¬B then aH j H G else 0)
      = aH j H G * ((if A then 1 else 0) * (if B then 1 else 0) * (1 - if C then 1 else 0) * (1 - if D then 1 else 0) -
        (if C then 1 else 0) * (if D then 1 else 0) * (1 - if A then 1 else 0) * (1 - if B then 1 else 0)) := by
    intro A B C D
    by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp [hA, hB, hC, hD]
  rw [e1]
  simp only [cen]
  ring

end

end LatinSeq.Moments
