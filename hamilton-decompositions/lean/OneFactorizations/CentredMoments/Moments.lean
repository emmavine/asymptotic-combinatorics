module

public import OneFactorizations.Inclusion.Main

@[expose] public section

/-!
# Centred edge variables: exact centring at new vertices and reduction of repeated edges
-/

namespace OneFactorizations.CentredMoments

open Finset Equiv OneFactorizations.Inclusion
open scoped Classical

noncomputable section

variable {N j : ℕ}

/-- The centred edge variable `1_{e ∈ G} - p`. -/
def cen (j : ℕ) (G : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) : ℝ := ind G e - pr N j

/-- The monomial of a set of edges `H` times the factors of a list `l`. -/
def F (j : ℕ) (H : Finset (Sym2 (Fin N))) (l : List (Sym2 (Fin N))) (G : SimpleGraph (Fin N)) :
    ℝ :=
  (∏ e ∈ H, cen j G e) * (l.map (cen j G)).prod

/-- Sum of `F` over the `j`-regular graphs. -/
def S (j : ℕ) (H : Finset (Sym2 (Fin N))) (l : List (Sym2 (Fin N))) : ℝ :=
  ∑ G ∈ regs N j, F j H l G

/-- The unnormalised centred moment of `H`. -/
def Mo (j : ℕ) (H : Finset (Sym2 (Fin N))) : ℝ := S j H []

def NonLoop (H : Finset (Sym2 (Fin N))) : Prop := ∀ e ∈ H, ¬e.IsDiag

lemma F_nil (H : Finset (Sym2 (Fin N))) (G : SimpleGraph (Fin N)) :
    F j H [] G = ∏ e ∈ H, cen j G e := by simp [F]

lemma F_cons (H : Finset (Sym2 (Fin N))) (e) (l) (G : SimpleGraph (Fin N)) :
    F j H (e :: l) G = F j H l G * cen j G e := by
  simp only [F, List.map_cons, List.prod_cons]; ring

lemma S_swap (H : Finset (Sym2 (Fin N))) (e₁ e₂) (l) :
    S j H (e₁ :: e₂ :: l) = S j H (e₂ :: e₁ :: l) := by
  refine sum_congr rfl fun G _ => ?_
  rw [F_cons, F_cons, F_cons, F_cons]; ring

lemma F_insert {H : Finset (Sym2 (Fin N))} {e} (he : e ∉ H) (l) (G : SimpleGraph (Fin N)) :
    F j H (e :: l) G = F j (insert e H) l G := by
  simp only [F, prod_insert he, List.map_cons, List.prod_cons]; ring

lemma S_insert {H : Finset (Sym2 (Fin N))} {e} (he : e ∉ H) (l) :
    S j H (e :: l) = S j (insert e H) l :=
  sum_congr rfl fun G _ => F_insert he l G

lemma S_two {H : Finset (Sym2 (Fin N))} {e₁ e₂} (h1 : e₁ ∉ H) (h2 : e₂ ∉ H) (h12 : e₁ ≠ e₂) :
    S j H [e₁, e₂] = Mo j (insert e₂ (insert e₁ H)) := by
  rw [S_insert h1, S_insert (by simp [h2, Ne.symm h12])]
  rfl

lemma cen_sq (G : SimpleGraph (Fin N)) (e) :
    cen j G e * cen j G e = (1 - 2 * pr N j) * cen j G e + pr N j * (1 - pr N j) := by
  have := ind_mul_self G e
  unfold cen
  linear_combination this

lemma S_sq (H : Finset (Sym2 (Fin N))) (e) (l) :
    S j H (e :: e :: l) =
      (1 - 2 * pr N j) * S j H (e :: l) + pr N j * (1 - pr N j) * S j H l := by
  unfold S
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun G _ => ?_
  rw [F_cons, F_cons]
  linear_combination (F j H l G) * cen_sq (j := j) G e

/-! ## Symmetry -/

/-- `f` does not change under the permutations fixing `V`. -/
def Inv (V : Finset (Fin N)) (f : SimpleGraph (Fin N) → ℝ) : Prop :=
  ∀ σ : Perm (Fin N), (∀ x ∈ V, σ x = x) → ∀ G, f (G.comap σ) = f G

lemma cen_comap_fix {V : Finset (Fin N)} (σ : Perm (Fin N)) (hσ : ∀ x ∈ V, σ x = x)
    (G : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) (he : ∀ x ∈ e, x ∈ V) :
    cen j (G.comap σ) e = cen j G e := by
  have h : e.map σ = e := by
    refine (Sym2.map_congr (g := id) fun x hx => ?_).trans (by simp)
    exact hσ x (he x hx)
  unfold cen
  rw [ind_comap_map, h]

lemma inv_F {V : Finset (Fin N)} {H l} (hH : ∀ e ∈ H, ∀ x ∈ e, x ∈ V)
    (hl : ∀ e ∈ l, ∀ x ∈ e, x ∈ V) : Inv V (F j H l) := by
  intro σ hσ G
  unfold F
  congr 1
  · exact prod_congr rfl fun e he => cen_comap_fix σ hσ G e (hH e he)
  · exact congrArg List.prod (List.map_congr_left fun e he => cen_comap_fix σ hσ G e (hl e he))

/-- The row sums of the centred matrix vanish. -/
lemma sum_cen (hN : 2 ≤ N) {G : SimpleGraph (Fin N)} (hG : G ∈ regs N j) (x : Fin N) :
    ∑ y ∈ univ.erase x, cen j G s(x, y) = 0 := by
  have h1 : ∑ y ∈ univ.erase x, ind G s(x, y) = j := by
    rw [sum_erase (f := fun y => ind G s(x, y)) _ (ind_diag G x), sum_ind hG x]
  have h2 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    intro h; linarith
  unfold cen
  rw [sum_sub_distrib, h1, sum_const, card_erase_of_mem (mem_univ x), card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, pr]
  field_simp
  ring

/-- Centring at one new vertex `a` attached to `v ∈ V`. -/
lemma pendant (hN : 2 ≤ N) {V : Finset (Fin N)} {f} (hf : Inv V f) {v a : Fin N} (hv : v ∈ V)
    (ha : a ∉ V) :
    ((N - V.card : ℕ) : ℝ) * ∑ G ∈ regs N j, f G * cen j G s(v, a) =
      -∑ c ∈ V.erase v, ∑ G ∈ regs N j, f G * cen j G s(v, c) := by
  have sym : ∀ y ∈ Vᶜ, ∑ G ∈ regs N j, f G * cen j G s(v, y) =
      ∑ G ∈ regs N j, f G * cen j G s(v, a) := by
    intro y hy
    obtain ⟨σ, hσ, hi⟩ := exists_perm V (fun _ : Fin 1 => y) (fun _ => a)
      (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
      (fun _ => mem_compl.1 hy) (fun _ => ha)
    rw [← sum_regs_comap σ (fun G => f G * cen j G s(v, y))]
    refine (sum_congr rfl fun G _ => ?_).symm
    unfold cen
    rw [hf σ hσ, ind_comap, hσ v hv, hi 0]
  have total : ∑ y ∈ univ.erase v, ∑ G ∈ regs N j, f G * cen j G s(v, y) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun G hG => ?_
    rw [← mul_sum, sum_cen hN hG, mul_zero]
  have split : univ.erase v = Vᶜ ∪ V.erase v := by
    ext y
    by_cases hy : y ∈ V
    · simp [hy]
    · have : y ≠ v := fun e => hy (e ▸ hv)
      simp [hy, this]
  have dis : Disjoint Vᶜ (V.erase v) :=
    disjoint_left.2 fun y hy hm => (mem_compl.1 hy) (mem_of_mem_erase hm)
  rw [split, sum_union dis, sum_congr rfl sym, sum_const, card_compl, Fintype.card_fin,
    nsmul_eq_mul] at total
  linarith

/-- Centring for an edge between two new vertices. -/
lemma disjoint_edge (hN : 2 ≤ N) {V : Finset (Fin N)} {f} (hf : Inv V f) {a b : Fin N}
    (hab : a ≠ b) (ha : a ∉ V) (hb : b ∉ V) :
    (((N - V.card : ℕ) : ℝ) * ((N - V.card - 1 : ℕ) : ℝ)) *
        ∑ G ∈ regs N j, f G * cen j G s(a, b) =
      ∑ x ∈ V, ∑ y ∈ V.erase x, ∑ G ∈ regs N j, f G * cen j G s(x, y) := by
  have inj : ∀ x y : Fin N, x ≠ y → (![x, y] : Fin 2 → Fin N).Injective := by
    intro x y hxy i k hik
    fin_cases i <;> fin_cases k <;> simp_all [eq_comm]
  have sym : ∀ x ∈ Vᶜ, ∀ y ∈ Vᶜ.erase x, ∑ G ∈ regs N j, f G * cen j G s(x, y) =
      ∑ G ∈ regs N j, f G * cen j G s(a, b) := by
    intro x hx y hy
    have hxy : x ≠ y := (ne_of_mem_erase hy).symm
    have hyV := mem_compl.1 (mem_of_mem_erase hy)
    obtain ⟨σ, hσ, hi⟩ := exists_perm V ![x, y] ![a, b] (inj _ _ hxy) (inj _ _ hab)
      (fun i => by fin_cases i; exacts [mem_compl.1 hx, hyV])
      (fun i => by fin_cases i <;> assumption)
    rw [← sum_regs_comap σ (fun G => f G * cen j G s(x, y))]
    refine (sum_congr rfl fun G _ => ?_).symm
    have h0 : σ x = a := hi 0
    have h1 : σ y = b := hi 1
    unfold cen
    rw [hf σ hσ, ind_comap, h0, h1]
  have pointwise : ∀ G ∈ regs N j,
      ∑ x ∈ Vᶜ, ∑ y ∈ Vᶜ.erase x, cen j G s(x, y) =
        ∑ x ∈ V, ∑ y ∈ V.erase x, cen j G s(x, y) := by
    intro G hG
    have r1 : ∀ x ∈ Vᶜ, ∑ y ∈ Vᶜ.erase x, cen j G s(x, y) = -∑ y ∈ V, cen j G s(x, y) := by
      intro x hx
      have split : univ.erase x = Vᶜ.erase x ∪ V := by
        ext y
        by_cases hy : y ∈ V
        · have : y ≠ x := fun e => (mem_compl.1 hx) (e ▸ hy)
          simp [hy, this]
        · simp [hy]
      have dis : Disjoint (Vᶜ.erase x) V :=
        disjoint_left.2 fun y hy hm => mem_compl.1 (mem_of_mem_erase hy) hm
      have := sum_cen hN hG x
      rw [split, sum_union dis] at this
      linarith
    have r2 : ∀ y ∈ V, ∑ x ∈ Vᶜ, cen j G s(x, y) = -∑ x ∈ V.erase y, cen j G s(y, x) := by
      intro y hy
      have split : univ.erase y = Vᶜ ∪ V.erase y := by
        ext z
        by_cases hz : z ∈ V
        · simp [hz]
        · have : z ≠ y := fun e => hz (e ▸ hy)
          simp [hz, this]
      have dis : Disjoint Vᶜ (V.erase y) :=
        disjoint_left.2 fun z hz hm => (mem_compl.1 hz) (mem_of_mem_erase hm)
      have := sum_cen hN hG y
      rw [split, sum_union dis] at this
      simp only [Sym2.eq_swap (b := y)]
      linarith
    rw [sum_congr rfl r1, sum_neg_distrib, sum_comm, sum_congr rfl r2, sum_neg_distrib, neg_neg]
  have lhs : ∑ x ∈ Vᶜ, ∑ y ∈ Vᶜ.erase x, ∑ G ∈ regs N j, f G * cen j G s(x, y) =
      (((N - V.card : ℕ) : ℝ) * ((N - V.card - 1 : ℕ) : ℝ)) *
        ∑ G ∈ regs N j, f G * cen j G s(a, b) := by
    have inner : ∀ x ∈ Vᶜ, ∑ y ∈ Vᶜ.erase x, ∑ G ∈ regs N j, f G * cen j G s(x, y) =
        ((N - V.card - 1 : ℕ) : ℝ) * ∑ G ∈ regs N j, f G * cen j G s(a, b) := by
      intro x hx
      rw [sum_congr rfl (sym x hx), sum_const, card_erase_of_mem hx, card_compl,
        Fintype.card_fin, nsmul_eq_mul]
    rw [sum_congr rfl inner, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have comm : ∀ A : Finset (Fin N), ∀ B : Fin N → Finset (Fin N),
      ∑ x ∈ A, ∑ y ∈ B x, ∑ G ∈ regs N j, f G * cen j G s(x, y) =
        ∑ G ∈ regs N j, f G * ∑ x ∈ A, ∑ y ∈ B x, cen j G s(x, y) := by
    intro A B
    simp only [mul_sum]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  rw [← lhs, comm, comm]
  exact sum_congr rfl fun G hG => by rw [pointwise G hG]

/-! ## Repeated edges -/

/-- If all moments of at most `K` edges are bounded by `p^e B(e)`, the same holds, up to `2^|l|`,
for the monomials with `|l|` further factors, repetitions allowed. -/
lemma rep_bound {K : ℕ} {R : ℝ} {B : ℕ → ℝ} (hR : 0 ≤ R) (hB0 : ∀ k, 0 ≤ B k) (hB : Antitone B)
    (hp0 : 0 ≤ pr N j) (hp1 : pr N j ≤ 1)
    (h : ∀ H : Finset (Sym2 (Fin N)), NonLoop H → H.card ≤ K →
      |Mo j H| ≤ pr N j ^ H.card * B H.card * R) :
    ∀ (l : List (Sym2 (Fin N))) (H : Finset (Sym2 (Fin N))), NonLoop H → (∀ e ∈ l, ¬e.IsDiag) →
      H.card + l.length ≤ K →
      |S j H l| ≤ 2 ^ l.length * (pr N j ^ H.card * B (H.card - l.length) * R) := by
  intro l
  induction l with
  | nil =>
    intro H hH _ hK
    simpa [Mo] using h H hH (by simpa using hK)
  | cons e l ih =>
    intro H hH hl hK
    simp only [List.length_cons] at hK ⊢
    have he : ¬e.IsDiag := hl e (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, ¬x.IsDiag := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have key : ∀ a b : ℕ, H.card ≤ a → H.card - (l.length + 1) ≤ b →
        pr N j ^ a * B b * R ≤ pr N j ^ H.card * B (H.card - (l.length + 1)) * R := by
      intro a b ha hb
      refine mul_le_mul_of_nonneg_right ?_ hR
      exact mul_le_mul (pow_le_pow_of_le_one hp0 hp1 ha) (hB hb) (hB0 _) (pow_nonneg hp0 _)
    set T := pr N j ^ H.card * B (H.card - (l.length + 1)) * R with hT
    have hT0 : 0 ≤ T := by
      have := hB0 (H.card - (l.length + 1)); rw [hT]; positivity
    have h2 : (0 : ℝ) ≤ 2 ^ l.length := by positivity
    have goal : (2 : ℝ) ^ (l.length + 1) * T = 2 ^ l.length * T + 2 ^ l.length * T := by ring
    by_cases heH : e ∈ H
    · have hcard := card_erase_add_one heH
      have hH' : NonLoop (H.erase e) := fun x hx => hH x (mem_of_mem_erase hx)
      have heE : e ∉ H.erase e := notMem_erase _ _
      have i1 : S j H (e :: l) = S j (H.erase e) (e :: e :: l) := by
        rw [S_insert heE, insert_erase heH]
      have i2 : S j (H.erase e) (e :: l) = S j H l := by
        rw [S_insert heE, insert_erase heH]
      rw [i1, S_sq, i2, goal]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        have c : |1 - 2 * pr N j| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        refine (mul_le_of_le_one_left (abs_nonneg _) c).trans ?_
        refine (ih H hH hl' (by omega)).trans (mul_le_mul_of_nonneg_left ?_ h2)
        exact key _ _ le_rfl (by omega)
      · have c0 : 0 ≤ pr N j * (1 - pr N j) := mul_nonneg hp0 (by linarith)
        have c1 : pr N j * (1 - pr N j) ≤ pr N j := mul_le_of_le_one_right hp0 (by linarith)
        rw [abs_mul, abs_of_nonneg c0]
        refine (mul_le_mul c1 (ih (H.erase e) hH' hl' (by omega)) (abs_nonneg _) hp0).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ h2
        have : pr N j * (pr N j ^ (H.erase e).card * B ((H.erase e).card - l.length) * R) =
            pr N j ^ H.card * B ((H.erase e).card - l.length) * R := by
          rw [← hcard, pow_succ]; ring
        rw [this]
        exact key _ _ le_rfl (by omega)
    · have hc : (insert e H).card = H.card + 1 := card_insert_of_notMem heH
      have hH' : NonLoop (insert e H) := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        exacts [he, hH x hx]
      rw [S_insert heH]
      refine (ih _ hH' hl' (by omega)).trans ?_
      refine (mul_le_mul_of_nonneg_left (key _ _ (by omega) (by omega)) h2).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hT0

end

end OneFactorizations.CentredMoments
