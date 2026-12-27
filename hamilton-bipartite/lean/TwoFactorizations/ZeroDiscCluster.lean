module

public import TwoFactorizations.ZeroDisc

/-!
# The cluster estimate with a second field

`F_W(T, k) = Σ_{S ⊆ T} haf C (1_S) E_W [∏_S h ∏_{T∖S} u ∏_{Tᶜ} ξ^{k}]`. By Wick's theorem in the second field, a
site `a ∈ T` is either alone, with the function `u`, or paired with `w ∈ T`, with weight `C a w` and the function
`h` at both. The one-field induction of the library `OneFactorizations` extends to this sum: the pairs only add
`2 L_C H²` to the ratio and `2 L_C H' H` to the derivative bound.
-/

@[expose] public section

namespace TwoFactorizations

open Finset
open OneFactorizations.ClusterExpansion (haf ind e1 E Adm der der2 prod_der2 Adm_der2 Adm_single Bd Ws Bd_Ws Ws_symm
  Ws_one E_split E_summable E_deriv Good Setup wt beta beta_nonneg beta_succ beta_zero haf_bound haf_wick haf_factor
  haf_congr haf_zero rst)
open scoped Classical Topology

noncomputable section

variable {N : ℕ}

/-- The data of the second field and the smallness conditions. -/
structure Setup2 (N : ℕ) extends Setup N where
  C : Fin N → Fin N → ℂ
  h : ℕ → ℂ
  Lz : ℝ
  H : ℝ
  H' : ℝ
  C_symm : ∀ a b, C a b = C b a
  C_diag : ∀ a, C a a = 0
  C_row : ∀ a, ∑ b, ‖C a b‖ ≤ Lz
  Lz_pos : 0 ≤ Lz
  h_sum : Summable fun m => ‖h m‖ * beta ρ m * 2 ^ m
  h_le : ∑' m, ‖h m‖ * beta ρ m * 2 ^ m ≤ H
  dh_sum : Summable fun m => ‖der h m‖ * beta ρ m * 2 ^ m
  dh_le : ∑' m, ‖der h m‖ * beta ρ m * 2 ^ m ≤ H'
  dh_adm : Adm ρ (der (der h))
  small : θ + 2 * Lz * H ^ 2 ≤ 1 / 2
  small' : 2 * L * (B + 2 * Lz * H' * H) ≤ ρ

/-- The site functions: `h` on `S`, `u` on `T ∖ S`, the monomial `ξ^{k_a}` outside `T`. -/
def phiT (u h : ℕ → ℂ) (T S : Finset (Fin N)) (k : Fin N → ℕ) : Fin N → ℕ → ℂ :=
  fun a => if a ∈ S then h else if a ∈ T then u else Pi.single (k a) 1

namespace Setup2

variable (S : Setup2 N)

lemma H_nonneg : 0 ≤ S.H := le_trans (tsum_nonneg fun _ =>
  mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg S.ρ_pos.le _)) (by positivity)) S.h_le

lemma H'_nonneg : 0 ≤ S.H' := le_trans (tsum_nonneg fun _ =>
  mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg S.ρ_pos.le _)) (by positivity)) S.dh_le

lemma B_nonneg : 0 ≤ S.B := le_trans (tsum_nonneg fun _ =>
  mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg S.ρ_pos.le _)) (by positivity)) S.b_small

/-- The weight of a set of second-field sites. -/
def c (U : Finset (Fin N)) : ℂ := haf S.C (ind U)

/-- `F_W(T, k)`. -/
def F (W : Fin N → Fin N → ℂ) (T : Finset (Fin N)) (k : Fin N → ℕ) : ℂ :=
  ∑ U ∈ T.powerset, S.c U * E W (phiT S.u S.h T U k)

/-- `F_W(T, k)` with the functions at the site `a` replaced by `vu` (alone) and `vh` (paired). -/
def Fa (W : Fin N → Fin N → ℂ) (T : Finset (Fin N)) (k : Fin N → ℕ) (a : Fin N) (vu vh : ℕ → ℂ) : ℂ :=
  ∑ U ∈ T.powerset, S.c U * E W (Function.update (phiT S.u S.h T U k) a (if a ∈ U then vh else vu))

lemma Fa_self (W : Fin N → Fin N → ℂ) {T : Finset (Fin N)} (k : Fin N → ℕ) {a : Fin N} (ha : a ∈ T) :
    S.Fa W T k a S.u S.h = S.F W T k := by
  refine sum_congr rfl fun U _ => ?_
  have : (if a ∈ U then S.h else S.u) = phiT S.u S.h T U k a := by simp [phiT, ha]
  rw [this, Function.update_eq_self]

lemma adm_u' : Adm S.ρ S.u := S.toSetup.adm_u

lemma adm_h : Adm S.ρ S.h := S.toSetup.adm_of_two S.h_sum

lemma adm_dh : Adm S.ρ (der S.h) := S.toSetup.adm_of_two S.dh_sum

lemma adm_phiT (T U : Finset (Fin N)) (k : Fin N → ℕ) (a : Fin N) : Adm S.ρ (phiT S.u S.h T U k a) := by
  unfold phiT
  split_ifs
  exacts [S.adm_h, S.adm_u', Adm_single _ _]

lemma adm_der_phiT (T U : Finset (Fin N)) (k : Fin N → ℕ) (a : Fin N) :
    Adm S.ρ (der (phiT S.u S.h T U k a)) := by
  unfold phiT
  split_ifs
  exacts [S.adm_dh, S.toSetup.adm_b, S.toSetup.adm_der_single _]

lemma c_insert {U : Finset (Fin N)} {a : Fin N} (ha : a ∉ U) :
    S.c (insert a U) = ∑ w ∈ U, S.C a w * S.c (U.erase w) := by
  have e1' : ind (insert a U) = ind U + e1 a := by
    funext x
    by_cases hx : x = a
    · subst hx; simp [ind, e1, ha]
    · simp [ind, e1, hx, Pi.single_eq_of_ne hx]
  unfold c
  rw [e1', haf_wick _ S.C_symm, ← sum_subset (subset_univ U)]
  · refine sum_congr rfl fun w hw => ?_
    have e2 : ind U - e1 w = ind (U.erase w) := by
      funext x
      by_cases hx : x = w
      · subst hx; simp [ind, e1, hw]
      · simp [ind, e1, hx, Pi.single_eq_of_ne hx]
    rw [e2]
    simp [ind, hw]
  · intro w _ hw
    simp [ind, hw]

/-- Expansion of one site in monomials. -/
lemma split_site {W : Fin N → Fin N → ℂ} (hW : Bd W S.δ) (φ : Fin N → ℕ → ℂ) (a : Fin N) (v : ℕ → ℂ)
    (hφ : ∀ x, x ≠ a → Adm S.ρ (φ x)) (hv : Adm S.ρ v) :
    E W (Function.update φ a v) = ∑' m, v m * E W (Function.update φ a (Pi.single m 1)) ∧
      Summable fun m => v m * E W (Function.update φ a (Pi.single m 1)) := by
  have hρ0 := S.ρ_pos.le
  refine ⟨E_split S.δ_pos hW S.ρ_ge φ a v hφ hv, ?_⟩
  set K : ℝ := ∏ x ∈ univ.erase a, ∑' m, ‖φ x m‖ * beta S.ρ m with hK
  have hb : ∀ m, ‖E W (Function.update φ a (Pi.single m 1))‖ ≤ beta S.ρ m * K := by
    intro m
    have hadm : ∀ x, Adm S.ρ (Function.update φ a (Pi.single m 1) x) := by
      intro x
      by_cases hx : x = a
      · subst hx; rw [Function.update_self]; exact Adm_single _ _
      · rw [Function.update_of_ne hx]; exact hφ x hx
    have h1 := OneFactorizations.ClusterExpansion.summable_pi_prod
      (fun x i => ‖Function.update φ a (Pi.single m 1) x i‖ * beta S.ρ i)
      (fun _ _ => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)) hadm
    refine (tsum_of_norm_bounded h1.hasSum fun n =>
      OneFactorizations.ClusterExpansion.norm_term_le S.δ_pos hW S.ρ_ge _ n).trans ?_
    -- the sum of the products is the product of the sums
    have h2 : ∀ (s : Finset (Fin N)), True := fun _ => trivial
    have h3 : (∑' n : Fin N → ℕ, ∏ x, ‖Function.update φ a (Pi.single m 1) x (n x)‖ * beta S.ρ (n x)) ≤
        beta S.ρ m * K := by
      refine Real.tsum_le_of_sum_le (fun n => prod_nonneg fun x _ => mul_nonneg (norm_nonneg _)
        (beta_nonneg hρ0 _)) fun s => ?_
      set g : Fin N → ℕ → ℝ := fun x i => ‖Function.update φ a (Pi.single m 1) x i‖ * beta S.ρ i with hg
      have hg0 : ∀ x i, 0 ≤ g x i := fun x i => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)
      set t : Fin N → Finset ℕ := fun x => s.image fun n => n x with ht
      have hsub : s ⊆ Fintype.piFinset t := fun n hn =>
        Fintype.mem_piFinset.2 fun x => mem_image_of_mem _ hn
      refine (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => prod_nonneg fun x _ => hg0 x _).trans ?_
      rw [← prod_univ_sum t g, ← mul_prod_erase _ _ (mem_univ a), hK]
      refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun x _ => sum_nonneg fun i _ => hg0 x i) fun x hx => ?_)
        (prod_nonneg fun x _ => sum_nonneg fun i _ => hg0 x i) (beta_nonneg hρ0 _)
      · have e : ∀ i, g a i = if i = m then beta S.ρ m else 0 := by
          intro i
          simp only [hg, Function.update_self]
          by_cases hi : i = m
          · subst hi; simp
          · simp [Pi.single_eq_of_ne hi, hi]
        simp only [e, sum_ite_eq']
        split_ifs
        exacts [le_rfl, beta_nonneg hρ0 _]
      · have hxa := ne_of_mem_erase hx
        have e : ∀ i, g x i = ‖φ x i‖ * beta S.ρ i := fun i => by simp [hg, Function.update_of_ne hxa]
        simp only [e]
        exact (hφ x hxa).sum_le_tsum _ fun i _ => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)
    exact h3
  refine Summable.of_norm_bounded (hv.mul_right K) fun m => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb m) (norm_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
/-- The expansion at a site `a ∈ T`: alone, or paired with `w`. -/
lemma Fa_split {W : Fin N → Fin N → ℂ} (hW : Bd W S.δ) {T : Finset (Fin N)} (k : Fin N → ℕ) {a : Fin N}
    (ha : a ∈ T) (vu vh : ℕ → ℂ) (hvu : Adm S.ρ vu) (hvh : Adm S.ρ vh) :
    S.Fa W T k a vu vh = (∑' m, vu m * S.F W (T.erase a) (Function.update k a m)) +
        ∑ w ∈ T.erase a, S.C a w * ∑' m, vh m * ∑' m', S.h m' *
          S.F W ((T.erase a).erase w) (Function.update (Function.update k a m) w m') := by
  set T' := T.erase a with hT'
  have haT' : a ∉ T' := notMem_erase _ _
  have hTi : T = insert a T' := (insert_erase ha).symm
  -- the sets which do not contain `a`, and those which do
  have hsplit : S.Fa W T k a vu vh =
      (∑ U ∈ T'.powerset, S.c U * E W (Function.update (phiT S.u S.h T U k) a vu)) +
      ∑ U ∈ T'.powerset, S.c (insert a U) * E W (Function.update (phiT S.u S.h T (insert a U) k) a vh) := by
    unfold Fa
    rw [show T.powerset = (insert a T').powerset by rw [← hTi], sum_powerset_insert haT']
    refine congrArg₂ (fun y z => y + z) ?_ ?_
    · refine sum_congr rfl fun U hU => ?_
      rw [if_neg fun h => haT' (mem_powerset.1 hU h)]
    · refine sum_congr rfl fun U _ => ?_
      rw [if_pos (mem_insert_self _ _)]
  rw [hsplit]
  congr 1
  · -- `a` alone
    have h1 : ∀ U ∈ T'.powerset, S.c U * E W (Function.update (phiT S.u S.h T U k) a vu) =
        ∑' m, vu m * (S.c U * E W (phiT S.u S.h T' U (Function.update k a m))) ∧
        Summable fun m => vu m * (S.c U * E W (phiT S.u S.h T' U (Function.update k a m))) := by
      intro U hU
      have haU : a ∉ U := fun h => haT' (mem_powerset.1 hU h)
      have e : ∀ m, Function.update (phiT S.u S.h T U k) a (Pi.single m 1) =
          phiT S.u S.h T' U (Function.update k a m) := by
        intro m
        funext x
        by_cases hx : x = a
        · subst hx; simp [phiT, haU, haT']
        · rw [Function.update_of_ne hx]
          simp [phiT, hT', hx]
      obtain ⟨h1, h2⟩ := S.split_site hW (phiT S.u S.h T U k) a vu (fun x _ => S.adm_phiT _ _ _ _) hvu
      simp only [e] at h1 h2
      refine ⟨?_, (h2.mul_left (S.c U)).congr fun m => by ring⟩
      rw [h1, ← tsum_mul_left]
      exact tsum_congr fun m => by ring
    rw [sum_congr rfl fun U hU => (h1 U hU).1, ← Summable.tsum_finsetSum fun U hU => (h1 U hU).2]
    refine tsum_congr fun m => ?_
    unfold F
    rw [mul_sum]
  · -- `a` paired
    have h0 : ∑ U ∈ T'.powerset, S.c (insert a U) *
          E W (Function.update (phiT S.u S.h T (insert a U) k) a vh) =
        ∑ w ∈ T', S.C a w * ∑ V ∈ (T'.erase w).powerset, S.c V *
          E W (Function.update (phiT S.u S.h T (insert a (insert w V)) k) a vh) := by
      have h1 : ∀ U ∈ T'.powerset, S.c (insert a U) *
            E W (Function.update (phiT S.u S.h T (insert a U) k) a vh) =
          ∑ w ∈ U, S.C a w * (S.c (U.erase w) *
            E W (Function.update (phiT S.u S.h T (insert a U) k) a vh)) := by
        intro U hU
        rw [S.c_insert fun h => haT' (mem_powerset.1 hU h), sum_mul]
        exact sum_congr rfl fun w _ => by ring
      rw [sum_congr rfl h1]
      simp only [mul_sum]
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun x _ => ⟨x.2, x.1.erase x.2⟩) (fun y _ => ⟨insert y.1 y.2, y.1⟩)
        (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
      · rw [mem_sigma, mem_powerset] at hx
        refine mem_sigma.2 ⟨hx.1 hx.2, mem_powerset.2 fun z hz => ?_⟩
        rw [mem_erase] at hz
        exact mem_erase.2 ⟨hz.1, hx.1 hz.2⟩
      · rw [mem_sigma, mem_powerset] at hy
        refine mem_sigma.2 ⟨mem_powerset.2 (insert_subset hy.1 fun z hz => ?_), mem_insert_self _ _⟩
        exact mem_of_mem_erase (hy.2 hz)
      · rw [mem_sigma] at hx
        obtain ⟨U, w⟩ := x
        dsimp only at hx ⊢
        rw [insert_erase hx.2]
      · rw [mem_sigma, mem_powerset] at hy
        obtain ⟨w, V⟩ := y
        dsimp only at hy ⊢
        have : w ∉ V := fun h => (mem_erase.1 (hy.2 h)).1 rfl
        rw [erase_insert this]
      · rw [mem_sigma] at hx
        obtain ⟨U, w⟩ := x
        dsimp only at hx ⊢
        rw [insert_erase hx.2]
    rw [h0]
    refine sum_congr rfl fun w hw => ?_
    refine congrArg (fun z => S.C a w * z) ?_
    have hwa : w ≠ a := ne_of_mem_erase hw
    set T'' := T'.erase w with hT''
    have haT'' : a ∉ T'' := fun h => haT' (mem_of_mem_erase h)
    have hwT'' : w ∉ T'' := notMem_erase _ _
    set kk : ℕ → ℕ → Fin N → ℕ := fun m m' => Function.update (Function.update k a m) w m' with hkk
    have h1 : ∀ V ∈ T''.powerset, (∀ m, E W (Function.update (Function.update
          (phiT S.u S.h T (insert a (insert w V)) k) a (Pi.single m 1)) w S.h) =
        ∑' m', S.h m' * E W (phiT S.u S.h T'' V (kk m m'))) ∧
        (∀ m, Summable fun m' => S.h m' * E W (phiT S.u S.h T'' V (kk m m'))) ∧
        E W (Function.update (phiT S.u S.h T (insert a (insert w V)) k) a vh) =
          ∑' m, vh m * ∑' m', S.h m' * E W (phiT S.u S.h T'' V (kk m m')) ∧
        Summable fun m => vh m * ∑' m', S.h m' * E W (phiT S.u S.h T'' V (kk m m')) := by
      intro V hV
      have hVs := mem_powerset.1 hV
      have haV : a ∉ V := fun h => haT'' (hVs h)
      have hwV : w ∉ V := fun h => hwT'' (hVs h)
      set φ := phiT S.u S.h T (insert a (insert w V)) k with hφ
      have hφw : φ w = S.h := by simp [hφ, phiT]
      have e : ∀ m m', Function.update (Function.update φ a (Pi.single m 1)) w (Pi.single m' 1) =
          phiT S.u S.h T'' V (kk m m') := by
        intro m m'
        funext x
        by_cases hxw : x = w
        · subst hxw
          simp [phiT, hwV, hwT'', hkk]
        rw [Function.update_of_ne hxw]
        by_cases hxa : x = a
        · subst hxa
          simp [phiT, haV, haT'', hkk, hxw]
        rw [Function.update_of_ne hxa]
        simp [hφ, phiT, hT'', hT', hxa, hxw, hkk]
      have hadm : ∀ m x, x ≠ w → Adm S.ρ (Function.update φ a (Pi.single m 1) x) := by
        intro m x _
        by_cases hx : x = a
        · subst hx; rw [Function.update_self]; exact Adm_single _ _
        · rw [Function.update_of_ne hx, hφ]; exact S.adm_phiT _ _ _ _
      have h2 : ∀ m, E W (Function.update (Function.update φ a (Pi.single m 1)) w S.h) =
          ∑' m', S.h m' * E W (phiT S.u S.h T'' V (kk m m')) ∧
          Summable fun m' => S.h m' * E W (phiT S.u S.h T'' V (kk m m')) := by
        intro m
        obtain ⟨p, q⟩ := S.split_site hW (Function.update φ a (Pi.single m 1)) w S.h (hadm m) S.adm_h
        simp only [e] at p q
        exact ⟨p, q⟩
      have h3 : ∀ m, Function.update (Function.update φ a (Pi.single m 1)) w S.h =
          Function.update φ a (Pi.single m 1) := by
        intro m
        have : (Function.update φ a (Pi.single m 1)) w = S.h := by
          rw [Function.update_of_ne hwa, hφw]
        conv_lhs => rw [← this, Function.update_eq_self]
      obtain ⟨p, q⟩ := S.split_site hW φ a vh (fun x _ => by rw [hφ]; exact S.adm_phiT _ _ _ _) hvh
      have h4 : ∀ m, E W (Function.update φ a (Pi.single m 1)) =
          ∑' m', S.h m' * E W (phiT S.u S.h T'' V (kk m m')) := fun m => by
        rw [← (h2 m).1, h3]
      simp only [h4] at p q
      exact ⟨fun m => (h2 m).1, fun m => (h2 m).2, p, q⟩
    rw [sum_congr rfl fun V hV => by rw [(h1 V hV).2.2.1, ← tsum_mul_left],
      ← Summable.tsum_finsetSum fun V hV => (h1 V hV).2.2.2.mul_left _]
    refine tsum_congr fun m => ?_
    have h5 : ∑ V ∈ T''.powerset, S.c V * (vh m * ∑' m', S.h m' * E W (phiT S.u S.h T'' V (kk m m'))) =
        vh m * ∑ V ∈ T''.powerset, ∑' m', S.c V * (S.h m' * E W (phiT S.u S.h T'' V (kk m m'))) := by
      rw [mul_sum]
      exact sum_congr rfl fun V _ => by rw [tsum_mul_left]; ring
    rw [h5, ← Summable.tsum_finsetSum fun V hV => ((h1 V hV).2.1 m).mul_left _]
    refine congrArg (fun z => vh m * z) ?_
    refine tsum_congr fun m' => ?_
    unfold F
    rw [mul_sum]
    exact sum_congr rfl fun V _ => by simp only [hkk]; ring

/-! ## The induction -/

/-- `X(T) = F_Γ(T, 0)`. -/
def X (T : Finset (Fin N)) : ℂ := S.F S.Γ T 0

def Bound (T : Finset (Fin N)) : Prop :=
  ∀ (W : Fin N → Fin N → ℂ) (k : Fin N → ℕ) (l : Fin N → ℝ), Good S.Γ S.δ W T →
    (∀ a, 0 ≤ l a) → (∀ c ∉ T, ∀ d ∈ T, ‖W c d‖ ≤ l c * ‖S.Γ c d‖) →
    ‖S.F W T k‖ ≤ ‖S.X T‖ * wt S.ρ T k l

lemma wt_nonneg (T : Finset (Fin N)) (k : Fin N → ℕ) (l : Fin N → ℝ) (hl : ∀ a, 0 ≤ l a) :
    0 ≤ wt S.ρ T k l := prod_nonneg fun a _ =>
  mul_nonneg (beta_nonneg S.ρ_pos.le _) (pow_nonneg (by have := hl a; linarith) _)

/-- Marking one more site. -/
lemma wt_mark (T : Finset (Fin N)) (k : Fin N → ℕ) (l : Fin N → ℝ) {a : Fin N} (ha : a ∈ T) (m : ℕ) :
    wt S.ρ (T.erase a) (Function.update k a m) (Function.update l a 1) =
      (beta S.ρ m * 2 ^ m) * wt S.ρ T k l := by
  have h1 : (T.erase a)ᶜ = insert a Tᶜ := by rw [compl_erase]
  have h2 : a ∉ Tᶜ := by simpa using ha
  unfold wt
  rw [h1, prod_insert h2, Function.update_self, Function.update_self, one_add_one_eq_two]
  congr 1
  refine prod_congr rfl fun x hx => ?_
  have : x ≠ a := fun e => h2 (e ▸ hx)
  rw [Function.update_of_ne this, Function.update_of_ne this]

/-- The bound for the functions `vu, vh` at the site `a`. -/
lemma Fa_bound (T : Finset (Fin N)) (IH : ∀ T', T' ⊂ T → S.Bound T')
    (W : Fin N → Fin N → ℂ) (k : Fin N → ℕ) (l : Fin N → ℝ) (hW : Good S.Γ S.δ W T)
    (hl : ∀ a, 0 ≤ l a) (hc : ∀ c ∉ T, ∀ d ∈ T, ‖W c d‖ ≤ l c * ‖S.Γ c d‖) {a : Fin N} (ha : a ∈ T)
    (vu vh : ℕ → ℂ) (Bu Bh : ℝ) (hvu : Summable fun m => ‖vu m‖ * beta S.ρ m * 2 ^ m)
    (hvu' : ∑' m, ‖vu m‖ * beta S.ρ m * 2 ^ m ≤ Bu)
    (hvh : Summable fun m => ‖vh m‖ * beta S.ρ m * 2 ^ m)
    (hvh' : ∑' m, ‖vh m‖ * beta S.ρ m * 2 ^ m ≤ Bh)
    (Y : ℝ) (hY0' : 0 ≤ Y) (hY : ∀ w ∈ T.erase a, ‖S.X ((T.erase a).erase w)‖ ≤ Y) :
    ‖S.Fa W T k a vu vh‖ ≤
      (Bu * ‖S.X (T.erase a)‖ + S.Lz * (Bh * S.H * Y)) * wt S.ρ T k l := by
  have hρ0 := S.ρ_pos.le
  set R := wt S.ρ T k l with hR
  have hR0 : 0 ≤ R := S.wt_nonneg T k l hl
  have hH := S.H_nonneg
  have hBh : 0 ≤ Bh := le_trans (tsum_nonneg fun _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)) (by positivity)) hvh'
  have hY0 : ∀ w ∈ T.erase a, 0 ≤ Y := fun w hw => (norm_nonneg _).trans (hY w hw)
  -- restriction of `W` to a smaller set
  have hgood : ∀ T', T' ⊆ T → Good S.Γ S.δ W T' := fun T' h =>
    ⟨hW.symm, hW.bd, hW.le, fun x hx y hy => hW.eq x (h hx) y (h hy)⟩
  have hsub : T.erase a ⊂ T := erase_ssubset ha
  set l1 := Function.update l a 1 with hl1
  have hl10 : ∀ x, 0 ≤ l1 x := fun x => by
    rw [hl1, Function.update_apply]; split_ifs; exacts [zero_le_one, hl x]
  have hc1 : ∀ c ∉ T.erase a, ∀ d ∈ T.erase a, ‖W c d‖ ≤ l1 c * ‖S.Γ c d‖ := by
    intro c hc' d hd
    by_cases hca : c = a
    · subst hca; rw [hl1, Function.update_self, one_mul]; exact hW.le _ _
    · rw [hl1, Function.update_of_ne hca]
      exact hc c (fun h => hc' (mem_erase.2 ⟨hca, h⟩)) d (mem_of_mem_erase hd)
  -- the unpaired term
  have hA : ‖∑' m, vu m * S.F W (T.erase a) (Function.update k a m)‖ ≤
      Bu * ‖S.X (T.erase a)‖ * R := by
    have hb : ∀ m, ‖vu m * S.F W (T.erase a) (Function.update k a m)‖ ≤
        (‖vu m‖ * beta S.ρ m * 2 ^ m) * (‖S.X (T.erase a)‖ * R) := by
      intro m
      rw [norm_mul]
      have h := IH _ hsub W (Function.update k a m) l1 (hgood _ hsub.subset) hl10 hc1
      rw [hl1, S.wt_mark T k l ha] at h
      exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
    refine (tsum_of_norm_bounded (hvu.hasSum.mul_right _) hb).trans ?_
    refine (mul_le_mul_of_nonneg_right hvu' (mul_nonneg (norm_nonneg _) hR0)).trans_eq ?_
    ring
  -- the paired terms
  have hBw : ∀ w ∈ T.erase a, ‖∑' m, vh m * ∑' m', S.h m' *
      S.F W ((T.erase a).erase w) (Function.update (Function.update k a m) w m')‖ ≤
      Bh * S.H * Y * R := by
    intro w hw
    have hsub2 : (T.erase a).erase w ⊂ T := (erase_ssubset hw).trans hsub
    set l2 := Function.update l1 w 1 with hl2
    have hl20 : ∀ x, 0 ≤ l2 x := fun x => by
      rw [hl2, Function.update_apply]; split_ifs; exacts [zero_le_one, hl10 x]
    have hc2 : ∀ c ∉ (T.erase a).erase w, ∀ d ∈ (T.erase a).erase w, ‖W c d‖ ≤ l2 c * ‖S.Γ c d‖ := by
      intro c hc' d hd
      by_cases hcw : c = w
      · subst hcw; rw [hl2, Function.update_self, one_mul]; exact hW.le _ _
      · rw [hl2, Function.update_of_ne hcw]
        exact hc1 c (fun h => hc' (mem_erase.2 ⟨hcw, h⟩)) d (mem_of_mem_erase hd)
    have hinner : ∀ m, ‖∑' m', S.h m' * S.F W ((T.erase a).erase w)
          (Function.update (Function.update k a m) w m')‖ ≤
        S.H * Y * ((beta S.ρ m * 2 ^ m) * R) := by
      intro m
      have hb : ∀ m', ‖S.h m' * S.F W ((T.erase a).erase w)
            (Function.update (Function.update k a m) w m')‖ ≤
          (‖S.h m'‖ * beta S.ρ m' * 2 ^ m') * (Y * ((beta S.ρ m * 2 ^ m) * R)) := by
        intro m'
        rw [norm_mul]
        have h := IH _ hsub2 W (Function.update (Function.update k a m) w m') l2
          (hgood _ hsub2.subset) hl20 hc2
        rw [hl2, S.wt_mark (T.erase a) (Function.update k a m) l1 hw, hl1, S.wt_mark T k l ha] at h
        have h2 : 0 ≤ (beta S.ρ m' * 2 ^ m') * ((beta S.ρ m * 2 ^ m) * R) :=
          mul_nonneg (mul_nonneg (beta_nonneg hρ0 _) (by positivity))
            (mul_nonneg (mul_nonneg (beta_nonneg hρ0 _) (by positivity)) hR0)
        exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (hY w hw) h2))
          (norm_nonneg _)).trans_eq (by ring)
      refine (tsum_of_norm_bounded (S.h_sum.hasSum.mul_right _) hb).trans ?_
      refine (mul_le_mul_of_nonneg_right S.h_le (mul_nonneg (hY0 w hw)
        (mul_nonneg (mul_nonneg (beta_nonneg hρ0 _) (by positivity)) hR0))).trans_eq ?_
      ring
    have hb : ∀ m, ‖vh m * ∑' m', S.h m' * S.F W ((T.erase a).erase w)
          (Function.update (Function.update k a m) w m')‖ ≤
        (‖vh m‖ * beta S.ρ m * 2 ^ m) * (S.H * Y * R) := by
      intro m
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hinner m) (norm_nonneg _)).trans_eq (by ring)
    refine (tsum_of_norm_bounded (hvh.hasSum.mul_right _) hb).trans ?_
    refine (mul_le_mul_of_nonneg_right hvh' (mul_nonneg (mul_nonneg hH (hY0 w hw)) hR0)).trans_eq ?_
    ring
  have hadm : ∀ v : ℕ → ℂ, (Summable fun m => ‖v m‖ * beta S.ρ m * 2 ^ m) → Adm S.ρ v := fun v h =>
    S.toSetup.adm_of_two h
  rw [S.Fa_split hW.bd k ha vu vh (hadm _ hvu) (hadm _ hvh), add_mul]
  refine (norm_add_le _ _).trans (add_le_add hA ?_)
  have hrow : ∑ w ∈ T.erase a, ‖S.C a w‖ ≤ S.Lz :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _).trans (S.C_row a)
  rcases (T.erase a).eq_empty_or_nonempty with he | ⟨w0, hw0⟩
  · rw [he, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg S.Lz_pos (mul_nonneg (mul_nonneg hBh hH) hY0')) hR0
  have hZ : 0 ≤ Bh * S.H * Y * R := mul_nonneg (mul_nonneg (mul_nonneg hBh hH) (hY0 w0 hw0)) hR0
  refine (norm_sum_le _ _).trans ((sum_le_sum fun w hw => ?_).trans
    ((sum_mul (T.erase a) (fun w => ‖S.C a w‖) (Bh * S.H * Y * R)).symm.le.trans
      ((mul_le_mul_of_nonneg_right hrow hZ).trans_eq (by ring))))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hBw w hw) (norm_nonneg _)

/-! ## The ratio -/

/-- The statements proved together by induction. -/
def Step (T : Finset (Fin N)) : Prop :=
  S.X T ≠ 0 ∧ S.Bound T ∧ ∀ a ∈ T, ‖S.X (T.erase a)‖ ≤ 2 * ‖S.X T‖

lemma good_self (T : Finset (Fin N)) : Good S.Γ S.δ S.Γ T := S.toSetup.good_self T

lemma ratio (T : Finset (Fin N)) (a : Fin N) (ha : a ∈ T) (ih : ∀ T', T' ⊂ T → S.Step T') :
    ‖S.X T - S.X (T.erase a)‖ ≤ (S.θ + 2 * S.Lz * S.H ^ 2) * ‖S.X (T.erase a)‖ := by
  set vu : ℕ → ℂ := fun m => S.u m - (Pi.single 0 1 : ℕ → ℂ) m with hvu
  have hd : Summable fun m => ‖vu m‖ * beta S.ρ m * 2 ^ m := by
    refine (summable_nat_add_iff 1).1 (((summable_nat_add_iff 1).2 S.u_sum).congr fun m => ?_)
    rw [hvu]
    dsimp only
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero m), sub_zero]
  have h0 : (Pi.single 0 1 : ℕ → ℂ) = fun m => S.u m - vu m := by
    funext m; rw [hvu]; ring
  have hsub : T.erase a ⊂ T := erase_ssubset ha
  -- the difference is the expansion with the function `u - 1`
  have hdiff : S.X T - S.X (T.erase a) = S.Fa S.Γ T 0 a vu S.h := by
    have hW : Bd S.Γ S.δ := S.bd
    have h1 := S.Fa_split hW 0 ha S.u S.h S.adm_u' S.adm_h
    have h2 := S.Fa_split hW 0 ha vu S.h (S.toSetup.adm_of_two hd) S.adm_h
    rw [S.Fa_self _ _ ha] at h1
    have hb : ∀ m, ‖S.F S.Γ (T.erase a) (Function.update 0 a m)‖ ≤
        ‖S.X (T.erase a)‖ * (beta S.ρ m * 2 ^ m) := by
      intro m
      have h := (ih _ hsub).2.1 S.Γ (Function.update 0 a m) (Function.update (fun _ => 1) a 1)
        (S.good_self _) (fun x => by rw [Function.update_apply]; split_ifs <;> exact zero_le_one)
        (fun c _ d _ => by rw [Function.update_apply, ite_self, one_mul])
      rw [S.wt_mark T 0 (fun _ => 1) ha] at h
      have e : wt S.ρ T 0 (fun _ => 1) = 1 := prod_eq_one fun x _ => by simp [beta_zero]
      rwa [e, mul_one] at h
    have hsum : ∀ v : ℕ → ℂ, (Summable fun m => ‖v m‖ * beta S.ρ m * 2 ^ m) →
        Summable fun m => v m * S.F S.Γ (T.erase a) (Function.update 0 a m) := by
      intro v hv
      refine Summable.of_norm_bounded (hv.mul_left ‖S.X (T.erase a)‖) fun m => ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hb m) (norm_nonneg _)).trans_eq (by ring)
    have h3 : S.X (T.erase a) =
        ∑' m, (Pi.single 0 1 : ℕ → ℂ) m * S.F S.Γ (T.erase a) (Function.update 0 a m) := by
      rw [tsum_eq_single 0 fun m hm => by simp [Pi.single_eq_of_ne hm]]
      have : Function.update (0 : Fin N → ℕ) a 0 = 0 := Function.update_eq_self a (0 : Fin N → ℕ)
      rw [this, Pi.single_eq_same, one_mul]
      rfl
    have h4 : ∑' m, (Pi.single 0 1 : ℕ → ℂ) m * S.F S.Γ (T.erase a) (Function.update 0 a m) =
        (∑' m, S.u m * S.F S.Γ (T.erase a) (Function.update 0 a m)) -
          ∑' m, vu m * S.F S.Γ (T.erase a) (Function.update 0 a m) := by
      rw [← Summable.tsum_sub (hsum _ S.u_sum) (hsum _ hd)]
      exact tsum_congr fun m => by rw [h0]; ring
    change S.F S.Γ T 0 - S.X (T.erase a) = _
    rw [h1, h2, h3, h4]
    ring
  rw [hdiff]
  refine (S.Fa_bound T (fun T' h => (ih _ h).2.1) S.Γ 0 (fun _ => 1) (S.good_self _) (fun _ => zero_le_one)
    (fun c _ d _ => by rw [one_mul]) ha vu S.h S.θ S.H hd S.u_small S.h_sum S.h_le
    (2 * ‖S.X (T.erase a)‖) (by positivity) (fun w hw => (ih _ hsub).2.2 w hw)).trans_eq ?_
  have e : wt S.ρ T 0 (fun _ => 1) = 1 := prod_eq_one fun x _ => by simp [beta_zero]
  rw [e]
  ring

/-! ## The factorisation at `s = 0` -/

/-- At `s = 0` the marked sites outside `T` are independent of `T`. -/
lemma E_block (T : Finset (Fin N)) (W : Fin N → Fin N → ℂ) (hW : Good S.Γ S.δ W T) (k : Fin N → ℕ)
    (ψ ψ0 : Fin N → ℕ → ℂ) (hin : ∀ a ∈ T, ψ a = ψ0 a) (hk : ∀ a ∉ T, ψ a = Pi.single (k a) 1)
    (h00 : ∀ a ∉ T, ψ0 a = Pi.single 0 1) :
    E (Ws W T 0) ψ = E S.Γ ψ0 * haf (Ws W T 0) (rst Tᶜ k) := by
  have hsym0 := Ws_symm hW.symm T 0
  have hblock : ∀ a b, ¬(a ∈ T ↔ b ∈ T) → Ws W T 0 a b = 0 := fun a b h => by simp [Ws, h]
  have hsupp : ∀ (ψ' : Fin N → ℕ → ℂ) (j : Fin N → ℕ), (∀ a ∉ T, ψ' a = Pi.single (j a) 1) →
      ∀ n : Fin N → ℕ, ∏ a, ψ' a (n a) ≠ 0 → rst Tᶜ n = rst Tᶜ j := by
    intro ψ' j hψ' n h
    funext a
    unfold rst
    split_ifs with ha
    · have h1 := prod_ne_zero_iff.1 h a (mem_univ a)
      rw [hψ' a (Finset.mem_compl.1 ha)] at h1
      by_contra h2
      exact h1 (Pi.single_eq_of_ne h2 _)
    · rfl
  have h00' : ∀ a ∉ T, ψ0 a = Pi.single ((0 : Fin N → ℕ) a) 1 := h00
  have hXi : E S.Γ ψ0 = E (Ws W T 0) ψ0 := by
    have e : ∀ n : Fin N → ℕ, (∏ a, ψ0 a (n a)) * haf S.Γ n = (∏ a, ψ0 a (n a)) * haf (Ws W T 0) n := by
      intro n
      by_cases h : ∏ a, ψ0 a (n a) = 0
      · rw [h, zero_mul, zero_mul]
      have hn : ∀ a ∉ T, n a = 0 := fun a ha => by
        have h2 := congrFun (hsupp ψ0 0 h00' n h) a
        rw [rst, rst, if_pos (Finset.mem_compl.2 ha), if_pos (Finset.mem_compl.2 ha)] at h2
        exact h2
      have hag : ∀ a ∈ T, ∀ b ∈ T, S.Γ a b = Ws W T 0 a b := fun a ha b hb => by
        rw [Ws, if_pos (iff_of_true ha hb), one_mul, hW.eq a ha b hb]
      rw [haf_congr S.Γ (Ws W T 0) S.symm hsym0 T hag n hn]
    exact tsum_congr e
  set v : Fin N → ℕ := rst Tᶜ k with hv
  have hvT : ∀ a ∈ T, v a = 0 := fun a ha => by simp [hv, rst, ha]
  have hsub : ∀ n : Fin N → ℕ, (∀ a ∉ T, n a = 0) →
      rst T (n + v) = n ∧ rst Tᶜ (n + v) = v ∧ ∏ a, ψ a ((n + v) a) = ∏ a, ψ0 a (n a) := by
    intro n hn
    refine ⟨?_, ?_, prod_congr rfl fun a _ => ?_⟩
    · funext a
      by_cases ha : a ∈ T
      · simp [rst, ha, hvT a ha]
      · simp [rst, ha, hn a ha]
    · funext a
      by_cases ha : a ∈ T
      · simp [rst, ha, hvT a ha]
      · simp [rst, ha, hn a ha, hv]
    · by_cases ha : a ∈ T
      · rw [Pi.add_apply, hvT a ha, add_zero, hin a ha]
      · have e1' : v a = k a := by simp [hv, rst, ha]
        rw [Pi.add_apply, hn a ha, zero_add, e1', hk a ha, h00 a ha, Pi.single_eq_same, Pi.single_eq_same]
  have hn0 : ∀ n : Fin N → ℕ, (∏ a, ψ0 a (n a)) * haf (Ws W T 0) n ≠ 0 → ∀ a ∉ T, n a = 0 := by
    intro n h a ha
    have := congrFun (hsupp ψ0 0 h00' n (left_ne_zero_of_mul h)) a
    simpa [rst, ha] using this
  rw [hXi]
  unfold E
  rw [← tsum_mul_right]
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => (x : Fin N → ℕ) + v) ?_ ?_ ?_
  · intro x y h
    exact Subtype.ext (add_right_cancel h)
  · intro n hn
    rw [Function.mem_support] at hn
    have h1 := hsupp ψ k hk n (left_ne_zero_of_mul hn)
    have h2 : ∀ a ∉ T, rst T n a = 0 := fun a ha => by simp [rst, ha]
    have h3 : rst T n + v = n := by
      funext a
      by_cases ha : a ∈ T
      · simp [rst, ha, hvT a ha]
      · have := congrFun h1 a
        simp only [rst, Finset.mem_compl, ha, not_false_eq_true, if_true] at this
        simp [rst, ha, hv, this]
    obtain ⟨-, -, hp⟩ := hsub _ h2
    rw [h3] at hp
    have hf1 : haf (Ws W T 0) n = haf (Ws W T 0) (rst T n) * haf (Ws W T 0) v := by
      have := haf_factor _ hsym0 T hblock n
      rwa [h1] at this
    refine ⟨⟨rst T n, ?_⟩, h3⟩
    rw [Function.mem_support]
    intro hz
    apply hn
    rw [hp, hf1, ← mul_assoc, hz]
  · rintro ⟨n, hn⟩
    rw [Function.mem_support] at hn
    have h1 := hn0 n (left_ne_zero_of_mul hn)
    obtain ⟨e1', e2, e3⟩ := hsub n h1
    have hf1 : haf (Ws W T 0) (n + v) = haf (Ws W T 0) n * haf (Ws W T 0) v := by
      have := haf_factor _ hsym0 T hblock (n + v)
      rwa [e1', e2] at this
    simp only
    rw [e3, hf1, mul_assoc]

/-! ## The derivative step -/

lemma E_update_smul (W : Fin N → Fin N → ℂ) (φ : Fin N → ℕ → ℂ) (c : Fin N) (t : ℂ) (v : ℕ → ℂ) :
    E W (Function.update φ c (fun m => t * v m)) = t * E W (Function.update φ c v) := by
  unfold E
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h : ∀ x, Function.update φ c (fun m => t * v m) x (n x) =
      (if x = c then t else 1) * Function.update φ c v x (n x) := by
    intro x
    by_cases hx : x = c
    · subst hx; simp
    · rw [Function.update_of_ne hx, Function.update_of_ne hx, if_neg hx, one_mul]
  simp only [h, prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ c), mul_assoc]

/-- The derivative in the direction `(c, d)` is the expansion at `d` with derived functions. -/
lemma der_sum (W : Fin N → Fin N → ℂ) (T : Finset (Fin N)) (k : Fin N → ℕ) {c d : Fin N} (hc : c ∉ T)
    (hd : d ∈ T) :
    ∑ U ∈ T.powerset, S.c U * E W (der2 (phiT S.u S.h T U k) c d) =
      (k c : ℂ) * S.Fa W T (Function.update k c (k c - 1)) d (der S.u) (der S.h) := by
  unfold Fa
  rw [mul_sum]
  refine sum_congr rfl fun U hU => ?_
  have hcU : c ∉ U := fun h => hc (mem_powerset.1 hU h)
  have hcd : c ≠ d := fun e => hc (e ▸ hd)
  set φ := phiT S.u S.h T U k with hφ
  set v : ℕ → ℂ := if d ∈ U then der S.h else der S.u with hv
  have hdv : der (φ d) = v := by
    rw [hv, hφ]; unfold phiT
    split_ifs <;> rfl
  have hdc : der (φ c) = fun m => (k c : ℂ) * (Pi.single (k c - 1) 1 : ℕ → ℂ) m := by
    have : φ c = Pi.single (k c) 1 := by rw [hφ]; simp [phiT, hcU, hc]
    rw [this]
    funext m
    unfold der
    by_cases hm : m + 1 = k c
    · have e : m = k c - 1 := by omega
      rw [hm, Pi.single_eq_same, e, Pi.single_eq_same]
      congr 1
      exact_mod_cast (show k c - 1 + 1 = k c by omega)
    · rw [Pi.single_eq_of_ne hm, mul_zero]
      by_cases h0 : k c = 0
      · simp [h0]
      · rw [Pi.single_eq_of_ne (by omega), mul_zero]
  have e2 : der2 φ c d = Function.update (Function.update φ c (der (φ c))) d (der (φ d)) := rfl
  have e3 : Function.update φ c (Pi.single (k c - 1) 1) = phiT S.u S.h T U (Function.update k c (k c - 1)) := by
    funext x
    by_cases hx : x = c
    · subst hx; simp [phiT, hcU, hc]
    · rw [Function.update_of_ne hx, hφ]
      simp [phiT, Function.update_of_ne hx]
  rw [e2, hdv, hdc, Function.update_comm hcd, E_update_smul, Function.update_comm hcd.symm, e3]
  ring

lemma bound_step (T : Finset (Fin N)) (ih : ∀ T', T' ⊂ T → S.Step T')
    (hX : ∀ d ∈ T, ‖S.X (T.erase d)‖ ≤ 2 * ‖S.X T‖) : S.Bound T := by
  intro W k l hW hl hc
  have hρ0 := S.ρ_pos
  set X := ‖S.X T‖ with hXd
  set B' := S.B + 2 * S.Lz * S.H' * S.H with hB'
  set F : ℝ → ℝ := fun s => wt S.ρ T k fun a => s * l a with hF
  have hFnn : ∀ s, 0 ≤ s → 0 ≤ F s := fun s hs => S.wt_nonneg T k _ fun a => mul_nonneg hs (hl a)
  set g : ℝ → ℂ := fun s => S.F (Ws W T s) T k with hg
  set f : ℝ → ℂ := fun s => g s - g 0 with hf
  have hder0 := fun U : Finset (Fin N) => E_deriv hW.symm S.δ_pos hW.bd S.ρ_ge T (phiT S.u S.h T U k)
    (S.adm_phiT T U k) (S.adm_der_phiT T U k)
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    refine continuousOn_finsetSum _ fun U _ => continuousOn_const.mul (hder0 U).1
  set g' : ℝ → ℂ := fun s => ∑ c ∈ Tᶜ, ∑ d ∈ T, W c d *
    ((k c : ℂ) * S.Fa (Ws W T s) T (Function.update k c (k c - 1)) d (der S.u) (der S.h)) with hg'
  have hder : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    have h := HasDerivAt.fun_sum (u := T.powerset) fun U _ => ((hder0 U).2 s hs).const_mul (S.c U)
    refine h.congr_deriv ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c hcT => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [← S.der_sum (Ws W T s) T k (Finset.mem_compl.1 hcT) hd, mul_sum]
    exact sum_congr rfl fun U _ => by ring
  -- each term of the derivative
  have hB0 : 0 ≤ B' := by
    have h1 := S.B_nonneg
    have h2 := S.H_nonneg
    have h3 := S.H'_nonneg
    have h4 := S.Lz_pos
    positivity
  have hterm : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ c ∈ Tᶜ, ∀ d ∈ T,
      ‖(k c : ℂ) * S.Fa (Ws W T s) T (Function.update k c (k c - 1)) d (der S.u) (der S.h)‖ ≤
        2 * X * B' / S.ρ * (F s * (k c / (1 + s * l c))) := by
    intro s hs c hcT d hd
    have hcT' : c ∉ T := Finset.mem_compl.1 hcT
    have hs1 : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hpos : 0 < 1 + s * l c := by have := mul_nonneg hs.1 (hl c); linarith
    have hFs := hFnn s hs.1
    rcases Nat.eq_zero_or_pos (k c) with h0 | h0
    · simp [h0]
    obtain ⟨j, hj⟩ : ∃ j, k c = j + 1 := ⟨k c - 1, by omega⟩
    have hgood : Good S.Γ S.δ (Ws W T s) T := by
      refine ⟨Ws_symm hW.symm _ _, Bd_Ws hW.bd T hs1, fun a b => ?_, fun a ha b hb => ?_⟩
      · refine le_trans ?_ (hW.le a b)
        unfold Ws
        rw [norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        split_ifs
        · simp
        · rwa [Complex.norm_real, Real.norm_eq_abs]
      · rw [Ws, if_pos (iff_of_true ha hb), one_mul, hW.eq a ha b hb]
    have hcp : ∀ a ∉ T, ∀ b ∈ T, ‖Ws W T s a b‖ ≤ s * l a * ‖S.Γ a b‖ := by
      intro a ha b hb
      rw [Ws, if_neg (by simp [ha, hb]), norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc a ha b hb) hs.1
    have hsub : T.erase d ⊂ T := erase_ssubset hd
    have hY : ∀ w ∈ T.erase d, ‖S.X ((T.erase d).erase w)‖ ≤ 4 * X := fun w hw =>
      ((ih _ hsub).2.2 w hw).trans (by linarith [hX d hd])
    set k' := Function.update k c (k c - 1) with hk'
    have h1 := S.Fa_bound T (fun T' h => (ih _ h).2.1) (Ws W T s) k' (fun a => s * l a) hgood
      (fun a => mul_nonneg hs.1 (hl a)) hcp hd (der S.u) (der S.h) S.B S.H' S.b_sum S.b_small
      S.dh_sum S.dh_le (4 * X) (by positivity) hY
    have hW' : 0 ≤ wt S.ρ T k' (fun a => s * l a) := S.wt_nonneg _ _ _ fun a => mul_nonneg hs.1 (hl a)
    have h2 : ‖S.Fa (Ws W T s) T k' d (der S.u) (der S.h)‖ ≤
        2 * X * B' * wt S.ρ T k' (fun a => s * l a) := by
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hW')
      have h3 := mul_le_mul_of_nonneg_left (hX d hd) S.B_nonneg
      rw [hB']
      linear_combination h3
    have hwt : (k c : ℝ) * wt S.ρ T k' (fun a => s * l a) ≤ F s * (k c / (1 + s * l c)) / S.ρ := by
      set R := ∏ a ∈ Tᶜ.erase c, beta S.ρ (k a) * (1 + s * l a) ^ k a with hR
      have hR0 : 0 ≤ R := prod_nonneg fun a _ => mul_nonneg (beta_nonneg hρ0.le _)
        (pow_nonneg (by have := mul_nonneg hs.1 (hl a); linarith) _)
      have e1 : wt S.ρ T k' (fun a => s * l a) = beta S.ρ j * (1 + s * l c) ^ j * R := by
        unfold wt
        rw [← mul_prod_erase _ _ hcT]
        have e3 : k' c = j := by rw [hk', Function.update_self, hj]; rfl
        rw [e3, hR]
        congr 1
        refine prod_congr rfl fun a ha => ?_
        rw [hk', Function.update_of_ne (ne_of_mem_erase ha)]
      have e2 : F s = beta S.ρ (j + 1) * (1 + s * l c) ^ (j + 1) * R := by
        simp only [hF, wt]
        rw [← mul_prod_erase _ _ hcT, hj]
      have hsq : (1 : ℝ) ≤ Real.sqrt (j + 1) := Real.one_le_sqrt.2 (le_add_of_nonneg_left (Nat.cast_nonneg _))
      have e3 : F s * (k c / (1 + s * l c)) =
          (beta S.ρ j * (1 + s * l c) ^ j * R) * (S.ρ * Real.sqrt (j + 1) * k c) := by
        rw [e2, beta_succ, pow_succ]
        field_simp
      rw [e1, e3, le_div_iff₀ hρ0]
      set Q := beta S.ρ j * (1 + s * l c) ^ j * R with hQ
      have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (beta_nonneg hρ0.le _) (pow_nonneg hpos.le _)) hR0
      have h4 : 0 ≤ Q * (S.ρ * k c) := mul_nonneg hQ0 (mul_nonneg hρ0.le (Nat.cast_nonneg _))
      have h5 := mul_le_mul_of_nonneg_left hsq h4
      linear_combination h5
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ?_
    have h6 : 0 ≤ 2 * X * B' := mul_nonneg (by positivity) hB0
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hwt h6).trans_eq (by ring))
  -- the derivative of `f` is bounded by that of the weight
  have key : ‖f 1‖ ≤ X * (F 1 - F 0) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
      (f := f) (f' := g') (B := fun s => X * (F s - F 0))
      (B' := fun s => X * ∑ c ∈ Tᶜ, F s * (k c * l c / (1 + s * l c)))
      (hcont.sub continuousOn_const) (fun s hs => ?_) (by simp [hf]) ?_ (fun s hs => ?_)
      (fun s hs => ?_) (Set.right_mem_Icc.2 zero_le_one)
    · exact ((hder s ⟨by linarith [hs.1], hs.2⟩).sub_const _).hasDerivWithinAt
    · exact fun s hs => (((S.toSetup.hasDerivAt_wt T k l hl s hs.1).sub_const _).const_mul
        X).continuousAt.continuousWithinAt
    · exact (((S.toSetup.hasDerivAt_wt T k l hl s hs.1).sub_const _).const_mul X).hasDerivWithinAt
    · rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun c hcT => ?_)
      have hcT' : c ∉ T := Finset.mem_compl.1 hcT
      have hpos : 0 < 1 + s * l c := by have := mul_nonneg hs.1 (hl c); linarith
      set V := F s * (k c / (1 + s * l c)) with hV
      have hV0 : 0 ≤ V := mul_nonneg (hFnn s hs.1) (div_nonneg (Nat.cast_nonneg _) hpos.le)
      have h1 : ‖∑ d ∈ T, W c d * ((k c : ℂ) *
            S.Fa (Ws W T s) T (Function.update k c (k c - 1)) d (der S.u) (der S.h))‖ ≤
          (∑ d ∈ T, ‖S.Γ c d‖) * (l c * (2 * X * B' / S.ρ * V)) := by
        rw [sum_mul]
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
        rw [norm_mul]
        refine (mul_le_mul (hc c hcT' d hd) (hterm s hs c hcT d hd) (norm_nonneg _)
          (mul_nonneg (hl c) (norm_nonneg _))).trans_eq ?_
        ring
      have h2 : ∑ d ∈ T, ‖S.Γ c d‖ ≤ S.L :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => norm_nonneg _).trans (S.row c)
      have h3 : 0 ≤ l c * (2 * X * B' / S.ρ * V) :=
        mul_nonneg (hl c) (mul_nonneg (div_nonneg (mul_nonneg (by positivity) hB0) hρ0.le) hV0)
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 h3).trans ?_)
      have h4 : 2 * S.L * B' / S.ρ ≤ 1 := (div_le_one hρ0).2 S.small'
      have h5 : 0 ≤ X * (l c * V) := mul_nonneg (norm_nonneg _) (mul_nonneg (hl c) hV0)
      calc S.L * (l c * (2 * X * B' / S.ρ * V))
          = (2 * S.L * B' / S.ρ) * (X * (l c * V)) := by ring
        _ ≤ 1 * (X * (l c * V)) := mul_le_mul_of_nonneg_right h4 h5
        _ = X * (F s * (k c * l c / (1 + s * l c))) := by rw [hV]; ring
  -- at `s = 0`
  have h0 : g 0 = S.X T * haf (Ws W T 0) (rst Tᶜ k) := by
    have e : ∀ U ∈ T.powerset, E (Ws W T 0) (phiT S.u S.h T U k) =
        E S.Γ (phiT S.u S.h T U 0) * haf (Ws W T 0) (rst Tᶜ k) := by
      intro U hU
      have hUs := mem_powerset.1 hU
      refine S.E_block T W hW k _ _ (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
      · simp [phiT, ha]
      · have : a ∉ U := fun h => ha (hUs h)
        simp [phiT, ha, this]
      · have : a ∉ U := fun h => ha (hUs h)
        simp [phiT, ha, this]
    rw [show g 0 = S.F (Ws W T 0) T k from rfl, show S.X T = S.F S.Γ T 0 from rfl]
    unfold Setup2.F
    rw [sum_mul]
    exact sum_congr rfl fun U hU => by rw [e U hU, mul_assoc]
  have hF0 : F 0 = ∏ a ∈ Tᶜ, beta S.ρ (k a) := by
    simp [hF, wt]
  have hhaf : ‖haf (Ws W T 0) (rst Tᶜ k)‖ ≤ F 0 := by
    refine (haf_bound S.δ_pos (Bd_Ws hW.bd T (by simp)) S.ρ_ge _).trans_eq ?_
    rw [hF0, ← prod_mul_prod_compl T]
    rw [prod_eq_one, one_mul]
    · exact prod_congr rfl fun a ha => by simp [rst, ha]
    · intro a ha
      simp [rst, ha, beta_zero]
  have hF1 : F 1 = wt S.ρ T k l := by simp [hF]
  have h1 : S.F W T k = f 1 + g 0 := by
    simp [hf, hg, Ws_one]
  have h2 : ‖g 0‖ ≤ X * F 0 := by
    rw [h0, norm_mul]
    exact mul_le_mul_of_nonneg_left hhaf (norm_nonneg _)
  rw [h1, ← hF1]
  refine (norm_add_le _ _).trans ((add_le_add key h2).trans_eq ?_)
  ring

/-- The main induction. -/
lemma main (T : Finset (Fin N)) : S.Step T := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    have hr : ∀ a ∈ T, ‖S.X T - S.X (T.erase a)‖ ≤ 1 / 2 * ‖S.X (T.erase a)‖ := fun a ha =>
      (S.ratio T a ha ih).trans (mul_le_mul_of_nonneg_right S.small (norm_nonneg _))
    have hX : ∀ a ∈ T, ‖S.X (T.erase a)‖ ≤ 2 * ‖S.X T‖ := by
      intro a ha
      have h1 := hr a ha
      have h2 := norm_sub_norm_le (S.X (T.erase a)) (S.X T)
      rw [norm_sub_rev] at h2
      linarith
    refine ⟨?_, S.bound_step T ih hX, hX⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have h1 : E S.Γ (phiT S.u S.h ∅ ∅ 0) = 1 := by
        unfold E
        rw [tsum_eq_single 0]
        · simp [phiT, haf_zero]
        · intro n hn
          obtain ⟨a, ha⟩ := Function.ne_iff.1 hn
          have : phiT S.u S.h ∅ ∅ 0 a (n a) = 0 := by
            simp only [phiT, Finset.notMem_empty, if_false]
            exact Pi.single_eq_of_ne ha _
          rw [prod_eq_zero (mem_univ a) this, zero_mul]
      have h2 : S.c ∅ = 1 := by
        have : ind (∅ : Finset (Fin N)) = 0 := by funext x; simp [ind]
        unfold c
        rw [this, haf_zero]
      have : S.X ∅ = 1 := by
        unfold X F
        rw [powerset_empty, sum_singleton, h1, h2, one_mul]
      rw [this]; exact one_ne_zero
    · intro h0
      have h1 := hX a ha
      rw [h0, norm_zero, mul_zero] at h1
      exact (ih _ (erase_ssubset ha)).1 (norm_le_zero_iff.1 h1)

lemma X_ne_zero (T : Finset (Fin N)) : S.X T ≠ 0 := (S.main T).1

lemma X_ratio (T : Finset (Fin N)) (a : Fin N) (ha : a ∈ T) :
    ‖S.X T - S.X (T.erase a)‖ ≤ (S.θ + 2 * S.Lz * S.H ^ 2) * ‖S.X (T.erase a)‖ :=
  S.ratio T a ha fun T' _ => S.main T'

end Setup2

end

end TwoFactorizations
