module

public import Duplex.Law.Main
public import Duplex.Transfer.Choice
public import Duplex.Reserve.Main
public import Duplex.Compare.Final

@[expose] public section

/-!
# The main statement from its two parts

`Patches` gives the cells which replace the removed cells, for almost all centres. `LawInputs` gives the conditions under which the law on
the copies of the letters has a diagonal with distinct cells. `main_of_parts` deduces the main statement from them. `lawInputs` proves the
second one, and `Duplex.Initial.patches` the first one. The constants are chosen in this order: the gap of the law, the constants `N₀`, `t`,
`c`, `δ`, `m₀` of the analytic part, the three sets of exponents, then `J`, `Q`, `η` and the order of the square.
-/

namespace Duplex.Final
open Finset ProperPlex Duplex.Dense Duplex.Closure Duplex.Selection Duplex.Law Scales

noncomputable section

variable {n : ℕ} {L : Square n}

/-- The four cases of `Selection.Outcome`: exponents, direction, allowed centres, imposed letters. -/
inductive Case (K : Core L) (N₀ : ℕ) : Exps → (Cell n → ℝ) → Finset (Cell n) → Finset (Letter n) → Prop
  | moment (t : ℝ) (h : Cell n → ℝ) (ψ : Phase n) (hm : K.Moment (Exps.ω N₀) t h ψ) : Case K N₀ (Exps.first N₀) h K.cen ∅
  | reserve (he : K.Exact (Exps.ω N₀)) (θ : Phase n) (res : Finset (Cell n)) (hr : K.Reserve θ res) :
      Case K N₀ (Exps.second N₀) 0 K.cen ∅
  | common (he : K.Exact (Exps.ω N₀)) (hK : K.hot = K.act) (hr : ∀ v, (#(rare K v) : ℝ) < n ^ᵣ (1 - Exps.α₀ N₀)) :
      Case K N₀ (Exps.third N₀) 0 K.cen ∅
  | rare (he : K.Exact (Exps.ω N₀)) (hK : K.hot = K.act) (v : Letter n) (hr : n ^ᵣ (1 - Exps.α₀ N₀) ≤ #(rare K v)) :
      Case K N₀ (Exps.second N₀) 0 (pairs K v) {v}

theorem Case.order {K : Core L} {N₀ : ℕ} {E : Exps} {h : Cell n → ℝ} {F₀ : Finset (Cell n)} {I : Finset (Letter n)}
    (c : Case K N₀ E h F₀ I) : E.N₀ = N₀ := by
  obtain ⟨h1, h2, h3⟩ := Exps.sets_order N₀
  cases c <;> assumption

theorem exists_case {K : Core L} {hL : Duplex.IsLatin L} {N₀ : ℕ} {η Q : ℝ} {J : ℕ} (o : Outcome K hL N₀ η Q J) :
    ∃ E h F₀ I, Case K N₀ E h F₀ I ∧ Setting K E η Q J h ∧ Nonempty (Selection.Output K hL E η Q J h F₀ I) := by
  cases o with
  | moment t h ψ hm H O => exact ⟨_, _, _, _, .moment t h ψ hm, H, O⟩
  | reserve he θ res hr H O => exact ⟨_, _, _, _, .reserve he θ res hr, H, O⟩
  | common he hK hr H O => exact ⟨_, _, _, _, .common he hK hr, H, O⟩
  | rare he hK v hr H O => exact ⟨_, _, _, _, .rare he hK v hr, H, O⟩

/-- The grid of the signatures, with the properties proved in `Signature/Main`. -/
structure Signs {hL : Duplex.IsLatin L} {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {F₀ : Finset (Cell n)}
    {I : Finset (Letter n)} (O : Selection.Output K hL E η Q J h F₀ I) where
  b : Signature.Basis O.layers.last
  g : Exchange.Grid O.sel b.G
  a_eq : g.a = b.sig
  c_eq : g.c = b.charge
  a_X : ∀ x ∈ O.last.X, g.a x = 0
  c_le : ∀ x, g.c x ≤ n ^ᵣ (-E.s O.sel.m + 4 * η)
  ball : ∀ (r : ℝ) (y : b.G), y ∈ g.gauge.ball r ↔ y.1 = 0 ∧ ∀ j, ‖y.2 j‖ ≤ r * b.t j

/-- **First part**: a patch for almost all centres. -/
def Patches (N₀ : ℕ) : Prop := ∃ Q₀ : ℕ → ℝ, ∀ (J : ℕ) (η Q : ℝ), Q₀ J ≤ Q → (∀ a, Params (exps N₀ a) η Q J) →
  ∀ (n : ℕ) (L : Square n) (hL : Duplex.IsLatin L) (K : Core L) (E : Exps) (h : Cell n → ℝ) (F₀ : Finset (Cell n))
    (I : Finset (Letter n)), Case K N₀ E h F₀ I → Setting K E η Q J h → ∀ (O : Selection.Output K hL E η Q J h F₀ I) (G : Signs O),
      ∃ Bad : Finset (Cell n), (#Bad : ℝ) ≤ n ^ᵣ (2 - 4 / 5 * E.u) ∧ ∀ f ∈ O.last.F, f ∉ Bad → ∃ kept T,
        Patch.IsPatch G.g.site (G.g.request f kept).O E n O.sel.m T

/-- **Second part**: the three conditions of the analytic part for the law on the copies. -/
def LawInputs (N₀ : ℕ) (t c δ : ℝ) : Prop := ∃ Q₀ : ℕ → ℝ, ∀ (J : ℕ) (η Q : ℝ), Q₀ J ≤ Q →
  ∀ (n : ℕ) (L : Square n) (hL : Duplex.IsLatin L) (K : Core L) (E : Exps) (h : Cell n → ℝ) (F₀ : Finset (Cell n))
    (I : Finset (Letter n)), E.N₀ = N₀ → Setting K E η Q J h → ∀ (O : Selection.Output K hL E η Q J h F₀ I) (f : Cell n)
      (T : Finset (Cell n)) (ρ q : Cell n → ℝ), Transfer.Output O f T ρ q → ∀ (m : ℕ) (ℓ : Lettering L T m),
        Signs.Inputs lawGap t c (n ^ᵣ (23 * E.l)) (m ^ᵣ (-(1 / N₀))) δ (ℓ.law q)

/-- In all cases, almost all centres have densities with all small moments. -/
theorem Case.tunable {K : Core L} {hL : Duplex.IsLatin L} {N₀ : ℕ} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {F₀ : Finset (Cell n)}
    {I : Finset (Letter n)} (c : Case K N₀ E h F₀ I) (H : Setting K E η Q J h) (O : Selection.Output K hL E η Q J h F₀ I)
    (hQ : 8 * 10 ^ 30 ≤ Q) : Transfer.Tunable K O.last E h := by
  cases c with
  | moment t h ψ hm => exact Transfer.tunable_of_moment O.sizes H hm (Transfer.omega_le N₀)
  | reserve he => exact Transfer.tunable_of_exact H he hQ
  | common he => exact Transfer.tunable_of_exact H he hQ
  | rare he => exact Transfer.tunable_of_exact H he hQ

/-- The number of copies is at least the order of the square. -/
theorem copies_ge {η Q : ℝ} (hL : Large η Q n) (hη : η ≤ 1 / 100) {T : Finset (Cell n)} (hT : (#T : ℝ) ≤ n ^ᵣ 0.45) :
    n ≤ 2 * n - #T := by
  have h1 := hL.mono (a := 0.45) (b := 1) (by norm_num)
  rw [← hL.self] at h1
  have h2 : #T ≤ n := by exact_mod_cast hT.trans h1
  omega

/-- **The main statement from the two parts.** -/
theorem main_of_parts (h₁ : ∀ N₀, Patches N₀)
    (h₃ : ∀ N₀ t c δ, 0 < N₀ → 0 < t → t ≤ lawGap / 100 → 0 < c → 0 < δ → LawInputs N₀ t c δ) : MainTheorem := by
  obtain ⟨N₀, t, c, hN, ht, htg, hc, δ, hδ, m₀, hS⟩ := simple_diagonal lawGap_pos
  obtain ⟨Q₁, h₁⟩ := h₁ N₀
  obtain ⟨Q₃, h₃⟩ := h₃ N₀ t c δ hN ht htg hc hδ
  obtain ⟨J, η, Q, hQ, hp, n₀, ho⟩ := exists_outcome N₀ (Reserve.core_goal N₀) fun J => |Q₁ J| + |Q₃ J| + m₀ + 8 * 10 ^ 30
  have a1 := abs_nonneg (Q₁ J)
  have a3 := abs_nonneg (Q₃ J)
  have a4 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  refine ⟨n₀, fun n hn L hL => ?_⟩
  obtain ⟨hlarge, ho⟩ := ho n hn
  obtain ⟨K, o⟩ := ho L hL
  obtain ⟨E, h, F₀, I, hcase, H, ⟨O⟩⟩ := exists_case o
  have hη := H.margin
  have hQ' : (E.top : ℝ) + 1000 ≤ Q := by linarith [H.const₄, (Nat.cast_nonneg E.cuts : (0 : ℝ) ≤ E.cuts)]
  -- the patches
  obtain ⟨b⟩ := O.layers.exists_basis
  let G : Signs O := ⟨b, Signature.Layers.grid b hQ', rfl, rfl,
    fun _ hx => Signature.Layers.grid_a_X b hQ' (by rw [O.X_eq]; exact hx), Signature.Layers.grid_c_le b hQ', fun _ _ => Iff.rfl⟩
  obtain ⟨Bad, hB, hT⟩ := h₁ J η Q (by linarith [le_abs_self (Q₁ J)]) hp n L hL K E h F₀ I hcase H O G
  -- the centre, its patch and the weights
  obtain ⟨f, T, ρ, q, -, W⟩ := Transfer.exists_of_patches b hQ' H (hcase.tunable H O (by linarith)) hB fun f hf hb => by
    obtain ⟨kept, T, h4⟩ := hT f hf hb
    rw [Transfer.request_lost] at h4
    exact ⟨T, h4⟩
  -- the law on the copies and its diagonal
  obtain ⟨ℓ⟩ := exists_lettering (L := L) (T := T) W.hole.deg_le
  have hm : n ≤ 2 * n - #T := copies_ge hlarge (by expo E) W.hole.card
  have hmn : (n : ℝ) ≤ (2 * n - #T : ℕ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (2 * n - #T : ℕ) := hlarge.one_le.trans hmn
  have hN' : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm₀ : m₀ ≤ 2 * n - #T := by
    have h4 := hlarge.const_le (C := m₀) (b := 1) (by linarith) (by expo E)
    rw [← hlarge.self] at h4
    exact_mod_cast h4.trans hmn
  have hE := hcase.order
  refine ℓ.exists_duplex W.hole.deg_le (fun e he => ?_) (hS _ hm₀ _ _ ?_ ?_ ?_ ?_ _ _
    (h₃ J η Q (by linarith [le_abs_self (Q₃ J)]) n L hL K E h F₀ I hE H O f T ρ q W _ ℓ))
  · have h4 : e ∈ Transfer.trim L (dom K O.last) (Transfer.full L O.last.X T) := by
      by_contra h5
      exact he (W.off e h5)
    exact fun h5 => disjoint_left.mp W.disjoint h5 (Transfer.mem_trim.mp h4).1
  · exact hlarge.one_le_pow (by expo E)
  · rw [hlarge.pow]
    refine le_trans ?_ hmn
    nth_rw 2 [hlarge.self]
    have h4 := E.l_order (a := 23) (by norm_num)
    rw [hE] at h4
    exact hlarge.mono (by linarith)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), neg_mul, one_div, inv_mul_cancel₀ hN', Real.rpow_neg_one,
      inv_mul_cancel₀ (by linarith)]
  · exact Real.rpow_pos_of_pos (by linarith) _

/-- **The statement `LawInputs`.** -/
theorem lawInputs {N₀ : ℕ} {t c δ : ℝ} (hN : 0 < N₀) (ht0 : 0 < t) (ht : t ≤ lawGap / 100) (hc : 0 < c) (hδ : 0 < δ) :
    LawInputs N₀ t c δ := by
  refine ⟨fun _ => 10 ^ 22 + 10 ^ 12 / c + 36 / δ, fun J η Q hQ n L hL K E h F₀ I hE H O f T ρ q W m ℓ => ?_⟩
  subst hE
  exact law_inputs H W ℓ hN ht0 ht hc hδ hQ

end

end Duplex.Final
