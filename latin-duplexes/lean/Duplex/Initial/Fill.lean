module

public import Duplex.Initial.Count

@[expose] public section

/-!
# The initial roles by the theorem of roles

Here the keys are in a finite group of at most `n ^ (1 + η)` elements, and for each centre the number of active stars is not one.
-/

namespace Duplex.Initial
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Output K hL E η Q J h F₀ I} {b : Signature.Basis O.layers.last}

theorem filter_card {α : Type*} {s : Finset α} {p q : α → Prop} {inst : DecidablePred p} {inst' : DecidablePred q}
    (h : ∀ a ∈ s, p a ↔ q a) : #(@Finset.filter _ p inst s) = #(@Finset.filter _ q inst' s) :=
  le_antisymm (card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (h a (mem_filter.mp ha).1).mp (mem_filter.mp ha).2⟩)
    (card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (h a (mem_filter.mp ha).1).mpr (mem_filter.mp ha).2⟩)

/-- The degree at a role, for cells with a role. -/
theorem deg_role {W : Finset (Letter n)} {P : Finset (Cell n)} (hP : P ⊆ (roles O W).R) {v : Letter n} (hv : v ∈ O.sel.X 0) :
    #{e ∈ P | v ∈ latin L e} = #{e ∈ P | (roles O W).ρ e = v} :=
  filter_card fun e he => ⟨fun h => ((roles O W).only e (hP he) v h hv).symm, fun h => h ▸ (roles O W).role_mem e (hP he)⟩

theorem card_roles {W : Finset (Letter n)} {P : Finset (Cell n)} (hP : P ⊆ (roles O W).R)
    (h2 : ∀ v ∈ O.sel.X 0, #{e ∈ P | (roles O W).ρ e = v} = 2) : #P = #(O.sel.X 0) * 2 := by
  rw [card_eq_sum_card_fiberwise (f := (roles O W).ρ) (t := O.sel.X 0) fun e he => (roles O W).role_X e (hP he), ← smul_eq_mul,
    ← sum_const]
  exact sum_congr rfl fun v hv => h2 v hv

theorem two_tokens {W : Finset (Letter n)} {f : Cell n} (hf : (roles O W).Ordinary f) {P : Finset (Cell n)}
    (hP : P.val.map (roles O W).ρ = ((roles O W).tokens f).val.map (roles O W).ρ) {v : Letter n} (hv : v ∈ O.sel.X 0) :
    #{e ∈ P | (roles O W).ρ e = v} = 2 :=
  (filter_card fun _ _ => Iff.rfl).trans (Roles.card_of_roles hf hP hv)

theorem same_tokens {W G : Finset (Letter n)} (hW : W ⊆ G) {f : Cell n} (hf : (roles O W).Ordinary f) {P : Finset (Cell n)}
    (h1 : ∀ e ∈ P, ∀ w ∈ latin L e, w ∉ O.sel.X 0 → w ∈ G) (h2 : ∀ v ∈ O.sel.X 0, #{e ∈ P | v ∈ latin L e} = 2) :
    Same L (O.sel.X 0) G P ((roles O W).tokens f) where
  left := h1
  right e he w hw hX := hW (Roles.of_letter (hf.tokens_sub he) hw hX)
  deg v hv := by rw [h2 v hv, deg_role hf.tokens_sub hv, two_tokens hf rfl hv]

theorem tokens_card {W : Finset (Letter n)} {f : Cell n} (hf : (roles O W).Ordinary f) :
    #((roles O W).tokens f) = #(O.sel.X 0) * 2 :=
  card_roles hf.tokens_sub fun _ hv => two_tokens hf rfl hv

/-- Keys which determine the sums of signatures, up to the allowed error. -/
def Good (O : Output K hL E η Q J h F₀ I) (b : Signature.Basis O.layers.last) {A : Type} [AddCommMonoid A] (κ : Cell n → A) : Prop :=
  ∀ P P', Same L (O.sel.X 0) (live K O.last) P P' → (#P + #P' : ℝ) ≤ n ^ᵣ (0.44 + 2 * E.Δ) →
    (#P : ℝ) ≤ 2 * n ^ᵣ (E.s₀ + E.Δ + E.ε) → (#P' : ℝ) ≤ 2 * n ^ᵣ (E.s₀ + E.Δ + E.ε) →
    ∑ e ∈ P, κ e = ∑ e ∈ P', κ e → (sigs b P - sigs b P').1 = 0 ∧ ∀ j, ‖(sigs b P - sigs b P').2 j‖ ≤ n ^ᵣ (-1 - 2 * E.Δ) * b.t j

theorem exists_initial (H : Setting K E η Q J h) {g : Exchange.Grid O.sel b.G} (ha : g.a = b.sig)
    (hball : ∀ (r : ℝ) (y : b.G), y ∈ g.gauge.ball r ↔ y.1 = 0 ∧ ∀ j, ‖y.2 j‖ ≤ r * b.t j)
    {A : Type} [AddCommGroup A] [Fintype A] {κ : Cell n → A} (hκ : Good O b κ) (hA : (Fintype.card A : ℝ) ≤ n ^ᵣ (1 + η))
    {Bad₀ : Finset (Cell n)} (hB : (#Bad₀ : ℝ) ≤ n ^ᵣ (2 - 2 * E.u))
    (hact : ∀ f ∈ O.last.F, f ∉ Bad₀ → (roles O (allowed O g.c)).Ordinary f →
      #((roles O (allowed O g.c)).active κ (few n + 1) f) ≠ 1) :
    ∃ Bad : Finset (Cell n), (#Bad : ℝ) ≤ n ^ᵣ (2 - E.u) ∧ ∀ f ∈ O.last.F, f ∉ Bad → ∃ kept, (g.request f kept).Initial g.site E n := by
  classical
  have hη := H.margin
  have hη0 := H.eta
  have hl := H.large
  set D := roles O (allowed O g.c)
  have hX : (#(O.sel.X 0) : ℝ) ≤ n ^ᵣ (E.s₀ + E.Δ + E.ε) := O.sel.card_X₀
  have hX0 : (0 : ℝ) ≤ #(O.sel.X 0) := Nat.cast_nonneg _
  let B₁ : Finset (Cell n) := {f | ¬ D.Ordinary f}
  have h1 : (#B₁ : ℝ) ≤ n ^ᵣ (2 - 2 * E.u) := by
    have h2 := few_not_ordinary (O := O) H (W := allowed O g.c) ((card_not_allowed H g).trans (hl.mono (by expo E)))
    convert h2
  have h2 : (#(D.excluded κ (few n + 1) (few n)) : ℝ) ≤ n ^ᵣ (2 - 2 * E.u) := by
    have h3 : (#(D.excluded κ (few n + 1) (few n)) : ℝ) ≤
        ((9 * (#(O.sel.X 0) ^ 3 * ((2 + #(O.sel.X 0)) * (Fintype.card A * (few n + 1) ^ 2))) : ℕ) : ℝ) := by
      exact_mod_cast Roles.card_excluded (D := D) (κ := κ) (Nat.le_succ (few n))
    refine h3.trans ?_
    have h4 := few_le H
    push_cast at h4 ⊢
    have h5 := hl.le_mul (c := 1.9) hA (hl.le_pow (c := 0.85) 2 h4 (by positivity) (by push_cast; expo E)) (by positivity) (by expo E)
    have h6 := hl.le_add (c := 0.01) (hl.const_le (C := 2) (b := 0.001) (by linarith [H.Q_large]) (by expo E)) hX (by expo E) (by expo E)
    have h7 := hl.le_mul (c := 1.91) h6 h5 (by positivity) (by norm_num)
    have h8 := hl.le_mul (c := 1.92) (hl.le_pow (c := 0.01) 3 hX hX0 (by push_cast; expo E)) h7 (by positivity) (by norm_num)
    exact hl.le_const_mul (by linarith [H.Q_large]) h8 (by positivity) (by expo E)
  refine ⟨Bad₀ ∪ (B₁ ∪ D.excluded κ (few n + 1) (few n)), ?_, fun f hf hfB => ?_⟩
  · have h3 : (#(Bad₀ ∪ (B₁ ∪ D.excluded κ (few n + 1) (few n))) : ℝ) ≤ #Bad₀ + (#B₁ + #(D.excluded κ (few n + 1) (few n))) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    have h4 := hl.le_add (c := 2 - 3 / 2 * E.u) h1 h2 (by expo E) (by expo E)
    exact h3.trans (hl.le_add hB h4 (by expo E) (by expo E))
  · simp only [mem_union, not_or] at hfB
    obtain ⟨b1, b2, b3⟩ := hfB
    have ho : D.Ordinary f := by
      by_contra h
      exact b2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨kept, k1, k2, k3⟩ := Roles.exists_fill (Nat.lt_succ_self (few n)) ho b3 (hact f hf b1 ho)
    refine ⟨kept, initial_of_fill ha hball (fun e he => ho.mem_tokens.mpr (k2 e he)) k1 fun W hW hWX hkW => ?_⟩
    obtain ⟨P, p1, p2, p3, p4, p5⟩ := k3 W (room_few H O hW) hkW
    rw [← ho.sum_tokens] at p5
    have p6 : ∀ v ∈ O.sel.X 0, #{e ∈ P | v ∈ latin L e} = 2 := fun v hv => by
      rw [deg_role p1 hv]
      exact (filter_card fun _ _ => Iff.rfl).trans (p3 v hv)
    have hlet : ∀ e ∈ P, ∀ w ∈ latin L e, w ∉ O.sel.X 0 → w ∈ allowed O g.c := fun e he w hw hX => Roles.of_letter (p1 he) hw hX
    have hS := same_tokens (W := allowed O g.c) (G := live K O.last) (fun w hw => allowed_live hw) ho
      (fun e he w hw hX => allowed_live (hlet e he w hw hX)) p6
    have c1 : (#P : ℝ) = #(O.sel.X 0) * 2 := by
      exact_mod_cast card_roles p1 fun v hv => (filter_card fun _ _ => Iff.rfl).trans (p3 v hv)
    have c2 : (#(D.tokens f) : ℝ) = #(O.sel.X 0) * 2 := by exact_mod_cast tokens_card ho
    have c3 := hl.le_const_mul (C := 4) (c := 0.44) (by linarith [H.Q_large]) hX hX0 (by expo E)
    have c4 : n ^ᵣ 0.44 ≤ n ^ᵣ (0.44 + 2 * E.Δ) := hl.mono (by expo E)
    obtain ⟨s1, s2⟩ := hκ P (D.tokens f) hS (by linarith) (by linarith) (by linarith) p5
    exact ⟨P, p2, fun e he => not_dom ⟨_, D.role_X e (p1 he), D.role_mem e (p1 he)⟩, p6, p4.apart, fun e he w hw hW' =>
      p4.off e he w hw (hWX w hW') hW', hlet, by linarith, s1, s2⟩

end

end Duplex.Initial
