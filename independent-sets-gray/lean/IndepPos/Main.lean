module

public import IndepPos.Central
public import IndepPos.Asymptotic

/-!
# The parity criterion for large graphs with a suitable independent part

`partStatement : PartStatement` and `bipartiteStatement : BipartiteStatement`, without any hypothesis.
-/

@[expose] public section

namespace IndepPos

open Finset IndepGray

section Transfer

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

lemma isIndepSet_iff {S : Finset V} : H.IsIndepSet (S : Set V) ↔ ∀ a ∈ S, ∀ b ∈ S, ¬ H.Adj a b := by
  constructor
  · intro h a ha b hb hadj
    exact h (mem_coe.2 ha) (mem_coe.2 hb) hadj.ne hadj
  · intro h a ha b hb _
    exact h a (mem_coe.1 ha) b (mem_coe.1 hb)

omit [Fintype V] in
lemma adj_of_step {S T : IndepSet H} (h : Step S.1 T.1) : (indepGraph H).Adj S T := by
  obtain ⟨x, hx⟩ := h
  change (symmDiff S.1 T.1).card = 1
  have : symmDiff S.1 T.1 = {x} := by rw [hx]; exact symmDiff_symmDiff_cancel_left _ _
  rw [this, card_singleton]

/-- A list of all independent sets gives a Hamiltonian path, and a cycle if it closes up. -/
lemma hamiltonian_of_list {l : List (Finset V)} (h1 : l.Nodup) (h2 : ∀ S, S ∈ l ↔ ∀ a ∈ S, ∀ b ∈ S, ¬ H.Adj a b)
    (h3 : l.IsChain Step) (h4 : 3 ≤ l.length) :
    HasHamiltonianPath (indepGraph H) ∧
      ((∀ a ∈ l.getLast?, ∀ b ∈ l.head?, Step a b) → HasHamiltonianCycle (indepGraph H)) := by
  classical
  have h5 : ∀ S ∈ l, H.IsIndepSet (S : Set V) := fun S hS => isIndepSet_iff.2 ((h2 S).1 hS)
  lift l to List (IndepSet H) using h5
  have hnd : l.Nodup := h1.of_map _
  have hmem : ∀ S : IndepSet H, S ∈ l := fun S => by
    have := (h2 S.1).2 (isIndepSet_iff.1 S.2)
    obtain ⟨T, hT, hTS⟩ := List.mem_map.1 this
    rwa [← Subtype.ext hTS]
  have hch : l.IsChain (indepGraph H).Adj := ((List.isChain_map _).1 h3).imp fun _ _ h => adj_of_step h
  rw [List.length_map] at h4
  have hne : l ≠ [] := by rintro rfl; simp at h4
  set p := SimpleGraph.Walk.ofSupport l hne hch with hp
  have hs : p.support = l := SimpleGraph.Walk.support_ofSupport hne hch
  have hham : p.IsHamiltonian := fun S => by
    rw [hs]; convert List.count_eq_one_of_mem hnd (hmem S)
  refine ⟨⟨_, _, p, hham⟩, fun hcl => ?_⟩
  have hlen : p.length + 1 = l.length := by rw [← SimpleGraph.Walk.length_support, hs]
  have hadj : (indepGraph H).Adj (l.head hne) (l.getLast hne) := by
    refine (adj_of_step (hcl _ ?_ _ ?_)).symm
    · rw [List.getLast?_map, List.getLast?_eq_some_getLast hne]; rfl
    · rw [List.head?_map, List.head?_eq_some_head hne]; rfl
  have hc : Fintype.card (IndepSet H) ≠ 1 := by
    have := hham.length_support
    rw [hs] at this; omega
  exact hham.isHamiltonian_of_adj hadj (by omega) hc

lemma eval_eq_sum_chi [DecidableRel H.Adj] {A : Finset (Finset V)}
    (hA : ∀ S, S ∈ A ↔ ∀ a ∈ S, ∀ b ∈ S, ¬ H.Adj a b) :
    (((indepPoly H).eval (-1) : ℤ) : ℝ) = ∑ S ∈ A, chi S := by
  rw [eval_indepPoly]
  push_cast
  refine sum_bij (fun S _ => S.1) (fun S _ => (hA _).2 (isIndepSet_iff.1 S.2)) (fun S _ T _ h => Subtype.ext h)
    (fun S hS => ⟨⟨S, isIndepSet_iff.2 ((hA S).1 hS)⟩, mem_univ _, rfl⟩) fun S _ => rfl

end Transfer

namespace Setup

variable {V : Type} [Fintype V] [DecidableEq V] {s : Setup V}

lemma EΓ_nonneg (f : Finset V → ℝ) : 0 ≤ s.EΓ f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma GammaGap.mono {K K' : ℝ} (h : s.GammaGap K) (hK : K ≤ K') : s.GammaGap K' := fun f => by
  obtain ⟨c, hc⟩ := h f
  exact ⟨c, hc.trans (mul_le_mul_of_nonneg_right hK (EΓ_nonneg f))⟩

lemma card_Γ_ge (h : s.θ ≤ s.R.card) : 2 ^ s.θ ≤ s.Γ.card := by
  have h1 := sum_Γ (s := s) fun _ => 1
  have h2 : (2 : ℝ) ^ s.θ ≤ s.Γ.card := by
    rw [card_eq_sum_ones]; push_cast
    rw [h1]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun X => ∑ _Y ∈ (s.kept X).powerset, (1 : ℝ))
      (fun X _ => sum_nonneg fun _ _ => zero_le_one) empty_mem_base)
    simp only [sum_const, card_powerset, nsmul_eq_mul, mul_one]
    rw [card_kept, w_empty, min_eq_right h]; push_cast; rfl
  exact_mod_cast h2

/-- **The main argument**, for a setup with the parameters of `parameters`. -/
theorem criterion (Δ B : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) : ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (s : Setup V), n₀ ≤ Fintype.card V → s.Δ = Δ →
      s.θ = ⌊γ * Fintype.card V⌋₊ → α * Fintype.card V ≤ s.R.card → PartGap s.H s.R ((Fintype.card V : ℝ) ^ B) →
      (∑ S ∈ s.all, chi S = 0 → HasHamiltonianCycle (indepGraph s.H)) ∧
      (∑ S ∈ s.all, chi S = 1 ∨ ∑ S ∈ s.all, chi S = -1 → HasHamiltonianPath (indepGraph s.H)) := by
  classical
  obtain ⟨γ, hγ, n₁, H1⟩ := parameters Δ B hα hα1
  obtain ⟨n₂, H2⟩ := circuit_balanced (B + 3) (B + 9) (by omega) (by omega)
  obtain ⟨n₃, H3⟩ := circuit_gapOne (B + 3) (B + 9) (by omega) (by omega)
  refine ⟨γ, hγ, max n₁ (max n₂ n₃), fun V _ _ s hn hΔ hθ hR hgap => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3⟩ := hn
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := H1 _ hn1
  set N := Fintype.card V with hN
  rw [← hθ] at p2 p3 p4 p5 p6 p8
  rw [← hΔ] at p3 p5 p9
  have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast p1
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hV : 0 < N := by omega
  have hRpos : 0 < s.R.card := by
    have : (0 : ℝ) < s.R.card := lt_of_lt_of_le (by positivity) hR
    exact_mod_cast this
  have hL := p3 _ hR
  -- the gap of the truncated family
  have hG : s.GammaGap ((N : ℝ) ^ (B + 3)) := by
    have h1 := base_gap (s := s) (by positivity) hgap hRpos hL p4
    exact (gamma_gap (by positivity) h1 hV).mono p9
  have hQ : 1 ≤ 2 ^ (s.Δ + s.Δ * s.Δ) := Nat.one_le_two_pow
  have hθR : s.θ * (s.Δ + 1) ≤ s.R.card := by
    refine le_trans ?_ hL
    have h1 : s.Δ < 2 ^ s.Δ := Nat.lt_two_pow_self
    have h2 : 2 ^ s.Δ ≤ 2 ^ (s.Δ + s.Δ * s.Δ) := Nat.pow_le_pow_right two_pos (by omega)
    exact Nat.mul_le_mul (by omega) (by omega)
  have hθR' : s.θ ≤ s.R.card := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hθR
  have hRN : s.R.card ≤ N := card_le_univ _
  -- existence of the exact weights
  have hweights : ∀ ζ : Finset V → ℝ, (∀ S, 0 ≤ ζ S) → (∀ S, ζ S ≤ 1 / (N : ℝ) ^ (B + 9)) →
      ∑ S ∈ s.Γ, chi S * (1 - ζ S) = 0 →
      ∃ W, s.Weights (((Nat.sqrt N : ℝ) + 2) / N + 1 / (2 * (N : ℝ) ^ 2)) (1 / (N : ℝ) ^ (B + 9)) ζ W := by
    intro ζ hζ0 hζ1 hbal
    have hτ1 : 1 / (N : ℝ) ^ (B + 9) ≤ 1 / (2 * (N : ℝ) ^ 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : (N : ℝ) ^ 3 ≤ N ^ (B + 9) := pow_le_pow_right₀ hN1 (by omega)
      have h2 : (N : ℝ) ^ 3 = N * N ^ 2 := by ring
      have h3 : 2 * (N : ℝ) ^ 2 ≤ N * N ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hε : (1 : ℝ) ≤ 4 * N * N ^ (B + 3) := by
      have h1 : (1 : ℝ) ≤ N ^ (B + 3) := one_le_pow₀ hN1
      nlinarith
    refine exists_weights (T := 4 * N ^ (B + 5)) hV (by positivity) hG (c := s.θ / 2) ?_ (fun S hS => ?_) p5
      (by positivity) hτ1 p6 ?_ ?_ ?_ hζ0 hζ1 hbal
    · have := Nat.le_mul_of_pos_right s.θ (show 0 < s.Δ + 1 by omega)
      omega
    · have h1 := card_le_mob hS
      have h2 : (s.Δ + 1) * s.θ ≤ (s.Δ + 1) * (s.mob S).card := by
        rw [mul_comm]; exact hθR.trans (hRN.trans h1)
      have h3 := Nat.le_of_mul_le_mul_left h2 (by omega)
      omega
    · set x : ℝ := 1 / (4 * N * N ^ (B + 3)) with hx
      have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; exact hε
      have h1 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
      have h2 : (1 - x) ^ (4 * N ^ (B + 5)) ≤ Real.exp (-(N : ℝ)) := by
        refine (pow_le_pow_left₀ (by linarith) h1 _).trans_eq ?_
        rw [← Real.exp_nat_mul]
        congr 1
        rw [hx]; push_cast; field_simp; ring
      calc _ ≤ Real.exp (-(N : ℝ)) * Real.exp N :=
            mul_le_mul h2 (two_pow_le_exp N) (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    · rw [div_le_one (by positivity)]; exact hε
    · push_cast
      have h1 : 4 * (N : ℝ) ^ (B + 5) + 4 * N * N ^ (B + 3) ≤ 8 * N ^ (B + 5) := by
        have : (N : ℝ) * N ^ (B + 3) ≤ N ^ (B + 5) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ hN1 (by omega)
        linarith
      have h2 : ((N : ℝ) + 2) * (1 / N ^ (B + 9)) ≤ 2 * N * (1 / N ^ (B + 9)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ 8 * (N : ℝ) ^ (B + 5) * (2 * N * (1 / N ^ (B + 9))) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 16 / (N : ℝ) ^ 3 := by
            have : (N : ℝ) ^ (B + 9) = N ^ (B + 5) * N * N ^ 3 := by ring
            rw [this]; field_simp; norm_num
        _ ≤ _ := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (N : ℝ) ^ 3 = N * N ^ 2 := by ring
            rw [this]
            have h3 : 0 < (N : ℝ) ^ 2 := by positivity
            nlinarith
  have hμ : 0 < ((Nat.sqrt N : ℝ) + 2) / N + 1 / (2 * (N : ℝ) ^ 2) := by positivity
  have hΓ : (2 : ℝ) * N ^ (B + 9) ≤ s.Γ.card := p8.trans (by exact_mod_cast card_Γ_ge hθR')
  have hp1 : (N : ℝ) ≤ N ^ (B + 9) := le_self_pow₀ hN1 (by omega)
  have hΓ3 : 3 ≤ s.Γ.card := by
    have : (3 : ℝ) ≤ s.Γ.card := by linarith
    exact_mod_cast this
  -- conclusion from a listing of the truncated family
  have hfinal : ∀ (W : Finset V → V → ℝ) (μ τ : ℝ) (ζ : Finset V → ℝ) (l : List (Finset V)), s.Weights μ τ ζ W →
      s.Listing W l → HasHamiltonianPath (indepGraph s.H) ∧
        ((∀ a ∈ l.getLast?, ∀ b ∈ l.head?, Step a b) → HasHamiltonianCycle (indepGraph s.H)) := by
    intro W μ τ ζ l hW hl
    have hlen : l.length = s.Γ.card := by
      rw [← List.toFinset_card_of_nodup hl.nodup]
      congr 1; ext S; rw [List.mem_toFinset, hl.mem]
    obtain ⟨l', a1, a2, a3, a4, a5⟩ := reinsert hl.nodup hl.mem hl.step fun X hX hw =>
      hl.vertical hW (by omega) hX hw
    have hlen' : l.length ≤ l'.length := by
      rw [← List.toFinset_card_of_nodup hl.nodup, ← List.toFinset_card_of_nodup a1]
      refine card_le_card fun S hS => ?_
      rw [List.mem_toFinset] at hS ⊢
      exact (a2 S).2 (mem_Γ.1 ((hl.mem S).1 hS)).1
    have := hamiltonian_of_list (H := s.H) a1 a2 a3 (by omega)
    rw [a4, a5] at this
    exact this
  rw [signed_sum]
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨W, hW⟩ := hweights (fun _ => 0) (fun _ => le_rfl) (fun _ => by positivity) (by simpa using h0)
    obtain ⟨σ, hσ, hσ'⟩ := H2 V s W _ _ hn2 (by positivity) le_rfl hG hμ p7 hW
    obtain ⟨l, hl, hcl⟩ := listing_balanced hW hΓ3 hσ hσ'
    exact (hfinal W _ _ _ l hW hl).2 hcl
  · set ε : ℝ := ∑ S ∈ s.Γ, chi S with hε
    have hεε : ε * ε = 1 := by rcases h1 with h | h <;> rw [h] <;> norm_num
    -- many sets with sign `ε`
    have hmany : N ^ (B + 9) ≤ (s.Γ.filter fun S => chi S = ε).card := by
      have e1 : ∑ S ∈ s.Γ, (1 + ε * chi S) = 2 * ((s.Γ.filter fun S => chi S = ε).card : ℝ) := by
        rw [card_filter]; push_cast; rw [mul_sum]
        refine sum_congr rfl fun S _ => ?_
        rcases h1 with h | h <;> rcases chi_cases S with h' | h' <;> rw [h, h'] <;> norm_num
      rw [sum_add_distrib, ← mul_sum, ← hε, hεε, sum_const, nsmul_eq_mul, mul_one] at e1
      have : (N : ℝ) ^ (B + 9) ≤ ((s.Γ.filter fun S => chi S = ε).card : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨Z, hZ1, hZ2⟩ := exists_subset_card_eq hmany
    set β : ℝ := 1 / (N : ℝ) ^ (B + 9) with hβ
    have hβ0 : 0 < β := by positivity
    set ζ : Finset V → ℝ := fun S => if S ∈ Z then β else 0 with hζ
    have hζsum : ∀ φ : Finset V → ℝ, ∑ S ∈ s.Γ, φ S * ζ S = ∑ S ∈ Z, φ S * β := by
      intro φ
      simp only [hζ, mul_ite, mul_zero]
      rw [sum_ite_mem, inter_eq_right.2 (hZ1.trans (filter_subset _ _))]
    have hZβ : (Z.card : ℝ) * β = 1 := by
      rw [hZ2, hβ]; push_cast; field_simp
    have hζ1 : ∑ S ∈ s.Γ, ζ S = 1 := by
      have := hζsum fun _ => 1
      simp only [one_mul, sum_const, nsmul_eq_mul] at this
      rw [this, hZβ]
    have hbal : ∑ S ∈ s.Γ, chi S * (1 - ζ S) = 0 := by
      have e1 : ∑ S ∈ s.Γ, chi S * (1 - ζ S) = ∑ S ∈ s.Γ, chi S - ∑ S ∈ s.Γ, chi S * ζ S := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun S _ => by ring
      have e2 : ∑ S ∈ Z, chi S * β = ε := by
        have : ∀ S ∈ Z, chi S * β = ε * β := fun S hS => by rw [(mem_filter.1 (hZ1 hS)).2]
        rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
        linear_combination ε * hZβ
      rw [e1, hζsum chi, e2, ← hε, sub_self]
    obtain ⟨W, hW⟩ := hweights ζ (fun S => by simp only [hζ]; split_ifs <;> linarith)
      (fun S => by simp only [hζ]; split_ifs <;> linarith) hbal
    obtain ⟨σ, hσ, hσ'⟩ := H3 V s W _ _ ζ ε hn3 (by positivity) le_rfl hG hμ p7 h1 (fun S hS => by
      have hSZ : S ∈ Z := by by_contra hc; exact hS (if_neg hc)
      exact ⟨if_pos hSZ, (mem_filter.1 (hZ1 hSZ)).2⟩) hζ1 hW
    obtain ⟨l, hl⟩ := listing_gapOne hW hΓ3 hσ hσ'
    exact (hfinal W _ _ _ l hW hl).1

end Setup

/-- **General form.** Large graphs of bounded degree with a large independent set `R`, such that the independent sets
avoiding `R` have a polynomial gap, satisfy both parity criteria. -/
theorem partStatement : PartStatement := by
  intro Δ B α hα
  have hα' : 0 < min α 1 := lt_min hα one_pos
  obtain ⟨γ, hγ, n₀, H0⟩ := Setup.criterion Δ B hα' (min_le_right _ _)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (1 / γ)
  refine ⟨max n₀ n₁, fun V _ _ H _ R hn hdeg hR hαR hgap => ?_⟩
  have hθ : 1 ≤ ⌊γ * Fintype.card V⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : (n₁ : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
    rw [div_le_iff₀ hγ] at hn₁
    push_cast; nlinarith
  let s : Setup V :=
    { H := H
      dec := inferInstance
      R := R
      e := fun v => (Fintype.equivFin V v : ℕ)
      θ := ⌊γ * Fintype.card V⌋₊
      Δ := Δ
      indep := hR
      inj := fun a b h => (Fintype.equivFin V).injective (Fin.ext h)
      deg := fun v => by
        rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
        exact (H.degree_le_maxDegree v).trans hdeg
      pos := hθ }
  have hαR' : min α 1 * Fintype.card V ≤ (s.R.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hαR
  obtain ⟨hC, hP⟩ := H0 V s ((le_max_left _ _).trans hn) rfl rfl hαR' hgap
  have heval : (((indepPoly H).eval (-1) : ℤ) : ℝ) = ∑ S ∈ s.all, chi S := eval_eq_sum_chi fun S => Setup.mem_all
  have hcyc : (indepPoly H).eval (-1) = 0 → HasHamiltonianCycle (indepGraph H) := fun h =>
    hC (by rw [← heval, h]; simp)
  refine ⟨⟨cycle_necessary, hcyc⟩, path_necessary, fun h => ?_⟩
  rcases (by rw [abs_le] at h; omega : (indepPoly H).eval (-1) = 0 ∨ (indepPoly H).eval (-1) = 1 ∨
    (indepPoly H).eval (-1) = -1) with h | h | h
  · exact (hcyc h).path
  · exact hP (Or.inl (by rw [← heval, h]; simp))
  · exact hP (Or.inr (by rw [← heval, h]; simp))

end IndepPos
