module

public import IndepPos.Pair.Choice
public import IndepPos.Pair.Asymptotic
public import IndepPos.Transport

/-!
# The general form, and graphs of small maximum degree

* `pairStatement : PairStatement` : the general form, when `R` induces a graph of maximum degree at most one;
* `degree_four : DegreeStatement 4`.
-/

@[expose] public section

namespace IndepPos

open Finset IndepGray

namespace Pack

variable {V : Type} [Fintype V] [DecidableEq V] {s : Pack V}

lemma EΓ_nonneg (f : Finset V → ℝ) : 0 ≤ s.EΓ f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma GammaGap.mono {K K' : ℝ} (h : s.GammaGap K) (hK : K ≤ K') : s.GammaGap K' := fun f => by
  obtain ⟨c, hc⟩ := h f
  exact ⟨c, hc.trans (mul_le_mul_of_nonneg_right hK (EΓ_nonneg f))⟩

lemma card_Γ_ge (hs : s.Good) (h : 2 * s.θ ≤ s.R.card) : 2 ^ s.θ ≤ s.Γ.card := by
  have hbig : 2 ^ s.θ ≤ s.sz ∅ := by
    by_contra hc
    have := w_lt_of_small (not_le.1 hc)
    rw [w_empty] at this; omega
  refine (hs.kept_ge ∅ hbig).trans (card_le_card fun Y hY => ?_)
  have := union_mem_Γ hs empty_mem_base hY
  rwa [empty_union] at this

/-- **The main argument**, for a setup with the parameters of `parameters`. -/
theorem criterion (Δ B : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) : ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (s : Pack V), n₀ ≤ Fintype.card V → s.Good → s.Split → s.Δ = Δ → s.c = 4 * Δ + 10 →
      s.θ = ⌊γ * Fintype.card V⌋₊ → α * Fintype.card V ≤ s.R.card → PartGap s.H s.R ((Fintype.card V : ℝ) ^ B) →
      (∑ S ∈ s.all, chi S = 0 → HasHamiltonianCycle (indepGraph s.H)) ∧
      (∑ S ∈ s.all, chi S = 1 ∨ ∑ S ∈ s.all, chi S = -1 → HasHamiltonianPath (indepGraph s.H)) := by
  classical
  obtain ⟨γ, hγ, n₁, H1⟩ := parameters_pair Δ B hα hα1
  obtain ⟨n₂, H2⟩ := circuit_balanced (B + 10) (B + 16) (by omega) (by omega)
  obtain ⟨n₃, H3⟩ := circuit_gapOne (B + 10) (B + 16) (by omega) (by omega)
  refine ⟨γ, hγ, max n₁ (max n₂ n₃), fun V _ _ s hn hs hsp hΔ hc hθ hR hgap => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3⟩ := hn
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := H1 _ hn1
  set N := Fintype.card V with hN
  rw [← hθ] at p2 p3 p4 p5 p6 p8
  rw [← hΔ] at p3 p5 p9 hc
  rw [← hc] at p5 p9
  have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast p1
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hV : 0 < N := by omega
  have hRpos : 0 < s.R.card := by
    have : (0 : ℝ) < s.R.card := lt_of_lt_of_le (by positivity) hR
    exact_mod_cast this
  have hL := p3 _ hR
  -- the gap of the truncated family
  have hG : s.GammaGap ((N : ℝ) ^ (B + 10)) := by
    have h1 := base_gap (s := s) (by positivity) hgap hRpos hL p4
    exact (gamma_gap hs (by positivity) h1 hV).mono p9
  have hQ : 1 ≤ 2 ^ (s.Δ + s.Δ * s.Δ) := Nat.one_le_two_pow
  have hθR : 2 * s.θ * (s.Δ + 1) ≤ s.R.card := by
    refine le_trans ?_ hL
    have h1 : s.Δ < 2 ^ s.Δ := Nat.lt_two_pow_self
    have h2 : 2 ^ s.Δ ≤ 2 ^ (s.Δ + s.Δ * s.Δ) := Nat.pow_le_pow_right two_pos (by omega)
    exact Nat.mul_le_mul (by omega) (by omega)
  have hθR' : 2 * s.θ ≤ s.R.card := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hθR
  have hRN : s.R.card ≤ N := card_le_univ _
  -- existence of the exact weights
  have hweights : ∀ ζ : Finset V → ℝ, (∀ S, 0 ≤ ζ S) → (∀ S, ζ S ≤ 1 / (N : ℝ) ^ (B + 16)) →
      ∑ S ∈ s.Γ, chi S * (1 - ζ S) = 0 →
      ∃ W, s.Weights (((Nat.sqrt N : ℝ) + 2) / N + 1 / (2 * (N : ℝ) ^ 2)) (1 / (N : ℝ) ^ (B + 16)) ζ W := by
    intro ζ hζ0 hζ1 hbal
    have hτ1 : 1 / (N : ℝ) ^ (B + 16) ≤ 1 / (2 * (N : ℝ) ^ 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : (N : ℝ) ^ 3 ≤ N ^ (B + 16) := pow_le_pow_right₀ hN1 (by omega)
      have h2 : (N : ℝ) ^ 3 = N * N ^ 2 := by ring
      have h3 : 2 * (N : ℝ) ^ 2 ≤ N * N ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hε : (1 : ℝ) ≤ 4 * N * N ^ (B + 10) := by
      have h1 : (1 : ℝ) ≤ N ^ (B + 10) := one_le_pow₀ hN1
      nlinarith
    refine exists_weights hs (T := 4 * N ^ (B + 12)) hV (by positivity) hG (c := s.θ / 4) ?_ (fun S hS => ?_) p5
      (by positivity) hτ1 p6 ?_ ?_ ?_ hζ0 hζ1 hbal
    · have := Nat.le_mul_of_pos_right (2 * s.θ) (show 0 < s.Δ + 1 by omega)
      omega
    · have h1 := card_le_mob hS
      have h2 : (s.Δ + 1) * s.θ ≤ (s.Δ + 1) * (s.mob S).card := by
        refine le_trans ?_ (hθR.trans (hRN.trans h1))
        rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      have h3 := Nat.le_of_mul_le_mul_left h2 (by omega)
      omega
    · set x : ℝ := 1 / (4 * N * N ^ (B + 10)) with hx
      have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; exact hε
      have h1 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
      have h2 : (1 - x) ^ (4 * N ^ (B + 12)) ≤ Real.exp (-(N : ℝ)) := by
        refine (pow_le_pow_left₀ (by linarith) h1 _).trans_eq ?_
        rw [← Real.exp_nat_mul]
        congr 1
        rw [hx]; push_cast; field_simp; ring
      calc _ ≤ Real.exp (-(N : ℝ)) * Real.exp N :=
            mul_le_mul h2 (Setup.two_pow_le_exp N) (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    · rw [div_le_one (by positivity)]; exact hε
    · push_cast
      have h1 : 4 * (N : ℝ) ^ (B + 12) + 4 * N * N ^ (B + 10) ≤ 8 * N ^ (B + 12) := by
        have : (N : ℝ) * N ^ (B + 10) ≤ N ^ (B + 12) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ hN1 (by omega)
        linarith
      have h2 : ((N : ℝ) + 2) * (1 / N ^ (B + 16)) ≤ 2 * N * (1 / N ^ (B + 16)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ 8 * (N : ℝ) ^ (B + 12) * (2 * N * (1 / N ^ (B + 16))) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 16 / (N : ℝ) ^ 3 := by
            have : (N : ℝ) ^ (B + 16) = N ^ (B + 12) * N * N ^ 3 := by ring
            rw [this]; field_simp; norm_num
        _ ≤ _ := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (N : ℝ) ^ 3 = N * N ^ 2 := by ring
            rw [this]
            have h3 : 0 < (N : ℝ) ^ 2 := by positivity
            nlinarith
  have hμ : 0 < ((Nat.sqrt N : ℝ) + 2) / N + 1 / (2 * (N : ℝ) ^ 2) := by positivity
  have hΓ : (2 : ℝ) * N ^ (B + 16) ≤ s.Γ.card := p8.trans (by exact_mod_cast card_Γ_ge hs hθR')
  have hp1 : (N : ℝ) ≤ N ^ (B + 16) := le_self_pow₀ hN1 (by omega)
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
    obtain ⟨l', a1, a2, a3, a4, a5⟩ := reinsert hs hl.nodup hl.mem hl.step fun X hX hw =>
      hl.vertical hs hsp p2 hW hX hw
    have hlen' : l.length ≤ l'.length := by
      rw [← List.toFinset_card_of_nodup hl.nodup, ← List.toFinset_card_of_nodup a1]
      refine card_le_card fun S hS => ?_
      rw [List.mem_toFinset] at hS ⊢
      exact (a2 S).2 (mem_Γ.1 ((hl.mem S).1 hS)).1
    have := hamiltonian_of_list (H := s.H) a1 a2 a3 (by omega)
    rw [a4, a5] at this
    exact this
  rw [signed_sum hs hsp]
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨W, hW⟩ := hweights (fun _ => 0) (fun _ => le_rfl) (fun _ => by positivity) (by simpa using h0)
    obtain ⟨σ, hσ, hσ'⟩ := H2 V s W _ _ hn2 (by positivity) le_rfl hG hμ p7 hW
    obtain ⟨l, hl, hcl⟩ := listing_balanced hW hΓ3 hσ hσ'
    exact (hfinal W _ _ _ l hW hl).2 hcl
  · set ε : ℝ := ∑ S ∈ s.Γ, chi S with hε
    have hεε : ε * ε = 1 := by rcases h1 with h | h <;> rw [h] <;> norm_num
    -- many sets with sign `ε`
    have hmany : N ^ (B + 16) ≤ (s.Γ.filter fun S => chi S = ε).card := by
      have e1 : ∑ S ∈ s.Γ, (1 + ε * chi S) = 2 * ((s.Γ.filter fun S => chi S = ε).card : ℝ) := by
        rw [card_filter]; push_cast; rw [mul_sum]
        refine sum_congr rfl fun S _ => ?_
        rcases h1 with h | h <;> rcases chi_cases S with h' | h' <;> rw [h, h'] <;> norm_num
      rw [sum_add_distrib, ← mul_sum, ← hε, hεε, sum_const, nsmul_eq_mul, mul_one] at e1
      have : (N : ℝ) ^ (B + 16) ≤ ((s.Γ.filter fun S => chi S = ε).card : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨Z, hZ1, hZ2⟩ := exists_subset_card_eq hmany
    set β : ℝ := 1 / (N : ℝ) ^ (B + 16) with hβ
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

end Pack

/-- **General form.** Theorem C of the article. -/
theorem pairStatement : PairStatement := by
  intro Δ B α hα
  have hα' : 0 < min α 1 := lt_min hα one_pos
  obtain ⟨γ, hγ, n₀, H0⟩ := Pack.criterion Δ B hα' (min_le_right _ _)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (1 / γ)
  refine ⟨max n₀ n₁, fun V _ _ H _ R hn hdeg hR hαR hgap => ?_⟩
  have hθ : 1 ≤ ⌊γ * Fintype.card V⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : (n₁ : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
    rw [div_le_iff₀ hγ] at hn₁
    push_cast; nlinarith
  have he : Function.Injective fun v : V => (Fintype.equivFin V v : ℕ) := fun a b h =>
    (Fintype.equivFin V).injective (Fin.ext h)
  let s : Pack V := choice H R (fun v => (Fintype.equivFin V v : ℕ)) ⌊γ * Fintype.card V⌋₊ Δ (filter_card_le hdeg) hR hθ
  have hαR' : min α 1 * Fintype.card V ≤ (s.R.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hαR
  obtain ⟨hC, hP⟩ := H0 V s ((le_max_left _ _).trans hn) (choice_good he) (choice_split he) rfl rfl rfl hαR' hgap
  have heval : (((indepPoly H).eval (-1) : ℤ) : ℝ) = ∑ S ∈ s.all, chi S := eval_eq_sum_chi fun S => Pack.mem_all
  have hcyc : (indepPoly H).eval (-1) = 0 → HasHamiltonianCycle (indepGraph H) := fun h =>
    hC (by rw [← heval, h]; simp)
  refine ⟨⟨cycle_necessary, hcyc⟩, path_necessary, fun h => ?_⟩
  rcases (by rw [abs_le] at h; omega : (indepPoly H).eval (-1) = 0 ∨ (indepPoly H).eval (-1) = 1 ∨
    (indepPoly H).eval (-1) = -1) with h | h | h
  · exact (hcyc h).path
  · exact hP (Or.inl (by rw [← heval, h]; simp))
  · exact hP (Or.inr (by rw [← heval, h]; simp))

/-! ## Partition of the vertices -/

section Partition

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Number of edges between `R` and its complement. -/
def ct (R : Finset V) : ℤ := ∑ a ∈ R, ((univ.filter fun b => b ∉ R ∧ H.Adj a b).card : ℤ)

variable {H}

lemma ct_insert {R : Finset V} {v : V} (hv : v ∉ R) : ct H (insert v R) =
    ct H R - ((R.filter fun b => H.Adj v b).card : ℤ) + ((univ.filter fun b => b ∉ R ∧ H.Adj v b).card : ℤ) := by
  unfold ct
  rw [sum_insert hv]
  have e1 : (univ.filter fun b => b ∉ insert v R ∧ H.Adj v b) = univ.filter fun b => b ∉ R ∧ H.Adj v b := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
    refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
  have e2 : ∀ a ∈ R, ((univ.filter fun b => b ∉ insert v R ∧ H.Adj a b).card : ℤ) =
      ((univ.filter fun b => b ∉ R ∧ H.Adj a b).card : ℤ) - if H.Adj v a then 1 else 0 := by
    intro a _
    have e3 : (univ.filter fun b => b ∉ insert v R ∧ H.Adj a b) = (univ.filter fun b => b ∉ R ∧ H.Adj a b).erase v := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_insert, not_or, mem_erase]; tauto
    rw [e3]
    split_ifs with h
    · have hmem : v ∈ univ.filter fun b => b ∉ R ∧ H.Adj a b := mem_filter.2 ⟨mem_univ _, hv, h.symm⟩
      rw [← card_erase_add_one hmem]; push_cast; ring
    · rw [erase_eq_of_notMem fun hc => h (mem_filter.1 hc).2.2.symm]; ring
  rw [e1, sum_congr rfl e2, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **Partition** (after Lovász): if the maximum degree is at most `d + 2`, `d ≥ 1`, the vertices can be divided into `R`,
which induces a graph of maximum degree at most one, and the rest, of maximum degree at most `d`; and `R` is dominating. -/
lemma exists_partition {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, (univ.filter fun w => H.Adj v w).card ≤ d + 2) :
    ∃ R : Finset V, (∀ r ∈ R, (R.filter fun x => H.Adj r x).card ≤ 1) ∧
      (∀ v ∉ R, (univ.filter fun w => w ∉ R ∧ H.Adj v w).card ≤ d) ∧ Fintype.card V ≤ (d + 3) * R.card := by
  have hsplit : ∀ (R : Finset V) (v : V), (R.filter fun b => H.Adj v b).card +
      (univ.filter fun b => b ∉ R ∧ H.Adj v b).card ≤ d + 2 := by
    intro R v
    rw [← card_union_of_disjoint]
    · refine (card_le_card fun x hx => ?_).trans (hdeg v)
      rcases mem_union.1 hx with h | h
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.2⟩
    · exact disjoint_left.2 fun x hx hx' => (mem_filter.1 hx').2.1 (mem_filter.1 hx).1
  -- a valid partition exists
  have hex : ∃ R : Finset V, (∀ r ∈ R, (R.filter fun x => H.Adj r x).card ≤ 1) ∧
      ∀ v ∉ R, (univ.filter fun w => w ∉ R ∧ H.Adj v w).card ≤ d := by
    obtain ⟨R, -, hmax⟩ := exists_max_image (univ : Finset (Finset V)) (fun R => ct H R - ((d : ℤ) - 1) * R.card)
      univ_nonempty
    refine ⟨R, fun r hr => ?_, fun v hv => ?_⟩
    · have h1 := hmax (R.erase r) (mem_univ _)
      have h2 := ct_insert (H := H) (notMem_erase r R)
      rw [insert_erase hr] at h2
      have h3 := card_erase_add_one hr
      have h4 := hsplit (R.erase r) r
      have h5 : (R.erase r).filter (fun b => H.Adj r b) = R.filter fun b => H.Adj r b := by
        ext b
        rw [mem_filter, mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
      rw [h5] at h2 h4
      rw [h2, ← h3] at h1
      push_cast at h1
      have h6 : ((R.filter fun b => H.Adj r b).card : ℤ) + ((univ.filter fun b => b ∉ R.erase r ∧ H.Adj r b).card : ℤ) ≤
          d + 2 := by exact_mod_cast h4
      have h7 : ((R.filter fun x => H.Adj r x).card : ℤ) ≤ 1 := by nlinarith [h1, h6]
      exact_mod_cast h7
    · have h1 := hmax (insert v R) (mem_univ _)
      rw [ct_insert hv, card_insert_of_notMem hv] at h1
      push_cast at h1
      have h4 := hsplit R v
      have h6 : ((R.filter fun b => H.Adj v b).card : ℤ) + ((univ.filter fun b => b ∉ R ∧ H.Adj v b).card : ℤ) ≤
          d + 2 := by exact_mod_cast h4
      have h7 : ((univ.filter fun w => w ∉ R ∧ H.Adj v w).card : ℤ) ≤ d := by nlinarith [h1, h6]
      exact_mod_cast h7
  -- take `R` as large as possible
  obtain ⟨R₀, hR₀⟩ := hex
  obtain ⟨R, hR, hmax⟩ := exists_max_image (univ.filter fun R : Finset V =>
    (∀ r ∈ R, (R.filter fun x => H.Adj r x).card ≤ 1) ∧ ∀ v ∉ R, (univ.filter fun w => w ∉ R ∧ H.Adj v w).card ≤ d) card
    ⟨R₀, mem_filter.2 ⟨mem_univ _, hR₀⟩⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hR
  refine ⟨R, h1, h2, ?_⟩
  have hdom : ∀ a ∉ R, ∃ b ∈ R, H.Adj a b := by
    intro a ha
    by_contra hc
    push Not at hc
    have h3 := hmax (insert a R) (mem_filter.2 ⟨mem_univ _, fun r hr => ?_, fun v hv => ?_⟩)
    · rw [card_insert_of_notMem ha] at h3; omega
    · rcases mem_insert.1 hr with h | h
      · have : (insert a R).filter (fun x => H.Adj r x) = ∅ := by
          rw [h]
          refine filter_eq_empty_iff.2 fun x hx => ?_
          rcases mem_insert.1 hx with h' | h'
          · rw [h']; exact H.irrefl
          · exact hc x h'
        rw [this]; simp
      · rw [filter_insert, if_neg fun h' => hc r h h'.symm]; exact h1 r h
    · rw [mem_insert, not_or] at hv
      refine (card_le_card fun x hx => ?_).trans (h2 v hv.2)
      obtain ⟨-, k1, k2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, fun h => k1 (mem_insert_of_mem h), k2⟩
  have h3 : (univ : Finset V) ⊆ R ∪ R.biUnion fun v => univ.filter fun w => H.Adj v w := by
    intro v _
    by_cases hv : v ∈ R
    · exact mem_union_left _ hv
    · obtain ⟨b, hb, hadj⟩ := hdom v hv
      exact mem_union_right _ (mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨mem_univ _, hadj.symm⟩⟩)
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  have h5 := card_biUnion_le_card_mul R (fun v => univ.filter fun w => H.Adj v w) (d + 2) fun v _ => hdeg v
  rw [card_univ] at h4
  calc _ ≤ R.card + R.card * (d + 2) := h4.trans (by omega)
    _ = _ := by ring

end Partition

/-- **Maximum degree at most four.** -/
theorem degree_four : DegreeStatement 4 := by
  obtain ⟨n₀, h⟩ := pairStatement 4 9 (1 / 5) (by norm_num)
  refine ⟨max n₀ (128 * 4 ^ 4), fun V _ _ H _ hn hdeg => ?_⟩
  obtain ⟨R, hR, hA, hcard⟩ := exists_partition (H := H) (d := 2) (by norm_num) (filter_card_le hdeg)
  refine h V H R ((le_max_left _ _).trans hn) hdeg hR ?_
    ((gap_of_narrow H R (filter_card_le hdeg) fun I F _ _ hI hF y hy => ?_).mono ?_)
  · have : (Fintype.card V : ℝ) ≤ (2 + 3) * R.card := by exact_mod_cast hcard
    linarith
  · have hout : ∀ x ∈ symmDiff I F, x ∉ R := by
      intro x hx
      rcases mem_symmDiff.1 hx with h | h
      · exact disjoint_left.1 hI h.1
      · exact disjoint_left.1 hF h.1
    refine (card_le_card fun x hx => ?_).trans (hA y (hout y hy))
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_univ _, hout x h1, h2⟩
  · have h1 : (128 * 4 ^ 4 : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
    set n : ℝ := (Fintype.card V : ℝ) with hn
    have hn1 : 1 ≤ n := by linarith
    have h2 : (n + 1) ^ 5 ≤ (2 * n) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    have h3 : 4 ^ 4 * n + 1 ≤ 2 * 4 ^ 4 * n := by linarith
    calc 2 * n * (n + 1) ^ 5 * (4 ^ 4 * n + 1) ≤ 2 * n * (2 * n) ^ 5 * (2 * 4 ^ 4 * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by linarith)) h3 (by positivity) (by positivity)
      _ = 128 * 4 ^ 4 * n ^ 7 := by ring
      _ ≤ n * n ^ 7 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = n ^ 8 * 1 := by ring
      _ ≤ n ^ 8 * n := mul_le_mul_of_nonneg_left hn1 (by positivity)
      _ = n ^ 9 := by ring

end IndepPos
