module

public import MatchingPositivity.Orbit

/-! # Copies of a two-regular pattern, with a planted matching -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n d : ℕ}

/-- half of a placement: a vertex and two half-edges for every index -/
abbrev HP (ι : Type*) (n d : ℕ) := (ι → Fin n) × (ι → Fin d × Fin d)

/-- the half-edges used by a half placement -/
def pts (L : HP ι n d) : ι ⊕ ι → Pt n d :=
  Sum.elim (fun j => (L.1 j, (L.2 j).1)) (fun j => (L.1 j, (L.2 j).2))

/-- the valid half placements -/
def hp (ι : Type*) [Fintype ι] [DecidableEq ι] (n d : ℕ) : Finset (HP ι n d) :=
  {L | Function.Injective L.1 ∧ ∀ j, (L.2 j).1 ≠ (L.2 j).2}

def twist (τ : Equiv.Perm ι) : Equiv.Perm (ι ⊕ ι) := Equiv.sumCongr (Equiv.refl ι) τ

/-- the number of copies of the pattern `τ` in the configuration `π`.
The left vertex `j` is joined to the right vertices `j` and `τ j`. -/
def SS (τ : Equiv.Perm ι) (π : Equiv.Perm (Pt n d)) : ℕ :=
  #{c ∈ hp ι n d ×ˢ hp ι n d | ∀ k, π (pts c.1 k) = pts c.2 (twist τ k)}

omit [Fintype ι] [DecidableEq ι] in
lemma pts_injective' {L : HP ι n d} (h1 : Function.Injective L.1) (h2 : ∀ j, (L.2 j).1 ≠ (L.2 j).2) :
    Function.Injective (pts L) := by
  rintro (a | a) (b | b) h <;> simp only [pts, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
  · rw [h1 h.1]
  · have := h1 h.1; subst this; exact absurd h.2 (h2 a)
  · have := h1 h.1; subst this; exact absurd h.2.symm (h2 a)
  · rw [h1 h.1]

lemma pts_injective {L : HP ι n d} (h : L ∈ hp ι n d) : Function.Injective (pts L) :=
  pts_injective' (mem_filter.1 h).2.1 (mem_filter.1 h).2.2

/-- transversal sets with a given trace on a half placement -/
def alp (i : ℕ) (L : HP ι n d) (F : Finset (ι ⊕ ι)) : ℝ :=
  ∑ S : Finset (Pt n d) with #S = i ∧ ∀ k, pts L k ∈ S ↔ k ∈ F, tr S

lemma sum_orb_pts (i : ℕ) (F : Finset (ι ⊕ ι)) (σ : Equiv.Perm (ι ⊕ ι)) :
    ∑ x ∈ orb (Pt n d) i F, tr x.1 * (#{L ∈ hp ι n d | ∀ k, x.2 k = pts L (σ k)} : ℝ) =
      ∑ L ∈ hp ι n d, alp i L (F.map σ.toEmbedding) := by
  have h1 : ∀ x : Finset (Pt n d) × (ι ⊕ ι → Pt n d),
      tr x.1 * (#{L ∈ hp ι n d | ∀ k, x.2 k = pts L (σ k)} : ℝ) =
        ∑ L ∈ hp ι n d, if ∀ k, x.2 k = pts L (σ k) then tr x.1 else 0 := by
    intro x
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl fun x _ => h1 x, sum_comm]
  refine sum_congr rfl fun L hL => ?_
  rw [← sum_filter, alp]
  refine sum_bij' (fun x _ => x.1) (fun S _ => (S, fun k => pts L (σ k))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, f⟩ h
    simp only [orb, mem_filter, mem_univ, true_and] at h ⊢
    refine ⟨h.1.1, fun k => ?_⟩
    have := h.1.2.2 (σ.symm k)
    rw [h.2, Equiv.apply_symm_apply] at this
    rw [this]; simp [mem_map_equiv]
  · intro S h
    simp only [orb, mem_filter, mem_univ, true_and] at h ⊢
    refine ⟨⟨h.1, (pts_injective hL).comp σ.injective, fun k => ?_⟩, fun _ => trivial⟩
    rw [h.2]; simp [mem_map_equiv]
  · rintro ⟨S, f⟩ h
    simp only [orb, mem_filter, mem_univ, true_and] at h
    refine Prod.ext rfl ?_
    funext k; exact (h.2 k).symm
  · intro S _; rfl
  · intro x _; rfl

/-- exact formula for the joint average -/
theorem avg_mc_SS (i : ℕ) (τ : Equiv.Perm ι) :
    avg (n := n) (d := d) (fun π => mc π i * SS τ π) =
      ∑ F : Finset (ι ⊕ ι), (∑ L ∈ hp ι n d, alp i L F) *
        (∑ L ∈ hp ι n d, alp i L (F.map (twist τ).toEmbedding)) /
          #(orb (κ := ι ⊕ ι) (Pt n d) i F) := by
  set φ : Finset (Pt n d) × (ι ⊕ ι → Pt n d) → ℝ := fun x =>
    tr x.1 * (#{L ∈ hp ι n d | ∀ k, x.2 k = pts L ((Equiv.refl _) k)} : ℝ) with hφ
  set ψ : Finset (Pt n d) × (ι ⊕ ι → Pt n d) → ℝ := fun x =>
    tr x.1 * (#{L ∈ hp ι n d | ∀ k, x.2 k = pts L (twist τ k)} : ℝ) with hψ
  have h1 : ∀ π : Equiv.Perm (Pt n d), (mc π i * SS τ π : ℝ) =
      ∑ F : Finset (ι ⊕ ι), ∑ x ∈ orb (Pt n d) i F, φ x * ψ (act π x) := by
    intro π
    -- the right side is a sum over all pairs with an injective family
    have e1 : ∑ F : Finset (ι ⊕ ι), ∑ x ∈ orb (Pt n d) i F, φ x * ψ (act π x) =
        ∑ x ∈ slice (Pt n d) i ×ˢ (univ : Finset (ι ⊕ ι → Pt n d)), φ x * ψ (act π x) := by
      have : ∀ x : Finset (Pt n d) × (ι ⊕ ι → Pt n d), x ∈ slice (Pt n d) i ×ˢ
          (univ : Finset (ι ⊕ ι → Pt n d)) → φ x * ψ (act π x) ≠ 0 →
          Function.Injective x.2 := by
        intro x _ hne
        have h2 : φ x ≠ 0 := left_ne_zero_of_mul hne
        have h3 : (#{L ∈ hp ι n d | ∀ k, x.2 k = pts L ((Equiv.refl _) k)} : ℝ) ≠ 0 :=
          right_ne_zero_of_mul h2
        obtain ⟨L, hL⟩ := card_ne_zero.1 (by exact_mod_cast h3)
        obtain ⟨hL1, hL2⟩ := mem_filter.1 hL
        have : x.2 = pts L := funext hL2
        rw [this]; exact pts_injective hL1
      rw [← sum_filter_of_ne this, ← sum_fiberwise (g := fun x : Finset (Pt n d) ×
        (ι ⊕ ι → Pt n d) => (univ.filter fun k => x.2 k ∈ x.1))]
      refine sum_congr rfl fun F _ => sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [orb, mem_filter, mem_univ, true_and, mem_product, mem_powersetCard,
        subset_univ, and_true, Finset.ext_iff]
      tauto
    rw [e1, sum_product]
    have e2 : ∀ S : Finset (Pt n d), ∑ f : ι ⊕ ι → Pt n d, φ (S, f) * ψ (act π (S, f)) =
        tr S * tr (S.map π.toEmbedding) * SS τ π := by
      intro S
      have e3 : ∀ f : ι ⊕ ι → Pt n d, φ (S, f) * ψ (act π (S, f)) =
          ∑ L ∈ hp ι n d, if ∀ k, f k = pts L k then tr S * tr (S.map π.toEmbedding) *
            (#{R ∈ hp ι n d | ∀ k, π (f k) = pts R (twist τ k)} : ℝ) else 0 := by
        intro f
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have h9 : φ (S, f) = tr S * (#{L ∈ hp ι n d | ∀ k, f k = pts L k} : ℝ) := rfl
        have h10 : ψ (act π (S, f)) = tr (S.map π.toEmbedding) *
          (#{R ∈ hp ι n d | ∀ k, π (f k) = pts R (twist τ k)} : ℝ) := rfl
        rw [h9, h10]; ring
      rw [sum_congr rfl fun f _ => e3 f, sum_comm]
      have e4 : ∀ L ∈ hp ι n d, (∑ f : ι ⊕ ι → Pt n d, if ∀ k, f k = pts L k then
          tr S * tr (S.map π.toEmbedding) *
            (#{R ∈ hp ι n d | ∀ k, π (f k) = pts R (twist τ k)} : ℝ) else 0) =
          tr S * tr (S.map π.toEmbedding) *
            (#{R ∈ hp ι n d | ∀ k, π (pts L k) = pts R (twist τ k)} : ℝ) := by
        intro L _
        rw [sum_eq_single (pts L)]
        · simp
        · intro f _ hf; rw [if_neg]; intro h; exact hf (funext h)
        · intro h; exact absurd (mem_univ _) h
      rw [sum_congr rfl e4, ← mul_sum]
      congr 1
      rw [SS, card_filter, sum_product]
      push_cast
      refine sum_congr rfl fun L _ => ?_
      rw [card_filter]; push_cast; rfl
    rw [sum_congr rfl fun S _ => e2 S, ← sum_mul, mc_eq]
  have hf : ((n * d).factorial : ℝ) ≠ 0 := by positivity
  rw [avg, sum_congr rfl fun π _ => h1 π, sum_comm, sum_div]
  refine sum_congr rfl fun F _ => ?_
  rw [sum_orb, card_Pt, mul_div_cancel_left₀ _ hf]
  have e5 := sum_orb_pts (n := n) (d := d) i F (Equiv.refl (ι ⊕ ι))
  have e6 := sum_orb_pts (n := n) (d := d) i F (twist τ)
  have e7 : F.map (Equiv.refl (ι ⊕ ι)).toEmbedding = F := by ext; simp
  rw [e7] at e5
  rw [← e5, ← e6]

/-! ### Transversal sets with a prescribed trace -/

noncomputable def rat (n d i g : ℕ) : ℝ := bas n g i / d ^ g

lemma supSum_tr {i : ℕ} (hd : 0 < d) (hi : i ≤ n) {T : Finset (Pt n d)} (hT : Transversal T) :
    supSum i tr T = n.choose i * d ^ i * rat n d i #T := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rcases Nat.lt_or_ge i #T with h | h
  · rw [rat, bas, Nat.choose_eq_zero_of_lt h, supSum, sum_eq_zero]
    · simp
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS
      have := card_le_card hS.2; omega
  induction i, h using Nat.le_induction with
  | base =>
    rw [supSum_self _ _ rfl, tr, if_pos hT, rat, bas, Nat.choose_self]
    have : (n.choose #T : ℝ) ≠ 0 := by
      have := Nat.choose_pos hi; positivity
    push_cast; field_simp
  | succ i h ih =>
    have h1 := supSum_succ i (tr (n := n) (d := d)) T
    have h2 : supSum i (down tr) T = ((n : ℝ) - i) * d * supSum i tr T := by
      rw [supSum, supSum, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [down_tr, (mem_powersetCard.1 (mem_filter.1 hS).1).2]
    rw [h2, ih (by omega)] at h1
    have h3 : ((i : ℝ) + 1 - #T) ≠ 0 := by
      have : (#T : ℝ) ≤ i := by exact_mod_cast h
      linarith
    refine mul_left_cancel₀ h3 (h1.trans ?_)
    have h4 : (n.choose (i + 1) : ℝ) * (i + 1) = n.choose i * ((n : ℝ) - i) := by
      have := Nat.choose_succ_right_eq n i
      rw [← Nat.cast_sub (by omega : i ≤ n)]; exact_mod_cast this
    have h5 : ((i + 1).choose #T : ℝ) * (i + 1 - #T) = (i + 1) * i.choose #T := by
      have := Nat.choose_mul_succ_eq i #T
      have h6 : ((i + 1 - #T : ℕ) : ℝ) = i + 1 - #T := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h6, mul_comm ((i : ℝ) + 1)]; exact_mod_cast this.symm
    simp only [rat, bas]
    rw [pow_succ]
    linear_combination (d ^ i * d * (i.choose #T) / n.choose #T / d ^ #T : ℝ) * (-h4) -
      (d ^ i * d * n.choose (i + 1) / n.choose #T / d ^ #T : ℝ) * h5

/-- the type of an index with respect to a trace -/
def ty (F : Finset (ι ⊕ ι)) (j : ι) : Fin 3 :=
  if Sum.inl j ∈ F then 1 else if Sum.inr j ∈ F then 2 else 0

def cc : Fin 3 → Fin 3 → ℝ := ![![1, -1, -1], ![0, 1, 0], ![0, 0, 1]]

/-- traces with at most one half-edge at every vertex -/
def Tv (F : Finset (ι ⊕ ι)) : Prop := ∀ j, ¬ (Sum.inl j ∈ F ∧ Sum.inr j ∈ F)

instance (F : Finset (ι ⊕ ι)) : Decidable (Tv F) := by unfold Tv; infer_instance

noncomputable def cA (n d i : ℕ) (F : Finset (ι ⊕ ι)) : ℝ :=
  if Tv F then ∑ h : ι → Fin 3, (∏ j, cc (ty F j) (h j)) * rat n d i #{j | h j ≠ 0} else 0

lemma alp_eq {i : ℕ} (hd : 0 < d) (hi : i ≤ n) {L : HP ι n d} (hL : L ∈ hp ι n d)
    (F : Finset (ι ⊕ ι)) : alp i L F = n.choose i * d ^ i * cA n d i F := by
  obtain ⟨hu, ha⟩ : Function.Injective L.1 ∧ ∀ j, (L.2 j).1 ≠ (L.2 j).2 := (mem_filter.1 hL).2
  -- both half-edges at a vertex cannot be inside
  have hno : ∀ S : Finset (Pt n d), Transversal S → ∀ j,
      ¬ (pts L (Sum.inl j) ∈ S ∧ pts L (Sum.inr j) ∈ S) := by
    intro S hS j ⟨h1, h2⟩
    have := hS h1 h2 rfl
    simp only [pts, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and] at this
    exact ha j this
  by_cases hF : Tv F
  swap
  · rw [cA, if_neg hF, mul_zero, alp]
    refine sum_eq_zero fun S hS => ?_
    simp only [mem_filter, mem_univ, true_and] at hS
    refine if_neg fun hT => hF fun j hj => hno S hT j ⟨(hS.2 _).2 hj.1, (hS.2 _).2 hj.2⟩
  rw [cA, if_pos hF, mul_sum]
  -- the points required by `h`
  set I : Fin 3 → ι → Finset (Pt n d) → ℝ := fun o j S =>
    if o = 0 then 1 else if o = 1 then (if pts L (Sum.inl j) ∈ S then 1 else 0)
      else (if pts L (Sum.inr j) ∈ S then 1 else 0) with hI
  have h1 : ∀ S : Finset (Pt n d), Transversal S →
      (if ∀ k, pts L k ∈ S ↔ k ∈ F then (1 : ℝ) else 0) =
        ∏ j, ∑ o : Fin 3, cc (ty F j) o * I o j S := by
    intro S hS
    have h2 : ∀ j, ∑ o : Fin 3, cc (ty F j) o * I o j S =
        if (pts L (Sum.inl j) ∈ S ↔ Sum.inl j ∈ F) ∧ (pts L (Sum.inr j) ∈ S ↔ Sum.inr j ∈ F)
          then 1 else 0 := by
      intro j
      have h3 := hno S hS j
      have h4 := hF j
      rw [Fin.sum_univ_three]
      simp only [hI, ty, cc]
      by_cases a : Sum.inl j ∈ F <;> by_cases b : Sum.inr j ∈ F <;>
        by_cases c : pts L (Sum.inl j) ∈ S <;> by_cases e : pts L (Sum.inr j) ∈ S <;>
        simp_all
    rw [prod_congr rfl fun j _ => h2 j, prod_ite_zero, prod_const_one]
    congr 1
    simp only [mem_univ, true_implies, Sum.forall, eq_iff_iff, forall_and]
  have h5 : alp i L F = ∑ S ∈ slice (Pt n d) i, ∑ h : ι → Fin 3,
      (∏ j, cc (ty F j) (h j)) * (tr S * ∏ j, I (h j) j S) := by
    have : ({S : Finset (Pt n d) | #S = i ∧ ∀ k, pts L k ∈ S ↔ k ∈ F} : Finset _) =
        (slice (Pt n d) i).filter fun S => ∀ k, pts L k ∈ S ↔ k ∈ F := by
      ext S; simp [mem_powersetCard]
    rw [alp, this, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : Transversal S
    · have e1 := h1 S hS
      rw [prod_univ_sum] at e1
      have e2 : tr S = 1 := if_pos hS
      rw [e2, e1, ← Fintype.piFinset_univ]
      refine sum_congr (by simp) fun h _ => ?_
      rw [prod_mul_distrib, one_mul]
    · have e2 : tr S = 0 := if_neg hS
      simp [e2]
  rw [h5, sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_sum]
  -- the required set
  set T : Finset (Pt n d) := (univ.filter fun j => h j ≠ 0).image
    fun j => if h j = 1 then pts L (Sum.inl j) else pts L (Sum.inr j) with hT
  have hfst : ∀ j, (if h j = 1 then pts L (Sum.inl j) else pts L (Sum.inr j)).1 = L.1 j := by
    intro j; split_ifs <;> rfl
  have hTc : #T = #{j | h j ≠ 0} := by
    refine card_image_of_injective _ fun a b hab => hu ?_
    rw [← hfst a, ← hfst b]; exact congrArg Prod.fst hab
  have hTt : Transversal T := by
    intro x hx y hy hxy
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    simp only [hfst] at hxy
    rw [hu hxy]
  have h6 : ∑ S ∈ slice (Pt n d) i, tr S * ∏ j, I (h j) j S = supSum i tr T := by
    rw [supSum, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    have h7 : ∀ j, I (h j) j S = if (h j ≠ 0 →
        (if h j = 1 then pts L (Sum.inl j) else pts L (Sum.inr j)) ∈ S) then 1 else 0 := by
      intro j
      simp only [hI]
      by_cases a : h j = 0
      · simp [a]
      · by_cases b : h j = 1 <;> simp [a, b]
    rw [prod_congr rfl fun j _ => h7 j, prod_ite_zero, prod_const_one]
    have : (∀ j ∈ (univ : Finset ι), h j ≠ 0 →
        (if h j = 1 then pts L (Sum.inl j) else pts L (Sum.inr j)) ∈ S) ↔ T ⊆ S := by
      rw [hT, image_subset_iff]; simp
    simp only [this]
    split_ifs <;> simp
  rw [h6, supSum_tr hd hi hTt, hTc]; ring

lemma card_hp : (#(hp ι n d) : ℝ) = n.descFactorial (Fintype.card ι) *
    ((d : ℝ) * (d - 1)) ^ Fintype.card ι := by
  have h1 : hp ι n d = ({u : ι → Fin n | Function.Injective u} : Finset _) ×ˢ
      (Fintype.piFinset fun _ : ι => ({x : Fin d × Fin d | x.1 ≠ x.2} : Finset _)) := by
    ext L; simp [hp]
  have h2 : #({u : ι → Fin n | Function.Injective u} : Finset (ι → Fin n)) =
      n.descFactorial (Fintype.card ι) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding ι (Fin n)),
      Fintype.card_embedding_eq, Fintype.card_fin]
  have h3 : (#({x : Fin d × Fin d | x.1 ≠ x.2} : Finset (Fin d × Fin d)) : ℝ) = d * (d - 1) := by
    have : ({x : Fin d × Fin d | x.1 ≠ x.2} : Finset _) = (univ : Finset (Fin d)).offDiag := by
      ext; simp [mem_offDiag]
    rw [this, offDiag_card, card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self d)]
    push_cast; ring
  rw [h1, card_product, h2, Fintype.card_piFinset, prod_const, card_univ]
  push_cast; rw [h3]

/-! ### Limits -/

lemma tendsto_desc {f : ℕ → ℕ} {c : ℝ} (hf : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 c)) (s : ℕ) :
    Tendsto (fun n => ((f n).descFactorial s : ℝ) / (n : ℝ) ^ s) atTop (𝓝 (c ^ s)) := by
  have h1 : Tendsto (fun n : ℕ => ∏ t ∈ range s, ((f n : ℝ) / n - t / n)) atTop
      (𝓝 (∏ _t ∈ range s, (c - 0))) :=
    tendsto_finsetProd _ fun t _ => hf.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  simp only [sub_zero, prod_const, card_range] at h1
  refine h1.congr fun n => ?_
  rw [← descPochhammer_eval_eq_descFactorial ℝ, descPochhammer_eval_eq_prod_range]
  simp only [← sub_div]
  rw [prod_div_distrib, prod_const, card_range]

noncomputable def rr (d : ℕ) (p : ℝ) (F : Finset (ι ⊕ ι)) : ℝ :=
  if Tv F then ∏ j, (if ty F j = 0 then 1 - 2 * (p / d) else p / d) else 0

lemma tendsto_cA {p : ℝ} (hp : 0 ≤ p) (F : Finset (ι ⊕ ι)) :
    Tendsto (fun n => cA n d (pt p n) F) atTop (𝓝 (rr d p F)) := by
  unfold cA rr
  by_cases hF : Tv F
  swap
  · simp only [hF, if_false]; exact tendsto_const_nhds
  simp only [hF, if_true]
  have h1 : ∀ g, Tendsto (fun n => rat n d (pt p n) g) atTop (𝓝 ((p / d) ^ g)) := by
    intro g; rw [div_pow]; exact (tendsto_bas hp g).div_const _
  have h2 : Tendsto (fun n => ∑ h : ι → Fin 3, (∏ j, cc (ty F j) (h j)) *
      rat n d (pt p n) #{j | h j ≠ 0}) atTop
      (𝓝 (∑ h : ι → Fin 3, (∏ j, cc (ty F j) (h j)) * (p / d) ^ #{j | h j ≠ 0})) :=
    tendsto_finsetSum _ fun h _ => (h1 _).const_mul _
  convert h2 using 2
  have h3 : ∀ h : ι → Fin 3, (∏ j, cc (ty F j) (h j)) * (p / d) ^ #{j | h j ≠ 0} =
      ∏ j, cc (ty F j) (h j) * (if h j ≠ 0 then p / d else 1) := by
    intro h
    rw [prod_mul_distrib, ← prod_filter, prod_const]
  rw [sum_congr rfl fun h _ => h3 h, ← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) (fun j o => cc (ty F j) o * (if o ≠ 0 then p / d else 1))]
  refine prod_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_three]
  generalize ty F j = o
  fin_cases o <;> simp [cc]; ring

/-- the limit -/
noncomputable def LAM (d : ℕ) (p : ℝ) (τ : Equiv.Perm ι) : ℝ :=
  ∑ F : Finset (ι ⊕ ι), (((d : ℝ) * (d - 1)) ^ Fintype.card ι) ^ 2 * rr d p F *
    rr d p (F.map (twist τ).toEmbedding) / (p ^ #F * (d - p) ^ (2 * Fintype.card ι - #F))

theorem planted_limit (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (τ : Equiv.Perm ι) :
    Tendsto (fun n => avg (n := n) (d := d) (fun π => W π (pt p n) * SS τ π)) atTop
      (𝓝 (LAM d p τ)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set m := Fintype.card ι with hm
  have hκ : Fintype.card (ι ⊕ ι) = 2 * m := by rw [Fintype.card_sum]; ring
  have tn : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have ti := tendsto_pt hp0.le
  have tN : Tendsto (fun n : ℕ => ((n * d - pt p n : ℕ) : ℝ) / n) atTop (𝓝 (d - p)) := by
    refine ((tendsto_const_nhds (x := (d : ℝ))).sub ti).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := pt_le hp1.le n
    have h2 := three_le (n := n) hd
    have : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  have thp : Tendsto (fun n : ℕ => (#(hp ι n d) : ℝ) / (n : ℝ) ^ m) atTop
      (𝓝 (((d : ℝ) * (d - 1)) ^ m)) := by
    have := (tendsto_desc tn m).mul_const (((d : ℝ) * (d - 1)) ^ m)
    rw [one_pow, one_mul] at this
    refine this.congr fun n => ?_
    rw [card_hp]; ring
  have hlim : Tendsto (fun n : ℕ => ∑ F : Finset (ι ⊕ ι),
      ((#(hp ι n d) : ℝ) / (n : ℝ) ^ m) ^ 2 * cA n d (pt p n) F *
        cA n d (pt p n) (F.map (twist τ).toEmbedding) /
          (((pt p n).descFactorial #F / (n : ℝ) ^ #F) *
            ((n * d - pt p n).descFactorial (2 * m - #F) / (n : ℝ) ^ (2 * m - #F)))) atTop
      (𝓝 (LAM d p τ)) := by
    refine tendsto_finsetSum _ fun F _ => ?_
    refine Tendsto.div (((thp.pow 2).mul (tendsto_cA hp0.le F)).mul (tendsto_cA hp0.le _))
      ((tendsto_desc ti _).mul (tendsto_desc tN _)) ?_
    have : 0 < (d : ℝ) - p := by linarith
    positivity
  refine hlim.congr' ?_
  have hbig : ∀ᶠ n : ℕ in atTop, 2 * m ≤ pt p n := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((2 * m : ℕ) / p)
    filter_upwards [this] with n hn
    refine Nat.le_floor ?_
    rw [div_le_iff₀ hp0] at hn; linarith
  filter_upwards [hbig, eventually_gt_atTop 0] with n hin hn
  have hi := pt_le hp1.le n
  set i := pt p n
  have hN := three_le (n := n) hd
  have hmu := mu_pos hd hi
  have e0 : (fun π : Equiv.Perm (Pt n d) => W π i * SS τ π) =
      fun π => (mu n d i)⁻¹ * (mc π i * SS τ π) := by
    ext π; rw [W]; ring
  rw [e0, avg_smul, avg_mc_SS, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  have hF : #F ≤ 2 * m := by rw [← hκ]; exact card_le_univ F
  have e1 : ∀ F' : Finset (ι ⊕ ι), ∑ L ∈ hp ι n d, alp i L F' =
      #(hp ι n d) * (n.choose i * d ^ i * cA n d i F') := by
    intro F'
    rw [sum_congr rfl fun L hL => alp_eq (by omega) hi hL F', sum_const, nsmul_eq_mul]
  rw [e1, e1, card_orb (by omega), card_Pt, hκ, mu]
  push_cast
  rw [desc_eq hi, desc_eq (show i ≤ n * d by omega), desc_eq (show 2 * m ≤ n * d by omega),
    desc_eq (show #F ≤ i by omega), desc_eq (show 2 * m - #F ≤ n * d - i by omega),
    Nat.cast_choose ℝ hi, Nat.cast_choose ℝ (show i - #F ≤ n * d - 2 * m by omega),
    show n * d - 2 * m - (i - #F) = n * d - i - (2 * m - #F) by omega]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have p : ∀ a : ℕ, (a.factorial : ℝ) ≠ 0 := fun a => by positivity
  have := p i; have := p n; have := p (n * d); have := p (n * d - i); have := p (n - i)
  have := p (i - #F); have := p (n * d - i - (2 * m - #F)); have := p (n * d - 2 * m)
  have e2 : ((n : ℝ) ^ m) ^ 2 = n ^ #F * n ^ (2 * m - #F) := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have e3 : (d : ℝ) ^ (2 * i) = (d ^ i) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [div_pow (#(hp ι n d) : ℝ), e2, e3]
  field_simp

/-- without a planted matching -/
theorem null_limit (hd : 3 ≤ d) (τ : Equiv.Perm ι) :
    Tendsto (fun n => avg (n := n) (d := d) (fun π => (SS τ π : ℝ))) atTop
      (𝓝 (((d : ℝ) - 1) ^ (2 * Fintype.card ι))) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set m := Fintype.card ι with hm
  have hκ : Fintype.card (ι ⊕ ι) = 2 * m := by rw [Fintype.card_sum]; ring
  have tn : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have tN : Tendsto (fun n : ℕ => ((n * d : ℕ) : ℝ) / n) atTop (𝓝 d) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have thp : Tendsto (fun n : ℕ => (#(hp ι n d) : ℝ) / (n : ℝ) ^ m) atTop
      (𝓝 (((d : ℝ) * (d - 1)) ^ m)) := by
    have := (tendsto_desc tn m).mul_const (((d : ℝ) * (d - 1)) ^ m)
    rw [one_pow, one_mul] at this
    refine this.congr fun n => ?_
    rw [card_hp]; ring
  have h1 := (thp.pow 2).div (tendsto_desc tN (2 * m)) (by positivity)
  have e : (((d : ℝ) * (d - 1)) ^ m) ^ 2 / (d : ℝ) ^ (2 * m) = ((d : ℝ) - 1) ^ (2 * m) := by
    have : (d : ℝ) ≠ 0 := by linarith
    rw [← pow_mul, mul_comm m 2, mul_pow]; field_simp
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * m)] with n hn hnm
  have hN := three_le (n := n) hd
  have h2 := avg_mc_SS (n := n) (d := d) 0 τ
  have e0 : ∀ π : Equiv.Perm (Pt n d), mc π 0 = 1 := by
    intro π
    have : ({S ∈ slice (Pt n d) 0 | Transversal S ∧ Transversal (S.map π.toEmbedding)} :
        Finset (Finset (Pt n d))) = {∅} := by
      ext S
      simp only [mem_filter, mem_powersetCard, card_eq_zero, mem_singleton]
      constructor
      · intro h; exact h.1.2
      · rintro rfl; simp [Transversal]
    rw [mc, this, card_singleton]
  simp only [e0, Nat.cast_one, one_mul] at h2
  rw [h2, sum_eq_single ∅]
  · have a1 : ∀ L : HP ι n d, alp 0 L ∅ = 1 := by
      intro L
      rw [alp, sum_eq_single ∅]
      · simp [tr, Transversal]
      · intro S hS hne
        simp only [mem_filter, mem_univ, true_and, card_eq_zero] at hS
        exact absurd hS.1 hne
      · intro h; exact absurd (by simp) h
    simp only [map_empty, a1, sum_const, nsmul_eq_mul, mul_one]
    rw [card_orb (by simp), card_Pt, hκ]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have e2 : ((n : ℝ) ^ m) ^ 2 = n ^ (2 * m) := by rw [← pow_mul, mul_comm]
    have : ((n * d).descFactorial (2 * m) : ℝ) ≠ 0 := by
      have := Nat.descFactorial_pos.2 (show 2 * m ≤ n * d by omega); positivity
    simp only [Pi.div_apply]
    rw [div_pow, e2]
    push_cast
    simp only [Nat.choose_zero_right, card_empty, Nat.sub_zero, Nat.cast_one, mul_one]
    field_simp
  · intro F _ hF
    obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 hF
    have : ∀ L : HP ι n d, alp 0 L F = 0 := by
      intro L
      rw [alp, sum_eq_zero]
      intro S hS
      simp only [mem_filter, mem_univ, true_and, card_eq_zero] at hS
      have := (hS.2 k).2 hk
      rw [hS.1] at this; simp at this
    simp [this]
  · intro h; exact absurd (mem_univ _) h

end MatchingPositivity
