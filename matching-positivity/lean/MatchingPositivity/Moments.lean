module

public import MatchingPositivity.Trace

/-! # Moments of the number of short cycles, and intersecting cycles -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

variable {n d b : ℕ}

/-- rooted cycles with `ℓ + 1 ≤ b` vertices on each side -/
abbrev RC (b n d : ℕ) := (ℓ : Fin b) × (HP (Fin (ℓ + 1)) n d × HP (Fin (ℓ + 1)) n d)

/-- the pairs of half-edges of a rooted cycle -/
def ed (c : RC b n d) (k : Fin (c.1 + 1) ⊕ Fin (c.1 + 1)) : Pt n d × Pt n d :=
  (pts c.2.1 k, pts c.2.2 (twist (finRotate (c.1 + 1)) k))

def EE (c : RC b n d) : Finset (Pt n d × Pt n d) := univ.image (ed c)

def Val (c : RC b n d) : Prop :=
  c.2.1 ∈ hp (Fin (c.1 + 1)) n d ∧ c.2.2 ∈ hp (Fin (c.1 + 1)) n d

instance (c : RC b n d) : Decidable (Val c) := by unfold Val; infer_instance

/-- all pairs of `H` are pairs of the configuration -/
def Pre (H : Finset (Pt n d × Pt n d)) (π : Equiv.Perm (Pt n d)) : Prop := ∀ e ∈ H, π e.1 = e.2

instance (H : Finset (Pt n d × Pt n d)) (π : Equiv.Perm (Pt n d)) : Decidable (Pre H π) := by
  unfold Pre; infer_instance

/-- the rooted cycles of the configuration -/
def pr (b : ℕ) (π : Equiv.Perm (Pt n d)) : Finset (RC b n d) := {c | Val c ∧ Pre (EE c) π}

def ind (H : Finset (Pt n d × Pt n d)) (π : Equiv.Perm (Pt n d)) : ℝ := if Pre H π then 1 else 0

lemma ind_union (H H' : Finset (Pt n d × Pt n d)) (π : Equiv.Perm (Pt n d)) :
    ind (H ∪ H') π = ind H π * ind H' π := by
  have : Pre (H ∪ H') π ↔ Pre H π ∧ Pre H' π := by
    simp only [Pre, mem_union, or_imp, forall_and]
  simp only [ind, this]
  by_cases h1 : Pre H π <;> by_cases h2 : Pre H' π <;> simp [h1, h2]

lemma ind_nonneg (H : Finset (Pt n d × Pt n d)) (π : Equiv.Perm (Pt n d)) : 0 ≤ ind H π := by
  unfold ind; split_ifs <;> norm_num

lemma avg_ind_le (hd : 3 ≤ d) (hn : 0 < n) {H : Finset (Pt n d × Pt n d)} (hH : #H ≤ 2 * n) :
    avg (ind H) ≤ (1 / (n : ℝ)) ^ #H := by
  have hN := three_le (n := n) hd
  by_cases hinj : Set.InjOn Prod.fst (H : Set (Pt n d × Pt n d)) ∧
      Set.InjOn Prod.snd (H : Set (Pt n d × Pt n d))
  swap
  · have : ∀ π : Equiv.Perm (Pt n d), ind H π = 0 := by
      intro π
      refine if_neg fun h => hinj ⟨?_, ?_⟩
      · intro x hx y hy hxy
        exact Prod.ext hxy (by rw [← h x hx, ← h y hy]; exact congrArg π hxy)
      · intro x hx y hy hxy
        refine Prod.ext (π.injective ?_) hxy
        rw [h x hx, h y hy]; exact hxy
    rw [avg, sum_eq_zero fun π _ => this π, zero_div]; positivity
  obtain ⟨h1, h2⟩ := hinj
  let κ := {e // e ∈ H}
  have hκ : Fintype.card κ = #H := Fintype.card_coe H
  let f : κ → Pt n d := fun e => e.1.1
  let g : κ → Pt n d := fun e => e.1.2
  have hf : Function.Injective f := fun a b h => Subtype.ext (h1 a.2 b.2 h)
  have hg : Function.Injective g := fun a b h => Subtype.ext (h2 a.2 b.2 h)
  have key := sum_orb (Ω := Pt n d) (κ := κ) 0 ∅ (fun x => if x = (∅, f) then 1 else 0)
    (fun x => if x = (∅, g) then 1 else 0)
  have mf : ((∅ : Finset (Pt n d)), f) ∈ orb (κ := κ) (Pt n d) 0 ∅ := by simp [orb, hf]
  have mg : ((∅ : Finset (Pt n d)), g) ∈ orb (κ := κ) (Pt n d) 0 ∅ := by simp [orb, hg]
  have e1 : ∀ π : Equiv.Perm (Pt n d), ∑ x ∈ orb (κ := κ) (Pt n d) 0 ∅,
      (if x = (∅, f) then (1 : ℝ) else 0) * (if act π x = (∅, g) then 1 else 0) = ind H π := by
    intro π
    rw [sum_eq_single (∅, f)]
    · have : act π ((∅ : Finset (Pt n d)), f) = (∅, g) ↔ Pre H π := by
        simp only [act, map_empty, Prod.mk.injEq, true_and, funext_iff, Function.comp, Pre]
        exact ⟨fun h e he => h ⟨e, he⟩, fun h e => h e.1 e.2⟩
      simp [this, ind]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd mf h
  rw [sum_congr rfl fun π _ => e1 π, sum_ite_eq' , sum_ite_eq', if_pos mf, if_pos mg,
    card_orb (by simp), hκ, card_Pt] at key
  have hfac : ((n * d).factorial : ℝ) ≠ 0 := by positivity
  rw [avg, key, mul_div_cancel_left₀ _ hfac]
  simp only [Nat.choose_zero_right, card_empty, Nat.sub_zero, mul_one, one_div, inv_pow]
  refine inv_anti₀ (by positivity) ?_
  have h3 := Nat.pow_sub_le_descFactorial (n * d) #H
  have h4 : n ^ #H ≤ (n * d + 1 - #H) ^ #H := Nat.pow_le_pow_left (by omega) _
  exact_mod_cast h4.trans h3

/-! ### The combinatorial inequality -/

lemma trace_ineq {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : Equiv.Perm ι) (F : Finset (ι ⊕ ι))
    (A B : Finset ι) (h1 : ∀ j, Sum.inl j ∈ F → j ∈ A ∧ j ∈ B)
    (h2 : ∀ j, Sum.inr j ∈ F → j ∈ A ∧ τ j ∈ B) :
    #F ≤ #A + #B ∧ ((∀ C : Finset ι, C.Nonempty → (∀ j ∈ C, τ j ∈ C) → C = univ) →
      (A.Nonempty ∨ B.Nonempty) → F ≠ univ → #F + 1 ≤ #A + #B) := by
  have sA : F ⊆ A.disjSum A := by
    rintro (j | j) hj
    · exact inl_mem_disjSum.2 (h1 j hj).1
    · exact inr_mem_disjSum.2 (h2 j hj).1
  have sB : F ⊆ B.disjSum (B.map τ.symm.toEmbedding) := by
    rintro (j | j) hj
    · exact inl_mem_disjSum.2 (h1 j hj).2
    · refine inr_mem_disjSum.2 ?_
      rw [mem_map_equiv]; simpa using (h2 j hj).2
  have cA := card_le_card sA
  have cB := card_le_card sB
  rw [card_disjSum] at cA cB
  rw [card_map] at cB
  refine ⟨by omega, fun htr hne hF => ?_⟩
  by_contra hcon
  have eA : F = A.disjSum A := eq_of_subset_of_card_le sA (by rw [card_disjSum]; omega)
  have eB : F = B.disjSum (B.map τ.symm.toEmbedding) :=
    eq_of_subset_of_card_le sB (by rw [card_disjSum, card_map]; omega)
  have hA : A.Nonempty := by
    rw [← card_pos]
    rcases hne with h | h
    · exact card_pos.2 h
    · have := card_pos.2 h; omega
  have hAu : A = univ := htr A hA fun j hj => by
    have a1 : Sum.inr j ∈ F := by rw [eA]; exact inr_mem_disjSum.2 hj
    have a2 : Sum.inl (τ j) ∈ F := by rw [eB]; exact inl_mem_disjSum.2 (h2 j a1).2
    exact (h1 _ a2).1
  apply hF
  rw [eA, hAu]; ext (j | j) <;> simp

open Fin.CommRing in
lemma finRotate_trans (ℓ : ℕ) (C : Finset (Fin (ℓ + 1))) (hC : C.Nonempty)
    (h : ∀ j ∈ C, finRotate (ℓ + 1) j ∈ C) : C = univ := by
  obtain ⟨a, ha⟩ := hC
  have h1 : ∀ m : ℕ, a + (m : Fin (ℓ + 1)) ∈ C := by
    intro m
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      have := h _ ih
      rw [finRotate_apply] at this
      push_cast; rwa [← add_assoc]
  refine eq_univ_of_forall fun x => ?_
  have := h1 (x - a).val
  rw [Fin.cast_val_eq_self] at this
  simpa using this

/-! ### Counting rooted cycles near a given set of pairs -/

/-- the cycle meets the vertices of `H` -/
def Meet (H : Finset (Pt n d × Pt n d)) (c : RC b n d) : Prop :=
  (∃ j, c.2.1.1 j ∈ H.image fun e => e.1.1) ∨ (∃ j, c.2.2.1 j ∈ H.image fun e => e.2.1)

lemma ed_injective {c : RC b n d} (hc : Val c) : Function.Injective (ed c) := fun x y h =>
  pts_injective hc.1 (congrArg Prod.fst h)

lemma card_EE {c : RC b n d} (hc : Val c) : #(EE c) = 2 * (c.1 + 1) := by
  rw [EE, card_image_of_injective _ (ed_injective hc), card_univ, Fintype.card_sum, Fintype.card_fin]
  ring

lemma card_near (ℓ : ℕ) (V : Finset (Fin n)) (A : Finset (Fin ℓ)) :
    #{L : HP (Fin ℓ) n d | ∀ j ∈ A, L.1 j ∈ V} ≤ #V ^ #A * n ^ (ℓ - #A) * (d * d) ^ ℓ := by
  have h1 : ({L : HP (Fin ℓ) n d | ∀ j ∈ A, L.1 j ∈ V} : Finset _) =
      (Fintype.piFinset fun j => if j ∈ A then V else univ) ×ˢ univ := by
    ext L
    simp only [mem_filter, mem_univ, true_and, mem_product, Fintype.mem_piFinset, and_true]
    refine forall_congr' fun j => ?_
    split_ifs with h <;> simp [h]
  rw [h1, card_product, Fintype.card_piFinset]
  refine le_of_eq ?_
  congr 1
  · rw [prod_congr rfl fun j _ => show #(if j ∈ A then V else univ) = if j ∈ A then #V else n by
      split_ifs <;> simp, prod_ite, prod_const, prod_const]
    congr 2
    · congr 1; ext; simp
    · have := card_filter_add_card_filter_not (s := (univ : Finset (Fin ℓ))) (fun j => j ∈ A)
      rw [card_univ, Fintype.card_fin, filter_univ_mem] at this; omega
  · simp

lemma near_bound (K : ℕ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ H : Finset (Pt n d × Pt n d), #H ≤ K →
      (∑ c : RC b n d with Val c, (1 / (n : ℝ)) ^ #(EE c \ H) ≤ C) ∧
      (∀ (P : RC b n d → Prop) [DecidablePred P],
        (∀ c, P c → Meet H c ∧ ¬ EE c ⊆ H) →
        ∑ c : RC b n d with Val c ∧ P c, (1 / (n : ℝ)) ^ #(EE c \ H) ≤ C / n) := by
  classical
  set D : ℕ → ℝ := fun ℓ => 2 ^ ℓ * 2 ^ ℓ * ((K : ℝ) ^ ℓ * (d * d) ^ ℓ) ^ 2 with hD
  refine ⟨∑ ℓ : Fin b, D (ℓ + 1) + 1, by positivity, fun n hn H hH => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- a common estimate, with a gain `g`
  have main : ∀ (g : ℕ) (Q : RC b n d → Prop) [DecidablePred Q],
      (∀ c, Q c → Val c ∧ ∀ F A B, F = univ.filter (fun k => ed c k ∈ H) →
        A = univ.filter (fun j => c.2.1.1 j ∈ H.image fun e => e.1.1) →
        B = univ.filter (fun j => c.2.2.1 j ∈ H.image fun e => e.2.1) → #F + g ≤ #A + #B) →
      ∑ c : RC b n d with Q c, (1 / (n : ℝ)) ^ #(EE c \ H) ≤
        (∑ ℓ : Fin b, D (ℓ + 1)) * (1 / n) ^ g := by
    intro g Q _ hQ
    set VL := H.image fun e => e.1.1
    set VR := H.image fun e => e.2.1
    have hVL : #VL ≤ K := card_image_le.trans hH
    have hVR : #VR ≤ K := card_image_le.trans hH
    rw [sum_filter, ← univ_sigma_univ, sum_sigma, sum_mul]
    refine sum_le_sum fun ℓ _ => ?_
    set m := (ℓ : ℕ) + 1 with hm
    -- group by the anchored vertices
    let aL : HP (Fin m) n d × HP (Fin m) n d → Finset (Fin m) := fun c => univ.filter fun j => c.1.1 j ∈ VL
    let aR : HP (Fin m) n d × HP (Fin m) n d → Finset (Fin m) := fun c => univ.filter fun j => c.2.1 j ∈ VR
    have h1 : ∀ c : HP (Fin m) n d × HP (Fin m) n d,
        (if Q ⟨ℓ, c⟩ then (1 / (n : ℝ)) ^ #(EE (⟨ℓ, c⟩ : RC b n d) \ H) else 0) ≤
          ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
            if (∀ j ∈ A, c.1.1 j ∈ VL) ∧ (∀ j ∈ B, c.2.1 j ∈ VR) then
              (1 / (n : ℝ)) ^ (m - #A) * (1 / (n : ℝ)) ^ (m - #B) * (1 / n) ^ g else 0 := by
      intro c
      split_ifs with hc
      · obtain ⟨hv, hin⟩ := hQ _ hc
        have h2 := hin _ (aL c) (aR c) rfl rfl rfl
        refine le_trans ?_ (single_le_sum (f := fun A : Finset (Fin m) => ∑ B : Finset (Fin m),
            if (∀ j ∈ A, c.1.1 j ∈ VL) ∧ (∀ j ∈ B, c.2.1 j ∈ VR) then
              (1 / (n : ℝ)) ^ (m - #A) * (1 / (n : ℝ)) ^ (m - #B) * (1 / n) ^ g else 0)
          (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity) (mem_univ (aL c)))
        refine le_trans ?_ (single_le_sum (f := fun B : Finset (Fin m) =>
            if (∀ j ∈ aL c, c.1.1 j ∈ VL) ∧ (∀ j ∈ B, c.2.1 j ∈ VR) then
              (1 / (n : ℝ)) ^ (m - #(aL c)) * (1 / (n : ℝ)) ^ (m - #B) * (1 / n) ^ g else 0)
          (fun _ _ => by split_ifs <;> positivity) (mem_univ (aR c)))
        rw [if_pos ⟨fun j hj => (mem_filter.1 hj).2, fun j hj => (mem_filter.1 hj).2⟩,
          ← pow_add, ← pow_add]
        refine pow_le_pow_of_le_one (by positivity) ((div_le_one hn').2 hn1) ?_
        have h3 : #(EE (⟨ℓ, c⟩ : RC b n d) ∩ H) =
            #(univ.filter fun k => ed (⟨ℓ, c⟩ : RC b n d) k ∈ H) := by
          rw [← card_image_of_injective _ (ed_injective hv)]
          congr 1; ext x; simp only [EE, mem_inter, mem_image, mem_univ, true_and, mem_filter]
          constructor
          · rintro ⟨⟨k, rfl⟩, h⟩; exact ⟨k, h, rfl⟩
          · rintro ⟨k, h, rfl⟩; exact ⟨⟨k, rfl⟩, h⟩
        have h4 := card_sdiff_add_card_inter (EE (⟨ℓ, c⟩ : RC b n d)) H
        rw [card_EE hv, h3] at h4
        have h5 : #(aL c) ≤ m := by simpa using card_le_univ (aL c)
        have h6 : #(aR c) ≤ m := by simpa using card_le_univ (aR c)
        dsimp only at h4 h2
        omega
      · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
    refine (sum_le_sum fun c _ => h1 c).trans ?_
    rw [sum_comm]
    have h7 : ∀ A : Finset (Fin m), ∀ B : Finset (Fin m),
        ∑ c : HP (Fin m) n d × HP (Fin m) n d,
          (if (∀ j ∈ A, c.1.1 j ∈ VL) ∧ (∀ j ∈ B, c.2.1 j ∈ VR) then
            (1 / (n : ℝ)) ^ (m - #A) * (1 / (n : ℝ)) ^ (m - #B) * (1 / n) ^ g else 0) ≤
          ((K : ℝ) ^ m * (d * d) ^ m) ^ 2 * (1 / n) ^ g := by
      intro A B
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h8 : ({c : HP (Fin m) n d × HP (Fin m) n d | (∀ j ∈ A, c.1.1 j ∈ VL) ∧
          (∀ j ∈ B, c.2.1 j ∈ VR)} : Finset _) =
          ({L : HP (Fin m) n d | ∀ j ∈ A, L.1 j ∈ VL} : Finset _) ×ˢ
            ({L : HP (Fin m) n d | ∀ j ∈ B, L.1 j ∈ VR} : Finset _) := by
        ext c; simp
      have h9 : ∀ (V : Finset (Fin n)) (A : Finset (Fin m)), #V ≤ K →
          (#{L : HP (Fin m) n d | ∀ j ∈ A, L.1 j ∈ V} : ℝ) * (1 / (n : ℝ)) ^ (m - #A) ≤
            (K : ℝ) ^ m * (d * d) ^ m := by
        intro V A hV
        have hA : #A ≤ m := by simpa using card_le_univ A
        have h10 : (#{L : HP (Fin m) n d | ∀ j ∈ A, L.1 j ∈ V} : ℝ) ≤
            (#V : ℝ) ^ #A * n ^ (m - #A) * (d * d) ^ m := by exact_mod_cast card_near m V A
        have hV' : (#V : ℝ) ≤ K := by exact_mod_cast hV
        have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
        calc _ ≤ ((#V : ℝ) ^ #A * n ^ (m - #A) * (d * d) ^ m) * (1 / (n : ℝ)) ^ (m - #A) := by gcongr
          _ = (#V : ℝ) ^ #A * (d * d) ^ m := by
              rw [one_div, inv_pow]; field_simp
          _ ≤ (K : ℝ) ^ m * (d * d) ^ m := by
              gcongr
              exact (pow_le_pow_left₀ (by positivity) hV' _).trans (pow_le_pow_right₀ hK' hA)
      rw [h8, card_product]; push_cast
      calc _ = ((#{L : HP (Fin m) n d | ∀ j ∈ A, L.1 j ∈ VL} : ℝ) * (1 / (n : ℝ)) ^ (m - #A)) *
            ((#{L : HP (Fin m) n d | ∀ j ∈ B, L.1 j ∈ VR} : ℝ) * (1 / (n : ℝ)) ^ (m - #B)) *
              (1 / n) ^ g := by ring
        _ ≤ ((K : ℝ) ^ m * (d * d) ^ m) * ((K : ℝ) ^ m * (d * d) ^ m) * (1 / n) ^ g := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul (h9 VL A hVL) (h9 VR B hVR)
              (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring
    calc _ ≤ ∑ _A : Finset (Fin m), ∑ _B : Finset (Fin m),
          ((K : ℝ) ^ m * (d * d) ^ m) ^ 2 * (1 / n) ^ g := by
          refine sum_le_sum fun A _ => ?_
          rw [sum_comm]; exact sum_le_sum fun B _ => h7 A B
      _ = _ := by simp [hD]; ring
  -- the hypotheses of the combinatorial inequality
  have hyp : ∀ c : RC b n d, ∀ F A B, F = univ.filter (fun k => ed c k ∈ H) →
      A = univ.filter (fun j => c.2.1.1 j ∈ H.image fun e => e.1.1) →
      B = univ.filter (fun j => c.2.2.1 j ∈ H.image fun e => e.2.1) →
      (∀ j, Sum.inl j ∈ F → j ∈ A ∧ j ∈ B) ∧
        (∀ j, Sum.inr j ∈ F → j ∈ A ∧ finRotate (c.1 + 1) j ∈ B) := by
    rintro c F A B rfl rfl rfl
    constructor <;> intro j hj <;> have hj := (mem_filter.1 hj).2 <;>
      exact ⟨mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨_, hj, rfl⟩⟩,
        mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨_, hj, rfl⟩⟩⟩
  constructor
  · have := main 0 Val fun c hc => ⟨hc, fun F A B hF hA hB => by
      obtain ⟨a1, a2⟩ := hyp c F A B hF hA hB
      simpa using (trace_ineq _ F A B a1 a2).1⟩
    rw [pow_zero, mul_one] at this
    linarith
  · intro P _ hP
    have := main 1 (fun c => Val c ∧ P c) fun c hc => ⟨hc.1, fun F A B hF hA hB => by
      obtain ⟨a1, a2⟩ := hyp c F A B hF hA hB
      refine (trace_ineq _ F A B a1 a2).2 (finRotate_trans _) ?_ ?_
      · rcases (hP c hc.2).1 with ⟨j, hj⟩ | ⟨j, hj⟩
        · left; exact ⟨j, by rw [hA]; exact mem_filter.2 ⟨mem_univ _, hj⟩⟩
        · right; exact ⟨j, by rw [hB]; exact mem_filter.2 ⟨mem_univ _, hj⟩⟩
      · intro hu
        apply (hP c hc.2).2
        intro x hx
        obtain ⟨k, -, rfl⟩ := mem_image.1 hx
        have : k ∈ F := by rw [hu]; exact mem_univ _
        rw [hF] at this; exact (mem_filter.1 this).2⟩
    rw [pow_one, mul_one_div] at this
    refine this.trans ?_
    gcongr; linarith

/-! ### Moments -/

/-- the number of rooted cycles -/
def YY (b : ℕ) (π : Equiv.Perm (Pt n d)) : ℝ := #(pr b π)

lemma ind_mul_YY (H : Finset (Pt n d × Pt n d)) (π : Equiv.Perm (Pt n d)) :
    ind H π * YY b π = ∑ c : RC b n d with Val c, ind (H ∪ EE c) π := by
  have : YY b π = ∑ c : RC b n d with Val c, ind (EE c) π := by
    rw [YY, pr, ← filter_filter, card_filter]; push_cast; rfl
  rw [this, mul_sum]
  exact sum_congr rfl fun c _ => (ind_union _ _ _).symm

lemma YY_nonneg (π : Equiv.Perm (Pt n d)) : 0 ≤ YY b π := by unfold YY; positivity

theorem moment_bound (hd : 3 ≤ d) (a : ℕ) : ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ H : Finset (Pt n d × Pt n d), #H ≤ K →
      avg (fun π => ind H π * YY b π ^ a) ≤ C * (1 / (n : ℝ)) ^ #H := by
  induction a with
  | zero =>
    intro K _
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop K] with n hn hK H hH
    simp only [pow_zero, mul_one, one_mul]
    exact avg_ind_le hd hn (by omega)
  | succ a ih =>
    intro K hK
    obtain ⟨C₁, hC₁, h1⟩ := ih (K + 2 * b) (by omega)
    obtain ⟨C₂, hC₂, h2⟩ := near_bound (d := d) (b := b) K hK
    refine ⟨C₁ * C₂, by positivity, ?_⟩
    filter_upwards [h1, eventually_gt_atTop 0] with n h1 hn H hH
    have e : ∀ π : Equiv.Perm (Pt n d), ind H π * YY b π ^ (a + 1) =
        ∑ c : RC b n d with Val c, ind (H ∪ EE c) π * YY b π ^ a := by
      intro π; rw [← sum_mul, ← ind_mul_YY, pow_succ]; ring
    simp only [e]
    rw [avg_sum]
    calc _ ≤ ∑ c : RC b n d with Val c, C₁ * ((1 / (n : ℝ)) ^ #H * (1 / (n : ℝ)) ^ #(EE c \ H)) := by
          refine sum_le_sum fun c hc => ?_
          have hc := (mem_filter.1 hc).2
          have h3 : #(H ∪ EE c) = #H + #(EE c \ H) := by
            rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
          rw [← pow_add, ← h3]
          refine h1 _ ((card_union_le _ _).trans ?_)
          rw [card_EE hc]; have := c.1.2; omega
      _ = C₁ * (1 / (n : ℝ)) ^ #H * ∑ c : RC b n d with Val c, (1 / (n : ℝ)) ^ #(EE c \ H) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ C₁ * (1 / (n : ℝ)) ^ #H * C₂ := by
          gcongr; exact (h2 n hn H hH).1
      _ = _ := by ring

/-- two cycles that meet have the same pairs -/
def Good (b : ℕ) (π : Equiv.Perm (Pt n d)) : Prop :=
  ∀ c ∈ pr b π, ∀ c' ∈ pr b π, Meet (EE c) c' → EE c' ⊆ EE c

open Classical in
/-- the indicator of the bad configurations -/
noncomputable def bad (b : ℕ) (π : Equiv.Perm (Pt n d)) : ℝ := if Good b π then 0 else 1

theorem bad_small (hd : 3 ≤ d) (b : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    avg (n := n) (d := d) (bad b) ≤ C / n := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := moment_bound (b := b) hd 0 (4 * b + 1) (by omega)
  obtain ⟨C₂, hC₂, h2⟩ := near_bound (d := d) (b := b) (2 * b + 1) (by omega)
  refine ⟨C₁ * C₂ * C₂, by positivity, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with n h1 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∀ π : Equiv.Perm (Pt n d), bad b π ≤ ∑ c : RC b n d with Val c,
      ∑ c' : RC b n d with Val c' ∧ (Meet (EE c) c' ∧ ¬ EE c' ⊆ EE c), ind (EE c ∪ EE c') π := by
    intro π
    unfold bad
    split_ifs with hG
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _ _
    · unfold Good at hG
      push Not at hG
      obtain ⟨c, hc, c', hc', hm, hs⟩ := hG
      have hc := (mem_filter.1 hc).2
      have hc' := (mem_filter.1 hc').2
      refine le_trans ?_ (single_le_sum (f := fun c => ∑ c' : RC b n d with Val c' ∧
        (Meet (EE c) c' ∧ ¬ EE c' ⊆ EE c), ind (EE c ∪ EE c') π)
        (fun _ _ => sum_nonneg fun _ _ => ind_nonneg _ _) (mem_filter.2 ⟨mem_univ c, hc.1⟩))
      refine le_trans ?_ (single_le_sum (f := fun c' => ind (EE c ∪ EE c') π)
        (fun _ _ => ind_nonneg _ _) (mem_filter.2 ⟨mem_univ c', hc'.1, hm, hs⟩))
      rw [ind_union, ind, ind, if_pos hc.2, if_pos hc'.2, one_mul]
  refine (avg_mono e).trans ?_
  rw [avg_sum]
  have h4 := (h2 n hn ∅ (by simp)).1
  simp only [sdiff_empty] at h4
  calc _ ≤ ∑ c : RC b n d with Val c, (1 / (n : ℝ)) ^ #(EE c) * (C₁ * (C₂ / n)) := by
        refine sum_le_sum fun c hc => ?_
        have hc := (mem_filter.1 hc).2
        have hcc : #(EE c) ≤ 2 * b := by rw [card_EE hc]; have := c.1.2; omega
        rw [avg_sum]
        have h5 := (h2 n hn (EE c) (by omega)).2 (fun c' => Meet (EE c) c' ∧ ¬ EE c' ⊆ EE c)
          fun c' h => h
        calc _ ≤ ∑ c' : RC b n d with Val c' ∧ (Meet (EE c) c' ∧ ¬ EE c' ⊆ EE c),
              (1 / (n : ℝ)) ^ #(EE c) * C₁ * (1 / (n : ℝ)) ^ #(EE c' \ EE c) := by
              refine sum_le_sum fun c' hc' => ?_
              have hc' := (mem_filter.1 hc').2.1
              have h6 : #(EE c') ≤ 2 * b := by rw [card_EE hc']; have := c'.1.2; omega
              have h3 : #(EE c ∪ EE c') = #(EE c) + #(EE c' \ EE c) := by
                rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
              have := h1 (EE c ∪ EE c') ((card_union_le _ _).trans (by omega))
              simp only [pow_zero, mul_one] at this
              refine this.trans (le_of_eq ?_)
              rw [h3, pow_add]; ring
          _ ≤ (1 / (n : ℝ)) ^ #(EE c) * C₁ * (C₂ / n) := by
              rw [← mul_sum]; gcongr
          _ = _ := by ring
    _ ≤ C₂ * (C₁ * (C₂ / n)) := by rw [← sum_mul]; gcongr
    _ = _ := by ring

end MatchingPositivity
