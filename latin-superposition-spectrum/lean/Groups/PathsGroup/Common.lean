module

public import Groups.PathsGroup.Setup

/-!
# The common colours
-/

@[expose] public section

namespace Groups.PG

open Finset
open scoped Classical

theorem partCommon : PartCommon := by
  intro G _ _ _ I
  obtain ⟨k, m, e, f, s, hs, inj, meven, m2, Z, sec, hsec⟩ := I
  set I : Inp G := ⟨k, m, e, f, s, hs, inj, meven, m2, Z, sec, hsec⟩ with hI
  set n := Fintype.card G with hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  set Ω := (Fin k → Lb G) × (Fin k → commutator G) with hΩ
  set lam : Ω → Fin k → G := fun ω l => sec (ω.1 (Z.rep l) - Z.off l) * (ω.2 l).1 with hlam
  set aa : Fin k → G := fun l => (e l).1 * (e l).2 with haa
  set dd : Fin k → G := fun l => (f l).1 * (f l).2 with hdd
  set Wc : Finset Ω := univ.filter fun ω => Function.Injective (lam ω) ∧ ∀ l l', lam ω l ≠ aa l' ∧ lam ω l ≠ dd l'
    with hWc
  show (∀ l (z : G), (univ.filter fun ω : Ω => lam ω l = z).card * n ≤ Fintype.card Ω) ∧
    (6 * (k : ℝ) ^ 2 ≤ n → (Fintype.card Ω : ℝ) ≤ 2 * Wc.card)
  have πm : ∀ x y : G, lb (x * y) = lb x + lb y := fun x y => by simp only [lb, map_mul, ofMul_mul]
  set K := (commutator G : Subgroup G) with hKd
  have πK : ∀ t : K, lb t.1 = 0 := by
    intro t
    have : Abelianization.of t.1 = 1 := (QuotientGroup.eq_one_iff _).2 t.2
    simp only [lb, this, ofMul_one]
  have nHK : Fintype.card (Lb G) * Fintype.card K = n := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator G)
    rw [Nat.card_eq_fintype_card] at h
    rw [hn, h, Nat.card_eq_fintype_card (α := K), ← Nat.card_eq_fintype_card (α := Lb G)]
    rfl
  have πlam : ∀ ω l, lb (lam ω l) = ω.1 (Z.rep l) - Z.off l := by
    intro ω l
    simp only [hlam, πm, hsec, πK, add_zero]
  -- one common colour
  have lam_iff : ∀ ω l z, lam ω l = z → ω.1 (Z.rep l) = lb z + Z.off l ∧ (ω.2 l).1 = (sec (lb z))⁻¹ * z := by
    intro ω l z h
    have a : ω.1 (Z.rep l) - Z.off l = lb z := by rw [← πlam, h]
    refine ⟨by rw [← a]; abel, ?_⟩
    simp only [hlam] at h
    rw [a] at h
    rw [eq_inv_mul_iff_mul_eq]; exact h
  have NΩ : Fintype.card Ω = Fintype.card (Fin k → Lb G) * Fintype.card (Fin k → K) :=
    Fintype.card_prod _ _
  have Npos : 0 < Fintype.card Ω := Fintype.card_pos_iff.2 ⟨(fun _ => 0, fun _ => 1)⟩
  have two_coord : ∀ (ev : Ω → Prop) [DecidablePred ev] (l l' : Fin k)
      (g : (Fin k → Lb G) → Lb G)
      (h : (Fin k → K) → K), (∀ η z, g (Function.update η (Z.rep l) z) = g η) →
      (∀ κ z, h (Function.update κ l' z) = h κ) → (∀ ω, ev ω → ω.1 (Z.rep l) = g ω.1 ∧ ω.2 l' = h ω.2) →
      (univ.filter ev).card * n ≤ Fintype.card Ω := by
    intro ev _ l l' g h ig ih hev
    have sub : univ.filter ev ⊆ (univ.filter fun η : Fin k → Lb G => η (Z.rep l) = g η) ×ˢ
        (univ.filter fun κ : Fin k → K => κ l' = h κ) := by
      intro ω hω
      obtain ⟨a, b⟩ := hev ω (mem_filter.1 hω).2
      exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, a⟩, mem_filter.2 ⟨mem_univ _, b⟩⟩
    have c1 := count_ind (Z.rep l) g ig
    have c2 := count_ind l' h ih
    refine (Nat.mul_le_mul_right n (card_le_card sub)).trans (le_of_eq ?_)
    rw [card_product, ← nHK, NΩ, ← c1, ← c2]
    ring
  have lam_val : ∀ l z, (univ.filter fun ω : Ω => lam ω l = z).card * n ≤ Fintype.card Ω := by
    intro l z
    have mem : (sec (lb z))⁻¹ * z ∈ K := by
      refine (QuotientGroup.eq_one_iff _).1 ?_
      have a : lb (sec (lb z)) = lb z := hsec _
      have b : Abelianization.of (sec (lb z)) = Abelianization.of z := Additive.ofMul.injective a
      have c : Abelianization.of ((sec (lb z))⁻¹ * z) = 1 := by rw [map_mul, map_inv, b, inv_mul_cancel]
      exact c
    refine two_coord _ l l (fun _ => lb z + Z.off l) (fun _ => ⟨_, mem⟩) (fun _ _ => rfl) (fun _ _ => rfl)
      fun ω h => ?_
    obtain ⟨a, b⟩ := lam_iff ω l z h
    exact ⟨a, Subtype.ext b⟩
  have lam_eq : ∀ l l', l ≠ l' → (univ.filter fun ω : Ω => lam ω l = lam ω l').card * n ≤ Fintype.card Ω := by
    intro l l' ne
    by_cases rr : Z.rep l = Z.rep l'
    · have z : (univ.filter fun ω : Ω => lam ω l = lam ω l') = ∅ := by
        refine filter_eq_empty_iff.2 fun ω _ h => ne (Z.inj l (mem_univ _) l' (mem_univ _) rr ?_)
        have a := congrArg lb h
        rw [πlam, πlam, rr] at a
        exact sub_right_injective a
      rw [z, card_empty, Nat.zero_mul]; exact Nat.zero_le _
    refine two_coord _ l l (fun η => η (Z.rep l') - Z.off l' + Z.off l) (fun κ => κ l') (fun η z => ?_)
      (fun κ z => ?_) fun ω h => ?_
    · show Function.update η (Z.rep l) z (Z.rep l') - _ + _ = _
      rw [Function.update_of_ne (Ne.symm rr)]
    · show Function.update κ l z l' = κ l'
      rw [Function.update_of_ne (Ne.symm ne)]
    have a := congrArg lb h
    rw [πlam, πlam] at a
    refine ⟨by rw [← a]; abel, Subtype.ext ?_⟩
    simp only [hlam] at h a
    rw [a] at h
    exact mul_left_cancel h
  -- most choices of the common colours are good
  refine ⟨lam_val, fun k2 => ?_⟩
  show (Fintype.card Ω : ℝ) ≤ 2 * Wc.card
  have half : (Fintype.card Ω : ℝ) ≤ 2 * Wc.card := by
    set E : (Fin k × Fin k) × Fin 3 → Finset Ω := fun p => univ.filter fun ω =>
      (p.2 = 0 ∧ p.1.1 ≠ p.1.2 ∧ lam ω p.1.1 = lam ω p.1.2) ∨ (p.2 = 1 ∧ lam ω p.1.1 = aa p.1.2) ∨
        (p.2 = 2 ∧ lam ω p.1.1 = dd p.1.2) with hE
    have cover : (univ.filter fun ω : Ω => ω ∉ Wc) ⊆ univ.biUnion E := by
      intro ω hω
      have bad := (mem_filter.1 hω).2
      rw [mem_biUnion]
      by_contra none
      apply bad
      have no : ∀ p, ω ∉ E p := fun p hp => none ⟨p, mem_univ _, hp⟩
      refine mem_filter.2 ⟨mem_univ _, fun l l' h => ?_, fun l l' => ⟨fun h => ?_, fun h => ?_⟩⟩
      · by_contra ne
        exact no ((l, l'), 0) (mem_filter.2 ⟨mem_univ _, Or.inl ⟨rfl, ne, h⟩⟩)
      · exact no ((l, l'), 1) (mem_filter.2 ⟨mem_univ _, Or.inr (Or.inl ⟨rfl, h⟩)⟩)
      · exact no ((l, l'), 2) (mem_filter.2 ⟨mem_univ _, Or.inr (Or.inr ⟨rfl, h⟩)⟩)
    have each : ∀ p, (E p).card * n ≤ Fintype.card Ω := by
      rintro ⟨⟨l, l'⟩, i⟩
      have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases three i with rfl | rfl | rfl
      · by_cases ne : l = l'
        · have z : E ((l, l'), 0) = ∅ := filter_eq_empty_iff.2 fun ω _ h => by
            rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
            · exact h ne
            · exact absurd (show (0 : Fin 3) = 1 from h) (by decide)
            · exact absurd (show (0 : Fin 3) = 2 from h) (by decide)
          rw [z, card_empty, Nat.zero_mul]; exact Nat.zero_le _
        refine le_trans (Nat.mul_le_mul_right n (card_le_card fun ω hω => ?_)) (lam_eq l l' ne)
        rcases (mem_filter.1 hω).2 with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact mem_filter.2 ⟨mem_univ _, h⟩
        · exact absurd (show (0 : Fin 3) = 1 from h) (by decide)
        · exact absurd (show (0 : Fin 3) = 2 from h) (by decide)
      · refine le_trans (Nat.mul_le_mul_right n (card_le_card fun ω hω => ?_)) (lam_val l (aa l'))
        rcases (mem_filter.1 hω).2 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd (show (1 : Fin 3) = 0 from h) (by decide)
        · exact mem_filter.2 ⟨mem_univ _, h⟩
        · exact absurd (show (1 : Fin 3) = 2 from h) (by decide)
      · refine le_trans (Nat.mul_le_mul_right n (card_le_card fun ω hω => ?_)) (lam_val l (dd l'))
        rcases (mem_filter.1 hω).2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd (show (2 : Fin 3) = 0 from h) (by decide)
        · exact absurd (show (2 : Fin 3) = 1 from h) (by decide)
        · exact mem_filter.2 ⟨mem_univ _, h⟩
    have s1 := (card_le_card cover).trans card_biUnion_le
    have s2 : (univ.filter fun ω : Ω => ω ∉ Wc).card * n ≤ 3 * k ^ 2 * Fintype.card Ω := by
      refine (Nat.mul_le_mul_right n s1).trans ?_
      rw [sum_mul]
      refine (sum_le_sum fun p _ => each p).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      ring
    have s3 : (univ.filter fun ω : Ω => ω ∉ Wc).card + Wc.card = Fintype.card Ω := by
      have c := card_filter_add_card_filter_not (s := (univ : Finset Ω)) (fun ω => ω ∈ Wc)
      rw [card_univ, filter_univ_mem] at c
      omega
    have s2' : ((univ.filter fun ω : Ω => ω ∉ Wc).card : ℝ) * n ≤ 3 * (k : ℝ) ^ 2 * Fintype.card Ω := by
      exact_mod_cast s2
    have s3' : ((univ.filter fun ω : Ω => ω ∉ Wc).card : ℝ) + Wc.card = Fintype.card Ω := by exact_mod_cast s3
    have s4 : ((univ.filter fun ω : Ω => ω ∉ Wc).card : ℝ) * n ≤ (Fintype.card Ω : ℝ) / 2 * n := by
      refine s2'.trans ?_
      have := mul_le_mul_of_nonneg_right k2 (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
      linarith
    have := le_of_mul_le_mul_right s4 n0
    linarith

  exact half

end Groups.PG
