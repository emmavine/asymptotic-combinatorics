module

public import CircularSchedules.Kernel.Count2

/-! # Generic matchings, and how few the others are -/

@[expose] public section

namespace CircularSchedules.Kernel
open Finset Equiv Sequential
open scoped Classical

noncomputable section

variable {N : ℕ} {σ τ : Perm (Fin N)} {S T : Finset (Fin N × Fin N)} {X : Finset (Fin N)}

/-- Apart from the prescribed edges, no edge inside the marked set `X`. -/
def Gen (X : Finset (Fin N)) (T : Finset (Fin N × Fin N)) (τ : Perm (Fin N)) : Prop := ∀ x ∈ X, x ∉ vt T → τ x ∉ X

lemma swap_notMem {a b v : Fin N} (ha : a ∉ X) (hb : b ∉ X) (hv : v ∉ X) : swap a b v ∉ X := by
  rw [swap_apply_def]; split_ifs <;> assumption

lemma swap_fix {a b v : Fin N} (ha : a ∉ X) (hb : b ∉ X) (hv : v ∈ X) : swap a b v = v :=
  swap_apply_of_ne_of_ne (fun q => ha (q ▸ hv)) (fun q => hb (q ▸ hv))

/-- Permutations which fix the marked vertices preserve the prescriptions. -/
lemma cj_mem {g : Perm (Fin N)} (hg : ∀ v ∈ X, g v = v) (hT : vt T ⊆ X) (hσ : σ ∈ Om T) : cj g σ ∈ Om T := by
  obtain ⟨h1, h2⟩ := mem_Om.1 hσ
  refine mem_Om.2 ⟨cj_matching h1, fun e he => ?_⟩
  have q := cj_apply g σ e.1
  rwa [h2 e he, hg _ (hT (mem_vt.2 ⟨e, he, .inl rfl⟩)), hg _ (hT (mem_vt.2 ⟨e, he, .inr rfl⟩))] at q

lemma gen_swap {a b : Fin N} (ha : a ∉ X) (hb : b ∉ X) (h : Gen X T σ) : Gen X T (cj (swap a b) σ) := by
  intro x hx hxT
  have q := cj_apply (swap a b) σ x
  rw [swap_fix ha hb hx] at q
  rw [q]
  exact swap_notMem ha hb (h x hx hxT)

/-- **Two generic matchings are joined by conjugations by transpositions of unmarked vertices.** -/
theorem gen_connected (hT : vt T ⊆ X) (R : Perm (Fin N) → Prop)
    (hR : ∀ ρ ∈ Om T, ∀ a b, a ∉ X → b ∉ X → R ρ → R (cj (swap a b) ρ)) (hσ' : τ ∈ Om T) (gσ' : Gen X T τ) :
    ∀ (d : ℕ) (σ : Perm (Fin N)), σ ∈ Om T → Gen X T σ → (univ.filter fun v => σ v ≠ τ v).card = d → R σ → R τ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro σ hσ gσ hd hr
    obtain ⟨s1, s2⟩ := mem_Om.1 hσ
    obtain ⟨t1, t2⟩ := mem_Om.1 hσ'
    by_cases hall : ∀ v, σ v = τ v
    · rwa [← Equiv.ext hall]
    push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall
    -- a disagreement where both partners are unmarked
    have marked : ∀ x ∈ X, σ x ≠ τ x → σ x ∉ X ∧ τ x ∉ X := by
      intro x hx hne
      have : x ∉ vt T := by
        intro h
        obtain ⟨e, he, q | q⟩ := mem_vt.1 h
        · apply hne; rw [← q, s2 e he, t2 e he]
        · apply hne
          rw [← q, ← s2 e he, s1.2, s2 e he, ← t2 e he, t1.2]
      exact ⟨gσ x hx this, gσ' x hx this⟩
    obtain ⟨v, hv, a1, b1⟩ : ∃ v, σ v ≠ τ v ∧ σ v ∉ X ∧ τ v ∉ X := by
      by_cases h0 : v₀ ∈ X
      · exact ⟨v₀, hv₀, marked v₀ h0 hv₀⟩
      by_cases h1 : σ v₀ ∈ X
      · have : σ (σ v₀) ≠ τ (σ v₀) := fun q => hv₀ (by
          rw [s1.2] at q; have := congrArg τ q; rw [t1.2] at this; exact this.symm)
        exact ⟨σ v₀, this, marked _ h1 this⟩
      by_cases h2 : τ v₀ ∈ X
      · have : σ (τ v₀) ≠ τ (τ v₀) := fun q => hv₀ (by
          rw [t1.2] at q; have := congrArg σ q; rw [s1.2] at this; exact this.symm)
        exact ⟨τ v₀, this, marked _ h2 this⟩
      exact ⟨v₀, hv₀, h1, h2⟩
    set g := swap (σ v) (τ v)
    have hgT : cj g σ ∈ Om T := cj_mem (fun x hx => swap_fix a1 b1 hx) hT hσ
    have v1 : g v = v := swap_apply_of_ne_of_ne (s1.1 v).symm (t1.1 v).symm
    have new : cj g σ v = τ v := by
      have q := cj_apply g σ v
      rwa [v1, swap_apply_left] at q
    have keep : ∀ w, σ w = τ w → cj g σ w = τ w := by
      intro w hw
      have w1 : w ≠ σ v := fun q => hv (by
        have h1 := congrArg σ q; rw [s1.2] at h1
        rw [q, s1.2] at hw; have := congrArg τ hw; rw [t1.2] at this; exact this.symm)
      have w2 : w ≠ τ v := fun q => hv (by
        rw [q, t1.2] at hw; have := congrArg σ hw; rw [s1.2] at this; exact this.symm)
      have w3 : σ w ≠ σ v := fun q => hv (by rw [← σ.injective q]; exact hw)
      have w4 : σ w ≠ τ v := fun q => hv (by rw [hw] at q; rw [← τ.injective q]; exact hw)
      have q := cj_apply g σ w
      rw [swap_apply_of_ne_of_ne w1 w2, swap_apply_of_ne_of_ne w3 w4] at q
      rw [q, hw]
    refine ih _ ?_ (cj g σ) hgT (gen_swap a1 b1 gσ) rfl (hR σ hσ _ _ a1 b1 hr)
    rw [← hd]
    refine card_lt_card ⟨fun w hw => ?_, fun hc => ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, fun q => (mem_filter.1 hw).2 (keep w q)⟩
    · exact (mem_filter.1 (hc (mem_filter.2 ⟨mem_univ _, hv⟩))).2 new

/-- A count over the matchings which are not generic, from the counts with one more prescribed edge. -/
lemma nongen_card (hT : Valid T) (P : Perm (Fin N) → Prop) {r : ℕ}
    (h : ∀ x y, x ∉ vt T → y ∉ vt T → x ≠ y → ((Om (insert (x, y) T)).filter P).card ≤ r) :
    ((Om T).filter fun τ => ¬ Gen X T τ ∧ P τ).card ≤ X.card ^ 2 * r := by
  have sub : ((Om T).filter fun τ => ¬ Gen X T τ ∧ P τ) ⊆
      (X ×ˢ X).biUnion fun e => if e.1 ∉ vt T ∧ e.2 ∉ vt T ∧ e.1 ≠ e.2 then (Om (insert (e.1, e.2) T)).filter P else ∅ := by
    intro τ hτ
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hτ
    unfold Gen at h2
    push Not at h2
    obtain ⟨x, hx, hxT, hy⟩ := h2
    refine mem_biUnion.2 ⟨(x, τ x), mem_product.2 ⟨hx, hy⟩, ?_⟩
    rw [if_pos ⟨hxT, partner_notMem h1 hxT, ((mem_Om.1 h1).1.1 x).symm⟩]
    exact mem_filter.2 ⟨mem_Om_insert.2 ⟨h1, rfl⟩, h3⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _e ∈ X ×ˢ X, r := sum_le_sum fun e _ => by
        split_ifs with q
        · exact h _ _ q.1 q.2.1 q.2.2
        · simp
    _ = _ := by rw [sum_const, card_product, smul_eq_mul]; ring

/-! ## The numbers -/

/-- `2^(n-a-1) (n-a-1)!` -/
def rr (n a : ℕ) : ℕ := 2 ^ (n - a - 1) * (n - a - 1).factorial

lemma rr_succ {n a : ℕ} (h : a + 1 < n) : rr n a = (2 * n - 2 * a - 2) * rr n (a + 1) := by
  unfold rr
  obtain ⟨b, hb⟩ : ∃ b, n = a + b + 2 := ⟨n - a - 2, by omega⟩
  subst hb
  rw [show a + b + 2 - a - 1 = b + 1 by omega, show a + b + 2 - (a + 1) - 1 = b by omega,
    show 2 * (a + b + 2) - 2 * a - 2 = 2 * (b + 1) by omega, pow_succ, Nat.factorial_succ]
  ring

lemma rr_prod {n : ℕ} : ∀ a, a < n → rr n 0 = (∏ i ∈ range a, (2 * n - 2 * i - 2)) * rr n a := by
  intro a
  induction a with
  | zero => intro _; simp
  | succ a ih => intro h; rw [ih (by omega), rr_succ h, prod_range_succ, mul_assoc]

/-- The probability that two independent uniform matchings form one cycle. -/
def pp (n : ℕ) : ℝ := rr n 0 / (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card

end
end CircularSchedules.Kernel
