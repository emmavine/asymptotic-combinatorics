module

public import Jackson.Step
public import Jackson.Phase
public import Jackson.Bundles
public import Jackson.Scales

/-! # The blocks: residue classes modulo powers of two -/

@[expose] public section

namespace Jackson
open Function Finset

variable {N : ℕ}

/-- Points of the board. -/
abbrev Pt (N : ℕ) := Fin N × Bool

/-- Block of level `j`. -/
def bl (j : ℕ) (z : Pt N) : ℕ := z.1.val % 2 ^ j

lemma bl_lt (j : ℕ) (z : Pt N) : bl j z < 2 ^ j := Nat.mod_lt _ (by positivity)

lemma bl_of_le {j j' : ℕ} (h : j ≤ j') {z w : Pt N} (e : bl j' z = bl j' w) : bl j z = bl j w := by
  unfold bl at *
  rw [← Nat.mod_mod_of_dvd z.1.val (pow_dvd_pow 2 h), e, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)]

/-- The two boards. -/
def KK (K : SimpleGraph (Pt N)) (σ : ℕ) : Prop := (K = ⊤ ∧ σ = 2) ∨ (K = bip Prod.snd ∧ σ = 1)

lemma KK.board {K : SimpleGraph (Pt N)} {σ : ℕ} (h : KK K σ) : IsBoard K := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [isBoard_top, isBoard_bip _]

lemma KK.sig {K : SimpleGraph (Pt N)} {σ : ℕ} (h : KK K σ) : 1 ≤ σ ∧ σ ≤ 2 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

lemma KK.flip {K : SimpleGraph (Pt N)} {σ : ℕ} (h : KK K σ) (x : Pt N) : K.Adj x (x.1, !x.2) := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · intro e; have := congrArg Prod.snd e; simp at this
  · simp [bip]

lemma KK.opp {K : SimpleGraph (Pt N)} {σ : ℕ} (h : KK K σ) {x y : Pt N} (hs : x.2 ≠ y.2) : K.Adj x y := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · intro e; exact hs (congrArg _ e)
  · exact hs

/-- The points of block `i` on one side. -/
def pt (j : ℕ) (hN : 0 < N / 2 ^ j) (i : ℕ) (hi : i < 2 ^ j) (s : Bool) (a : ZMod (N / 2 ^ j)) : Pt N :=
  haveI : NeZero (N / 2 ^ j) := ⟨hN.ne'⟩
  (⟨i + 2 ^ j * a.val, by
    have h1 := ZMod.val_lt a
    have h2 := Nat.div_mul_le_self N (2 ^ j)
    calc i + 2 ^ j * a.val < 2 ^ j + 2 ^ j * a.val := by omega
      _ = 2 ^ j * (a.val + 1) := by ring
      _ ≤ 2 ^ j * (N / 2 ^ j) := Nat.mul_le_mul_left _ h1
      _ ≤ N := by rw [mul_comm]; exact h2⟩, s)

lemma pt_inj (j : ℕ) (hN : 0 < N / 2 ^ j) (i : ℕ) (hi : i < 2 ^ j) (s : Bool) : Injective (pt j hN i hi s) := fun a b h => by
  haveI : NeZero (N / 2 ^ j) := ⟨hN.ne'⟩
  have h1 := congrArg (fun z : Pt N => z.1.val) h
  simp only [pt] at h1
  have h2 : 2 ^ j * a.val = 2 ^ j * b.val := by omega
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by positivity) h2)

lemma pt_bl (j : ℕ) (hN : 0 < N / 2 ^ j) (i : ℕ) (hi : i < 2 ^ j) (s : Bool) (a : ZMod (N / 2 ^ j)) : bl j (pt j hN i hi s a) = i := by
  simp only [pt, bl]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

lemma pt_snd (j : ℕ) (hN : 0 < N / 2 ^ j) (i : ℕ) (hi : i < 2 ^ j) (s : Bool) (a : ZMod (N / 2 ^ j)) : (pt j hN i hi s a).2 = s := rfl

/-- Size of one side of a block. -/
def cnt (N j B : ℕ) : ℕ := (univ.filter fun y : Fin N => y.val % 2 ^ j = B).card

lemma cnt_ge {j B : ℕ} (hB : B < 2 ^ j) : N / 2 ^ j ≤ cnt N j B := by
  rcases Nat.eq_zero_or_pos (N / 2 ^ j) with h | h
  · rw [h]; exact Nat.zero_le _
  haveI : NeZero (N / 2 ^ j) := ⟨h.ne'⟩
  have := card_le_card_of_injOn (s := (univ : Finset (ZMod (N / 2 ^ j)))) (t := univ.filter fun y : Fin N => y.val % 2 ^ j = B)
    (fun a => (pt j h B hB true a).1) (fun a _ => by
      have := pt_bl j h B hB true a
      simpa [bl] using this) (fun a _ b _ h' => pt_inj j h B hB true (Prod.ext h' rfl))
  rwa [card_univ, ZMod.card] at this

lemma cnt_le (j B : ℕ) : cnt N j B ≤ N / 2 ^ j + 1 := by
  have := card_le_card_of_injOn (s := univ.filter fun y : Fin N => y.val % 2 ^ j = B) (t := range (N / 2 ^ j + 1)) (fun y => y.val / 2 ^ j)
    (fun y _ => by
      have := Nat.div_le_div_right (c := 2 ^ j) y.2.le
      simp only [coe_range, Set.mem_Iio]; omega) (fun y hy z hz h => by
      have h1 := (mem_filter.1 hy).2
      have h2 := (mem_filter.1 hz).2
      simp only at h
      have e1 := Nat.div_add_mod y.val (2 ^ j)
      have e2 := Nat.div_add_mod z.val (2 ^ j)
      rw [h1, h] at e1; rw [h2] at e2
      exact Fin.ext (e1.symm.trans e2))
  rwa [card_range] at this

lemma side_card (j B : ℕ) (s : Bool) : (univ.filter fun x : Pts (bl j : Pt N → ℕ) B => x.1.2 = s).card = cnt N j B := by
  refine card_bij (fun x _ => x.1.1) (fun x _ => ?_) (fun a ha b hb h => ?_) (fun y hy => ⟨⟨(y, s), ?_⟩, ?_, rfl⟩)
  · simp only [mem_filter, mem_univ, true_and]; exact x.2
  · exact Subtype.ext (Prod.ext h ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm))
  · exact (mem_filter.1 hy).2
  · simp

lemma pts_card (j B : ℕ) : Fintype.card (Pts (bl j : Pt N → ℕ) B) = 2 * cnt N j B := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Pts (bl j : Pt N → ℕ) B))) (fun x => x.1.2 = true)
  simp only [Bool.not_eq_true] at this
  rw [side_card, side_card, card_univ] at this; omega

lemma block_card (j B : ℕ) : (univ.filter fun z : Pt N => bl j z = B).card ≤ 2 * (N / 2 ^ j + 1) := by
  rw [← Fintype.card_subtype]
  have := pts_card (N := N) j B
  have h := cnt_le (N := N) j B
  unfold Pts at this; omega

lemma kind_block {K : SimpleGraph (Pt N)} {σ : ℕ} (h : KK K σ) (j B : ℕ) : IsKind (inside (bl j) B K) (σ * cnt N j B) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    refine ⟨?_, pts_card j B⟩
    ext x y; simp [inside, Subtype.ext_iff]
  · right
    refine ⟨fun x => x.1.2, ?_, by rw [side_card, one_mul], by rw [side_card, one_mul]⟩
    ext x y; simp [inside, bip]

/-- The union of the complete boards on the blocks. -/
def clq (K : SimpleGraph (Pt N)) (j : ℕ) : SimpleGraph (Pt N) where
  Adj x y := K.Adj x y ∧ bl j x = bl j y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma clq_deg {K : SimpleGraph (Pt N)} {σ : ℕ} (h : KK K σ) (j : ℕ) (x : Pt N) :
    σ * (N / 2 ^ j) ≤ dg (clq K j) x + 1 ∧ dg (clq K j) x ≤ σ * (N / 2 ^ j + 1) := by
  classical
  have h1 := cnt_ge (N := N) (bl_lt j x)
  have h2 := cnt_le (N := N) j (bl j x)
  have sd : ∀ s, (univ.filter fun z : Pt N => bl j z = bl j x ∧ z.2 = s).card = cnt N j (bl j x) := fun s => by
    rw [← side_card j (bl j x) s]
    symm
    refine card_bij (fun z _ => (z : Pt N)) (fun z hz => ?_) (fun a _ b _ h => Subtype.ext h) (fun z hz => ?_)
    · exact mem_filter.2 ⟨mem_univ _, z.2, (mem_filter.1 hz).2⟩
    · obtain ⟨-, a, b⟩ := mem_filter.1 hz; exact ⟨⟨z, a⟩, mem_filter.2 ⟨mem_univ _, b⟩, rfl⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : dg (clq ⊤ j) x + 1 = (univ.filter fun z : Pt N => bl j z = bl j x).card := by
      have : (univ.filter fun y => (clq (⊤ : SimpleGraph (Pt N)) j).Adj x y) = (univ.filter fun z : Pt N => bl j z = bl j x).erase x := by
        ext y; rw [mem_filter, mem_erase, mem_filter]
        exact ⟨fun ⟨a, b, c⟩ => ⟨b.symm, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a.symm, c.symm⟩⟩
      have h3 := card_erase_add_one (s := univ.filter fun z : Pt N => bl j z = bl j x) (a := x) (by simp)
      rw [← this] at h3
      rw [← h3, dg]
    have e2 := card_filter_add_card_filter_not (s := univ.filter fun z : Pt N => bl j z = bl j x) (fun z => z.2 = true)
    simp only [filter_filter, Bool.not_eq_true] at e2
    rw [sd, sd] at e2
    rw [← e2] at e
    constructor <;> omega
  · have e : dg (clq (bip Prod.snd) j) x = cnt N j (bl j x) := by
      rw [← sd (!x.2), dg]
      congr 1
      ext y; rw [mem_filter, mem_filter]
      refine and_congr_right fun _ => ⟨fun ⟨a, b⟩ => ⟨b.symm, ?_⟩, fun ⟨a, b⟩ => ⟨?_, a.symm⟩⟩
      · have a' : x.2 ≠ y.2 := a
        revert a'; cases x.2 <;> cases y.2 <;> simp
      · change x.2 ≠ y.2; rw [b]; cases x.2 <;> simp
    rw [e]; constructor <;> omega

open Classical in
/-- The potentials of the blocks. -/
theorem pot_blocks (b : ℕ) : ∃ S : ℕ, ∀ (N j : ℕ) (K : SimpleGraph (Pt N)) (σ : ℕ) (x : ℝ), KK K σ → S ≤ N / 2 ^ j → 4 ≤ x → Scale (N / 2 ^ j) x →
    ∀ B, ∃ Pot : ℕ → SimpleGraph (Pts (bl j : Pt N → ℕ) B) → Prop,
      (∀ (H : SimpleGraph (Pts (bl j : Pt N → ℕ) B)) (d : ℕ), (∀ y z, H.Adj y z → (inside (bl j) B K).Adj y z) → d ≤ σ * (N / 2 ^ j) →
        (σ * (((N / 2 ^ j : ℕ) : ℝ) + 1) : ℝ) ≤ d + x ^ 198 →
        (∀ y, ((univ.filter fun z => (inside (bl j) B K).Adj y z ∧ ¬ H.Adj y z).card : ℝ) ≤ x ^ 198) → Pot d H) ∧
      ∀ d l : ℕ, d ≤ σ * (N / 2 ^ j) → 2 * x ^ 2 ≤ d → l * (2 * x) ≤ d → PotStep (inside (bl j) B K) b Pot d l := by
  obtain ⟨S, hS⟩ := oneStep b (e := 1 / 100) (by norm_num) (by norm_num)
  refine ⟨S, fun N j K σ x hK ht hx4 hx B => ?_⟩
  by_cases hB : B < 2 ^ j
  swap
  · have em : IsEmpty (Pts (bl j : Pt N → ℕ) B) := ⟨fun z => hB (z.2 ▸ bl_lt j z.1)⟩
    refine ⟨fun _ _ => True, fun _ _ _ _ _ _ => trivial, fun d l _ _ _ H F Z _ _ _ _ _ _ _ => ⟨id, ⟨fun _ => rfl, fun z => em.elim z, fun z => em.elim z⟩, fun z => em.elim z, trivial⟩⟩
  have c1 := cnt_ge (N := N) hB
  have c2 := cnt_le (N := N) j B
  have pc := pts_card (N := N) j B
  set t := N / 2 ^ j
  set v : ℝ := (Fintype.card (Pts (bl j : Pt N → ℕ) B) : ℝ) with hv
  have v1 : (2:ℝ) * t ≤ v := by rw [hv, pc]; push_cast; have : (t:ℝ) ≤ cnt N j B := by exact_mod_cast c1
                                linarith
  have v2 : v ≤ 2 * t + 2 := by rw [hv, pc]; push_cast; have : (cnt N j B : ℝ) ≤ t + 1 := by exact_mod_cast c2
                                linarith
  have v0 : 0 ≤ v := Nat.cast_nonneg _
  have w1 := hx.v1 v v0 v2
  have w2 := hx.v2 v v0 v2
  have w3 := hx.v3 v v1
  obtain ⟨Pot, p1, p2⟩ := hS (Pts (bl j : Pt N → ℕ) B) (inside (bl j) B K) (σ * cnt N j B) (kind_block hK j B) (by rw [pc]; omega)
  refine ⟨Pot, fun H d h1 h2 h3 h4 => p1 H d h1 (h2.trans (Nat.mul_le_mul_left _ c1)) ?_ fun y => ?_, fun d l h1 h2 h3 H F Z a1 a2 a3 a4 a5 a6 a7 => ?_⟩
  · rw [← hv]; push_cast
    have : (σ:ℝ) * cnt N j B ≤ σ * (t + 1) := mul_le_mul_of_nonneg_left (by exact_mod_cast c2) (Nat.cast_nonneg _)
    linarith
  · refine le_trans ?_ ((h4 y).trans w3)
    exact le_of_eq (by congr)
  · obtain ⟨P, q1, q2, q3⟩ := p2 H d F Z l a1 a2 (w1.trans h2) (h1.trans (Nat.mul_le_mul_left _ c1))
      ((mul_le_mul_of_nonneg_left w2 (Nat.cast_nonneg l)).trans h3) (fun y => by
        have h := a3 y
        have h' : (dg H y : ℝ) ≤ d + l := by exact_mod_cast h.1
        have h'' : (d : ℝ) ≤ dg H y + l := by exact_mod_cast h.2
        rw [abs_le]; constructor <;> linarith) a4 a5 (by
        have : ((univ.filter fun x => F x = x).card : ℝ) ≤ l := by exact_mod_cast a6
        refine le_trans (le_of_eq ?_) this; congr) a7
    exact ⟨P, q1, q2, q3⟩

end Jackson
