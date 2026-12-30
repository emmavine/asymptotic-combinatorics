module

public import Decomp.Place.Virtual
public import Decomp.Words
public import Decomp.Extract.Tools

@[expose] public section

/-!
# The cyclic order of the levels

The decisive transition of the digit `i` starts at the stage `i`. `nx x` is the deterministic successor of the level `x`; the levels form a single cycle, so
they are numbered by `Fin (k + 1)`.
-/

namespace Decomp.Reserve

open Finset Equiv Decomp.Place

variable {T K : ℕ}

lemma passFun_injective (j : Fin T) : Function.Injective (passFun j : Word T → Word T) := by
  intro z z' h
  have h1 : ∀ i, i ≠ j → z i = z' i := fun i hi => by
    have := congrFun h i
    rwa [passFun_ne hi, passFun_ne hi] at this
  funext i
  by_cases hi : i = j
  · subst hi
    have h2 := congrFun h i
    rw [passFun_same, passFun_same, sgn_congr fun i' hi' => h1 i' hi'.ne'] at h2
    exact add_right_cancel h2
  · exact h1 i hi

/-- The passage at the stage `s`, on the words. -/
noncomputable def passE (s : ℕ) : Perm (Word T) :=
  if h : s < T then Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (passFun_injective ⟨s, h⟩)) else 1

lemma passE_dec (j : Fin T) (z : Word T) : passE (j : ℕ) z = passFun j z := by
  unfold passE; rw [dif_pos j.2]; rfl

lemma passE_ord {s : ℕ} (h : T ≤ s) : (passE s : Perm (Word T)) = 1 := dif_neg (by omega)

variable [NeZero K]

/-- **The deterministic successor** of a level. -/
noncomputable def nx : Perm (Fin K × Word T) where
  toFun x := (x.1 + 1, passE x.1 x.2)
  invFun y := (y.1 - 1, (passE ((y.1 - 1 : Fin K) : ℕ)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

lemma nx_apply (x : Fin K × Word T) : nx x = (x.1 + 1, passE x.1 x.2) := rfl

/-- The value of the next stage. -/
lemma val_next (hK : 2 ≤ K) (s : Fin K) : ((s + 1 : Fin K) : ℕ) = if (s : ℕ) + 1 = K then 0 else (s : ℕ) + 1 := by
  rw [Fin.val_add]
  have h1 : ((1 : Fin K) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have := s.2
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma val_next' (hK : 2 ≤ K) {s : Fin K} (h : (s : ℕ) + 1 < K) : ((s + 1 : Fin K) : ℕ) = (s : ℕ) + 1 := by
  rw [val_next hK, if_neg (by omega)]

theorem isCircuit_nx (hT : T < K) : Decomp.IsCircuit (nx : Perm (Fin K × Word T)) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne K)
  set K := k + 1 with hKk
  let π : ZMod K → Perm (Word T) := fun s => passE s.val
  have cast : ∀ n : ℕ, n < K → (n : ZMod K).val = n := fun n hn => ZMod.val_natCast_of_lt hn
  have hπ : ∀ n : ℕ, n < K → π n = passE n := fun n hn => by change passE _ = _; rw [cast n hn]
  have h : Decomp.IsCircuit (levelNext π) := by
    refine isCircuit_levelNext π 0 ?_
    have : walk π 0 K = turn (Fin T) := by
      ext1 z
      funext i
      have h := suffix_walk (pos := fun i : Fin T => (i : ℕ)) (fun i j h => h) 0 (fun n => walk π 0 n z) K ?_ ?_ K le_rfl i (Nat.zero_le _)
      · simp only [zero_add, i.2.trans hT, if_true] at h
        rw [h, turn_apply]; rfl
      · intro i n hnK hn i' _
        rw [zero_add] at hn
        simp only [walk, zero_add, Perm.mul_apply]
        rw [hπ n hnK, ← hn, passE_dec]
      · intro n hnK hn i' _
        simp only [zero_add] at hn
        simp only [walk, zero_add, Perm.mul_apply]
        rw [hπ n hnK, passE_ord (by by_contra c; exact hn ⟨n, by omega⟩ rfl), Perm.one_apply]
    rw [this]
    exact isCircuit_turn (Fin T)
  exact h

/-- **The numbering of the levels** by `Fin (k + 1)`. -/
theorem exists_number (hT : T < K) : ∃ (k : ℕ) (e : Fin K × Word T ≃ Fin (k + 1)), k + 1 = K * 3 ^ T ∧ ∀ x, e (nx x) = e x + 1 := by
  have : Nonempty (Fin K × Word T) := ⟨(0, fun _ => 0)⟩
  have key : ∀ N, Fintype.card (Fin K × Word T) = N → ∃ e : Fin K × Word T ≃ ZMod N, ∀ x, e (nx x) = e x + 1 := by
    rintro _ rfl; exact Extract.exists_index (isCircuit_nx hT)
  have c : Fintype.card (Fin K × Word T) = K * 3 ^ T := by rw [Fintype.card_prod, Fintype.card_fin, Layout.card_word]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card (Fin K × Word T) = k + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  obtain ⟨e, he⟩ := key _ hk
  exact ⟨k, e, by rw [← c, hk], he⟩

end Decomp.Reserve
