module

public import Decomp.Net.Cross
public import Decomp.Finish.Window

@[expose] public section

/-!
# From the three matchings to `Window`

`Network.exists_window`: for every family of reference factors which follow the three designated matchings in the window `j`, the hypothesis `Window` of
the termination theorem holds, with the commands of all the copies of the commutator placed in this window.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset Decomp.Place Decomp.Commutator Relation Equiv Equiv.Perm

noncomputable section

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {L : Layout T} {sd : ℕ → σ} {pt : V → σ} {ν : (Vertex → V) → ℝ}
  {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)} {G : SimpleGraph V} {l : Fin T} {mt : Fin 3 → V → V}

/-- **The window of the colour `co 1`**, with the auxiliary colours `co 0, co 2`. The factors `σ₀` are arbitrary outside of the window; inside, the three colours
use the designated matchings, and the other colours go to the next stage and keep their digits. -/
theorem Network.exists_window (N : Network G cell copies l mt) (H : Placed (L.plan sd) pt ν cell copies) (hν : ∀ φ, ν φ ≠ 0 → Function.Injective φ)
    {C : Type*} {Λ : LevelData V L.K T} {g : C → ℕ} {σ₀ : C → Perm V} (hst : ∀ v, Λ.stage v = (cell v).1) (hwd : ∀ v, Λ.word v = (cell v).2.1)
    (hl : ∀ i, i ≤ l) (j : Fin L.r) {co : Fin 3 → C} (hco : Function.Injective co) (hmark : L.wa j ∈ Λ.marks) (hpos : ∀ i, Λ.pos i < L.wa j)
    (hg : ∀ c, T ≤ g (co c) + 1) (hdes : ∀ v, InW cell j v → ∀ c, σ₀ (co c) v = mt c v)
    (hoth : ∀ d, (∀ c, d ≠ co c) → ∀ v, InW cell j v → sg' cell (σ₀ d v) = sg' cell v + 1 ∧ ∀ i, LevelData.Kept (g d) i → (cell (σ₀ d v)).2.1 i = (cell v).2.1 i)
    (hinj : ∀ v, InW cell j v → Function.Injective fun d => σ₀ d v) : ∃ w : Window Λ g σ₀ l (co 1), w.a = L.wa j ∧ w.b = L.wa j + 1883 ∧
      w.Cmd = Cm copies j := by
  classical
  have hreg : Λ.region (L.wa j) (L.wa j + 1883) = {v | InW cell j v} := by
    ext v; simp only [LevelData.region, hst]; rfl
  set S : Fin 3 → Perm V := fun c => σ₀ (co c) with hSdef
  have hS : ∀ v, InW cell j v → ∀ c, S c v = mt c v := hdes
  let win : (Cm copies j → Bool) → C → Perm V := fun ε d => if h : ∃ c, co c = d then σ₀ d * mvP H hν ε h.choose else σ₀ d
  have win1 : ∀ ε c, win ε (co c) = S c * mvP H hν ε c := fun ε c => by
    have h : ∃ c', co c' = co c := ⟨c, rfl⟩
    simp only [win, dif_pos h, hco h.choose_spec]; rfl
  have win2 : ∀ ε d, (∀ c, d ≠ co c) → win ε d = σ₀ d := fun ε d h => dif_neg fun ⟨c, hc⟩ => h c hc.symm
  have dich : ∀ d, (∃ c, d = co c) ∨ ∀ c, d ≠ co c := fun d => by
    by_cases h : ∃ c, d = co c
    · exact .inl h
    · exact .inr fun c hc => h ⟨c, hc⟩
  have kept : ∀ c i, LevelData.Kept (g (co c)) i → i = l := fun c i h => by
    rcases h with h | h
    · refine le_antisymm (hl i) (Fin.le_def.2 ?_)
      have := hg c; have := l.2; omega
    · exact le_antisymm (hl i) (h l)
  have ent : ∀ v : V, sg' cell v = L.wa j → v ∈ Λ.entrance (L.wa j) := fun v hv => (hst v).trans hv
  have bL : ∀ i : Cm copies j, sg' cell (lE S i) = L.wa j := fun i => by
    have h6 := i.1.1.1.2.1.2
    exact back H N hS 1 (o := st0 i.1) (by unfold st0; omega) (sg_cp H i.1 1 (Nat.zero_le _) 0)
  have bR : ∀ i : Cm copies j, sg' cell (rE S i) = L.wa j := fun i => by
    have h6 := i.1.1.1.2.1.2
    exact back H N hS 1 (o := st0 i.1) (by unfold st0; omega) (sg_cp H i.1 1 (Nat.zero_le _) i.2.succ)
  have adv : ∀ ε d, Adv cell j (win ε d) := fun ε d => by
    rcases dich d with ⟨c, rfl⟩ | h
    · rw [win1]; exact adv_new H hν ε N hS c
    · rw [win2 ε d h]; exact fun v hv => (hoth d h v hv).1
  have adv0 : ∀ d, Adv cell j (σ₀ d) := fun d => by
    rcases dich d with ⟨c, rfl⟩ | h
    · exact adv_S N hS c
    · exact fun v hv => (hoth d h v hv).1
  refine ⟨{ a := L.wa j, b := L.wa j + 1883, a_lt := by omega, b_lt := by have := L.wa_end j; omega, a_mem := hmark, pos_lt := hpos
            Cmd := Cm copies j, cmds := cmds copies j 6, nodup := cmds_nodup 6
            left := fun i => ⟨lE S i, ent _ (bL i)⟩, right := fun i => ⟨rE S i, ent _ (bR i)⟩
            win := win
            off := fun ε d x hx => ?_
            stage_ref := fun d x hx => ?_
            stage_win := fun ε d x hx => ?_
            word_win := fun ε d x hx i hi => ?_
            arcs := fun ε x hx y => ?_
            inj := fun ε x hx => ?_
            cross_main := fun ε e => ?_
            cross_other := fun ε d hd e => ?_
            connected := fun e e' h => ?_ }, rfl, rfl, rfl⟩
  · rw [hreg] at hx
    rcases dich d with ⟨c, rfl⟩ | h
    · rw [win1, Perm.mul_apply, mvP_out H hν ε hx]
    · rw [win2 ε d h]
  · rw [hreg] at hx
    rw [hst, hst]; exact adv0 d x hx
  · rw [hreg] at hx
    rw [hst, hst]; exact adv ε d x hx
  · rw [hreg] at hx
    rw [hwd, hwd]
    rcases dich d with ⟨c, rfl⟩ | h
    · obtain ⟨c', hc'⟩ := new_arc H hν ε N hS hx c
      rw [kept c i hi, win1, Perm.mul_apply, hc']
      exact N.digit j x hx c'
    · rw [win2 ε d h]; exact (hoth d h x hx).2 i hi
  · rw [hreg] at hx
    constructor
    · rintro ⟨d, rfl⟩
      rcases dich d with ⟨c, rfl⟩ | h
      · obtain ⟨c', hc'⟩ := new_arc H hν ε N hS hx c
        exact ⟨co c', by rw [win1, Perm.mul_apply, hc']; exact hdes x hx c'⟩
      · exact ⟨d, by rw [win2 ε d h]⟩
    · rintro ⟨d, rfl⟩
      rcases dich d with ⟨c, rfl⟩ | h
      · obtain ⟨c', hc'⟩ := old_arc H hν ε N hS hx c
        exact ⟨co c', by rw [win1, Perm.mul_apply, hc']; exact (hdes x hx c).symm⟩
      · exact ⟨d, by rw [win2 ε d h]⟩
  · rw [hreg] at hx
    intro d d' h
    simp only at h
    have mixed : ∀ c d', (∀ c', d' ≠ co c') → win ε (co c) x ≠ win ε d' x := fun c d' h' e => by
      obtain ⟨c', hc'⟩ := new_arc H hν ε N hS hx c
      rw [win1, Perm.mul_apply, hc', win2 ε d' h', ← hdes x hx c'] at e
      exact h' c' (hinj x hx e).symm
    rcases dich d with ⟨c, rfl⟩ | h1 <;> rcases dich d' with ⟨c', rfl⟩ | h2
    · rw [win1, win1] at h
      exact congrArg co (new_inj H hν ε N hS hx h)
    · exact absurd h (mixed c d' h2)
    · exact absurd h.symm (mixed c' d h1)
    · rw [win2 ε d h1, win2 ε d' h2] at h
      exact hinj x hx h
  · have he : sg' cell (e : V) = L.wa j := (hst _).symm.trans e.2
    have h1 := (adv ε (co 1)).pow 1883 e he.ge (by omega)
    set e' := optSwaps (fun i => (⟨lE S i, ent _ (bL i)⟩ : Λ.entrance (L.wa j))) (fun i => ⟨rE S i, ent _ (bR i)⟩) ε (cmds copies j 6) e with he'
    have he2 : sg' cell (e' : V) = L.wa j := (hst _).symm.trans e'.2
    have h2 := (adv0 (co 1)).pow 1883 e' he2.ge (by omega)
    have h3 : (e' : V) = optSwaps (lE S) (rE S) ε (cmds copies j 6) e := (optSwaps_inj (φ := (Subtype.val : Λ.entrance (L.wa j) → V)) Subtype.val_injective _ _ ε _ e).symm
    have h4 : ((win ε (co 1)) ^ 1883) (e : V) = (σ₀ (co 1) ^ 1883) (e' : V) := by rw [win1, h3]; exact cross_main H hν ε N hS he
    have h5 := (hst _).trans (h1.1.trans (congrArg (· + 1883) he))
    have h6 := h2.2
    rw [← h4] at h6
    rw [hreg]
    generalize ((win ε (co 1)) ^ 1883) (e : V) = y at h1 h5 h6 ⊢
    refine ⟨y, h5, h1.2, ?_⟩
    convert h6
  · have he : sg' cell (e : V) = L.wa j := (hst _).symm.trans e.2
    have h1 := (adv ε d).pow 1883 e he.ge (by omega)
    have h2 := (adv0 d).pow 1883 e he.ge (by omega)
    have h4 : ((win ε d) ^ 1883) (e : V) = (σ₀ d ^ 1883) (e : V) := by
      rcases dich d with ⟨c, rfl⟩ | h
      · rw [win1]; exact cross_aux H hν ε N hS (fun hc => hd (by rw [hc])) he
      · rw [win2 ε d h]
    have h5 := (hst _).trans (h1.1.trans (congrArg (· + 1883) he))
    have h6 := h2.2
    rw [← h4] at h6
    rw [hreg]
    generalize ((win ε d) ^ 1883) (e : V) = y at h1 h5 h6 ⊢
    exact ⟨y, h5, h1.2, h6⟩
  · have key : ∀ x y : Ent cell j, EqvGen (Cmds cell copies (mt 1) j) x y →
        EqvGen (fun x y : Λ.entrance (L.wa j) => ∃ i ∈ cmds copies j 6, x = ⟨lE S i, ent _ (bL i)⟩ ∧ y = ⟨rE S i, ent _ (bR i)⟩) ⟨x, ent _ x.2⟩ ⟨y, ent _ y.2⟩ := by
      intro x y h
      induction h with
      | rel x y h =>
        obtain ⟨f, z, φ, s, h0, h1, h2⟩ := h
        let i : Cm copies j := (⟨((j, f, z), φ), rfl, h0⟩, s)
        have it : ∀ (u : Ent cell j) (k : ℕ), k ≤ 1883 → (mt 1)^[k] u = (S 1 ^ k) (u : V) := by
          intro u k
          induction k with
          | zero => exact fun _ => rfl
          | succ k ih =>
            intro hk
            have h3 := ((adv_S N hS 1).pow k u u.2.ge (by have := u.2; omega)).1
            rw [Function.iterate_succ_apply', ih (by omega), pow_succ', Perm.mul_apply, hS _ ⟨by have := u.2; omega, by have := u.2; omega⟩]
        have f6 := f.2
        rw [it x _ (by omega)] at h1
        rw [it y _ (by omega)] at h2
        refine .rel _ _ ⟨i, (mem_cmds 6 i).2 f.2, Subtype.ext ?_, Subtype.ext ?_⟩
        · exact (Equiv.symm_apply_eq _).2 h1.symm |>.symm
        · exact (Equiv.symm_apply_eq _).2 h2.symm |>.symm
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    have h' : (cell e).2.1 l = (cell e').2.1 l := by rwa [hwd, hwd] at h
    exact key ⟨e, (hst _).symm.trans e.2⟩ ⟨e', (hst _).symm.trans e'.2⟩ (N.connected j _ _ h')

end

end Decomp.Net
