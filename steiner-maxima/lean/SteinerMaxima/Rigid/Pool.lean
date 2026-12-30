module

public import SteinerMaxima.Rigid.Columns
public import SteinerMaxima.Rigid.Gram

@[expose] public section

/-! Maximal selection among the quotients of the initial columns. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ K M : ℝ} {E : System n} {S T : Finset (Column n)}
  {f g w : Column n}

def pool (S : Finset (Column n)) : Finset (Column n) :=
  (S ×ˢ S).image fun t => t.1 * dual t.2

theorem mem_pool : w ∈ pool S ↔ ∃ f ∈ S, ∃ g ∈ S, f * dual g = w := by
  simp [pool,Prod.exists,and_assoc]

def Sep (T : Finset (Column n)) : Prop :=
  ∀ f ∈ T, ∀ g ∈ T, f ≠ g → Away f g

def nets (S : Finset (Column n)) : Finset (Finset (Column n)) :=
  (pool S).powerset.filter Sep

theorem mem_nets : T ∈ nets S ↔ T ⊆ pool S ∧ Sep T := by simp [nets]

structure Net (S T : Finset (Column n)) : Prop where
  subset : T ⊆ pool S
  sep : Sep T
  max : ∀ U ∈ nets S, U.card ≤ T.card

theorem net_exists (S : Finset (Column n)) : ∃ T, Net S T := by
  have he : (nets S).Nonempty :=
    ⟨∅,mem_nets.mpr ⟨empty_subset _,by simp [Sep]⟩⟩
  obtain ⟨T,hT,hm⟩ := exists_max_image (nets S) Finset.card he
  exact ⟨T,(mem_nets.mp hT).1,(mem_nets.mp hT).2,hm⟩

theorem Net.hit (ht : Net S T) (hw : w ∈ pool S) :
    w ∈ T ∨ ∃ f ∈ T, ¬ Away f w := by
  by_contra! hh
  have hu : insert w T ∈ nets S := by
    refine mem_nets.mpr ⟨insert_subset hw ht.subset,?_⟩
    intro f hf g hg hne
    rcases mem_insert.mp hf with rfl|hf' <;> rcases mem_insert.mp hg with rfl|hg'
    · exact (hne rfl).elim
    · exact (hh.2 g hg').symm
    · exact hh.2 f hf'
    · exact ht.sep _ hf' _ hg' hne
  have hc := ht.max _ hu
  rw [card_insert_of_notMem hh.1] at hc
  omega

theorem pool_sound (h : Scale d n δ) (he : IsDesign d E) (hs : Phases d E δ S)
    (hw : w ∈ pool S) : Sound d E (4*δ) w := by
  obtain ⟨f,hf,g,hg,rfl⟩ := mem_pool.mp hw
  exact ((original_sound h hs hf).mul h he (original_sound h hs hg).dual).mono (by linarith)

theorem Net.many (ht : Net S T) (split : Dichotomy) (h : Scale d n δ)
    (he : IsDesign d E) (hs : Phases d E δ S) : 99*(n:ℝ) ≤ 100*(T.card:ℝ) := by
  have hm := original_many h hs
  have hs' : S.Nonempty := card_pos.mp (by
    exact_mod_cast (show 0 < (S.card:ℝ) by linarith only [hm,h.npos]))
  obtain ⟨b,hb⟩ := hs'
  let F : Column n → Column n := fun f => f * dual b
  have hunit : UnitCol b := hs.unit _ hb
  have hinj : Function.Injective F := by
    intro f g hfg
    have hh := congrArg (· * b) hfg
    simpa only [F,mul_assoc,mul_comm (dual b) b,hunit.cancel,mul_one] using hh
  have hU : S.image F ∈ nets S := by
    refine mem_nets.mpr ⟨?_,?_⟩
    · intro w hw
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hw
      exact mem_pool.mpr ⟨f,hf,b,hb,rfl⟩
    · intro u hu v hv hne
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
      exact (original_sep split h he hs hf hg (fun heq => hne (congrArg F heq))).mul_right
        hunit.dual
  have hc := ht.max _ hU
  rw [card_image_of_injective _ hinj] at hc
  exact hm.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num))

theorem Net.cover (ht : Net S T) (split : Dichotomy) (h : Scale d n δ)
    (he : IsDesign d E) (hs : Phases d E δ S) (hw : w ∈ pool S) :
    ∃ f ∈ T, Near δ f w := by
  rcases ht.hit hw with hw'|⟨f,hf,hne⟩
  · exact ⟨w,hw',1,norm_one,by simp; linarith only [h.pos]⟩
  exact ⟨f,hf,(split_sound split h he (pool_sound h he hs (ht.subset hf))
    (pool_sound h he hs hw) (by linarith only [h.pos])).resolve_left hne⟩

end

end SteinerMaxima.Rigid
