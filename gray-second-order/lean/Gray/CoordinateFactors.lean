module

public import Gray.CubeDegree
public import RS.Exposures
public import RS.Sampling

/-!
# Splitting the cube along its free directions
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V proj IsIndex adj_iff_flip flip_apply_self)
open RuskeySavage.Win (val)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

open RuskeySavage.WP4 (emb res emb_res res_emb proj_emb adj_emb)
open RuskeySavage.WP9 (proj_idx proj_flip_mem)

variable {d : ℕ} {D : Finset (Fin d)} {G : SimpleGraph (V d)} {u v : V d}

abbrev Place (D : Finset (Fin d)) := {v : V d // IsIndex D v}

def coordinates (D : Finset (Fin d)) : Place D × V D.card ≃ V d where
  toFun p := emb D p.1.val p.2
  invFun v := (⟨proj D v,proj_idx _ _⟩, res D v)
  left_inv p := Prod.ext (Subtype.ext (proj_emb p.1.property _)) (res_emb _ _ _)
  right_inv v := emb_res (D := D) (v := v) rfl

lemma size_le (D : Finset (Fin d)) : D.card ≤ d :=
  (card_le_univ D).trans_eq (Fintype.card_fin _)

lemma places (D : Finset (Fin d)) : Fintype.card (Place D) = (2^ (d-D.card) : ℕ) := by
  have hh := Fintype.card_congr (coordinates D)
  rw [Fintype.card_prod] at hh
  have hc (n : ℕ) : Fintype.card (V n) = 2^n := by simp [V]
  rw [hc,hc] at hh
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ D.card by positivity)
  rw [hh,← pow_add,Nat.sub_add_cancel (size_le D)]

lemma cubeOn_adj_iff : (cubeOn D).Adj u v ↔ proj D u = proj D v ∧ (Q d).Adj u v := by
  constructor
  · intro h
    refine ⟨?_,cubeOn_sub D h⟩
    obtain ⟨i,hi,rfl⟩ := h
    exact (proj_flip_mem hi _).symm
  · rintro ⟨he,h⟩
    obtain ⟨i,rfl⟩ := adj_iff_flip.mp h
    refine ⟨i,?_,rfl⟩
    by_contra hn
    have := congrFun he i
    simp [proj,hn,flip_apply_self] at this

lemma coordinates_adj (D : Finset (Fin d)) (a b : Place D × V D.card) :
    (indexed (fun _ : Place D => Q D.card)).Adj a b ↔
      (cubeOn D).Adj (coordinates D a) (coordinates D b) := by
  rw [cubeOn_adj_iff]
  change (a.1 = b.1 ∧ _) ↔ proj D (emb D a.1.val a.2) = proj D (emb D b.1.val b.2) ∧ _
  rw [proj_emb a.1.property,proj_emb b.1.property,Subtype.val_inj]
  refine and_congr_right fun h => ?_
  change (Q D.card).Adj a.2 b.2 ↔ (Q d).Adj (emb D a.1.val a.2) (emb D b.1.val b.2)
  rw [h,adj_emb]

theorem mass_cubeOn (D : Finset (Fin d)) (w : ℕ → ℝ) :
    mass (cubeOn D) (fun _ => w) = mass (Q D.card) (fun _ => w) ^ (2 ^ (d-D.card) : ℕ) := by
  rw [← mass_relabel (coordinates D) (coordinates_adj D), mass_indexed]
  simp [places]

lemma dir_le (hg : G ≤ Q d) (v : V d) : val G v ≤ d :=
  (dirs_card hg v) ▸ size_le (dirs G v)

lemma val_cubeOn (D : Finset (Fin d)) (u : V d) : val (cubeOn D) u = D.card :=
  (dirs_card (cubeOn_sub D) u).symm.trans (congrArg card (dirs_cubeOn D u))

lemma choose_dirs {k : ℕ} (hk : k ≤ d) : ∃ D : Finset (Fin d), D.card = k := by
  obtain ⟨D,_,he⟩ := exists_subset_card_eq (show k ≤ (univ : Finset (Fin d)).card by simpa)
  exact ⟨D,he⟩

lemma pm_pos {k : ℕ} (hk : 0 < k) : 0 < PM (Q k) := by
  let i : Fin k := ⟨0,hk⟩
  let H := cubeOn {i}
  apply card_pos.mpr
  refine ⟨H.edgeFinset,mem_perfect.mpr ?_⟩
  have he (v : V k) : RuskeySavage.deg H.edgeFinset v = 1 := by
    rw [← val_deg]
    exact (val_cubeOn {i} v).trans (card_singleton i)
  exact ⟨⟨fun _ h => edgeSet_mono (cubeOn_sub {i}) (mem_edgeFinset.mp h),
    fun v => (he v).le⟩,he⟩

def profile (G : SimpleGraph (V d)) (w : V d → ℕ → ℝ) :=
  ∏ v, mass (Q (val G v)) (fun _ => w v) ^ ((2:ℝ)^(val G v))⁻¹

variable {w : V d → ℕ → ℝ}

lemma profile_nonneg (hw : ∀ v n, 0 ≤ w v n) : 0 ≤ profile G w :=
  prod_nonneg fun v _ => Real.rpow_nonneg (mass_nonneg (fun _ => hw v)) _

lemma ratio_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : k ≤ d) :
    (x ^ ((2:ℝ)^k)⁻¹) ^ (2^d : ℕ) = x ^ (2^(d-k) : ℕ) := by
  rw [← Real.rpow_mul_natCast hx,← Real.rpow_natCast x]
  congr 1
  push_cast
  rw [show (2 : ℝ)^d = 2^k * 2^(d-k) by rw [← pow_add,Nat.add_sub_of_le hk]]
  field_simp

lemma profile_pow (hg : G ≤ Q d) (hw : ∀ v n, 0 ≤ w v n) :
    profile G w ^ (2^d : ℕ) = ∏ v, mass (cubeOn (dirs G v)) (fun _ => w v) := by
  rw [profile, ← prod_pow]
  apply prod_congr rfl
  intro v _
  rw [ratio_pow (mass_nonneg (fun _ => hw v)) (dir_le hg v),mass_cubeOn,dirs_card hg]

theorem mass_bound (hg : G ≤ Q d) (hw : ∀ v n, 0 ≤ w v n) : mass G w ≤ profile G w := by
  apply (pow_le_pow_iff_left₀ (mass_nonneg hw) (profile_nonneg hw)
    (show (2^d : ℕ) ≠ 0 by positivity)).mp
  rw [profile_pow hg hw]
  exact power_cube hg hw

lemma profile_regular {k : ℕ} (hg : G ≤ Q d) (hr : ∀ v, val G v = k)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    profile G (fun _ => a) = mass (Q k) (fun _ => a) ^ (2^(d-k) : ℕ) := by
  have hk := (hr (fun _ => false)) ▸ dir_le hg (fun _ => false)
  trans ∏ _ : V d, mass (Q k) (fun _ => a) ^ ((2:ℝ)^k)⁻¹
  · exact prod_congr rfl fun v _ => by rw [hr v]
  rw [prod_const,card_univ,show Fintype.card (V d) = 2^d by simp [V]]
  exact ratio_pow (mass_nonneg (fun _ => ha)) hk

theorem prescribed_bound (hg : G ≤ Q d) (b : V d → ℕ) :
    ((factors G b).card : ℝ) ≤
      ∏ v, ((factors (Q (val G v)) (fun _ => b v)).card : ℝ) ^ ((2:ℝ)^(val G v))⁻¹ := by
  rw [← mass_factors]
  refine (mass_bound hg (fun v => fix_nonneg (b v))).trans_eq ?_
  exact prod_congr rfl fun v _ => by rw [← mass_factors]

theorem pm_bound (hg : G ≤ Q d) :
    (PM G : ℝ) ≤ ∏ v, (PM (Q (val G v)) : ℝ) ^ ((2:ℝ)^(val G v))⁻¹ := by
  rw [← mass_perfect]
  refine (mass_bound hg (fun _ => fix_nonneg 1)).trans_eq ?_
  exact prod_congr rfl fun v _ => by rw [mass_perfect]

theorem partition_bound (hg : G ≤ Q d) {z : ℝ} (hz : 0 ≤ z) :
    partition G z ≤ ∏ v, partition (Q (val G v)) z ^ ((2:ℝ)^(val G v))⁻¹ := by
  rw [← mass_partition _ hz]
  refine (mass_bound hg (fun _ => activity_nonneg z)).trans_eq ?_
  exact prod_congr rfl fun v _ => by rw [mass_partition _ hz]

theorem pm_regular {k : ℕ} (hg : G ≤ Q d) (hr : ∀ v, val G v = k) :
    PM G ≤ PM (Q k) ^ (2^(d-k) : ℕ) := by
  have hh := (mass_bound hg (fun _ => fix_nonneg 1)).trans_eq
    (profile_regular hg hr (fix_nonneg 1))
  rw [mass_perfect,mass_perfect] at hh
  exact_mod_cast hh

lemma pm_cubeOn (D : Finset (Fin d)) :
    PM (cubeOn D) = PM (Q D.card) ^ (2^(d-D.card) : ℕ) := by
  have hh := mass_cubeOn D (fixDegree 1)
  rw [mass_perfect,mass_perfect] at hh
  exact_mod_cast hh

theorem pm_max {k : ℕ} (hk : k ≤ d) :
    IsGreatest {m : ℕ | ∃ G : SimpleGraph (V d), G ≤ Q d ∧ (∀ v, val G v = k) ∧ PM G = m}
      (PM (Q k) ^ (2^(d-k) : ℕ)) := by
  constructor
  · obtain ⟨D,rfl⟩ := choose_dirs hk
    exact ⟨cubeOn D,cubeOn_sub D,val_cubeOn D,pm_cubeOn D⟩
  · rintro _ ⟨G,hg,hr,rfl⟩
    exact pm_regular hg hr

end Gray3.DegreeModel
