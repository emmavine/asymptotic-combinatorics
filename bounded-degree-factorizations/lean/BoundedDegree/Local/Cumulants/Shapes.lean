module

public import BoundedDegree.Local.Cumulants.ExpFormula
public import BoundedDegree.Local.CentralPlan

@[expose] public section

/-!
# Items, moments, and the expansion of `Ŵ(t; Λ_x)`

`iteratedDeriv_What`: the `n`-th derivative at `t = 0` of `Ŵ` is `Ecoef` for the link items.
-/

namespace BoundedDegree.Local

open Finset Complex MeasureTheory BoundedDegree.Cum
open scoped Real Classical

noncomputable section

/-- A link (adjacency if `true`, constant otherwise) or a mark. -/
abbrev Item (V : Type*) := (Bool × V × V) ⊕ V

variable {V W : Type*}

/-- The vertices touched by an item, with multiplicity. -/
def vtx : Item V → Multiset V
  | .inl (_, u, w) => {u, w}
  | .inr u => {u}

/-- The unordered pair of an adjacency link. -/
def apair : Item V → Multiset (Sym2 V)
  | .inl (true, u, w) => {s(u, w)}
  | _ => 0

def degs (S : Multiset (Item V)) : Multiset V := S.bind vtx

/-- Adjacency links are not loops and are pairwise distinct. -/
def Valid (S : Multiset (Item V)) : Prop := (S.bind apair).Nodup ∧ ∀ e ∈ S.bind apair, ¬e.IsDiag

open scoped Classical in
/-- The moment of a multiset of items, for one-vertex moments `m`. -/
def momS [Fintype V] (m : ℕ → ℂ) (S : Multiset (Item V)) : ℂ :=
  if Valid S then ∏ u, m ((degs S).count u) else 0

lemma momS_zero [Fintype V] {m : ℕ → ℂ} (h : m 0 = 1) : momS m (0 : Multiset (Item V)) = 1 := by
  simp [momS, Valid, degs, h]

def imap (f : V → W) : Item V → Item W :=
  Sum.map (Prod.map id (Prod.map f f)) f

lemma vtx_imap (f : V → W) (a : Item V) : vtx (imap f a) = (vtx a).map f := by
  rcases a with ⟨b, u, w⟩ | u <;> simp [imap, vtx]

lemma apair_imap (f : V → W) (a : Item V) : apair (imap f a) = (apair a).map (Sym2.map f) := by
  rcases a with ⟨b, u, w⟩ | u
  · cases b <;> simp [imap, apair]
  · simp [imap, apair]

/-- Relabelling the vertices by an injection does not change the moment. -/
lemma momS_imap [Fintype V] [Fintype W] {m : ℕ → ℂ} (h0 : m 0 = 1) (f : V ↪ W)
    (S : Multiset (Item V)) : momS m (S.map (imap f)) = momS m S := by
  have h1 : (S.map (imap f)).bind apair = (S.bind apair).map (Sym2.map f) := by
    rw [Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun a _ => apair_imap f a
  have h2 : degs (S.map (imap f)) = (degs S).map f := by
    rw [degs, degs, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun a _ => vtx_imap f a
  have hV : Valid (S.map (imap f)) ↔ Valid S := by
    unfold Valid
    rw [h1, Multiset.nodup_map_iff_of_injective (Sym2.map.injective f.injective)]
    refine and_congr Iff.rfl ?_
    simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun e _ => by rw [Sym2.isDiag_map f.injective]
  unfold momS
  rw [if_congr hV rfl rfl]
  split_ifs
  · rw [h2]
    symm
    refine Fintype.prod_of_injective f f.injective _ _ (fun w hw => ?_) fun u => ?_
    · rw [Multiset.count_eq_zero.2 fun h => ?_, h0]
      obtain ⟨u, _, rfl⟩ := Multiset.mem_map.1 h
      exact hw ⟨u, rfl⟩
    · rw [Multiset.count_map_eq_count' _ _ f.injective]
  · rfl

/-! ## One-vertex moments under the tilted local measure -/

/-- `Λ[ξ^q e^{xξ}]`. -/
def momx (j a q : ℕ) (x : ℂ) : ℂ :=
  ∫ φ, dens (a / j) j a φ * exp (x * xi (a / j) j (circ φ)) * xi (a / j) j (circ φ) ^ q ∂arc

lemma momx_zero (j a : ℕ) (x : ℂ) : momx j a 0 x = psi j a x := by
  simp [momx, psi]

/-- The moments of `Λ_x`. -/
def mu (j a : ℕ) (x : ℂ) (q : ℕ) : ℂ := momx j a q x / psi j a x

lemma mu_zero {j a : ℕ} {x : ℂ} (h : psi j a x ≠ 0) : mu j a x 0 = 1 := by
  rw [mu, momx_zero, div_self h]

/-! ## The product expansion -/

variable [Fintype V] [DecidableEq V]

/-- Sequences of darts over distinct edges count `k!` times the sets of `k` edges. -/
lemma sum_darts (G : SimpleGraph V) (c : Sym2 V → ℂ) (k : ℕ) (h : Finset (Sym2 V) → ℂ) :
    ∑ g : Fin k → V × V,
        (if Function.Injective (fun i => s((g i).1, (g i).2)) then
          (∏ i, if G.Adj (g i).1 (g i).2 then c s((g i).1, (g i).2) / 2 else 0)
            * h (univ.image fun i => s((g i).1, (g i).2))
        else 0)
      = (k.factorial : ℂ) * ∑ T ∈ G.edgeFinset.powersetCard k, (∏ e ∈ T, c e) * h T := by
  induction k generalizing h with
  | zero =>
    simp [Function.injective_of_subsingleton]
  | succ k ih =>
    set a : V × V → ℂ := fun p => if G.Adj p.1 p.2 then c s(p.1, p.2) / 2 else 0 with ha
    have hdart : ∀ T : Finset (Sym2 V), (∑ p : V × V, if s(p.1, p.2) ∈ T then 0
          else a p * h (insert s(p.1, p.2) T))
        = ∑ e ∈ G.edgeFinset \ T, c e * h (insert e T) := by
      intro T
      have h1 : ∀ p : V × V, (if s(p.1, p.2) ∈ T then 0 else a p * h (insert s(p.1, p.2) T))
          = ∑ e ∈ G.edgeFinset \ T, if s(p.1, p.2) = e then c e / 2 * h (insert e T) else 0 := by
        intro p
        rw [sum_ite_eq]
        simp only [ha, mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        by_cases hT : s(p.1, p.2) ∈ T <;> by_cases hA : G.Adj p.1 p.2 <;> simp [hT, hA]
      rw [sum_congr rfl fun p _ => h1 p, sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [sum_ite, sum_const_zero, add_zero, sum_const]
      have hcard : (univ.filter fun p : V × V => s(p.1, p.2) = e).card = 2 := by
        induction e using Sym2.ind with
        | _ u w =>
          have huw : u ≠ w := by
            have := (mem_sdiff.1 he).1
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
            exact this.ne
          have : (univ.filter fun p : V × V => s(p.1, p.2) = s(u, w)) = {(u, w), (w, u)} := by
            ext ⟨x, y⟩
            simp [Sym2.eq_iff]
          rw [this, card_pair]
          simp [huw]
      rw [hcard, nsmul_eq_mul]
      push_cast; ring
    have hstep : ∀ g : Fin k → V × V,
        (∑ p : V × V,
          if Function.Injective (fun i => s(((Fin.snoc g p : Fin (k+1) → V × V) i).1,
              ((Fin.snoc g p : Fin (k+1) → V × V) i).2)) then
            (∏ i, a ((Fin.snoc g p : Fin (k+1) → V × V) i))
              * h (univ.image fun i => s(((Fin.snoc g p : Fin (k+1) → V × V) i).1,
                  ((Fin.snoc g p : Fin (k+1) → V × V) i).2))
          else 0)
        = if Function.Injective (fun i => s((g i).1, (g i).2)) then
            (∏ i, a (g i)) * (fun T => ∑ e ∈ G.edgeFinset \ T, c e * h (insert e T))
              (univ.image fun i => s((g i).1, (g i).2))
          else 0 := by
      intro g
      have e1 : ∀ p : V × V, (fun i => s(((Fin.snoc g p : Fin (k+1) → V × V) i).1,
            ((Fin.snoc g p : Fin (k+1) → V × V) i).2))
          = Fin.snoc (fun i => s((g i).1, (g i).2)) s(p.1, p.2) := by
        intro p
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      have e2 : ∀ p : V × V, (Function.Injective
            (Fin.snoc (α := fun _ => Sym2 V) (fun i => s((g i).1, (g i).2)) s(p.1, p.2)))
          ↔ Function.Injective (fun i => s((g i).1, (g i).2))
              ∧ s(p.1, p.2) ∉ univ.image fun i => s((g i).1, (g i).2) := by
        intro p
        rw [Fin.snoc_injective_iff]
        simp [Set.mem_range, eq_comm]
      have e3 : ∀ p : V × V, univ.image (Fin.snoc (α := fun _ => Sym2 V)
            (fun i => s((g i).1, (g i).2)) s(p.1, p.2))
          = insert s(p.1, p.2) (univ.image fun i => s((g i).1, (g i).2)) := by
        intro p
        ext e
        simp only [mem_image, mem_univ, true_and, mem_insert]
        rw [Fin.exists_fin_succ']
        simp [eq_comm, or_comm]
      have e4 : ∀ p : V × V, (∏ i, a ((Fin.snoc g p : Fin (k+1) → V × V) i))
          = (∏ i, a (g i)) * a p := by
        intro p
        rw [Fin.prod_univ_castSucc]
        simp
      simp only [e1, e2, e3, e4]
      by_cases hg : Function.Injective (fun i => s((g i).1, (g i).2))
      · rw [if_pos hg, ← hdart, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        simp only [hg, true_and]
        by_cases hm : s(p.1, p.2) ∈ univ.image fun i => s((g i).1, (g i).2)
        · rw [if_neg (not_not_intro hm), if_pos hm, mul_zero]
        · rw [if_pos hm, if_neg hm, mul_assoc]
      · rw [if_neg hg]
        exact sum_eq_zero fun p _ => if_neg fun h => hg h.1
    have hsplit : ∀ F : (Fin (k + 1) → V × V) → ℂ,
        ∑ g, F g = ∑ g : Fin k → V × V, ∑ p, F (Fin.snoc g p) := by
      intro F
      rw [← (Fin.snocEquiv fun _ => V × V).sum_comp, Fintype.sum_prod_type, sum_comm]
      rfl
    rw [hsplit, sum_congr rfl fun g _ => hstep g]
    refine (ih fun T => ∑ e ∈ G.edgeFinset \ T, c e * h (insert e T)).trans ?_
    have hcount : ∑ T ∈ G.edgeFinset.powersetCard k,
          (∏ e ∈ T, c e) * ∑ e ∈ G.edgeFinset \ T, c e * h (insert e T)
        = (k + 1 : ℂ) * ∑ U ∈ G.edgeFinset.powersetCard (k + 1), (∏ e ∈ U, c e) * h U := by
      have hr : (k + 1 : ℂ) * ∑ U ∈ G.edgeFinset.powersetCard (k + 1), (∏ e ∈ U, c e) * h U
          = ∑ U ∈ G.edgeFinset.powersetCard (k + 1), ∑ _e ∈ U, (∏ e ∈ U, c e) * h U := by
        rw [mul_sum]
        refine sum_congr rfl fun U hU => ?_
        rw [sum_const, (mem_powersetCard.1 hU).2, nsmul_eq_mul]
        push_cast; ring
      rw [hr]
      simp only [mul_sum]
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun y _ => ⟨y.1.erase y.2, y.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨T, e⟩ hx
        rw [mem_sigma, mem_powersetCard, mem_sdiff] at hx
        rw [mem_sigma, mem_powersetCard]
        exact ⟨⟨insert_subset hx.2.1 hx.1.1, by rw [card_insert_of_notMem hx.2.2, hx.1.2]⟩,
          mem_insert_self _ _⟩
      · rintro ⟨U, e⟩ hy
        rw [mem_sigma, mem_powersetCard] at hy
        rw [mem_sigma, mem_powersetCard, mem_sdiff]
        refine ⟨⟨(erase_subset _ _).trans hy.1.1, ?_⟩, hy.1.1 hy.2, notMem_erase _ _⟩
        rw [card_erase_of_mem hy.2, hy.1.2, Nat.add_sub_cancel]
      · rintro ⟨T, e⟩ hx
        rw [mem_sigma, mem_sdiff] at hx
        simp [erase_insert hx.2.2]
      · rintro ⟨U, e⟩ hy
        rw [mem_sigma] at hy
        simp [insert_erase hy.2]
      · rintro ⟨T, e⟩ hx
        rw [mem_sigma, mem_sdiff] at hx
        simp only
        rw [prod_insert hx.2.2]
        ring
    rw [hcount, Nat.factorial_succ]
    push_cast; ring

end

end BoundedDegree.Local
