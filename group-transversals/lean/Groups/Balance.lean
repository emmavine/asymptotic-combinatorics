module

public import Groups.Basic

/-!
# The condition on the products is necessary

Multiply the labels of the names covered by one class: rows times columns equals symbols.
-/

@[expose] public section

namespace Groups

open Finset

theorem prod_class {α ι R : Type} [Fintype α] [CommMonoid R] (L : α → α → α) (E : Finset (α × α)) (U : ι → Finset (Name α))
    (f : E → ι) (h : IsCompletion L E U f) (i : ι) (Q : Finset E) (hQ : ∀ c, c ∈ Q ↔ f c = i) (k : Fin 3) (F : α → R) :
    (∏ c ∈ Q, F (nm L c k)) * ∏ v ∈ (U i).filter (fun v => v.1 = k), F v.2 = ∏ x, F x := by
  classical
  have e1 : ∏ c ∈ Q, F (nm L c k) = ∏ v ∈ (univ.filter fun v : Name α => v.1 = k).filter (fun v => v ∉ U i), F v.2 := by
    refine prod_bij (fun c _ => (k, nm L c k)) (fun c hc => ?_) (fun c hc d hd e => ?_) (fun v hv => ?_) fun _ _ => rfl
    · refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, fun m => ?_⟩
      exact (h i (k, nm L c k)).2 m c ((hQ c).1 hc) rfl
    · have m : (k, nm L c k) ∉ U i := fun m => (h i _).2 m c ((hQ c).1 hc) rfl
      exact ((h i _).1 m).unique ⟨(hQ c).1 hc, rfl⟩ ⟨(hQ d).1 hd, (congrArg Prod.snd e).symm⟩
    · obtain ⟨hk, m⟩ := mem_filter.1 hv
      obtain ⟨c, ⟨hc, e⟩, -⟩ := (h i v).1 m
      have hk := (mem_filter.1 hk).2
      exact ⟨c, (hQ c).2 hc, Prod.ext hk.symm (by rw [← hk]; exact e)⟩
  have e2 : (U i).filter (fun v => v.1 = k) = (univ.filter fun v : Name α => v.1 = k).filter (fun v => v ∈ U i) := by
    ext v; simp [and_comm]
  rw [e1, e2, mul_comm, prod_filter_mul_prod_filter_not]
  refine prod_bij (fun v _ => v.2) (fun _ _ => mem_univ _) (fun v hv w hw e => ?_) (fun x _ => ?_) fun _ _ => rfl
  · exact Prod.ext ((mem_filter.1 hv).2.trans (mem_filter.1 hw).2.symm) e
  · exact ⟨(k, x), mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩

theorem theoremBalance : TheoremBalance := by
  classical
  intro G _ _ ι E U f h i
  have key := fun k => prod_class (fun x y : G => x * y) E U f h i (univ.filter fun c => f c = i) (fun c => by simp) k
    fun g : G => Abelianization.of g
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have m : (∏ c ∈ univ.filter (fun c : E => f c = i), Abelianization.of (nm (fun x y : G => x * y) c 0)) *
      ∏ c ∈ univ.filter (fun c : E => f c = i), Abelianization.of (nm (fun x y : G => x * y) c 1) =
        ∏ c ∈ univ.filter (fun c : E => f c = i), Abelianization.of (nm (fun x y : G => x * y) c 2) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun c _ => (map_mul _ _ _).symm
  unfold ProdBalanced
  rw [← m] at k2
  generalize (∏ c ∈ univ.filter (fun c : E => f c = i), Abelianization.of (nm (fun x y : G => x * y) c 0)) = a at *
  generalize (∏ c ∈ univ.filter (fun c : E => f c = i), Abelianization.of (nm (fun x y : G => x * y) c 1)) = b at *
  rw [← mul_right_inj (a * b)]
  calc a * b * (_ * _) = (a * _) * (b * _) := mul_mul_mul_comm _ _ _ _
    _ = _ := by rw [k0, k1, ← mul_assoc, k2]

end Groups
