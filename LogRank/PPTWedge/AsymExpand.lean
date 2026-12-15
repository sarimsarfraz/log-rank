module
public import LogRank.PPTWedge.AsymOrientation

/-! Expand the distinguished triple and one chosen pair, fixing all remaining pairs. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Asym

variable {A B H S : Type}

variable [DecidableEq S] {i : S}

abbrev Others (i : S) := Site.Except i → Two (Letters S)

def join (r : Others i) (x : Fin 3 → Letters S) (y : Fin 2 → Letters S) :
    Letters S → Letters S :=
  Sum.elim x (fun p => if h : p.1 = i then y p.2 else order (r ⟨p.1,h⟩) 1 p.2)

lemma join_selected (r : Others i) (x : Fin 3 → Letters S) (y : Fin 2 → Letters S) (t : Fin 2) :
    join r x y (.inr (i,t)) = y t := by simp [join]

lemma join_inj (r : Others i) {x : Fin 3 → Letters S} {y : Fin 2 → Letters S}
    (h : Function.Injective (join r x y)) : Function.Injective x ∧ Function.Injective y := by
  refine ⟨fun a b e => Sum.inl.inj (h (show join r x y (.inl a) = join r x y (.inl b) from e)), ?_⟩
  intro a b e
  have he : join r x y (.inr (i,a)) = join r x y (.inr (i,b)) := by
    rw [join_selected, join_selected, e]
  exact (Prod.mk.inj (Sum.inr.inj (h he))).2

def both (r : Others i) (p : Three (Letters S) × Two (Letters S)) : Inputs S :=
  Site.atSite _ _ i (p,r)

lemma both_eval (r : Others i) (a : Three (Letters S)) (b : Two (Letters S)) :
    (both r (a,b)).1 = a ∧ (both r (a,b)).2 i = b ∧
      (fun t : Site.Except i => (both r (a,b)).2 t.val) = r := by
  have hh := (Site.atSite (Three (Letters S)) (Two (Letters S)) i).symm_apply_apply ((a,b),r)
  rw [Site.atSite_symm, Prod.mk.injEq, Prod.mk.injEq, and_assoc] at hh
  exact hh

lemma reindex (r : Others i) (a : Three (Letters S)) (b : Two (Letters S))
    (π : Perm (Fin 3)) (σ : Perm (Fin 2)) :
    join r (order a π) (order b σ) =
      layout (both r (a,b)) ∘ (Equiv.sumCongr π (Perm.prodExtendRight i σ)) := by
  obtain ⟨ha,hb,hr⟩ := both_eval r a b
  funext u
  rcases u with (x|⟨j,t⟩)
  · simp [layout, join, ha, order]
  by_cases h : j = i
  · subst j
    simp [layout, join, hb]
    rfl
  · have he : (both r (a,b)).2 j = r ⟨j,h⟩ := congrFun hr ⟨j,h⟩
    simp [layout, join, Perm.prodExtendRight_apply_ne _ h, he, h]

variable [Fintype S]

def slice (r : Others i) (p : Three (Letters S) × Two (Letters S)) : ℂ := vec (both r p)

lemma pair_volume (r : Others i) (a : Three (Letters S)) (b : Two (Letters S))
    (π : Perm (Fin 3)) (σ : Perm (Fin 2)) :
    volume (join r (order a π) (order b σ)) = phase π * phase σ * slice r (a,b) := by
  rw [volume_comp _ (reindex r a b π σ)]
  simp only [phase, Perm.sign_sumCongr, Perm.sign_prodExtendRight, Units.val_mul, Int.cast_mul]
  rfl

lemma expand (r : Others i) (x : TripleWith (Letters S) Unit) (y : Double (Letters S) × Unit) :
    ((embed (three (Letters S)) ⊗ₖ embed (two (Letters S))) *ᵥ slice r) (x,y) =
      coeff (Fin 3) * coeff (Fin 2) * volume (join r (three _ x) (two _ y)) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kronecker_apply]
  by_cases hx : Function.Injective (three (Letters S) x)
  · by_cases hy : Function.Injective (two (Letters S) y)
    · obtain ⟨a, π, hx⟩ := order_exists hx
      obtain ⟨b, σ, hy⟩ := order_exists hy
      rw [hx, hy, pair_volume]
      simp only [embed_order _ _ _ hx, embed_order _ _ _ hy, ite_mul, mul_ite, zero_mul, mul_zero]
      simp
      ring
    · have hz : ¬ Function.Injective (join r (three _ x) (two _ y)) :=
        fun hp => hy (join_inj r hp).2
      simp [embed_zero _ _ hy, volume_zero hz]
  · have hz : ¬ Function.Injective (join r (three _ x) (two _ y)) :=
      fun hp => hx (join_inj r hp).1
    simp [embed_zero _ _ hx, volume_zero hz]

end Asym
end LogRank.PPT.Wedge
