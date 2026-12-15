module
public import LogRank.ClassicalDegree.Witt
public import LogRank.ClassicalDegree.Transfer
public import LogRank.ClassicalDegree.Standard

/-!
# Nonsingular quadratic spaces over finite fields

Every such form is isometric to the explicit coordinate model.
In dimension at least five its determinant-one group and the derived
subgroup have the required order bounds on all central quotients.
-/

@[expose] public section
noncomputable section
namespace LogRank
open Module
open scoped Classical

variable {F m : Type} [Field F] [Fintype m] [DecidableEq m]
  {Q : QuadraticForm F (m → F)}

namespace ClassicalDegree

/-- Determinant-one linear maps preserving the given quadratic form. -/
def specialO (Q : QuadraticForm F (m → F)) : Subgroup (Matrix.SpecialLinearGroup m F) :=
  preserving fun x _ => Q x

variable [Finite F]

theorem Nonsingular.model (h : Nonsingular Q) :
    ∃ (n t : ℕ) (q : QuadraticForm F (Fin t → F)), 2*n+t = Fintype.card m ∧
      t ≤ 2 ∧ q.Anisotropic ∧ Nonempty (orthogonal (Fin n) q ≃* specialO Q) := by
  obtain ⟨n,t,q,e,hd,ht,ha,he⟩ := witt h
  rw [finrank_pi] at hd
  refine ⟨n,t,q,hd,ht,ha,⟨?_⟩⟩
  exact preservingEquiv (P := fun x _ => quadratic q x) (Q := fun x _ => Q x)
    e (fun x _ => he x)

theorem quadratic_order (h : Nonsingular Q) (hm : 5 ≤ Fintype.card m) :
    QuotientOrder (specialO Q) 162 ∧ QuotientOrder (_root_.commutator (specialO Q)) 162 := by
  obtain ⟨n,t,q,hd,ht,_,⟨e⟩⟩ := h.model
  have hn : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hp : Fintype.card (Fin t) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin,Fintype.card_fin]
    omega
  have hall := orthogonal_order hn hp (q : (Fin t → F) → F)
  exact ⟨hall.1.transport e,hall.2.transport (derivedEquiv e)⟩

end ClassicalDegree

open ClassicalDegree

theorem OrthogonalFactor.of_form {S : Type} [Group S] [Finite F] (hq : Nonsingular Q)
    (hm : 5 ≤ Fintype.card m) (h : CentralImage (specialO Q) S ∨
      CentralImage (_root_.commutator (specialO Q)) S) : OrthogonalFactor S := by
  obtain ⟨n,t,q,hd,ht,_,⟨e⟩⟩ := hq.model
  refine ⟨F,inferInstance,inferInstance,n,t,q,by omega,by omega,?_⟩
  exact h.imp (fun a => a.pull e) (fun a => a.pull (derivedEquiv e))

end LogRank
