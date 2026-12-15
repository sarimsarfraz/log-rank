module
public import LogRank.PPTMessage.Operations

/-! Exchanging the two message spaces preserves the measurement and reverses the score. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


def exchange (T : Mat (I × J)) : Mat (J × I) :=
  T.submatrix (Equiv.prodComm J I) (Equiv.prodComm J I)

omit [Fintype I] [Fintype J] in
lemma pt_exchange (T : Mat (I × J)) : pt (exchange T) = exchange (pt T)ᵀ := rfl

omit [Fintype I] [Fintype J] in
lemma exchange_complement [DecidableEq I] [DecidableEq J] (T : Mat (I × J)) :
    exchange (1-T) = 1-exchange T := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [exchange,Matrix.one_apply,and_comm]

omit [Fintype I] [Fintype J] in
lemma Measurement.exchange [DecidableEq I] [DecidableEq J] {T : Mat (I × J)}
    (h : Measurement T) : Measurement (PPT.exchange T) := by
  rw [Measurement,← exchange_complement,pt_exchange,pt_exchange]
  exact ⟨h.1.submatrix _,h.2.1.submatrix _,h.2.2.1.transpose.submatrix _,
    h.2.2.2.transpose.submatrix _⟩

lemma exchange_score (T : Mat (I × J)) (ρ : State I) (σ : State J) :
    score (exchange T) σ ρ = score T ρ σ := by
  have he : σ.A ⊗ₖ ρ.A = exchange (ρ.A ⊗ₖ σ.A) := by
    ext i j
    exact mul_comm _ _
  rw [score,he,exchange,exchange,submatrix_mul_equiv,trace_reorder]
  rfl

omit [Fintype X] [Fintype Y] in
lemma Decides.exchange [DecidableEq I] [DecidableEq J] {f : X → Y → Bool} {ρ : X → State I} {σ : Y → State J}
    {T : Mat (I × J)} {γ : ℝ} (h : Decides f ρ σ T γ) :
    Decides (fun y x => f x y) σ ρ (PPT.exchange T) γ := by
  refine ⟨h.1.exchange,fun y x => ?_⟩
  rw [exchange_score]
  exact h.2 x y

end LogRank.PPT
