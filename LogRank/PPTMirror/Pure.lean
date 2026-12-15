module
public import LogRank.PPTMirror.Square
public import LogRank.PPTSites.Reduction

/-! The two marginals of a vectorized complex power. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Reflection

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def purify (C : Mat X) : Mat (X × X) :=
  vecMulVec (Function.uncurry C) (star (Function.uncurry C))

omit [Fintype X] in
lemma pure_apply (C : Mat X) (a b : X × X) :
    purify C a b = C a.1 a.2 * conj (C b.1 b.2) := rfl

lemma pure_left (C : Mat X) :
    reduce (Equiv.refl (X × X)) (purify C) = C * Cᴴ := by
  ext
  simp only [reduce_apply,pure_apply,Equiv.refl_apply,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def]

lemma pure_right (C : Mat X) :
    reduce (Equiv.prodComm X X) (purify C) = (Cᴴ * C)ᵀ := by
  ext
  simp only [reduce_apply,pure_apply,Equiv.prodComm_apply,transpose_apply,Matrix.mul_apply,
    conjTranspose_apply,Complex.star_def,mul_comm]
  rfl

lemma pure_trace (C : Mat X) : (purify C).trace = (C * Cᴴ).trace := by
  simp only [trace,diag_apply,Fintype.sum_prod_type,pure_apply,Matrix.mul_apply,
    conjTranspose_apply,Complex.star_def]

def fixed (G : State X) := {M : Mat (X × X) | M ∈ densities (X × X) ∧
  reduce (Equiv.refl (X × X)) M = G.A ∧ reduce (Equiv.prodComm X X) M = G.Aᵀ}

lemma convex (G : State X) : Convex ℝ (fixed G) := by
  intro M hM N hN a b ha hb hab
  refine ⟨densities_convex _ hM.1 hN.1 ha hb hab,?_⟩
  simp only [reduce_add,reduce_smul,hM.2.1,hN.2.1,hM.2.2,hN.2.2,← add_smul,hab,one_smul,and_self]

lemma compact (G : State X) : IsCompact (fixed G) := by
  exact (densities_compact _).inter_right
    ((isClosed_eq (continuous_reduce _) continuous_const).inter
      (isClosed_eq (continuous_reduce _) continuous_const))

variable [DecidableEq X]

lemma pure_mem {G : State X} (h : G.A.PosDef) {z : ℂ} (hz : z.re = 1/2) :
    purify (G.cp z) ∈ fixed G := by
  have h₁ := G.cp_full h z (conj z) (Square.halves hz)
  have h₂ := G.cp_full h (conj z) z ((add_comm _ _).trans (Square.halves hz))
  refine ⟨⟨posSemidef_vecMulVec_self_star _,?_⟩,?_,?_⟩
  · rw [pure_trace,G.cp_adj,h₁,G.tr]
  · rw [pure_left,G.cp_adj,h₁]
  · rw [pure_right,G.cp_adj,h₂]

def edge (G : State X) (z : ℂ) : Mat (X × X) :=
  (1/2:ℝ) • purify (G.cp (conj z)) + (1/2:ℝ) • purify (G.cp z)

lemma edge_mem {G : State X} (h : G.A.PosDef) (z : ℂ) (hz : z.re = 1/2) :
    edge G z ∈ fixed G :=
  convex _ (pure_mem h (z := conj z) hz) (pure_mem h hz)
    (by norm_num) (by norm_num) (by norm_num)

end LogRank.PPT.Mirror
