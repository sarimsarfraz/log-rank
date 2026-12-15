module
public import LogRank.TangentArity.Inspect

/-! Positive spectral truncation, with a thin real coordinate matrix. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {V : Type} [Fintype V] [DecidableEq V] {F : Mat V} {c : ℝ}

structure High (F : Mat V) (c : ℝ) where
  Q : Mat V
  symm : Qᵀ = Q
  square : Q*Q = Q
  lower : Dom (c • Q) F
  upper : Dom ((1-Q) * F * (1-Q)) (c • (1 : Mat V))
  contract : Dom (Q * F * Q) F
  factor : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (U : Matrix V I ℝ), Uᵀ * U = 1 ∧ Q = U * Uᵀ

namespace High

lemma factor_iff (e : Frame V) (s : Finset V) :
    ∃ U : Matrix V s ℝ, Uᵀ * U = 1 ∧
      e.op (fun i => if i ∈ s then 1 else 0) = U*Uᵀ := by
  let T := push ((↑) : s → V)
  have he : T*Tᵀ = diagonal (fun i => if i ∈ s then (1:ℝ) else 0) := by
    ext i j
    by_cases hi : i ∈ s
    · let k : s := ⟨i,hi⟩
      rw [Matrix.mul_apply,sum_eq_single k]
      · simp [T,push,k,diagonal_apply,hi,eq_comm]
      · intro l _ hl
        have hn : (l:V) ≠ i := fun h => hl (Subtype.ext h)
        simp [T,push,hn]
      · simp
    · have hn : ∀ l : s, (l:V) ≠ i := fun l h => hi (h ▸ l.property)
      simp [T,Matrix.mul_apply,push,hn,diagonal_apply,hi]
  refine ⟨e.U*T,?_,?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc e.Uᵀ,e.left,Matrix.one_mul]
    exact push_gram Subtype.val_injective
  · rw [Frame.op,← he,transpose_mul]
    simp only [Matrix.mul_assoc]

def make (h : F.PosSemidef) (hc : 0 ≤ c) : High F c := by
  let e := frame h.isHermitian
  let s := univ.filter fun i => c < h.isHermitian.eigenvalues i
  let f : V → ℝ := fun i => if i ∈ s then 1 else 0
  have he : e.op h.isHermitian.eigenvalues = F := spectral _
  refine ⟨e.op f,e.op_symm _,?_,?_,?_,?_,?_⟩
  · rw [e.op_mul]
    congr 1
    ext i
    unfold f
    split <;> simp
  · rw [e.op_scale,← he]
    refine e.op_dom fun i => ?_
    by_cases hi : i ∈ s
    · simpa [f,hi] using (mem_filter.mp hi).2.le
    · simpa [f,hi] using spectral_nn h i
  · rw [← e.op_one,e.op_sub,e.op_scale,← he,e.op_mul,e.op_mul]
    refine e.op_dom fun i => ?_
    by_cases hi : i ∈ s
    · simpa [f,hi] using hc
    · have hl : h.isHermitian.eigenvalues i ≤ c :=
        le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      simpa [f,hi] using hl
  · rw [← he,e.op_mul,e.op_mul]
    refine e.op_dom fun i => ?_
    by_cases hi : i ∈ s
    · simp [f,hi]
    · simpa [f,hi] using spectral_nn h i
  · exact ⟨s,inferInstance,inferInstance,factor_iff e s⟩

variable (h : High F c)

lemma project_op {Q : Mat V} (hs : Qᵀ = Q) (hq : Q*Q = Q) : Op Q 1 := by
  refine Op.of_small fun v => ?_
  have ht : Qᵀ * (1-Q) = 0 := by rw [hs,Matrix.mul_sub,Matrix.mul_one,hq,sub_self]
  have hz : (Q *ᵥ v) ⬝ᵥ ((1-Q) *ᵥ v) = 0 := by
    rw [← hs,← mv_dot Q,hs,mulVec_mulVec,show Q * (1-Q) = 0 by rwa [hs] at ht,zero_mulVec,dotProduct_zero]
  have hh := dot_nn ((1-Q) *ᵥ v)
  rw [sub_mulVec,one_mulVec,dotProduct_sub] at hz
  rw [sub_mulVec,one_mulVec,dot_sub_sq,dotProduct_comm v (Q *ᵥ v)] at hh
  linarith

lemma op : Op h.Q 1 := project_op h.symm h.square

lemma comp_op : Op (1-h.Q) 1 := by
  apply project_op
  · rw [transpose_sub,transpose_one,h.symm]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.square,sub_self,sub_zero]

lemma budget :
    ∃ (I : Type) (_ : Fintype I) (U : Matrix V I ℝ), Op U 1 ∧ h.Q = U * Uᵀ ∧
      c * (Fintype.card I:ℝ) ≤ F.trace := by
  obtain ⟨I,fI,dI,U,hU,he⟩ := h.factor
  refine ⟨I,fI,U,Op.of_small ?_,he,?_⟩
  · intro v
    rw [← quad_gram,hU,quad_one]
  · have hl := h.lower.trace_le
    simpa only [he,trace_smul,smul_eq_mul,trace_mul_comm U Uᵀ,hU,trace_one] using hl

end High
end LogRank.TangentArity.Cut
