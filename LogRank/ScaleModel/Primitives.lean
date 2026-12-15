module
public import LogRank.ScaleModel.Primitive

/-! Primitive outputs for chart evaluations, low expressions, and fixed records. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine ScaleTransfer ScaleCuts
variable {X Z U I J : Type} [Fintype X] [Fintype Z] [Fintype U]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}

namespace Scenario

variable (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)

lemma scalar_norm (v : Unit → ℝ) : vnorm v = |v ()| := by
  simp [vnorm,dotProduct,← sq,sqrt_sq_eq_abs]

omit [Fintype X] in
lemma drop_right (v : U → ℝ) (x : X) :
    (push (fun i : U => (i,())))ᵀ *ᵥ prodVec v (scalarOne X x) = v := by
  funext i
  simp [push_tr_apply,prodVec,scalarOne]

lemma drop_left (v : U → ℝ) (z : Unit → ℝ) :
    (push (fun i : U => ((),i)))ᵀ *ᵥ prodVec z v = z () • v := by
  funext i
  simp [push_tr_apply,prodVec]

include q in
lemma size_one (b' : Type) [Fintype b'] : LastSize b' Unit b.t (4*max b.e b.t) :=
  Or.inl ⟨by simp,by linarith only [q.hl,q.ht,le_max_right b.e b.t]⟩

include q in
lemma size_left {V : Type} [Fintype V] (hv : (Fintype.card V:ℝ) ≤ b.e) :
    LastSize Unit V b.t (4*max b.e b.t) := by
  right
  simp only [Fintype.card_unit,Nat.cast_one]
  constructor <;> linarith only [q.he,hv,le_max_left b.e b.t]

namespace Prepared
include h q

lemma high_primitive {v : X → C.H → ℝ}
    (hb : Bdd μ v 1) (hr : D.Reads μ G v) :
    D.Primitive μ G (fun x y => C.map x *ᵥ v y) := by
  have hi := (Op.push (f := fun i : C.H => (i,())) (fun _ _ e => congrArg Prod.fst e)).transpose
  refine primitive_of q hi h.valid.chart.dim h.valid.input (by simpa using q.he)
    (size_one q _) h.valid.chart.unit (scalarOne_unit μ) hb h.valid.chart.caps ?_
      (activeRead q D μ) h.src.one hr ?_
  · intro x hx z
    rw [drop_right]
    exact ((h.valid.chart.bounded x hx).mono q.B1').apply _
  · intro x _ y _
    rw [drop_right]

lemma low_primitive {P : Piece X Z b.p} (hp : P.Valid μ b)
    (hu : D.Reads μ G P.u) (hv : D.Reads μ G P.h) :
    D.Primitive μ G (fun x _ => P.f x) := by
  have hi := (Op.push (f := fun i : P.H => ((),i)) (fun _ _ e => congrArg Prod.snd e)).transpose
  refine primitive_of (A := P.toChart) q hi hp.low (by simpa using q.hh) hp.high
    (size_left q hp.high) hp.unit hp.last (scalarOne_unit μ) hp.caps ?_ hu hv h.src.one ?_
  · intro x hx z
    rw [drop_left,Matrix.mulVec_smul,vnorm_scale,scalar_norm,mul_comm b.B₁,← hp.eq x hx]
    exact mul_le_mul_of_nonneg_left (hp.bound x hx) (abs_nonneg _)
  · intro x hx _ _
    rw [drop_left]
    simp only [scalarOne,one_smul,hp.eq x hx]

lemma fixed_primitive {A : Chart X Z b.p} (ha : A.Valid μ b.d b.P b.S b.s.bound)
    (hu : D.Reads μ G A.u) {y : A.H → ℝ} (hy : vnorm y ≤ 1) :
    D.Primitive μ G (fun x _ => A.map x *ᵥ y) := by
  let u := fun _ : Unit × Unit => (1:ℝ)
  have hi : Op (vecMulVec y u) 1 :=
    (Op.outer hy (show vnorm u ≤ 1 by simp [u,vnorm,dotProduct])).mono (by norm_num)
  refine primitive_of (A := A) q hi ha.dim (by simpa using q.hh) (by simpa using q.he)
    (size_one q _) ha.unit (scalarOne_unit μ) (scalarOne_unit μ) ha.caps ?_ hu h.src.one h.src.one ?_
  · intro x hx v
    have hb := ((ha.bounded x hx).mono q.B1').on_right hi
    rw [mulVec_mulVec]
    refine (hb.apply _).trans ?_
    rw [vnorm_prod,scalar_norm (scalarOne X x)]
    simp [scalarOne]
  · intro x _ _ _
    simp [outer_apply,u,dotProduct,prodVec,scalarOne]

end Prepared
end Scenario
end LogRank.ScaleModel
