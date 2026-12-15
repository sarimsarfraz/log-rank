module
public import LogRank.TangentArity.ClipGram
public import LogRank.TangentArity.Insertion

/-!
# A binary analytic correction

The first outcome keeps the mark. The second attenuates by the whole
cost of the uncorrected operator on the right edge of the strip. The
trace of the second projection controls the derivative at zero.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X I V : Type} [Fintype X] [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  {μ : Law X} {u : Signal μ I} {H : Mat I} {c : ℝ}

def gate (J : High H 1) : Measurement Bool I where
  F i := if i then J.Q else 1-J.Q
  symm i := by cases i <;> simp [J.symm]
  idem i := by
    cases i
    · simp [Matrix.sub_mul,Matrix.mul_sub,J.square]
    exact J.square
  orth i j hij := by
    cases i <;> cases j <;> simp_all only [Bool.false_eq_true,ne_eq,not_true_eq_false,
      ite_false,ite_true,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,J.square,
      sub_self]
  total := by simp

def extend (V : Type) [Fintype V] [DecidableEq V] (G : Measurement Bool I) :
    Measurement Bool (I × V) where
  F i := G.F i ⊗ₖ (1:Mat V)
  symm i := by rw [kron_trans,transpose_one,G.symm]
  idem i := by rw [← mul_kronecker_mul,G.idem,Matrix.one_mul]
  orth i j hij := by rw [← mul_kronecker_mul,G.orth _ _ hij,zero_kronecker]
  total := by rw [Fintype.sum_bool,← add_kronecker,← Fintype.sum_bool,G.total,one_kronecker_one]

def penalty (c : ℝ) (i : Bool) : ℝ := if i then -c else 0

omit [DecidableEq I] in
lemma mark_quad (F : Mat I) (v : I → ℝ) (w : V → ℝ) (hw : w ⬝ᵥ w = 1) :
    quad (F ⊗ₖ (1:Mat V)) (prodVec v w) = quad F v := by
  rw [quad,kron_prodVec,one_mulVec,quad]
  simp only [prodVec,dotProduct,Fintype.sum_prod_type,mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  have he : ∑ j, v i * (w j * ((F *ᵥ v) i * w j)) = v i * ((F *ᵥ v) i * (w ⬝ᵥ w)) := by
    rw [dotProduct,mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [he,hw,mul_one]

lemma mean_penalty (u : Signal μ I) (a : Signal μ V) (J : High H 1) (c : ℝ) :
    ((extend V (gate J)).law (u.prod a).ensemble.state).E (penalty c) =
      -c * μ.E (fun x => quad J.Q (u.v x)) := by
  rw [← mean_alteration,← Law.E_mul_left]
  refine μ.E_congr fun x hx => ?_
  rw [alteration,Fintype.sum_bool]
  change -c * quad (J.Q ⊗ₖ (1:Mat V)) (prodVec _ _) + 0*_ = _
  rw [zero_mul,add_zero,mark_quad _ _ _ (a.unit x hx)]

lemma mark_cost (hu : u.ensemble.Isotropic 2) (a : Signal μ V)
    (J : High H 1) (hc : 0 ≤ c)
    (hh : 2*c*H.trace ≤ (Fintype.card I:ℝ)) :
    -1 ≤ ((extend V (gate J)).law (u.prod a).ensemble.state).E (penalty c) := by
  rw [mean_penalty,neg_mul,neg_le_neg_iff]
  have hj : J.Q.PosSemidef := by simpa only [J.symm,J.square] using gram_psd J.Q
  refine (mul_le_mul_of_nonneg_left (hu J.Q hj) hc).trans ?_
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr
    (PowersEntropy.State.rank_pos u.ensemble.state |>.trans_le (rank_le_card_height _))
  rw [← mul_div_assoc,div_le_iff₀ hd,one_mul,← mul_assoc,mul_comm c]
  have ht := J.lower.trace_le
  rw [one_smul] at ht
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*c)).trans hh

lemma gate_op (J : High H 1) (i : Bool) : Op ((gate J).F i) 1 := by
  cases i
  · exact J.comp_op
  exact J.op

lemma gate_dom (J : High H 1) :
    Dom (((gate J).F false)ᵀ * H * (gate J).F false) (1:Mat I) := by
  rw [(gate J).symm]
  simpa only [one_smul,gate,Bool.false_eq_true,ite_false] using J.upper

end LogRank.TangentArity.Cut
