module
public import LogRank.TangentArity.Output

/-! Mixing over the uniform marked coordinate after a product comparison. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X A I : Type} [Fintype X] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {μ : Law X} {k : ℝ} (u : Signal μ I) (S : Finset (Option A))

def axis (i : I) (j : I) : ℝ := if i = j then 1 else 0

lemma axis_unit (i : I) : vnorm (axis i) = 1 := by
  simp [vnorm,dotProduct,axis]

def entries (i : I) (x : X) (j : S) := allSlots (axis i) (u.v x) j.val

def listed (i : I) (j : S) : Mat I :=
  if j.val = none then projector (axis i) else second μ u.v

def mixed (j : S) : Mat I :=
  if j.val = none then (1/(Fintype.card I:ℝ)) • (1:Mat I) else second μ u.v

omit [Fintype A] [DecidableEq A] in
lemma listed_independent (i : I) :
    ScaleCuts.independent μ (entries u S i) = tensorMap (listed u S i) := by
  ext v w
  simp only [ScaleCuts.independent,tensorMap,of_apply]
  refine prod_congr rfl fun j _ => ?_
  unfold entries listed
  cases j.val with
  | none => simp [allSlots,projector,vecMulVec_apply,Law.E_const]
  | some b => simp [allSlots,second,Matrix.sum_apply,projector,vecMulVec_apply,Law.E]

omit [Fintype A] [DecidableEq A] in
lemma listed_eq (i : I) (j : S) (h : j.val ≠ none) :
    listed u S i j = mixed u S j := by simp [listed,mixed,h]

omit [Fintype A] [DecidableEq A] in
lemma sum_listed :
    ∑ i, ScaleCuts.independent μ (entries u S i) =
      (Fintype.card I:ℝ) • tensorMap (mixed u S) := by
  simp_rw [listed_independent]
  have hd := PowersBlocks.Second.dimension u.ensemble.state
  by_cases hm : none ∈ S
  · let j : S := ⟨none,hm⟩
    ext v w
    have he (i : I) : ∏ k, listed u S i k (v k) (w k) =
        listed u S i j (v j) (w j) *
          ∏ k ∈ ({j}ᶜ : Finset S), mixed u S k (v k) (w k) := by
      rw [Fintype.prod_eq_mul_prod_compl j]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      have hn : k ≠ j := by simpa using hk
      rw [listed_eq u S i k (fun h => hn (Subtype.ext h))]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,tensorMap,of_apply,he,
      ← Finset.sum_mul]
    rw [Fintype.prod_eq_mul_prod_compl j (fun k => mixed u S k (v k) (w k)),← mul_assoc]
    congr 1
    simp [listed,mixed,j,projector,vecMulVec_apply,axis,Matrix.one_apply,eq_comm,mul_ite,
      Nat.cast_ne_zero.mpr hd.ne']
  · have he (i : I) : listed u S i = mixed u S :=
      funext fun j => listed_eq u S i j (fun h => hm (h ▸ j.property))
    simp only [he,sum_const,card_univ,Nat.cast_smul_eq_nsmul]


omit [Fintype A] in
lemma mixed_dom (h : u.ensemble.Isotropic 2) :
    Dom (tensorMap (mixed u S))
      (((2/(Fintype.card I:ℝ))^S.card) • (1:Mat (Words I S))) := by
  have hp (j : S) : (mixed u S j).PosSemidef := by
    unfold mixed
    split
    · exact PosSemidef.one.smul (by positivity)
    exact second_psd _ _
  have hu (j : S) : Dom (mixed u S j) ((2/(Fintype.card I:ℝ)) • (1:Mat I)) := by
    unfold mixed
    split
    · intro v
      rw [quad_smul,quad_smul,quad_one]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (dot_nn _)
    intro v
    rw [quad_smul,quad_one]
    exact (iso_spread h).quad _
  have he := tensorMap_mono hp (fun _ => PosSemidef.one.smul (by positivity)) hu
  rw [tensorMap_smul,tensorMap_one,prod_const,card_univ,Fintype.card_coe] at he
  exact he

omit [Fintype A] [DecidableEq A] in
lemma entries_unit (i : I) (x : X) (hx : 0 < μ x) (j : S) :
    vnorm (entries u S i x j) ≤ 1 := by
  unfold entries
  cases j.val <;> simp [allSlots,axis_unit,norm_unit u x hx]

omit [Fintype A] [DecidableEq A] in
lemma entries_scalar (h : Scalar μ k 1 u.v) (i : I) (j : S) :
    Scalar μ k 1 (fun x => entries u S i x j) := by
  unfold entries
  cases j.val with
  | some => exact h
  | none =>
    intro F _ r hr
    simp only [allSlots,Law.E_const,sub_self,abs_zero,not_lt_of_ge hr.le,Law.prob,
      ite_false,sum_const_zero]
    positivity

end LogRank.TangentArity.Cut
