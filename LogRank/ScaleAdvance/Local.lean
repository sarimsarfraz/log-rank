module

public import LogRank.ScaleAdvance.Identity

/-!
# Bounding each local correction by testing the residual against a constant
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAdvance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open Finset Matrix ScaleAffine
open scoped Classical Matrix Kronecker

open Function
variable {X Z I J : Type} [Fintype X] [Fintype Z]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}
  {A : Matrix (J → Z) (I → Z) ℝ}
  {f : I → Role T.Labels C.H} {g : J → Role T.Labels C.H}

  {K : X → Matrix (J → Z) C.H ℝ} {i : I}

lemma local_word_bound (p : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
    (hj : Fintype.card J ≤ b.m) (hg : ∀ j, (g j).valid) (j : J) :
    Bdd μ (localWord D g j) (b.B₁^b.m) := by
  intro x hx
  refine le_trans (b := b.B₁^Fintype.card J) ?_ (pow_le_pow_right₀ q.B1 hj)
  rw [← card_univ,← prod_const]
  unfold localWord
  apply product_le
  intro k
  by_cases hk : k = j
  · subst k
    rw [update_self]
    exact p.local_bound q (hg j) x hx
  rw [update_of_ne hk]
  exact p.valid.bdd q.B1' (hg k) x hx

lemma local_bound (p : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
    (ho : D.Untested μ) (hj : Fintype.card J ≤ b.m) (hg : ∀ j, (g j).valid)
    (hk : ∀ x, 0 < μ x → Op (K x) b.inputCap) (j : J) :
    |localTerm μ D K g j| ≤ b.inputCap*b.B₁^b.m*b.ω := by
  rw [localTerm,Law.E_comm]
  refine (μ.abs_E_le _).trans (μ.E_le_of_forall_le fun x hx => ?_)
  have ht := (hk x hx).transpose.eval (local_word_bound p q hj hg j x hx)
  have hm := Allowance.Orthogonal.constant ho (b.selfShift μ) q.hwidth q.hpad q.hslope ht
    (mul_pos (zero_lt_one.trans_le q.input1) (pow_pos (zero_lt_one.trans_le q.B1) _))
  simp_rw [mv_dot (K x),dotProduct_comm ((K x)ᵀ *ᵥ _)]
  exact hm

lemma local_sum (p : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
    (ho : D.Untested μ) (hj : Fintype.card J ≤ b.m) (hg : ∀ j, (g j).valid)
    (hk : ∀ x, 0 < μ x → Op (K x) b.inputCap) :
    |∑ j, localTerm μ D K g j| ≤ b.m*(b.inputCap*b.B₁^b.m*τ) := by
  have ht := abs_sum_bound univ (fun j _ => local_bound p q ho hj hg hk j)
  rw [card_univ] at ht
  exact ht.trans (mul_le_mul (Nat.cast_le.mpr hj)
    (mul_le_mul_of_nonneg_left (q.omegaBound.trans q.hδ')
      (mul_nonneg q.inputX.nn (pow_nonneg q.B1X.nn _)))
    (mul_nonneg (mul_nonneg q.inputX.nn (pow_nonneg q.B1X.nn _)) q.hω.le)
    (Nat.cast_nonneg _))

lemma gap_budget (q : b.Checks G R τ δ κ ε) :
    b.B₀*((1+2*b.B₀)^b.m*(2*τ) + b.m*(b.inputCap*b.B₁^b.m*τ)) ≤ G*τ := by
  have ht := q.X 2 (by norm_num) (by norm_num)
  have hw := (((PowerLimit.one q.twoX).add (ht.mul q.B0X)).pow b.m).mul ht
  have hl := q.mX.mul (q.inputX.mul (q.B1X.pow b.m))
  have hh := q.X_le_G (q.B0X.mul (hw.add hl)) (by norm_num; omega)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hh q.hτ.le)

end LogRank.ScaleAdvance
