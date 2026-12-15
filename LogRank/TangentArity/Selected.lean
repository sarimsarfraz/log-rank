module
public import LogRank.TangentArity.Probe
public import LogRank.TangentArity.Many

/-! Upper bound on the selected outputs of an insertion. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

open ScaleCuts
variable {X I V W Y : Type} [Fintype X] [Fintype I] [Fintype V] [Fintype W] [Fintype Y]
  [DecidableEq I] [DecidableEq V] {μ : Law X} {u : Signal μ I}
  {m L : ℕ} {k D C P ε δ b : ℝ} {U : ℝ} {l : Outcome U}

lemma view_test (a : Signal μ V) (M : Matrix (W × Y) (I × V) ℝ)
    (H : Mat W) (hl : exp (score l) ≤ P) :
    let ρ := (u.prod a).ensemble.state
    let d := (Fintype.card I:ℝ)
    let T := view d (M * level ρ l)
    μ.E (fun x => vnorm (project ((1:Mat I) ⊗ₖ H) T *ᵥ a.v x)^2) ≤
      P^2 * hs2 (((H ⊗ₖ (1:Mat Y)) * M) *
        ((1:Mat I) ⊗ₖ bucketRoot a.ensemble.state)) / d := by
  intro ρ d T
  refine ((root_cov u a).energy _ _).trans ?_
  rw [view_left,view_hs _ (Nat.cast_nonneg _),Matrix.mul_assoc M,level_comm,
    ← Matrix.mul_assoc M,← Matrix.mul_assoc,← Matrix.mul_assoc,second_marginal]
  exact div_le_div_of_nonneg_right (((level_op ρ l).mono hl).hs_right _) (Nat.cast_nonneg _)

def plainOne (A : Type) : Mat A := 1

lemma plainOne_eq (A : Type) [DecidableEq A] : plainOne A = 1 := by
  ext i j
  by_cases h : i = j <;> simp [plainOne,Matrix.one_apply,h]

abbrev selection (I : Type) [Fintype I] (S : Finset (Option (Fin m)))
    (H : Mat (Words I S)) :=
  (H ⊗ₖ plainOne (Words I Sᶜ)) * push (splitAtSet I S)

variable {S : Finset (Option (Fin m))}

omit [DecidableEq I] in
lemma selected_hs (H : Mat (Words I S)) :
    hs2 (selection I S H) = hs2 H * Fintype.card (Words I Sᶜ) := by
  have he := push_gram (splitAtSet I S).symm.injective
  rw [← push_perm,transpose_transpose] at he
  rw [selection,plainOne_eq,hs2_right he,hs2_tr,kron_trans,transpose_one,← mul_kronecker_mul,
    Matrix.one_mul,trace_kronecker,trace_one,hs2_tr]

lemma selected_mean (H : Mat (Words I S)) (u : Signal μ I) (i : I) :
    μ.E (fun x => vnorm (selection I S H *ᵥ prodVec (axis i) ((u.copies m).v x))^2) =
      μ.E (fun x => vnorm (H *ᵥ product (entries u S i x))^2) := by
  rw [selection,plainOne_eq]
  refine μ.E_congr fun x hx => ?_
  change vnorm (_ *ᵥ prodVec (axis i) (tensor (Fin m) (u.v x)))^2 = _
  rw [← mulVec_mulVec,split_prod,kron_prodVec,one_mulVec,vnorm_prod,product_norm]
  have he : ∏ j : ↥Sᶜ, vnorm (allSlots (axis i) (u.v x) j.val) = 1 := by
    exact prod_eq_one fun j _ => by cases j.val <;> simp [allSlots,axis_unit,norm_unit u x hx]
  rw [he,mul_one]
  rfl

def gain (C D : ℝ) (j : ℕ) := 4 * coeff C D j * 2^j + 1

lemma arithmetic {d v w y x B t ε : ℝ} {j : ℕ}
    (hd : 0 < d) (hv : 0 < v) (he : d*v = w*y) (hw : w = d^j)
    (ht : t ≤ d*(B*(2/d)^j*x+2*ε^2)) :
    4*t+1/v*(x*y) ≤ d*((4*B*2^j+1)/d^j*x+8*ε^2) := by
  have hy : y = d*v/d^j := by
    rw [eq_div_iff (by positivity),mul_comm,he,hw]
  rw [hy]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) le_rfl) ?_
  rw [div_pow]
  field_simp
  exact le_of_eq (by ring)

lemma selected_probe (g : ManyParams I S.card k D ε L)
    (hm : Multi C L) (hc : Scalar μ k 1 u.v) (hu : u.ensemble.Isotropic 2)
    {H : Mat (Words I S)} (h : Op H 1) :
    let d := (Fintype.card I:ℝ)
    hs2 (selection I S H * ((1:Mat I) ⊗ₖ bucketRoot (u.copies m).ensemble.state)) ≤
      d*(gain C D S.card/d^S.card * hs2 H + 8*ε^2) := by
  intro d
  refine (probe (u.copies m) (selection I S H)).trans ?_
  simp_rw [selected_mean,selected_hs]
  refine arithmetic (w:=(Fintype.card (Words I S):ℝ)) (Nat.cast_pos.mpr (dimension u.ensemble.state))
    (Nat.cast_pos.mpr (dimension (u.copies m).ensemble.state)) ?_ ?_ (many g hm hc hu h)
  · unfold d
    exact_mod_cast split_card (I:=I) S
  unfold d
  exact_mod_cast word_card (I:=I) S


def program (u : Signal μ I) (S : Finset (Option (Fin m))) (l : Outcome U) :=
  view (Fintype.card I:ℝ)
    (push (splitAtSet I S) * level (u.prod (u.copies m)).ensemble.state l)

lemma coarse (g : ManyParams I S.card k D ε L)
    (hm : Multi C L) (hc : Scalar μ k 1 u.v) (hu : u.ensemble.Isotropic 2)
    (hl : exp (score l) ≤ P)
    (hb : P^2 * (gain C D S.card / (Fintype.card I:ℝ)^S.card) ≤ b/2)
    (he : P^2 * (8*ε^2) ≤ δ^2/4) :
    Coarse (u.copies m) (program u S l) b δ := by
  intro H hH
  let d := (Fintype.card I:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (dimension u.ensemble.state)
  have hv := view_test (u:=u) (u.copies m) (push (splitAtSet I S)) H hl
  have hp := selected_probe g hm hc hu hH
  dsimp only at hv hp
  refine hv.trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg P)) hd.le).trans ?_
  rw [← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ hd.ne',mul_add,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hb (hs2_nn _)) he

end LogRank.TangentArity.Cut
