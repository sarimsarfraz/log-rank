module
public import LogRank.TangentArity.Five
public import LogRank.TangentArity.Independence

/-! Averaging the smoothing rule and tensoring over the vector coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {L : ℕ}

def average (y : Fin L → Fin 5) := (L:ℂ)⁻¹ * ∑ i, node (y i)

lemma average_mean (z : ℂ) (hz : ‖z‖ ≤ 1) (hL : 0 < L) :
    meanC ((shifted z hz).samples (Fin L)) average = z := by
  unfold average
  rw [← tensor_const,meanC_mul_left,meanC_sum]
  simp only [fun i => meanC_tensor_coord (fun _ : Fin L => shifted z hz) node i,
    shifted_mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast hL.ne') _

lemma average_second (z : ℂ) (hz : ‖z‖ ≤ 1) (hL : 0 < L) :
    ((shifted z hz).samples (Fin L)).E (fun y => ‖average y‖^2) =
      ‖z‖^2 + 8/(L:ℝ) := by
  have hh := meanC_diag (fun _ : Fin L => shifted z hz) node (fun _ => z) 8
    (fun _ => shifted_mean _ _) (fun _ => shifted_second _ _)
  apply Complex.ofReal_injective
  rw [← meanC_abs,← tensor_const]
  unfold average
  simp only [star_mul',star_inv₀,star_natCast,star_sum]
  simp_rw [mul_mul_mul_comm ((L:ℂ)⁻¹) _ ((L:ℂ)⁻¹),meanC_mul_left]
  simp only [sum_mul,mul_sum]
  rw [meanC_sum]
  simp_rw [meanC_sum]
  simp_rw [hh]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_natCast]
  have hp : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

abbrev Ball (I : Type) [Fintype I] := {x : I → ℂ // cnorm x ≤ 1}

abbrev Cloud (I : Type) (L : ℕ) := I → Fin L → Fin 5

def point (y : Cloud I L) (i : I) := average (y i)

omit [DecidableEq I] in
lemma ball_le (x : Ball I) (i : I) : ‖x.val i‖ ≤ 1 :=
  (cnorm_coord _ _).trans x.property

def tilt (L : ℕ) (x : Ball I) : Law (Cloud I L) :=
  tensor (fun i => (shifted (x.val i) (ball_le x i)).samples (Fin L))

def base (I : Type) [Fintype I] [DecidableEq I] (L : ℕ) : Law (Cloud I L) :=
  tensor (fun _ => neutral.samples (Fin L))

lemma full_base (x : Cloud I L) : 0 < base I L x :=
  (tensor_pos_iff _ _).mpr (fun _ => full_samples neutral neutral_full _)

lemma tilt_mean (x : Ball I) (hL : 0 < L) (i : I) :
    meanC (tilt L x) (fun z => point z i) = x.val i := by
  unfold point tilt
  rw [meanC_tensor_coord _ average i]
  exact average_mean _ _ hL

lemma tilt_diag (x : Ball I) (hL : 0 < L) (i j : I) :
    meanC (tilt L x) (fun z => point z i * star (point z j)) =
      x.val i * star (x.val j) + if i = j then ((8/(L:ℝ):ℝ):ℂ) else 0 :=
  meanC_diag (fun i => (shifted (x.val i) (ball_le x i)).samples (Fin L)) average x.val _
    (fun _ => average_mean _ _ hL) (fun _ => average_second _ _ hL) i j

lemma cost_tilt (x : Ball I) (L : ℕ) :
    cost (tilt L x) (base I L) ≤ exp L := by
  rw [tilt,base,cost_tensor]
  simp_rw [cost_samples,Fintype.card_fin]
  refine (Finset.prod_le_prod₀ (s := univ) (fun i _ => pow_nonneg (cost_nn (shifted (x.val i) (ball_le _ _)) neutral) L)
    (fun i _ => pow_le_pow_left₀ (cost_nn _ _) (shifted_cost (x.val i) (ball_le _ _)) L)).trans ?_
  rw [prod_pow,← exp_sum,← cnorm_sq,← exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (cnorm_nn _) x.property))

end LogRank.TangentArity.Transport

