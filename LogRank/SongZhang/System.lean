module
public import LogRank.SongZhang.FirstTrace
public import LogRank.SongZhang.Anchor

/-! Geometry of the selected margin in singular coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]

structure System (X Y ι : Type) [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι] where
  μ : Law X
  ν : Law Y
  u : X → ι → ℝ
  v : Y → ι → ℝ
  σ : ι → ℝ
  Q : State ι
  hd : 0 < Fintype.card ι
  hs : ∀ i, 0 < σ i
  hn : ∑ i, (σ i)^2 = 1
  hu : White μ u
  hv : White ν v
  sign : ∀ x y, (point σ u x ⬝ᵥ v y)^2 = 1

namespace System
variable (s : System X Y ι)

def d (_s : System X Y ι) : ℝ := Fintype.card ι

lemma dpos : 0 < s.d := by unfold d; exact_mod_cast s.hd

lemma done : 1 ≤ s.d := by
  unfold d
  exact_mod_cast s.hd

def R : Mat ι := diagInv s.σ * diagInv s.σ

def weight : Mat ι := diagInv s.σ * s.Q.A * diagInv s.σ

def W : Mat ι := 1 + s.weight + s.d⁻¹ • s.R

lemma s_bound (i : ι) : s.σ i ≤ 1 := by
  have h := (single_le_sum (s := univ) (f := fun i => (s.σ i)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq s.hn
  nlinarith

lemma diag_bound (i : ι) : 1 ≤ (s.σ i)⁻¹ := by
  rw [one_le_inv₀ (s.hs i)]
  exact s.s_bound _

lemma Rwide : Dom 1 s.R := by
  apply Dom.of_psd
  rw [R,diagInv,diagonal_mul_diagonal,← diagonal_one,diagonal_sub,
    posSemidef_diagonal_iff]
  exact fun i => sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (s.diag_bound i) (s.diag_bound i))

lemma Rpd : s.R.PosDef := by
  have h := s.Rwide.psd (by rw [transpose_one]) (by
    rw [R,transpose_mul,diagInv,diagonal_transpose])
  simpa only [add_sub_cancel] using (PosDef.one.add_posSemidef h)

lemma Wpsd : s.weight.PosSemidef := by
  simpa only [weight,diagInv,diagonal_transpose] using psd_compress s.Q.psd (diagInv s.σ)

lemma Rpsd : (s.d⁻¹ • s.R).PosSemidef :=
  s.Rpd.posSemidef.smul (inv_nonneg.mpr s.dpos.le)

lemma Wpd : s.W.PosDef :=
  (PosDef.one.add_posSemidef s.Wpsd).add_posSemidef s.Rpsd

lemma Wwide : Dom 1 s.W := by
  intro v
  rw [W,quad_plus,quad_plus]
  linarith [quad_nonneg s.Wpsd v,quad_nonneg s.Rpsd v]

lemma weight_le : Dom s.weight s.W := by
  intro v
  rw [W,quad_plus,quad_plus,quad_one]
  linarith [dot_nn v,quad_nonneg s.Rpsd v]

lemma R_le : Dom s.R (s.d • s.W) := by
  intro v
  rw [quad_smul,W,quad_plus,quad_plus,quad_smul,quad_one]
  have h := mul_nonneg s.dpos.le (add_nonneg (dot_nn v) (quad_nonneg s.Wpsd v))
  rw [mul_add,← mul_assoc s.d s.d⁻¹,mul_inv_cancel₀ s.dpos.ne',one_mul]
  exact le_add_of_nonneg_left h

lemma unit (x : X) : point s.σ s.u x ⬝ᵥ point s.σ s.u x = 1 := by
  rw [← white_quad s.hv]
  simp only [s.sign,Law.E_const]

def geometry : Points X ι where
  s := point s.σ s.u
  unit := s.unit
  W := s.W
  pd := s.Wpd
  wide := s.Wwide

lemma avg_energy :
    s.μ.E (fun x => quad s.W (point s.σ s.u x)) = 3 := by
  let D := diagonal s.σ
  have e (x : X) : point s.σ s.u x = D *ᵥ s.u x := funext fun i =>
    (mulVec_diagonal _ _ _).symm
  have ed : D * diagInv s.σ = 1 := by
    rw [show D = diagonal s.σ by rfl,diagInv,diagonal_mul_diagonal,← diagonal_one]
    exact congrArg _ (funext fun i => mul_inv_cancel₀ (s.hs i).ne')
  have de : diagInv s.σ * D = 1 := by
    rw [show D = diagonal s.σ by rfl,diagInv,diagonal_mul_diagonal,← diagonal_one]
    exact congrArg _ (funext fun i => inv_mul_cancel₀ (s.hs i).ne')
  have ee : Dᵀ = D := diagonal_transpose _
  have ew : D * s.weight * D = s.Q.A := by
    rw [weight,← Matrix.mul_assoc,← Matrix.mul_assoc,ed,Matrix.one_mul,
      Matrix.mul_assoc,de,Matrix.mul_one]
  have er : D * s.R * D = 1 := by
    rw [R,← Matrix.mul_assoc,ed,Matrix.one_mul,de]
  have en : (D * D).trace = 1 := by
    unfold D
    rw [diagonal_mul_diagonal,trace_diagonal]
    simpa only [sq] using s.hn
  simp only [e,← quad_compress,white_trace s.hu]
  rw [ee,W,Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.smul_mul,ew,er,trace_add,trace_add,trace_smul,smul_eq_mul,
    s.Q.tr,en,trace_one]
  change 1+1+s.d⁻¹*s.d = 3
  rw [inv_mul_cancel₀ s.dpos.ne']
  norm_num

def good (w : ℝ) (x : X) : Prop :=
  ¬Bad s.u s.σ (4*w) s.Q x ∧ quad s.W (point s.σ s.u x) ≤ 17

lemma good_mass {w : ℝ} (h : s.μ.prob (Bad s.u s.σ (4*w) s.Q) ≤ 1/4) :
    1/2 ≤ s.μ.prob (s.good w) := by
  let B := Bad s.u s.σ (4*w) s.Q
  have h₀ : 17 ≤ s.μ.E (fun x =>
      17 * (if B x then 1 else 0) + 17 * (if s.good w x then 1 else 0) +
      quad s.W (point s.σ s.u x)) := by
    refine s.μ.le_E_of_forall_le fun x _ => ?_
    have hp := quad_nonneg s.Wpd.posSemidef (point s.σ s.u x)
    by_cases hb : B x
    · rw [ite_eq_left hb]
      split <;> linarith
    rw [ite_eq_right hb]
    by_cases hg : s.good w x
    · rw [ite_eq_left hg]
      linarith
    have ht : 17 < quad s.W (point s.σ s.u x) := not_le.mp fun hx => hg ⟨hb,hx⟩
    rw [ite_eq_right hg]
    linarith
  rw [Law.E_add,Law.E_add,Law.E_mul_left,Law.E_mul_left,← Law.prob_E,← Law.prob_E,
    avg_energy] at h₀
  change s.μ.prob B ≤ 1/4 at h
  linarith

lemma difference_eq (x : X) : s.geometry.diff x = difference s.σ s.u x := by
  ext y i
  change (1/2:ℝ) * (point s.σ s.u x i - point s.σ s.u y i) = _
  rw [difference]
  ring

lemma binary (x t : X) (y : Y) :
    s.geometry.diff x t ⬝ᵥ ((s.geometry.s x ⬝ᵥ s.v y) • s.v y) = 0 ∨
      s.geometry.diff x t ⬝ᵥ ((s.geometry.s x ⬝ᵥ s.v y) • s.v y) = 1 := by
  rw [Points.diff,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sub_dotProduct]
  simp only [geometry]
  rcases sq_eq_one_iff.mp (s.sign x y) with h|h <;>
    rcases sq_eq_one_iff.mp (s.sign t y) with g|g <;> norm_num [h,g]

end System
end LogRank.SongZhang.Gram
