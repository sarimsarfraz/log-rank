module
public import LogRank.SongZhang.OverlapSpec
public import LogRank.SongZhang.Inverse

/-! Finite minimum-norm Gaussian interpolation, including at repeated or dependent points. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]

def features (z : X → ι → ℝ) (a : ℝ) : Mat X :=
  root (gauss_psd z (le_max_left 0 a))

omit [DecidableEq ι] in
lemma feat_symm (z : X → ι → ℝ) (a : ℝ) :
    (features z a)ᵀ = features z a := root_symm _

omit [DecidableEq ι] in
lemma feat_gram (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    features z a * (features z a)ᵀ = gauss z a := by
  rw [feat_symm,features,root_mul,max_eq_right ha]

omit [DecidableEq ι] in
lemma feat_dot (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (x y : X) :
    features z a x ⬝ᵥ features z a y = gauss z a x y :=
  congrFun (congrFun (feat_gram z ha) x) y

structure Points (X ι : Type) [Fintype ι] [DecidableEq ι] where
  s : X → ι → ℝ
  unit : ∀ x, s x ⬝ᵥ s x = 1
  W : Mat ι
  pd : W.PosDef
  wide : Dom 1 W

namespace Points
variable (p : Points X ι)

def z (x : X) : ι → ℝ := (1/2:ℝ) • (root p.pd.posSemidef *ᵥ p.s x)

def diff (x y : X) : ι → ℝ := (1/2:ℝ) • (p.s x - p.s y)

omit [Fintype X] [DecidableEq X] in
lemma z_diff (x y : X) : p.z x - p.z y = root p.pd.posSemidef *ᵥ p.diff x y := by
  rw [z,z,diff,mulVec_smul,mulVec_sub,smul_sub]

omit [Fintype X] [DecidableEq X] in
lemma z_sq (x : X) : p.z x ⬝ᵥ p.z x = quad p.W (p.s x) / 4 := by
  rw [z,dot_scale,← quad_gram,root_gram]
  ring

def L (i : X) (a : ℝ) : Matrix X ι ℝ :=
  Matrix.of fun h j => gauss p.z a h i * p.s h j

def J (i : X) (a : ℝ) : Matrix X ι ℝ := back (features p.z a) * p.L i a

omit [Fintype X] [DecidableEq X] in
lemma L_apply (i : X) (a : ℝ) (h : X) (j : ι) :
    p.L i a h j = gauss p.z a h i * p.s h j := rfl

omit [Fintype X] [DecidableEq X] in
lemma L_mv (i : X) (a : ℝ) (v : ι → ℝ) (h : X) :
    (p.L i a *ᵥ v) h = gauss p.z a h i * (p.s h ⬝ᵥ v) := by
  change (∑ j, p.L i a h j * v j) = _
  simp only [L_apply,dotProduct,Finset.mul_sum,mul_assoc]

omit [Fintype X] [DecidableEq X] in
lemma s_decomp (i h : X) (v : ι → ℝ) :
    p.s h ⬝ᵥ v = p.s i ⬝ᵥ v + 2 * ((p.z h - p.z i) ⬝ᵥ ((root p.pd.posSemidef)⁻¹ *ᵥ v)) := by
  rw [z_diff,mv_dot,inv_symm (root_pd p.pd),mulVec_mulVec,left_inv (root_pd p.pd),one_mulVec,
    diff,smul_dotProduct,smul_eq_mul,sub_dotProduct]
  ring

omit [Fintype X] [DecidableEq X] in
lemma inv_small : Small ((root p.pd.posSemidef)⁻¹) := by
  intro v
  have h := p.wide.inverse PosDef.one p.pd v
  rw [← quad_gram,inv_root_gram p.pd]
  simpa only [Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Mat ι)),quad_one] using h

lemma L_bound (i : X) {a : ℝ} (ha : 2 ≤ a) (u : ι → ℝ) (v : X → ℝ) :
    (v ⬝ᵥ (p.L i a *ᵥ u))^2 ≤
      (4 * (u ⬝ᵥ u)) * (((features p.z a)ᵀ *ᵥ v) ⬝ᵥ ((features p.z a)ᵀ *ᵥ v)) := by
  have ha' : 0 ≤ a := by linarith
  let w := fun h => p.z h - p.z i
  let c := fun h => env w a h * v h
  let r := (root p.pd.posSemidef)⁻¹ *ᵥ u
  let t := ∑ h, c h • w h
  let m := ∑ h, c h
  have hq : m^2 + a * (t ⬝ᵥ t) ≤ quad (gauss p.z a) v := by
    have h := const_linear w ha' (fun _ => 1) v
    simp only [one_mul] at h
    have e : mask (fun _ => 1) (gauss w a) = gauss p.z a := by
      ext
      rw [mask_apply,one_mul,mul_one,show gauss w a = gauss p.z a from gauss_shift _ _ _]
    rw [e] at h
    exact h
  have he : v ⬝ᵥ (p.L i a *ᵥ u) = m * (p.s i ⬝ᵥ u) + 2 * (t ⬝ᵥ r) := by
    simp only [m,t,sum_dotProduct,smul_dotProduct,smul_eq_mul,Finset.sum_mul,
      Finset.mul_sum,← sum_add_distrib]
    rw [dotProduct]
    refine sum_congr rfl fun h _ => ?_
    rw [L_mv,p.s_decomp i h]
    simp only [c,w,r,env,gauss_apply]
    ring
  have hs := dot_cs (p.s i) u
  rw [p.unit,one_mul] at hs
  have ht : (t ⬝ᵥ r)^2 ≤ (t ⬝ᵥ t) * (u ⬝ᵥ u) :=
    (dot_cs _ _).trans (mul_le_mul_of_nonneg_left (p.inv_small u) (dot_nn _))
  rw [he,← quad_gram,transpose_transpose,feat_gram p.z ha']
  calc
    _ ≤ 2*m^2*(p.s i ⬝ᵥ u)^2 + 8*(t ⬝ᵥ r)^2 := by
      nlinarith [sq_nonneg (m * (p.s i ⬝ᵥ u) - 2 * (t ⬝ᵥ r))]
    _ ≤ 4*(u ⬝ᵥ u)*(m^2+a*(t ⬝ᵥ t)) := by
      have h1 := mul_le_mul_of_nonneg_left hs (sq_nonneg m)
      have h2 := mul_le_mul_of_nonneg_right ha (mul_nonneg (dot_nn t) (dot_nn u))
      linarith [mul_nonneg (sq_nonneg m) (dot_nn u)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num) (dot_nn _))

lemma J_est (i : X) {a : ℝ} (ha : 2 ≤ a) (u : ι → ℝ) :
    features p.z a *ᵥ (p.J i a *ᵥ u) = p.L i a *ᵥ u ∧
    (p.J i a *ᵥ u) ⬝ᵥ (p.J i a *ᵥ u) ≤ 4 * (u ⬝ᵥ u) := by
  rw [J,← mulVec_mulVec]
  exact solve_bound _ (mul_nonneg (by norm_num) (dot_nn _)) (p.L_bound i ha u)

lemma interpolate (i : X) {a : ℝ} (ha : 2 ≤ a) :
    features p.z a * p.J i a = p.L i a := by
  ext x j
  have h := (p.J_est i ha (Pi.single j 1)).1
  rw [mulVec_mulVec,mulVec_single,mulVec_single] at h
  simpa only [MulOpposite.op_one,one_smul,col_apply] using congrFun h x

lemma J_bound (i : X) {a : ℝ} (ha : 2 ≤ a) :
    Dom ((p.J i a)ᵀ * p.J i a) ((4:ℝ) • (1 : Mat ι)) := by
  intro u
  rw [quad_gram,quad_smul,quad_one]
  exact (p.J_est i ha u).2

lemma J_lower (i : X) {a : ℝ} (ha : 2 ≤ a) :
    Dom (projector (p.s i)) ((p.J i a)ᵀ * p.J i a) := by
  intro u
  have h := congrFun (p.J_est i ha u).1 i
  rw [L_mv,gauss_self,one_mul] at h
  have t := dot_cs (features p.z a i) (p.J i a *ᵥ u)
  rw [feat_dot _ (by linarith : 0 ≤ a),gauss_self,one_mul] at t
  rw [quad_gram,quad_projector,← h]
  exact t

end Points
end LogRank.SongZhang.Gram
