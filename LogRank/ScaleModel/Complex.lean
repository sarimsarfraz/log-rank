module
public import LogRank.ScaleModel.Compression
public import LogRank.ScaleTransfer.Operators

/-! Complex operator norms and real coordinate maps. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {U H Z V I : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V] [Fintype I]
  {P R D : ℝ}

structure COp (A : Matrix Z U ℂ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  apply : ∀ v, cnorm (A *ᵥ v) ≤ a * cnorm v

lemma Op.lift {A : Matrix Z U ℝ} (h : Op A R) :
    COp (A.map Complex.ofReal) R := ⟨h.nn, boundC h.bound h.nn⟩

namespace COp

variable {A B : Matrix Z U ℂ}

lemma eval (h : COp A R) {v : U → ℂ} (hv : cnorm v ≤ P) : cnorm (A *ᵥ v) ≤ R*P :=
  (h.apply v).trans (mul_le_mul_of_nonneg_left hv h.nn)

lemma mono (h : COp A R) (hp : R ≤ P) : COp A P :=
  ⟨h.nn.trans hp, fun v => (h.apply v).trans (mul_le_mul_of_nonneg_right hp (cnorm_nn _))⟩

lemma comp (h : COp A R) {C : Matrix U V ℂ} (g : COp C D) : COp (A*C) (R*D) := by
  refine ⟨mul_nonneg h.nn g.nn, fun v => ?_⟩
  rw [← mulVec_mulVec, mul_assoc]
  exact h.eval (g.apply v)

lemma smul (h : COp A R) (c : ℂ) : COp (c • A) (‖c‖ * R) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nn, fun v => ?_⟩
  rw [smul_mulVec, cnorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.apply v) (norm_nonneg _)

lemma scale (h : COp A R) (hc : 0 ≤ D) : COp ((D:ℂ) • A) (D * R) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] using h.smul D

lemma add (h : COp A R) (g : COp B D) : COp (A+B) (R+D) := by
  refine ⟨add_nonneg h.nn g.nn, fun v => ?_⟩
  rw [add_mulVec, add_mul]
  exact (cnorm_add _ _).trans (add_le_add (h.apply v) (g.apply v))

lemma sub (h : COp A R) (g : COp B D) : COp (A-B) (R+D) := by
  refine ⟨add_nonneg h.nn g.nn, fun v => ?_⟩
  rw [sub_mulVec, add_mul]
  exact (cnorm_sub _ _).trans (add_le_add (h.apply v) (g.apply v))

lemma zero (U Z : Type) [Fintype U] [Fintype Z] : COp (0 : Matrix Z U ℂ) 0 :=
  ⟨le_rfl, fun _ => by simp [cnorm_zero]⟩

lemma one (U : Type) [Fintype U] [DecidableEq U] : COp (1 : Matrix U U ℂ) 1 :=
  ⟨zero_le_one, fun _ => by simp⟩

lemma square (h : COp A R) (v : U → ℂ) :
    cnorm (A *ᵥ v)^2 ≤ R^2 * cnorm v^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (cnorm_nn _) (h.apply v) _

lemma transpose (h : COp A R) : COp Aᵀ R := by
  refine ⟨h.nn, fun v => cnorm_dual_bound ?_⟩
  intro w hw
  rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  exact (cs _ _).trans (mul_le_mul_of_nonneg_right
    ((h.apply _).trans (mul_le_of_le_one_right h.nn hw)) (cnorm_nn _))

end COp

abbrev RealSpace (U : Type) := U ⊕ U

def encode (z : U → ℂ) : RealSpace U → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

def decode (U : Type) : Matrix U (RealSpace U) ℂ :=
  ((push (Sum.inl : U → RealSpace U))ᵀ).map Complex.ofReal +
    Complex.I • ((push (Sum.inr : U → RealSpace U))ᵀ).map Complex.ofReal

lemma decode_apply (w : RealSpace U → ℝ) (i : U) :
    (decode U *ᵥ lift w) i = (w (.inl i) : ℂ) + Complex.I * w (.inr i) := by
  rw [decode, add_mulVec, smul_mulVec, mul_lift, mul_lift]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift, push_tr_apply]

lemma decode_encode (z : U → ℂ) : decode U *ᵥ lift (encode z) = z := by
  funext i
  rw [decode_apply]
  simp [encode, mul_comm Complex.I]

lemma encode_norm (z : U → ℂ) : vnorm (encode z) = cnorm z := by
  refine (sq_eq_sq₀ (vnorm_nn _) (cnorm_nn _)).mp ?_
  simp only [cnorm_parts, vnorm_sq, dot_sq, RealSpace, Fintype.sum_sum_type, encode,
    Sum.elim_inl, Sum.elim_inr]

lemma decode_op (U : Type) [Fintype U] : COp (decode U) 2 := by
  unfold decode
  apply COp.mono ((Op.push Sum.inl_injective).transpose.lift.add
    ((Op.push Sum.inr_injective).transpose.lift.smul _))
  norm_num

def blockReal (A : Matrix Z U ℂ) : Matrix (RealSpace Z) U ℝ :=
  Matrix.of fun i j => encode (A.col j) i

omit [Fintype Z] in
lemma blockReal_apply (A : Matrix Z U ℂ) (v : U → ℝ) :
    blockReal A *ᵥ v = encode (A *ᵥ lift v) := by
  funext i
  cases i <;> simp [blockReal, encode, mulVec_apply, dotProduct, lift, Complex.re_sum, Complex.im_sum]

lemma COp.real {A : Matrix Z U ℂ} (h : COp A R) :
    Op (blockReal A) R := by
  refine ⟨h.nn, fun v => ?_⟩
  rw [blockReal_apply, encode_norm, ← cnorm_lift]
  exact h.apply _

def realMap (A : Matrix Z U ℂ) : Matrix (RealSpace Z) (RealSpace U) ℝ :=
  blockReal (A * decode U)

omit [Fintype Z] in
lemma realMap_apply (A : Matrix Z U ℂ) (v : U → ℂ) :
    realMap A *ᵥ encode v = encode (A *ᵥ v) := by
  rw [realMap, blockReal_apply, ← mulVec_mulVec, decode_encode]

lemma encode_decode (v : RealSpace U → ℝ) : encode (decode U *ᵥ lift v) = v := by
  funext i
  cases i <;> simp [encode, decode_apply]

lemma COp.realMap {A : Matrix Z U ℂ} (h : COp A R) :
    Op (ScaleModel.realMap A) R := by
  refine ⟨h.nn, fun v => ?_⟩
  have hv := h.apply (decode U *ᵥ lift v)
  rw [← encode_norm, ← encode_norm (decode U *ᵥ _), ← realMap_apply, encode_decode] at hv
  exact hv

end LogRank.ScaleModel
