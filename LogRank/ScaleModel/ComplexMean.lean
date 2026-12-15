module
public import LogRank.ScaleModel.PairSpread
public import LogRank.ScaleModel.TensorGauge
public import LogRank.ScaleTransfer.Variation

/-! Pairings with real inputs and complex witness means. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {X Z V U H : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype U] [Fintype H]
  {μ : Law X} {R P : ℝ}

/-- Bounded complex fields, only on the support of the active law. -/
def CBdd (μ : Law X) (u : X → U → ℂ) (R : ℝ) :=
  ∀ x, 0 < μ x → cnorm (u x) ≤ R

lemma CBdd.shift {u : X → U → ℂ} {ν : Law X} {c : ℝ}
    (h : CBdd μ u R) (g : Shift μ ν c) : CBdd ν u R :=
  fun x hx => h x (g.support hx)

lemma CBdd.encode {u : X → U → ℂ} (h : CBdd μ u R) :
    Bdd μ (fun x => ScaleModel.encode (u x)) R := by
  intro x hx
  rw [encode_norm]
  exact h x hx

omit [Fintype U] in
lemma cmean_sum (μ : Law X) (f : X → U → ℂ) :
    cmean μ f = ∑ x, (μ x:ℂ) • f x := by
  funext i
  simp [cmean]

omit [Fintype U] in
lemma encode_cmean (μ : Law X) (f : X → U → ℂ) :
    encode (cmean μ f) = mean μ (fun x => encode (f x)) := by
  funext i
  cases i <;> simp [encode, cmean, mean, Complex.re_sum, Complex.im_sum]

lemma CBdd.mean {f : X → U → ℂ} (h : CBdd μ f R) : cnorm (cmean μ f) ≤ R := by
  rw [← encode_norm, encode_cmean]
  exact h.encode.mean

omit [Fintype Z] in
lemma cmean_map (μ : Law X) (A : Matrix Z U ℂ) (f : X → U → ℂ) :
    A *ᵥ cmean μ f = cmean μ (fun x => A *ᵥ f x) := by
  rw [cmean_sum,cmean_sum,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

omit [Fintype H] [Fintype Z] in
lemma cslice_mean (μ : Law X) (A : Matrix Z (U × H) ℝ) (f : X → U → ℂ) :
    cslice A (cmean μ f) = ∑ x, (μ x:ℂ) • cslice A (f x) := by
  ext i j
  simp only [cmean_sum,cslice_entry,dotProduct_sum,dotProduct_smul,Matrix.sum_apply,
    Matrix.smul_apply]

lemma cslice_mean_op {A : Matrix Z (U × H) ℝ} {f : X → U → ℂ}
    (hp : 0 ≤ P) (h : ∀ x, 0 < μ x → COp (cslice A (f x)) P) :
    COp (cslice A (cmean μ f)) P := by
  refine ⟨hp,fun v => ?_⟩
  rw [cslice_mean,Matrix.sum_mulVec]
  simp only [smul_mulVec,← cmean_sum]
  exact CBdd.mean (fun x hx => (h x hx).apply v)

/-- Real output coordinates of a complex-linear map. -/
def realPart (A : Matrix Z U ℂ) : Matrix Z (RealSpace U) ℝ :=
  (push (Sum.inl : Z → RealSpace Z))ᵀ * realMap A

lemma realPart_apply (A : Matrix Z U ℂ) (u : U → ℂ) :
    realPart A *ᵥ encode u = fun z => ((A *ᵥ u) z).re := by
  rw [realPart,← mulVec_mulVec,realMap_apply]
  funext z
  rw [push_tr_apply]
  rfl

lemma COp.realPart {A : Matrix Z U ℂ} (h : COp A R) :
    Op (ScaleModel.realPart A) R :=
  (Op.push Sum.inl_injective).transpose.on_left h.realMap

lemma realPart_dot (A : Matrix Z U ℂ) (u : U → ℂ) (z : Z → ℝ) :
    z ⬝ᵥ (realPart A *ᵥ encode u) = (lift z ⬝ᵥ (A *ᵥ u)).re := by
  rw [realPart_apply]
  simp [dotProduct,Complex.re_sum,lift]

def cE (μ : Law X) (f : X → ℂ) : ℂ :=
  ∑ x, (μ x:ℂ) * f x

lemma cE_real (μ : Law X) (f : X → ℂ) :
    (cE μ f).re = μ.E (fun x => (f x).re) := by
  simp [cE,Law.E,Complex.re_sum]

lemma cE_scale (μ : Law X) (a : ℂ) (f : X → ℂ) :
    cE μ (fun x => a * f x) = a * cE μ f := by
  simp only [cE,Finset.mul_sum,mul_left_comm a]

lemma real_phase {A : Matrix Z U ℂ} (h : COp A R) (μ : Law X)
    (z : X → Z → ℝ) (f : X → U → ℂ) :
    ∃ B : Matrix Z (RealSpace U) ℝ, Op B R ∧
      ‖cE μ (fun x => lift (z x) ⬝ᵥ (A *ᵥ f x))‖ =
      μ.E (fun x => z x ⬝ᵥ (B *ᵥ encode (f x))) := by
  obtain ⟨a,ha,he⟩ := scale_phase (cE μ (fun x => lift (z x) ⬝ᵥ (A *ᵥ f x)))
  refine ⟨realPart (a • A),by simpa only [ha,one_mul] using (h.smul a).realPart,?_⟩
  simp only [realPart_dot,smul_mulVec,dotProduct_smul,smul_eq_mul,← cE_real,cE_scale,
    he,Complex.ofReal_re]

def bilinear (A : Matrix Z (U × H) ℝ) :
    Matrix (RealSpace Z) (RealSpace U × RealSpace H) ℝ :=
  blockReal (A.map Complex.ofReal * (decode U ⊗ₖ decode H))

lemma Op.bilinear {A : Matrix Z (U × H) ℝ} (h : Op A R) :
    Op (ScaleModel.bilinear A) (R*4) := by
  simpa only [ScaleModel.bilinear, show (2:ℝ)*2 = 4 by norm_num] using
    (h.lift.comp ((decode_op U).kron (decode_op H))).real

omit [Fintype Z] in
lemma bilinear_apply (A : Matrix Z (U × H) ℝ) (u : U → ℂ) (v : H → ℂ) :
    bilinear A *ᵥ prodVec (encode u) (encode v) = encode (cslice A u *ᵥ v) := by
  rw [bilinear,blockReal_apply,← mulVec_mulVec,lift_pair,kron_pair,decode_encode,
    decode_encode,cslice_apply]
  rfl

lemma cnorm_decode (w : RealSpace U → ℝ) :
    cnorm (decode U *ᵥ lift w) = vnorm w := by
  rw [← encode_norm,encode_decode]

end LogRank.ScaleModel
