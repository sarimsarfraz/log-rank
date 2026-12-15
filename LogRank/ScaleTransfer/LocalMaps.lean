module

public import LogRank.ScaleTransfer.RealParts

/-!
# The first list of local maps

The observations act on each coordinate by an arbitrary linear map,
followed by the common product filter. A numerical reserve accounts
for the cost of a repeated dual atom.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {b : ℕ}
  {N : Gauge (∀ i, W i)} {A : I → Matrix (∀ i, W i) H ℝ}
  {V : Mat (Fin b → ∀ i, W i)} {F M R d : ℝ}

lemma ProductFilter.threshold (h : ProductFilter N M b V) (hd : 0 < d)
    {z : (∀ i, W i) → ℝ} (hz : vnorm z ≤ (64*d)*(M-1))
    (ht : Tests N (lift z) d) :
    vnorm (V *ᵥ powR b z) ≤ (1024*d)^b := by
  have hpos : 0 < 64*d := by positivity
  have hzs : vnorm ((64*d)⁻¹ • z) ≤ M-1 := by
    rwa [vnorm_scale,abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos]
  have hts : Tests N (lift ((64*d)⁻¹ • z)) (1/64) := by
    rw [lift_smul]
    refine (ht.scale _).mono ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos]
    linarith
  have ht' := h.test _ hzs hts
  rw [powR_smul,mulVec_smul,vnorm_scale,abs_of_pos (by positivity),inv_pow,
    inv_mul_le_iff₀ (pow_pos hpos _),← mul_pow,show (64*d)*16 = 1024*d by ring] at ht'
  exact ht'

lemma ProductFilter.pullback (h : ProductFilter N M b V)
    {w : ∀ i, W i → ℂ} (hw : N.admC (product w)) :
    ∃ u, cnorm u ≤ 2 ∧ ∀ y, opC V (pw b y) ⬝ᵥ u = (y ⬝ᵥ product w)^b := by
  obtain ⟨u,hu,he⟩ := h.source w hw
  exact ⟨u,hu,fun y => by rw [opC_dot,he,dot_pw]⟩

def firstTests (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ)
    (x : H → ℝ) (r : ℝ) : Prop :=
  ∀ i, Tests N (lift (A i *ᵥ x)) r

def firstAtoms (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ)
    (F : ℝ) : Set (H → ℂ) :=
  {x | ∃ i w a, N.admC (product w) ∧ ‖a‖ = 1 ∧
    x = (a * ((F/4096:ℝ):ℂ)) • adj (A i) (product w)}

def firstList (A : I → Matrix (∀ i, W i) H ℝ)
    (V : Mat (Fin b → ∀ i, W i)) (F : ℝ) : Gauge (Fin b → H) where
  J := I
  E _ := Fin b → ∀ i, W i
  B i := (F/1024)^b • (V * powM b (A i))

omit [Fintype H] [Fintype I] in
lemma first_phases (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ) (F : ℝ) :
    HasPhases (firstAtoms N A F) := by
  rintro _ ⟨i,w,a,hw,ha,rfl⟩ c hc
  exact ⟨i,w,c*a,hw,by rw [norm_mul,hc,ha,one_mul],by rw [smul_smul,mul_assoc]⟩

lemma first_bound (h : ProductFilter N M b V) (hb : 0 < b)
    (hf : 1 ≤ F) (hr : 1 ≤ R) (hm : F*R ≤ M) (ha : ∀ i, Bound (A i) R) :
    LocalBound (firstList A V F) (firstAtoms N A F) M := by
  have hF : 0 < F := by linarith only [hf]
  have hR : 0 < R := by linarith only [hr]
  rintro _ ⟨i,w,a,hw,hpa,rfl⟩
  constructor
  · rw [cnorm_smul,norm_mul,hpa,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact (mul_le_mul (by linarith only [hF] : F/4096 ≤ F)
      ((bound_adj (ha i) hR.le _).trans (mul_le_of_le_one_right hR.le hw.1))
      (cnorm_nn _) hF.le).trans hm
  obtain ⟨u,hu,he⟩ := h.pullback hw
  refine ⟨(1/4)^b * 2,⟨i,(a/4)^b • u,?_,?_⟩,?_⟩
  · change cnorm ((a/4)^b • u) ≤ _
    rw [cnorm_smul,norm_pow,norm_div,hpa,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  · intro v
    change opC ((F/1024)^b • (V * powM b (A i))) (pw b v) ⬝ᵥ ((a/4)^b • u) = _
    rw [opC_scale,opC_mul,opC_powM,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,he,dotProduct_smul,smul_eq_mul,dot_adj,
      Complex.ofReal_pow,← mul_pow,← mul_pow]
    apply congrArg (· ^ b)
    simp only [Complex.ofReal_div,Complex.ofReal_ofNat,opC]
    ring
  rw [← mul_assoc,← mul_pow]
  have he' : (2*(1/4:ℝ))^b ≤ 2*(1/4:ℝ) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb).trans_eq (pow_one _)
  linarith only [he']

lemma first_small (h : ProductFilter N M b V)
    (hf : 1 ≤ F) (hr : 1 ≤ R) (hm : F*R ≤ M-1) (ha : ∀ i, Bound (A i) R)
    {x : H → ℝ} (hx : vnorm x ≤ 1) (ht : firstTests N A x (1/F)) :
    ∀ i : (firstList A V F).J, cnorm (opC ((firstList A V F).B i) (pw b (lift x))) ≤ 1 := by
  have hF : 0 < F := by linarith only [hf]
  have hR : 0 < R := by linarith only [hr]
  have hh : ∀ i : I, vnorm (((F/1024)^b • (V * powM b (A i))) *ᵥ powR b x) ≤ 1 := by
    intro i
    have hb : vnorm (A i *ᵥ x) ≤ (64*(1/F))*(M-1) := by
      refine ((ha i x).trans (mul_le_of_le_one_right hR.le hx)).trans ?_
      field_simp
      nlinarith only [hm,mul_pos hF hR]
    rw [smul_mulVec,vnorm_scale,abs_of_pos (by positivity),← mulVec_mulVec,powM_mul]
    refine (mul_le_mul_of_nonneg_left (h.threshold (by positivity) hb (ht i))
      (by positivity)).trans ?_
    rw [← mul_pow,show F/1024 * (1024 * (1/F)) = 1 by field_simp,one_pow]
  intro i
  rw [← lift_pow,opC_lift,cnorm_lift]
  exact hh i

end LogRank.ScaleTransfer.Coord
