module
public import LogRank.ScaleModel.ComplexMean

/-! Projection of one high witness against a centered, regular low group. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {X Z V U H I : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype U] [Fintype H]
  [Fintype I] {μ ν : Law X} {R P M t K δ c : ℝ}
  {A : Matrix Z (U × H) ℝ} {B : Matrix V (RealSpace Z) ℝ}
  {s : X → U → ℂ} {g : X → H → ℂ}

def response (A : Matrix Z (U × H) ℝ) (B : Matrix V (RealSpace Z) ℝ)
    (u : U → ℂ) (w : H → ℂ) : V → ℝ :=
  B *ᵥ encode (cslice A u *ᵥ w)

omit [Fintype V] in
lemma response_left (A : Matrix Z (U × H) ℝ) (B : Matrix V (RealSpace Z) ℝ)
    (u v : U → ℂ) (w : H → ℂ) :
    response A B (u-v) w = response A B u w - response A B v w := by
  rw [response,cslice_sub,Matrix.sub_mulVec,encode_sub,Matrix.mulVec_sub]
  rfl

omit [Fintype V] in
lemma response_right (A : Matrix Z (U × H) ℝ) (B : Matrix V (RealSpace Z) ℝ)
    (u : U → ℂ) (w y : H → ℂ) :
    response A B u (w-y) = response A B u w - response A B u y := by
  rw [response,Matrix.mulVec_sub,encode_sub,Matrix.mulVec_sub]
  rfl

lemma response_bound (ha : Op A R) (hb : Op B M) {u : U → ℂ} {w : H → ℂ}
    (hu : cnorm u ≤ P) (hw : cnorm w ≤ 1) : vnorm (response A B u w) ≤ M*(R*P) := by
  apply hb.eval
  rw [encode_norm]
  simpa only [mul_one] using ((ha.cslice u).mono
    (mul_le_mul_of_nonneg_left hu ha.nn)).eval hw

lemma response_stable (ha : Op A R) (hb : Op B M) (hg : CBdd ν g 1)
    (h : Stable μ K s) (hc : Shift μ ν c) (hc' : c ≤ K^(base/32)) :
    Bdd ν (fun x => response A B (s x - cmean μ s) (g x) -
      response A B (s x - cmean ν s) (g x)) (M*(R*K^(-(base/128)))) := by
  intro x hx
  dsimp only
  rw [← response_left, sub_sub_sub_cancel_left]
  apply response_bound ha hb _ (hg x hx)
  rw [← cnorm_neg, neg_sub]
  exact h ν (hc.mono hc').change

def projected (F : Matrix (RealSpace H) I ℝ) : Matrix H I ℂ :=
  decode H * F.map Complex.ofReal

lemma projected_op {F : Matrix (RealSpace H) I ℝ} (h : Op F 1) :
    COp (projected F) 2 := by
  simpa only [projected,mul_one] using (decode_op H).comp h.lift

lemma projected_apply (F : Matrix (RealSpace H) I ℝ) (w : I → ℝ) :
    encode (projected F *ᵥ lift w) = F *ᵥ w := by
  rw [projected,← mulVec_mulVec,mul_lift,encode_decode]

lemma projected_unit {F : Matrix (RealSpace H) I ℝ} (h : Op F 1) {w : I → ℝ}
    (hw : vnorm w ≤ 1) : cnorm (projected F *ᵥ lift w) ≤ 1 := by
  rw [← encode_norm,projected_apply]
  exact (h.eval hw).trans (by norm_num)


lemma projected_residual (F : Matrix (RealSpace H) I ℝ) (w : H → ℂ) :
    encode (w - projected F *ᵥ lift (Fᵀ *ᵥ encode w)) =
      (1 - F * Fᵀ) *ᵥ encode w := by
  rw [encode_sub,projected_apply,sub_mulVec,one_mulVec,mulVec_mulVec]

lemma spectral_split_eq [DecidableEq V] (μ : Law X) (f : X → V → ℝ) (hf : Bdd μ f 1)
    (ht : 0 < t) :
    ∃ (I : Type) (_ : Fintype I) (A : Matrix V I ℝ),
      (Fintype.card I : ℝ) ≤ t ∧ Op A 1 ∧ Op (1 - A * Aᵀ) 1 ∧
      Spread μ (fun x => (1 - A * Aᵀ) *ᵥ f x) t⁻¹ := by
  have hh := spectral_split μ f hf ht
  have eq : (fun a b : V => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq V) := Subsingleton.elim _ _
  rwa [eq] at hh

theorem project_response (ha : Op A R) (hb : Op B M) (hg : CBdd μ g 1)
    (ht : 0 < t) (hr : M*(R*4) ≤ P)
    (hp : PairError μ (fun x => encode (s x)) (RealSpace H) V t P δ) :
    ∃ (I : Type) (_ : Fintype I) (D : Matrix H I ℂ) (y : X → I → ℝ),
      (Fintype.card I:ℝ) ≤ t ∧ COp D 2 ∧ Bdd μ y 1 ∧
      CBdd μ (fun x => D *ᵥ lift (y x)) 1 ∧
      μ.E (fun x => vnorm (response A B (s x - cmean μ s) (g x) -
        response A B (s x - cmean μ s) (D *ᵥ lift (y x)))) ≤ δ := by
  obtain ⟨I,fi,F,hi,hf,he,hg'⟩ := spectral_split_eq _ _ hg.encode ht
  let y := fun x => Fᵀ *ᵥ encode (g x)
  have hy : Bdd μ y 1 :=
    fun x hx => (hf.transpose.eval (hg.encode x hx)).trans (by norm_num : (1:ℝ)*1 ≤ 1)
  refine ⟨I,fi,projected F,y,hi,projected_op hf,hy,fun x hx => projected_unit hf (hy x hx),?_⟩
  have hd : Bdd μ (fun x => (1 - F * Fᵀ) *ᵥ encode (g x)) 1 :=
    fun x hx => (he.eval (hg.encode x hx)).trans (by norm_num : (1:ℝ)*1 ≤ 1)
  have hh := hp _ hd hg' _ ((hb.comp ha.bilinear).mono hr)
  simp only [← response_right]
  simpa only [response,← mulVec_mulVec,← encode_cmean,
    ← encode_sub,← projected_residual,bilinear_apply,y] using hh

end LogRank.ScaleModel
