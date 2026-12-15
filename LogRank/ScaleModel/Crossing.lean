module
public import LogRank.ScaleModel.ComplexMean

/-! A cut test assembled from an input pencil and a full output map. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {U V Z W H : Type} [Fintype U] [Fintype V] [Fintype Z] [Fintype W] [Fintype H]
  {R P : ℝ}

def crossing (L : Matrix Z (U × V) ℝ) (A : Matrix Z W ℝ) : Matrix W (V × U) ℝ :=
  Aᵀ * (L * push (Equiv.prodComm V U))

lemma Op.crossing {L : Matrix Z (U × V) ℝ} {A : Matrix Z W ℝ}
    (hl : Op L R) (ha : Op A P) : Op (ScaleModel.crossing L A) (P*R) :=
  ha.transpose.comp (hl.on_right (Op.push (Equiv.prodComm _ _).injective))

omit [Fintype W] in
lemma crossing_apply (L : Matrix Z (U × V) ℝ) (A : Matrix Z W ℝ)
    (v : V → ℝ) (u : U → ℝ) :
    crossing L A *ᵥ prodVec v u = Aᵀ *ᵥ (slice L u *ᵥ v) := by
  rw [crossing,← mulVec_mulVec,← mulVec_mulVec,slice_apply]
  congr 2
  ext i
  rw [push_apply]
  exact mul_comm _ _

lemma crossing_dot (L : Matrix Z (U × V) ℝ) (A : Matrix Z W ℝ)
    (v : V → ℝ) (u : U → ℝ) (w : W → ℝ) :
    w ⬝ᵥ (crossing L A *ᵥ prodVec v u) = v ⬝ᵥ ((slice L u)ᵀ *ᵥ (A *ᵥ w)) := by
  rw [crossing_apply,mv_dot Aᵀ,transpose_transpose,mv_dot (slice L u)ᵀ,transpose_transpose,
    dotProduct_comm]

lemma crossing_dotC (L : Matrix Z (U × V) ℝ) (A : Matrix Z W ℝ)
    (v : V → ℝ) (u : U → ℝ) (w : W → ℂ) :
    w ⬝ᵥ lift (crossing L A *ᵥ prodVec v u) =
      lift v ⬝ᵥ opC (slice L u)ᵀ (opC A w) := by
  rw [crossing_apply,← opC_lift,← opC_dot,← opC_dot,opC_lift,dotProduct_comm]

def singleSwap (U H : Type) : ((Unit → H) × U) ≃ U × H :=
  (Equiv.prodCongr (Equiv.funUnique _ _) (Equiv.refl _)).trans (Equiv.prodComm _ _)

def singleOutput (A : Matrix Z (U × H) ℝ) : Matrix Z ((Unit → H) × U) ℝ :=
  A * push (singleSwap U H)

lemma Op.singleOutput {A : Matrix Z (U × H) ℝ} (ha : Op A P) :
    Op (ScaleModel.singleOutput A) P :=
  ha.on_right (Op.push (singleSwap U H).injective)

omit [Fintype Z] in
lemma singleOutput_apply (A : Matrix Z (U × H) ℝ) (u : U → ℝ) (w : Unit → H → ℝ) :
    singleOutput A *ᵥ prodVec (product w) u = slice A u *ᵥ w () := by
  rw [singleOutput,← mulVec_mulVec,slice_apply]
  congr 1
  funext i
  rw [push_apply]
  simp only [prodVec,product,Fintype.prod_unique]
  exact mul_comm _ _

omit [Fintype Z] in
lemma singleOutput_applyC (A : Matrix Z (U × H) ℝ) (u : U → ℂ) (w : Unit → H → ℂ) :
    opC (singleOutput A) (productPair (product w) u) = cslice A u *ᵥ w () := by
  rw [singleOutput,opC_mul,cslice_apply]
  congr 1
  funext i
  rw [opC_push]
  simp only [productPair,product,Fintype.prod_unique,pair]
  exact mul_comm _ _


omit [Fintype H] in
lemma singleMixed {𝕜 : Type} [CommMonoid 𝕜] (w w' : Unit → H → 𝕜) (j : Unit) :
    mixedWord j w w' = product w := by
  funext v
  simp [mixedWord,product]

omit [Fintype Z] in
lemma opC_sub (A : Matrix Z U ℝ) (u v : U → ℂ) :
    opC A (u-v) = opC A u - opC A v :=
  Matrix.mulVec_sub _ _ _

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]

lemma single_discrepancy (μ : Law X) (L : Matrix Z (U × V) ℝ)
    (A : Matrix Z ((∀ i, T i) × H) ℝ) (v : X → V → ℝ) (u : X → U → ℝ)
    (h : X → H → ℝ) (t : X → ∀ i, T i → ℝ) :
    discrepancy μ (crossing L (singleOutput A)) v u (fun x _ => h x) t =
      μ.E (fun x => v x ⬝ᵥ ((slice L (u x))ᵀ *ᵥ (slice A (product (t x)) *ᵥ h x))) -
      μ.E (fun x => μ.E (fun y =>
        v x ⬝ᵥ ((slice L (u y))ᵀ *ᵥ (slice A (product (t y)) *ᵥ h x)))) := by
  have eqU : (fun a b : Unit => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq Unit) := Subsingleton.elim _ _
  have eqI : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  unfold ScaleCuts.discrepancy
  rw [eqU,eqI]
  simp only [Fintype.sum_unique,singleMixed,crossing_dot,singleOutput_apply]

lemma single_witness (μ : Law X) (L : Matrix Z (U × V) ℝ)
    (A : Matrix Z ((∀ i, T i) × H) ℝ) (v : X → V → ℝ) (u : U → ℝ)
    (w : X → Unit → H → ℂ) (t : X → ∀ i, T i → ℂ) :
    witness μ (crossing L (singleOutput A)) v u w t =
      cE μ (fun x => lift (v x) ⬝ᵥ opC (slice L u)ᵀ
        (cslice A (product (t x) - cmean μ (fun y => product (t y))) *ᵥ w x ())) := by
  have eqU : (fun a b : Unit => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq Unit) := Subsingleton.elim _ _
  have eqI : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  unfold witness
  rw [eqU,eqI]
  simp only [Fintype.sum_unique,singleMixed,cE]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [show (fun z => ((crossing L (singleOutput A) *ᵥ prodVec (v x) u) z : ℂ)) =
    lift (crossing L (singleOutput A) *ᵥ prodVec (v x) u) from rfl,crossing_dotC]
  simp only [opC_sub, singleOutput_applyC,cslice_sub,sub_mulVec]


lemma mixed_empty {E : Type} [Fintype E] {μ : Law X} {K r : ℝ}
    {u : X → U → ℝ} {v : X → V → ℝ} (h : Mixed μ K r u v)
    {s : X → E → ℝ} (hs : ∀ x i, s x i = 1) (hc : Fintype.card E = 1) :
    Mixed μ K r u (fun x => prodVec (s x) (v x)) := by
  let w : E → ℝ := fun _ => 1
  let A := inject w (1 : Mat V)
  have hw : vnorm w = 1 := by simp [vnorm,dotProduct,w,hc]
  have ha : Op A 1 := by
    have hh := Op.inject w V
    rw [hw] at hh
    exact hh
  have he (x : X) : A *ᵥ v x = prodVec (s x) (v x) := by
    funext i
    simp [A,inject,w,hs,mulVec_apply,dotProduct,Matrix.one_apply,prodVec]
  simpa only [one_mulVec,he] using (Op.one U).mixed ha h

lemma single_regular {J : Type} [Fintype J] [Unique J] {μ : Law X} {K α σ : ℝ}
    {v : X → V → ℝ} {h : X → H → ℝ} {u : X → (∀ i, T i) → ℝ}
    {t : X → ∀ i, T i → ℝ} (he : ∀ x, u x = product (t x))
    (hv : Scalar μ K base v) (hu : Scalar μ K base u)
    (hvh : Mixed μ K base v h)
    (hs : Spread μ v σ) (hs0 : 0 ≤ σ) (hs1 : σ * K^α ≤ 1)
    (hs2 : (Fintype.card H:ℝ) * σ ≤ (K^α)^2) :
    Regular μ K α v u (fun x (_ : J) => h x) t := by
  intro _
  refine ⟨hv,hu,fun _ => hvh,?_, σ,hs0,hs1,fun _ => hs2,hs⟩
  intro j
  have hi : IsEmpty {i : J // i ≠ j} := ⟨fun i => i.property (Subsingleton.elim ..)⟩
  have eqI : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [eqI]
  conv_rhs => enter [x]; rw [← he]
  apply mixed_empty (v := u) hu
  · intro x i
    simp [except,product]
  · exact Fintype.card_unique

end LogRank.ScaleModel
