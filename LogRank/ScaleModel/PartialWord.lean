module
public import LogRank.ScaleModel.TwoBound

/-! Multilinear words with changing entries and spectral truncation of scalar-regular fields. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer
variable {X Z V I : Type} [Fintype X] [Fintype Z] [Fintype V]
  [Fintype I] [DecidableEq I] {μ : Law X} {K r t d : ℝ}

def word {𝕜 : Type} [CommMonoid 𝕜] (f : I → X → Z → 𝕜) (x : X) : (I → Z) → 𝕜 :=
  product (fun i => f i x)

omit [Fintype Z] [Fintype X] in
lemma word_update {𝕜 : Type} [CommMonoid 𝕜] (f : I → X → Z → 𝕜) (i : I)
    (g : X → Z → 𝕜) (x : X) (z : I → Z) :
    word (Function.update f i g) x z =
      (∏ j : Rest i, f j.val x (z j.val)) * g x (z i) := by
  rw [word, product, ← split_prod i]
  simp only [Function.update_self]
  congr 1
  exact Fintype.prod_congr _ _ fun j => by rw [Function.update_of_ne j.property]

omit [Fintype Z] [Fintype X] in
lemma word_here {𝕜 : Type} [CommMonoid 𝕜] (f : I → X → Z → 𝕜) (i : I)
    (x : X) (z : I → Z) :
    word f x z = (∏ j : Rest i, f j.val x (z j.val)) * f i x (z i) :=
  (split_prod i (fun k => f k x (z k))).symm

omit [Fintype Z] [Fintype X] in
lemma word_sub {𝕜 : Type} [CommRing 𝕜] (f : I → X → Z → 𝕜) (i : I)
    (g : X → Z → 𝕜) (x : X) :
    word f x - word (Function.update f i g) x =
      word (Function.update f i (f i - g)) x := by
  funext z
  rw [Pi.sub_apply,word_here f i,word_update,word_update]
  simp only [Pi.sub_apply,mul_sub]

omit [Fintype Z] [Fintype X] in
lemma word_add {𝕜 : Type} [CommSemiring 𝕜] (f : I → X → Z → 𝕜) (i : I)
    (g h : X → Z → 𝕜) (x : X) :
    word (Function.update f i (g+h)) x =
      word (Function.update f i g) x + word (Function.update f i h) x := by
  funext z
  simp only [word_update,Pi.add_apply,mul_add]

omit [Fintype Z] [Fintype X] in
lemma word_scale {𝕜 : Type} [CommSemiring 𝕜] (f : I → X → Z → 𝕜) (i : I)
    (g : X → Z → 𝕜) (a : 𝕜) (x : X) :
    word (Function.update f i (a • g)) x = a • word (Function.update f i g) x := by
  funext z
  simp only [word_update,Pi.smul_apply,smul_eq_mul,mul_left_comm a]

structure Tested (μ : Law X) (K r : ℝ) (f : X → Z → ℝ) : Prop where
  bdd : Bdd μ f 1
  scalar : Scalar μ K r f

def Inherits (μ : Law X) (f g : X → Z → ℝ) : Prop :=
  ∀ σ : ℝ, 0 ≤ σ → Spread μ f σ → Spread μ g σ

lemma Tested.split {f : X → Z → ℝ} (h : Tested μ K r f) (hd : 0 < d) :
    ∃ g : X → Z → ℝ, Reduced μ g d ∧ Tested μ K r g ∧ Tested μ K r (f-g) ∧
      Spread μ (f-g) d⁻¹ ∧ Inherits μ f g ∧ Inherits μ f (f-g) := by
  obtain ⟨J,fj,A,hj,ha,hb,hs⟩ := spectral_split μ f h.bdd hd
  have hp := ha.on_left ha.transpose
  let g := fun x => (A*Aᵀ) *ᵥ f x
  have he : f-g = fun x => (1 - A*Aᵀ) *ᵥ f x := by
    funext x
    rw [sub_mulVec,one_mulVec]
    rfl
  refine ⟨g,Reduced.projection h.bdd hj ha,
    ⟨h.bdd.transform hp,hp.scalar h.scalar⟩,?_,?_,fun _ hσ h' => h'.contract hσ hp,?_⟩
  · rw [he]
    exact ⟨h.bdd.transform hb,hb.scalar h.scalar⟩
  · rwa [he]
  · rw [he]
    exact fun _ hσ h' => h'.contract hσ hb

end LogRank.ScaleModel
