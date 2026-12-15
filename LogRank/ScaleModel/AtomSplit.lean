module
public import LogRank.ScaleModel.Allowance

/-! A projection either gives an atom or leaves a diffuse test with large correlation. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {X V I : Type} [Fintype X] [Fintype V] [Fintype I]
  {μ : Law X} {a : Allowance} {f z : X → V → ℝ} {D σ θ τ : ℝ}

lemma Bdd.transform {A : Matrix I V ℝ} (hf : Bdd μ f D) (ha : Op A 1) :
    Bdd μ (fun x => A *ᵥ f x) D :=
  fun x hx => (vnorm_small ha.small _).trans (hf x hx)

lemma projection_term {A : Matrix V I ℝ} (ha : Op A 1)
    (hD : 0 < D) (hf : Bdd μ f D)
    (hd : 2 ≤ a.d) (he : (Fintype.card I:ℝ) ≤ a.e)
    (hp : padFactor a.q*D ≤ a.P) (hs : 2 ≤ a.S) :
    a.term μ (fun x => (A*Aᵀ) *ᵥ f x) := by
  have hA : Op (D • A) D := by simpa only [mul_one] using ha.scale hD.le
  have hy : Bdd μ (D⁻¹ • fun x => Aᵀ *ᵥ f x) 1 := by
    simpa only [abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne']
      using (hf.transform ha.transpose).smul D⁻¹
  have ht := a.admit_linear hA hy hd he hp hs
  apply Expressed.congr ht
  intro x _
  rw [Pi.smul_apply,smul_mulVec,Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ hD.ne',
    one_smul,mulVec_mulVec]

theorem split_test (hz : Bdd μ z 1) (hD : 0 < D) (hf : Bdd μ f D)
    (hσ : 0 < σ) (hd : 2 ≤ a.d) (he : σ ≤ a.e)
    (hp : padFactor a.q*D ≤ a.P) (hs : 2 ≤ a.S)
    (ht : θ ≤ μ.E (fun x => z x ⬝ᵥ f x)) (τ : ℝ) :
    (∃ y, a.term μ y ∧ τ ≤ μ.E (fun x => z x ⬝ᵥ y x)) ∨
    (∃ G : Mat V, Op G 1 ∧ Spread μ (fun x => G *ᵥ z x) σ⁻¹ ∧
      θ-τ ≤ μ.E (fun x => G *ᵥ z x ⬝ᵥ f x)) := by
  obtain ⟨I,fi,A,hi,ha,hg,hv⟩ := spectral_split μ z hz hσ
  by_cases hh : τ ≤ μ.E (fun x => z x ⬝ᵥ ((A*Aᵀ) *ᵥ f x))
  · exact Or.inl ⟨_,projection_term ha hD hf hd (hi.trans he) hp hs,hh⟩
  refine Or.inr ⟨_,hg,hv,?_⟩
  simp only [sub_mulVec, one_mulVec, sub_dotProduct, Law.E_sub]
  have h' (x : X) : (A*Aᵀ) *ᵥ z x ⬝ᵥ f x = z x ⬝ᵥ ((A*Aᵀ) *ᵥ f x) := by
    rw [mv_dot,transpose_mul,transpose_transpose]
  simp only [h']
  linarith only [ht,hh]

end LogRank.ScaleModel
