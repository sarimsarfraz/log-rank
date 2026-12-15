module

public import LogRank.TangentBalance.Matching

/-!
# A fixed square projection from the sign identity
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {X Y V : Type} [Fintype Y] [Fintype V]

/-- Project onto the row span of the difference. The orthogonal remainder
depends on the comparison matrix alone, including for zero-mass rows. -/
lemma projection (A B : Matrix Y V ℝ) (u : X → V → ℝ)
    (h : ∀ x, A *ᵥ u x = B *ᵥ u x) :
    ∃ P : Mat V, Pᵀ = P ∧ P * P = P ∧ Small P ∧
      (∀ x, P *ᵥ u x = 0) ∧ fnorm (A - A * P) ≤ fnorm B := by
  let P := back (A-B) * (A-B)
  have ht : Pᵀ = P := back_symm _
  have hi : P * P = P := by unfold P; rw [← Matrix.mul_assoc,back_left]
  refine ⟨P,ht,hi,back_small _,fun x => ?_,?_⟩
  · unfold P
    rw [← mulVec_mulVec,sub_mulVec,h x,sub_self,mulVec_zero]
  have hs : Gram.Small (1 - P) := by
    apply small_of_projection
    · rw [transpose_sub,transpose_one,ht]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  have he : (A-B) * P = A-B := by unfold P; rw [← Matrix.mul_assoc,back_right]
  rw [Matrix.sub_mul] at he
  have he' : A - A * P = B * (1-P) := by
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_iff_eq_add.mp he]
    abel
  rw [he']
  exact fnorm_small_right hs _

lemma mean_energy (μ : Law Y) (s : Y → V → ℝ) :
    vnorm (mean μ (fun y => prodVec (s y) (s y))) ^ 2 = hs2 (second μ s) := by
  simp only [vnorm_sq,dot_sq,Fintype.sum_prod_type,mean,Finset.sum_apply,Pi.smul_apply,
    prodVec,hs2,second,Matrix.sum_apply,Matrix.smul_apply,projector,vecMulVec_apply]

omit [Fintype V] in
lemma zero_square (s : V → ℝ) : prodVec (0 : V → ℝ) s = 0 :=
  funext fun _ => zero_mul _

variable [Fintype X] {μ : Law Y} {ν : Law X} {s : Y → V → ℝ} {t : X → V → ℝ}
  {M : Matrix Y X ℝ} {L κ : ℝ}

lemma square_const (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M μ ν L s t)
    (hL : 1 ≤ L) (ht : ∀ x, ν x = 0 → t x = 0)
    (x : X) (y : Y) (hy : 0 < μ y) :
    prodVec (s y) (s y) ⬝ᵥ prodVec (t x) (t x) =
      mean μ (fun z => prodVec (s z) (s z)) ⬝ᵥ prodVec (t x) (t x) := by
  rcases (ν.nn x).eq_or_lt with hx|hx
  · rw [ht _ hx.symm,zero_square,dotProduct_zero,dotProduct_zero]
  rw [prod_dot,← sq,square_pair hm h hL y x hy hx,dotProduct_comm,dot_mean]
  refine (μ.E_const _).symm.trans (μ.E_congr fun z hz => ?_)
  rw [dotProduct_comm,prod_dot,← sq,square_pair hm h hL z x hz hx]

/-- The sign identity kills every second-side square exactly. The component of
the first-side samples left over has norm at most the fixed covariance norm. -/
theorem square_projection (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M μ ν L s t)
    (hL : 1 ≤ L) (ht : ∀ x, ν x = 0 → t x = 0)
    (hk : 0 ≤ κ) (hc : hs2 (second μ s) ≤ κ^2) :
    ∃ P : Mat (V × V), Pᵀ = P ∧ P * P = P ∧ Small P ∧
      (∀ x, P *ᵥ prodVec (t x) (t x) = 0) ∧
      fnorm (doubleSample μ s - doubleSample μ s * P) ≤ κ := by
  let b := mean μ (fun y => prodVec (s y) (s y))
  let B := sample μ (fun _ => b)
  have he (x : X) : doubleSample μ s *ᵥ prodVec (t x) (t x) = B *ᵥ prodVec (t x) (t x) := by
    funext y
    change (√(μ y) • prodVec (s y) (s y)) ⬝ᵥ _ = (√(μ y) • b) ⬝ᵥ _
    rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    rcases (μ.nn y).eq_or_lt with hy|hy
    · rw [← hy,sqrt_zero,zero_mul,zero_mul]
    rw [square_const hm h hL ht x y hy]
  obtain ⟨P,hp,hi,hs,hv,hf⟩ := projection _ _ _ he
  refine ⟨P,hp,hi,hs,hv,hf.trans ?_⟩
  unfold B b
  rwa [fnorm_iff hk,sample_sq,Law.E_const,mean_energy]

end LogRank.TangentBalance
