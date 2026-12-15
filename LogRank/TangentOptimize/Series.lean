module
public import LogRank.TangentOptimize.Relax

/-! Program registers for a finite affine iteration and a dimension-independent tail bound. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {K D W η : ℝ} {A : X → Mat V} {Y' : X → Matrix V Z ℝ}
    {C : Matrix V Z ℝ}

lemma finite_series (hk : 0 < K) (hW : 0 ≤ W)
    (ha : Realizes μ A K (1-η) D) (hc : Op C (η*W))
    (hb : ∀ x, 0 < μ x → Op (Y' x) W)
    (he : ∀ x, 0 < μ x → Y' x = A x * Y' x + C) (k : ℕ) :
    ∃ G : X → Matrix V Z ℝ, Realizes μ G K W ((k:ℝ)*D) ∧
      ∀ x, 0 < μ x → Op (Y' x-G x) ((1-η)^k * W) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero,one_mul]
    exact ⟨_,Realizes.const μ K ((Op.zero Z V).mono hW),
      fun x hx => by simpa only [sub_zero] using hb x hx⟩
  | succ k ih =>
    obtain ⟨G,hg,hr⟩ := ih
    refine ⟨fun x => A x * G x + C,?_,fun x hx => ?_⟩
    · have ht := (ha.comp hg hk).add_const hc
      rw [show (1-η)*W + η*W = W by ring,
        show D + (k:ℝ)*D = (↑(k+1):ℝ)*D by push_cast; ring] at ht
      exact ht
    · have ht := (ha.bound hx).comp (hr x hx)
      rw [show (1-η)*((1-η)^k*W) = (1-η)^(k+1)*W by rw [pow_succ']; ring] at ht
      dsimp only
      rw [he _ hx,add_sub_add_right_eq_sub,← Matrix.mul_sub]
      exact ht

lemma decay_le (hη : 0 ≤ η) (hη' : η ≤ 1) (k : ℕ) :
    (1-η)^k * (k*η) ≤ 1 := by
  calc
    _ ≤ (1-η)^k * (1+η)^k := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (one_add_mul_le_pow (by linarith) _))
      (pow_nonneg (by linarith) _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

lemma decay_target (hη : 0 ≤ η) (hη' : η ≤ 1) {δ : ℝ} (hd : 0 < δ)
    {k : ℕ} (hk : W ≤ k*η*δ) : (1-η)^k * W ≤ δ := by
  refine (mul_le_mul_of_nonneg_left hk (pow_nonneg (by linarith) _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hd.le (decay_le hη hη' _)

end LogRank.TangentOptimize
