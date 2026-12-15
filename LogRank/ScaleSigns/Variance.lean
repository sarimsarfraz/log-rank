module
public import LogRank.ScaleSigns.Mixed

/-! A dimension-free variance estimate for the vector of all mixed block tests. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

open ScaleModel ScaleTransfer
variable {X : Type} [Fintype X] {μ : Law X} {F : S → Matrix I J ℝ}
  {u : X → J → ℝ} {v : X → I → ℝ} {a K : ℝ}

def block (F : S → Matrix I J ℝ) (u : J → ℝ) (v : I → ℝ) (s : S) :=
  v ⬝ᵥ (F s *ᵥ u)

def combine (F : S → Matrix I J ℝ) (z : S → ℝ) : Matrix I J ℝ :=
  ∑ s, z s • F s

lemma block_dot (F : S → Matrix I J ℝ) (u : J → ℝ) (v : I → ℝ) (z : S → ℝ) :
    block F u v ⬝ᵥ z = v ⬝ᵥ (combine F z *ᵥ u) := by
  rw [dotProduct_comm,combine,sum_mulVec,dotProduct_sum]
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul]
  rfl

lemma sign_energy (f : S → ℝ) :
    vnorm f ^ 2 = (signs S).E (fun b => (f ⬝ᵥ (fun s => coin s b))^2) := by
  rw [vnorm_sq]
  simp_rw [dotProduct_comm f (fun s => coin s _),dotProduct]
  rw [E_square]
  simp only [sq]

lemma block_energy (μ : Law X) (F : S → Matrix I J ℝ) (u : X → J → ℝ) (v : X → I → ℝ) :
    let f := fun x => block F (u x) (v x)
    μ.E (fun x => vnorm (f x - mean μ f)^2) =
      (signs S).E (fun b =>
        μ.E (fun x => (test (series F b) v u x - μ.E (test (series F b) v u))^2)) := by
  dsimp only
  simp only [sign_energy,sub_dotProduct,mean_dot,block_dot]
  rw [Law.E_comm]
  rfl

/-- The only dimension dependence here is in the condition on the moment order.
The block index set itself can have arbitrary finite size. -/
theorem block_variance (hk : 2 ≤ K) (ha : 0 < a) (hs : 192/a ≤ log K)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hm : Mixed μ K a v u)
    (hc : 0 < c) (hf : SquareSum F c) (ht : SquareSum (fun s => (F s)ᵀ) c)
    (hp : 1 ≤ p) (hi : (Fintype.card I : ℝ) + Fintype.card J ≤ 4^p) :
    let f := fun x => block F (u x) (v x)
    μ.E (fun x => vnorm (f x - mean μ f)^2) ≤ 128*p*c*K^(-a/3) := by
  obtain ⟨B,hb,he⟩ := khintchine hc hf ht hp hi
  dsimp only
  rw [block_energy μ F u v]
  calc
    _ ≤ (signs S).E (fun b => 4*K^(-a/3) * B b) := by
      refine Law.E_mono _ fun b _ => ?_
      simpa only [Real.sq_sqrt (hb b).1] using mixed_square hk ha hs hv hu hm (hb b).2
    _ ≤ _ := by
      have : 0 < K := by linarith
      rw [Law.E_mul_left]
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*K^(-a/3))).trans_eq (by ring)

end LogRank.ScaleSigns
