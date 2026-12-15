module
public import LogRank.TangentQuantum.Bands

/-! Projection estimates for vector fields in disjoint spectral bands. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable [DecidableEq S] (s : Signal μ S) (Q : Finset S)

def region (f : X → Y → ℝ) (z : X) (i : Y) := part s Q (fun x => f x i) z

lemma region_bessel {I : Type} [Fintype I] (R : I → Finset S)
    (hR : Pairwise fun i j => Disjoint (R i) (R j)) (f : X → Y → ℝ) :
    ∑ i, μ.E (fun z => vnorm (region s (R i) f z)^2) ≤ rms μ f ^ 2 := by
  rw [rms_sq]
  simp only [vnorm_sq,dotProduct, ← sq,E_finset,region,part_energy]
  rw [sum_comm]
  exact sum_le_sum fun j _ =>
    le_trans (bands_sum R hR fun _ => sq_nonneg _) (bessel s (fun x => f x j))

def axisPart (z : X) : S → ℝ := ∑ i ∈ Q, coord s i z • axis s i

lemma axisPart_sq (z : X) :
    vnorm (axisPart s Q z)^2 = ∑ i ∈ Q, coord s i z ^ 2 := by
  simp only [vnorm_sq,axisPart,sum_dotProduct,dotProduct_sum,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,axis_orth]
  exact sum_congr rfl fun i hi => by simp [hi,sq]

lemma part_linear (hQ : ∀ i ∈ Q, 0 < mass s i) (w : S → ℝ) (z : X) :
    part s Q (fun x => s.v x ⬝ᵥ w) z = axisPart s Q z ⬝ᵥ w := by
  simp only [part,coef_dot,wave,axisPart,sum_dotProduct,smul_dotProduct,smul_eq_mul]
  exact sum_congr rfl fun i hi => by
    have hp := hQ i hi
    field_simp

omit [Fintype Y] in
lemma region_linear (hQ : ∀ i ∈ Q, 0 < mass s i) {f : X → Y → ℝ} {A : Matrix Y S ℝ}
    (hf : ∀ x, 0 < μ x → f x = A *ᵥ s.v x) (z : X) :
    region s Q f z = A *ᵥ axisPart s Q z := by
  ext i
  have he := coef_congr s (f := fun x => f x i) (g := fun x => s.v x ⬝ᵥ A i)
    (fun x hx => by rw [hf x hx, dotProduct_comm]; rfl)
  unfold region
  conv_lhs =>
    unfold part
    rw [he]
  exact (part_linear s Q hQ (A i) z).trans (dotProduct_comm _ _)

lemma region_point {I : Type} [Fintype I] (R : I → Finset S)
    (hR : Pairwise fun i j => Disjoint (R i) (R j))
    (hp : ∀ i, ∀ j ∈ R i, 0 < mass s j) {f : X → Y → ℝ} {c : ℝ}
    (hf : Named μ s.v f c) {z : X} (hz : 0 < μ z) :
    ∑ i, vnorm (region s (R i) f z)^2 ≤ c^2 := by
  obtain ⟨A,hA,he⟩ := hf
  calc
    _ ≤ ∑ i, c^2 * (∑ j ∈ R i, coord s j z ^ 2) := by
      apply sum_le_sum
      intro i _
      rw [region_linear s (R i) (hp i) he, ← axisPart_sq, ← mul_pow]
      exact pow_le_pow_left₀ (vnorm_nn _) (hA.apply _) _
    _ ≤ c^2 * ∑ j, coord s j z ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (bands_sum R hR fun _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by simp only [coord,axis_parseval,s.unit z hz,mul_one]

end LogRank.TangentQuantum
