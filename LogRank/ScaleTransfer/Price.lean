module

public import LogRank.ScaleTransfer.GaugeValue

/-!
# A common second-input price map

An empirical list of observations determines one square matrix on
the original input space. The matrix is the square root of their
average Gram form. A supported dual vector is a sum of an ordinary
unit vector and an adjoint image of a unit vector.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H : Type} [Fintype H] {Y : Gauge H} {R : ℝ} {z : H → ℝ} {n : ℕ}

def priceAtoms (Y : Gauge H) : Set (H → ℝ) :=
  {d | ∃ j, ∀ x, (x ⬝ᵥ d)^2 ≤ vnorm (observe Y j *ᵥ x)^2}

lemma price_support (hR : 1 ≤ R) (hY : ∀ j, Bound (Y.B j) R)
    (hz : ∀ u, Y.adm u → |u ⬝ᵥ z| ≤ 1) (x : H → ℝ) :
    ∃ d ∈ priceAtoms Y, vnorm d ≤ R ∧ x ⬝ᵥ z ≤ x ⬝ᵥ d := by
  obtain ⟨j,hj⟩ := value_eq Y x
  let B := observe Y j
  let v := unitReal (B *ᵥ x)
  have hv : vnorm v ≤ 1 := unitReal_norm _
  have hr := zero_le_one.trans hR
  refine ⟨Bᵀ *ᵥ v,⟨j,?_⟩,(bound_tr (observed_bound hR hY j) hr v).trans
    (mul_le_of_le_one_right hr hv),?_⟩
  · intro u
    rw [dotProduct_comm,← mv_dot,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((dot_bound _ _).trans (mul_le_of_le_one_left (vnorm_nn _) hv)) 2
  have hh := (le_abs_self _).trans (value_support hz x)
  rw [mul_one,hj] at hh
  rw [dotProduct_comm x (Bᵀ *ᵥ v),← mv_dot,dotProduct_comm v]
  exact hh.trans_eq (unitReal_pair _).symm

def priceGram (Y : Gauge H) (t : Fin n → Option Y.J) : Mat H :=
  (n:ℝ)⁻¹ • ∑ i, (observe Y (t i))ᵀ * observe Y (t i)

lemma priceGram_psd (Y : Gauge H) (t : Fin n → Option Y.J) :
    (priceGram Y t).PosSemidef :=
  (posSemidef_sum _ fun _ _ => gram_psd _).smul (by positivity)

def priceMap (Y : Gauge H) (t : Fin n → Option Y.J) : Mat H := root (priceGram_psd Y t)

lemma priceMap_norm (Y : Gauge H) (t : Fin n → Option Y.J) (x : H → ℝ) :
    vnorm (priceMap Y t *ᵥ x)^2 =
      (n:ℝ)⁻¹ * ∑ i, vnorm (observe Y (t i) *ᵥ x)^2 := by
  rw [vnorm_sq,← quad_gram,priceMap,root_gram,priceGram,quad_smul,quad_sum]
  simp only [quad_gram,vnorm_sq]

lemma priceMap_unit (t : Fin n → Option Y.J) (hn : 0 < (n:ℝ))
    {x : H → ℝ} (hx : Y.adm x) : vnorm (priceMap Y t *ᵥ x) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [priceMap_norm,inv_mul_le_iff₀ hn,one_pow,mul_one]
  calc
    _ ≤ ∑ _ : Fin n, (1:ℝ)^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (vnorm_nn _) ((observed_value _ _ _).trans (adm_iff.mp hx)) 2
    _ = _ := by simp

lemma priceMap_fit (t : Fin n → Option Y.J) (hn : 0 < (n:ℝ))
    {a : Fin n → H → ℝ}
    (ha : ∀ i x, (x ⬝ᵥ a i)^2 ≤ vnorm (observe Y (t i) *ᵥ x)^2) :
    ∃ b, vnorm b ≤ 1 ∧ (priceMap Y t)ᵀ *ᵥ b = meanR a := by
  let B := priceMap Y t
  have hs : ∀ x, (x ⬝ᵥ meanR a)^2 ≤ 1 * ((Bᵀᵀ *ᵥ x) ⬝ᵥ (Bᵀᵀ *ᵥ x)) := by
    intro x
    rw [transpose_transpose,one_mul,← vnorm_sq,meanR,dotProduct_smul,smul_eq_mul,
      dotProduct_sum,mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)]
    unfold B
    rw [priceMap_norm,sq (n:ℝ),mul_assoc,mul_inv_cancel_left₀ hn.ne']
    exact (vnorm_sum_sq _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ha i x) hn.le)
  obtain ⟨he,hb⟩ := solve_bound Bᵀ zero_le_one hs
  exact ⟨_,le_of_sq_le_sq (by rw [vnorm_sq,one_pow]; exact hb) zero_le_one,he⟩

theorem choose_price (hR : 1 ≤ R) (hY : ∀ j, Bound (Y.B j) R)
    (hz : ∀ u, Y.adm u → |u ⬝ᵥ z| ≤ 1) (hv : vnorm z ≤ R)
    (hn : 4*R^2 ≤ (n:ℝ)) :
    ∃ (t : Fin n → Option Y.J) (b : H → ℝ),
      vnorm b ≤ 1 ∧ vnorm (z - (priceMap Y t)ᵀ *ᵥ b) ≤ 1 := by
  have hp : 0 < (n:ℝ) := by nlinarith only [hR,hn]
  obtain ⟨a,ha,hb⟩ := greedy_average hv (price_support hR hY hz)
    hp zero_le_one (by rwa [one_pow,one_mul])
  have hh : ∀ i, ∃ j, ∀ x, (x ⬝ᵥ a i)^2 ≤ vnorm (observe Y j *ᵥ x)^2 := ha
  choose t ht using hh
  obtain ⟨b,hb',he⟩ := priceMap_fit t hp ht
  exact ⟨t,b,hb',by rwa [he]⟩

end LogRank.ScaleTransfer.Coord
