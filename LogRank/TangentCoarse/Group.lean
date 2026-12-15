module
public import LogRank.TangentCoarse.History
public import LogRank.ScaleAlgebra.Wick

/-!
# Unit inputs and uniform marginal control of a grouped fit
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {X U : Type} [Fintype X] [Fintype U] {μ ν : Law X} {J i : ℕ}
  {u : X → U → ℝ} {M d e : Index J → ℝ} {R z c s : ℝ}

namespace History
variable {h : History X U J}

def maps (h : History X U J) (M : Index J → ℝ) (j : Index J) :=
  (M j^4/2) • (h.p j).F

def lefts (h : History X U J) (M : Index J → ℝ) (j : Index J) :=
  (M j^2)⁻¹ • (h.p j).f

def rights (h : History X U J) (M : Index J → ℝ) (j : Index J) :=
  (M j^2)⁻¹ • (h.p j).g

omit [Fintype X] [Fintype U] in
lemma grouped (hM : ∀ j, 0 < M j) (h : History X U J) (x : X) :
    fit (h.maps M) (h.lefts M) (h.rights M) x = (1/2:ℝ) • h.total x := by
  rw [fit,total,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [maps,lefts,rights,Pi.smul_apply,ScaleAlgebra.prodVec_scale,
    smul_mulVec,mulVec_smul,smul_smul,Piece.value]
  have hj := hM j
  rw [show ((M j ^ 2)⁻¹ * (M j ^ 2)⁻¹) * (M j ^ 4 / 2) = 1/2 by field_simp]

omit [Fintype X] in
lemma half_score {x y : U → ℝ} (hx : vnorm x = 1)
    (hr : vnorm (x-y) ≤ 1) (ht : 8*s ≤ vnorm y ^ 2) :
    s ≤ score x ((1/2:ℝ) • y) := by
  have he := pow_le_one₀ (vnorm_nn _) hr (n := 2)
  rw [vnorm_sq,dot_sub_sq,← vnorm_sq,hx] at he
  rw [vnorm_sq] at ht
  simp only [score,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  linarith only [he,ht]

lemma Valid.score (a : h.Valid μ u M d e R z i) (hM : ∀ j, 0 < M j)
    (hu : ∀ x, 0 < μ x → vnorm (u x) = 1) (ht : ∀ x, 0 < μ x → 8*s ≤ vnorm (h.total x)^2) :
    ∀ x, 0 < μ x → s ≤ TangentOptimize.score (u x) (fit (h.maps M) (h.lefts M) (h.rights M) x) := by
  intro x hx
  rw [grouped hM]
  exact half_score (hu x hx) (a.residual x hx) (ht x hx)

lemma Valid.op (a : h.Valid μ u M d e R z i) {j : Index J} (hj : 0 < M j) :
    Op (h.maps M j) (M j^6) := by
  refine ((a.groups j).op.scale (by positivity : 0 ≤ M j^4/2)).mono ?_
  refine (mul_le_mul_of_nonneg_left (a.charged hj) (by positivity)).trans ?_
  rw [show M j^4 / 2 * M j^2 = M j^6/2 by ring]
  exact half_le_self (by positivity)

private lemma scale_unit {V : Type} [Fintype V] {f : X → V → ℝ} {k m : ℝ}
    (hb : Bdd μ f k) (hk : k ≤ m^2) (hm : 0 < m) : Bdd μ ((m^2)⁻¹ • f) 1 := by
  refine ((hb.mono hk).smul (m^2)⁻¹).mono ?_
  rw [abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]

lemma Valid.left (a : h.Valid μ u M d e R z i) {j : Index J} (hj : 0 < M j) :
    Bdd μ (h.lefts M j) 1 := scale_unit (a.groups j).fbound (a.charged hj) hj

lemma Valid.right (a : h.Valid μ u M d e R z i) {j : Index J} (hj : 0 < M j) :
    Bdd μ (h.rights M j) 1 := scale_unit (a.groups j).gbound (a.charged hj) hj

lemma Valid.external (a : h.Valid μ u M d e R z i) {j : Index J} (hj : 0 < M j)
    (hz : 0 ≤ z) (hν : Flat ν u z) (hc : 3*z*M j^12 ≤ c) :
    External ν u (h.maps M j) c := by
  refine (a.groups j).external hν hz (by positivity : 0 ≤ M j^4/2) ?_
  refine le_trans ?_ hc
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (a.groups j).nn (a.charged hj) 2) (sq_nonneg _)) (by positivity)).trans ?_
  rw [show (M j ^ 4 / 2)^2 * (M j^2)^2 * (3*z) = 3*z*M j^12/4 by ring]
  exact div_le_self (by positivity) (by norm_num)

/-- It suffices to condition on the size of the fit alone. Halving the fit
converts its squared norm to a positive score using the residual invariant. -/
lemma dichotomy (h : History X U J) (μ : Law X) (s : ℝ) :
    ∃ ν, Shift μ ν 1 ∧
      ((∀ x, 0 < ν x → 8*s ≤ vnorm (h.total x)^2) ∨ Bdd ν ((u-h.total)-u) √(8*s)) := by
  let P (x : X) := 8*s ≤ vnorm (h.total x)^2
  have hc : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  by_cases he : 1/2 ≤ μ.prob P
  · obtain ⟨ν,hν,hp⟩ := Shift.on_weight (by norm_num : (0:ℝ)<2) (by rwa [← one_div] : (2:ℝ)⁻¹ ≤ μ.prob P)
    exact ⟨ν,hν.mono hc,Or.inl hp⟩
  have hp : (2:ℝ)⁻¹ ≤ μ.prob (fun x => ¬P x) := by
    rw [Stretched.prob_not]
    linarith
  obtain ⟨ν,hν,hp⟩ := Shift.on_weight (by norm_num : (0:ℝ)<2) hp
  refine ⟨ν,hν.mono hc,Or.inr ?_⟩
  intro x hx
  simp only [Pi.sub_apply,sub_right_comm (u x),sub_self,zero_sub,vnorm_neg]
  exact le_sqrt_of_sq_le (le_of_not_ge (hp x hx))

end History
end LogRank.TangentCoarse

