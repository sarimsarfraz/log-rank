module
public import LogRank.ScaleCuts.Cover
public import LogRank.ScaleTransfer.FilteredTest
public import LogRank.SongZhang.Inverse

/-! Preconditioning a matrix pencil by the regularized expected Gram. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {μ : Law X} {w : X → U → ℝ}

/-- First slot fixed. -/
def left (A : Matrix Z (U × V) ℝ) (u : U → ℝ) :=
  A * inject u (1 : Mat V)

/-- Second slot fixed. -/
def right (A : Matrix Z (U × V) ℝ) (v : V → ℝ) :=
  A * Matrix.of (fun z i => if z.1 = i then v z.2 else 0)

omit [Fintype Z] in
lemma left_mul (A : Matrix Z (U × V) ℝ) (u : U → ℝ) (v : V → ℝ) :
    left A u *ᵥ v = A *ᵥ prodVec u v := by
  rw [left,← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec_apply,dotProduct,inject,Matrix.one_apply,prodVec]

omit [Fintype Z] in
lemma right_mul (A : Matrix Z (U × V) ℝ) (u : U → ℝ) (v : V → ℝ) :
    right A v *ᵥ u = A *ᵥ prodVec u v := by
  rw [right,← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec_apply,dotProduct,prodVec,mul_comm]

lemma right_op (hA : Bound A R) (hr : 0 ≤ R) (hv : vnorm v ≤ 1) :
    Op (right A v) R := by
  refine ⟨hr,fun u => ?_⟩
  rw [right_mul]
  apply (hA _).trans
  rw [vnorm_prod]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (vnorm_nn _) hv) hr

def gram (μ : Law X) (w : X → U → ℝ) (A : Matrix Z (U × V) ℝ) (ε : ℝ) :=
  ε^2 • (1 : Mat V) + ∑ x, μ x • ((left A (w x))ᵀ * left A (w x))

lemma gram_pd (hε : 0 < ε) : (gram μ w A ε).PosDef :=
  (PosDef.one.smul (sq_pos_of_pos hε)).add_posSemidef
    (posSemidef_sum _ fun i _ => (gram_psd _).smul (μ.nn i))

lemma gram_eval (μ : Law X) (w : X → U → ℝ) (A : Matrix Z (U × V) ℝ)
    (ε : ℝ) (v : V → ℝ) :
    quad (gram μ w A ε) v = (μ.E fun x => pulse A (w x) v ^ 2) + ε^2 * (v ⬝ᵥ v) := by
  rw [gram,quad_plus,quad_smul,quad_one,add_comm]
  simp only [quad_sum,quad_smul,quad_gram,left_mul,Law.E,pulse,vnorm_sq]

lemma precondition (hA : Bound A R) (hR : 0 ≤ R) (hε : 0 < ε)
    (μ : Law X) (w : X → U → ℝ) :
    ∃ (B : Matrix Z (U × V) ℝ) (H : Mat V), Bound B (R/ε) ∧
      (∀ v, (μ.E fun x => pulse B (w x) v ^ 2) ≤ vnorm v ^ 2) ∧
      (∀ u v, pulse B u (H *ᵥ v) = pulse A u v) ∧
      (∀ v, vnorm (H *ᵥ v)^2 = (μ.E fun x => pulse A (w x) v ^ 2) + ε^2 * (v ⬝ᵥ v)) := by
  have hj : (gram μ w A ε).PosDef := gram_pd hε
  let H := root hj.posSemidef
  let T := H⁻¹
  have he (v : V → ℝ) : vnorm (H *ᵥ v)^2 =
      (μ.E fun x => pulse A (w x) v ^ 2) + ε^2 * (v ⬝ᵥ v) := by
    rw [vnorm_sq,← quad_gram,show Hᵀ * H = gram μ w A ε from root_gram hj.posSemidef,gram_eval]
  have hm (v : V → ℝ) : vnorm v^2 =
      (μ.E fun x => pulse A (w x) (T *ᵥ v) ^ 2) + ε^2 * ((T *ᵥ v) ⬝ᵥ (T *ᵥ v)) := by
    have hh := he (T *ᵥ v)
    rwa [mulVec_mulVec,show H * T = 1 from right_inv (root_pd hj),one_mulVec] at hh
  have ht : Op T (1/ε) := by
    refine ⟨by positivity,fun v => ?_⟩
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hε,mul_comm]
    apply le_of_sq_le_sq _ (vnorm_nn _)
    rw [mul_pow,vnorm_sq,hm]
    exact le_add_of_nonneg_left (μ.E_nonneg fun _ => sq_nonneg _)
  let B := A * ((1 : Mat U) ⊗ₖ T)
  have hb : Op B (R/ε) := by
    have hb := (show Op A R from ⟨hR,hA⟩).comp ((Op.one U).kron ht)
    simpa only [one_mul,← mul_div_assoc,mul_one] using hb
  have hf (u : U → ℝ) (v : V → ℝ) : pulse B u v = pulse A u (T *ᵥ v) := by
    unfold B
    rw [pulse,← mulVec_mulVec,kron_prod,one_mulVec]
    rfl
  refine ⟨B,H,hb.bound,fun v => ?_,fun u v => ?_,he⟩
  · simp only [hf]
    rw [hm]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (dot_nn _))
  rw [hf,mulVec_mulVec,show T * H = 1 from left_inv (root_pd hj),one_mulVec]

end LogRank.ScaleCuts
