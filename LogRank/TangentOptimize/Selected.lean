module
public import LogRank.TangentOptimize.Denominator
public import LogRank.TangentOptimize.Valid

/-! Turning pointwise maximizers in a common bin into a transport route. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def selected (u : X → Y → ℝ) (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ)
    (P : Matrix Z V ℝ) (c : Z → ℝ) (w : ℝ) (f : X → V → ℝ) : Point X Y Z V :=
  ⟨Q,F,scaledMap P w,f,fun x => u x-polynomial Q F (f x),shift P c w, offset c w⟩

variable {H ρ w R β K D A : ℝ} {u : X → Y → ℝ} {f : X → V → ℝ}
    {Q : Matrix Y (V × V) ℝ} {F : Matrix Y V ℝ} {P : Matrix Z V ℝ} {c : Z → ℝ}

lemma op_one {v : V → ℝ} (hp : Op P 1) (hv : vnorm v ≤ H) : vnorm (P *ᵥ v) ≤ H :=
  (hp.apply _).trans (by simpa using hv)

lemma departure {v : V → ℝ} (hp : Op P 1) (hv : vnorm v ≤ H) (hc : vnorm c ≤ H) :
    vnorm (P *ᵥ v - c) ≤ 2*H :=
  (vnorm_sub _ _).trans (by linarith only [op_one hp hv,hc])

lemma selected_good (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hV : (Fintype.card V : ℝ) ≤ K^(4*D)) (hY : (Fintype.card Y : ℝ) ≤ K^(3*D))
    (hR : 100 ≤ R) (hH : 1 ≤ H) (hHR : H ≤ R) (hA : 1 ≤ A) (hAR : A ≤ R)
    (hQ : Op Q A) (hF : Op F R) (hP : Op P 1) (hc : vnorm c ≤ H)
    (hρ : 0 < ρ) (hw : ρ ≤ w) (hwR : ρ⁻¹ ≤ R) (hb : 0 < β) (hu : Bdd μ u 1)
    (hf : ∀ x, 0 < μ x → 0 ≤ objective (u x) Q F P c H ρ (f x))
    (hm : ∀ x, 0 < μ x → ∀ y,
      objective (u x) Q F P c H ρ y ≤ objective (u x) Q F P c H ρ (f x))
    (hbin : ∀ x, 0 < μ x → bin ρ β w (P *ᵥ f x-c)) :
    (selected u Q F P c w f).Good μ u (nextField P c w f) K D H R A β := by
  have hr : 0 < R := by linarith only [hR]
  have hh := zero_lt_one.trans_le hH
  have hw' := hρ.trans_le hw
  have hi : (2*w)⁻¹ ≤ R := (inv_anti₀ hρ (by linarith only [hw,hρ])).trans hwR
  have hi' : (w^2)⁻¹ ≤ R^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) ((inv_anti₀ hρ hw).trans hwR) _
  have hx (x : X) (h : 0 < μ x) := objective_bounds hh hρ (hu x h) (hf x h)
  refine ⟨hK,hD,hV,hY,hR,hH,hHR,hA,hAR,hQ,hF,?_,fun x h => (hx x h).1,
    fun x h => (hx x h).2,?_,?_,fun x _ => rfl,fun x _ => next_eq _ _ _ _ _,?_,hb⟩
  · exact (hP.scale (by positivity : 0 ≤ (2*w)⁻¹)).mono (by simpa using hi)
  · change vnorm (shift P c w) ≤ _
    rw [shift,vnorm_neg,vnorm_scale,abs_of_pos (by positivity),pow_succ R 2]
    exact mul_le_mul hi' (op_one hP.transpose (hc.trans hHR)) (vnorm_nn _) (sq_nonneg _)
  · change vnorm (offset c w) ≤ _
    rw [offset,vnorm_scale,abs_of_pos (by positivity)]
    exact (mul_le_mul hi (hc.trans hHR) (vnorm_nn _) hr.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ (by linarith only [hR]) (by decide : 2 ≤ 3))
  · intro x h
    simp only [Point.remainder,Point.J,selected,stationary hh hρ (hm x h),penalty_eq P c hw',
      add_sub_add_left_eq_sub,← sub_smul,vnorm_scale]
    have hv := op_one hP.transpose (departure hP ((hx x h).1.trans hHR) (hc.trans hHR))
    have ht := (hbin x h).reciprocal hw'
    exact (mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left hi' hb.le)) hv
      (vnorm_nn _) (by positivity)).trans (by apply le_of_eq; ring)

end LogRank.TangentOptimize
