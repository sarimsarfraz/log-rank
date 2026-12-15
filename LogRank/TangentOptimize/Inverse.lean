module
public import LogRank.TangentOptimize.Length

/-! Approximating the exact inverse with coefficient norm independent of precision. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {K D H R : ℝ} {T : Matrix Z V ℝ} {J : X → Matrix Y V ℝ}

lemma model_solve (hk : 2 ≤ K) (hd : 1 ≤ D) (hr : 100 ≤ R) (hh : 1 ≤ H) (hh' : H ≤ R)
    (ht : Op T R)
    {s : Signal μ S} (hs : (Fintype.card S : ℝ) ≤ K^(5*D))
    {B : Matrix Y (V × S) ℝ} (hb : Op B (R^3))
    (he : ∀ x, 0 < μ x → ∀ v, B *ᵥ prodVec v (s.v x) = J x *ᵥ v) :
    Models μ (fun x => solve H T (J x)) K (mapCost D R) := by
  let η := step R
  let P x := relax H η T (J x)
  let C := η • (H^2 • Tᵀ)
  let A x := solve H T (J x)
  have hp : 0 < η := step_pos hr
  have hs' : Op (T ⊗ₖ (1 : Mat S)) R := by simpa only [mul_one] using ht.kron (Op.one S)
  have ha : Realizes μ P K (1-η/2) (5*D) := by
    refine ⟨S,_,s,relax H η (T ⊗ₖ (1 : Mat S)) B,hs,
      relax_op hp (step_le hr) ?_ (normal_op hr hh hh' hs' hb),fun x hx => ?_⟩
    · rw [show η = 1/(R^9)^2 from rfl, div_mul_cancel₀ _ (by positivity)]
    · exact (relax_eval (s.unit x hx) (he x hx) H η T).symm
  have hc : Op C (η/2*(2*R^3)) := by
    refine ((ht.transpose.scale (sq_nonneg H)).scale hp.le).mono ?_
    rw [show η/2*(2*R^3) = η*(R^2*R) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hh' _) (by positivity)) hp.le
  have hl : H^2 ≤ 2*R^3 := by
    refine (pow_le_pow_left₀ (by linarith) hh' _).trans ?_
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 2 ≤ 3)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hl' := hl.trans (twice_cube hr hd)
  have hlow : 2 ≤ mapCost D R := le_trans
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith))) (twice_cube hr hd)
  have heq (x : X) : A x = P x * A x + C := by
    simp only [A,P,relax,C,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,normal_solve,
      sub_add_cancel]
  refine ⟨hlow,fun x _ => (solve_op T (J x) hh).mono hl',fun δ hδ hδ' => ?_⟩
  obtain ⟨G,hg,her⟩ := finite_series (by linarith only [hk]) (by positivity)
    ha hc (Y' := A) (fun x _ => (solve_op T (J x) hh).mono hl)
    (fun x _ => heq x) (length R δ)
  exact ⟨G,hg.mono (by linarith only [hk]) (twice_cube hr hd)
    (length_bound hr hδ hδ' hd),fun x hx => (her _ hx).mono (length_target hr hδ)⟩

end LogRank.TangentOptimize
