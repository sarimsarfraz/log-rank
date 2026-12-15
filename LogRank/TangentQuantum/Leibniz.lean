module
public import LogRank.TangentQuantum.Remainder

/-! The two-slot Leibniz estimate, prior to removal of the constant contribution. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {p : Signal μ P} {u : Signal μ U} {d M b : ℝ} {m : ℕ}
  {f : X → Y → ℝ} {g : X → Z → ℝ}
  (B : modelData p m d M)

lemma section_norm (v : U × Y → ℝ) :
    vnorm v ^2 = ∑ a, vnorm (fun j => v (a,j)) ^2 := by
  simp only [vnorm_sq,dot_sq,Fintype.sum_prod_type]

lemma centered_rms (hm : 1 ≤ m) (hd : 0 < d) (hM : 0 < M)
    {J} (hl : Lift (extra p (p.copies m)) (p.copies m) u J)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (hf : Named μ p.v f b) (hg : Named μ p.v g b)
    (hfx : Bdd μ f 1) (hgx : Bdd μ g 1) :
    rms μ (fun x (i : U × Y × Z) => centered (B.operator u) f g x i.1 i.2) ≤
      8000 * b^2 * (√M / m) := by
  let C := 1000 * √d * ((2*b)*(2*b)) * (2/m)
  let A x : U × Y × Z → ℝ := fun i => centered (B.operator u) f g x i.1 i.2
  have h₁ (x : X) (hx : 0 < μ x) :
      vnorm (A x)^2 ≤ C^2 * ∑ a, vnorm (B.emit u x a)^2 := by
    rw [section_norm,Finset.mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (vnorm_nn _) (centered_bound B u hm hd h0 hf hg hx
      (hfx x hx) (hgx x hx) a) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [rms_sq]
  refine (μ.E_mono h₁).trans ?_
  rw [Law.E_mul_left]
  refine (mul_le_mul_of_nonneg_left (B.emit_energy hd hM hl) (sq_nonneg C)).trans_eq ?_
  unfold C
  simp only [mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hM.le,div_pow]
  field_simp
  ring

lemma leibniz_rms (hm : 1 ≤ m) (hd : 0 < d) (hM : 0 < M)
    {J} (hl : Lift (extra p (p.copies m)) (p.copies m) u J)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (hf : Named μ p.v f b) (hg : Named μ p.v g b)
    (hfx : Bdd μ f 1) (hgx : Bdd μ g 1) :
    rms μ (leibniz (B.operator u) f g) ≤ 8000*b^2*(√M/m) +
      rms μ (action (B.operator u) (fun _ (_ : Unit) => 1)) := by
  rw [leibniz_formula]
  exact (rms_sub μ _ _).trans (add_le_add (centered_rms B hm hd hM hl h0 hf hg hfx hgx)
    (constantTerm_bound _ hfx hgx))

end LogRank.TangentQuantum
