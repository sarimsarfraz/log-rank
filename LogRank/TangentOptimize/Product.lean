module
public import LogRank.TangentOptimize.Defect

/-! An exact product-rule remainder for the aggregate quadratic map. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def productGap (W : Matrix (X × U) X ℝ) (Q : Matrix Y (V × V) ℝ)
    (F : Matrix Y V ℝ) (f : X → V → ℝ) :=
  action W (fun x => polynomial Q F (f x)) -
    move (fun x => jac Q F (f x)) (action W f)

omit [Fintype Y] [Fintype U] in
lemma gap_product (W : Matrix (X × U) X ℝ) (Q : Matrix Y (V × V) ℝ)
    (F : Matrix Y V ℝ) (f : X → V → ℝ) :
    productGap W Q F f = liftField Q (leibniz W f f) := by
  have he : (fun x => polynomial Q F (f x)) =
      (fun x => Q *ᵥ prodVec (f x) (f x)) + (fun x => F *ᵥ f x) := rfl
  rw [productGap,he,action_add,action_linear,action_linear]
  ext x i
  let v y := action W f x (i.1,y)
  let t y := action W (fun x => prodVec (f x) (f x)) x (i.1,y)
  change (Q *ᵥ t) i.2 + (F *ᵥ v) i.2 -
      (jac Q F (f x) *ᵥ v) i.2 =
      (Q *ᵥ (t - prodVec v (f x) - prodVec (f x) v)) i.2
  rw [jac_apply,mulVec_sub,mulVec_sub]
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

omit [Fintype U] [Fintype V] in
lemma leibniz_scale (W : Matrix (X × U) X ℝ) (f : X → V → ℝ) (H : ℝ) :
    leibniz W (H • f) (H • f) = H^2 • leibniz W f f := by
  have he : (fun x => prodVec ((H • f) x) ((H • f) x)) =
      H^2 • (fun x => prodVec (f x) (f x)) := by
    ext x i
    simp only [prodVec,Pi.smul_apply,smul_eq_mul]
    ring
  ext x i
  simp only [leibniz,he,action_smul]
  simp only [Pi.smul_apply,smul_eq_mul,leibniz]
  ring

lemma product_bound {W : Matrix (X × U) X ℝ} {p : Signal μ S} {v : Signal μ U}
    {K D e b m T ε C : ℝ} {L : ℕ} (t : Estimates v p W K D e b m T ε C L)
    {Q : Matrix Y (V × V) ℝ} {A : ℝ} (hq : Op Q A) (F : Matrix Y V ℝ)
    {f : X → V → ℝ} {H : ℝ} (hH : 0 < H)
    (hf : Bdd μ f H) (hn : Named μ p.v (normalized H f) b) :
    rms μ (productGap W Q F f) ≤ A * (H^2 * error C D e b m ε) := by
  rw [gap_product]
  have hh := rms_move (μ := μ) hq.nn (A := fun _ => Q) (fun _ _ => hq) (leibniz W f f)
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hq.nn)
  have he : f = H • normalized H f := funext fun x => (normalized_apply hH f x).symm
  rw [he,leibniz_scale]
  have he' (g : X → U × V × V → ℝ) :
      rms μ (H^2 • g) = H^2 * rms μ g := by
    exact (rms_smul μ g (H^2)).trans (by rw [abs_of_nonneg (sq_nonneg H)])
  rw [he']
  have hu := normalize_bdd hH hf
  exact mul_le_mul_of_nonneg_left (t.product _ _ hu hn hu hn) (sq_nonneg _)

end LogRank.TangentOptimize
