module
public import LogRank.TangentOptimize.Normal
public import LogRank.ScaleModel.Linear

/-! A unit program encoding the variable and a constant in two additional coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {H : ℝ} {f : X → V → ℝ}

def normalized (H : ℝ) (f : X → V → ℝ) (x : X) := H⁻¹ • f x

lemma normalize_bdd (hH : 0 < H) (hf : Bdd μ f H) : Bdd μ (normalized H f) 1 := by
  intro x hx
  rw [normalized,vnorm_scale,abs_of_pos (by positivity),inv_mul_le_iff₀ hH,mul_one]
  exact hf _ hx

omit [Fintype X] [Fintype V] in
lemma normalized_apply (hH : 0 < H) (f : X → V → ℝ) (x : X) :
    H • normalized H f x = f x := smul_inv_smul₀ hH.ne' _

lemma append_op (V : Type) [Fintype V] [DecidableEq V] (v : S → ℝ) :
    Op (appendVec (ι := V) v) (vnorm v) := by
  refine ⟨vnorm_nn _,fun w => ?_⟩
  rw [appendVec_mul]
  change vnorm (prodVec w v) ≤ _
  rw [vnorm_prod,mul_comm]

lemma append_dual [DecidableEq V] (s v : S → ℝ) (f : V → ℝ) :
    (appendVec s)ᵀ *ᵥ prodVec f v = (s ⬝ᵥ v) • f := by
  rw [← contract_append]
  ext i
  simp only [contract,prodVec,Pi.smul_apply,smul_eq_mul,dotProduct,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma unit_program (hH : 0 < H) (hf : Bdd μ f H) :
    ∃ (s : Signal μ (Option (Option V))) (W : Matrix V (Option (Option V)) ℝ)
      (c : Option (Option V) → ℝ), Op W (4*H) ∧ vnorm c ≤ 4 ∧
      (∀ x, W *ᵥ s.v x = f x) ∧ (∀ x, c ⬝ᵥ s.v x = 1) := by
  have hpad : Bdd μ (fun x => padVec (normalized H f x)) 1 :=
    fun x hx => padVec_unit (normalize_bdd hH hf x hx)
  let s := complete hpad
  let B := tailCoord (Option V)
  let c := Bᵀ *ᵥ scalarCoord V
  have hb : Op B 2 := tailCoord_op _
  have he (x : X) : B *ᵥ s.v x = padVec (normalized H f x) := by
    unfold B s tailCoord
    rw [smul_mulVec,complete_decode,smul_smul]
    norm_num
  refine ⟨s,H • (tailCoord V * B),c,?_,?_,?_,?_⟩
  · convert ((tailCoord_op V).comp hb).scale hH.le using 1
    ring
  · exact (hb.transpose.eval (scalarCoord_norm V)).trans (by norm_num)
  · intro x
    rw [smul_mulVec,← mulVec_mulVec,he,tailCoord_apply,normalized_apply hH]
  · intro x
    unfold c
    rw [← mv_dot,he,scalarCoord_apply]

end LogRank.TangentOptimize
