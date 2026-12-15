module
public import LogRank.TangentFactor.Select

/-!
# The selected component supplies a two-factor witness
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Cut
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
  {μ ν ρ : Law X} {T : Matrix (V × W) U ℝ} {δ r k d d' : ℝ}
  {a : X → U → ℝ} {b : X → V → ℝ}

def Pair (μ ρ : Law X) (a : X → U → ℝ) (r k d : ℝ) : Prop :=
  ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (M : Matrix U (V × W) ℝ),
    Small M ∧
    (Fintype.card V:ℝ) ≤ r ∧
    (Fintype.card W:ℝ) ≤ (Fintype.card U:ℝ) * r ∧
    (∀ z : V → ℝ, μ.E (fun x =>
      vnorm (fun w => ∑ v, z v * (Mᵀ *ᵥ a x) (v,w))^2) ≤ k * vnorm z^2) ∧
    ∃ (f : X → V → ℝ) (g : X → W → ℝ), Bdd ρ f 1 ∧ Bdd ρ g 1 ∧
      ∀ x, 0 < ρ x → d ≤ a x ⬝ᵥ (M *ᵥ prodVec (f x) (g x))

lemma extract (q : Thin T δ) (c : Bands ν (q.image b) r⁻¹)
    (h : Small T) (hr : 0 < r) (hk : 0 ≤ k) (hd : d' ≤ d)
    (hν : Shift ν ρ (log (1/d))) (hb : Bdd ν b 1)
    (hm : ∀ z : V → ℝ, μ.E (fun x => vnorm (test T (a x) z)^2) ≤ k * vnorm z^2)
    (ht : ∀ x, 0 < ρ x → d ≤ q.score c a x) : Pair μ ρ a r k d' := by
  let A := q.embed c
  let R := compress (project Aᵀ T)
  have hs : Small R := compress_small (Cut.project_op (q.embed_op c).transpose (Op.of_small h)).small
  have he (x : X) (z : c.I → ℝ) :
      vnorm (test R (a x) z)^2 = vnorm (test T (a x) (A *ᵥ z))^2 := by
    rw [compress_test,test_project]
  have hw := (inv_mul_le_iff₀ hr).mp c.size
  rw [mul_one] at hw
  refine ⟨c.I,c.I × U,inferInstance,inferInstance,Rᵀ,(Op.of_small hs).transpose.small,
    hw,?_,?_,?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
  · intro z
    simp only [transpose_transpose]
    have ht (x : X) :
        (fun w => ∑ v, z v * (R *ᵥ a x) (v,w)) = test R (a x) z :=
      funext fun _ => (test_apply _ _ _ _).symm
    simp only [ht,he]
    exact (hm (A *ᵥ z)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (vnorm_nn _) (vnorm_small (q.embed_op c).small _) _) hk)
  · choose g hg hg' using fun x => achieve R (a x) (q.strong c x)
    refine ⟨q.strong c,g,(q.strong_bound c hb).shift hν,fun x _ => hg x,fun x hx => ?_⟩
    rw [hg']
    refine hd.trans ((ht x hx).trans ?_)
    exact le_of_sq_le_sq (ge_of_eq (he x _)) (vnorm_nn _)

end LogRank.TangentArity.Prune

