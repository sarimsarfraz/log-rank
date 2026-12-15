module
public import LogRank.TangentArity.SlotTest
public import LogRank.TangentArity.Pinch

/-! Reading a singleton marginal before and after pinching. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {A I W Y V : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype W] [Fintype Y] [Fintype V] [DecidableEq Y]

lemma inspection (F : Matrix (W × Y) V ℝ) (w : W → ℝ) :
    hs2 (inspectFront F w) = (((projector w) ⊗ₖ (1:Mat Y))*(F*Fᵀ)).trace := by
  let T := CubeJets.inject w (1:Mat Y)
  have he : inspectFront F w = Tᵀ * F := by
    ext i v
    simp [T,inspectFront,Matrix.mul_apply,Fintype.sum_prod_type,CubeJets.inject,
      Matrix.one_apply,mul_ite,ite_mul]
  have ht : T*Tᵀ = projector w ⊗ₖ (1:Mat Y) := by
    ext i j
    simp [T,CubeJets.inject,Matrix.mul_apply,Matrix.one_apply,projector,vecMulVec_apply,
      mul_ite,ite_mul,eq_comm]
  rw [he,← ht,hs2_trace,transpose_mul,transpose_transpose,← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

variable (j : Option A) (w : Words I {j} → ℝ)

lemma slot_inspect (F : Matrix (I × (A → I)) V ℝ) :
    hs2 (inspectFront (push (splitAtSet I {j}) * F) w) =
      (slotTest j w * (F*Fᵀ)).trace := by
  rw [inspection,slotTest,transpose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc _ Fᵀ,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

lemma slot_pinch (ρ : State (I × (A → I))) :
    (slotTest j w * pinch ρ).trace = (slotTest j w * ρ.A).trace := by
  cases j with
  | none => rw [slot_left,pinch_left]
  | some i =>
    obtain ⟨L,hL⟩ := slot_right i w
    rw [hL,pinch_right]

lemma slot_quad (v : I → ℝ) (h : vnorm v = 1) :
    quad (slotTest j w) (prodVec v (tensor A v)) = (v ⬝ᵥ readSlot j w)^2 := by
  rw [slotTest,quad_compress,split_prod]
  let f : Option A → I → ℝ := allSlots v v
  have hf (i) : f i = v := by cases i <;> rfl
  let x : Words I {j} → ℝ := product (fun i : ↥({j}:Finset (Option A)) => f i.val)
  let y : Words I ({j}ᶜ : Finset (Option A)) → ℝ :=
    product (fun i : ↥({j}ᶜ:Finset (Option A)) => f i.val)
  have hy : y ⬝ᵥ y = 1 := by
    rw [← vnorm_sq,show vnorm y = _ from product_norm (fun i : ↥({j}ᶜ:Finset (Option A)) => f i.val)]
    simp [hf,h]
  have hx : w ⬝ᵥ x = v ⬝ᵥ readSlot j w := by
    let e : I ≃ Words I {j} :=
      ⟨fun i _ => i,fun z => z ⟨j,mem_singleton_self _⟩,fun _ => rfl,fun z =>
        funext fun i => congrArg z (Subtype.ext (mem_singleton.mp i.property).symm)⟩
    rw [dotProduct,← e.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    have hx : x (e i) = v i := by
      simp [x,product,e,hf]
    rw [hx,mul_comm]
    rfl
  have hp : quad (projector w ⊗ₖ (1:Mat (Words I ({j}ᶜ : Finset (Option A))))) (prodVec x y) =
      quad (projector w) x * (y ⬝ᵥ y) := by
    rw [quad,kron_prodVec,one_mulVec,quad]
    simp only [prodVec,dotProduct,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine hp.trans ?_
  rw [hy,mul_one,quad_projector,hx]


variable {X : Type} [Fintype X] {μ : Law X} {m : ℕ}
  {u : Signal μ I} {S : Finset (Option (Fin m))}

lemma slot_bound (h : u.ensemble.Isotropic 2) (hs : S.card = 1) :
    Single (push (splitAtSet I S) * joinCols (filtered u (u.copies m))) (2/Fintype.card I) := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp hs
  intro z
  rw [slot_inspect,pinched_cov,slot_pinch,← Ensemble.mean_test]
  have hu := iso_spread h (readSlot i z)
  rw [read_sq] at hu
  refine le_trans (le_of_eq ?_) hu
  refine μ.E_congr fun x hx => ?_
  exact slot_quad i z _ (norm_unit u x hx)

end LogRank.TangentArity.Cut
