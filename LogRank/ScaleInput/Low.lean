module
public import LogRank.ScaleInput.Route

/-! The low side of the input test consists of the chart power and all
other slots of the actual word, each normalized by its pointwise bound. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel.Scenario.Prepared
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleAffine
open scoped Classical Matrix Kronecker


variable {X Z I J : Type} [Fintype X] [Fintype Z]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}


def lowVector (D : Scenario T C) (f : I → Role T.Labels C.H) (i : I) (x : X) :
    (Word C.U b.p × (Rest i → Z)) → ℝ :=
  prodVec (power b.p (C.u x)) (restProd i (fun j => D.normalized (f j) x))

omit [Fintype X] [Fintype Z] in
lemma undo_normalization (D : Scenario T C) (f : I → Role T.Labels C.H) (i : I)
    (hb : 0 < b.B₁) (x : X) :
    b.B₁^Fintype.card (Rest i) • restProd i (fun j => D.normalized (f j) x) =
      restProd i (fun j => D.fields.eval (f j) x) := by
  funext a
  simp only [Pi.smul_apply,restProd,product,normalized,smul_eq_mul,prod_mul_distrib,
    prod_const,card_univ,inv_pow,mul_inv_cancel_left₀ (pow_pos hb _).ne']

variable (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
  {f : I → Role T.Labels C.H} (hf : ∀ i, (f i).valid)
include h q

lemma low_dim (hm : Fintype.card I ≤ b.m) (i : I) :
    (Fintype.card (Word C.U b.p × (Rest i → Z)):ℝ) ≤ b.s.K^b.s.D := by
  have hi := rest_count i
  exact q.width_le (((q.width_d h.valid.chart.dim).wordCard b.p).prodCard
    ((q.width_z h.valid.output).functionCard (I := Rest i))) (by omega)

include hf

lemma low_unit (i : I) : Bdd μ (lowVector D f i) 1 := by
  intro x hx
  rw [lowVector,vnorm_prod]
  have hs : vnorm (restProd i (fun j => D.normalized (f j) x)) ≤ 1 :=
    product_unit (fun j : Rest i => h.valid.unit q (hf j.val) x hx)
  exact (mul_le_of_le_one_right (vnorm_nn _) hs).trans (h.valid.chart.unit.power _ x hx)

lemma low_readable (i : I) :
    Readable μ D.pack (b.largeBase G) (b.p+Fintype.card (Rest i)*(b.p+1))
      (b.p+Fintype.card (Rest i)*(b.p+2)) (lowVector D f i) := by
  have he := (activeRead q D μ).power b.p
  rw [mul_one] at he
  exact he.pair (Readable.product (fun j : Rest i => h.norm_role q (hf j.val)))

omit h q hf [DecidableEq J] in
lemma low_orders (hm : Fintype.card I + Fintype.card J ≤ b.m) (i : I) :
    b.p+Fintype.card (Rest i)*(b.p+1) ≤ b.length ∧
    b.p+Fintype.card (Rest i)*(b.p+2) ≤ b.m*(b.p+2) := by
  have hs := rest_count i
  have hi : Fintype.card (Rest i)+1 ≤ b.m := by omega
  have h1 := Nat.mul_le_mul_right (b.p+2) hi
  rw [Nat.add_mul,one_mul] at h1
  have h2 := Nat.mul_le_mul_left (Fintype.card (Rest i)) (show b.p+1 ≤ b.p+2 by omega)
  have h3 : b.m*(b.p+2) ≤ b.length := Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

end LogRank.ScaleModel.Scenario.Prepared
