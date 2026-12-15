module
public import LogRank.ScaleInput.Low

/-! Bounds on the input test on the full tensor space and after inserting
the low variables. -/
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


variable (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
  {A : Matrix (J → Z) (I → Z) ℝ} {f : I → Role T.Labels C.H}

include h q in
lemma pencil_raw (hm : Fintype.card I ≤ b.m) (ha : Small A) (i : I) :
    Op (selected i A C.A (b.B₁^Fintype.card (Rest i))) (b.largeBase G ^ 2) := by
  have hi := rest_count i
  have hB := q.B1X.pow (Fintype.card (Rest i))
  have hY := q.Y _ hB.nn (q.X_le_G hB (by omega))
  have hP := (zero_le_one.trans q.hP)
  have hs := (zero_le_one.trans q.hS)
  have hl : Op (canonical C.A) b.raw := h.valid.chart.raw.mono
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hP b.s.hm) (by positivity))
  exact (selected_op i ha hl hB.nn).mono (hY.mul q.rawY).le

include h q in
lemma pencil_cap (hm : Fintype.card I ≤ b.m) (hf : ∀ i, (f i).valid) (ha : Small A)
    (i : I) (x : X) (hx : 0 < μ x) :
    Op (slice (selected i A C.A (b.B₁^Fintype.card (Rest i))) (lowVector D f i x))
      b.inputCap := by
  refine ⟨zero_le_one.trans q.input1, fun y => ?_⟩
  rw [lowVector,selected_apply]
  have hr : vnorm (restProd i (fun j => D.normalized (f j) x)) ≤ 1 :=
    product_unit (fun j : Rest i => h.valid.unit q (hf j.val) x hx)
  have hp := (Op.of_small ha).on_right (Op.push (toLast (fun _ => Z) i).symm.injective)
  refine (vnorm_small hp.small _).trans ?_
  rw [vnorm_prod,vnorm_scale,abs_of_nonneg (pow_nonneg (zero_le_one.trans q.B1) _),
    ReplaceData.inputCap,mul_comm b.s.bound,mul_assoc (b.B₁^b.m)]
  have hi := rest_count i
  have hz := (mul_le_of_le_one_right (pow_nonneg (zero_le_one.trans q.B1)
    (Fintype.card (Rest i))) hr).trans (pow_le_pow_right₀ q.B1 (by omega : Fintype.card (Rest i) ≤ b.m))
  exact mul_le_mul hz ((h.valid.chart.bounded x hx).apply y) (vnorm_nn _) (q.B1X.pow b.m).nn

omit [Fintype X] [Fintype J] [DecidableEq J] in
lemma pencil_apply (D : Scenario T C) (A : Matrix (J → Z) (I → Z) ℝ)
    (f : I → Role T.Labels C.H) (hb : 0 < b.B₁) (i : I) (x : X) (y : C.H → ℝ) :
    slice (selected i A C.A (b.B₁^Fintype.card (Rest i))) (lowVector D f i x) *ᵥ y =
      A *ᵥ product (fun k => D.fields.eval (Function.update f i (.fixed y) k) x) := by
  rw [lowVector,selected_apply,undo_normalization D f i hb]
  exact selected_update D.fields f i A y x

end LogRank.ScaleModel.Scenario.Prepared
