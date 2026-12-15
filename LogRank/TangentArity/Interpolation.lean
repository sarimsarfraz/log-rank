module
public import LogRank.TangentArity.Few
public import LogRank.ScaleModel.Pin

/-! Interpolate the original coefficient from the finite net of high directions. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer CubePower
open ScaleModel hiding word jet
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {m n p E m₀ L Lr : ℕ} {S k q C D Z : ℝ}

open Transport

omit [DecidableEq I] in
lemma word_gap {y y' : I → ℂ} (hy : cnorm y ≤ 1) (hy' : cnorm y' ≤ 1)
    (hd : cnorm (y-y') ≤ 1/q^16) :
    cnorm ((word y : (A → I) → ℂ) - word y') ≤ (Fintype.card A:ℝ)*(1/q^16) := by
  have he := (product_gap (I:=A) (T:=fun _ => I) (v:=fun _ => y) (w:=fun _ => y')
      (fun _ => hy) (fun _ => hy') (fun _ => hd) le_rfl)
  rw [one_pow,one_mul] at he
  exact he

lemma jet_form (f : (A → I) → ℂ) (R : Finset A) (v : I → ℂ) (w : Words I R → ℂ) :
    jet f R v ⬝ᵥ w = form f ∅ R v w (word v) := by
  rw [jet,part_test,form,dotProduct]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod_empty,one_mul,word,Transport.trim]
  rw [prod_coe_sort (∅∪R)ᶜ (fun i => v (a i)),empty_union]
  ring

namespace Trial
variable (h : Trial u F m n p E m₀ S k q C D Z L Lr)
include h

set_option maxHeartbeats 600000 in
lemma interpolate {x : X} (hx : 0 < μ x)
    {y y' z : I → ℂ} (hy : cnorm y ≤ 1) (hy' : cnorm y' ≤ 1)
    (hd : cnorm (y-y') ≤ 1/q^16) (hz : Diffuse u F (accuracy S p) z)
    (he : GridGood u F p S Z y' x) :
    Initial (lift (F *ᵥ u.v x)) p S Z y z := by
  intro T R hd' ht hr w hw
  refine (form_lip (T:=T) hz.1 hw (lift (F *ᵥ u.v x)) (word y) (word y')).trans ?_
  refine le_trans (add_le_add (he T R hd' ht hr z hz w hw) ?_) (h.g.exp_cost ht.le _)
  refine le_trans ?_ h.g.interpolate_cost
  have hs := h.g.pos
  have hq := h.g.room.pos
  refine mul_le_mul (h.rough hx) ?_ (cnorm_nn _) (by positivity)
  have hm : (Fintype.card (↥(T∪R)ᶜ):ℝ) ≤ S := by
    rw [Fintype.card_coe]
    exact h.length _
  exact (word_gap hy hy' hd).trans (mul_le_mul_of_nonneg_right hm (by positivity))

lemma large_jet {x : X} (hx : 0 < μ x) (R : Finset A) (hr : p ≤ R.card)
    (v : I → ℂ) (hv : cnorm v ≤ 1) (w : Words I R → ℂ) (hw : cnorm w ≤ 1) :
    ‖jet (lift (F *ᵥ u.v x)) R v ⬝ᵥ w‖ ≤ 10^4*√S*Z^2*(S^1000)^R.card := by
  rw [jet_form]
  refine (form_norm (T:=∅) hv hw (lift (F *ᵥ u.v x)) (word v)).trans ?_
  refine (mul_le_of_le_one_right (cnorm_nn _) (word_unit hv)).trans ?_
  refine (h.rough hx).trans ?_
  rw [← pow_mul]
  have he : 1 ≤ 10^4*√S*Z^2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_sqrt.mpr h.g.one))
      (one_le_pow₀ h.g.z)
  exact (pow_le_pow_right₀ h.g.one (by omega : p ≤ 1000*R.card)).trans
    (le_mul_of_one_le_left (pow_nonneg h.g.pos.le _) he)

end Trial
end LogRank.TangentArity.Cut
