module
public import LogRank.TangentQuantum.Pencil

/-! A single rare-label estimate for all columns of a test. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {u : Signal μ U} {A : Matrix (U × Z) E ℝ} {K D e C R G q ε : ℝ} {L : ℕ}

def cut (G : ℝ) (F : X → Matrix Z E ℝ) (z : X) : Matrix Z E ℝ :=
  if Op (F z) G then F z else 0

structure Controlled (μ : Law X) (F : X → Matrix Z E ℝ) (R G q : ℝ) : Prop where
  nonneg : 0 ≤ R
  gain : 0 ≤ G
  large : ∀ z, 0 < μ z → Op (F z) R
  tail : μ.prob (fun z => ¬Op (F z) G) ≤ q

variable {F : X → Matrix Z E ℝ}

omit [Fintype X] in
lemma cut_op (hG : 0 ≤ G) (F : X → Matrix Z E ℝ) (z : X) :
    Op (cut G F z) G := by
  unfold cut
  split
  · assumption
  · exact (Op.zero _ _).mono hG

lemma Controlled.rest (h : Controlled μ F R G q) {z : X} (hz : 0 < μ z) :
    Op (F z - cut G F z) R := by
  unfold cut
  split
  · rw [sub_self]
    exact (Op.zero _ _).mono h.nonneg
  · rw [sub_zero]
    exact h.large _ hz

omit [Fintype X] in
lemma cut_eq {z : X} (h : Op (F z) G) : F z - cut G F z = 0 := by simp [cut,h]

lemma pencil_tail (hop : Operator C L) (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R)
    (he : 0 < e) (he' : e ≤ 1) (hsize : (2+D+1/e+log (2*R))^L ≤ log K)
    (hd : 0 < Fintype.card U)
    (hU : (Fintype.card U : ℝ) ≤ K^D) (hE : (Fintype.card E : ℝ) ≤ K^D)
    (hZ : (Fintype.card Z : ℝ) ≤ K^D)
    (hu : Dilute μ u.v ε) (hs : Scalar μ K e u.v) (hε : R^2 * ε ≤ 1)
    (hA : Admissible A R) :
    Controlled μ (pencil u A (Fintype.card U)) R (2 * multiplier C D e)
      (exp (-(K^(e/2)))) := by
  have hg : 0 ≤ 2 * multiplier C D e := by unfold multiplier; positivity
  refine ⟨hA.2.nn,hg,fun _ hz => pencil_op hA hz,?_⟩
  refine le_trans ?_ (hop hK hD hR he he' zero_lt_one le_rfl (by rwa [div_one])
    hU hE hZ μ u.v _ hA.2.bound (signal_bdd u) hs)
  apply μ.prob_mono
  intro z h
  by_contra! ht
  apply h
  refine ⟨hg,fun w => ?_⟩
  rw [pencil_apply]
  have hw := pencil_mean hA hu hε hd w
  have hc := ht w
  apply le_of_sq_le_sq _ (mul_nonneg hg (vnorm_nn _))
  rw [mul_pow,mul_pow,vnorm_sq w]
  refine hc.trans ?_
  rw [mul_assoc]
  calc
    _ ≤ multiplier C D e ^ 2 * (3*(w ⬝ᵥ w) + 1^2 * (w ⬝ᵥ w)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hw _) (sq_nonneg _)
    _ = _ := by ring

end LogRank.TangentQuantum
