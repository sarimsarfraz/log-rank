module
public import LogRank.TangentOptimize.Weave

/-! Exact programmed operators, with additive costs for tensor registers. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def Realizes (μ : Law X) (A : X → Matrix Y Z ℝ) (K W D : ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (s : Signal μ S) (B : Matrix (Y × S) (Z × S) ℝ),
    (Fintype.card S : ℝ) ≤ K^D ∧ Op B W ∧ ∀ x, 0 < μ x → A x = evaluate B (s.v x)

variable {A : X → Matrix Y V ℝ} {B : X → Matrix V Z ℝ}
  {K W W' R D D' E' : ℝ} {ν : Law X}

lemma Realizes.const (μ : Law X) (K : ℝ) {A : Matrix Y V ℝ} (ha : Op A W) :
    Realizes μ (fun _ => A) K W 0 := by
  let s := unitSignal μ
  refine ⟨Unit,_,s,A ⊗ₖ (1 : Mat Unit),?_,?_,fun x hx => (evaluate_const _ (s.unit x hx)).symm⟩
  · simp
  · simpa only [mul_one] using ha.kron (Op.one Unit)

lemma Realizes.bound (h : Realizes μ A K W D) {x : X} (hx : 0 < μ x) : Op (A x) W := by
  obtain ⟨_,_,s,_,_,ha,he⟩ := h
  rw [he x hx]
  exact evaluate_op ha (signal_norm s hx)

lemma Realizes.mono (h : Realizes μ A K W D) (hk : 1 ≤ K) (hw : W ≤ W') (hd : D ≤ D') :
    Realizes μ A K W' D' := by
  obtain ⟨S,i,s,B,hc,ha,he⟩ := h
  exact ⟨S,i,s,B,hc.trans (Real.rpow_le_rpow_of_exponent_le hk hd),ha.mono hw,he⟩

lemma Realizes.restrict (h : Realizes μ A K W D) (hν : ν.AC μ) : Realizes ν A K W D := by
  obtain ⟨S,i,s,B,hc,ha,he⟩ := h
  exact ⟨S,i,⟨s.v,fun x hx => s.unit x (hν x hx)⟩,B,hc,ha,fun x hx => he _ (hν _ hx)⟩

lemma Realizes.comp (h : Realizes μ A K W D) (g : Realizes μ B K R E') (hk : 0 < K) :
    Realizes μ (fun x => A x * B x) K (W*R) (D+E') := by
  obtain ⟨S,i,s,F,hc,ha,he⟩ := h
  obtain ⟨P,j,t,G,hc',hb,hf⟩ := g
  refine ⟨S × P,_,s.prod t,joined F G,?_,joined_op ha hb,fun x hx => ?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,Real.rpow_add hk]
    exact mul_le_mul hc hc' (Nat.cast_nonneg _) (by positivity)
  · dsimp only
    rw [he x hx,hf x hx,← joined_eval]
    rfl

lemma Realizes.add_const (h : Realizes μ A K W D) {C : Matrix Y V ℝ} (hc : Op C R) :
    Realizes μ (fun x => A x + C) K (W+R) D := by
  obtain ⟨S,i,s,F,hd,ha,he⟩ := h
  have hh := hc.kron (Op.one S)
  rw [mul_one] at hh
  refine ⟨S,i,s,_,hd,ha.add hh,fun x hx => ?_⟩
  dsimp only
  conv_lhs => rw [he x hx,← evaluate_const C (s.unit x hx)]
  simp only [evaluate, Matrix.mul_add, Matrix.add_mul]

end LogRank.TangentOptimize
