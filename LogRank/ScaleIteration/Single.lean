module

public import LogRank.ScaleIteration.Project
public import LogRank.ScaleFock.Main
public import LogRank.ScaleNuclear.Dual

/-!
# From tested words to a nuclear-norm estimate on a Gram matrix
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

variable {X V H W I : Type} [Fintype X] [Fintype V] [Fintype H] [Fintype W]
    [Fintype I] [DecidableEq I] {μ : Law X} {n : ℕ} {T δ : ℝ}
    {v : X → V → ℝ}

/-- The initial family consists of a single variable of level `n`. -/
def singleton (n : ℕ) (v : X → V → ℝ) : Collection X where
  L := Unit
  fl := inferInstance
  U _ := V
  fu _ := inferInstance
  level _ := n
  u _ := v

lemma singleton_valid (hn : 9 ≤ n) (hd : (Fintype.card V:ℝ) ≤ T^n) (hv : Bdd μ v 1) :
    (singleton n v).Valid μ T n 2 := by
  refine ⟨?_,fun _ => hn,fun _ => le_rfl,?_,fun _ => hv⟩
  · change (Fintype.card Unit:ℝ) ≤ 2
    norm_num
  intro i
  change (Fintype.card V:ℝ) ≤ 2*T^n
  linarith only [hd,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

omit [Fintype X] [DecidableEq I] in
lemma singleton_budget (n : ℕ) (v : X → V → ℝ) :
    (singleton n v).budget (fun _ : I => ()) = Fintype.card I * (n-3) := by
  simp [Collection.budget,Collection.weight,singleton]

lemma nuclear_of_test (μ : Law X) (v : X → H → ℝ)
    (P : H → MvPolynomial W ℝ) (G : Mat H)
    (hg : ∀ i j, G i j = ScaleFock.inner (P i) (P j))
    (h : ∀ A : Mat H, Small A →
      |μ.E (fun x => v x ⬝ᵥ A *ᵥ v x) - ScaleTerminal.pair A P P| ≤ δ) :
    nuclear (second μ v - G) ≤ δ := by
  obtain ⟨A,ha,he⟩ := ScaleNuclear.polar (second μ v - G)
  have hm : (second μ v * Aᵀ).trace = μ.E (fun x => v x ⬝ᵥ Aᵀ *ᵥ v x) := by
    rw [← moment_self,moment_test]
    refine μ.E_congr fun x _ => ?_
    rw [mv_dot,dotProduct_comm,transpose_transpose]
  have hf : (G * Aᵀ).trace = ScaleTerminal.pair Aᵀ P P := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,hg,ScaleTerminal.pair]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [← he,ScaleNuclear.ip_flip,Matrix.sub_mul,trace_sub,hm,hf]
  exact (le_abs_self _).trans (h _ ha.transpose)

lemma singleton_nuclear {P : (singleton n v).Form W}
    (h : (singleton n v).Compare μ P (4*n) δ)
    (e : (I → V) ≃ H) (hi : Fintype.card I ≤ 2)
    (w : X → H → ℝ) (q : H → MvPolynomial W ℝ) (G : Mat H)
    (hv : ∀ x a, (∏ i, v x (e.symm a i)) = w x a)
    (hq : ∀ a, (∏ i, P () (e.symm a i)) = q a)
    (hg : ∀ i j, G i j = ScaleFock.inner (q i) (q j)) :
    nuclear (second μ w - G) ≤ δ := by
  apply nuclear_of_test μ w q G hg
  intro A hA
  have hp := push_small e.injective
  let B : Mat (I → V) := (push e)ᵀ * A * push e
  have hb : Small B := (hp.transpose.comp hA).comp hp
  have hc : (singleton n v).budget (fun _ : I => ()) +
      (singleton n v).budget (fun _ : I => ()) ≤ 4*n := by
    rw [singleton_budget]
    have he := Nat.mul_le_mul hi (Nat.sub_le n 3)
    omega
  have ht := h (fun _ : I => ()) (fun _ : I => ()) hc B hb
  let u := fun x => product (W := fun _ : I => V) (fun _ => v x)
  let p := product (W := fun _ : I => V) (fun _ => P ())
  change |μ.E (fun x => u x ⬝ᵥ B *ᵥ u x) - ScaleTerminal.pair B p p| ≤ δ at ht
  have hu (x : X) : push e *ᵥ u x = w x := funext fun a => by
    rw [push_apply]; exact hv x a
  have hqp : polyMap (push e) p = q := funext fun a => by
    rw [polyMap_push]; exact hq a
  simp only [B,← mulVec_mulVec,mv_dot (push e)ᵀ,transpose_transpose,hu] at ht
  rw [← pair_left,← pair_right,hqp] at ht
  exact ht

end LogRank.ScaleIteration
