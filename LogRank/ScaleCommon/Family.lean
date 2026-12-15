module
public import LogRank.ScaleCommon.Spec
public import LogRank.ScaleModel.Main

/-! The initial collection and its mixed rectangular trace duality. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCommon
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleModel ScaleTransfer ScaleFock
variable {α C K T H δ : ℝ} {n d : ℕ}
  {X L I J W : Type} [Fintype X] [Fintype L] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Fintype W] {V : L → Type} [∀ l, Fintype (V l)]
  {μ ν : Law X} {f : ∀ l, X → V l → ℝ} {P : ∀ l, V l → MvPolynomial W ℝ}

/-- Every initial field has level n and carries weight n−3. -/
abbrev family (n : ℕ) (f : ∀ l, X → V l → ℝ) : Collection X :=
  ⟨L,inferInstance,V,inferInstance,fun _ => n,f⟩

lemma family_valid (hn : 9 ≤ n) (hh : 1 ≤ H)
    (hl : (Fintype.card L:ℝ) ≤ H) (hv : ∀ l, (Fintype.card (V l):ℝ) ≤ T^n)
    (hf : ∀ l, Bdd μ (f l) 1) : (family n f).Valid μ T n (2*H) := by
  refine ⟨hl.trans (by linarith only [hh]),fun _ => hn,fun _ => le_rfl,?_,hf⟩
  intro l
  exact (hv l).trans (le_mul_of_one_le_left
    ((Nat.cast_nonneg (α := ℝ) _).trans (hv l)) (by linarith only [hh]))

omit [Fintype X] [DecidableEq I] in
lemma family_budget (n : ℕ) (f : ∀ l, X → V l → ℝ) (a : I → L)
    (hi : Fintype.card I ≤ d) : (family n f).budget a ≤ d*n := by
  simp only [Collection.budget,Collection.weight,sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul hi (Nat.sub_le n 3)

omit [Fintype L] in
lemma observed_trace (ν : Law X) (f : ∀ l, X → V l → ℝ) (a : I → L) (b : J → L)
    (A : Matrix (∀ i, V (a i)) (∀ j, V (b j)) ℝ) :
    (observed ν f a b * Aᵀ).trace =
      actualTest ν Aᵀ (fun i => f (a i)) (fun j => f (b j)) := by
  rw [observed,moment_test,transpose_transpose]
  refine ν.E_congr fun x _ => ?_
  rw [mv_dot A,dotProduct_comm]
  rfl

omit [Fintype L] in
lemma predicted_trace (P : ∀ l, V l → MvPolynomial W ℝ) (a : I → L) (b : J → L)
    (A : Matrix (∀ i, V (a i)) (∀ j, V (b j)) ℝ) :
    (predicted P a b * Aᵀ).trace =
      formalTest Aᵀ (fun i => P (a i)) (fun j => P (b j)) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,predicted,Matrix.of_apply,formalTest]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

lemma family_matches (h : (family n f).Compare ν P (weightLimit n d) δ) :
    Matches ν f P d δ := by
  intro I J _ _ _ _ hi hj a b
  have hw := (Nat.add_le_add (family_budget n f a hi) (family_budget n f b hj)).trans
    (ample n d)
  obtain ⟨A,ha,he⟩ := ScaleNuclear.polar (observed ν f a b - predicted P a b)
  rw [← he,ScaleNuclear.ip_flip,Matrix.sub_mul,trace_sub,observed_trace,predicted_trace]
  exact (le_abs_self _).trans (h a b hw Aᵀ ha.transpose)

end LogRank.ScaleCommon
