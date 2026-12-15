module

public import LogRank.ScaleIteration.Packing

/-!
# Dimensions and bounds for the high and retained stacks
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

variable {X V U : Type} [Fintype X] [Fintype U] [Fintype V] {F : Collection X}
  {T D W : ℝ} {μ ν : Law X} {n k : ℕ}

lemma pushed_back {e : U → V} (he : Injective e) (x : V → ℝ)
    (h : ∀ i, i ∉ Set.range e → x i = 0) :
    push e *ᵥ ((push e)ᵀ *ᵥ x) = x := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    conv_lhs => rw [← push_tr_apply e (push e *ᵥ ((push e)ᵀ *ᵥ x)) j,mulVec_mulVec,push_gram he,one_mulVec,push_tr_apply]
  have hne (j : U) : e j ≠ i := fun hij => hi ⟨j,hij⟩
  simp [mulVec,dotProduct,push,hne,h i hi]

abbrev Low (F : Collection X) (k : ℕ) :=
  Σ i : {i : F.L // F.level i ≤ k}, F.U i.val

def includeLow (k : ℕ) (z : Low F k) : F.Z := ⟨z.1.val,z.2⟩

omit [Fintype X] in
lemma includeLow_inj (k : ℕ) : Injective (includeLow (F := F) k) := by
  rintro ⟨⟨i,hi⟩,u⟩ ⟨⟨j,hj⟩,v⟩ h
  simp only [includeLow,Sigma.mk.injEq] at h
  rcases h with ⟨rfl,he⟩
  cases he
  rfl

omit [Fintype X] in
lemma retained_pull (F : Collection X) (k : ℕ) (W : ℝ) (x : X) :
    push (includeLow (F := F) k) *ᵥ
      ((push (includeLow k))ᵀ *ᵥ F.retained k W x) = F.retained k W x := by
  refine pushed_back (includeLow_inj k) _ ?_
  rintro ⟨i,z⟩ hi
  have hn : ¬ F.level i ≤ k := fun h => hi ⟨⟨⟨i,h⟩,z⟩,rfl⟩
  simp [Collection.retained,joinVec,hn]

lemma valid_shift {c : ℝ} (h : F.Valid μ T n W) (hs : Shift μ ν c) :
    F.Valid ν T n W :=
  ⟨h.count,h.lower,h.upper,h.dim,fun i => (h.unit i).shift hs⟩

lemma high_unit (h : F.Valid μ T n W) (hw : 1 ≤ W) (k : ℕ) :
    Bdd μ (F.high k W) 1 := by
  intro x hx
  refine joinVec_unit hw h.count fun i => ?_
  split
  · exact h.unit i x hx
  simp

lemma retained_unit (h : F.Valid μ T n W) (hw : 1 ≤ W) (k : ℕ) :
    Bdd μ (F.retained k W) 1 := by
  intro x hx
  refine joinVec_unit hw h.count fun i => ?_
  split
  · exact h.unit i x hx
  simp

lemma output_card (h : F.Valid μ T n W) (hw : 1 ≤ W) (ht : 1 ≤ T) :
    (Fintype.card F.Z:ℝ) ≤ W * W * T^n := by
  have h₁ := zero_le_one.trans hw
  have h₂ := zero_le_one.trans ht
  rw [mul_assoc]
  exact sum_dim (by positivity) h.count fun i =>
    (h.dim i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (h.upper i)) h₁)

lemma low_card (h : F.Valid μ T n W) (hw : 1 ≤ W) (ht : 1 ≤ T) (k : ℕ) :
    (Fintype.card (Low F k):ℝ) ≤ W * W * T^k := by
  have h₁ := zero_le_one.trans hw
  have h₂ := zero_le_one.trans ht
  have hcount : (Fintype.card {i : F.L // F.level i ≤ k}:ℝ) ≤ W :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans h.count
  rw [mul_assoc]
  exact sum_dim (by positivity) hcount fun i =>
    (h.dim i.val).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht i.property) h₁)

end LogRank.ScaleIteration
