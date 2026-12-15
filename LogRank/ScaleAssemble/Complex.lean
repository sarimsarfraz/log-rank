module
public import LogRank.ScaleAssemble.Signal
public import LogRank.ScaleProduct.Linear

/-! Complex test of a residual tensor after telescoping all output cuts. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ} {G : J → Gauge U}

variable {f : X → ∀ j, W j → ℂ} {g : X → H → ℂ}
  {y : U → ℝ}

def value (A : Matrix ((∀ j, W j) × H) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (f : ∀ j, W j → ℂ) (g : H → ℂ) :=
  evalPair A x y (product f) g

def avg (ν : Law X) (f : X → ∀ j, W j → ℂ) (j : J) := cmean ν (fun x => f x j)

def adjusted (A : Matrix ((∀ j, W j) × H) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (f m : ∀ j, W j → ℂ) (g t : H → ℂ) :=
  (productPair (product f) g - ∑ j, productPair (mixedWord j f m) t) ⬝ᵥ
    lift (A *ᵥ prodVec x y)

lemma cunit [DecidableEq J] {z : ∀ j, W j → ℂ} (h : ∀ j, cnorm (z j) ≤ 1) :
    cnorm (product z) ≤ 1 := by
  rw [cproduct_norm]
  simpa only [prod_const_one] using Finset.prod_le_prod₀ (s := univ) (g := fun _ => (1:ℝ))
    (fun i _ => cnorm_nn (z i)) (fun i _ => h i)

lemma comp_unit (j : J) (hf : ∀ x, 0 < ν x → ∀ j, cnorm (f x j) ≤ 1)
    (hg : ∀ x, 0 < ν x → cnorm (g x) ≤ 1) :
    cnorm (complement j (avg ν f) (cmean ν g)) ≤ 1 := by
  change cnorm (pair (product fun i : {i : J // i ≠ j} => avg ν f i.val) (cmean ν g)) ≤ 1
  rw [cnorm_pair]
  have h₁ (j : J) : cnorm (avg ν f j) ≤ 1 :=
    cmean_bound (f := fun x => f x j) (μ := ν) (fun x hx => hf x hx j)
  have h₂ := cunit (J := {i : J // i ≠ j}) (W := fun i => W i.val)
    (z := fun i => avg ν f i.val) (fun i => h₁ i.val)
  exact (mul_le_of_le_one_right (cnorm_nn _) (cmean_bound hg)).trans h₂

lemma value_at (j : J) (A : Matrix ((∀ j, W j) × H) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (f : ∀ j, W j → ℂ) (g : H → ℂ) :
    value A x y f g = evalPair (slot j A) x y (f j) (complement j f g) := by
  have he := regroup_complex j A f f g x y
  rw [self_word] at he
  exact he

lemma adjusted_eq (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (f m : ∀ j, W j → ℂ) (g t : H → ℂ) :
    adjusted A x y f m g t - value (subtractor A F) x y f g =
      ∑ j, (evalPair (slot j (F j)) x y (f j) (complement j f g) -
        evalPair (slot j A) x y (f j) (complement j m t)) := by
  simp only [adjusted,sub_dotProduct,sum_dotProduct,regroup_complex,Finset.sum_sub_distrib,
    ← value_at]
  rw [value,subtractor,eval_sub,eval_sum]
  change value A x y f g - _ - (value A x y f g - ∑ j, value (F j) x y f g) = _
  rw [sub_sub_sub_cancel_left]

end LogRank.ScaleAssemble
