module
public import LogRank.TangentOptimize.Selected

/-! Variable register and its two families of disjoint coordinate projections. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

abbrev pos (j : Index J) : ℕ := j.val.val

lemma pos_le (j : Index J) : pos j ≤ J := Nat.le_of_lt_succ j.val.isLt

lemma le_pos (j : Index J) : 2 ≤ pos j := j.property

lemma pos_inj {i j : Index J} (h : pos i = pos j) : i = j :=
  Subtype.ext (Fin.ext h)

lemma index_card (J : ℕ) : (Fintype.card (Index J) : ℝ) ≤ J := by
  let f (i : Index J) : Fin J := ⟨pos i-1,by have := pos_le i; have := le_pos i; omega⟩
  have hi : Function.Injective f := by
    intro i j hij
    have hh : pos i-1 = pos j-1 := congrArg Fin.val hij
    exact pos_inj (by have := le_pos i; have := le_pos j; omega)
  exact_mod_cast (Fintype.card_le_of_injective _ hi).trans_eq (Fintype.card_fin J)

lemma sum_index {a : Index J → ℝ} {b : ℝ} (hb : 0 ≤ b) (ha : ∀ j, a j ≤ b) :
    ∑ j, a j ≤ (J:ℝ)*b := by
  refine (sum_le_sum fun j (_ : j ∈ (univ : Finset (Index J))) => ha j).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (index_card _) hb

abbrev Slots (A B : Index J → Type) := Σ j, A j ⊕ B j

lemma slot_card {N : ℝ} (hN : 0 ≤ N)
    (ha : ∀ j, (Fintype.card (A j) : ℝ) ≤ N)
    (hb : ∀ j, (Fintype.card (B j) : ℝ) ≤ N) :
    (Fintype.card (Slots A B) : ℝ) ≤ J*(2*N) := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  refine sum_index (by positivity) fun j => ?_
  rw [Fintype.card_sum,Nat.cast_add,two_mul]
  exact add_le_add (ha j) (hb j)

def fstMap (A B : Index J → Type) (j : Index J) : Matrix (A j) (Slots A B) ℝ :=
  (push fun x => Sigma.mk j (Sum.inl x))ᵀ

def sndMap (A B : Index J → Type) (j : Index J) : Matrix (B j) (Slots A B) ℝ :=
  (push fun x => Sigma.mk j (Sum.inr x))ᵀ

lemma fst_op (A B : Index J → Type) [∀ j, Fintype (A j)] [∀ j, Fintype (B j)] (j : Index J) :
    Op (fstMap A B j) 1 :=
  by
    unfold fstMap
    apply Op.transpose
    apply Op.push
    exact fun _ _ e => Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp e).2)

lemma snd_op (A B : Index J → Type) [∀ j, Fintype (A j)] [∀ j, Fintype (B j)] (j : Index J) :
    Op (sndMap A B j) 1 :=
  by
    unfold sndMap
    apply Op.transpose
    apply Op.push
    exact fun _ _ e => Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp e).2)

def stack (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ) (x : X) (i : Slots A B) :=
  Sum.elim (a i.1 x) (c i.1 x) i.2

omit [Fintype X] in
lemma fst_stack (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ) (x : X) (j : Index J) :
    fstMap A B j *ᵥ stack a c x = a j x := by
  ext i
  rw [fstMap,push_tr_apply]
  rfl

omit [Fintype X] in
lemma snd_stack (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ) (x : X) (j : Index J) :
    sndMap A B j *ᵥ stack a c x = c j x := by
  ext i
  rw [sndMap,push_tr_apply]
  rfl

lemma stack_bound {a : ∀ j, X → A j → ℝ} {c : ∀ j, X → B j → ℝ}
    (ha : ∀ j, Bdd μ (a j) 1) (hc : ∀ j, Bdd μ (c j) 1) (x : X) (hx : 0 < μ x) :
    stack a c x ⬝ᵥ stack a c x ≤ 2*J := by
  rw [dotProduct,Fintype.sum_sigma,mul_comm]
  refine sum_index (by norm_num) fun j => ?_
  rw [Fintype.sum_sum_type]
  change a j x ⬝ᵥ a j x + c j x ⬝ᵥ c j x ≤ 2
  rw [← vnorm_sq,← vnorm_sq]
  nlinarith only [pow_le_pow_left₀ (vnorm_nn _) (ha j x hx) 2,
    pow_le_pow_left₀ (vnorm_nn _) (hc j x hx) 2]

end LogRank.TangentOptimize
