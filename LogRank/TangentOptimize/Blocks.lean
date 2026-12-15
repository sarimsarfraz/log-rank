module
public import LogRank.TangentOptimize.Slots

/-! The active bilinear blocks and the frozen linear blocks. -/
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

variable {F : ∀ j, Matrix Y (A j × B j) ℝ} {b : ∀ j, A j → ℝ}
  {L : Index J → ℝ} {H Lstar : ℝ}

def nonlinear (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : ℕ) :
    Matrix Y (Slots A B × Slots A B) ℝ :=
  ∑ j, if pos j ≤ q then F j * (fstMap A B j ⊗ₖ sndMap A B j) else 0

def linear (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : ℕ) (b : ∀ j, A j → ℝ) :
    Matrix Y (Slots A B) ℝ :=
  ∑ j, if pos j ≤ q then 0 else ScaleModel.slice (F j) (b j) * sndMap A B j

def total (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : ℕ) (b : ∀ j, A j → ℝ) :=
  polynomial (nonlinear F q) (linear F q b)

def term (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : ℕ) (b : ∀ j, A j → ℝ)
    (x : Slots A B → ℝ) (j : Index J) : Y → ℝ :=
  F j *ᵥ prodVec (if pos j ≤ q then fstMap A B j *ᵥ x else b j) (sndMap A B j *ᵥ x)

lemma nonlinear_op (h : ∀ j, Op (F j) (L j)) (hl : Monotone L) (q : Index J) :
    Op (nonlinear F (pos q)) (J*L q) := by
  unfold nonlinear
  refine (Op.sum_bound (a := L q) ?_).mono ?_
  · intro j _
    split_ifs with hj
    · exact ((h j).mono (hl (show j ≤ q from hj))).on_right
        (by simpa using (fst_op A B j).kron (snd_op A B j))
    · exact (Op.zero _ _).mono (h q).nn
  · rw [card_univ]
    exact mul_le_mul_of_nonneg_right (index_card _) (h q).nn

lemma linear_op (h : ∀ j, Op (F j) (L j)) (hl : ∀ j, L j ≤ Lstar) (q : ℕ)
    (hs : 0 ≤ Lstar) (hh : 0 ≤ H) (hb : ∀ j, vnorm (b j) ≤ H) :
    Op (linear F q b) (J*(Lstar*H)) := by
  unfold linear
  refine (Op.sum_bound (a := Lstar*H) ?_).mono ?_
  · intro j _
    split_ifs
    · exact (Op.zero _ _).mono (by positivity)
    · exact ((h j).slice (b j)).on_right (snd_op A B j) |>.mono
        (mul_le_mul (hl j) (hb j) (vnorm_nn _) hs)
  · rw [card_univ]
    exact mul_le_mul_of_nonneg_right (index_card _) (by positivity)

omit [Fintype Y] in
lemma total_eq (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : ℕ) (b : ∀ j, A j → ℝ)
    (x : Slots A B → ℝ) : total F q b x = ∑ j, term F q b x j := by
  rw [total,polynomial,nonlinear,linear,sum_mulVec,sum_mulVec,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold term
  split_ifs
  · rw [zero_mulVec,add_zero,← mulVec_mulVec,kron_prodVec]
  · rw [zero_mulVec,zero_add,← mulVec_mulVec,slice_apply]

omit [Fintype Y] [Fintype X] in
lemma initial_total (F : ∀ j, Matrix Y (A j × B j) ℝ) (b : ∀ j, A j → ℝ)
    (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ) (x : X) :
    total F J b (stack a c x) = fit F a c x := by
  rw [total_eq,fit]
  refine sum_congr rfl fun j _ => ?_
  rw [term,ite_eq_left (pos_le j),fst_stack,snd_stack]

omit [Fintype Y] in
lemma final_total (F : ∀ j, Matrix Y (A j × B j) ℝ) (b : ∀ j, A j → ℝ)
    (x : Slots A B → ℝ) :
    total F 1 b x = ∑ j, ScaleModel.slice (F j) (b j) *ᵥ (sndMap A B j *ᵥ x) := by
  rw [total_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [term,ite_eq_right (show ¬ pos j ≤ 1 by have := le_pos j; omega),slice_apply]

end LogRank.TangentOptimize
