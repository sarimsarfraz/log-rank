module
public import LogRank.TangentOptimize.Spent
public import LogRank.TangentOptimize.Progress

/-! The product fit supplies the first feasible state. -/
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

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

lemma initial (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ)
    (ha : ∀ j, Bdd t.μ (a j) 1) (hc : ∀ j, Bdd t.μ (c j) 1)
    (hs : ∀ x, 0 < t.μ x → t.s ≤ score (t.u x) (fit t.F a c x)) :
    t.ready 0 := by
  let q : Index J := ⟨⟨J,Nat.lt_succ_self _⟩,t.cost.count⟩
  have he : pos q = J := rfl
  have hb (j : Index J) : vnorm (0 : A j → ℝ) ≤ t.H := vnorm_zero.le.trans t.cost.hp.le
  refine ⟨t.μ,q,fun _ => 0,stack a c,by rw [zero_add,he],t.none_spent,hb,?_⟩
  intro x hx
  have hh := stack_bound ha hc x hx
  have hf : vnorm (stack a c x) ≤ t.H := by
    refine le_of_sq_le_sq ?_ t.cost.hp.le
    rw [vnorm_sq]
    exact hh.trans (t.cost.hj.trans (le_self_pow₀ t.cost.h_one (by decide)))
  have hu := hs x hx
  rw [← initial_total t.F (fun _ => 0)] at hu
  rw [he,t.level_zero]
  exact t.cost.candidate _ _ (t.rad_pos q) (t.rad_low q)
    (departure (fst_op A B q) hf (hb q)) hh hu

end Trial

end LogRank.TangentOptimize
