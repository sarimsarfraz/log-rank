module
public import LogRank.PowersEntropy.Tests.Classical
public import LogRank.PowersEntropy.Tensor.Groups

/-!
# The comparison for arbitrary assignments of slots to shared inputs
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I J G ι X : Type} [Fintype I] [DecidableEq I]
  [Fintype G] [DecidableEq G] [Fintype ι] [Fintype X] [Fintype J]

namespace Ensemble
variable (e : Ensemble X ι) (N : ℕ) (p : I → G)

def arrangement (N : ℕ) (I ι : Type) : (Fin N → I → ι) ≃ (Fin N × I → ι) :=
  (Equiv.curry (Fin N) I ι).symm

def across (N : ℕ) (p : I → G) (z : Fin N × I) : G := p z.2

lemma repeat_copies :
    ((e.copies I).copies (Fin N)).state =
      (e.copies (Fin N × I)).state.pull (arrangement N I ι) := by
  apply state_pull ((e.copies I).copies (Fin N)) (e.copies (Fin N × I)) _ rfl
  intro x a
  exact (Fintype.prod_prod_type (fun z : Fin N × I => e.s x (a z.1 z.2))).symm

lemma repeat_groups :
    ((e.groups p).copies (Fin N)).state =
      (e.groups (across N p)).state.pull (arrangement N I ι) := by
  apply state_pull ((e.groups p).copies (Fin N)) (e.groups (across N p)) _ rfl
  intro x a
  exact (Fintype.prod_prod_type (fun z : Fin N × I => e.s (x (p z.2)) (a z.1 z.2))).symm

def acrossEquiv (N : ℕ) (p : I → G) (g : G) :
    Fiber (across N p) g ≃ Fiber p g × Fin N where
  toFun z := (⟨z.1.2,z.2⟩,z.1.1)
  invFun z := ⟨(z.2,z.1.1),z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] [Fintype G] in
lemma across_card (g : G) :
    Fintype.card (Fiber (across N p) g) = Fintype.card (Fiber p g) * N := by
  rw [Fintype.card_congr (acrossEquiv N p g),Fintype.card_prod,Fintype.card_fin]

lemma repeat_ac :
    ((e.copies I).copies (Fin N)).state.AC ((e.groups p).copies (Fin N)).state := by
  rw [repeat_copies,repeat_groups]
  exact State.pull_ac _ _ _ (e.groups_ac _)

lemma repeat_rel [DecidableEq ι] :
    ((e.copies I).copies (Fin N)).state.rel ((e.groups p).copies (Fin N)).state =
      (∑ g, e.H (Fintype.card (Fiber p g) * N)) - e.H (Fintype.card I * N) := by
  rw [repeat_copies,repeat_groups,State.pull_rel,groups_rel,Fintype.card_prod,
    Fintype.card_fin,Nat.mul_comm]
  simp only [across_card]

end Ensemble

variable [DecidableEq ι]

theorem grouped_comparison (e : Ensemble X ι) {m N : ℕ} (p : Fin m → G)
    (M : Measurement J (Fin m → ι)) {q : J → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hq : ∀ j, 0 ≤ q j)
    (hbad : (e.μ.samples G).prob (M.deviation (e.groups p) q ε) ≤ ε^N) :
    (N:ℝ) * testKL (M.mass (e.ρ m)) q ε ≤
      (∑ g, e.H (Fintype.card (Fiber p g) * N)) - e.H (m*N) + log 2 := by
  have hb : (e.groups p).μ.prob (M.deviation (e.groups p) q ε) ≤ ε ^ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact hbad
  have h := M.compare (e.copies (Fin m)) (e.groups p) hε hq hb (e.repeat_ac N p)
  rw [e.repeat_rel,Fintype.card_fin,Fintype.card_fin] at h
  exact h

end LogRank.PowersEntropy
