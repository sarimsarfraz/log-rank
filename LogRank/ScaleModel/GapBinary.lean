module
public import LogRank.ScaleModel.JointGap

/-! Expanding one primitive pair at a time controls the entire discrepancy. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer
variable {X Z H J : Type} [Fintype X] [Fintype Z] [Fintype H] [Fintype J] [DecidableEq J]
  {μ : Law X} {K : X → Matrix (J → Z) H ℝ} {f : J → TwinField X Z}
  {z r : X → H → ℝ} {x y : X} {B R M : ℝ}

lemma gap_binary {m : ℕ} {p : TwinField X Z → Prop} (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hp : ∀ g : J → TwinField X Z, (∀ j, p (g j)) → |jointGap μ K z g| ≤ R)
    (hf : ∀ j, Binary p B (f j)) (hm : Fintype.card J ≤ m) :
    |jointGap μ K z f| ≤ (1+B)^m*R := by
  have hh (s : Finset J) (g : J → TwinField X Z)
      (hg : ∀ j ∈ s, Binary p B (g j)) (hg' : ∀ j ∉ s, p (g j)) :
      |jointGap μ K z g| ≤ (1+B)^s.card*R := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      simpa using hp g (fun j => hg' j (notMem_empty j))
    | @insert i s hi ih =>
      have hs (u : TwinField X Z) (hu : p u) :
          |jointGap μ K z (Function.update g i u)| ≤ (1+B)^s.card*R := by
        apply ih
        · intro j hj
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
          exact hg _ (mem_insert_of_mem hj)
        · intro j hj
          by_cases he : j=i
          · rw [he,Function.update_self]
            exact hu
          · rw [Function.update_of_ne he]
            exact hg' j (by simp [he,hj])
      obtain ⟨u,v,c,hu,hv,hc,he⟩ := hg i (mem_insert_self _ _)
      have H := gap_linear μ K z g i u v c
      rw [← he,Function.update_eq_self] at H
      rw [H,card_insert_of_notMem hi,pow_succ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact (add_le_add (hs u hu) (mul_le_mul hc (hs v hv) (abs_nonneg _) hb)).trans
        (le_of_eq (by ring))
  refine (hh univ f (fun j _ => hf j) (fun j hj => (hj (mem_univ _)).elim)).trans ?_
  rw [card_univ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hm) hr

end LogRank.ScaleModel
