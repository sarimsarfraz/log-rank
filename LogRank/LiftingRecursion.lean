module
public import LogRank.LiftSpec
public import LogRank.Rounds

/-! Bootstrapping a single Walsh projection step to a worst-case decision tree. -/
@[expose] public section
noncomputable section
open scoped Classical
open Real
namespace LogRank

private def binaryInv (D R : ℕ) : Invariant := fun G _ _ Q f =>
  (∀ x : G, x + x = 0) ∧ (∀ q, Q q) ∧
  Protocol (fun x y => f (x + y)) D ∧ sparsity f ≤ R

theorem lifting_of_step (step : LiftStep) : XorLifting := by
  obtain ⟨C, hC, step⟩ := step
  refine ⟨64 * C, by linarith, ?_⟩
  intro m f D hD
  let R := sparsity f
  let L := Real.log (2 * (R : ℝ))
  let T := 8 * C * ((D : ℝ) + 1) * L ^ 3
  have hL : 1 / 2 ≤ L := log_size_lower (sparsity_pos f)
  have hT : 1 ≤ T := by
    unfold T
    calc
      (1:ℝ) = 8 * 1 * (0 + 1) * (1 / 2) ^ 3 := by norm_num
      _ ≤ _ := by gcongr; positivity
  have hround : OneRound (binaryInv D R) T := by
    intro G _ _ Q g hg
    obtain ⟨hG, hQ, hP, hs⟩ := hg
    by_cases h : 2 ≤ sparsity g
    · right
      obtain ⟨B, hc, hu⟩ := step G hG g D hP h
      refine ⟨B, fun q _ => hQ q, hc.trans ?_, fun a => ?_⟩
      · have ht : 0 < sparsity g := sparsity_pos g
        have hl : 0 ≤ log (2 * (sparsity g : ℝ)) := by linarith [log_size_lower ht]
        unfold T L
        have hc' : C ≤ 8 * C := by linarith
        have hp : 0 ≤ C := by linarith
        gcongr
      · refine ⟨(Nat.mul_le_mul_left 8 (sparsity_slice_le_quotient g B a)).trans hu, ?_,
          ?_, slice_protocol hP _ _, (sparsity_slice_le g _ a).trans hs⟩
        · intro x
          exact Subtype.ext (hG x)
        · intro t
          obtain ⟨q, hq⟩ := res_surjective _ t
          exact ⟨q, hQ q, hq⟩
    · left
      refine ⟨_, Queries.all_support (f := g) (Q := Q) (fun s _ => hQ s), le_trans ?_ hT⟩
      exact_mod_cast (show sparsity g ≤ 1 by omega)
  have hstart : binaryInv D R (Cube m) (fun _ => True) f :=
    ⟨cube_double m, fun _ => trivial, hD, le_rfl⟩
  obtain ⟨n, hn, hc⟩ := rounds (by linarith) hround hstart
  refine ⟨n, hn.toParityTree (cube_double m), hc.trans_eq ?_⟩
  unfold T L R
  ring

end LogRank
