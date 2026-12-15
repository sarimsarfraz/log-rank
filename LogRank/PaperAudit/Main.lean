module
public import LogRank.PaperAudit.Equivalence
public import LogRank.PaperAudit.Limit
public import LogRank.ScaleBridge.Complete
public import LogRank.ScaleAsymptotic.Main

/-! End-to-end check with independent protocol semantics and literal matrix entries. -/
@[expose] public section
noncomputable section
namespace LogRank.PaperAudit
open ScaleAsymptotic Real

theorem paper : Paper := equivalence.mp scale_bound
theorem paper_subpower : PaperSubpower := subpower_equivalence.mp general_subpower

theorem literal_little_o (A ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 4 ≤ R ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
      (∀ x y, M x y = 0 ∨ M x y = 1) →
      let r := (M.rank:ℝ)
      R ≤ r → (D (readBit M):ℝ) < ε * r^(1/(log (log r))^A) := by
  obtain ⟨R,hR,h⟩ := little_o scale_bound A hε
  refine ⟨R,hR,?_⟩
  intro X Y _ _ M hm r hr
  have h' := h bit bit_injective (readBit M)
  dsimp only at h'
  have he : (Matrix.of fun x y => bit (readBit M x y)) = M := code_read hm
  rw [he] at h'
  obtain ⟨n,hn,hb⟩ := (h' hr).1
  exact (Nat.cast_le.mpr (optimal.mp hn)).trans_lt hb

end LogRank.PaperAudit
