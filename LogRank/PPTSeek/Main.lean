module
public import LogRank.PPTSeek.Mix
public import LogRank.PPTLimit.Start
public import LogRank.PPTMessage.Bit

/-!
# Uniform averaging of the successive couplings
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Table

theorem positive_of_append (h : Block.AppendStatement) : PositiveUniversal := by
  intro X I _ _ _ _ μ ρ m hm hμ hρ δ hδ
  obtain ⟨Φ,hΦ⟩ := h μ
  have walk (n : ℕ) (hn : 1 ≤ n) :
      ∀ {K : Type} [Fintype K] [DecidableEq K] {p : X → Law K} {G : State (X × K)},
      Good μ p G → ∃ t ∈ feasible μ (bill μ p G + ((n:ℝ)-1)/2 * holevo μ ρ),
        ∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J),
          (∀ x, (σ x).A.PosDef) → ∀ T : Mat (I × J), Test T → ∀ s : ℝ, 0 < s →
            n*loss μ (fun x y => score T (ρ x) (σ y)) t ≤ Φ G σ/s + n*(s/2) := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro K _ _ p G hG
      obtain ⟨q,W,hW,hb,hcert⟩ := (hΦ hG).2 ρ hρ
      obtain ⟨t,ht,hchoose⟩ := Table.choose (μ := μ) (B := bill μ p G) (r := Block.paired G) (fun _ hz => hG.feasible hz)
      by_cases hn : n = 0
      · subst n
        refine ⟨t,by simpa using ht,?_⟩
        intro J _ _ σ hσ T hT s hs
        have ht := hchoose _ _ (hcert σ hσ T hT s hs)
        rw [sub_div] at ht
        norm_num
        linarith only [ht,div_nonneg ((hΦ hW).1 σ hσ).1 hs.le]
      obtain ⟨r,hr,hl⟩ := ih (by omega) hW
      refine ⟨Seek.average n t r,?_,?_⟩
      · rw [Nat.cast_succ,add_sub_cancel_right]
        exact Seek.average_cost (Nat.cast_nonneg _) ht hr hb
      intro J _ _ σ hσ T hT s hs
      rw [Nat.cast_succ,Seek.average_loss (Nat.cast_nonneg _)]
      have ht := hchoose _ _ (hcert σ hσ T hT s hs)
      rw [sub_div] at ht
      linarith only [ht,hl σ hσ T hT s hs]
  obtain ⟨p,G,hG,hb⟩ := Block.start μ hμ δ hδ
  obtain ⟨t,ht,hstep⟩ := walk m hm hG
  refine ⟨ht.1.law,(toLaw ht).1,(toLaw ht).2.trans ?_,?_⟩
  · rw [add_comm]
    exact add_le_add le_rfl hb
  intro J _ _ σ hσ T hT
  have he (R : Mat (I × J)) (hR : Test R) :
      loss μ (fun x y => score R (ρ x) (σ y)) t ≤ √(2 * holevo μ σ / m) := by
    refine Seek.optimize (by exact_mod_cast hm : 0 < (m:ℝ)) (holevo_nn μ σ) (fun s hs => ?_)
    exact (hstep σ hσ R hR s hs).trans (add_le_add
      (div_le_div_of_nonneg_right ((hΦ hG).1 σ hσ).2 hs.le) le_rfl)
  have hl := he (-T) hT.neg
  simp only [score_neg,loss_neg] at hl
  exact abs_le.mpr ⟨neg_le.mp hl,he T hT⟩

end LogRank.PPT

