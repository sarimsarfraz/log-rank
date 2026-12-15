module
public import LogRank.PPTWeighted.Control
public import LogRank.PPTSeek.Main

/-!
# A single table controls every permitted test on the finite sequence
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Table

variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}
    {ρ : X → State I} {σ : X → State J}

lemma potential_bounds (h : Good μ p G) (hσ : ∀ x, (σ x).A.PosDef) :
    0 ≤ potential μ G σ ∧ potential μ G σ ≤ holevo μ σ := by
  unfold potential holevo
  constructor <;> linarith only [h.entropy_lower hσ,h.entropy_upper hσ]

theorem walk (hρ : ∀ x, (ρ x).A.PosDef) (n : ℕ) (hn : 1 ≤ n) (hG : Good μ p G) :
    ∃ t ∈ feasible μ (bill μ p G + ((n:ℝ)-1)/2 * holevo μ ρ),
      ∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J),
        (∀ x, (σ x).A.PosDef) → ∀ T : Mat (I × J), T.IsHermitian →
        ∀ C U : ℝ, 0 < C → 0 ≤ U → Safe ρ σ T C U n G → ∀ s : ℝ, 0 < s →
          n*loss μ (fun x y => score T (ρ x) (σ y)) t ≤
            potential μ G σ/s + n*(s/2*(C+U)) := by
  induction n generalizing K with
  | zero => omega
  | succ n ih =>
    obtain ⟨t,ht,hchoose⟩ := Table.choose (μ := μ) (B := bill μ p G) (r := Block.paired G)
      (fun _ hz => hG.feasible hz)
    by_cases hn : n = 0
    · subst n
      refine ⟨t,by simpa using ht,?_⟩
      intro J _ _ σ hσ T hT C U hc hu hedge s hs
      rw [Safe] at hedge
      have ht := hchoose _ _ (append hG hρ hσ hT hc hu hedge.1 hs)
      rw [sub_div] at ht
      norm_num
      linarith only [ht,div_nonneg (potential_bounds (hG.extend hρ) hσ).1 hs.le]
    obtain ⟨q,hq,hl⟩ := ih (by omega) (hG.extend hρ)
    refine ⟨Seek.average n t q,?_,?_⟩
    · rw [Nat.cast_succ,add_sub_cancel_right]
      exact Seek.average_cost (Nat.cast_nonneg _) ht hq (hG.bill_add hρ)
    intro J _ _ σ hσ T hT C U hc hu hedge s hs
    rw [Safe] at hedge
    rw [Nat.cast_succ,Seek.average_loss (Nat.cast_nonneg _)]
    have ht := hchoose _ _ (append hG hρ hσ hT hc hu hedge.1 hs)
    rw [sub_div] at ht
    linarith only [ht,hl σ hσ T hT C U hc hu hedge.2 s hs]

lemma optimize {m a b D : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hd : 0 < D)
    (h : ∀ s : ℝ, 0 < s → m*b ≤ a/s + m*(s/2*D)) :
    b ≤ √D * √(2*a/m) := by
  rw [← Real.sqrt_mul hd.le,show D*(2*a/m) = 2*(a*D)/m by ring]
  apply Seek.optimize hm (mul_nonneg ha hd.le)
  intro s hs
  exact (h (s/D) (by positivity)).trans_eq (by field_simp)

theorem common (hρ : ∀ x, (ρ x).A.PosDef) (n : ℕ) (hn : 1 ≤ n) (hG : Good μ p G) :
    ∃ q : Law (X × X), Coupling μ q ∧
      info μ q ≤ ((n:ℝ)-1)/2 * holevo μ ρ + bill μ p G ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J),
        (∀ x, (σ x).A.PosDef) → ∀ T : Mat (I × J), T.IsHermitian →
        ∀ C U : ℝ, 0 < C → 0 ≤ U → Safe ρ σ T C U n G →
          |μ.E (fun x => score T (ρ x) (σ x)) -
            q.E (fun z => score T (ρ z.1) (σ z.2))| ≤
              √(C+U) * √(2 * holevo μ σ / n) := by
  obtain ⟨t,ht,hstep⟩ := walk hρ n hn hG
  refine ⟨ht.1.law,(toLaw ht).1,(toLaw ht).2.trans_eq (add_comm _ _),?_⟩
  intro J _ _ σ hσ T hT C U hc hu hedge
  have he (R : Mat (I × J)) (hR : R.IsHermitian) (hedge' : Safe ρ σ R C U n G) :
      loss μ (fun x y => score R (ρ x) (σ y)) t ≤ √(C+U)*√(2 * holevo μ σ / n) := by
    refine optimize (by exact_mod_cast hn : 0 < (n:ℝ)) (holevo_nn μ σ)
      (by positivity) (fun s hs => ?_)
    exact (hstep σ hσ R hR C U hc hu hedge' s hs).trans (add_le_add
      (div_le_div_of_nonneg_right (potential_bounds hG hσ).2 hs.le) le_rfl)
  have hl := he (-T) hT.neg hedge.neg
  simp only [score_neg,loss_neg] at hl
  exact abs_le.mpr ⟨neg_le.mp hl,he T hT hedge⟩

end LogRank.PPT.Weighted
