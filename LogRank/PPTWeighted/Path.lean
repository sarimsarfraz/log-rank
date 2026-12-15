module
public import LogRank.PPTWeighted.Walk
public import LogRank.PPTWeighted.Compact
public import LogRank.PPTLimit.Main

/-!
# One limiting coupling chosen before the second encoder
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Block Table Limit

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]

/-- The finite sequence giving a table is retained, since its boundary
moments may be estimated after the second encoder is specified. -/
def Admits (μ : Law X) (ρ : X → State I) (n : ℕ) (q : Law (X × X)) : Prop :=
  ∃ (p : X → Law Unit) (G : State (X × Unit)), Good μ p G ∧
    ∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J),
      (∀ x, (σ x).A.PosDef) → ∀ T : Mat (I × J), T.IsHermitian →
      ∀ C U : ℝ, 0 < C → 0 ≤ U → Safe ρ σ T C U n G →
        |μ.E (fun x => score T (ρ x) (σ x)) -
          q.E (fun z => score T (ρ z.1) (σ z.2))| ≤
            √(C+U) * √(2 * holevo μ σ / n)

def Path (μ : Law X) (ρ : X → State I) (m : ℕ) (q : Law (X × X)) : Prop :=
  ∃ (U : State I) (p : ℕ → Law (X × X)) (f : ℕ → ℕ), U.A.PosDef ∧ StrictMono f ∧
    Tendsto (fun n z => p (f n) z) atTop (𝓝 (fun z => q z)) ∧
    ∀ n, Admits μ (fun x => smooth n U (ρ x)) m (p n)

theorem approximate (μ : Law X) (ρ : X → State I) (m : ℕ) (hm : 1 ≤ m)
    (hμ : ∀ x, 0 < μ x) (hρ : ∀ x, (ρ x).A.PosDef) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : Law (X × X), Coupling μ q ∧
      info μ q ≤ ((m:ℝ)-1)/2 * holevo μ ρ + δ ∧ Admits μ ρ m q := by
  obtain ⟨p,G,hG,hb⟩ := Block.start μ hμ δ hδ
  obtain ⟨q,hq,hi,ht⟩ := common hρ m hm hG
  exact ⟨q,hq,hi.trans (add_le_add le_rfl hb),p,G,hG,ht⟩

theorem path (μ : Law X) (ρ : X → State I) (m : ℕ) (hm : 1 ≤ m) (hμ : ∀ x, 0 < μ x) :
    ∃ q : Law (X × X), Coupling μ q ∧
      info μ q ≤ ((m:ℝ)-1)/2 * holevo μ ρ ∧ Path μ ρ m q := by
  obtain ⟨U,hU⟩ := full (mean μ ρ)
  choose p hp hi hs using fun n => approximate μ (fun x => smooth n U (ρ x))
    m hm hμ (fun _ => smooth_pos n hU _) (step n) (step_pos n)
  let a := ((m:ℝ)-1)/2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) (by norm_num)
  let t : ℕ → X × X → ℝ := fun n z => p n z
  have ht (n : ℕ) : cost μ (t n) ≤ a*((coin n).H + holevo μ ρ) + step n :=
    (hi n).trans (add_le_add (mul_le_mul_of_nonneg_left (holevo_upper μ n U ρ) ha) le_rfl)
  have hc (n : ℕ) : t n ∈ feasible μ (a*(log 2+holevo μ ρ)+1) := by
    have hb : (coin n).H ≤ log 2 := by
      simpa using (coin n).H_le_log_card univ (by simp)
    exact ⟨⟨(p n).nn,(hp n).1,(hp n).2.1⟩,(hp n).2.2,(ht n).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) ha) (step_le n))⟩
  obtain ⟨q,hq,f,hf,hlim⟩ := (compact μ _).tendsto_subseq hc
  exact ⟨hq.1.law,(toLaw hq).1,information_limit hf hlim ht,U,p,f,hU,hf,hlim,hs⟩

end LogRank.PPT.Weighted
