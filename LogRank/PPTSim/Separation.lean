module
public import LogRank.PPTSim.Distribution

/-! Distinguishing the averaged messages of cells using their chosen columns. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


lemma score_mean (μ : Law X) (ρ : X → State I) (σ : State J) (T : Mat (I × J)) :
    score T (mean μ ρ) σ = μ.E fun x => score T (ρ x) σ := by
  have he : (mean μ ρ).A ⊗ₖ σ.A = ∑ x, μ x • ((ρ x).A ⊗ₖ σ.A) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [mean,kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,
      Finset.sum_mul,smul_mul_assoc]
  unfold score
  rw [he,Matrix.mul_sum,trace_sum,Complex.re_sum]
  simp only [Law.E,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]

def Margin (b : Bool) (γ t : ℝ) : Prop :=
  if b then 1/2+γ ≤ t else t ≤ 1/2-γ

lemma margin_gap {a b : Bool} {γ r s : ℝ} (ha : Margin a γ r) (hb : Margin b γ s)
    (hne : a ≠ b) (hγ : 0 < γ) : 4*γ^2 ≤ (r-s)^2 := by
  cases a <;> cases b <;> simp [Margin] at ha hb hne
  · nlinarith only [hγ,ha,hb,sq_nonneg (r-s+2*γ),show (r-s+2*γ)*γ ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le]
  · nlinarith only [hγ,ha,hb,sq_nonneg (r-s-2*γ),show 0 ≤ (r-s-2*γ)*γ from
      mul_nonneg (by linarith) hγ.le]

variable {S : Finset X} {f : X → Y → Bool}
    [DecidableEq I] [DecidableEq J] {ρ : X → State I} {σ : Y → State J}
    {T : Mat (I × J)} {γ : ℝ}

omit [Fintype Y]

lemma averaged_decision (h : Decides f ρ σ T γ) (hs : S.Nonempty) {y : Y} {b : Bool}
    (hb : ∀ x ∈ S, f x y = b) :
    Margin b γ (score T (mean (flat S hs) ρ) (σ y)) := by
  rw [score_mean]
  have he (x : X) (hx : 0 < flat S hs x) : Margin b γ (score T (ρ x) (σ y)) := by
    rw [← hb x ((flat_pos hs x).mp hx)]
    exact h.2 x y
  cases b
  · exact (flat S hs).E_le_of_forall_le he
  · exact (flat S hs).le_E_of_forall_le he

namespace Cells
variable (c : Cells f S)

def columns (σ : Y → State J) (i : c.I) := σ (c.y i)

lemma distinguish (h : Decides f ρ σ T γ) (hγ : 0 < γ) (i j : c.I)
    (hr : ∀ x ∈ c.cell i, f x (c.y j) ≠ c.b j) :
    4*γ^2 ≤ difference (discrepancy (c.messages ρ) (c.columns σ) T) (i,j) := by
  have hi (x : X) (hx : x ∈ c.cell i) : f x (c.y j) = !(c.b j) := by
    have := hr x hx
    cases hh : f x (c.y j) <;> cases he : c.b j <;> simp_all
  exact margin_gap (averaged_decision h (c.each i) hi)
    (averaged_decision h (c.each j) (c.equal j)) (by simp) hγ

lemma separated (h : Decides f ρ σ T γ) (hγ : 0 < γ) :
    Separated (discrepancy (c.messages ρ) (c.columns σ) T) γ := by
  intro i j hij
  rcases c.pair i j hij with he|he
  · exact (c.distinguish h hγ i j he).trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact (c.distinguish h hγ j i he).trans (le_add_of_nonneg_left (sq_nonneg _))

end Cells

end LogRank.PPT.Sim
