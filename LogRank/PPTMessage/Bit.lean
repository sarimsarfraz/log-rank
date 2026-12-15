module
public import LogRank.PPTMessage.TagScore
public import LogRank.PPTMessage.Repeat
public import LogRank.PPTMessage.Holevo

/-! A private bit stores a prescribed diagonal score. Two copies measure its squared deviation. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


def bitState (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) : State Bool where
  A := diagonal (fun b => if b then (q:ℂ) else 1-(q:ℂ))
  psd := by
    apply posSemidef_diagonal_iff.mpr
    intro b
    cases b <;> simp [Complex.le_def,hq,hq']
  tr := by simp [trace_diagonal]

lemma score_neg (T : Mat (I × J)) (ρ : State I) (σ : State J) :
    score (-T) ρ σ = -score T ρ σ := by
  rw [score,Matrix.neg_mul,trace_neg,Complex.neg_re]
  rfl

variable [DecidableEq I] [DecidableEq J] {T : Mat (I × J)}

def choices (T : Mat (I × J)) (b : Bool) := if b then -(1-T) else T

lemma Measurement.choices (h : Measurement T) (b : Bool) :
    Test (PPT.choices T b) := by
  cases b
  · exact h.test
  · exact h.complement.test.neg

def centeredTest (T : Mat (I × J)) := tagged (choices T)

lemma Measurement.centered (h : Measurement T) : Test (centeredTest T) :=
  tagged_test h.choices

lemma centered_score (h : Measurement T) (ρ : State I) (σ : State J)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    score (centeredTest T) ρ (σ.tensor (bitState q hq hq')) = score T ρ σ - q := by
  rw [centeredTest,tag_score h.choices]
  simp [bitState,choices,score_neg,score_complement,-neg_sub]
  ring

def squareTest (T : Mat (I × J)) := paired (centeredTest T) (centeredTest T)

lemma Measurement.square (h : Measurement T) : Test (squareTest T) :=
  h.centered.paired_test h.centered

def repeatState (ρ : State I) := ρ.tensor ρ

def calibrate (h : Measurement T) (ρ : State I) (σ : State J) :=
  repeatState (σ.tensor (bitState (score T ρ σ) (h.nonneg ρ σ) (h.le_one ρ σ)))

lemma square_score (h : Measurement T) (ρ ρ' : State I) (σ : State J) :
    score (squareTest T) (repeatState ρ) (calibrate h ρ' σ) =
      (score T ρ σ - score T ρ' σ)^2 := by
  rw [squareTest,calibrate,repeatState,repeatState,score_paired h.centered h.centered,
    centered_score h,sq]

end LogRank.PPT
