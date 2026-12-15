module
public import LogRank.PPTMessage.Score

/-! A binary measurement positive under partial transpose yields a test. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


variable [DecidableEq I] [DecidableEq J]

lemma contraction_of_gram {A : Mat I} (h : (1-Aᴴ*A).PosSemidef) : Contraction A := by
  intro v
  let V : Matrix I Unit ℂ := Matrix.of fun i _ => v i
  have he := (Complex.nonneg_iff.mp ((h.conjTranspose_mul_mul_same V).diag_nonneg (i := ()))).1
  have hh : Vᴴ * (1-Aᴴ*A) * V = Vᴴ * V - (A * V)ᴴ * (A * V) := by
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,conjTranspose_mul,Matrix.mul_assoc]
  rw [hh,Matrix.sub_apply,Complex.sub_re,gram_col,gram_col] at he
  exact sub_nonneg.mp he

lemma effect (A : Mat I) (h : A.PosSemidef) (hc : (1-A).PosSemidef) :
    Contraction A := by
  apply contraction_of_gram
  have hh := (hc.add (h.conjTranspose_mul_mul_same (1-A))).add
    (hc.conjTranspose_mul_mul_same A)
  rw [show (1-A)ᴴ = 1-A from hc.isHermitian,show Aᴴ = A from h.isHermitian] at hh
  rw [show Aᴴ = A from h.isHermitian,
    show 1-A*A = (1-A) + (1-A)*A*(1-A) + A*(1-A)*A by
      simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
      abel]
  exact hh

omit [Fintype I] [Fintype J] in
lemma pt_complement (T : Mat (I × J)) : pt (1-T) = 1-pt T := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pt,Matrix.one_apply,eq_comm]

variable {T : Mat (I × J)}

lemma Measurement.test (h : Measurement T) : Test T := by
  have hc := h.2.2.2
  rw [pt_complement] at hc
  exact ⟨h.1.isHermitian,effect T h.1 h.2.1,effect _ h.2.2.1 hc⟩

omit [Fintype I] [Fintype J] in
lemma Measurement.complement (h : Measurement T) : Measurement (1-T) := by
  rw [Measurement,sub_sub_cancel]
  exact ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

lemma Measurement.nonneg (h : Measurement T) (ρ : State I) (σ : State J) : 0 ≤ score T ρ σ :=
  score_nonneg h.1 ρ σ

lemma Measurement.le_one (h : Measurement T) (ρ : State I) (σ : State J) : score T ρ σ ≤ 1 :=
  (le_abs_self _).trans (h.test.score_le ρ σ)

end LogRank.PPT
