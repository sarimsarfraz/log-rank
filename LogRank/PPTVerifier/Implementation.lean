module
public import LogRank.PPTVerifier.Inflate

/-! A single binary effect realizes the randomized slot selection rule. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

variable [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]

variable [∀ j, DecidableEq (B j)]

variable {M : Mat (Proofs B)}

def combined (t : ℕ) (M : Mat (Proofs B)) : Mat (Slots B t) :=
  ∑ z, equiprobable (Coins X t) z • inflate (Sites.split Unit B (pick X t z)) M

omit [∀ j, Fintype (B j)] in
lemma combined_pos (t : ℕ) (hm : M.PosSemidef) : (combined t M).PosSemidef :=
  posSemidef_sum _ fun z _ => (inflate_pos _ hm).smul ((equiprobable _).nn z)

omit [∀ j, Fintype (B j)] in
lemma combined_reject (t : ℕ) (M : Mat (Proofs B)) :
    combined t (1-M) = 1 - combined t M := by
  simp only [combined,inflate_complement,smul_sub,sum_sub_distrib,← Finset.sum_smul,
    Law.total,one_smul]

omit [∀ j, Fintype (B j)] in
theorem binary (t : ℕ) (hm : Measurement M) :
    (combined t M).PosSemidef ∧ (1 - combined t M).PosSemidef := by
  rw [← combined_reject]
  exact ⟨combined_pos t (hm (blank _)).1,combined_pos t (hm (blank _)).2⟩

theorem implements (M : Mat (Proofs B)) (G : State (Slots B t)) :
    readout (combined t M) G.A = accept M G := by
  have hh (z : Coins X t) :
      readout (inflate (Sites.split Unit B (pick X t z)) M) G.A =
        readout M (select G z).A := inflate_score _ _ _
  simp only [accept,← hh]
  simp only [Law.E,readout,combined,Matrix.sum_mul,Matrix.smul_mul,trace_sum,
    trace_smul,Complex.re_sum,Complex.real_smul,Complex.re_ofReal_mul]

end LogRank.PPT.Verifier
