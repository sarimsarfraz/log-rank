module

public import LogRank.ScaleAlgebra.Equivariance

/-!
# An invariant average dominating each stabilizer-fixed seed
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {A W : Type} [Fintype A] [DecidableEq A] {S : Finset A}

abbrev Both (S : Finset A) := Equiv.Perm (↥S) × Equiv.Perm (↥(Sᶜ))

/-- Extend a permutation of the two parts separately to all slots. -/
def within (S : Finset A) (p : Both S) : Equiv.Perm A :=
  (halves S).symm.trans ((parallel p).trans (halves S))

lemma within_left (S : Finset A) (p : Both S) (i : S) :
    within S p i.val = (p.1 i).val := by
  change halves S (parallel p ((halves S).symm (halves S (.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma within_right (S : Finset A) (p : Both S) (i : ↥(Sᶜ)) :
    within S p i.val = (p.2 i).val := by
  change halves S (parallel p ((halves S).symm (halves S (.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma within_injective (S : Finset A) : Function.Injective (within S) := by
  intro p q h
  apply Prod.ext
  · exact Equiv.ext fun i => Subtype.ext
      ((within_left S p i).symm.trans ((congrArg (fun σ : Equiv.Perm A => σ i) h).trans
        (within_left S q i)))
  exact Equiv.ext fun i => Subtype.ext
    ((within_right S p i).symm.trans ((congrArg (fun σ : Equiv.Perm A => σ i) h).trans
      (within_right S q i)))

lemma within_cut (W : Type) (S : Finset A) (p : Both S) :
    (permWord W (within S p)).trans (cutWords W S) =
      (cutWords W S).trans ((permWord W p.1).prodCongr (permWord W p.2)) := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · funext i
    exact congrArg x (within_left S p i)
  funext i
  exact congrArg x (within_right S p i)

def orbit (n : ℕ) (X : Mat (A → W)) : Mat (A → W) :=
  ((2:ℝ)^n / (Fintype.card (Equiv.Perm A):ℝ)) •
    ∑ σ : Equiv.Perm A, pull (permWord W σ) X

lemma orbit_invariant (n : ℕ) (X : Mat (A → W)) : Invariant (orbit n X) := by
  intro σ
  rw [orbit,pull_smul,pull_sum]
  simp_rw [pull_comp,← permWord_mul]
  exact congrArg (fun Y => ((2:ℝ)^n / (Fintype.card (Equiv.Perm A):ℝ)) • Y)
    (Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => pull (permWord W τ) X))

lemma orbit_psd (n : ℕ) {X : Mat (A → W)} (hx : X.PosSemidef) : (orbit n X).PosSemidef :=
  (posSemidef_sum _ fun _ _ => pull_psd _ hx).smul (by positivity)

variable [Fintype W]

lemma orbit_trace (n : ℕ) (X : Mat (A → W)) :
    (orbit n X).trace = (2:ℝ)^n * X.trace := by
  rw [orbit,trace_smul,trace_sum]
  simp only [trace_pull,sum_const,card_univ,nsmul_eq_mul,smul_eq_mul]
  field_simp

theorem orbit_dominates {n : ℕ} (ha : Fintype.card A ≤ n)
    (S : Finset A) {X : Mat (A → W)} (hx : X.PosSemidef)
    (h : ∀ p, pull (permWord W (within S p)) X = X) : Dom X (orbit n X) := by
  intro v
  have hh := sum_injection (within_injective S)
    (g := fun σ => quad (pull (permWord W σ) X) v)
    (fun _ => quad_nonneg (pull_psd _ hx) v)
  simp only [h,sum_const,card_univ,nsmul_eq_mul] at hh
  have hc : (Fintype.card (Equiv.Perm A):ℝ) ≤ 2^n * Fintype.card (Both S) :=
    (parallel_count (halves S)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) (Nat.cast_nonneg _))
  rw [orbit,quad_smul,quad_sum,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right hc (quad_nonneg hx v)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end LogRank.ScaleAlgebra
