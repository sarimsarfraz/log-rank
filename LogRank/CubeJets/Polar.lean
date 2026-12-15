module

public import LogRank.CubeJets.Kron

/-!
# The polar test by two finite contraction factorizations
-/

@[expose] public section
noncomputable section
namespace LogRank.CubeJets
open SongZhang SongZhang.Gram PowersEntropy Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {V W E F I J : Type}

variable [Fintype V] [Fintype F]

/-- Trace norm as the trace of the positive square root of the row Gram matrix. -/
def nuclear (M : Matrix V F ℝ) : ℝ := (root (cogram_psd M)).trace

lemma contract_quad {A : Mat F} (ha : Small A) (x : F → ℝ) :
    |quad A x| ≤ x ⬝ᵥ x := by
  have h := (dot_cs x (A *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (ha x) (dot_nn x))
  rw [← sq] at h
  exact abs_le.mpr (abs_le_of_sq_le_sq' h (dot_nn x))

lemma psd_contract {R A : Mat F} (hr : R.PosSemidef) (ha : Small A) :
    |(R * A).trace| ≤ R.trace := by
  let e := frame hr.isHermitian
  let w := hr.isHermitian.eigenvalues
  have he : e.op w = R := spectral hr.isHermitian
  rw [trace_mul_comm,← he,e.trace_op,e.op_trace]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hi : 0 ≤ w i := spectral_nn hr i
  rw [abs_mul,abs_of_nonneg hi]
  exact mul_le_of_le_one_right hi ((contract_quad ha _).trans_eq (e.col_unit i))

lemma trace_le_nuclear (M : Mat F) : |M.trace| ≤ nuclear M := by
  let R := root (cogram_psd M)
  have h : R * Rᵀ = M * Mᵀ := by rw [show Rᵀ = R from root_symm _,root_mul]
  obtain ⟨ha,hb⟩ := factor (show Dom (M * Mᵀ) (R * Rᵀ) by rw [h]; exact Dom.refl _)
  have hh := psd_contract (root_psd (cogram_psd M)) hb
  rwa [ha] at hh

/-- A contraction in the last slot suffices for the polar test, including
when the cross-Gram matrix is singular. -/
lemma polar_test (M : Mat F) :
    ∃ O : Mat F, Small O ∧ M * O = root (cogram_psd M) := by
  let R := root (cogram_psd M)
  have h : R * Rᵀ = M * Mᵀ := by rw [show Rᵀ = R from root_symm _,root_mul]
  obtain ⟨ha,hb⟩ := factor (show Dom (R * Rᵀ) (M * Mᵀ) by rw [h]; exact Dom.refl _)
  exact ⟨_,hb,ha⟩

/-- Bound the nuclear and scalar pairings from the two-copy tests with
arbitrary contractions. The chosen contraction can depend on both inputs. -/
theorem nuclear_test (A B : Matrix V F ℝ) {δ : ℝ}
    (h : ∀ O : Mat F, Small O →
      |ip (sym (A ⊗ₖ A)) ((B ⊗ₖ B) * (O ⊗ₖ O))| ≤ δ) :
    (nuclear (Aᵀ * B))^2 ≤ 2 * δ ∧ (ip A B)^2 ≤ 2 * δ := by
  let M := Aᵀ * B
  obtain ⟨O,ho,hm⟩ := polar_test M
  have hb := (le_abs_self _).trans (h O ho)
  have ht := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_kronecker_mul,sym_kron_pair,← Matrix.mul_assoc,hm,root_mul] at ht
  have hh : nuclear M ^ 2 ≤ 2 * δ :=
    (le_add_of_nonneg_right (cogram_psd M).trace_nonneg).trans ht
  have hl := trace_le_nuclear M
  exact ⟨hh,(show M.trace^2 ≤ nuclear M^2 by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hl 2).trans hh⟩

#print axioms nuclear_test

end LogRank.CubeJets
