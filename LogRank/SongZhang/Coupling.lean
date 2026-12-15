module
public import LogRank.SongZhang.Energy
public import LogRank.SongZhang.Observation
public import LogRank.PowersEntropy.DPI.Measurement

/-! The square-root coupling and its information bound by projective measurement. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Z ι : Type} [Fintype X] [Fintype Z] [Fintype ι] [DecidableEq X]

def coord (X : Type) [Fintype X] [DecidableEq X] : Measurement X X where
  F := fun x => Matrix.single x x 1
  symm := fun x => transpose_single _ _ _
  idem := fun x => by rw [single_mul_single_same,one_mul]
  orth := fun i j hij => single_mul_single_of_ne _ _ _ _ hij _
  total := Matrix.sum_single_one

lemma coord_law (ρ : State X) (x : X) : (coord X).law ρ x = ρ.A x x := by
  change (Matrix.single x x (1:ℝ) * ρ.A).trace = _
  rw [trace_single_mul,one_smul]

lemma holevo (p : Law Z) (M : Measurement X X) (T : Z → State X) (ρ : State X)
    (h : ∑ z, p z • (T z).A = ρ.A) :
    p.E (fun z => (M.law (T z)).KL (M.law ρ)) ≤ ρ.H := by
  have ac {z : Z} (hz : 0 < p z) : (T z).AC ρ := by
    intro v hv
    rw [← h,quad_sum] at hv
    have he := (sum_eq_zero_iff_of_nonneg
      (fun i _ => quad_nonneg ((T i).psd.smul (p.nn i)) v)).mp hv z (mem_univ z)
    rw [quad_smul] at he
    exact (mul_eq_zero.mp he).resolve_left hz.ne'
  calc
    _ ≤ p.E (fun z => -((T z).A * ρ.logM).trace) := by
      refine p.E_mono fun z hz => (M.dpi (ac hz)).trans ?_
      rw [State.rel_eq]
      linarith [(T z).H_nonneg]
    _ = ρ.H := by
      rw [Law.E_neg,← neg_neg ρ.H,← ρ.trace_log_self]
      congr 1
      conv_rhs => rw [← h,Finset.sum_mul,trace_sum]
      simp only [Law.E,Matrix.smul_mul,trace_smul,smul_eq_mul]

variable (p : Law X) (ρ : State X) (h : ∀ x, ρ.A x x = p x)

include h in
lemma col_mass (x : X) : (root ρ.psd).col x ⬝ᵥ (root ρ.psd).col x = p x := by
  rw [← gram_dot,root_gram,h]

def columnState (p : Law X) (ρ : State X) (h : ∀ x, ρ.A x x = p x) (z : X) : State X :=
  if hz : 0 < p z then
    { A := (p z)⁻¹ • projector ((root ρ.psd).col z)
      psd := (posSemidef_projector _).smul (inv_nonneg.mpr hz.le)
      tr := by
        rw [trace_smul,projector,trace_vecMulVec,col_mass p ρ h,smul_eq_mul,
          inv_mul_cancel₀ hz.ne'] }
  else ρ

lemma columnState_scaled (z : X) :
    p z • (columnState p ρ h z).A = projector ((root ρ.psd).col z) := by
  rcases (p.nn z).eq_or_lt with he|hz
  · have t := col_mass p ρ h z
    rw [← he,dot_eq_zero] at t
    rw [← he,zero_smul,t]
    ext
    simp only [projector,vecMulVec_apply,Matrix.zero_apply,Pi.zero_apply,mul_zero]
  simp only [columnState,dite_eq_left hz,smul_smul,mul_inv_cancel₀ hz.ne',one_smul]

lemma columns (h : ∀ x, ρ.A x x = p x) :
    ∑ z, p z • (columnState p ρ h z).A = ρ.A := by
  simp only [columnState_scaled]
  have hr : root ρ.psd * (root ρ.psd)ᵀ = ρ.A := by rw [root_symm,root_mul]
  refine Eq.trans ?_ hr
  ext i j
  simp only [Matrix.sum_apply,projector,vecMulVec_apply,col_apply,Matrix.mul_apply,transpose_apply]

/-- Sample column z, then measure the normalized z-th column of the
positive square root. The joint law is symmetric. -/
def couple (p : Law X) (ρ : State X) (h : ∀ x, ρ.A x x = p x) : Obs p X where
  q := p
  post z := (coord X).law (columnState p ρ h z)
  mix := by
    apply Law.ext
    intro x
    rw [Law.bind_apply,Law.E,← h x]
    conv_rhs => rw [← columns p ρ h,Matrix.sum_apply]
    simp only [coord_law,Matrix.smul_apply,smul_eq_mul]

lemma couple_cost : (couple p ρ h).cost ≤ ρ.H := by
  have t := holevo p (coord X) (columnState p ρ h) ρ (columns p ρ h)
  rwa [show (coord X).law ρ = p from Law.ext (fun i => (coord_law ρ i).trans (h i))] at t

lemma couple_mass (z x : X) : p z * (couple p ρ h).post z x = (root ρ.psd x z)^2 := by
  change p z * (coord X).law _ x = _
  rw [coord_law,← smul_eq_mul,← Matrix.smul_apply,columnState_scaled]
  rw [projector,vecMulVec_apply,col_apply,sq]

lemma coupled_E (f : X → X → ℝ) :
    (couple p ρ h).q.E (fun z => ((couple p ρ h).post z).E (f z)) =
      ∑ x, ∑ z, (root ρ.psd x z)^2 * f z x := by
  change p.E _ = _
  rw [sum_comm]
  simp only [Law.E,Finset.mul_sum,← mul_assoc,couple_mass]

def gaussian (p : Law X) (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) : Obs p X :=
  couple p (kernel p z ha) (kernel_diag p z ha)

lemma gaussian_cost (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) {d : ℝ}
    (hd : (Fintype.card ι:ℝ) ≤ d) (hd' : 1 ≤ d) :
    (gaussian p z ha).cost ≤ log (2*d) * (a * p.E (fun x => z x ⬝ᵥ z x)) + 2 :=
  (couple_cost _ _ _).trans (entropy_bound p z ha hd hd')

end LogRank.SongZhang.Gram
