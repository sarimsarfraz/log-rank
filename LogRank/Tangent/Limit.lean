module
public import LogRank.Tangent.Cloud

/-! Classical entropy is bounded by any uniform bound on the weighted Gram entropies. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]


open Filter Topology

lemma frame_diag (e : Frame X) (f : X → ℝ) (i : X) :
    e.op f i i = ∑ j, f j * (e.U i j)^2 := by
  rw [Frame.op,Matrix.mul_apply]
  exact sum_congr rfl fun _ _ => by rw [mul_diagonal,transpose_apply]; ring

lemma frame_row (e : Frame X) (j : X) : ∑ i, (e.U i j)^2 = 1 := by
  simpa only [dot_sq,col_apply] using e.col_unit j

/-- Scalar Jensen, once for each label, extracts the diagonal lower bound
needed in place of entropy continuity. -/
theorem diagonal_lower (ρ : State X) (p : Law X) (c : X → ℝ)
    (hc : ∀ i, p i ≤ c i) (hd : ∀ i, ρ.A i i = p i)
    (hs : ∀ i, (ρ.A*ρ.A) i i = p i * c i) :
    -(∑ i, p i * log (c i)) ≤ ρ.H := by
  let e := frame ρ.psd.isHermitian
  let q (i j : X) := ρ.eigen j * (e.U i j)^2
  have he : e.op ρ.eigen = ρ.A := ρ.spectral
  have hq (i j) : 0 ≤ q i j := mul_nonneg (ρ.eigen_nonneg _) (sq_nonneg _)
  have hr (i) : ∑ j, q i j = p i := by rw [← hd,← he,frame_diag]
  have hv (i) : ∑ j, q i j * ρ.eigen j = p i * c i := by
    rw [← hs,← he,e.op_mul,frame_diag]
    exact sum_congr rfl fun _ _ => by unfold q; ring
  have h1 (i j) (ht : 0 < q i j) : 0 < ρ.eigen j :=
    pos_of_mul_pos_left ht (sq_nonneg _)
  have hb (i) : ∑ j, q i j * log (ρ.eigen j) ≤ p i * log (c i) := by
    rcases (p.nn i).eq_or_lt with hi|hi
    · have hz (j) : q i j = 0 := by
        refine le_antisymm ?_ (hq _ _)
        exact (single_le_sum (fun j _ => hq i j) (mem_univ j)).trans_eq ((hr i).trans hi.symm)
      simp [hz,← hi]
    have ht := sum_le_sum (s := univ) fun j _ =>
      log_test (hq i j) (h1 i j) (y := 1) (fun _ => one_pos) (hi.trans_le (hc i))
    simp only [log_one,mul_zero,sub_zero,div_one,sum_add_distrib,sum_sub_distrib,
      ← Finset.sum_mul,hr,← sum_div,hv,mul_div_cancel_right₀ _ (hi.trans_le (hc i)).ne'] at ht
    linarith
  have h := sum_le_sum (s := univ) fun i _ => hb i
  rw [sum_comm] at h
  simp only [q,← Finset.sum_mul,← Finset.mul_sum,frame_row,mul_one] at h
  exact neg_le_neg h

namespace Cloud
variable (D : Cloud X) (p : Law X)

def mass (i : X) (m : ℕ) := ∑ j, p j * (D.K i j ^ m)^2

omit [DecidableEq X] in
lemma mass_le (i : X) (m : ℕ) : p i ≤ D.mass p i m := by
  unfold mass
  have ht := single_le_sum (s := univ) (f := fun j => p j * (D.K i j ^ m)^2)
    (fun j _ => mul_nonneg (p.nn _) (sq_nonneg _)) (mem_univ i)
  simpa only [D.unit,one_pow,mul_one] using ht

lemma H_lower (m : ℕ) :
    -(∑ i, p i * log (D.mass p i m)) ≤ D.H p m := by
  refine diagonal_lower _ p _ (fun i => D.mass_le p i m) ?_ ?_
  · intro i
    rw [state_entry,D.unit,one_pow,mul_one,← sq,weights_sq]
  intro i
  rw [Matrix.mul_apply,mass,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [state_entry,state_entry,D.symm i j,← weights_sq p i,← weights_sq p j]
    ring

omit [DecidableEq X] in
lemma mass_limit (hd : D.Distinct) (i : X) : Tendsto (D.mass p i) atTop (𝓝 (p i)) := by
  have ht (j : X) : Tendsto (fun m : ℕ => p j * (D.K i j ^ m)^2) atTop
      (𝓝 (if j = i then p j else 0)) := by
    by_cases he : j = i
    · subst j
      simp [D.unit]
    rw [ite_eq_right he]
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using
      (tendsto_const_nhds (x := p j)).mul
        ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hd i j (Ne.symm he))).pow 2)
  simpa only [sum_ite_eq',mem_univ,ite_true] using!
    (tendsto_finsetSum univ fun j _ => ht j)

lemma entropy_bound (hd : D.Distinct) {C : ℝ} (h : ∀ m, D.H p m ≤ C) : p.H ≤ C := by
  have ht (i : X) : Tendsto (fun m => p i * log (D.mass p i m)) atTop
      (𝓝 (p i * log (p i))) := by
    by_cases hi : p i = 0
    · simp [hi]
    exact tendsto_const_nhds.mul ((D.mass_limit p hd i).log hi)
  exact le_of_tendsto' ((tendsto_finsetSum univ fun i _ => ht i).neg)
    fun m => (D.H_lower p m).trans (h m)

lemma cardinality_bound [Nonempty X] (hd : D.Distinct)
    {C : ℝ} (h : ∀ m, D.H (Law.uniform X) m ≤ C) :
    log (Fintype.card X:ℝ) ≤ C := by
  have hh := D.entropy_bound _ hd h
  simpa [Law.H,Law.uniform_apply,Fintype.card_ne_zero,log_inv] using hh

end Cloud
end LogRank.Tangent
