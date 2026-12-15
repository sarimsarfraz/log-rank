module

public import LogRank.ScaleTransfer.Stack
public import LogRank.ScaleTransfer.Growth

/-!
# Choosing a tuple by the exponential moment method
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Sampling

variable {I J : Type} [Fintype I] [Fintype J] {u S : ℝ}

lemma choose (μ : Law I) (g : I → ℝ) : ∃ i, 0 < μ i ∧ g i ≤ μ.E g := by
  let B := univ.filter fun i => 0 < μ i
  obtain ⟨x,hx⟩ := μ.exists_pos
  have hm (i : I) (hi : 0 < μ i) : i ∈ B := mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨i,hi,h⟩ := exists_min_image B g ⟨x,hm x hx⟩
  exact ⟨i,(mem_filter.mp hi).2,μ.le_E_of_forall_le fun j hj => h j (hm j hj)⟩

lemma exp_moment (μ : Law I) (g : I → ℝ) (s : ℕ) :
    (μ.samples (Fin s)).E (fun a => exp (∑ l, g (a l))) =
      (μ.E (fun i => exp (g i)))^s := by
  simp only [Law.E,Law.samples_apply,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin s) i => μ i * exp (g i))]
  simp

/-- One tuple bounds every empirical sum in a finite family. -/
lemma sample_exp [Nonempty J] (μ : Law I) (g : J → I → ℝ) (s : ℕ)
    (h : ∀ j, μ.E (fun i => exp (g j i)) ≤ exp u) :
    ∃ a : Fin s → I, (∀ l, 0 < μ (a l)) ∧
      ∀ j, (∑ l, g j (a l)) ≤ s*u + log (Fintype.card J) := by
  let p := μ.samples (Fin s)
  let F := fun (j : J) (a : Fin s → I) => exp (∑ l, g j (a l))
  have hf (j : J) : p.E (F j) ≤ exp (s*u) := by
    unfold p F
    rw [exp_moment,exp_nat_mul]
    exact pow_le_pow_left₀ (μ.E_nonneg fun _ => (exp_pos _).le) (h j) _
  obtain ⟨a,ha,he⟩ := choose p fun a => ∑ j, F j a
  refine ⟨a,?_,?_⟩
  · intro l
    have hh : ∏ l, μ (a l) ≠ 0 := ha.ne'
    exact lt_of_le_of_ne (μ.nn _) (prod_ne_zero_iff.mp hh l (mem_univ _)).symm
  intro j
  rw [Law.E_sum] at he
  have hu := he.trans (sum_le_sum fun k _ => hf k)
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  rw [← exp_le_exp,exp_add,exp_log (by positivity : 0 < (Fintype.card J:ℝ)),mul_comm]
  exact (single_le_sum (f := fun k => F k a) (fun _ _ => (exp_pos _).le) (mem_univ j)).trans hu

lemma quadratic (μ : Law I) (f : I → ℝ) (u : ℝ)
    (h : ∀ i, |f i| ≤ 1) (h₂ : ∀ i, f i ^ 2 ≤ u) (h₀ : μ.E f = 0) :
    μ.E (fun i => exp (f i)) ≤ exp u := by
  have he (i) : exp (f i) ≤ 1 + f i + u := by
    have hh := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (h i))
    linarith only [hh,h₂ i]
  refine (μ.E_mono fun i _ => he i).trans ?_
  rw [Law.E_add,Law.E_add,Law.E_const,Law.E_const,h₀,add_zero,add_comm]
  exact add_one_le_exp _

end Sampling
end LogRank.ScaleTransfer.Coord
