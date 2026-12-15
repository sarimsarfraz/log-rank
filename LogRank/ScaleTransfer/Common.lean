module

public import LogRank.ScaleTransfer.Chosen
public import LogRank.ScaleTransfer.Concentration

/-!
# Keeping one cell of a finite cover

We record a pointwise likelihood bound. In a product experiment
the log likelihood costs add, once for each independent marginal.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {X I : Type} [Fintype X] [Fintype I] {μ ν : Law X} {a : ℝ}

lemma Change.mean (h : Change μ ν a) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ν.E g ≤ exp a * μ.E g := by
  simp only [Law.E,mul_sum,← mul_assoc]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (hg _)

lemma common_event {P : I → X → Prop} (h : ∀ x, 0 < μ x → ∃ i, P i x) :
    ∃ (i : I) (ν : Law X), Change μ ν (log (Fintype.card I)) ∧
      ∀ x, 0 < ν x → P i x := by
  obtain ⟨x,hx⟩ := μ.exists_pos
  obtain ⟨j,_⟩ := h x hx
  have hI : Nonempty I := ⟨j⟩
  have hcard : 0 < (Fintype.card I:ℝ) := by positivity
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset I) (fun i => μ.prob (P i)) univ_nonempty
  have hs : 1 ≤ ∑ j, μ.prob (P j) := by
    rw [show (∑ j, μ.prob (P j)) = μ.E (fun y => ∑ j, if P j y then 1 else 0) by
      simp only [Law.prob_E,Law.E,mul_sum]
      rw [sum_comm]]
    refine μ.le_E_of_forall_le fun y hy => ?_
    obtain ⟨l,hl⟩ := h y hy
    exact (ite_eq_left hl : (if P l y then (1:ℝ) else 0) = 1).symm.le.trans
      (single_le_sum (f := fun j => if P j y then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (mem_univ l))
  have ht : 1 ≤ (Fintype.card I:ℝ)*μ.prob (P i) := by
    simpa using hs.trans (sum_le_sum hi)
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le ht) hcard.le
  refine ⟨i,μ.condition (P i),(change_condition _ hp).mono ?_,fun y hy =>
    ((μ.condition_pos_iff _ hp y).mp hy).2⟩
  rwa [← exp_le_exp,exp_neg,exp_log hp,exp_log hcard,inv_le_iff_one_le_mul₀ hp]

namespace Coord

variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {p : X → H → ℝ} {y : X → G → ℝ} {δ : ℝ}

lemma failure_bound (B : Mat G) (h : Change μ ν a) (hd : 0 ≤ δ) :
    failure ν N (moreC C) δ p (fun x => point B (y x)) ≤ exp (2*a)*failure μ N C δ p y := by
  let g := fun i => μ.prob (fun x => ¬Pass N C δ (p x) (y i))
  have hg : ∀ i, 0 ≤ g i := fun i => μ.prob_nn _
  calc
    _ ≤ ν.E (fun i => exp a * g i) := ν.E_mono fun i _ =>
      (ν.prob_mono fun x hx => fun he => hx (Pass.point B he hd)).trans (h.prob _)
    _ ≤ exp a * (exp a * μ.E g) := by
      rw [Law.E_mul_left]
      exact mul_le_mul_of_nonneg_left (h.mean hg) (exp_pos _).le
    _ = _ := by rw [two_mul,exp_add,mul_assoc]; rfl

end Coord

end LogRank.ScaleTransfer
