module

public import LogRank.MarkedPoly.Signal

/-!
# Two amplitude replacements

Dropping unlisted label pairs uses the larger decomposition count.
The surviving pairs split orthogonally by sum, making it possible
to pay only the cost of a short pair list for the main comparison.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {A M Ω B Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype M] [Fintype Ω]
  [Fintype Δ] [Nonempty Δ]

namespace Scheme

variable (S : Scheme A M Ω B Δ) {D : ℕ} {L : ℝ}

def dropped (L : ℝ) (x : Ω) (p : RecPair A M) :=
  if labels p ∈ S.book (level p) then S.independent L x p else 0

def piece (L : ℝ) (x : Ω) (t : Tag M) (a : A) :=
  energy (∑ p ∈ S.block t a, (√(S.independent L x p):ℂ) • S.product p)

def trimmed (L : ℝ) (x : Ω) := ∑ t, ∑ a, S.piece L x t a

variable {S} (h : S.Estimates D L)
include h

theorem split (x : Ω) (t : Tag M) :
    energy (∑ p ∈ S.room t, (√(S.dropped L x p):ℂ) • S.product p) =
      ∑ a, S.piece L x t a := by
  have he : (∑ p ∈ S.room t, (√(S.dropped L x p):ℂ) • S.product p) =
      ∑ p ∈ S.allowed t, (√(S.independent L x p):ℂ) • S.product p := by
    rw [allowed,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : labels p ∈ S.book (level p) <;> simp [dropped,hp]
  rw [he]
  refine energy_fibers _ level _ fun p hp q hq hn => ?_
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hq,hf⟩ := mem_filter.mp hq
  rw [ip_smul_left,ip_smul,h.cross p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 he hf hn,
    mul_zero,mul_zero]

theorem cut (x : Ω) :
    S.output L x ≤ 2 * S.trimmed L x + 2 * exp (2*D + L/5) * 4^D * exp (-3*L) := by
  have he (t : Tag M) := energy_replace (S.room t) S.product (S.independent L x)
    (S.dropped L x) (room_card h t) (fun p hp => h.prod p (mem_filter.mp hp).1)
    (fun _ _ => S.independent_nn _ _ _) (fun p _ => by
      unfold dropped; split; exact S.independent_nn _ _ _; exact le_rfl)
  have hi := sum_le_sum (s := univ) fun t _ => he t
  simp only [split h x,sum_add_distrib,← mul_sum] at hi
  refine hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  unfold room
  rw [sum_fiberwise]
  refine le_trans ?_ (omitted h x)
  refine (sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)).trans ?_
  refine sum_le_sum fun p _ => ?_
  by_cases hp : labels p ∈ S.book (level p) <;> simp [dropped,hp,abs_of_nonneg (S.independent_nn L x p)]

theorem replace_block (x : Ω) (t : Tag M) (a : A) :
    S.piece L x t a ≤ 2 * S.combined x t a + 2 * exp (3*D) * 4^D *
      ∑ p ∈ S.block t a, |S.independent L x p - S.predicted x p| :=
  energy_replace _ _ _ _ (block_card h t a) (fun p hp => h.prod p (S.mem_block.mp hp).1)
    (fun _ _ => S.independent_nn _ _ _) (fun _ _ => S.predicted_nn _ _)

theorem trimmed_bound {x : Ω} (hx : 0 < S.ν x) :
    S.trimmed L x ≤ 2 * (S.post x).E S.proxy + 2 * exp (3*D) * 4^D * S.distance L x := by
  have hi := sum_le_sum (s := univ) fun t _ => sum_le_sum (s := univ) fun a _ =>
    replace_block h x t a
  simp only [sum_add_distrib,← mul_sum,combined_average h hx] at hi
  refine hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  unfold block
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg
    (s := S.ready ×ˢ S.ready) (f := fun p => |S.independent L x p - S.predicted x p|)
    (fun _ => abs_nonneg _))
  rw [← sum_fiberwise (S.ready ×ˢ S.ready) code]
  refine sum_le_sum fun t _ => ?_
  rw [sum_fiberwise (S.allowed t) level]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)

theorem upper :
    S.ν.E (S.output L) ≤
      2 * (2 * S.ν.E S.proxy + 2 * exp (3*D) * 4^D * (7 * exp (-20*D))) +
        2 * exp (2*D + L/5) * 4^D * exp (-3*L) := by
  refine (S.ν.E_mono fun x _ => cut h x).trans ?_
  rw [E_add,E_mul_left,E_const]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl
  refine (S.ν.E_mono fun _ hx => trimmed_bound h hx).trans ?_
  rw [E_add,E_mul_left,E_mul_left,post,Heat.E_posterior]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (distance_le h) (by positivity))

end Scheme

end LogRank.MarkedPoly
