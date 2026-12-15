module
public import LogRank.ParkSamples.Posterior

/-! Exchange the sampled indices only after proving the conditional identities. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Family

variable (F : Family G)

omit [AddCommGroup G] in
lemma four_mono {f g : Law G → Law G → Law G → Law G → ℝ}
    (h : ∀ p q r s, f p q r s ≤ g p q r s) :
    F.four f ≤ F.four g :=
  F.μ.E_mono fun _ _ => F.μ.E_mono fun _ _ =>
    F.μ.E_mono fun _ _ => F.μ.E_mono fun _ _ => h _ _ _ _

lemma four_A : F.four (fun p q r s => inter (p ⊛ q) (r ⊛ s)) = F.sums.e := by
  change _ = (F.μ.pair F.μ).E (fun x => (F.μ.pair F.μ).E fun y =>
    inter (F.P x.1 ⊛ F.P x.2) (F.P y.1 ⊛ F.P y.2))
  simp only [four,E_pair]

lemma four_B : F.four (fun p q r s => inter (p ⊛ r) (q ⊛ s)) = F.sums.e := by
  rw [← four_A]
  exact F.μ.E_congr fun _ _ => E_comm F.μ F.μ _

lemma four_C : F.four (fun p q r s => inter (q ⊛ r) (p ⊛ s)) = F.sums.e := by
  rw [← four_B]
  exact E_comm F.μ F.μ _

lemma four_H : F.four Grid.jointH = F.post.sums.h := (F.pair_post H).symm

lemma four_D : F.four Grid.meanInc = F.post.sums.doubling := (F.pair_post inc).symm

lemma split_nn : F.post.sums.h ≤ F.sums.e := by
  rw [← four_H,← four_B]
  exact F.four_mono Grid.cross_cost

lemma four_combine :
    F.four (fun p q r s =>
      2 * (inter (p ⊛ r) (q ⊛ s) + inter (q ⊛ r) (p ⊛ s)) -
        inter (p ⊛ q) (r ⊛ s) - 3 * Grid.jointH p q r s) =
      3 * (F.sums.e - F.post.sums.h) := by
  have h : (2:ℝ)*(F.sums.e+F.sums.e) - F.sums.e - 3*F.post.sums.h =
      3*(F.sums.e-F.post.sums.h) := by ring
  refine Eq.trans ?_ h
  calc
    _ = 2 * (F.four (fun p q r s => inter (p ⊛ r) (q ⊛ s)) +
                F.four (fun p q r s => inter (q ⊛ r) (p ⊛ s))) -
              F.four (fun p q r s => inter (p ⊛ q) (r ⊛ s)) - 3 * F.four Grid.jointH := by
      simp only [four,E_sub,E_add,E_mul_left]
    _ = _ := by rw [four_B,four_C,four_A,four_H]

theorem post_doubling (hb : ∀ x : G, x+x=0) :
    F.post.sums.doubling ≤ 3 * (F.sums.e - F.post.sums.h) := by
  rw [← four_D,← four_combine]
  exact F.four_mono fun p q r s => Grid.doubling_cost p q r s hb

end Family

end LogRank.Park
