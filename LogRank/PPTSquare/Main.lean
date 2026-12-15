module
public import LogRank.PPTSquare.Trace
public import LogRank.PPTHilbert.Pairing
public import LogRank.PPTHilbert.Transpose

/-! A single strip proves the test estimate, using the two different orderings. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Square
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq K] [DecidableEq L]

variable {G : State K} {W : State L} {D : I → Matrix L K ℂ}
  {Z : J → Mat K} {Y : J → Mat L}

def reference (G : State K) (D : I → Matrix L K ℂ) (Z : J → Mat K)
    (T : Mat (I × J)) (z : ℂ) :=
  (pairing (pt T)ᵀ (rightA G D Z z) (rightA G D Z z)).re

namespace Data
variable (q : Data G W D Z Y) {z : ℂ} {T : Mat (I × J)}
include q

lemma left_error (ht : Test T) (hz : z.re = 0) :
    ∃ a : ℝ, ‖eval G W D Z Y T z - a‖^2 ≤ 2*(1-(energy G W D Z Y z).re) := by
  have he := pairing_deficit ht.1 ht.2.1 _ _ (q.leftA_mass hz) (q.leftB_mass hz)
  simp only [eval,q.left_eq hz,q.left_energy hz]
  exact ⟨_,he⟩

lemma right_error (ht : Test T) (hz : z.re = 1/2) :
    ‖eval G W D Z Y T z - reference G D Z T z‖^2 ≤ 2*(1-(energy G W D Z Y z).re) := by
  have he := pairing_deficit ht.flip.1 ht.flip.2 _ _ (q.rightA_mass hz) (q.rightB_mass hz)
  have heq : eval G W D Z Y T z = pairing (pt T)ᵀ (rightA G D Z z) (rightB G W D Y z) := by
    rw [eval,reorder]
    simp only [q.right_eq hz,pairing,transpose_apply,pt,of_apply]
  rw [heq,q.right_energy hz]
  exact he

/-- A one-sided estimate for any test, with a bound on the symmetric reference pair. -/
theorem compare (ht : Test T) {s B : ℝ} (hs : 0 < s)
    (hc : cost G Z - cost W Y ≤ s^2)
    (hb : ∀ z : ℂ, z.re = 1/2 → reference G D Z T z + reference G D Z T (conj z) ≤ 2*B) :
    (eval G W D Z Y T 0).re ≤ B + 2*s := by
  obtain ⟨d,hf,hd⟩ := q.derivative
  obtain ⟨_,hg⟩ := eval_jet G W D Z Y T
  exact PPTStrip.estimate hs hf.entire hg.entire hf.bounded hg.bounded q.zero hf.deriv
    (by linarith only [hd,hc]) (fun _ h => q.left_error ht h)
    fun z h => ⟨_,_,hb z h,q.right_error ht h,q.right_error ht (z := conj z) h⟩

end Data

end LogRank.PPT.Square
