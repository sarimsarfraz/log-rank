module
public import LogRank.SimpleDegree.Exceptional.Freudenthal
public import LogRank.SimpleDegree.Exceptional.Cubic

/-! Checking the polarization formula over all characteristics. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [CommRing F]


lemma oct_pair_add (x y z : Oct F) :
    octPair (x+y) z = octPair x z + octPair y z := by
  rcases x with ⟨a,b,u,v⟩
  rcases y with ⟨c,d,w,t⟩
  rcases z with ⟨e,f,r,s⟩
  simp [oct_pair_formula,add_dotProduct,dotProduct_add]
  ring

lemma albert_pair_symm (x y : Albert F) : albertPair x y = albertPair y x := by
  rcases x with ⟨⟨a,b,c⟩,X,Y,Z⟩
  rcases y with ⟨⟨d,e,f⟩,U,V,W⟩
  simp only [albertPair,oct_pair_symm X U,oct_pair_symm Y V,oct_pair_symm Z W]
  ring

lemma albert_pair_add (x y z : Albert F) :
    albertPair (x+y) z = albertPair x z + albertPair y z := by
  rcases x with ⟨⟨a,b,c⟩,X,Y,Z⟩
  rcases y with ⟨⟨d,e,f⟩,U,V,W⟩
  rcases z with ⟨⟨g,h,i⟩,A,B,C⟩
  simp [albertPair,oct_pair_add]
  ring

lemma albert_pair_add' (x y z : Albert F) :
    albertPair x (y+z) = albertPair x y + albertPair x z := by
  rw [albert_pair_symm,albert_pair_add,albert_pair_symm y,albert_pair_symm z]

lemma pairing_add (x y z : Freudenthal F) :
    pairing (x+y) z = pairing x z + pairing y z := by
  rcases x with ⟨a,b,X,Y⟩
  rcases y with ⟨c,d,U,V⟩
  rcases z with ⟨e,f,A,B⟩
  simp [pairing,albert_pair_add]
  ring

lemma pairing_add' (x y z : Freudenthal F) :
    pairing x (y+z) = pairing x y + pairing x z := by
  rcases x with ⟨a,b,X,Y⟩
  rcases y with ⟨c,d,U,V⟩
  rcases z with ⟨e,f,A,B⟩
  simp [pairing,albert_pair_add']
  ring

lemma pairing_zero : pairing (0 : Freudenthal F) 0 = 0 := by
  have h := pairing_add (0 : Freudenthal F) 0 0
  rw [zero_add] at h
  exact add_eq_left.mp h.symm


/-- Clearing denominators checks the integral four-linear formula.
In characteristic two we use the expanded expression itself. -/
theorem psi_polarization (x y z w : Freudenthal F) :
    4 * psi x y z w =
      polarFour quartic x y z w +
      2 * (alternating x y * alternating z w +
        alternating x z * alternating w y + alternating x w * alternating y z) := by
  simp only [psi,polarFour,quartic,pairTerm,alternating,pairing_add,pairing_add',pairing_zero]
  ring

end LogRank.Exceptional
