module
public import LogRank.SimpleDegree.Exceptional.AlbertModel

/-! Polynomial identities used to check the cubic derivative over all fields. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [CommRing F]


lemma oct_pair_formula (a b c d : F) (u v w z : Fin 3 → F) :
    octPair (a,b,u,v) (c,d,w,z) = a*d + b*c - u ⬝ᵥ z - w ⬝ᵥ v := by
  simp [octPair,octNorm,add_dotProduct,dotProduct_add]
  ring

lemma oct_pair_conj (X Y : Oct F) :
    octPair (octConj X) Y = octTrace (octMul X Y) := by
  rcases X with ⟨a,b,u,v⟩
  rcases Y with ⟨c,d,w,z⟩
  simp only [octConj,octMul,octTrace,oct_pair_formula,neg_dotProduct,dotProduct_neg,
    dotProduct_comm v w]
  ring

lemma oct_pair_sub_smul (X Y Z : Oct F) (t : F) :
    octPair (X - t • Y) Z = octPair X Z - t * octPair Y Z := by
  rcases X with ⟨a,b,u,v⟩
  rcases Y with ⟨c,d,w,z⟩
  rcases Z with ⟨e,f,r,s⟩
  simp [oct_pair_formula,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct]
  ring

lemma oct_norm_add_smul (X Y : Oct F) (t : F) :
    octNorm (X + t • Y) = octNorm X + t * octPair X Y + t^2 * octNorm Y := by
  rcases X with ⟨a,b,u,v⟩
  rcases Y with ⟨c,d,w,z⟩
  simp [octNorm,oct_pair_formula,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct]
  ring

lemma oct_triple_cyclic (X Y Z : Oct F) :
    octTrace (octMul (octMul X Y) Z) = octTrace (octMul (octMul Y Z) X) := by
  rcases X with ⟨a,b,u,v⟩
  rcases Y with ⟨c,d,w,z⟩
  rcases Z with ⟨e,f,r,s⟩
  simp only [octMul,octTrace,cross_apply,vec3_dotProduct,Pi.add_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul]
  dsimp only [Matrix.cons_val]
  ring

lemma oct_mul_add_smul (X Y Z : Oct F) (t : F) :
    octMul (X + t • Y) Z = octMul X Z + t • octMul Y Z := by
  rcases X with ⟨a,b,u,v⟩
  rcases Y with ⟨c,d,w,z⟩
  rcases Z with ⟨e,f,r,s⟩
  simp [octMul,add_dotProduct,smul_dotProduct,add_smul,mul_smul,smul_add,smul_sub]
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | ring1 | (funext i; simp; ring)

lemma oct_trace_add_smul (X Y : Oct F) (t : F) :
    octTrace (X + t • Y) = octTrace X + t * octTrace Y := by
  rcases X with ⟨a,b,u,v⟩
  rcases Y with ⟨c,d,w,z⟩
  simp [octTrace]
  ring

def triple (X Y Z : Oct F) : F := octTrace (octMul (octMul X Y) Z)

lemma cyc (X Y Z : Oct F) : triple X Y Z = triple Y Z X :=
  oct_triple_cyclic X Y Z

lemma triple_first (X Y Z W : Oct F) (t : F) :
    triple (X + t • W) Y Z = triple X Y Z + t * triple W Y Z := by
  simp only [triple,oct_mul_add_smul,oct_trace_add_smul]

lemma triple_second (X Y Z W : Oct F) (t : F) :
    triple X (Y + t • W) Z = triple X Y Z + t * triple X W Z := by
  rw [cyc,triple_first,← cyc X Y Z,← cyc X W Z]

lemma triple_third (X Y Z W : Oct F) (t : F) :
    triple X Y (Z + t • W) = triple X Y Z + t * triple X Y W := by
  rw [cyc,triple_second,← cyc X Y Z,← cyc X Y W]

lemma triple_expand (X Y Z U V W : Oct F) (t : F) :
    triple (X + t • U) (Y + t • V) (Z + t • W) =
    triple X Y Z + t * (triple Y Z U + triple Z X V + triple X Y W) +
    t^2 * (triple V W X + triple W U Y + triple U V Z) + t^3 * triple U V W := by
  simp only [triple_first,triple_second,triple_third]
  rw [cyc U Y Z,cyc Z X V,cyc X V W,cyc W U Y]
  ring

end LogRank.Exceptional
