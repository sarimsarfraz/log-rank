module
public import LogRank.SimpleDegree.Exceptional.Eight.Weyl

/-! Diagonal elements constructed from six simple-root generators. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Eight
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


open Root

def torus (i : Index) (a : Root) (c : F) : Space F ≃ₗ[F] Space F :=
  word i a c * word i a (-1)

lemma torus_mem (i : Index) (c : F) : torus i (simple i) c ∈ splitE8 F :=
  (splitE8 F).mul_mem (word_mem i c) (word_mem i (-1))

lemma torus_h (i j : Index) (a : Root) (c : F) (hc : c ≠ 0) :
    torus i a c (h F j) = h F j := by
  rw [torus,mul_apply_eq_comp,word_h i j a (-1:F) (by simp),map_sub,map_smul,
    word_h i j a c hc,word_h i i a c hc,coeff_self]
  module

lemma torus_v (i : Index) (a : Root) (c : F) (hc : c ≠ 0) (x : Root) :
    torus i a c (v F x) = c^(weight a x) • v F x := by
  have ho : (-1:F) ≠ 0 := by simp
  rw [torus,mul_apply_eq_comp]
  by_cases hp : x = a
  · subst x
    rw [word_pos i a (-1) ho,map_smul,word_neg i a c hc,weight_self]
    simp
  by_cases hm : x = -a
  · subst x
    rw [word_neg i a (-1) ho,map_smul,word_pos i a c hc,weight_neg,weight_self]
    simp
  rcases weight_range hp hm with hw | hw | hw
  · have hr : weight a (reflect a x) = 1 := by rw [weight_reflect_self,hw]; decide
    rw [word_low i hw (-1) ho,map_smul,word_high i hr c hc,reflect_reflect,hw]
    simp
  · rw [word_zero i hw,word_zero i hw,hw]
    simp
  have hr : weight a (reflect a x) = -1 := by rw [weight_reflect_self,hw]
  rw [word_high i hw (-1) ho,map_smul,word_low i hr c hc,reflect_reflect,hw]
  simp

end LogRank.Exceptional.Eight

