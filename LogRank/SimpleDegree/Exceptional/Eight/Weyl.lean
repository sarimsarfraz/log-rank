module
public import LogRank.SimpleDegree.Exceptional.E8Model
public import Mathlib.Tactic.FieldSimp

/-! Action of the rank-one Weyl word on the adjoint basis. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Eight
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


open Root

def word (i : Index) (a : Root) (c : F) : Space F ≃ₗ[F] Space F :=
  unipotent i a c * unipotent i (-a) (-c⁻¹) * unipotent i a c

lemma word_mem (i : Index) (c : F) : word i (simple i) c ∈ splitE8 F := by
  have hx : unipotent i (simple i) c ∈ splitE8 F :=
    subset_closure ⟨i,c,Or.inl rfl⟩
  have hy : unipotent i (-simple i) (-c⁻¹) ∈ splitE8 F :=
    subset_closure ⟨i,-c⁻¹,Or.inr rfl⟩
  exact (splitE8 F).mul_mem ((splitE8 F).mul_mem hx hy) hx

lemma action_opp' (i : Index) (a : Root) (t : F) :
    action i (-a) t (v F a) = v F a + t • h F i + t^2 • v F (-a) := by
  simpa only [Root.neg_neg] using action_opposite i (-a) t

lemma word_h (i j : Index) (a : Root) (c : F) (hc : c ≠ 0) :
    word i a c (h F j) = h F j - coefficient F i j • h F i := by
  simp only [word,mul_apply_eq_comp,unipotent_apply,map_add,map_smul,
    action_h,action_opp',action_opposite,action_self,coeff_self]
  match_scalars <;> field_simp <;> ring

lemma word_pos (i : Index) (a : Root) (c : F) (hc : c ≠ 0) :
    word i a c (v F a) = (c⁻¹)^2 • v F (-a) := by
  simp only [word,mul_apply_eq_comp,unipotent_apply,map_add,map_smul,
    action_h,action_opp',action_opposite,action_self,coeff_self]
  match_scalars <;> field_simp <;> ring

lemma word_neg (i : Index) (a : Root) (c : F) (hc : c ≠ 0) :
    word i a c (v F (-a)) = c^2 • v F a := by
  simp only [word,mul_apply_eq_comp,unipotent_apply,map_add,map_smul,
    action_h,action_opp',action_opposite,action_self,coeff_self]
  match_scalars <;> field_simp <;> ring


lemma word_high (i : Index) {a x : Root} (hw : weight a x = 1) (c : F) (hc : c ≠ 0) :
    word i a c (v F x) = (-c⁻¹) • v F (reflect a x) := by
  have hm : weight (-a) x = -1 := by rw [neg_weight,hw]
  have hp : 0 ≤ weight a x := by omega
  have hr : weight a (reflect a x) = -1 := by rw [weight_reflect_self,hw]
  simp only [word,mul_apply_eq_comp,unipotent_apply,map_add,map_smul,
    action_fixed i hp,action_step i hm,neg_reflect,action_step i hr,reflect_reflect]
  match_scalars <;> field_simp
  ring

lemma word_low (i : Index) {a x : Root} (hw : weight a x = -1) (c : F) (hc : c ≠ 0) :
    word i a c (v F x) = c • v F (reflect a x) := by
  have hm : 0 ≤ weight (-a) x := by rw [neg_weight,hw]; decide
  have hp : 0 ≤ weight a (reflect a x) := by rw [weight_reflect_self,hw]; decide
  have hr : weight (-a) (reflect a x) = -1 := by rw [neg_weight,weight_reflect_self,hw]; decide
  simp only [word,mul_apply_eq_comp,unipotent_apply,map_add,map_smul,
    action_fixed i hp,action_fixed i hm,action_step i hw,neg_reflect,
    action_step i hr,reflect_reflect]
  match_scalars <;> field_simp <;> ring

lemma word_zero (i : Index) {a x : Root} (hw : weight a x = 0) (c : F) :
    word i a c (v F x) = v F x := by
  have hm : 0 ≤ weight (-a) x := by rw [neg_weight,hw]; decide
  have hp : 0 ≤ weight a x := by omega
  simp only [word,mul_apply_eq_comp,unipotent_apply,action_fixed i hp,action_fixed i hm]

end LogRank.Exceptional.Eight
