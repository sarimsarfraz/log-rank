module
public import LogRank.SimpleDegree.Exceptional.Eight.Torus

/-! The torus of a neighboring simple root realizes every nonzero dilation. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Eight
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


open Root

lemma move (i j : Index) {a b : Root} (hw : weight b a = -1) (c t : F) (hc : c ≠ 0) :
    unipotent i a t * torus j b c = torus j b c * unipotent i a (c*t) := by
  apply LinearEquiv.toLinearMap_injective
  apply linear_ext
  · intro k
    change unipotent i a t (torus j b c (h F k)) =
      torus j b c (unipotent i a (c*t) (h F k))
    simp only [torus_h j k b c hc,unipotent_apply,action_h,map_add,map_smul,
      torus_v j b c hc,hw,zpow_neg_one]
    match_scalars <;> field_simp
  intro x
  change unipotent i a t (torus j b c (v F x)) =
    torus j b c (unipotent i a (c*t) (v F x))
  by_cases hx : x = -a
  · subst x
    have hp : weight b (-a) = 1 := by rw [weight_neg,hw]; decide
    simp only [torus_v j b c hc,unipotent_apply,map_add,map_smul,action_opposite,
      torus_h j i b c hc,hp,hw,zpow_one,zpow_neg_one]
    match_scalars <;> field_simp
  by_cases ht : weight a x = -1
  · have hr : weight b (reflect a x) = weight b x - 1 := by
      rw [weight_reflect,hw,ht]
      ring
    simp only [torus_v j b c hc,unipotent_apply,map_add,map_smul,action_step i ht,
      hr,zpow_sub₀ hc,zpow_one]
    match_scalars <;> field_simp
  have hp : 0 ≤ weight a x := by
    by_cases he : x = a
    · rw [he,weight_self]
      decide
    have := weight_range he hx
    omega
  simp only [torus_v j b c hc,unipotent_apply,map_smul,action_fixed i hp]

def rootElement (t : F) : splitE8 F :=
  ⟨unipotent 1 (simple 1) t,subset_closure ⟨1,t,Or.inl rfl⟩⟩

def diagonal (c : Fˣ) : splitE8 F :=
  ⟨torus 3 (simple 3) (c:F),torus_mem 3 c.val⟩

theorem root_add (s t : F) :
    rootElement (s+t) = rootElement s * rootElement t :=
  Subtype.ext (unipotent_add 1 (simple 1) s t)

theorem root_injective : Function.Injective (rootElement (F := F)) :=
  fun _ _ he => unipotent_injective 1 (simple 1) (congrArg Subtype.val he)

theorem root_move (c : Fˣ) (t : F) :
    rootElement t * diagonal c = diagonal c * rootElement (c.val*t) :=
  Subtype.ext (move 1 3 neighboring c.val t c.ne_zero)

theorem root_not_central : rootElement (1:F) ∉ center (splitE8 F) := by
  intro he
  let g : splitE8 F := ⟨unipotent 1 (-simple 1) 1,subset_closure ⟨1,1,Or.inr rfl⟩⟩
  have hh := congrArg (fun k : splitE8 F => k.val (v F (simple 1)) (.inl 1))
    (mem_center_iff.mp he g)
  simp only [g,rootElement,Subgroup.coe_mul,mul_apply_eq_comp,unipotent_apply,map_add,
    map_smul,action_opp',action_opposite,action_self,action_h,coeff_self] at hh
  simp [v,h,Pi.basisFun_apply] at hh

end LogRank.Exceptional.Eight
