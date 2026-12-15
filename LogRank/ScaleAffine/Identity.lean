module

public import LogRank.ScaleAffine.Mixed

/-!
# The exact Stein identity and its positive correction
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

namespace Noise

variable {D V W X Z I J : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype W]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (N : Noise X V) (P : Formal D V W Z) (b : ℝ)
  (A : Matrix (J → Z) (I → Z) ℝ) (f : I → Role D V) (g : J → Role D V)


def terms (t : Role D V) (K : (V → ℝ) → (V → ℝ) → ℝ) :=
  N.μ.E fun y => K (N.r y) (t.partner (N.r y) (N.w y))

def charge (t : Role D V) (K : (V → ℝ) → (V → ℝ) → ℝ) :=
  if t = .F then ∑ v, K (N.rootΔ.col v) (N.rootΔ.col v) else 0

def contribution (t : Role D V) (K : (V → ℝ) → (V → ℝ) → ℝ) :=
  probe K (link N.left N.right .F t.tag - link N.left N.right .G t.tag)

lemma contribution_active {t : Role D V} (ht : t.active)
    {K : (V → ℝ) → (V → ℝ) → ℝ} (hk : Resolves K) :
    N.contribution t K = N.terms t K + N.charge t K := by
  cases t with
  | F =>
    change probe K (cross N.left.F N.right.F - cross N.left.G N.right.F) = _
    rw [N.step_F,probe_add,hk.moment,← N.delta_cross,hk.cross,charge,ite_eq_left rfl]
    rfl
  | G =>
    change probe K (cross N.left.F N.right.G - cross N.left.G N.right.G) = _
    rw [N.step_G,hk.moment,charge,ite_eq_right (by simp),add_zero]
    rfl
  | fixed y => exact False.elim ht
  | old d => exact False.elim ht

lemma contribution_zero {t : Role D V} (ht : ¬ t.active)
    (K : (V → ℝ) → (V → ℝ) → ℝ) : N.contribution t K = 0 := by
  cases t <;> simp_all [Role.active,contribution,link,Role.tag,Slopes.get]

def paired (i : I) (j : J) (x y : V → ℝ) :=
  N.mixed P b A (update f i (.fixed x)) (update g j (.fixed y))

lemma paired_eq (i : I) (j : J) :
    N.paired P b A f g i j =
      kernel P b N.left N.right A (Role.tag ∘ f) (Role.tag ∘ g) i j := by
  funext x y
  simp only [paired,mixed,comp_update,Role.tag,ScaleAffine.kernel]

lemma paired_resolves (i : I) (j : J) : Resolves (N.paired P b A f g i j) := by
  rw [N.paired_eq]
  exact kernel_resolves _ _ _ _ _ _ _ _ _

lemma identity {i : I} (hi : f i = .F) :
    N.mixed P b A f g - N.mixed P b A (update f i .G) g =
      b^2 * ∑ j with (g j).active,
        (N.terms (g j) (N.paired P b A f g i j) +
          N.charge (g j) (N.paired P b A f g i j)) := by
  have h : ((Role.tag ∘ f) i).plain = (Tag.G : Tag D V).plain := by
    rw [Function.comp_apply,hi]
    rfl
  rw [mixed,mixed,comp_update,show Role.tag (.G : Role D V) = .G from rfl,
    pairing_change P b N.left N.right (Role.tag ∘ f) (Role.tag ∘ g) A i .G h]
  apply congrArg (b^2 * ·)
  simp only [Function.comp_apply,hi,show Role.tag (.F : Role D V) = .F from rfl]
  change ∑ j, N.contribution (g j)
    (kernel P b N.left N.right A (Role.tag ∘ f) (Role.tag ∘ g) i j) = _
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [← N.paired_eq]
  split
  next h => exact N.contribution_active h (N.paired_resolves _ _ _ _ _ i j)
  next h => exact N.contribution_zero h _

#print axioms identity

end Noise
end LogRank.ScaleAffine
