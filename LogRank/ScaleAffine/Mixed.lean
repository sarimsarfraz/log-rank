module

public import LogRank.ScaleAffine.Compare
public import LogRank.ScaleAffine.Noise

/-!
# Terminal identities for the asymmetric affine model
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


/-- This auxiliary value uses different affine slopes on the two sides. -/
def mixed := pairing P b N.left N.right A (Role.tag ∘ f) (Role.tag ∘ g)

lemma mixed_flip : N.mixed P b Aᵀ g f = N.mixed P b A f g := by
  rw [mixed,mixed,← pairing_flip P b N.left N.right A]
  exact Links.pairing_eq (fun _ _ => N.swap _ _) P b Aᵀ

def zeroSlopes (V : Type) : Slopes V V := ⟨0,0⟩

lemma initial_link {s t : Role D V} (hs : s ≠ .F) (ht : t ≠ .F) :
    link N.left N.right s.tag t.tag =
      link (zeroSlopes V) (zeroSlopes V) s.tag t.tag := by
  cases s <;> cases t <;>
    simp_all only [Role.tag,Slopes.get,link,zeroSlopes,cross_zero_left,cross_zero_right,
      N.gg,ne_eq,not_true_eq_false]

omit [Fintype I] [Fintype Z] [DecidableEq I] [Fintype W] in
lemma initial_paint (hf : ∀ i, f i ≠ .F) :
    paint P b (zeroSlopes V) ∘ (Role.tag ∘ f) =
      (fun i z => rename Sum.inl (P.eval (f i) z)) := by
  funext i z
  specialize hf i
  simp only [Function.comp_apply,paint]
  cases h : f i <;> simp_all [Role.tag,Tag.plain,Slopes.get,zeroSlopes,fresh_zero]

lemma mixed_initial (hf : ∀ i, f i ≠ .F) (hg : ∀ j, g j ≠ .F) :
    N.mixed P b A f g = predicted P A f g := by
  have h : Links N.left N.right (zeroSlopes V) (zeroSlopes V) (Role.tag ∘ f)
      (Role.tag ∘ g) := fun i j => N.initial_link (hf i) (hg j)
  rw [mixed,h.pairing_eq,pairing,initial_paint P b f hf,initial_paint P b g hg,test_rename]
  rfl

lemma final_link {s t : Role D V} (hs : s ≠ .G) (ht : t ≠ .G) :
    link N.left N.right s.tag t.tag = link N.final N.final s.tag t.tag := by
  cases s <;> cases t <;>
    simp_all only [Role.tag,Slopes.get,link,final,cross_zero_left,cross_zero_right,
      N.ff,cross_root,ne_eq,not_true_eq_false]

omit [Fintype I] [Fintype Z] [DecidableEq I] [Fintype W] in
lemma final_paint :
    paint P b N.final ∘ (Role.tag ∘ f) = (gaussian P N.pos b).eval ∘ f := by
  funext i z
  simp only [Function.comp_apply,paint]
  cases f i <;>
    simp [Role.tag,Tag.plain,Slopes.get,final,fresh_zero,gaussian,Formal.eval,Formal.renameL]

lemma mixed_final (hf : ∀ i, f i ≠ .G) (hg : ∀ j, g j ≠ .G) :
    N.mixed P b A f g = predicted (gaussian P N.pos b) A f g := by
  have h : Links N.left N.right N.final N.final (Role.tag ∘ f)
      (Role.tag ∘ g) := fun i j => N.final_link (hf i) (hg j)
  rw [mixed,h.pairing_eq,pairing,N.final_paint P b f,N.final_paint P b g]
  rfl

end Noise
end LogRank.ScaleAffine
