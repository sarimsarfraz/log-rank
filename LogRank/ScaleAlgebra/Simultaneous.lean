module

public import LogRank.ScaleAlgebra.ContinuousWeights
public import LogRank.Brouwer.Main

/-!
# Simultaneous control of continuously varying positive forms
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped Matrix.Norms.Frobenius

variable {I : Type} {U V : I → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]

def testSpace (U : I → Type) [∀ i, Fintype (U i)] : Set ((i : I) → Mat (U i)) :=
  {X | ∀ i, X i ∈ coneBall _}

lemma testSpace_nonempty (U : I → Type) [∀ i, Fintype (U i)] : (testSpace U).Nonempty := by
  choose X hX using (fun i => (coneBall_nonempty (I := U i)))
  exact ⟨X,hX⟩

lemma testSpace_compact (U : I → Type) [∀ i, Fintype (U i)] :
    IsCompact (testSpace U) :=
  isCompact_pi_infinite (s := fun i => coneBall (U i)) fun _ => coneBall_compact

lemma testSpace_convex (U : I → Type) [∀ i, Fintype (U i)] :
    Convex ℝ (testSpace U) := fun _ hx _ hy _ _ ha hb he i =>
  coneBall_convex (hx i) (hy i) ha hb he

abbrev Domain (U V : I → Type) [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] :=
  ↥(testSpace U ×ˢ testSpace V)

lemma continuous_first (i : I) : Continuous fun p : Domain U V => p.val.1 i :=
  (continuous_apply i).comp continuous_subtype_val.fst

lemma continuous_second (i : I) : Continuous fun p : Domain U V => p.val.2 i :=
  (continuous_apply i).comp continuous_subtype_val.snd

variable [Fintype I] [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (U i)] [∀ i, Nonempty (V i)]

/-- A single application of the fixed-point theorem controls every one
of the finitely many forms on the chosen pair of positive test families. -/
theorem simultaneous_response (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (R : Domain U V → (i : I) → Mat (U i × V i))
    (hr : ∀ p i, (R p i).PosSemidef)
    (hR : ∀ i, Continuous fun p => R p i)
    (hm : ∀ p i, probe (R p i) (p.val.1 i) (p.val.2 i) ≤ c i) :
    ∃ p, ∀ (i : I) (X : Mat (U i)), X.PosSemidef → ∀ Y : Mat (V i), Y.PosSemidef →
      probe (R p i) X Y ≤ 2 * c i * fnorm X * fnorm Y := by
  let f (p : Domain U V) : Domain U V :=
    ⟨(fun i => step (c i) (response (R p i) (p.val.2 i)),
      fun i => step (c i) (response (turn (R p i)) (p.val.1 i))),
      fun i => step_ball (hc i) (response_psd (hr p i) (p.property.2 i).1),
      fun i => step_ball (hc i) (response_psd (turn_psd (hr p i)) (p.property.1 i).1)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_pi fun i => continuous_step (hc i)
        (continuous_response (hR i) (continuous_second i))
        (fun p => response_psd (hr p i) (p.property.2 i).1)
    exact continuous_pi fun i => continuous_step (hc i)
      (continuous_response (continuous_turn (hR i)) (continuous_first i))
      (fun p => response_psd (turn_psd (hr p i)) (p.property.1 i).1)
  obtain ⟨p,hp⟩ := Brouwer.fixed_point
    ((testSpace_compact U).prod (testSpace_compact V))
    ((testSpace_convex U).prod (testSpace_convex V))
    ((testSpace_nonempty U).prod (testSpace_nonempty V)) f hf
  refine ⟨p,fun i _ hx _ hy => fixed_estimate (hc i) (hr p i)
    (p.property.1 i).1 (p.property.2 i).1 ?_ ?_ (hm p i) hx hy⟩
  · exact congrArg (fun p : Domain U V => p.val.1 i) hp.symm
  exact congrArg (fun p : Domain U V => p.val.2 i) hp.symm

#print axioms simultaneous_response

end LogRank.ScaleAlgebra
