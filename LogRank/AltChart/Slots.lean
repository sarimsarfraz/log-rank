module
public import LogRank.AltChart.Width
public import LogRank.AltSlots.Descent

/-! Descent from the embedded perfect preimage to the unmarked action. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

open Charts GroupEntropy Interaction.Clifford AltSlots Matrix Real
open scoped Matrix

variable [Fintype I] [Finite T] [Fintype H]
  {p : T →* Alt I α} {k : T →* H} {S : Marks I α}
  {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
  {N : Subgroup H} [N.Normal] {P : Table N A} {U : URep H ι} {u : A}
  (C : Copies P U u)

theorem descend (hk : Function.Injective k) (hp : Function.Surjective p)
    (hker : ∀ t, p t = 1 → k t ∈ N)
    (hu : u ∈ types P U) (hf : Fixed P u ((away p S).map k))
    (h5 : ∀ i, 5 ≤ (S i)ᶜ.card)
    (hs : ∀ i, 10 + 40 * log (P.multiplicity (U.restrict N) u:ℝ) ≤ ((S i)ᶜ.card:ℝ)) :
    ∃ V : URep (Free S) (Fin (P.multiplicity (U.restrict N) u)),
      ∀ (s : away p S) j, U.mat (k s) * C.J j =
        ∑ i, V.mat (project p S s) i j • C.J i := by
  let K := (away p S).map k
  let e : away p S ≃* K := (away p S).equivMapOfInjective k hk
  let proj : K →* Free S := (project p S).comp e.symm.toMonoidHom
  have he (s : away p S) : proj (e s) = project p S s :=
    congrArg (project p S) (e.symm_apply_apply s)
  have hproj : Function.Surjective proj := (project_surjective p S hp h5).comp e.symm.surjective
  have ht (s : K) (h : s ∈ proj.ker) : (s:H) ∈ N := by
    obtain ⟨x,rfl⟩ := e.surjective s
    rw [MonoidHom.mem_ker,he,project_ker] at h
    exact hker x h
  have _ : Group.IsPerfect K := isPerfect_iff.mpr (by
    unfold K
    rw [← map_commutator]
    exact congrArg (Subgroup.map k) (residual_perfect _))
  obtain ⟨V,hV⟩ := C.descend_pi (α := fun i => ↥((S i)ᶜ)) hu hf proj hproj ht
    (fun i => by rw [Fintype.card_coe]; exact hs i) Group.IsPerfect.commutator_eq_top
  refine ⟨V,fun s j => ?_⟩
  have h := hV (e s) j
  rw [he] at h
  exact h

end LogRank.AltChart
