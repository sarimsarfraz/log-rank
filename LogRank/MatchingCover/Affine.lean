module
public import LogRank.MatchingCover.Hull

/-!
# Private affine functionals and coordinate pullbacks

A functional can be an arbitrary real affine map on edge space. Its
values on perfect matchings must belong to the public integer interval.
Only those values are encoded, so the type of affine maps need not be
finite. The same expansion gives the affine objectives for Boolean
columns of an isomorphic polytope.
-/

@[expose] public section
noncomputable section
namespace LogRank.MatchingCover
open Finset Matching
open scoped Classical

variable {E W : Type} [AddCommGroup W] [Module ℝ W]

def unitVec (e : E) (j : E) : ℝ := if j = e then 1 else 0

lemma vec_sum (M : Finset E) : vec M = ∑ e ∈ M, unitVec e := by
  funext i
  simp [unitVec,vec]

lemma expand (P : (E → ℝ) →ᵃ[ℝ] W) (M : Finset E) :
    P (vec M) = P 0 + ∑ e ∈ M, P.linear (unitVec e) := by
  have h := P.map_vadd 0 (vec M)
  rw [vadd_eq_add,add_zero,vadd_eq_add,add_comm _ (P 0)] at h
  rw [h,vec_sum,map_sum]

variable {V X Y : Type} [Fintype E] {b : ℕ}

/-- A private real affine functional taking integer values from 0 to b
on the entire family of perfect matchings. -/
abbrev RealObjective (G : Network V E) (b : ℕ) :=
  {F : (E → ℝ) →ᵃ[ℝ] ℝ // ∀ M, IsPerfect G M →
    ∃ i : Fin (b+1), (i.val : ℝ) = F (vec M)}

/-- The public output is the exact real value, via a finite set of
possible leaf labels. -/
theorem affine_evaluation [Fintype V] (htriple : TripleBound) (G : Network V E)
    (hcert : Certificates G) (hb : 1 ≤ b) :
    ValueProtocol (fun (M : Perfect G) (F : RealObjective G b) => F.val (vec M.val))
      (cost b (dim G)) := by
  let g (F : RealObjective G b) (M : Finset E) : Fin (b+1) :=
    if hm : IsPerfect G M then (F.property M hm).choose else 0
  have he (F : RealObjective G b) (M : Finset E) (hm : IsPerfect G M) :
      ((g F M).val : ℝ) = F.val (vec M) := by
    unfold g
    rw [dite_eq_left hm]
    exact (F.property M hm).choose_spec
  have hs (F : RealObjective G b) : Score G (g F) :=
    ⟨F.val 0,fun e => F.val.linear (unitVec e),fun M hm =>
      (he F M hm).trans (expand F.val M)⟩
  have hv := evaluate_maps htriple G hcert hb (fun M : Perfect G => M.val) g
    (fun M => M.property) hs
  convert decode hv (fun i => (i.val : ℝ)) using 1
  exact funext fun M => funext fun F => (he F M.val M.property).symm

def column (c : Bool → ℝ) (P : (E → ℝ) →ᵃ[ℝ] (Y → ℝ)) (y : Y) (M : Finset E) : Fin 2 :=
  if P (vec M) y = c true then 1 else 0

lemma column_score {G : Network V E} {f : X → Y → Bool} {c : Bool → ℝ}
    {P : (E → ℝ) →ᵃ[ℝ] (Y → ℝ)} (hc : c false < c true)
    (hP : Set.MapsTo P (points G) (Set.range (row c f))) (y : Y) :
    Score G (column c P y) := by
  let t := c true - c false
  refine ⟨(P 0 y - c false)/t,fun e => P.linear (unitVec e) y/t,fun M hm => ?_⟩
  obtain ⟨x,hx⟩ := hP (show vec M ∈ points G from ⟨M,hm,rfl⟩)
  have he : P (vec M) y = c (f x y) := congrFun hx.symm y
  trans (P (vec M) y - c false)/t
  · unfold column
    rw [he]
    cases f x y
    · simp [hc.ne]
    simp [t,sub_ne_zero.mpr hc.ne']
  rw [expand,Pi.add_apply]
  simp only [Finset.sum_apply]
  rw [← Finset.sum_div,← add_div]
  ring

end LogRank.MatchingCover
