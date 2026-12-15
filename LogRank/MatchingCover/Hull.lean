module
public import LogRank.MatchingCover.Evaluation
public import Mathlib.Analysis.Convex.Extreme

/-!
# Boolean vertices of affine matching models

The two ambient affine maps only have to be inverse on the polytopes.
Neither map must be an ambient equivalence. The proof derives the
correspondence of vertices from these convex-hull assumptions.
-/

@[expose] public section
noncomputable section
namespace LogRank.MatchingCover
open Matching
open scoped Classical

variable {I J X Y V E : Type}

def Binary (S : Set (I → ℝ)) (l r : ℝ) := ∀ x ∈ S, ∀ i, x i = l ∨ x i = r

private lemma endpoint {l r x u v a b : ℝ}
    (hu : l ≤ u ∧ u ≤ r) (hv : l ≤ v ∧ v ≤ r) (hx : x = l ∨ x = r)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (he : a*u+b*v=x) : u = x := by
  rcases hx with rfl | rfl
  · refine le_antisymm ?_ hu.1
    by_contra! hn
    linarith only [he,congrArg (fun t : ℝ => t*x) hab,
      mul_pos ha (sub_pos.mpr hn),mul_nonneg hb.le (sub_nonneg.mpr hv.1)]
  refine le_antisymm hu.2 ?_
  by_contra! hn
  linarith only [he,congrArg (fun t : ℝ => t*x) hab,
      mul_pos ha (sub_pos.mpr hn),mul_nonneg hb.le (sub_nonneg.mpr hv.2)]

lemma Binary.extreme {S : Set (I → ℝ)} {x : I → ℝ} {l r : ℝ}
    (h : Binary S l r) (hl : l ≤ r) (hx : x ∈ S) :
    x ∈ Set.extremePoints ℝ (convexHull ℝ S) := by
  have hs : convexHull ℝ S ⊆ Set.Icc (fun _ => l) (fun _ => r) := by
    refine convexHull_min ?_ (convex_Icc _ _)
    intro u hu
    constructor
    · intro i
      rcases h u hu i with hi | hi <;> simp [hi,hl]
    intro i
    rcases h u hu i with hi | hi <;> simp [hi,hl]
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ hx,?_⟩
  rintro u hu v hv ⟨a,b,ha,hb,hab,he⟩
  funext i
  exact endpoint ⟨(hs hu).1 i,(hs hu).2 i⟩ ⟨(hs hv).1 i,(hs hv).2 i⟩
    (h x hx i) ha hb hab (congrFun he i)

structure HullMaps (S : Set (I → ℝ)) (T : Set (J → ℝ))
    (P : (I → ℝ) →ᵃ[ℝ] (J → ℝ)) (Q : (J → ℝ) →ᵃ[ℝ] (I → ℝ)) : Prop where
  forward : Set.MapsTo P (convexHull ℝ S) (convexHull ℝ T)
  backward : Set.MapsTo Q (convexHull ℝ T) (convexHull ℝ S)
  left : Set.LeftInvOn Q P (convexHull ℝ S)
  right : Set.LeftInvOn P Q (convexHull ℝ T)

namespace HullMaps
variable {S : Set (I → ℝ)} {T : Set (J → ℝ)}
    {P : (I → ℝ) →ᵃ[ℝ] (J → ℝ)} {Q : (J → ℝ) →ᵃ[ℝ] (I → ℝ)}

lemma symm (h : HullMaps S T P Q) : HullMaps T S Q P :=
  ⟨h.backward,h.forward,h.right,h.left⟩

lemma vertices (h : HullMaps S T P Q) {l r : ℝ} (hs : Binary S l r) (hl : l ≤ r) :
    Set.MapsTo P S T := by
  intro x hx
  have hx' := subset_convexHull ℝ S hx
  refine extremePoints_convexHull_subset (𝕜 := ℝ)
    (mem_extremePoints_iff_left.mpr ⟨h.forward hx',?_⟩)
  intro u hu v hv hp
  have hq : x ∈ openSegment ℝ (Q u) (Q v) := by
    rw [← image_openSegment]
    exact ⟨P x,hp,h.left hx'⟩
  have he := (mem_extremePoints_iff_left.mp (hs.extreme hl hx)).2
    _ (h.backward hu) _ (h.backward hv) hq
  exact (h.right hu).symm.trans (congrArg P he)

end HullMaps

def row (c : Bool → ℝ) (f : X → Y → Bool) (x : X) (y : Y) := c (f x y)

lemma binary_rows (c : Bool → ℝ) (f : X → Y → Bool) :
    Binary (Set.range (row c f)) (c false) (c true) := by
  rintro _ ⟨x,rfl⟩ y
  unfold row
  cases f x y <;> simp

lemma span_rows (c : Bool → ℝ) (f : X → Y → Bool) :
    vectorSpan ℝ (Set.range (row c f)) ≤ Submodule.span ℝ (Set.range (row sign f)) := by
  rw [vectorSpan_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_,⟨x,rfl⟩,_,⟨z,rfl⟩,rfl⟩
  have he : row c f x -ᵥ row c f z = ((c true - c false)/2) • (row sign f x - row sign f z) := by
    funext i
    simp only [vsub_eq_sub,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,row]
    cases f x i <;> cases f z i <;> norm_num [sign]
  change row c f x -ᵥ row c f z ∈ Submodule.span ℝ (Set.range (row sign f))
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.subset_span (Set.mem_range_self _)) (Submodule.subset_span (Set.mem_range_self _)))

variable [Fintype E]

def HullModel (G : Network V E) (f : X → Y → Bool) (c : Bool → ℝ) :=
  ∃ (P : (E → ℝ) →ᵃ[ℝ] (Y → ℝ)) (Q : (Y → ℝ) →ᵃ[ℝ] (E → ℝ)),
    HullMaps (points G) (Set.range (row c f)) P Q

lemma binary_points (G : Network V E) : Binary (points G) 0 1 := by
  rintro _ ⟨M,_,rfl⟩ i
  unfold vec
  split <;> simp

lemma dim_le_rank [Fintype X] [Fintype Y] {c : Bool → ℝ} {G : Network V E}
    {f : X → Y → Bool} (h : HullModel G f c) :
    dim G ≤ (Matrix.of fun x y => sign (f x y)).rank := by
  obtain ⟨P,Q,h⟩ := h
  have hsub : points G ⊆ Q '' Set.range (row c f) := by
    intro x hx
    exact ⟨P x,h.vertices (binary_points G) zero_le_one hx,
      h.left (subset_convexHull ℝ _ hx)⟩
  have he := vectorSpan_mono ℝ hsub
  rw [← Q.map_vectorSpan] at he
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono he).trans
    ((Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono (span_rows c f)))

end LogRank.MatchingCover
