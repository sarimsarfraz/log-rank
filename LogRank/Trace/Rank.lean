module

public import LogRank.Trace.Spec
public import LogRank.BobRank.Labels

/-!
# Rank reduction using the matrix of pairwise row differences
-/

@[expose] public section
noncomputable section
namespace LogRank.Trace
open Finset Ordered
open scoped Classical

variable {X Y : Type}

open Fractional Matrix TwoThirds

/-- Measure rank after passing to all pairwise differences of rows. This
annihilates constant columns and needs no augmentation of the input. -/
def drk (f : X → Y → ℝ) (S : Finset X) (T : Finset Y) :=
  rankOn (Rank.diff f) (S ×ˢ S) T

variable {f : X → Y → ℝ} {S U : Finset X} {T W : Finset Y}

theorem drk_le [Fintype X] [Fintype Y] (f : X → Y → ℝ) (S : Finset X) (T : Finset Y) :
    drk f S T ≤ (Matrix.of f).rank :=
  (Rank.diff_rank f S T).trans ((rankOn_mono _ (subset_univ S) (subset_univ T)).trans_eq
    (rankOn_univ _))

theorem drk_zero (h : drk f S T = 0) : Column f S T := by
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨B,_,hc,hs⟩ := basis_exists (Rank.diff f) (S ×ˢ S) T
    have hem : B = ∅ := card_eq_zero.mp (hc.trans h)
    refine ⟨f z,fun x hx y hy => sub_eq_zero.mp ?_⟩
    obtain ⟨c,he⟩ := hs (x,z) (mem_product.mpr ⟨hx,hz⟩)
    change Rank.diff f (x,z) y = 0
    rw [he y hy,hem,sum_empty]
  exact ⟨fun _ => 0,fun x hx => (hn ⟨x,hx⟩).elim⟩

/-- A zero corner allows the two strip ranks to add with no loss. -/
theorem zero_corner {M : Matrix X Y ℝ} (hu : U ⊆ S) (hw : W ⊆ T)
    (h : ∀ x ∈ U, ∀ y ∈ W, M x y = 0) :
    rankOn M U T + rankOn M S W ≤ rankOn M S T := by
  obtain ⟨I,_,hi,A,B,he⟩ := Factors.full (fun x : S => fun y : T => M x.val y.val)
  let u (x : U) : S := ⟨x.val,hu x.property⟩
  let w (y : W) : T := ⟨y.val,hw y.property⟩
  let L := Matrix.of (fun x : U => fun i => A i (u x))
  let R := Matrix.of (fun i => fun y : W => B i (w y))
  have h₁ : rankOn M U T ≤ L.rank := by
    have hc : Matrix.of (fun x : U => fun y : T => M x.val y.val) = L * Matrix.of B := by
      ext x y
      exact he (u x) y
    change (Matrix.of (fun x : U => fun y : T => M x.val y.val)).rank ≤ _
    rw [hc]
    exact rank_mul_le_left _ _
  have h₂ : rankOn M S W ≤ R.rank := by
    have hc : Matrix.of (fun x : S => fun y : W => M x.val y.val) =
        (Matrix.of fun x i => A i x) * R := by
      ext x y
      exact he x (w y)
    change (Matrix.of (fun x : S => fun y : W => M x.val y.val)).rank ≤ _
    rw [hc]
    exact rank_mul_le_right _ _
  have h₃ : L * R = 0 := by
    ext x y
    exact (he (u x) (w y)).symm.trans (h x x.property y y.property)
  refine (Nat.add_le_add h₁ h₂).trans ((rank_mul_ge L R).trans ?_)
  rw [h₃,rank_zero,zero_add]
  exact hi

theorem strip (hu : U ⊆ S) (hw : W ⊆ T) (h : ∀ y ∈ W, ∃ c : ℝ, ∀ x ∈ U, f x y = c) :
    drk f U T + drk f S W ≤ drk f S T := by
  apply zero_corner (product_subset_product hu hu) hw
  intro p hp y hy
  obtain ⟨c,hc⟩ := h y hy
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact sub_eq_zero.mpr ((hc _ h₁).trans (hc _ h₂).symm)

#print axioms strip

end LogRank.Trace
