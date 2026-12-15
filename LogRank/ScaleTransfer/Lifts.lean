module

public import LogRank.ScaleTransfer.Rewards
public import LogRank.ScaleTransfer.Weights

/-!
# Minimum-norm lifts in nested cells

The lift of an empty cell is defined as zero and has weight zero.
For a surviving center the change in squared norm controls the
squared distance moved when new tests are imposed.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {x v : H → ℝ} {y : G → ℝ}
  {R α δ A B T d : ℝ} {t : ℕ} {F : Directions G t}

lemma minimum_exists (hh : (cell N C l Z α δ v).Nonempty) :
    ∃ x ∈ cell N C l Z α δ v, ∀ u ∈ cell N C l Z α δ v, vnorm x^2 ≤ vnorm u^2 := by
  obtain ⟨x,hx,h⟩ := (cell_compact N C l Z α δ v).exists_isMinOn hh
    ((continuous_vnorm.pow 2).continuousOn)
  exact ⟨x,hx,fun _ hu => h hu⟩

def minimum (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (Z : H × G → ℝ) (α δ : ℝ) (v : H → ℝ) :=
  if h : (cell N C l Z α δ v).Nonempty then (minimum_exists h).choose else 0

lemma minimum_mem (hh : (cell N C l Z α δ v).Nonempty) :
    minimum N C l Z α δ v ∈ cell N C l Z α δ v := by
  rw [minimum,dite_eq_left hh]
  exact (minimum_exists hh).choose_spec.1

lemma minimum_le (hx : x ∈ cell N C l Z α δ v) :
    vnorm (minimum N C l Z α δ v)^2 ≤ vnorm x^2 := by
  have hh : (cell N C l Z α δ v).Nonempty := ⟨x,hx⟩
  rw [minimum,dite_eq_left hh]
  exact (minimum_exists hh).choose_spec.2 _ hx

lemma minimum_norm (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (Z : H × G → ℝ) (α δ : ℝ) (v : H → ℝ) :
    vnorm (minimum N C l Z α δ v) ≤ 1 := by
  by_cases h : (cell N C l Z α δ v).Nonempty
  · exact (minimum_mem h).1.1
  rw [minimum,dite_eq_right h,vnorm_zero]
  exact zero_le_one

lemma cell_subset (hl : l ⊆ l') : cell N C l' Z α δ v ⊆ cell N C l Z α δ v :=
  fun _ hx => ⟨feasible_of_subset hl hx.1,hx.2⟩

lemma minimum_progress (hx : x ∈ cell N C l Z α δ v) :
    vnorm (minimum N C l Z α δ v)^2 + vnorm (minimum N C l Z α δ v - x)^2 ≤
      vnorm x^2 := by
  let u := minimum N C l Z α δ v
  have hu : u ∈ cell N C l Z α δ v := minimum_mem ⟨x,hx⟩
  have he : ∀ z ∈ cell N C l Z α δ v, vnorm (0-u)^2 ≤ vnorm (0-z)^2 := by
    intro z hz
    rw [vnorm_sub_sq,vnorm_sub_sq 0 z,zero_dotProduct,zero_dotProduct]
    exact sub_le_sub_right (add_le_add_right (minimum_le hz) _) _
  have hi := minimizer_inner (cell_convex _ _ _ _ _ _ _) hu hx he
  rw [sub_dotProduct,zero_dotProduct,dotProduct_sub,← vnorm_sq] at hi
  change vnorm u^2 + vnorm (u-x)^2 ≤ _
  rw [vnorm_sub_sq]
  linarith only [hi]

def addList (l : Family G) (Y : Gauge G) (F : Directions G t) : Family G :=
  l ∪ univ.image (direction Y F)

lemma old_subset (l : Family G) (Y : Gauge G) (F : Directions G t) :
    l ⊆ addList l Y F := subset_union_left

lemma new_member (l : Family G) (Y : Gauge G) (F : Directions G t) (b : Signs t) :
    direction Y F b ∈ addList l Y F := mem_union_right _ (mem_image_of_mem _ (mem_univ b))

lemma minimum_rejected (hR : 0 < R) (hC : Bound C R)
    (hd : 0 < d) (hα : d ≤ α)
    (hh : (cell N C (addList l Y F) Z α δ v).Nonempty)
    (hr : rejects N C α Y F (minimum N C l Z α δ v)) :
    vnorm (minimum N C l Z α δ v)^2 + (d/R)^2 ≤
      vnorm (minimum N C (addList l Y F) Z α δ v)^2 := by
  let z := minimum N C (addList l Y F) Z α δ v
  have hz : z ∈ cell N C (addList l Y F) Z α δ v := minimum_mem hh
  refine le_trans ?_ (minimum_progress (cell_subset (old_subset _ _ _) hz))
  apply add_le_add_right
  apply pow_le_pow_left₀ (by positivity)
  obtain ⟨b,hb⟩ := hr
  by_contra! he
  exact hb (pass_near hR hC (hz.1.2 ⟨_,new_member l Y F b⟩)
    (direction_adm Y F b).1 (he.le.trans (div_le_div_of_nonneg_right hα hR.le)))

end LogRank.ScaleTransfer.Coord
