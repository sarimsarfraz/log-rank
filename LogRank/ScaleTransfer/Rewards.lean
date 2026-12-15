module

public import LogRank.ScaleTransfer.Feasible

/-!
# Pointwise rewards and the best feasible reward

The optimizing product witness of the input data stays fixed. We
optimize its real pairing over the second gauge and the evolving
first-input constraints.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {l : Family G} {Z : H × G → ℝ} {x x' : H → ℝ} {y : G → ℝ}
  {R α δ : ℝ} {w : ∀ j, W j → ℝ}

lemma response_continuous (Z : H × G → ℝ) :
    Continuous (fun a : (H → ℝ) × (G → ℝ) => response a.1 a.2 Z) := by
  unfold response prodVec dotProduct
  fun_prop

lemma best_exists (Y : Gauge G) (Z : H × G → ℝ) (x : H → ℝ) :
    ∃ y, Y.adm y ∧ ∀ v, Y.adm v → response x v Z ≤ response x y Z := by
  obtain ⟨y,hy,hh⟩ := (compact_adm Y).exists_isMaxOn ⟨_,zero_adm Y⟩
    (f := fun v => response x v Z)
    ((response_continuous Z).comp (continuous_const.prodMk continuous_id)).continuousOn
  exact ⟨y,hy,fun _ hv => hh hv⟩

def best (Y : Gauge G) (Z : H × G → ℝ) (x : H → ℝ) : G → ℝ :=
  (best_exists Y Z x).choose

def reward (Y : Gauge G) (Z : H × G → ℝ) (x : H → ℝ) :=
  response x (best Y Z x) Z

lemma best_adm (Y : Gauge G) (Z : H × G → ℝ) (x : H → ℝ) :
    Y.adm (best Y Z x) := (best_exists Y Z x).choose_spec.1

lemma le_reward (hy : Y.adm y) (Z : H × G → ℝ) (x : H → ℝ) :
    response x y Z ≤ reward Y Z x :=
  (best_exists Y Z x).choose_spec.2 y hy

lemma reward_nn (Y : Gauge G) (Z : H × G → ℝ) (x : H → ℝ) :
    0 ≤ reward Y Z x := by
  simpa only [response,slice_dot,zero_dotProduct] using le_reward (zero_adm Y) Z x

lemma abs_reward (hy : Y.adm y) (Z : H × G → ℝ) (x : H → ℝ) :
    |response x y Z| ≤ reward Y Z x := by
  have hn : Y.adm ((-1:ℝ) • y) := by
    rw [adm_iff,value_scale,abs_neg,abs_one,one_mul]
    exact adm_iff.mp hy
  have h := le_reward hn Z x
  rw [response,slice_dot,smul_dotProduct,smul_eq_mul,neg_one_mul,← slice_dot] at h
  exact abs_le.mpr ⟨neg_le.mpr h,le_reward hy Z x⟩

lemma reward_bound (Y : Gauge G) (hz : vnorm Z ≤ R) (hx : vnorm x ≤ 1) :
    |reward Y Z x| ≤ R := response_bound hx (best_adm Y Z x).1 hz

lemma reward_delta (Y : Gauge G) (x x' : H → ℝ) (Z : H × G → ℝ) :
    reward Y Z x - reward Y Z x' ≤ vnorm (slice (x-x') Z) := by
  let y := best Y Z x
  have hy : Y.adm y := best_adm _ _ _
  refine (sub_le_sub_left (le_reward hy Z x') (reward Y Z x)).trans ?_
  change response x y Z - response x' y Z ≤ _
  rw [response,response,slice_dot,slice_dot,← dotProduct_sub]
  have ht : slice x Z - slice x' Z = slice (x-x') Z := by
    funext j
    simp only [slice,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [ht]
  exact (le_abs_self _).trans ((dot_bound _ _).trans (mul_le_of_le_one_left (vnorm_nn _) hy.1))

lemma reward_close (Y : Gauge G) (h : vnorm (slice (x-x') Z) ≤ δ) :
    |reward Y Z x - reward Y Z x'| ≤ δ := by
  have he : slice (x'-x) Z = (-1:ℝ) • slice (x-x') Z := by
    funext j
    simp only [slice,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,sub_mul,
      sum_sub_distrib,neg_sub]
  have hi := reward_delta Y x' x Z
  rw [he,vnorm_scale,abs_neg,abs_one,one_mul] at hi
  exact abs_le.mpr ⟨by linarith only [hi,h],(reward_delta Y x x' Z).trans h⟩

lemma top_exists (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G) (Z : H × G → ℝ)
    (hα : 0 ≤ α) :
    ∃ x, feasible N C (family l) α x ∧
      ∀ u, feasible N C (family l) α u → reward Y Z u ≤ reward Y Z x := by
  let D := {x | feasible N C (family l) α x}
  let E := {y | Y.adm y}
  have hc : IsCompact (D ×ˢ E) := (feasible_compact _ _ _ _).prod (compact_adm _)
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hh⟩ := hc.exists_isMaxOn
    ⟨(0,0),feasible_zero N C l hα,zero_adm Y⟩ (response_continuous Z).continuousOn
  refine ⟨x,hx,fun u hu => ?_⟩
  exact (hh (a := (u,best Y Z u)) ⟨hu,best_adm _ _ _⟩).trans (le_reward hy Z x)

def topInput (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G) (Z : H × G → ℝ) (α : ℝ) :=
  if h : 0 ≤ α then (top_exists N Y C l Z h).choose else 0

def topValue (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G) (Z : H × G → ℝ) (α : ℝ) :=
  reward Y Z (topInput N Y C l Z α)

lemma top_feasible (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G) (Z : H × G → ℝ)
    (hα : 0 ≤ α) : feasible N C (family l) α (topInput N Y C l Z α) := by
  rw [topInput,dite_eq_left hα]
  exact (top_exists _ _ _ _ _ hα).choose_spec.1

lemma le_top (Y : Gauge G) (Z : H × G → ℝ)
    (hα : 0 ≤ α) (hx : feasible N C (family l) α x) :
    reward Y Z x ≤ topValue N Y C l Z α := by
  rw [topValue,topInput,dite_eq_left hα]
  exact (top_exists _ _ _ _ _ hα).choose_spec.2 x hx

lemma top_bound (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hα : 0 ≤ α) (hz : vnorm Z ≤ R) : topValue N Y C l Z α ≤ R :=
  (le_abs_self _).trans (reward_bound _ hz (top_feasible N Y C l Z hα).1)

lemma top_ceiling (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G) (w : ∀ j, W j → ℝ)
    (hα : 0 ≤ α) : ceiling N Y C (family l) α w (topValue N Y C l (Cᵀ *ᵥ product w) α) := by
  intro x y hx hy
  rw [← response_pull]
  exact (abs_reward hy _ x).trans (le_top _ _ hα hx)

end LogRank.ScaleTransfer.Coord
