module
public import LogRank.TangentArity.Marked

/-!
# Trace bound for the window

The pencil is applied before summing over the spectral bins. Thus the
constant is independent of both their number and the anchor dimension.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleCuts
variable {X I H W Y V : Type} [Fintype X] [Fintype I] [Fintype H] [Fintype W] [Fintype Y]
  [Fintype V] {μ : Law X} {a : Signal μ V} {u : Signal μ I} {C : Mat V}
  {d b R k D t s : ℝ} {L : ℕ} {J : Mat (I × W)}
  {A : Matrix (W × Y) (I × V) ℝ} {F : Matrix (W × Y) (H × X) ℝ}
  {B : Matrix (H × X) V ℝ}

def Weighted (μ : Law X) (F : Matrix (W × Y) (H × X) ℝ) : Prop :=
  ∀ x, ∑ j, vnorm (F.col (j,x))^2 ≤ μ x

lemma Weighted.apply {M : Matrix (I × W) W ℝ} (h : Weighted μ F)
    (x : X) (hm : Op M R) :
    ∑ j, vnorm ((M ⊗ₖ (1:Mat Y)) *ᵥ F.col (j,x))^2 ≤ R^2 * μ x := by
  have he := hm.kron (Op.one Y)
  rw [mul_one] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x) (sq_nonneg R))
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ =>
    by simpa only [vnorm_sq] using he.quad (F.col (j,x))

lemma Weighted.comp {W' Y' : Type} [Fintype W'] [Fintype Y']
    {M : Matrix (W' × Y') (W × Y) ℝ} (h : Weighted μ F) (hm : Op M 1) :
    Weighted μ (M*F) := by
  intro x
  refine (sum_le_sum fun j _ => ?_).trans (h x)
  rw [col_mul,vnorm_sq,vnorm_sq]
  exact hm.small _

lemma Weighted.unsupported (h : Weighted μ F) {x : X} (hx : μ x = 0) (j : H) :
    F.col (j,x) = 0 := by
  apply vnorm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  exact (single_le_sum (f := fun i : H => vnorm (F.col (i,x))^2)
    (fun i _ => sq_nonneg _) (mem_univ j)).trans ((h x).trans_eq hx)

variable [DecidableEq W]

lemma Window.series (h : Window J t) (g : PencilParams I W d k t D R L)
    (hop : Operator s L) (hc : Scalar μ k 1 u.v) (hs : Spread μ u.v b)
    (hb : 0 ≤ b) (hd : d*b ≤ 2) (hf : Weighted μ F) :
    ∑ x, ∑ j, vnorm (((√d • ScaleModel.slice J (u.v x)) ⊗ₖ (1:Mat Y)) *ᵥ F.col (j,x))^2 ≤
      (2*multiplier s D 1)^2 + d * exp (-(k^(1/2:ℝ))) := by
  have hh := h.pencil g hop hc hs hb hd
  let z := 2*multiplier s D 1
  let M := fun x => √d • ScaleModel.slice J (u.v x)
  let bad := fun x => ¬ Op (M x) z
  calc
    _ ≤ ∑ x, (z^2 * μ x + d * (if bad x then μ x else 0)) := by
      refine sum_le_sum fun x _ => ?_
      rcases (μ.nn x).eq_or_lt with hx|hx
      · simp [hf.unsupported hx.symm,hx.symm]
      by_cases ht : bad x
      · rw [ite_eq_left ht]
        have hu : Op (M x) (√d) := by
          have he := (h.op.slice (u.v x)).scale (sqrt_nonneg d)
          rw [norm_unit u x hx,one_mul,mul_one] at he
          exact he
        have he := hf.apply x hu
        rw [sq_sqrt g.positive] at he
        exact he.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hx.le))
      · rw [ite_eq_right ht,mul_zero,add_zero]
        exact hf.apply x (not_not.mp ht)
    _ = z^2 + d * μ.prob bad := by
      rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,μ.total,mul_one]
      simp only [Law.prob]
      congr 2
      exact sum_congr rfl fun i _ => by by_cases hi : bad i <;> simp [hi]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hh g.positive)

theorem Window.energy [DecidableEq I] (h : Window J t)
    (g : PencilParams I W d k t D R L)
    (hop : Operator s L) (hc : Scalar μ k 1 u.v) (hs : Spread μ u.v b)
    (hb : 0 ≤ b) (hd : d*b ≤ 2) (hf : Weighted μ F)
    (ha : Upper a C) (hp : 0 < d) (hB : Op B 1)
    (he : A * ((1:Mat I) ⊗ₖ C) = d • (F*(marked u.v B)ᵀ)) :
    μ.E (fun x => vnorm (project J (view d A) *ᵥ a.v x)^2) ≤
      (2*multiplier s D 1)^2 + d * exp (-(k^(1/2:ℝ))) :=
  (marked_image J u.v ha hp hB he).trans (h.series g hop hc hs hb hd hf)

end LogRank.TangentArity.Cut
