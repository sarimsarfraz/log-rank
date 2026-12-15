module
public import LogRank.SongBridge.Singular
public import LogRank.SongZhang.RegularSpec
public import LogRank.SongZhang.RectangleSpec
public import LogRank.Fractional.Linear

/-!
# Prepared coordinates for any product law

After regularization some points can have zero mass. Extend each marginal
coordinate family to null points by repeating a positive-mass row. The
pointwise sign hypothesis then holds everywhere. On the original supports
the pairing reconstructs the given matrix exactly.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Bridge
open Entropy PowersEntropy Gram Fractional Finset Matrix Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]

def weights [DecidableEq X] (p : Law X) : Mat X := diagonal fun x => √(p x)

def regular (M : Matrix X Y ℝ) (p : Law X) (V : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u : X → ι → ℝ) (K : Matrix Y ι ℝ),
    (∀ x, 0 < p x → ∀ i, u x i = (M*K) x i) → White p u → Quadratic p u V

lemma chart (M : Matrix X Y ℝ) :
    ∃ (α : Type) (_ : Fintype α) (a : X → α → ℝ),
      Fintype.card α = M.rank ∧ (∀ x i, ∃ y, a x i = M x y) ∧
      ∀ (ι : Type) [Fintype ι] (K : Matrix Y ι ℝ) (i : ι), ∃ w : α → ℝ,
        ∀ x, (M*K) x i = a x ⬝ᵥ w := by
  obtain ⟨T,_,hc,ht⟩ := basis_exists Mᵀ univ univ
  rw [rankOn_transpose,rankOn_univ] at hc
  choose c h using fun y => ht y (mem_univ _)
  refine ⟨T,inferInstance,fun x t => M x t.val,(Fintype.card_coe T).trans hc,
    fun _ i => ⟨i.val,rfl⟩,?_⟩
  intro ι _ K i
  refine ⟨fun t => ∑ y, c y t.val * K y i,fun x => ?_⟩
  rw [Matrix.mul_apply,dotProduct]
  calc
    _ = ∑ y, ∑ t : T, M x t.val * (c y t.val * K y i) := by
      refine sum_congr rfl fun y _ => ?_
      have he : M x y = ∑ t ∈ T, c y t * M x t := h y x (mem_univ x)
      rw [he,sum_mul]
      refine Eq.trans ?_ (sum_coe_sort T (fun t => M x t * (c y t * K y i))).symm
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

def anchor (p : Law X) (x : X) := if 0 < p x then x else (p.exists_pos).choose

lemma anchor_eq (p : Law X) (x : X) (hx : 0 < p x) : anchor p x = x := by
  rw [anchor,ite_eq_left hx]

lemma anchor_pos (p : Law X) (x : X) : 0 < p (anchor p x) := by
  rw [anchor]
  split
  · assumption
  · exact (p.exists_pos).choose_spec

lemma weighted_mass [DecidableEq X] [DecidableEq Y] (p : Law X) (q : Law Y)
    (M : Matrix X Y ℝ) (hm : ∀ x y, (M x y)^2 = 1) :
    hs2 (weights p * M * weights q) = 1 := by
  simp only [hs2,weights,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_pow,
    sq_sqrt (p.nn _),sq_sqrt (q.nn _),hm,mul_one,← mul_sum,q.total,p.total]

omit [Fintype ι] in
lemma whiten (p : Law X) (u : X → ι → ℝ)
    (F : Matrix X ι ℝ) (h : ∀ x i, F x i = √(p x) * u x i) (ho : Fᵀ * F = 1) :
    White p u := by
  unfold White
  rw [← ho]
  ext i j
  simp only [second,Matrix.sum_apply,Matrix.smul_apply,projector,vecMulVec_apply,smul_eq_mul,
    Matrix.mul_apply,transpose_apply,h]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_mul_mul_comm (√(p x)) (u x i),mul_self_sqrt (p.nn x)]

lemma side_coordinates [DecidableEq X] {M : Matrix X Y ℝ} {p : Law X} {V : ℝ}
    (hr : regular M p V) {F : Matrix X ι ℝ} (ho : Fᵀ*F = 1) (K : Matrix Y ι ℝ)
    (h : F = weights p * (M*K)) :
    ∃ u : X → ι → ℝ, White p u ∧ Quadratic p u V ∧
      (∀ x i, F x i = √(p x) * u x i) ∧ (∀ x, u (anchor p x) = u x) := by
  let u (x : X) (i : ι) := (M*K) (anchor p x) i
  have he (x : X) (i : ι) : F x i = √(p x) * u x i := by
    rw [h,weights,Matrix.diagonal_mul]
    rcases (p.nn x).eq_or_lt with hx|hx
    · rw [← hx,sqrt_zero,zero_mul,zero_mul]
    · simp only [u,anchor_eq p x hx]
  have hw := whiten p u F he ho
  refine ⟨u,hw,hr u K ?_ hw,he,fun x => ?_⟩
  · intro x hx i
    simp only [u,anchor_eq p x hx]
  · exact funext fun i => by simp only [u,anchor_eq p _ (anchor_pos p x)]

lemma coordinates {M : Matrix X Y ℝ} {p : Law X} {q : Law Y} {V : ℝ}
    (hm : ∀ x y, (M x y)^2 = 1) (hp : regular M p V) (hq : regular Mᵀ q V) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (u : X → ι → ℝ) (v : Y → ι → ℝ) (σ : ι → ℝ),
      0 < Fintype.card ι ∧ Fintype.card ι ≤ M.rank ∧ (∀ i, 0 < σ i) ∧
      (∑ i, (σ i)^2) = 1 ∧ White p u ∧ White q v ∧ Quadratic p u V ∧ Quadratic q v V ∧
      ∀ x y, point σ u x ⬝ᵥ v y = M (anchor p x) (anchor q y) := by
  let A := weights p * M * weights q
  obtain ⟨ι,hι,hι',⟨e⟩⟩ := svd A
  have h₁ : e.U = weights p * (M * (weights q * (e.V * diagInv e.σ))) := by
    refine e.first.symm.trans ?_
    simp only [A,Matrix.mul_assoc]
  have h₂ : e.V = weights q * (Mᵀ * (weights p * (e.U * diagInv e.σ))) := by
    refine e.second.symm.trans ?_
    simp only [A,weights,transpose_mul,diagonal_transpose,Matrix.mul_assoc]
  obtain ⟨u,hwu,hqu,hu,hu'⟩ := side_coordinates hp e.left _ h₁
  obtain ⟨v,hwv,hqv,hv,hv'⟩ := side_coordinates hq e.right _ h₂
  have hs : ∑ i, (e.σ i)^2 = 1 := e.mass.trans (weighted_mass p q M hm)
  have hi : 0 < Fintype.card ι := by
    by_contra! hh
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hs
  have hr : A.rank ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine ⟨ι,hι,hι',u,v,e.σ,hi,e.size.trans hr,e.pos,hs,hwu,hwv,hqu,hqv,?_⟩
  have he (x y) (hx : 0 < p x) (hy : 0 < q y) :
      point e.σ u x ⬝ᵥ v y = M x y := by
    have ha := congrArg (fun N : Matrix X Y ℝ => N x y) e.split
    change (weights p * M * weights q) x y = _ at ha
    rw [weights,weights,Matrix.mul_diagonal,Matrix.diagonal_mul] at ha
    apply mul_left_cancel₀ (sqrt_pos.mpr hx).ne'
    apply mul_right_cancel₀ (sqrt_pos.mpr hy).ne'
    rw [ha,Matrix.mul_apply,dotProduct,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal,transpose_apply,hu,hv,point]
    ring
  intro x y
  have hr := he _ _ (anchor_pos p x) (anchor_pos q y)
  simpa only [dotProduct,point,hu',hv'] using hr

end LogRank.SongZhang.Bridge
