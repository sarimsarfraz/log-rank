module

public import LogRank.ScaleTransfer.Violation

/-!
# The gain from adding one signed list

Covariance control bounds the total error for a single functional,
even though the first inputs vary across the tuple. Uniform sampling
then gives positive mass of violations on the law of lifts.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {s t : ℕ} {p : Fin s → H → ℝ} {b u : Fin s → G → ℝ}
  {Z : H × G → ℝ} {F : Directions G t} {a : Fin s → I}
  {x : I → H → ℝ} {μ : Law I} {R α d η δ : ℝ}

lemma response_sub (x : H → ℝ) (y z : G → ℝ) (Z : H × G → ℝ) :
    response x (y-z) Z = response x y Z - response x z Z := by
  simp only [response,slice_dot,sub_dotProduct]

lemma response_rows {x : H → ℝ} (hx : vnorm x ≤ 1) (y : G → ℝ) (Z : H × G → ℝ) :
    response x y Z ^ 2 ≤ ∑ i, (y ⬝ᵥ (fun j => Z (i,j)))^2 := by
  let v := fun i => y ⬝ᵥ (fun j => Z (i,j))
  have he : response x y Z = x ⬝ᵥ v := by
    simp only [response,prodVec,dotProduct,Fintype.sum_prod_type,v,mul_sum,mul_assoc]
  rw [he]
  have h := (dot_bound x v).trans (mul_le_of_le_one_left (vnorm_nn _) hx)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ((vnorm_sq v).trans (dot_sq v))

lemma LowError.responses (h : LowError b u η) (hp : ∀ l, vnorm (p l) ≤ 1)
    (Z : H × G → ℝ) :
    ∑ l, response (p l) (b l - u l) Z ^ 2 ≤ (s:ℝ)*(2*η)*vnorm Z^2 := by
  refine (sum_le_sum (s := univ) (fun l _ => response_rows (hp l) (b l - u l) Z)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun i _ => h.full (fun j => Z (i,j)))).trans_eq ?_
  simp only [← mul_sum,vnorm_sq,dotProduct,Fintype.sum_prod_type]

def rejects (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (α : ℝ) (Y : Gauge G) (F : Directions G t) (x : H → ℝ) : Prop :=
  ∃ b, ¬Pass N C (2*α) x (direction Y F b)

lemma score_average (h : Dominated N C Z) (hz : vnorm Z ≤ R)
    (hx : ∀ i, vnorm (x i) ≤ 1)
    (hh : μ.prob (fun i => rejects N C α Y F (x i))*R^2 ≤ α^2) :
    μ.E (fun i => score Y F Z (x i)) ≤ 5*α^2 := by
  let P := fun i => rejects N C α Y F (x i)
  calc
    _ ≤ μ.E (fun i => 4*α^2 + R^2 * (if P i then 1 else 0)) := by
      refine μ.E_mono fun i _ => ?_
      split
      · rw [mul_one]
        exact ((le_abs_self _).trans (score_bound Y F (hx i) hz)).trans
          (le_add_of_nonneg_left (by positivity))
      next hi =>
        rw [mul_zero,add_zero]
        refine score_le fun l => ?_
        have hp := h (x i) (direction Y F l) (2*α) (by_contra fun he => hi ⟨l,he⟩)
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hp 2).trans_eq (by ring)
    _ ≤ _ := by
      rw [Law.E_add,Law.E_const,Law.E_mul_left,← Law.prob_E]
      unfold P
      linarith only [hh]

lemma response_total (hp : ∀ l, vnorm (p l) ≤ 1)
    {c : Fin s → Signs t} (he : LowError b (used Y F c) η)
    (hh : ∑ l, score Y F Z (p l) ≤ (s:ℝ)*(9*α^2))
    (hz : 2*η*vnorm Z^2 ≤ α^2) :
    (∑ l, response (p l) (b l) Z)^2 ≤ (s:ℝ)^2*(20*α^2) := by
  have ht : ∑ l, response (p l) (b l) Z ^ 2 ≤ ∑ l,
      (2*score Y F Z (p l) + 2*response (p l) (b l-used Y F c l) Z ^ 2) := by
    refine sum_le_sum fun l _ => ?_
    rw [response_sub]
    have h' : response (p l) (used Y F c l) Z ^ 2 ≤ score Y F Z (p l) :=
      le_score Y F Z (p l) (c l)
    nlinarith only [h',sq_nonneg (response (p l) (b l) Z - 2*response (p l) (used Y F c l) Z)]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hu : ∑ l, response (p l) (b l) Z ^ 2 ≤ (s:ℝ)*(20*α^2) := by
    linarith only [ht,hh,he.responses hp Z,
      mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) s)]
  refine (vnorm_sum_sq _).trans ?_
  rw [sq (s:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem update_mass (hR : 0 < R) (hC : Bound C R)
    (hx : ∀ i, vnorm (x i) ≤ 1) (hs : 0 < (s:ℝ))
    (hd : 0 < d) (hα : d ≤ α) (hη : 0 ≤ η)
    (hr : 2*η*R^2 ≤ d^2) (hδ : δ ≤ d^2)
    {c : Fin s → Signs t} (hel : LowError b (used Y F c) η)
    (hu : UniformSample μ x Y t R δ a)
    (hv : Violates N C α (fun l => x (a l)) b) :
    d^2/R^2 < μ.prob (fun i => rejects N C α Y F (x i)) := by
  obtain ⟨Z,hz,hh,hhi⟩ := hv.functional hR.le hC
  have hA := pow_le_pow_left₀ hd.le hα 2
  by_contra! h
  have hb := (le_div_iff₀ (by positivity : 0 < R^2)).mp h
  have hl := score_average hh hz hx (hb.trans hA)
  have ht : ∑ l, score Y F Z (x (a l)) ≤ (s:ℝ)*(9*α^2) := by
    rw [mul_comm,← div_le_iff₀ hs]
    linarith only [hu F Z hz,hl,hδ,hA]
  have hz' : 2*η*vnorm Z^2 ≤ α^2 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (vnorm_nn _) hz 2) (by positivity : 0 ≤ 2*η)).trans (hr.trans hA)
  have hi := response_total (fun l => hx (a l)) hel ht hz'
  have hα' := hd.trans_le hα
  have he := pow_lt_pow_left₀ hhi (by positivity) (by decide : 2 ≠ 0)
  rw [sq_abs] at he
  linarith only [he,hi,mul_nonneg (sq_nonneg (s:ℝ)) (sq_nonneg α)]

end LogRank.ScaleTransfer.Coord
