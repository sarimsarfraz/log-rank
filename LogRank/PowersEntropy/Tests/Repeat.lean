module
public import LogRank.PowersEntropy.DPI.Measurement
public import LogRank.PowersEntropy.Tensor.Products

/-! Repeated measurements on several copies of a single random vector. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I J ι X : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype ι] [DecidableEq ι] [Fintype X]

namespace Measurement
variable (M : Measurement J ι)

def repeated (I : Type) [Fintype I] [DecidableEq I] : Measurement (I → J) (I → ι) where
  F y := productMat (fun i => M.F (y i))
  symm y := by rw [productMat_transpose]; simp only [M.symm]
  idem y := by rw [productMat_mul]; simp only [M.idem]
  orth y z h := by
    rw [productMat_mul]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    ext a b
    change (∏ j, (M.F (y j) * M.F (z j)) (a j) (b j)) = 0
    exact prod_eq_zero (mem_univ i) (by rw [M.orth _ _ hi,Matrix.zero_apply])
  total := by
    rw [← productMat_one (I := I) (β := fun _ => ι)]
    ext a b
    simp only [Matrix.sum_apply,productMat,Matrix.of_apply]
    rw [← Fintype.prod_sum (fun i j => M.F j (a i) (b i))]
    exact prod_congr rfl fun i _ => by rw [← Matrix.sum_apply,M.total]

variable (e : Ensemble X ι)

lemma test_eq (j : J) : M.mass e.state j = e.μ.E (e.test (M.F j)) :=
  (e.mean_test _).symm

lemma test_total {x : X} (hx : 0 < e.μ x) : ∑ j, e.test (M.F j) x = 1 := by
  simp only [Ensemble.test,← quad_sum,M.total,quad_one,e.unit x hx]

def outcome (x : X) : Law J :=
  if h : 0 < e.μ x then
    ⟨fun j => e.test (M.F j) x,fun j => quad_nonneg (M.contractive j).1 _,M.test_total e h⟩
  else M.law e.state

lemma outcome_eq {x : X} (hx : 0 < e.μ x) (j : J) :
    M.outcome e x j = e.test (M.F j) x := by
  rw [outcome,dite_eq_left hx]

lemma law_eq : M.law e.state = e.μ.bind (M.outcome e) := by
  apply Law.ext
  intro j
  exact (M.test_eq e j).trans (e.μ.E_congr fun _ hx => (M.outcome_eq e hx j).symm)

lemma repeated_mass (z : I → J) :
    (M.repeated I).mass (e.copies I).state z =
      e.μ.E (fun x => ∏ i, e.test (M.F (z i)) x) := by
  rw [test_eq]
  exact e.μ.E_congr fun x _ => quad_product (fun i => M.F (z i)) (fun _ => e.s x)

lemma repeated_law :
    (M.repeated I).law (e.copies I).state =
      e.μ.bind (fun x => (M.outcome e x).samples I) := by
  apply Law.ext
  intro z
  refine (M.repeated_mass e z).trans (e.μ.E_congr ?_)
  intro x hx
  rw [Law.samples_apply]
  exact prod_congr rfl fun i _ => (M.outcome_eq e hx _).symm

lemma repeated_coord (i : I) :
    ((M.repeated I).law (e.copies I).state).push (fun z => z i) = M.law e.state := by
  apply Law.ext_E
  intro f
  rw [repeated_law,M.law_eq e,Law.E_push,Law.E_bind,Law.E_bind]
  exact e.μ.E_congr fun x _ => Law.E_tensor_coord (fun _ : I => M.outcome e x) i f

end Measurement
end LogRank.PowersEntropy
