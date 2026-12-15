module
public import LogRank.TangentArity.Repeat

/-! Partial tensors, their squared norms, and the expansion around a vector. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]

def trim (S : Finset A) (a : A → I) (i : S) := a i

def part (f : (A → I) → ℂ) (S : Finset A) (z : A → I → ℂ) (b : S → I) :=
  ∑ a, if b = trim S a then f a * ∏ i ∈ Sᶜ, z i (a i) else 0

def jet (f : (A → I) → ℂ) (S : Finset A) (x : I → ℂ) :=
  part f S (fun _ => x)

lemma part_test (f : (A → I) → ℂ) (S : Finset A) (z : A → I → ℂ) (g : (S → I) → ℂ) :
    part f S z ⬝ᵥ g = ∑ a, f a * (∏ i ∈ Sᶜ, z i (a i)) * g (trim S a) := by
  simp only [part,dotProduct,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma part_poly (f : (A → I) → ℂ) (S : Finset A) (z : A → I → ℂ) (y : I → ℂ) :
    poly (part f S z) y = ∑ a, f a * (∏ i ∈ Sᶜ, z i (a i)) * ∏ i ∈ S, y (a i) := by
  rw [show poly (part f S z) y = (part f S z ⬝ᵥ word y) from rfl,part_test]
  exact sum_congr rfl fun a _ => congrArg _ (prod_coe_sort S (fun i => y (a i)))

omit [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I] in
lemma trim_eq (S : Finset A) (a b : A → I) :
    trim S a = trim S b ↔ ∀ i ∈ S, a i = b i :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

def kernel (S : Finset A) (a b : A → I) (z : A → I → ℂ) :=
  (∏ i ∈ S, if a i = b i then (1:ℂ) else 0) *
    ∏ i ∈ Sᶜ, z i (a i) * star (z i (b i))

lemma part_sq (f : (A → I) → ℂ) (S : Finset A) (z : A → I → ℂ) :
    ((cnorm (part f S z)^2:ℝ):ℂ) = ∑ a, ∑ b, f a * star (f b) * kernel S a b z := by
  rw [← cnorm_mul,part_test]
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.star_apply,part,star_sum,mul_sum,kernel,prod_boole,← trim_eq]
  refine sum_congr rfl fun b _ => ?_
  split
  · rw [star_mul',star_prod,prod_mul_distrib]
    ring
  · simp

lemma jet_poly (f : (A → I) → ℂ) (S : Finset A) (x y : I → ℂ) :
    poly (jet f S x) y = ∑ a, f a * (∏ i ∈ Sᶜ, x (a i)) * ∏ i ∈ S, y (a i) :=
  part_poly f S (fun _ => x) y

lemma jet_empty (f : (A → I) → ℂ) (x y : I → ℂ) :
    poly (jet f ∅ x) y = poly f x := by
  rw [jet_poly]
  simp [poly,word]

lemma poly_add (f : (A → I) → ℂ) (x y : I → ℂ) :
    poly f (x+y) = ∑ S : Finset A, poly (jet f S x) y := by
  simp only [jet_poly]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [word]
  simp only [Pi.add_apply,add_comm (x _)]
  rw [prod_add,mul_sum]
  simp_rw [sdiff_eq_inter_compl,univ_inter]
  rw [powerset_univ]
  exact sum_congr rfl fun _ _ => by ring

end LogRank.TangentArity.Transport

