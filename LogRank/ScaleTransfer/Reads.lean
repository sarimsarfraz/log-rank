module

public import LogRank.ScaleTransfer.Dual

/-!
# Reading tensor coordinates

A readout represents a scalar multiplier on a family of data while
leaving a second family of coordinates available for arbitrary tests.
Its norm estimate is stable under adjoining extra tensor factors.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {X Y U V W G H : Type}
  [Fintype U] [Fintype V] [Fintype W] [Fintype G] [Fintype H]

def Reads (A : X → U → ℂ) (B : X → V → ℂ) (f : X → ℂ) (r : ℝ) : Prop :=
  ∀ z : V → ℂ, ∃ y : U → ℂ, cnorm y ≤ r * cnorm z ∧
    ∀ x, A x ⬝ᵥ y = f x * (B x ⬝ᵥ z)

namespace Reads

variable {A : X → U → ℂ} {B : X → V → ℂ} {C : X → W → ℂ}
  {D : X → G → ℂ} {E : X → H → ℂ} {f g : X → ℂ} {r s : ℝ}

lemma refl (A : X → U → ℂ) : Reads A A 1 1 := by
  intro z
  exact ⟨z,by rw [one_mul],fun _ => by rw [Pi.one_apply,one_mul]⟩

lemma congr (h : Reads A B f r) (e : ∀ x, f x = g x) : Reads A B g r :=
  (funext e : f = g) ▸ h

lemma mono (h : Reads A B f r) (e : r ≤ s) : Reads A B f s := by
  intro z
  obtain ⟨y,hy,he⟩ := h z
  exact ⟨y,hy.trans (mul_le_mul_of_nonneg_right e (cnorm_nn _)),he⟩

lemma pre (h : Reads A B f r) (a : Y → X) :
    Reads (fun y => A (a y)) (fun y => B (a y)) (fun y => f (a y)) r := by
  intro z
  obtain ⟨y,hy,he⟩ := h z
  exact ⟨y,hy,fun i => he (a i)⟩

lemma comp (h : Reads A B f r) (hr : 0 ≤ r) (h' : Reads B C g s) :
    Reads A C (fun x => f x * g x) (r*s) := by
  intro z
  obtain ⟨u,hu,he⟩ := h' z
  obtain ⟨y,hy,hy'⟩ := h u
  refine ⟨y,hy.trans ((mul_le_mul_of_nonneg_left hu hr).trans_eq (mul_assoc _ _ _).symm),?_⟩
  intro x
  rw [hy',he,mul_assoc]

lemma comp_one (h : Reads A B f r) (hr : 0 ≤ r) (h' : Reads B C 1 1) :
    Reads A C f r := by
  simpa only [Pi.one_apply,mul_one] using h.comp hr h'

lemma one_comp (h : Reads A B 1 1) (h' : Reads B C g s) :
    Reads A C g s := by
  simpa only [Pi.one_apply,one_mul] using h.comp zero_le_one h'

lemma scale (h : Reads A B f r) (a : ℂ) :
    Reads A B (fun x => a * f x) (‖a‖*r) := by
  intro z
  obtain ⟨y,hy,he⟩ := h z
  refine ⟨a • y,?_,?_⟩
  · rw [cnorm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  intro x
  rw [dotProduct_smul,smul_eq_mul,he,mul_assoc]

lemma add (h : Reads A B f r) (h' : Reads A B g s) :
    Reads A B (fun x => f x + g x) (r+s) := by
  intro z
  obtain ⟨u,hu,hu'⟩ := h z
  obtain ⟨v,hv,hv'⟩ := h' z
  refine ⟨u+v,(cnorm_add _ _).trans ((add_le_add hu hv).trans_eq (add_mul _ _ _).symm),?_⟩
  intro x
  rw [dotProduct_add,hu',hv',add_mul]

lemma sum (t : Finset Y) {f : Y → X → ℂ} {r : Y → ℝ}
    (h : ∀ i ∈ t, Reads A B (f i) (r i)) :
    Reads A B (fun x => ∑ i ∈ t, f i x) (∑ i ∈ t, r i) := by
  induction t using Finset.induction_on with
  | empty =>
    intro z
    exact ⟨0,by simp [cnorm_zero],fun x => by simp⟩
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma bound [Fintype X] (h : Reads A B f r) (hr : 0 ≤ r) (c : X → ℂ) :
    cnorm (mix (fun x => c x * f x) B) ≤ r * cnorm (mix c A) := by
  refine cnorm_dual_bound fun z hz => ?_
  obtain ⟨y,hy,he⟩ := h z
  have eq : mix (fun x => c x * f x) B ⬝ᵥ z = mix c A ⬝ᵥ y := by
    simp only [mix_dot,he,mul_assoc]
  rw [eq,mul_comm]
  exact (cs _ _).trans (mul_le_mul_of_nonneg_left
    (hy.trans (mul_le_of_le_one_right hr hz)) (cnorm_nn _))

lemma right (h : Reads A B f r) (hr : 0 ≤ r) (D : X → G → ℂ) :
    Reads (fun x => pair (A x) (D x)) (fun x => pair (B x) (D x)) f r := by
  intro z
  choose u hu he using fun j => h (fun i => z (i,j))
  refine ⟨fun p => u p.2 p.1,?_,?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg hr (cnorm_nn _))
    rw [mul_pow,cnorm_cols,cnorm_cols,Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (cnorm_nn _) (hu j) _
  intro x
  simp only [pair,dotProduct,Fintype.sum_prod_type]
  rw [sum_comm]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_right_comm _ (D x j),← sum_mul]
  exact (congrArg (· * D x j) (he j x)).trans (mul_assoc _ _ _)

lemma left (h : Reads A B f r) (hr : 0 ≤ r) (D : X → G → ℂ) :
    Reads (fun x => pair (D x) (A x)) (fun x => pair (D x) (B x)) f r := by
  intro z
  choose u hu he using fun i => h (row z i)
  refine ⟨fun p => u p.1 p.2,?_,?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg hr (cnorm_nn _))
    rw [mul_pow,cnorm_rows,cnorm_rows,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (cnorm_nn _) (hu i) _
  intro x
  rw [pair_act,pair_act]
  rw [dotProduct,dotProduct,mul_sum]
  exact sum_congr rfl fun i _ => by
    change D x i * (A x ⬝ᵥ u i) = f x * (D x i * (B x ⬝ᵥ row z i))
    rw [he,mul_left_comm]

lemma tensor (h : Reads A B f r) (hr : 0 ≤ r) (h' : Reads D E g s) (hs : 0 ≤ s) :
    Reads (fun x => pair (A x) (D x)) (fun x => pair (B x) (E x))
      (fun x => f x * g x) (r*s) :=
  (h.right hr D).comp hr (h'.left hs B)

end Reads
end LogRank.ScaleTransfer.Coord
