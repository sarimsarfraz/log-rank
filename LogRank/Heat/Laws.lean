module
public import LogRank.Heat.Basic
public import LogRank.GroupEntropy.Products

/-!
# Finite images and products of probability laws

The coordinate spaces in a product may differ. The averaging identity
for a fresh coordinate applies to an arbitrary function of all coordinates.
-/

@[expose] public section
noncomputable section
namespace LogRank.Entropy.Law
open Finset Real
open scoped Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (μ : Law A)

def push (f : A → B) : Law B := μ.bind fun x => atom (f x)

theorem push_apply (f : A → B) (b : B) :
    μ.push f b = μ.E (fun x => if f x = b then 1 else 0) := by
  simp only [push,bind_apply,atom,eq_comm]

theorem E_push (f : A → B) (g : B → ℝ) :
    (μ.push f).E g = μ.E (fun x => g (f x)) := by simp [push,E_bind]

theorem push_comp (f : A → B) (g : B → C) :
    (μ.push f).push g = μ.push (g ∘ f) := by
  apply ext_E
  intro h
  rw [E_push,E_push,E_push]
  rfl

theorem push_pos_iff (f : A → B) (b : B) :
    0 < μ.push f b ↔ ∃ x, 0 < μ x ∧ f x = b := by
  have hz (x) : (0 : ℝ) < (if b = f x then 1 else 0) ↔ f x = b := by
    by_cases h : b = f x <;> simp [h,eq_comm]
  simp only [push,bind_pos_iff,atom,hz]

theorem le_push (f : A → B) (x : A) : μ x ≤ μ.push f (f x) := by
  rw [push_apply]
  calc
    _ = μ x * (if f x = f x then 1 else 0) := by simp
    _ ≤ _ := single_le_sum (f := fun y => μ y * (if f y = f x then 1 else 0))
      (fun y _ => mul_nonneg (μ.nn _) (by split <;> simp)) (mem_univ _)

theorem AC.push {μ ν : Law A} (h : μ.AC ν) (f : A → B) :
    (μ.push f).AC (ν.push f) := h.bind _

theorem KL_push_le {μ ν : Law A} (h : μ.AC ν) (f : A → B) :
    (μ.push f).KL (ν.push f) ≤ μ.KL ν := KL_bind_le h _

theorem push_dom {μ ν : Law A} {c : ℝ} (hd : ∀ x, μ x ≤ c * ν x) (f : A → B)
    (b : B) : μ.push f b ≤ c * ν.push f b := by
  rw [push_apply,push_apply]
  exact μ.E_dom ν hd fun _ => by split <;> simp

theorem H_push_le (f : A → B) : (μ.push f).H ≤ μ.H := by
  rw [H,H,E_push,neg_le_neg_iff]
  exact μ.E_mono fun x hx => log_le_log hx (μ.le_push f x)

theorem KL_le_log {μ ν : Law A} {c : ℝ} (hc : 0 < c) (hd : ∀ x, μ x ≤ c * ν x) :
    μ.KL ν ≤ log c := by
  refine μ.E_le_of_forall_le fun x hx => ?_
  have hn := pos_of_mul_pos_right (hx.trans_le (hd x)) hc.le
  have hl := log_le_log hx (hd x)
  rw [log_mul hc.ne' hn.ne'] at hl
  linarith

section Product
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  (p : ∀ i, Law (X i))

def tensor : Law (∀ i, X i) where
  mass x := ∏ i, p i (x i)
  nn _ := prod_nonneg fun i _ => (p i).nn _
  total := by rw [← Fintype.prod_sum (fun i a => p i a)]; simp [Law.total]

theorem tensor_apply (x : ∀ i, X i) : tensor p x = ∏ i, p i (x i) := rfl

theorem tensor_const (μ : Law A) : tensor (fun _ : I => μ) = μ.samples I := rfl

theorem tensor_pos {x : ∀ i, X i} (hx : 0 < tensor p x) (i : I) : 0 < p i (x i) := by
  refine lt_of_le_of_ne ((p i).nn _) fun h => hx.ne' ?_
  exact prod_eq_zero (mem_univ i) h.symm

theorem tensor_pos_iff (x : ∀ i, X i) :
    0 < tensor p x ↔ ∀ i, 0 < p i (x i) :=
  ⟨fun h => tensor_pos p h,fun h => prod_pos (fun _ _ => h _)⟩

theorem E_tensor_split (i : I) (f : (∀ i, X i) → ℝ) :
    (tensor p).E f = (p i).E (fun a =>
      (tensor (fun j : {j // j ≠ i} => p j)).E fun y => f ((Equiv.piSplitAt i X).symm (a,y))) := by
  rw [E,← Equiv.sum_comp (Equiv.piSplitAt i X).symm _,Fintype.sum_prod_type]
  simp only [E,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  rw [tensor_apply,Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [Equiv.piSplitAt_symm_apply,tensor_apply,mul_assoc]
  congr 2
  exact prod_congr rfl fun j _ => by simp only [dite_eq_right j.property]

theorem E_tensor_update (i : I) (f : (∀ i, X i) → ℝ) :
    (tensor p).E f =
      (tensor p).E (fun x => (p i).E fun a => f (Function.update x i a)) := by
  rw [E_tensor_split p i f,E_tensor_split p i (fun x => (p i).E _)]
  let v := tensor (fun j : {j // j ≠ i} => p j)
  have he (x a : X i) (y : ∀ j : {j // j ≠ i}, X j) :
      Function.update ((Equiv.piSplitAt i X).symm (x,y)) i a =
        (Equiv.piSplitAt i X).symm (a,y) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [Equiv.piSplitAt_symm_apply]
    rw [Function.update_of_ne hj]
    simp [Equiv.piSplitAt_symm_apply,hj]
  simp only [he,E_const]
  exact (p i).E_comm v _

theorem E_tensor_coord (i : I) (f : X i → ℝ) :
    (tensor p).E (fun x => f (x i)) = (p i).E f := by
  rw [E_tensor_update p i]
  simp

theorem push_tensor_coord (i : I) :
    (tensor p).push (fun x => x i) = p i := by
  apply ext_E
  intro f
  rw [E_push,E_tensor_coord]

theorem H_tensor : (tensor p).H = ∑ i, (p i).H := by
  have hh : (tensor p).E (fun x => log (tensor p x)) =
      (tensor p).E (fun x => ∑ i, log (p i (x i))) :=
    (tensor p).E_congr fun x hx => log_prod fun i _ => (tensor_pos p hx i).ne'
  rw [H,hh,E_sum]
  simp only [H,sum_neg_distrib]
  exact congrArg Neg.neg (sum_congr rfl fun i _ => E_tensor_coord p i (fun x => log (p i x)))

theorem KL_tensor (q : ∀ i, Law (X i)) (h : ∀ i, (p i).AC (q i)) :
    (tensor p).KL (tensor q) = ∑ i, (p i).KL (q i) := by
  have he : (tensor p).KL (tensor q) =
      (tensor p).E (fun x => ∑ i, (log (p i (x i)) - log (q i (x i)))) := by
    refine (tensor p).E_congr fun x hx => ?_
    rw [tensor_apply,tensor_apply,log_prod (fun i _ => (tensor_pos p hx i).ne'),
      log_prod (fun i _ => (h i _ (tensor_pos p hx i)).ne'),sum_sub_distrib]
  rw [he,E_sum]
  exact sum_congr rfl fun i _ =>
    E_tensor_coord p i (fun x => log (p i x) - log (q i x))

end Product

end LogRank.Entropy.Law
