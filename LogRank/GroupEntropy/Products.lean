module

public import LogRank.GroupEntropy.Kernels
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite commutative probability convolution

A product of two labels can be a probability distribution on labels.
The product of their point masses, as a whole probability law, is
deterministic. We keep this distinction throughout the information bound.
-/

@[expose] public section
noncomputable section

namespace LogRank

open Finset
open scoped Classical

namespace Entropy.Law

variable {A : Type} [Fintype A] (p : Law A)

/-- A tuple of independent draws. -/
def samples (I : Type) [Fintype I] [DecidableEq I] : Law (I → A) where
  mass := iid p
  nn x := prod_nonneg fun i _ => p.nn (x i)
  total := by
    unfold iid
    rw [← Fintype.prod_sum (fun (_ : I) (a : A) => p a)]
    simp [p.total]

theorem samples_apply {I : Type} [Fintype I] [DecidableEq I] (x : I → A) :
    p.samples I x = ∏ i, p (x i) := rfl

theorem E_samples_succ (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    (p.samples (Fin (n+1))).E f =
      p.E (fun x => (p.samples (Fin n)).E (fun y => f (Fin.cons x y))) := by
  rw [E,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A))
    (fun y => p.samples _ y * f y),Fintype.sum_prod_type]
  simp only [E,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change p.samples _ (Fin.cons x y) * _ = _
  rw [samples_apply,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,samples_apply,mul_assoc]
  rfl

theorem samples_cons_pos (n : ℕ) {x : A} {y : Fin n → A} (hx : 0 < p x)
    (hy : 0 < p.samples _ y) : 0 < p.samples (Fin (n+1)) (Fin.cons x y) := by
  rw [samples_apply,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  exact mul_pos hx hy

end Entropy.Law

namespace GroupEntropy

open Entropy Entropy.Law

/-- Only the associative, commutative probability convolution and its unit
are used. We do not require a hypergroup involution or cancellation. -/
class Fusion (A : Type) [Fintype A] where
  unit : A
  kernel : A → A → Law A
  left_unit : ∀ x, kernel unit x = atom x
  symmetric : ∀ x y, kernel x y = kernel y x
  associative : ∀ x y z, (kernel x y).bind (fun a => kernel a z) =
    (kernel y z).bind (fun a => kernel x a)

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [Fusion A]

def join (p q : Law A) : Law A :=
  p.bind fun x => q.bind (Fusion.kernel x)

theorem join_unit (p : Law A) : join (atom Fusion.unit) p = p := by
  apply ext_E
  intro f
  simp only [join,E_bind,atom_E,Fusion.left_unit]

theorem join_comm (p q : Law A) : join p q = join q p := by
  apply ext_E
  intro f
  simp only [join,E_bind]
  rw [E_comm]
  exact q.E_congr fun y _ => p.E_congr fun x _ => by rw [Fusion.symmetric]

theorem join_assoc (p q r : Law A) :
    join (join p q) r = join p (join q r) := by
  apply ext_E
  intro f
  simp only [join,E_bind]
  refine p.E_congr fun x _ => q.E_congr fun y _ => ?_
  rw [E_comm]
  refine r.E_congr fun z _ => ?_
  simpa only [E_bind] using congrArg (fun v : Law A => v.E f) (Fusion.associative x y z)

/-- The finite probability convolution induces an ordinary commutative
monoid on laws. This instance is local to the GroupEntropy namespace. -/
scoped instance : CommMonoid (Law A) where
  one := atom Fusion.unit
  mul := join
  one_mul := join_unit
  mul_one p := (join_comm _ _).trans (join_unit p)
  mul_assoc := join_assoc
  mul_comm := join_comm

theorem one_eq_atom : (1 : Law A) = atom Fusion.unit := rfl

theorem E_mul (p q : Law A) (f : A → ℝ) :
    (p*q).E f = p.E (fun x => q.E (fun y => (Fusion.kernel x y).E f)) := by
  change (join p q).E f = _
  simp only [join,E_bind]

theorem mul_apply (p q : Law A) (z : A) :
    (p*q) z = p.E (fun x => q.E (fun y => Fusion.kernel x y z)) := rfl

theorem atom_mul (x : A) (p : Law A) : atom x * p = p.bind (Fusion.kernel x) :=
  atom_bind x (fun z => p.bind (Fusion.kernel z))

theorem atom_mul_atom (x y : A) : atom x * atom y = Fusion.kernel x y := by
  rw [atom_mul,atom_bind]

theorem mul_bind (p q : Law A) : p*q = p.bind (fun x => atom x * q) := by
  simp only [atom_mul]
  rfl

theorem bind_mul (p : Law B) (K : B → Law A) (q : Law A) :
    (p.bind K)*q = p.bind (fun x => K x * q) := by
  apply ext_E
  intro f
  simp only [E_mul,E_bind]

theorem ac_mul_right {p q : Law A} (h : p.AC q) (r : Law A) :
    (p*r).AC (q*r) := by
  rw [mul_bind p,mul_bind q]
  exact h.bind _

theorem ac_mul {p q u v : Law A} (h : p.AC q) (h' : u.AC v) :
    (p*u).AC (q*v) := by
  refine (ac_mul_right h u).trans ?_
  rw [mul_comm q,mul_comm q]
  exact ac_mul_right h' q

theorem KL_mul_le {p q : Law A} (h : p.AC q) (r : Law A) :
    (p*r).KL (q*r) ≤ p.KL q := by
  rw [mul_bind p,mul_bind q]
  exact KL_bind_le h _

omit [Fusion A] in
theorem ac_atom {p : Law A} {x : A} (hx : 0 < p x) : (atom x).AC p := by
  intro y hy
  by_cases h : y = x
  · exact h.symm ▸ hx
  simp [atom,h] at hy

theorem mul_atom_pos {p q : Law A} {x y : A} (hx : 0 < p x)
    (hy : 0 < q y) (z : A) (hz : 0 < Fusion.kernel x y z) : 0 < (p*q) z := by
  refine ac_mul (ac_atom hx) (ac_atom hy) z ?_
  rw [atom_mul_atom]
  exact hz

theorem mul_pos_iff (p q : Law A) (z : A) :
    0 < (p*q) z ↔ ∃ x y, 0 < p x ∧ 0 < q y ∧ 0 < Fusion.kernel x y z := by
  constructor
  · rw [mul_apply]
    intro h
    obtain ⟨x,hx,hx'⟩ := p.exists_of_E_pos h
    obtain ⟨y,hy,hz⟩ := q.exists_of_E_pos hx'
    exact ⟨x,y,hx,hy,hz⟩
  rintro ⟨x,y,hx,hy,hz⟩
  exact mul_atom_pos hx hy z hz

/-- A deterministic convolution product retaining the full distribution. -/
def product (x : I → A) : Law A := ∏ i, atom (x i)

theorem product_cons {n : ℕ} (x : A) (y : Fin n → A) :
    product (I := Fin (n+1)) (Fin.cons x y) = atom x * product y := by
  rw [product,Fin.prod_univ_succ]
  simp [product]

theorem samples_product (p : Law A) (n : ℕ) :
    (p.samples (Fin n)).bind product = p^n := by
  induction n with
  | zero =>
    apply ext_E
    intro f
    simp only [E_bind,pow_zero]
    have h (x : Fin 0 → A) : product x = 1 := by simp [product]
    simp only [h,E_const]
  | succ n ih =>
    apply ext_E
    intro f
    rw [E_bind,E_samples_succ,pow_succ',← ih,mul_bind,E_bind]
    refine p.E_congr fun x _ => ?_
    rw [mul_comm (atom x),bind_mul,E_bind]
    exact E_congr _ fun y _ => by rw [product_cons,mul_comm]

theorem samples_product_ac (p : Law A) {n : ℕ} (v : Law A) {y : Fin n → A}
    (hy : 0 < p.samples _ y) : (product y * v).AC (p^n * v) := by
  apply ac_mul_right
  rw [← samples_product]
  exact ac_bind _ _ hy

theorem bind_product_mul (p : Law A) (n : ℕ) (v : Law A) :
    (p.samples (Fin n)).bind (fun y => product y * v) = p^n * v := by
  rw [← bind_mul,samples_product]

theorem iid_product (p : Law A) [DecidableEq I] {n : ℕ} (hI : Fintype.card I = n)
    (f : Law A → ℝ) :
    (p.samples I).E (fun x => f (product x)) =
    (p.samples (Fin n)).E (fun y => f (product y)) := by
  let e := Fintype.equivFinOfCardEq hI
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl A)) _ _ fun x => ?_
  simp only [samples_apply,product,Equiv.arrowCongr_apply,Equiv.refl_apply,Function.comp_apply]
  rw [Equiv.prod_comp e.symm (fun i => p (x i)),
      Equiv.prod_comp e.symm (fun i => atom (x i))]

theorem iid_joint (p : Law A) [DecidableEq I] {n : ℕ} (hI : Fintype.card I = n)
    (i : I) (f : A → Law A → ℝ) :
    (p.samples I).E (fun x => f (x i) (product x)) =
    p.E (fun a => (p.samples (Fin (n-1))).E fun y => f a (atom a * product y)) := by
  let J := {j // j ≠ i}
  have hJ : Fintype.card J = n-1 := by
    dsimp [J]
    rw [Fintype.card_subtype_compl (fun j => j = i),Fintype.card_subtype_eq,hI]
  calc
    _ = p.E (fun a => (p.samples J).E fun y => f a (atom a * product y)) := by
      calc
        _ = ∑ z : A × (J → A), p z.1 *
            (p.samples J z.2 * f z.1 (atom z.1 * product z.2)) := by
          refine Fintype.sum_equiv (Equiv.funSplitAt i A) _ _ fun x => ?_
          dsimp only
          rw [samples_apply,Fintype.prod_eq_mul_prod_subtype_ne _ i,
              product,Fintype.prod_eq_mul_prod_subtype_ne _ i,mul_assoc]
          rfl
        _ = _ := by rw [Fintype.sum_prod_type]; simp only [E,mul_sum]
    _ = _ := p.E_congr fun a _ => iid_product p hJ (fun y => f a (atom a * y))

end GroupEntropy
end LogRank
