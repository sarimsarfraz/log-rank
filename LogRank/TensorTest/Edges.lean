module

public import LogRank.TensorTest.Family

/-!
All edge probes share the same global sample of vertex tests. Restricting
to any edge gives exactly the product probe on its vertices in law.
Disjoint edges factor pointwise for each sample.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

open Parent

variable {I : Type} [Fintype I] [DecidableEq I] {J : I → Type}
  (P : ∀ i, Probe (J i)) {δ ε : ℝ}

/-- A probe on the tensor coordinates of an edge, with the original
sample space of all vertex tests. -/
def edge (S : Finset I) : Probe (∀ i : S, J i) where
  Ω := (family P).Ω
  p := (family P).p
  law := (family P).law
  g ω j := ∏ i : S, (P i).g (ω i) (j i)

lemma marginal_avg (S : Finset I) (F : ((i : S) → (P i).Ω) → ℝ) :
    avg (family P).p (fun ω => F (fun i => ω i)) =
      avg (family (fun i : S => P i)).p F := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun i => (P i).Ω)
  let Q := family (fun i : S => P i)
  let R := family (fun i : {i // i ∉ S} => P i)
  have hw (ω : ∀ i, (P i).Ω) : Q.p (e ω).1 * R.p (e ω).2 = (family P).p ω := by
    simp only [Q, R, family, e, Equiv.piEquivPiSubtypeProd_apply]
    convert! Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S) (fun i => (P i).p (ω i)) using 3
    ext; simp
  calc
    _ = avg (fun z : Q.Ω × R.Ω => Q.p z.1 * R.p z.2) (fun z => F z.1) :=
      avg_equiv e _ (fun z => F z.1) hw
    _ = _ := by
      rw [avg_pair Q.p R.p (fun ω _ => F ω)]
      simp only [avg_const R.law, Q]

variable [∀ i, Fintype (J i)]

lemma edge_good (S : Finset I) (h : Good (family (fun i : S => P i)) δ ε) :
    Good (edge P S) δ ε := by
  constructor
  · intro V _ _ v
    refine le_trans (le_of_eq ?_) (h.bounded V v)
    exact marginal_avg P S (fun x => ‖contract ((family (fun i : S => P i)).g x) v‖ ^ 2)
  intro V _ _ v hv
  refine le_trans (le_of_eq ?_) (h.small V v hv)
  exact marginal_avg P S (fun x =>
    mark (‖contract ((family (fun i : S => P i)).g x) v‖ ^ 2 ≤ δ * energy v))

variable {S T : Finset I}

omit [∀ i, Fintype (J i)] in
lemma edge_mul (hd : Disjoint S T) (ω : (family P).Ω)
    (j : ∀ i : S, J i) (k : ∀ i : T, J i) :
    (edge P (S ∪ T)).g ω (Equiv.piFinsetUnion J hd (j, k)) =
      (edge P S).g ω j * (edge P T).g ω k := by
  simp only [edge]
  rw [← (Equiv.Finset.union S T hd).prod_comp, Fintype.prod_sum_type]
  congr 1
  · apply prod_congr rfl
    intro i _
    rw [Equiv.Finset.union_inl, Equiv.piFinsetUnion_left J hd i.2]
  · apply prod_congr rfl
    intro i _
    rw [Equiv.Finset.union_inr, Equiv.piFinsetUnion_right J hd i.2]

/-- A tensor whose coefficients factor over a disjoint union gives the
product of the two scalar tests with no loss and no exceptional event. -/
lemma edge_contract (hd : Disjoint S T) (ω : (family P).Ω)
    (a : (∀ i : S, J i) → ℂ) (b : (∀ i : T, J i) → ℂ)
    (c : (∀ i : (S ∪ T : Finset I), J i) → ℂ)
    (hc : ∀ j k, c (Equiv.piFinsetUnion J hd (j, k)) = a j * b k) :
    contract ((edge P (S ∪ T)).g ω) c =
      contract ((edge P S).g ω) a * contract ((edge P T).g ω) b := by
  unfold contract
  rw [← (Equiv.piFinsetUnion J hd).sum_comp, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [edge_mul P hd, hc, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_mul, mul_mul_mul_comm]

end LogRank.TensorTest
