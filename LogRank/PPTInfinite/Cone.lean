module
public import LogRank.PPTInfinite.Tower

/-! Unnormalized positive matrices with symmetric extensions of every finite length. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


lemma reduce_trace {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (e : J × K ≃ I)
    (P : Mat I) : (reduce e P).trace = P.trace := by
  rw [trace,trace,← Equiv.sum_comp e (fun i => P.diag i),Fintype.sum_prod_type]
  simp only [diag_apply,reduce_apply]

def Cone (Q : Mat (A × (R → B))) : Prop :=
  ∀ n : ℕ, ∃ W : Mat (A × ((R ⊕ Fin n) → B)), W.PosSemidef ∧ fixed W ∧
    reduce (split A B (front R n)) W = Q

variable {P Q : Mat (A × (R → B))}

lemma cone_of_mem (hp : P ∈ tower A B R) : Cone P := by
  intro n
  obtain ⟨G,hG,he⟩ := mem_fiber.mp (Set.mem_iInter.mp hp n)
  exact ⟨G.A,G.psd,hG,he⟩

namespace Cone

omit [Fintype A] in
lemma psd (hp : Cone P) : P.PosSemidef := by
  obtain ⟨W,hw,_,rfl⟩ := hp 0
  exact posSemidef_sum _ fun _ _ => hw.submatrix _

lemma trace_re (hp : Cone P) : (P.trace.re:ℂ) = P.trace :=
  Complex.ext rfl (Complex.nonneg_iff.mp hp.psd.trace_nonneg).2

lemma trace_nonneg (hp : Cone P) : 0 ≤ P.trace.re :=
  (Complex.nonneg_iff.mp hp.psd.trace_nonneg).1

omit [Fintype A] in
lemma zero : Cone (0 : Mat (A × (R → B))) := by
  intro n
  refine ⟨0,Matrix.PosSemidef.zero,fun _ _ _ => rfl,?_⟩
  ext
  simp [reduce_apply]

omit [Fintype A] in
lemma add (hp : Cone P) (hq : Cone Q) : Cone (P+Q) := by
  intro n
  obtain ⟨U,hu,hs,he⟩ := hp n
  obtain ⟨V,hv,ht,hf⟩ := hq n
  exact ⟨U+V,hu.add hv,fun σ x y => by simp only [Matrix.add_apply,hs σ x y,ht σ x y],
    by rw [reduce_add,he,hf]⟩

omit [Fintype A] in
lemma sum {I : Type} (S : Finset I) {f : I → Mat (A × (R → B))}
    (h : ∀ i ∈ S, Cone (f i)) : Cone (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (zero : Cone (0 : Mat (A × (R → B))))
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

lemma normalize (hp : Cone P) (ht : 0 < P.trace.re) :
    P.trace.re⁻¹ • P ∈ tower A B R := by
  apply Set.mem_iInter.mpr
  intro n
  obtain ⟨W,hw,hs,he⟩ := hp n
  have htr : W.trace = P.trace := (reduce_trace _ _).symm.trans (congrArg Matrix.trace he)
  refine ⟨P.trace.re⁻¹ • W,⟨⟨hw.smul (inv_nonneg.mpr ht.le),?_⟩,?_⟩,?_⟩
  · rw [trace_smul,htr,Complex.real_smul,Complex.ofReal_inv,hp.trace_re]
    exact inv_mul_cancel₀ (by intro h; rw [h,Complex.zero_re] at ht; exact lt_irrefl _ ht)
  · exact fun σ x y => by simp only [Matrix.smul_apply,hs σ x y]
  · rw [reduce_smul,he]

end Cone

end LogRank.PPT.Site
