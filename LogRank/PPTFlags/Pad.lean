module
public import LogRank.PPTFlags.Joint

/-! Pure initialization of an auxiliary register and its compatibility with reduction. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Flags
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C S I J K : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype S] [Fintype I] [Fintype J] [Fintype K]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

def point (i : I) : State I where
  A := diagonal (fun k => if k = i then (1:ℂ) else 0)
  psd := posSemidef_diagonal_iff.mpr (fun _ => by split <;> simp)
  tr := by simp [trace_diagonal]

lemma point_apply (i x y : I) :
    (point i).A x y = if x = i ∧ y = i then 1 else 0 := by
  simp only [point,diagonal_apply]
  by_cases h : x = y
  · subst y; simp
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (h'.1.trans h'.2.symm))]

section
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

def pad (G : State A) (e : U ≃ A × I) (i : I) : State U :=
  (G.tensor (point i)).pull e

lemma pad_apply (G : State A) (e : U ≃ A × I) (i : I) (x y : U) :
    (pad G e i).A x y =
      if (e x).2 = i ∧ (e y).2 = i then G.A (e x).1 (e y).1 else 0 := by
  change G.A (e x).1 (e y).1 * (point i).A (e x).2 (e y).2 = _
  rw [point_apply,mul_ite,mul_one,mul_zero]

lemma pad_retain (G : State A) (f : B × C ≃ A) (f' : V × W ≃ U)
    (e : U ≃ A × I) (r : V ≃ B × J) (s : W ≃ C × K) (i : I) (j : J) (k : K)
    (h : ∀ x, f.symm (e x).1 = ((r (f'.symm x).1).1,(s (f'.symm x).2).1))
    (hz : ∀ x, (e x).2 = i ↔ (r (f'.symm x).1).2 = j ∧ (s (f'.symm x).2).2 = k) :
    (pad G e i).retain f' = pad (G.retain f) r j := by
  have he (x : V) (z : C × K) : (e (f' (x,s.symm z))).1 = f ((r x).1,z.1) := by
    simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using
      congrArg f (h (f' (x,s.symm z)))
  have ht (x : V) (z : C × K) :
      (e (f' (x,s.symm z))).2 = i ↔ (r x).2 = j ∧ z.2 = k := by
    simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using hz (f' (x,s.symm z))
  apply State.ext
  ext x y
  rw [State.retain_apply,pad_apply,State.retain_apply,
    ← s.symm.sum_comp (fun z => (pad G e i).A (f' (x,z)) (f' (y,z))),Fintype.sum_prod_type]
  simp only [pad_apply,he,ht]
  by_cases hx : (r x).2 = j <;> by_cases hy : (r y).2 = j <;> simp [hx,hy]

end

end LogRank.PPT.Flags

