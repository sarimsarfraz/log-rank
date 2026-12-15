module
public import LogRank.PPTWedge.AmplifyMax
public import LogRank.PPTWedge.Pair

/-! Tensoring examples while retaining the same number of sites. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
lemma paired_psd {M : Mat (A × B)} {N : Mat (C × D)} (hm : M.PosSemidef) (hn : N.PosSemidef) :
    (paired M N).PosSemidef := (hm.kronecker hn).submatrix _

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
lemma paired_complement [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {M : Mat (A × B)} {N : Mat (C × D)}
    (hm : (1-M).PosSemidef) (hn : (1-N).PosSemidef) (hp : N.PosSemidef) :
    (1-paired M N).PosSemidef := by
  have h : (1 - M ⊗ₖ N).PosSemidef := by
    have he : (1 - M ⊗ₖ N) = (1-M) ⊗ₖ N + (1 : Mat (A × B)) ⊗ₖ (1-N) := by
      conv_lhs => rw [← one_kronecker_one (m := A × B) (n := C × D)]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
      ring
    rw [he]
    exact (hm.kronecker hp).add (PosSemidef.one.kronecker hn)
  have h' := h.submatrix (regroup A B C D)
  simpa only [submatrix_sub, Pi.sub_apply, submatrix_one_equiv, paired] using h'

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
lemma SepPositive.paired {M : Mat (A × B)} {N : Mat (C × D)} (hm : SepPositive M)
    (hn : SepPositive N) : SepPositive (PPT.paired M N) := by
  obtain ⟨R, _, P, Q, hp, rfl⟩ := hm
  obtain ⟨S, _, X, Y, hx, rfl⟩ := hn
  refine ⟨R × S, inferInstance, fun u => P u.1 ⊗ₖ X u.2, fun u => Q u.1 ⊗ₖ Y u.2,
    fun u => ⟨(hp u.1).1.kronecker (hx u.2).1, (hp u.1).2.kronecker (hx u.2).2⟩, ?_⟩
  rw [sum_paired, Fintype.sum_prod_type]
  simp only [paired_sum, paired_factor]

variable {S : Type} [Fintype S] [DecidableEq S]

def stack (u : (S → A) → ℂ) (v : (S → B) → ℂ) (x : S → A × B) : ℂ :=
  u (fun i => (x i).1) * v (fun i => (x i).2)

lemma stack_unit {u : (S → A) → ℂ} {v : (S → B) → ℂ} (hu : ∑ x, ‖u x‖ ^ 2 = 1)
    (hv : ∑ x, ‖v x‖ ^ 2 = 1) : ∑ x, ‖stack u v x‖ ^ 2 = 1 := by
  rw [← (Equiv.arrowProdEquivProdArrow S (fun _ => A) (fun _ => B)).symm.sum_comp
    (fun x => ‖stack u v x‖ ^ 2), Fintype.sum_prod_type]
  simp only [stack, Equiv.arrowProdEquivProdArrow_symm_apply, norm_mul, mul_pow,
    ← Finset.mul_sum, hv, mul_one, hu]

lemma stack_marginal {u : (S → A) → ℂ} {v : (S → B) → ℂ} (hu : ∑ x, ‖u x‖ ^ 2 = 1)
    (hv : ∑ x, ‖v x‖ ^ 2 = 1) {i j : S} (h : i ≠ j) :
    ((ket (stack u v) (stack_unit hu hv)).retain (pair _ h)).A =
      paired ((ket u hu).retain (pair _ h)).A ((ket v hv).retain (pair _ h)).A := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,k⟩⟩
  rw [State.retain_apply]
  rw [← (Equiv.arrowProdEquivProdArrow (Rest h) (fun _ => A) (fun _ => B)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [paired, submatrix_apply, kroneckerMap_apply, State.retain_apply, ket, vecMulVec_apply,
    Pi.star_apply, Complex.star_def, stack, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  let z := (Equiv.arrowProdEquivProdArrow (Rest h) (fun _ => A) (fun _ => B)).symm (x,y)
  have he₁ (m n : A) (p q : B) : (fun t => (pair (A × B) h (((m,p),(n,q)),z) t).1) =
      pair A h ((m,n),x) := (put_map h z (m,p) (n,q) Prod.fst).symm
  have he₂ (m n : A) (p q : B) : (fun t => (pair (A × B) h (((m,p),(n,q)),z) t).2) =
      pair B h ((p,q),y) := (put_map h z (m,p) (n,q) Prod.snd).symm
  rw [he₁, he₂, he₁, he₂]
  exact mul_mul_mul_comm _ _ _ _

end LogRank.PPT.Wedge
