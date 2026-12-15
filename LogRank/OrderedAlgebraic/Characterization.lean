module

public import LogRank.OrderedAlgebraic.Coordinates
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The lifted inverse image is exactly the degree-bounded polynomial closure
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

open MvPolynomial
variable {ι : Type}

def letter : Option ι → MvPolynomial ι ℝ
  | none => 1
  | some i => MvPolynomial.X i

lemma eval_letter (z : ι → ℝ) (a : Option ι) : eval z (letter a) = entry z a := by
  cases a <;> simp [letter,entry]

def mono (α : Sym (Option ι) t) : MvPolynomial ι ℝ :=
  ∏ i, letter ((enumerate α).choose i)

lemma mono_eval (α : Sym (Option ι) t) (z : ι → ℝ) :
    eval z (mono α) = monomials t z α := by
  rw [mono,map_prod]
  simp_rw [eval_letter]
  rw [← monomials_unordered,(enumerate α).choose_spec]

lemma mono_degree (α : Sym (Option ι) t) : (mono α).totalDegree ≤ t := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _ : Fin t, 1 := by
      refine sum_le_sum fun i _ => ?_
      cases (enumerate α).choose i <;> simp [letter]
    _ = _ := by simp

variable [Fintype ι]

/-- Every linear equation on lifted points is a polynomial equation of
the indicated degree in ordinary coordinates. -/
theorem represent (L : (Axis (ι → ℝ) t → ℝ) →ₗ[ℝ] ℝ) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ t ∧ ∀ z, eval z p = L (lift t z) := by
  let f := L.comp (expand t 0 (Pi.basisFun ℝ ι))
  let b := Pi.basisFun ℝ (Sym (Option ι) t)
  refine ⟨∑ α, C (f (b α)) * mono α,?_,?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact mono_degree α
  intro z
  have he := congrArg f (b.sum_repr (monomials t z))
  rw [map_sum] at he
  have hf : f (monomials t z) = L (lift t z) := by
    unfold f
    rw [LinearMap.comp_apply,standard_expand]
  rw [map_sum,← hf,← he]
  refine sum_congr rfl fun α _ => ?_
  rw [eval_mul,eval_C,mono_eval,map_smul,smul_eq_mul,mul_comm]
  change _ = ((Pi.basisFun ℝ _).repr (monomials t z)) α * _
  rw [Pi.basisFun_repr]

variable {s : ℕ → X → Y → ι → ℝ}

/-- Membership in the path span is equivalent to satisfying every
degree-bounded polynomial equation satisfied by the path. -/
theorem lift_mem_iff (s : ℕ → X → Y → ι → ℝ) (t m : ℕ) (x : X) (y : Y) (z : ι → ℝ) :
    lift t z ∈ pathSpan s t m x y ↔
    ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t →
      (∀ j ≤ m, eval (s j x y) p = 0) → eval z p = 0 := by
  constructor
  · intro hz p hp h
    obtain ⟨L,hL⟩ := equation p hp
    have hs : pathSpan s t m x y ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr ((hL _).trans (h _ (Nat.le_of_lt_succ j.isLt)))
    rw [← hL]
    exact LinearMap.mem_ker.mp (hs hz)
  intro he
  by_contra hn
  obtain ⟨L,hL,hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨p,hp,heval⟩ := represent L
  refine hL ((heval z).symm.trans (he p hp ?_))
  intro j hj
  rw [heval]
  change L (lift t (s j x y)) ∈ (⊥ : Submodule ℝ ℝ)
  rw [← hW]
  exact ⟨_,Submodule.subset_span ⟨⟨j,Nat.lt_succ_of_le hj⟩,rfl⟩,rfl⟩

theorem lineFree_iff : LineFree s t m ↔ OnVariety s t m := by
  refine ⟨?_,LineFree.of_variety⟩
  intro h x y
  refine ⟨{p | p.totalDegree ≤ t ∧ ∀ j ≤ m, eval (s j x y) p = 0},
    fun _ hp => hp,?_⟩
  intro z v hz
  apply h x y z v
  intro a
  exact (lift_mem_iff s t m x y _).mpr fun p hp h' => hz a p ⟨hp,h'⟩

#print axioms lift_mem_iff
#print axioms lineFree_iff

end LogRank.OrderedAlgebraic
