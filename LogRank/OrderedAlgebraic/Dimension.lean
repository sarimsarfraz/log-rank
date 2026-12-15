module

public import LogRank.OrderedAlgebraic.Spec
public import Mathlib.Data.Sym.Card

/-!
# Sharp dimension bound for paths in an affine subspace
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

variable {ι : Type}

/-- The value of the homogenizing coordinate is one. -/
def entry (z : ι → ℝ) : Option ι → ℝ
  | none => 1
  | some i => z i

/-- Pure monomial coordinates of the homogenized vector. -/
def monomials (t : ℕ) (z : ι → ℝ) (α : Sym (Option ι) t) :=
  (α.val.map (entry z)).prod

def unordered (f : Fin t → Option ι) : Sym (Option ι) t :=
  ⟨(univ : Finset (Fin t)).val.map f,by simp⟩

lemma monomials_unordered (z : ι → ℝ) (f : Fin t → Option ι) :
    monomials t z (unordered f) = ∏ i, entry z (f i) := by
  rw [monomials,unordered,Multiset.map_map,Finset.prod_eq_multiset_prod]
  rfl

/-- Coefficients of the affine functional composed with a parametrization
of the form a + ∑ᵢ zᵢ bᵢ. -/
def coeff (a : V) (b : ι → V) (p : (V →ₗ[ℝ] ℝ) × ℝ) : Option ι → ℝ
  | none => p.1 a + p.2
  | some i => p.1 (b i)

variable [Fintype ι]

lemma scalar_expansion (a : V) (b : ι → V) (p : (V →ₗ[ℝ] ℝ) × ℝ) (z : ι → ℝ) :
    (∑ i, coeff a b p i * entry z i) = p.1 (a + ∑ i, z i • b i) + p.2 := by
  rw [Fintype.sum_option]
  simp only [coeff,entry,mul_one,map_add,map_sum,map_smul,smul_eq_mul]
  simp_rw [mul_comm (p.1 _)]
  abel

def expand (t : ℕ) (a : V) (b : ι → V) :
    (Sym (Option ι) t → ℝ) →ₗ[ℝ] (Axis V t → ℝ) where
  toFun f q := ∑ d : Fin t → Option ι, (∏ i, coeff a b (q i) (d i)) * f (unordered d)
  map_add' f g := by
    ext q
    simp [mul_add,sum_add_distrib]
  map_smul' c f := by
    ext q
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expand_monomials (t : ℕ) (a : V) (b : ι → V) (z : ι → ℝ) :
    expand t a b (monomials t z) = lift t (a + ∑ i, z i • b i) := by
  ext q
  unfold lift
  simp_rw [← scalar_expansion a b _ z]
  rw [Fintype.prod_sum]
  change (∑ d : Fin t → Option ι, (∏ i, coeff a b (q i) (d i)) *
    monomials t z (unordered d)) = _
  exact sum_congr rfl fun d _ => by rw [monomials_unordered,prod_mul_distrib]

theorem thin_of_param (b : X → Y → ι → V) (t : ℕ)
    (h : ∀ x y, ∃ a, ∀ j ≤ m, ∃ z : ι → ℝ, s j x y = a + ∑ i, z i • b x y i) :
    Thin s t m ((Fintype.card ι + t).choose t) := by
  intro x y
  obtain ⟨a,ha⟩ := h x y
  have hs : pathSpan s t m x y ≤ (expand t a (b x y)).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨z,hz⟩ := ha _ (Nat.le_of_lt_succ j.isLt)
    exact ⟨monomials t z,(expand_monomials _ _ _ _).trans (congrArg (lift t) hz.symm)⟩
  refine ((Submodule.finrank_mono hs).trans (LinearMap.finrank_range_le _)).trans_eq ?_
  rw [Module.finrank_pi,Sym.card_sym_eq_choose,Fintype.card_option,
    show Fintype.card ι + 1 + t - 1 = Fintype.card ι + t by omega]

theorem thin [FiniteDimensional ℝ V] (s : ℕ → X → Y → V) (t m : ℕ) :
    Thin s t m ((Module.finrank ℝ V + t).choose t) := by
  let b := Module.finBasis ℝ V
  have h := thin_of_param (s := s) (m := m) (fun _ _ i => b i) t (by
    intro x y
    refine ⟨0,fun j _ => ⟨⇑(b.repr (s j x y)),?_⟩⟩
    rw [zero_add,b.sum_repr])
  rwa [Fintype.card_fin] at h

#print axioms thin_of_param
#print axioms thin

end LogRank.OrderedAlgebraic
