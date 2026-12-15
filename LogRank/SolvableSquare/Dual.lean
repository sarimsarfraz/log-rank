module
public import LogRank.SolvableSquare.Model

/-!
# Linearizing the coefficient norm

Choose a phase separately for each exponent vector after fixing
the input row, the group shift and the sign tests. Because the
phase depends on the exponent only, it will be common to all
regular pairs with the same sum.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open MonoidRows Entropy.Law
variable {I : Type} [Fintype I] [DecidableEq I]

open Stretched.Square

def polar (z : ℂ) := conj z / (‖z‖:ℂ)

lemma polar_le (z : ℂ) : ‖polar z‖ ≤ 1 := by
  rw [polar,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact div_self_le_one _

lemma polar_eq (z : ℂ) : polar z * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  rw [polar,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)]

lemma polar_eval (z x : ℂ) : |(polar z * x).re| ≤ ‖x‖ :=
  (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (polar_le _))

lemma mass_dual {M Z : Type} [Fintype Z] [DecidableEq Z]
    (s : Finset M) (k : M → Z) (f : M → ℂ) :
    Stretched.Square.mass s k f = ∑ a ∈ s, (polar (Stretched.Square.coeff s k f (k a)) * f a).re := by
  rw [← sum_fiberwise s k]
  refine sum_congr rfl fun z _ => ?_
  have he : ∑ a ∈ s with k a = z, polar (Stretched.Square.coeff s k f (k a)) * f a =
      polar (Stretched.Square.coeff s k f z) * Stretched.Square.coeff s k f z := by
    rw [show polar (Stretched.Square.coeff s k f z) * Stretched.Square.coeff s k f z =
      ∑ a ∈ s with k a = z, polar (Stretched.Square.coeff s k f z) * f a from mul_sum _ _ _]
    exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
  rw [← Complex.re_sum,he,polar_eq,Complex.ofReal_re]

lemma weight_out (p q : ℝ) (z x y : ℂ) :
    (z * ((p:ℂ)*x*((q:ℂ)*y))).re = p*q*(z*(x*y)).re := by
  rw [show z * ((p:ℂ)*x*((q:ℂ)*y)) = ((p*q:ℝ):ℂ)*(z*(x*y)) by push_cast; ring,
    Complex.re_ofReal_mul]

variable (η : Law (Key P)) (K : ℝ) (D : ℕ) (u : Key P → G → ℂ) (dec : Key P → Key P → Key P)
    (X : I → Key P)

def marginal (a : Key P) : ℝ := p η (Fintype.card I) (∑ i, X i) a

def source (g : G) (ω : Noise I G) (a : Key P) :=
  (marginal η X a : ℂ) * token η K D u dec X g ω a

def phaseArg (g : G) (ω : Noise I G) (z : I → ZMod 4) :=
  Stretched.Square.coeff (active (Stretched.sets I D) (J η K X))
    (fun e => Inventory.code (Stretched.Square.pair (J η K X) e))
    (fun e => source η K D u dec X g ω e.1 * source η K D u dec X g ω e.2) z

def pairEval (g : G) (ω : Noise I G) (a b : Key P) : ℝ :=
  (polar (phaseArg η K D u dec X g ω (Inventory.code (J η K X a,J η K X b))) *
    (token η K D u dec X g ω a * token η K D u dec X g ω b)).re

lemma dual_expansion (g : G) (ω : Noise I G) :
    Stretched.squareMass (Stretched.sets I D) (poly η K D u dec X g ω) =
      ∑ a, ∑ b, marginal η X a * marginal η X b * pairEval η K D u dec X g ω a b := by
  rw [poly,expand,mass_dual]
  let w := fun e : Key P × Key P =>
    marginal η X e.1 * marginal η X e.2 * pairEval η K D u dec X g ω e.1 e.2
  refine Eq.trans (b := ∑ e ∈ active (Stretched.sets I D) (J η K X), w e)
    (sum_congr rfl fun e _ => weight_out _ _ _ _ _) ?_
  rw [← Fintype.sum_prod_type']
  refine sum_subset (subset_univ _) fun e _ he => ?_
  by_cases ha : Ready η K D u dec X e.1
  · have hb : ¬ Ready η K D u dec X e.2 :=
      fun h => he (mem_filter.mpr ⟨mem_univ _,mem_product.mpr
        ⟨(Stretched.mem_sets _).mpr ha.degree,(Stretched.mem_sets _).mpr h.degree⟩⟩)
    simp [w,pairEval,token,hb]
  simp [w,pairEval,token,ha]

def score (a b : Key P) : ℝ :=
  (uniform G).E fun g => (uniform (Noise I G)).E fun ω => pairEval η K D u dec X g ω a b

theorem mean_dual (I : Type) [Fintype I] [DecidableEq I] :
    squareMean η K D u dec I = (η.samples I).E (fun X =>
      ∑ a, ∑ b, marginal η X a * marginal η X b * score η K D u dec X a b) := by
  simp only [squareMean,dual_expansion,E_sum,E_mul_left,score]

end LogRank.SolvableSquare
