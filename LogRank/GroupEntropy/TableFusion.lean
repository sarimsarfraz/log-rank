module

public import LogRank.GroupEntropy.Decomposition
public import LogRank.GroupEntropy.Lists

/-!
# The commutative probability convolution of irreducible characters

Each tensor product distributes probability on labels in proportion
to multiplicity times dimension. Normalized characters turn convolution
into pointwise multiplication, and they determine a probability law
by orthogonality.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy.Table

open Entropy Entropy.Law Finset
open scoped Matrix ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

theorem dim_pos (a : A) : 0 < (P.dim a : ℝ) := by exact_mod_cast P.pos a

/-- A random constituent with dimension-proportional sampling. -/
def transition (a b : A) : Law A where
  mass z := (P.mult a b z * (P.dim z : ℝ)) / (P.dim a * (P.dim b : ℝ))
  nn z := by positivity
  total := by
    rw [← sum_div,show (∑ z, P.mult a b z * (P.dim z : ℝ)) = P.dim a * (P.dim b : ℝ)
      by exact_mod_cast P.tensor_dim a b]
    exact div_self (mul_pos (P.dim_pos a) (P.dim_pos b)).ne'

theorem transition_pos (a b z : A) : 0 < P.transition a b z ↔ 0 < P.mult a b z := by
  change 0 < (_ : ℝ) / _ ↔ _
  rw [lt_div_iff₀ (mul_pos (P.dim_pos a) (P.dim_pos b)),zero_mul,
    ← zero_mul (P.dim z : ℝ),mul_lt_mul_iff_left₀ (P.dim_pos z)]
  exact Nat.cast_pos

/-- Normalized character of a mixed law. -/
def normal (p : Law A) : G → ℂ :=
  P.combine fun a => (p a : ℂ) / P.dim a

theorem normal_injective : Function.Injective P.normal := by
  intro p q h
  ext a
  apply Complex.ofReal_injective
  exact (div_left_inj₀ (P.dim_ne a)).mp (congrFun (P.combine_injective h) a)

theorem normal_apply (p : Law A) (g : G) :
    P.normal p g = ∑ a, (p a : ℂ) * (P.chi a g / P.dim a) := by
  unfold normal combine
  exact sum_congr rfl fun a _ => by ring

theorem normal_atom (a : A) (g : G) :
    P.normal (atom a) g = P.chi a g / P.dim a := by simp [normal_apply,atom,apply_ite]

theorem normal_one (g : G) : P.normal (atom P.triv) g = 1 := by
  simp [normal_atom]

theorem normal_bind (p : Law A) (K : A → Law A) (g : G) :
    P.normal (p.bind K) g = ∑ a, (p a : ℂ) * P.normal (K a) g := by
  simp only [normal_apply,bind_apply,E,Complex.ofReal_sum,Complex.ofReal_mul,
    sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem normal_transition (a b : A) (g : G) :
    P.normal (P.transition a b) g = P.normal (atom a) g * P.normal (atom b) g := by
  rw [normal_atom,normal_atom,div_mul_div_comm,P.tensor,sum_div,normal_apply]
  refine sum_congr rfl fun z _ => ?_
  simp only [transition,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  have ha := P.dim_ne a
  have hb := P.dim_ne b
  have hz := P.dim_ne z
  field_simp

@[instance_reducible] def fusion : Fusion A where
  unit := P.triv
  kernel := P.transition
  left_unit a := P.normal_injective (funext fun g => by
    rw [P.normal_transition,P.normal_one,one_mul])
  symmetric a b := P.normal_injective (funext fun g => by
    rw [P.normal_transition,P.normal_transition,mul_comm])
  associative a b c := P.normal_injective (funext fun g => by
    simp only [normal_bind,normal_transition,← mul_assoc,← sum_mul]
    have he (p : Law A) : ∑ x, (p x : ℂ) * P.normal (atom x) g = P.normal p g := by
      simp_rw [normal_atom]
      exact (P.normal_apply _ _).symm
    rw [he,P.normal_transition]
    rw [mul_assoc]
    simp_rw [mul_assoc, mul_left_comm _ (P.normal (atom a) g),← mul_sum,he,P.normal_transition])

theorem fusion_kernel (a b : A) :
    letI := P.fusion
    Fusion.kernel a b = P.transition a b := rfl

def degrees : letI := P.fusion; Degrees A :=
  letI := P.fusion
  { dim := P.dim
    pos := P.pos
    unit := P.dim_triv
    fusion := by
      intro a b
      rw [← P.tensor_dim]
      refine sum_le_sum fun z _ => ?_
      split
      next h =>
        exact Nat.le_mul_of_pos_left _ ((P.transition_pos a b z).mp h)
      exact Nat.zero_le _ }

theorem normal_mul (p q : Law A) (g : G) :
    letI := P.fusion
    P.normal (p*q) g = P.normal p g * P.normal q g := by
  let _ : Fusion A := P.fusion
  change P.normal (p.bind fun x => q.bind (P.transition x)) g = _
  simp_rw [normal_bind,normal_transition,normal_atom]
  rw [P.normal_apply p,P.normal_apply q]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem normal_product {I : Type} (s : Finset I) (x : I → A) (g : G) :
    letI := P.fusion
    P.normal (∏ i ∈ s, atom (x i)) g =
      (∏ i ∈ s, P.chi (x i) g) / (∏ i ∈ s, (P.dim (x i) : ℂ)) := by
  let _ : Fusion A := P.fusion
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,div_one]; exact P.normal_one g
  | @insert i s h ih =>
    rw [prod_insert h,prod_insert h,prod_insert h,P.normal_mul,ih,P.normal_atom,
        div_mul_div_comm]

/-- The exact unnormalized character, viewed as an additive key. -/
def key (a : A) : Additive (G → ℂ) := Additive.ofMul (P.chi a)

theorem key_apply (a : A) (g : G) : Additive.toMul (P.key a) g = P.chi a g := rfl

theorem key_sum {I : Type} (s : Finset I) (x : I → A) (g : G) :
    Additive.toMul (∑ i ∈ s, P.key (x i)) g = ∏ i ∈ s, P.chi (x i) g := by
  unfold key
  rw [toMul_sum]
  exact Finset.prod_apply _ _ _

/-- Decode by normalizing a product character at the identity. -/
theorem key_decodes : letI := P.fusion; Decodes P.key := by
  let _ : Fusion A := P.fusion
  let f := fun z : Additive (G → ℂ) => fun g : G => Additive.toMul z g / Additive.toMul z 1
  let _ : Nonempty (Law A) := ⟨atom P.triv⟩
  refine ⟨fun z => Function.invFun P.normal (f z),?_⟩
  intro I _ x
  have he : f (∑ i, P.key (x i)) = P.normal (product x) := by
    funext g
    dsimp only [f]
    rw [key_sum,key_sum,product,P.normal_product]
    simp only [chi_one]
  dsimp only
  rw [he]
  exact Function.leftInverse_invFun P.normal_injective _

end LogRank.GroupEntropy.Table
