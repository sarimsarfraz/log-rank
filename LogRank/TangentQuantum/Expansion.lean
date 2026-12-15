module
public import LogRank.TangentQuantum.Form
public import LogRank.TangentQuantum.Kernel

/-! Expansion of the projected pairing into a common three-label functional. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)


def overlap (s : Signal μ S) (Q : Finset S) (z x : X) : ℝ :=
  ∑ j ∈ Q, wave s j z * wave s j x

omit [Fintype E] in
lemma region_overlap (s : Signal μ S) (Q : Finset S) (f : X → E → ℝ) (z : X) (i : E) :
    region s Q f z i = μ.E (fun x => overlap s Q z x * f x i) := by
  simp only [region,part,coef,overlap,Finset.sum_mul,E_finset,mul_assoc,Law.E_mul_left]

def Bands.weight (r : B.I) (z x y : X) : ℝ :=
  overlap s (B.right r) z x * overlap t (B.left r) z y

def Bands.integral (f : X → X → X → ℝ) : ℝ :=
  ∑ r, μ.E fun z => μ.E fun x => μ.E fun y => B.weight r z x y * f z x y

lemma Bands.integral_congr {f g : X → X → X → ℝ}
    (h : ∀ z x y, 0 < μ z → 0 < μ x → 0 < μ y → f z x y = g z x y) :
    B.integral f = B.integral g :=
  sum_congr rfl fun _ _ => μ.E_congr fun z hz => μ.E_congr fun x hx =>
    μ.E_congr fun y hy => by rw [h z x y hz hx hy]

lemma Bands.integral_add (f g : X → X → X → ℝ) :
    B.integral (fun z x y => f z x y + g z x y) = B.integral f + B.integral g := by
  simp only [integral,mul_add,Law.E_add,Finset.sum_add_distrib]

lemma Bands.integral_sub (f g : X → X → X → ℝ) :
    B.integral (fun z x y => f z x y - g z x y) = B.integral f - B.integral g := by
  simp only [integral,mul_sub,Law.E_sub,Finset.sum_sub_distrib]

lemma Bands.form_integral (A : X → Matrix Y E ℝ) (f : X → E → ℝ) (g : X → Y → ℝ) :
    B.form A f g = B.integral (fun z x y => (A z *ᵥ f x) ⬝ᵥ g y) := by
  unfold form integral
  refine sum_congr rfl fun r _ => μ.E_congr fun z _ => ?_
  simp only [weight,mulVec,dotProduct,region_overlap,Finset.sum_mul,Finset.mul_sum,E_finset]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Law.E_mul_left μ (A z i j),← Law.E_mul_right]
  exact μ.E_congr fun _ _ => by
    rw [← Law.E_mul_left]
    exact μ.E_congr fun _ _ => by ring

lemma Bands.kernel_expansion (u : Signal μ U) (a : U) (x y : X) :
    B.kernel u a x y = ∑ r, μ.E (fun z => B.weight r z x y * u.v z a) := by
  simp only [kernel,transition,ite_mul,zero_mul]
  rw [B.sum_keep]
  refine sum_congr rfl fun r _ => ?_
  simp only [weight,overlap,Finset.mul_sum,Finset.sum_mul,E_finset]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [← Law.E_mul_right,← Law.E_mul_right]
    exact μ.E_congr fun _ _ => by ring

lemma Bands.integral_rev (f : X → X → X → ℝ) :
    B.integral f = μ.E (fun x => μ.E (fun y =>
      ∑ r, μ.E fun z => B.weight r z x y * f z x y)) := by
  simp only [integral,E_finset]
  refine sum_congr rfl fun r _ => ?_
  rw [Law.E_comm]
  exact μ.E_congr fun _ _ => Law.E_comm _ _ _

def incoming (u : Signal μ U) (d : ℝ) (Z : X → U × Y → ℝ) (g : X → Y → ℝ)
    (z x y : X) : ℝ :=
  ∑ a, ∑ i, √d * u.v z a * Z x (a,i) * g y i

lemma Bands.action_integral (u : Signal μ U) (Z : X → U × Y → ℝ) (g : X → Y → ℝ) :
    μ.E (fun x => Z x ⬝ᵥ TangentQuantum.action (B.operator u) g x) =
      1000 * B.integral (fun z x y => (s.v x ⬝ᵥ s.v y) * incoming u d Z g z x y) := by
  rw [integral_rev,← Law.E_mul_left]
  refine μ.E_congr fun x _ => ?_
  conv_lhs =>
    unfold dotProduct
    rw [Fintype.sum_prod_type]
  simp only [B.action, ← Law.E_mul_left,← E_finset]
  refine μ.E_congr fun y _ => ?_
  simp only [kernel_expansion,← E_finset,← Law.E_mul_left,← Law.E_mul_right]
  refine μ.E_congr fun z _ => ?_
  simp only [incoming,Finset.sum_mul,Finset.mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext
    rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.TangentQuantum
