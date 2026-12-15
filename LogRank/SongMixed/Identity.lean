module
public import LogRank.SongMixed.Test

/-!
# The mixed identity

Take the alternating sum of the four squared signs on a rectangle.
First derive the scalar identity, then average with two signed coefficient
lists. The two second-order arrays carry one inverse diagonal each.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Mix
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]

def pair (σ a b : ι → ℝ) : ℝ := ∑ i, a i * b i * (σ i)⁻¹

def blend (N : ι → Mat ι) (v : ι → ℝ) : Mat ι := ∑ i, v i • N i

def face (N : ι → Mat ι) (l : ι) : Mat ι := Matrix.of fun i j => N i j l

def feature (N : ι → Mat ι) (v : ι → ℝ) (l : ι) : ℝ := quad (face N l) v

def cross (F G : Mat ι) : ℝ := ∑ i, ∑ j, F i j * G j i

omit [DecidableEq ι] in
private lemma pair_comm (σ a b : ι → ℝ) : pair σ a b = pair σ b a := by
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype X] [Fintype Y] [DecidableEq ι] in
private lemma rectangle (u : X → ι → ℝ) (v : Y → ι → ℝ) (σ : ι → ℝ)
    (hσ : ∀ i, 0 < σ i) (hs : ∀ x y, (point σ u x ⬝ᵥ v y)^2 = 1)
    (x t : X) (y z : Y) :
    let s := point σ u x ⬝ᵥ v y
    let a := difference σ u x t
    let b := difference σ v y z
    let h := a ⬝ᵥ v y
    let l := b ⬝ᵥ u x
    let r := pair σ a b
    h*l + s*r + 2*r^2 = 2*(h*r) + 2*(l*r) := by
  intro s a b h l r
  have hs₁ : s - 2*h = point σ u t ⬝ᵥ v y := by
    simp only [s,h,dotProduct,a,difference,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hs₂ : s - 2*l = point σ u x ⬝ᵥ v z := by
    simp only [s,l,dotProduct,b,difference,point,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hs₃ : s - 2*h - 2*l + 4*r = point σ u t ⬝ᵥ v z := by
    simp only [s,h,l,r,dotProduct,pair,a,b,difference,point,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := (hσ i).ne'
    field_simp
    ring
  have h₀ : s^2 = 1 := hs x y
  have h₁ : (s-2*h)^2 = 1 := hs₁.symm ▸ hs t y
  have h₂ : (s-2*l)^2 = 1 := hs₂.symm ▸ hs x z
  have h₃ : (s-2*h-2*l+4*r)^2 = 1 := hs₃.symm ▸ hs t z
  linarith only [h₀,h₁,h₂,h₃]

private def proj (c : Matrix ι X ℝ) (v : ι → ℝ) (t : X) : ℝ := ∑ i, v i * c i t

omit [DecidableEq ι] in
private lemma lin (a : X → ι → ℝ) (c : Matrix ι X ℝ) (v : ι → ℝ) (j : ι) :
    (v ᵥ* linearList a c) j = ∑ t, proj c v t * a t j := by
  simp only [vecMul,dotProduct,linearList,of_apply,proj,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
private lemma signal (a : X → ι → ℝ) (c : Matrix ι X ℝ) (v : ι → ℝ) :
    quad (linearList a c) v = ∑ t, proj c v t * (a t ⬝ᵥ v) := by
  rw [quad,dotProduct_mulVec]
  simp only [dotProduct,lin,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma blended (σ : ι → ℝ) (a : X → ι → ℝ) (c : Matrix ι X ℝ)
    (v : ι → ℝ) (j l : ι) :
    blend (slices σ a c) v j l =
      ∑ t, proj c v t * (a t j * a t l * (σ l)⁻¹) := by
  simp only [blend,slices,diagInv,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_diagonal,squareList,projector,vecMulVec_apply,proj,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype X] [DecidableEq ι] in
lemma feature_eq (N : ι → Mat ι) (v : ι → ℝ) (l : ι) :
    feature N v l = ∑ j, blend N v j l * v j := by
  rw [feature,quad,dotProduct_mulVec]
  simp only [dotProduct,vecMul,face,of_apply,blend,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]

private lemma quadratic (σ : ι → ℝ) (a : X → ι → ℝ) (c : Matrix ι X ℝ)
    (v : ι → ℝ) (l : ι) :
    feature (slices σ a c) v l =
      ∑ t, proj c v t * ((a t ⬝ᵥ v) * a t l * (σ l)⁻¹) := by
  simp only [feature_eq,blended,dotProduct,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private def bil (c : X → ℝ) (d : Y → ℝ) (f : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, c x * d y * f x y

section
variable (c : X → ℝ) (d : Y → ℝ)

private lemma bil_add (f g : X → Y → ℝ) :
    bil c d (fun x y => f x y + g x y) = bil c d f + bil c d g := by
  simp only [bil,mul_add,sum_add_distrib]

private lemma bil_scale (r : ℝ) (f : X → Y → ℝ) :
    bil c d (fun x y => r * f x y) = r * bil c d f := by
  simp only [bil,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma bil_prod (f : X → ℝ) (g : Y → ℝ) :
    bil c d (fun x y => f x * g y) = (∑ x, c x * f x) * ∑ y, d y * g y := by
  rw [bil,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
private lemma bil_sum (f : ι → X → Y → ℝ) :
    bil c d (fun x y => ∑ i, f i x y) = ∑ i, bil c d (f i) := by
  simp only [bil,mul_sum]
  simp_rw [sum_comm (s := (univ : Finset Y)) (t := (univ : Finset ι))]
  rw [sum_comm]

private lemma bil_comm (f : X → Y → ℝ) :
    bil c d f = bil d c (fun y x => f x y) := by
  rw [bil,bil,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end

section
variable (σ : ι → ℝ) (a : X → ι → ℝ) (b : Y → ι → ℝ)
  (c : Matrix ι X ℝ) (d : Matrix ι Y ℝ) (v u : ι → ℝ)

omit [DecidableEq ι] in
private lemma bil_pair :
    bil (proj c v) (proj d u) (fun x y => pair σ (a x) (b y)) =
      pair σ (v ᵥ* linearList a c) (u ᵥ* linearList b d) := by
  simp only [pair,bil_sum,lin]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_comm _ (σ i)⁻¹]
  rw [bil_scale,bil_prod]

private lemma bil_feature :
    bil (proj c v) (proj d u) (fun x y => (a x ⬝ᵥ v) * pair σ (a x) (b y)) =
      feature (slices σ a c) v ⬝ᵥ (u ᵥ* linearList b d) := by
  simp only [pair,mul_sum,bil_sum,dotProduct,quadratic,lin]
  refine sum_congr rfl fun i _ => ?_
  have he (x : X) (y : Y) :
      (a x ⬝ᵥ v) * (a x i * b y i * (σ i)⁻¹) =
        ((a x ⬝ᵥ v) * a x i * (σ i)⁻¹) * b y i := by ring
  unfold dotProduct at he
  simp_rw [he]
  rw [bil_prod,mul_sum]

private lemma bil_square :
    bil (proj c v) (proj d u) (fun x y => (pair σ (a x) (b y))^2) =
      cross (blend (slices σ a c) v) (blend (slices σ b d) u) := by
  have he (x : X) (y : Y) :
      (pair σ (a x) (b y))^2 =
      ∑ j, ∑ l, (a x j * a x l * (σ l)⁻¹) * (b y l * b y j * (σ j)⁻¹) := by
    rw [sq,pair,sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [he,bil_sum,bil_prod,cross,blended]

end

variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

theorem identity {σ : ι → ℝ} {u : X → ι → ℝ} {v : Y → ι → ℝ}
    {D : Test Ω ι} {E : Test Ψ ι} (hD : D.Tied u σ) (hE : E.Tied v σ)
    (hσ : ∀ i, 0 < σ i) (hs : ∀ x y, (point σ u x ⬝ᵥ v y)^2 = 1)
    (w : Ω) (r : Ψ) :
    ∃ s : ℝ, s^2 = 1 ∧
      quad (D.B w) (E.vec r) * quad (E.B r) (D.vec w) +
      s * pair σ (E.vec r ᵥ* D.B w) (D.vec w ᵥ* E.B r) +
      2 * cross (blend (D.N w) (E.vec r)) (blend (E.N r) (D.vec w)) =
      2 * (feature (D.N w) (E.vec r) ⬝ᵥ (D.vec w ᵥ* E.B r)) +
      2 * (feature (E.N r) (D.vec w) ⬝ᵥ (E.vec r ᵥ* D.B w)) := by
  obtain ⟨x,c,hx,hB,hN⟩ := hD w
  obtain ⟨y,d,hy,hC,hM⟩ := hE r
  refine ⟨_,hs x y,?_⟩
  rw [hx,hy,hB,hN,hC,hM]
  let a := difference σ u x
  let b := difference σ v y
  let f := proj c (v y)
  let g := proj d (u x)
  have he := congrArg (bil f g) (funext fun t => funext fun z =>
    rectangle u v σ hσ hs x t y z)
  dsimp only [f,g] at he
  rw [bil_add,bil_add,bil_prod,bil_scale,bil_pair,bil_scale,bil_square,bil_add,
    bil_scale,bil_feature,bil_scale,bil_comm] at he
  have ht (t : X) (z : Y) : pair σ (a t) (b z) = pair σ (b z) (a t) := pair_comm _ _ _
  dsimp only [a,b] at ht
  simp_rw [ht,bil_feature] at he
  rw [signal,signal]
  exact he

end LogRank.SongZhang.Mix
