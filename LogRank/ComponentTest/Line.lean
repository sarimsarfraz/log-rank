module

public import LogRank.ComponentTest.Average

/-!
# A line of projected averages for each type and coset
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentTest
open GroupEntropy Interaction.Tensor Interaction.Clifford Finset Subgroup
open scoped Classical Matrix ComplexConjugate commutatorElement

variable {G Q ι κ A : Type} [Group G] [Group Q]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {φ : G →* Q} {K : Subgroup G} {L : Subgroup Q} {U : URep G ι} {V : URep G κ}

attribute [-instance] MonoidHom.decidableMemKer

variable [Fintype G] (U : URep G ι)

lemma avg_mul_span {s t : G} (h : φ s * φ t = 1) :
    avg U φ.ker s * avg U φ.ker t ∈ Submodule.span ℂ (Set.range (U.restrict φ.ker).mat) := by
  rw [avg_eq,avg_eq,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_))
  rw [Matrix.mul_sum]
  refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ?_
  rw [← map_mul]
  have hk := MonoidHom.mem_ker.mp k.property
  have hj := MonoidHom.mem_ker.mp j.property
  exact ⟨⟨(k:G)*s*(k:G)⁻¹ * ((j:G)*t*(j:G)⁻¹),
    by simp only [MonoidHom.mem_ker,map_mul,map_inv,hk,hj,inv_one,one_mul,mul_one,h]⟩,rfl⟩

variable [Fintype A] (P : Table φ.ker A)

def piece (a : A) (s : G) : Matrix ι ι ℂ := projection P U a * avg U φ.ker s

lemma piece_inter (a : A) (s : G) : piece U P a s ∈ (U.restrict φ.ker).inter (U.restrict φ.ker) := by
  have hp : projection P U a ∈ (U.restrict φ.ker).inter (U.restrict φ.ker) := by
    rw [URep.mem_inter_iff]
    intro g
    rw [URep.restrict_mat,projection_move,act_subgroup]
  exact inter_mul hp (avg_inter U _ _)

lemma piece_left (a : A) (s : G) : projection P U a * piece U P a s = piece U P a s := by
  rw [piece,← Matrix.mul_assoc,projection_sq]

lemma piece_right (a : A) (s : G) : piece U P a s * projection P U a = piece U P a s :=
  (projection_central P U a (piece_inter U P a s)).symm.trans (piece_left U P a s)

lemma piece_star (a : A) (s : G) : (piece U P a s)ᴴ = piece U P a s⁻¹ := by
  rw [piece,Matrix.conjTranspose_mul,projection_adjoint,avg_adjoint,piece,
    projection_central P U a (avg_inter _ _ _)]

lemma piece_product (a : A) {s t : G} (h : φ s * φ t = 1) :
    ∃ c : ℂ, piece U P a s * piece U P a t = c • projection P U a := by
  have he : piece U P a s * piece U P a t = projection P U a * (avg U φ.ker s * avg U φ.ker t) := by
    rw [show piece U P a t = projection P U a * avg U φ.ker t from rfl,← Matrix.mul_assoc,piece_right,piece,Matrix.mul_assoc]
  rw [he]
  exact projection_corner P U a (inter_mul (avg_inter _ _ _) (avg_inter _ _ _)) (avg_mul_span U h)

/- For one kernel type and one coset, the projected averages lie on a line
provided any one of them is nonzero. -/
open scoped ComplexOrder in
theorem piece_line (a : A) {s t : G} (h : φ t = φ s) (hne : piece U P a s ≠ 0) :
    ∃ c : ℂ, piece U P a t = c • piece U P a s := by
  obtain ⟨b,hb⟩ := piece_product U P a (s := s⁻¹) (t := s) (by rw [map_inv,inv_mul_cancel])
  obtain ⟨d,hd⟩ := piece_product U P a (s := t) (t := s⁻¹) (by rw [map_inv,h,mul_inv_cancel])
  have hn : b ≠ 0 := by
    intro hz
    rw [hz,zero_smul,← piece_star] at hb
    exact hne (Matrix.conjTranspose_mul_self_eq_zero.mp hb)
  have he := congrArg (fun X => X * piece U P a s) hd
  rw [Matrix.mul_assoc,hb,Matrix.mul_smul,piece_right,Matrix.smul_mul,piece_left] at he
  exact ⟨b⁻¹*d,by rw [mul_smul,← he,inv_smul_smul₀ hn]⟩

lemma piece_move {g : G} {a : A} (hg : act P g a = a) (s : G) :
    U.act U g (piece U P a s) = piece U P a (g*s*g⁻¹) := by
  rw [piece,piece,← avg_move,URep.act_apply,URep.act_apply,
    ← Matrix.mul_assoc (U.mat g),projection_move,hg]
  simp only [Matrix.mul_assoc]

lemma piece_sum (s : G) : ∑ a, piece U P a s = avg U φ.ker s := by
  simp only [piece,← Matrix.sum_mul,sum_projection,Matrix.one_mul]

end LogRank.ComponentTest
