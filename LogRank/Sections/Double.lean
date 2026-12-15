module
public import LogRank.Sections.Order
public import LogRank.Interaction.Clifford.Transitive

/-!
# A dimension doubling lemma for commutants

If an irreducible representation sees a commuting factor nonabelianly,
imposing commutation with this factor at least halves the dimension of
the remaining endomorphisms. The argument averages a positive matrix.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open GroupEntropy Module
open scoped Matrix ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : URep G ι}
  {X Y Z P D R : Matrix ι ι ℂ}

lemma no_annihilator [Fintype G] (hu : U.Scalar) (hd : D ≠ 0)
    (h : ∀ g, D * U.mat g * R = 0) : R = 0 := by
  obtain ⟨z,hz⟩ := hu _ (U.averager_mem U (R * Rᴴ))
  have hzero : D * U.averager U (R * Rᴴ) = 0 := by
    rw [URep.averager_apply,Matrix.mul_smul,Matrix.mul_sum]
    have hh : ∀ g, D * (U.mat g * (R * Rᴴ) * U.mat g⁻¹) = 0 := fun g => by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.zero_mul,
        Matrix.zero_mul]
    simp only [hh,sum_const_zero,smul_zero]
  rw [hz,Matrix.mul_smul,Matrix.mul_one] at hzero
  have he := (smul_eq_zero.mp hzero).resolve_right hd
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [← U.trace_averaged,hz,he,zero_smul,Matrix.trace_zero]

/-- Every group element acts as a product of a factor element and a
matrix in the commutant of that factor. -/
def Split (U : URep G ι) (A : Subgroup G) : Prop :=
  ∀ g, ∃ a ∈ A, ∃ T ∈ (U.restrict A).inter (U.restrict A), U.mat g = T * U.mat a

abbrev EndOn (U : URep G ι) (A : Subgroup G) := (U.restrict A).inter (U.restrict A)

lemma mem_end {A : Subgroup G} :
    R ∈ EndOn U A ↔ ∀ a ∈ A, U.mat a * R = R * U.mat a :=
  ⟨fun h a ha => h (⟨a,ha⟩ : A),fun h (a : A) => h a a.2⟩

omit [DecidableEq ι] in
lemma expansion (hx : X*R = P) (hy : Y*P = P*Y) (hz : Y*R = R*Y) :
    (X*Y - Y*X)*R = 0 := by
  rw [Matrix.sub_mul,Matrix.mul_assoc,hz,← Matrix.mul_assoc,hx,Matrix.mul_assoc,hx,hy,sub_self]

lemma independent [Fintype G] (hu : U.Scalar) {A : Subgroup G} (hs : Split U A)
    {x y : G} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : U.mat x * U.mat y ≠ U.mat y * U.mat x)
    (hr : R ∈ EndOn U A) (he : U.mat x * R ∈ EndOn U A) : R = 0 := by
  let D := U.mat x * U.mat y - U.mat y * U.mat x
  have hd : D * R = 0 := expansion rfl (mem_end.mp he y hy) (mem_end.mp hr y hy)
  refine no_annihilator hu (sub_ne_zero.mpr hxy) fun g => ?_
  obtain ⟨a,ha,T,ht,hg⟩ := hs g
  have hc : D*T = T*D := by
    unfold D
    rw [Matrix.sub_mul,Matrix.mul_sub]
    have hx' := mem_end.mp ht x hx
    have hy' := mem_end.mp ht y hy
    rw [Matrix.mul_assoc,hy',← Matrix.mul_assoc,hx',Matrix.mul_assoc,
      Matrix.mul_assoc (U.mat y),hx',← Matrix.mul_assoc (U.mat y),hy',Matrix.mul_assoc]
  change D * U.mat g * R = 0
  rw [hg,← Matrix.mul_assoc,hc,Matrix.mul_assoc,Matrix.mul_assoc,
    mem_end.mp hr a ha,← Matrix.mul_assoc D,hd,Matrix.zero_mul,Matrix.mul_zero]

lemma halve [Fintype G] (hu : U.Scalar) {A : Subgroup G} (hs : Split U A)
    {x y : G} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : U.mat x * U.mat y ≠ U.mat y * U.mat x)
    (V W : Submodule ℂ (Matrix ι ι ℂ)) (hle : W ≤ V) (hw : W ≤ EndOn U A)
    (hv : ∀ R ∈ W, U.mat x * R ∈ V) :
    2 * finrank ℂ W ≤ finrank ℂ V := by
  let f : W × W →ₗ[ℂ] V :=
    { toFun p := ⟨p.1.val + U.mat x * p.2.val, V.add_mem (hle p.1.property) (hv _ p.2.property)⟩
      map_add' p q := by
        apply Subtype.ext
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Matrix.mul_add,add_add_add_comm]
      map_smul' z p := by
        apply Subtype.ext
        simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,Matrix.mul_smul,
          RingHom.id_apply,smul_add] }
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨p,q⟩ h
    have he : p.val + U.mat x * q.val = 0 := congrArg Subtype.val h
    have hh : U.mat x * q.val ∈ EndOn U A := by
      rw [eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)]
      exact (EndOn U A).neg_mem (hw p.property)
    have hq := independent hu hs hx hy hxy (hw q.property) hh
    rw [hq,Matrix.mul_zero,add_zero] at he
    exact Prod.ext (Subtype.ext he) (Subtype.ext hq)
  simpa only [finrank_prod,← two_mul] using LinearMap.finrank_le_finrank_of_injective hi

end LogRank.Sections
