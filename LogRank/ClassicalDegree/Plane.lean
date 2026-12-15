module
public import LogRank.ClassicalDegree.Isotropy

/-!
# Splitting a hyperbolic plane

Nonsingularity excludes nonzero *isotropic* vectors in the polar radical.
This convention includes the odd-dimensional forms in characteristic two
whose polar radical is one-dimensional.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Module QuadraticMap
open scoped Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]


/-- No nonzero isotropic vector is in the polar radical. -/
def Nonsingular (Q : QuadraticForm F V) : Prop :=
  ∀ x, Q x = 0 → (∀ y, Q.polarBilin x y = 0) → x = 0

structure Plane (Q : QuadraticForm F V) where
  x : V
  y : V
  hx : Q x = 0
  hy : Q y = 0
  cross : polar Q x y = 1

variable {Q : QuadraticForm F V}

theorem Nonsingular.plane_of_isotropic (hq : Nonsingular Q)
    (hi : ¬ Q.Anisotropic) : Nonempty (Plane Q) := by
  obtain ⟨x,hx,hx'⟩ := (not_anisotropic_iff_exists Q).mp hi
  have hh : ¬ ∀ y, Q.polarBilin x y = 0 := fun h => hx (hq x hx' h)
  obtain ⟨z,hz⟩ := not_forall.mp hh
  let y := (polar Q x z)⁻¹ • z
  have hxy : polar Q x y = 1 := by
    unfold y
    rw [polar_smul_right,smul_eq_mul,inv_mul_cancel₀]
    exact hz
  refine ⟨⟨x, -Q y • x + y,hx',?_,?_⟩⟩
  · rw [QuadraticMap.map_add Q,Q.map_smul,hx',smul_zero,zero_add,polar_smul_left,hxy,
      smul_eq_mul,mul_one,add_neg_cancel]
  rw [polar_add_right,polar_smul_right,polar_self,hx',smul_zero,smul_zero,zero_add,hxy]

theorem Nonsingular.plane [Finite F] [FiniteDimensional F V] (hq : Nonsingular Q)
    (hd : 3 ≤ finrank F V) : Nonempty (Plane Q) :=
  hq.plane_of_isotropic ((not_anisotropic_iff_exists Q).mpr (isotropic Q hd))

namespace Plane

variable (p : Plane Q)

def coords : V →ₗ[F] F × F := (Q.polarBilin p.y).prod (Q.polarBilin p.x)

lemma coords_plane (a b : F) : p.coords (a • p.x + b • p.y) = (a,b) := by
  ext
  · change polar Q p.y (a • p.x + b • p.y) = a
    rw [polar_add_right,polar_smul_right,polar_smul_right,polar_comm Q p.y p.x,p.cross,
      polar_self,p.hy,smul_zero,smul_zero,add_zero,smul_eq_mul,mul_one]
  change polar Q p.x (a • p.x + b • p.y) = b
  rw [polar_add_right,polar_smul_right,polar_smul_right,polar_self,p.hx,smul_zero,smul_zero,
    zero_add,p.cross,smul_eq_mul,mul_one]

abbrev W : Submodule F V := p.coords.ker

def join : ((F × F) × p.W) →ₗ[F] V where
  toFun u := u.1.1 • p.x + u.1.2 • p.y + u.2.val
  map_add' u v := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul]
    abel
  map_smul' a u := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,smul_add,smul_smul,
      RingHom.id_apply,smul_eq_mul]

lemma join_coords (u : (F × F) × p.W) : p.coords (p.join u) = u.1 := by
  change p.coords (_ + _) = u.1
  rw [_root_.map_add,coords_plane,LinearMap.mem_ker.mp u.2.property,add_zero]

lemma join_bijective : Function.Bijective p.join := by
  constructor
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨ab,z⟩ h
    have he : ab = 0 := (p.join_coords (ab,z)).symm.trans
      ((congrArg p.coords h).trans (_root_.map_zero _))
    subst ab
    change (0:F) • p.x + (0:F) • p.y + z.val = 0 at h
    rw [zero_smul,zero_smul,zero_add,zero_add] at h
    have hz : z = 0 := Subtype.ext h
    rw [hz]
    rfl
  intro v
  let w := (p.coords v).1 • p.x + (p.coords v).2 • p.y
  have hw : p.coords w = p.coords v := p.coords_plane _ _
  have hv : v - w ∈ p.W := by rw [LinearMap.mem_ker,_root_.map_sub,hw,sub_self]
  refine ⟨(p.coords v,⟨v-w,hv⟩),?_⟩
  change w + (v - w) = v
  exact add_sub_cancel _ _

def equiv : ((F × F) × p.W) ≃ₗ[F] V := LinearEquiv.ofBijective _ p.join_bijective

def residual : QuadraticForm F p.W := Q.comp p.W.subtype

lemma orthogonal (z : p.W) : polar Q p.x z.val = 0 ∧ polar Q p.y z.val = 0 :=
  ⟨congrArg Prod.snd (LinearMap.mem_ker.mp z.property),
    congrArg Prod.fst (LinearMap.mem_ker.mp z.property)⟩

lemma formula (a b : F) (z : p.W) :
    Q (p.equiv ((a,b),z)) = a*b + p.residual z := by
  change Q (a • p.x + b • p.y + z.val) = a*b + Q z.val
  obtain ⟨hx,hy⟩ := p.orthogonal z
  rw [QuadraticMap.map_add Q,QuadraticMap.map_add Q,Q.map_smul,Q.map_smul,
    p.hx,p.hy,smul_zero,smul_zero,zero_add,zero_add,polar_smul_left,polar_smul_right,p.cross,
    polar_add_left,polar_smul_left,polar_smul_left,hx,hy,smul_zero,smul_zero,
    zero_add,add_zero,smul_eq_mul,smul_eq_mul,mul_one]

lemma nonsingular (hq : Nonsingular Q) : Nonsingular p.residual := by
  intro z hz hp
  apply Subtype.ext
  apply hq z.val hz
  intro v
  obtain ⟨⟨⟨a,b⟩,w⟩,rfl⟩ := p.equiv.surjective v
  change polar Q z.val (a • p.x + b • p.y + w.val) = 0
  have hw : polar Q z.val w.val = 0 := hp w
  obtain ⟨hx,hy⟩ := p.orthogonal z
  rw [polar_add_right,polar_add_right,polar_smul_right,polar_smul_right,
    polar_comm Q z.val p.x,polar_comm Q z.val p.y,hx,hy,hw,smul_zero,smul_zero,
    zero_add,zero_add]

lemma dimension [FiniteDimensional F V] : 2 + finrank F p.W = finrank F V := by
  have h := p.equiv.finrank_eq
  rw [finrank_prod,finrank_prod,finrank_self] at h
  exact h

end Plane

end LogRank.ClassicalDegree
