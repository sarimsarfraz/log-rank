module
public import LogRank.ClassicalDegree.Orthogonal
public import Mathlib.Tactic.Group

/-!
# Binary quadratic forms

For a nonsingular binary form, the squares in the determinant-one
isometry group all lie in the same two-dimensional commutative
algebra. Thus neither the group nor a subgroup admits a nonabelian
simple quotient. This includes characteristic two.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Module QuadraticMap
open scoped Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]


open Matrix Subgroup
open scoped MatrixGroups commutatorElement

variable {a b c u v w z : F}

lemma binary_scalars (hab : a ≠ 0 ∨ b ≠ 0) (h : u+z ≠ 0)
    (hd : u*z-v*w=1) (hx : u^2*a+u*w*b+w^2*c=a) (hy : v^2*a+v*z*b+z^2*c=c)
    (hx' : z^2*a+z*(-w)*b+(-w)^2*c=a) (hy' : (-v)^2*a+(-v)*u*b+u^2*c=c) :
    ∃ r : F, v = r * (-c) ∧ w = r * a ∧ z = u + r * b := by
  have he : (z-u)*a = w*b := by
    apply mul_left_cancel₀ h
    linear_combination hx' - hx
  have hf : (z-u)*c = -v*b := by
    apply mul_left_cancel₀ h
    linear_combination hy - hy'
  by_cases hb : b = 0
  · have ha := hab.resolve_right (not_not.mpr hb)
    subst b
    have hu : z = u := sub_eq_zero.mp (mul_right_cancel₀ ha (by rw [he,mul_zero,zero_mul]))
    subst z
    refine ⟨w/a,?_,(div_mul_cancel₀ _ ha).symm,by simp⟩
    suffices hv : v*a = w*(-c) by field_simp; linear_combination hv
    by_cases hw : w = 0
    · subst w
      have hv : v^2*a = 0 := by linear_combination hy - c*hd
      have hv' := sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_right ha)
      simp [hv']
    apply mul_left_cancel₀ hw
    linear_combination hx - a*hd
  refine ⟨(z-u)/b,?_,?_,?_⟩
  · field_simp
    linear_combination hf
  · field_simp
    linear_combination -he
  rw [div_mul_cancel₀ _ hb,add_sub_cancel]

lemma binary_square (hab : a ≠ 0 ∨ b ≠ 0)
    (hd : u*z-v*w=1) (hx : u^2*a+u*w*b+w^2*c=a) (hy : v^2*a+v*z*b+z^2*c=c)
    (hx' : z^2*a+z*(-w)*b+(-w)^2*c=a) (hy' : (-v)^2*a+(-v)*u*b+u^2*c=c) :
    ∃ r s : F, !![u,v;w,z]^2 = r • (1 : Matrix (Fin 2) (Fin 2) F) + s • !![0,-c;a,b] := by
  have hch : !![u,v;w,z]^2 = (u+z) • !![u,v;w,z] - (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [pow_two,mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> (first | ring1 | linear_combination -hd)
  rw [hch]
  by_cases h : u+z = 0
  · exact ⟨-1,0,by simp [h]⟩
  obtain ⟨t,rfl,rfl,he⟩ := binary_scalars hab h hd hx hy hx' hy'
  subst z
  refine ⟨(u+(u+t*b))*u-1,(u+(u+t*b))*t,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring


section Two

variable (Q : QuadraticForm F (Fin 2 → F))

def e₀ : Fin 2 → F := Pi.single 0 1
def e₁ : Fin 2 → F := Pi.single 1 1

lemma form_two (x : Fin 2 → F) :
    Q x = (x 0)^2 * Q e₀ + x 0 * x 1 * polar Q e₀ e₁ + (x 1)^2 * Q e₁ := by
  have hx : x 0 • (e₀ : Fin 2 → F) + x 1 • e₁ = x := by
    funext i
    fin_cases i <;> simp [e₀,e₁]
  conv_lhs => rw [← hx]
  rw [QuadraticMap.map_add Q,Q.map_smul,Q.map_smul,polar_smul_left,polar_smul_right]
  simp only [smul_eq_mul]
  ring

lemma form_first (h : Nonsingular Q) : Q e₀ ≠ 0 ∨ polar Q e₀ e₁ ≠ 0 := by
  by_contra! hz
  have he : (e₀ : Fin 2 → F) ≠ 0 := fun h => one_ne_zero (α := F)
    (by simpa [e₀] using congrFun h 0)
  apply he
  apply h _ hz.1
  intro x
  rw [polarBilin_apply_apply,polar,form_two Q (e₀+x),form_two Q x,hz.1,hz.2]
  simp [e₀]

lemma form_cols (A : SL(2,F)) (ha : A ∈ specialO Q) :
    (A 0 0)^2 * Q e₀ + A 0 0 * A 1 0 * polar Q e₀ e₁ + (A 1 0)^2 * Q e₁ = Q e₀ ∧
    (A 0 1)^2 * Q e₀ + A 0 1 * A 1 1 * polar Q e₀ e₁ + (A 1 1)^2 * Q e₁ = Q e₁ := by
  have hf (i : Fin 2) : Q (A.val.col i) = Q (Pi.single i 1) := by
    rw [← Matrix.mulVec_single_one]
    exact ha _ 0
  exact ⟨(form_two Q (A.val.col 0)).symm.trans (hf 0),(form_two Q (A.val.col 1)).symm.trans (hf 1)⟩

lemma square_shape (h : Nonsingular Q) (A : specialO Q) :
    ∃ r s : F, A.val.val^2 = r • (1 : Matrix (Fin 2) (Fin 2) F) +
      s • !![0,-Q e₁;Q e₀,polar Q e₀ e₁] := by
  obtain ⟨ha,hb⟩ := form_cols Q A.val A.property
  have he := form_cols Q A.val⁻¹ ((specialO Q).inv_mem A.property)
  rw [SpecialLinearGroup.SL2_inv_expl] at he
  have hd := (det_fin_two A.val.val).symm.trans A.val.property
  have hx := binary_square (form_first Q h) hd ha hb he.1 he.2
  rwa [← Matrix.eta_fin_two] at hx

end Two

def SquaresCommute (G : Type) [Group G] : Prop := ∀ x y : G, Commute (x^2) (y^2)

lemma binary (Q : QuadraticForm F (Fin 2 → F)) (h : Nonsingular Q) :
    SquaresCommute (specialO Q) := by
  intro A B
  have he : Commute (A.val.val ^ 2) (B.val.val ^ 2) := by
    obtain ⟨a,b,ha⟩ := square_shape Q h A
    obtain ⟨c,d,hb⟩ := square_shape Q h B
    rw [ha,hb]
    exact ((Commute.one_left _).smul_left a).add_left
      (((Commute.one_right _).smul_right c).add_right
        ((Commute.refl _).smul_right d) |>.smul_left b)
  change A^2 * B^2 = B^2 * A^2
  apply Subtype.ext
  apply Subtype.ext
  rw [pow_two,pow_two] at he ⊢
  exact he.eq

variable {G H : Type} [Group G] [Group H]

lemma SquaresCommute.subgroup (h : SquaresCommute G) (K : Subgroup G) : SquaresCommute K := by
  intro x y
  exact Subtype.ext (h x.val y.val).eq

lemma SquaresCommute.surjective (h : SquaresCommute G) (f : G →* H) (hf : Function.Surjective f) :
    SquaresCommute H := by
  intro x y
  obtain ⟨a,rfl⟩ := hf x
  obtain ⟨b,rfl⟩ := hf y
  rw [← map_pow,← map_pow]
  exact (h a b).map f

lemma SquaresCommute.simple [IsSimpleGroup G] (h : SquaresCommute G) : IsMulCommutative G := by
  let K := Subgroup.closure (Set.range (fun x : G => x^2))
  have hk : IsMulCommutative K := by
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    exact h x y
  have hs (x : G) : x^2 ∈ K := subset_closure (Set.mem_range_self x)
  have he : _root_.commutator G ≤ K := by
    rw [_root_.commutator_def,commutator_le]
    intro x _ y _
    rw [show ⁅x,y⁆ = x^2 * (x⁻¹*y)^2 * (y⁻¹)^2 by simp only [commutatorElement_def,pow_two]; group]
    exact K.mul_mem (K.mul_mem (hs x) (hs _)) (hs _)
  rcases Normal.eq_bot_or_eq_top (_root_.commutator G) with hc|hc
  · exact (commutator_eq_bot_iff G).mp hc
  rw [hc] at he
  rw [isMulCommutative_iff]
  intro x y
  exact congrArg Subtype.val ((isMulCommutative_iff.mp hk)
    ⟨x,he (mem_top _)⟩ ⟨y,he (mem_top _)⟩)

variable {m : Type} [Fintype m] [DecidableEq m] {Q : QuadraticForm F (m → F)}

theorem binary_or_less (hq : Nonsingular Q) (hm : Fintype.card m ≤ 2) :
    SquaresCommute (specialO Q) := by
  rcases hm.eq_or_lt with h|h
  · let e : (Fin 2 → F) ≃ₗ[F] (m → F) := LinearEquiv.ofFinrankEq _ _ (by
      rw [finrank_pi,finrank_pi,Fintype.card_fin,h])
    let q := Q.comp e.toLinearMap
    have he : Nonsingular q := by
      intro x hx hy
      apply e.injective
      rw [_root_.map_zero]
      apply hq _ hx
      intro y
      obtain ⟨z,rfl⟩ := e.surjective y
      have hp := hy z
      unfold q at hp
      rw [QuadraticMap.polarBilin_comp] at hp
      exact hp
    let f : specialO q ≃* specialO Q :=
      preservingEquiv (P := fun x _ => q x) (Q := fun x _ => Q x) e (fun _ _ => rfl)
    exact (binary q he).surjective f.toMonoidHom f.surjective
  let _ : Subsingleton m := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  intro x y
  exact Subsingleton.elim _ _

end LogRank.ClassicalDegree
