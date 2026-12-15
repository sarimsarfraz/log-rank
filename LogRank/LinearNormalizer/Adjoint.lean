module
public import LogRank.LinearNormalizer.Scalar
public import LogRank.Sections.Estimate

/-! A faithful degree-square representation of each simple component quotient. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ} {r : ℕ} {B : ℝ}


open Sections

def dual (U : URep D δ) : URep D δ where
  mat := {
    toFun g := (U.mat g⁻¹)ᵀ
    map_one' := by simp
    map_mul' g h := by rw [mul_inv_rev,map_mul,Matrix.transpose_mul] }
  inv g := by
    change (U.mat (g⁻¹)⁻¹)ᵀ = (U.mat g⁻¹)ᵀᴴ
    rw [U.inv g⁻¹,Matrix.conjTranspose_transpose,Matrix.transpose_conjTranspose]

def adjoint (U : URep D δ) := U.tensor (dual U)

omit [Fintype D] [Nonempty δ] in
lemma adjoint_chi (U : URep D δ) (g : D) :
    (adjoint U).chi g = U.chi g * conj (U.chi g) := by
  rw [adjoint,URep.chi_tensor,← U.chi_inv]
  exact congrArg (U.chi g * ·) (Matrix.trace_transpose (U.mat g⁻¹))

omit [Fintype D] in
lemma adjoint_ker (U : URep D δ) (g : D) :
    (adjoint U).mat g = 1 ↔ ∃ z : ℂ, U.mat g = z • 1 := by
  rw [← URep.chi_id_iff,adjoint_chi,adjoint_chi,U.chi_one,map_natCast]
  constructor
  · intro he
    have hn : (Fintype.card δ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨U.chi g / Fintype.card δ,scalar_of_trace ?_ ?_⟩
    · rw [map_div₀,map_natCast,div_mul_div_comm,he,div_self (mul_ne_zero hn hn)]
    rw [U.chi_one,div_mul_cancel₀ _ hn]
  rintro ⟨z,hz⟩
  rw [URep.chi,hz,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,map_mul,map_natCast,
    mul_mul_mul_comm z,scalar_unit hz,one_mul]

def descend (U : URep D δ) (N : Subgroup D) [N.Normal]
    (h : N ≤ U.mat.ker) : URep (D ⧸ N) δ where
  mat := QuotientGroup.lift N U.mat h
  inv g := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N g
    rw [← map_inv]
    exact U.inv x

omit [Fintype D] [Nonempty δ] in
lemma descend_injective (U : URep D δ) (N : Subgroup D) [N.Normal]
    (h : N ≤ U.mat.ker) (h' : U.mat.ker ≤ N) :
    Function.Injective (descend U N h).mat := by
  rw [← MonoidHom.ker_eq_bot_iff,eq_bot_iff]
  intro g hg
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N g
  exact mem_bot.mpr (QuotientGroup.eq_one_iff _ |>.mpr (h' (show x ∈ U.mat.ker from hg)))

variable {C L : Subgroup D} {s : Finset (Subgroup D)}

lemma center_scalar (hp : Primitive U) (hc : Core C s) (hl : L ∈ s)
    (x : L) (hx : x ∈ center L) : ∃ z : ℂ, U.mat x = z • 1 := by
  let N := C ⊔ Joined s
  let _ : N.Normal := hc.product_normal
  let _ := abelian_center N
  exact hp.scalar (N ⊓ centralizer N) ⟨x,hc.center_in_product hl ⟨x,hx,rfl⟩⟩

omit [Fintype D] [Nonempty δ] in
lemma scalar_center (hu : Function.Injective U.mat) (g : D)
    (hg : ∃ z : ℂ, U.mat g = z • 1) : g ∈ center D := by
  obtain ⟨z,hz⟩ := hg
  refine mem_center_iff.mpr fun x => hu ?_
  rw [map_mul,map_mul,hz,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul]

/-- On a perfect component acting faithfully, the kernel of the
conjugation action is exactly its center. -/
theorem component_dichotomy (hd : Dichotomy r B) (hu : Function.Injective U.mat)
    (hr : Fintype.card δ ≤ r) (hp : Primitive U) (hc : Core C s) (hl : L ∈ s) :
    Small (L ⧸ center L) B ∨ ∃ k : ℕ, 7 ≤ k ∧
      Nonempty ((L ⧸ center L) ≃* alternatingGroup (Fin k)) := by
  let V := adjoint (U.restrict L)
  have hk : center L ≤ V.mat.ker := by
    intro x hx
    exact (adjoint_ker _ x).mpr (center_scalar hp hc hl x hx)
  have hk' : V.mat.ker ≤ center L := by
    intro x hx
    have hh := scalar_center (U := U.restrict L)
      (fun _ _ h => Subtype.ext (hu h)) x ((adjoint_ker _ x).mp hx)
    exact hh
  let _ := (hc.components L hl).simple
  refine hd _ _ (hc.components L hl).factor_nonabelian (descend V _ hk)
    (descend_injective _ _ hk hk') ?_
  rw [Fintype.card_prod,sq]
  exact Nat.mul_le_mul hr hr

end LogRank.LinearNormalizer
