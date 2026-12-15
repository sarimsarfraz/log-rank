module

public import LogRank.Sections.Extension

/-!
# Two quotient estimates imply one for the extension
-/

@[expose] public section
namespace LogRank.Sections.Small
open Subgroup
open scoped Classical

variable {D P : Type} [Group D] [Group P] {B : ℝ}

/-- Bound sections of D/T by first passing through the quotient induced
by q and then restricting to the kernel of q. -/
theorem quotient_extension (q : D →* P) (_hq : Function.Surjective q) (T : Subgroup D)
    [T.Normal] [(T.map q).Normal] (hker : Small (q.ker ⧸ T.subgroupOf q.ker) B)
    (hquot : Small (P ⧸ T.map q) B) : Small (D ⧸ T) B := by
  let p := QuotientGroup.mk' T
  let v := QuotientGroup.map T (T.map q) q (Subgroup.map_le_iff_le_comap.mp le_rfl)
  apply extension v _ hquot
  let i := (p.comp q.ker.subtype).codRestrict v.ker fun x => by
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,Subgroup.subtype_apply]
    change v (↑(x:D)) = _
    rw [QuotientGroup.map_mk,MonoidHom.mem_ker.mp x.property]
    exact map_one (QuotientGroup.mk' (T.map q))
  have hi : T.subgroupOf q.ker ≤ i.ker := fun x hx =>
    MonoidHom.mem_ker.mpr (Subtype.ext ((QuotientGroup.eq_one_iff (x:D)).mpr hx))
  apply hker.of_surjective (QuotientGroup.lift _ i hi)
  intro y
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective T y.val
  have hv : v (↑x) = 1 := (congrArg v hx).trans (MonoidHom.mem_ker.mp y.property)
  rw [QuotientGroup.map_mk,QuotientGroup.eq_one_iff] at hv
  obtain ⟨z,hz,he⟩ := Subgroup.mem_map.mp hv
  have h₁ : x * z⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  refine ⟨↑(⟨x * z⁻¹,h₁⟩ : q.ker),?_⟩
  rw [QuotientGroup.lift_mk']
  apply Subtype.ext
  change p (x * z⁻¹) = y.val
  rw [map_mul,map_inv,show p z = 1 from (QuotientGroup.eq_one_iff _).mpr hz,
    inv_one,mul_one,hx]

end LogRank.Sections.Small
