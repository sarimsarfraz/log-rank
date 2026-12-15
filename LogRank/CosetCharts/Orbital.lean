module

public import LogRank.CosetCharts.Obstruction
public import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# A local permutation action controls the point stabilizer
-/

@[expose] public section
noncomputable section
namespace LogRank.CosetCharts
open Subgroup Chief MulAction Real
open scoped Classical

variable {G Q X : Type} [Group G] [Group Q] {B : ℝ}

variable [MulAction G X]

/-- Elements preserving a predicate after all left translations from x.
In a finite group forward preservation implies backward preservation. -/
def forward (G : Type) [Group G] [Finite G] [MulAction G X] (x : X) (P : X → Prop) :
    Subgroup G where
  carrier := {g | ∀ t : G, P (t • x) → P ((t*g) • x)}
  one_mem' t ht := by simpa only [mul_one]
  mul_mem' {g h} hg hh t ht := by
    rw [← mul_assoc]
    exact hh _ (hg t ht)
  inv_mem' {g} hg t ht := by
    have hp (n : ℕ) : P ((t*g^n) • x) := by
      induction n with
      | zero => simpa only [pow_zero,mul_one]
      | succ n ih =>
        rw [pow_succ,← mul_assoc]
        exact hg _ ih
    have he : g^(orderOf g - 1) = g⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one]
    rw [← he]
    exact hp _

/-- A single directed orbital connects a finite primitive action. -/
lemma orbital [Finite G] [IsPreprimitive G X] {x y : X} (hxy : x ≠ y)
    {P : X → Prop} (hx : P x) (hm : ∀ t : G, P (t • x) → P (t • y)) : ∀ z, P z := by
  have : Nontrivial X := ⟨x,y,hxy⟩
  let F := forward G x P
  have hle : stabilizer G x ≤ F := by
    intro g hg t ht
    rw [mul_smul,mem_stabilizer_iff.mp hg]
    exact ht
  obtain ⟨g,hg⟩ := exists_smul_eq G x y
  have ha : g ∈ F := by
    intro t ht
    rw [mul_smul,hg]
    exact hm t ht
  have hlt : stabilizer G x < F :=
    lt_of_le_not_ge hle (fun h => hxy ((mem_stabilizer_iff.mp (h ha)).symm.trans hg))
  have hf := (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x).2 _ hlt
  intro z
  obtain ⟨k,rfl⟩ := exists_smul_eq G x z
  have hk : k ∈ F := hf.symm ▸ mem_top _
  simpa only [one_mul] using hk 1 (by simpa only [one_smul])

/-- Conjugate the stabilizer of x and g•x into the stabilizer of x and g⁻¹•x. -/
def transport (x : X) (g : G) :
    stabilizer (stabilizer G x) (g • x) →* stabilizer (stabilizer G x) (g⁻¹ • x) where
  toFun u := by
    have hu : u.val.val • (g • x) = g • x := u.property
    have hx : u.val.val • x = x := u.val.property
    refine ⟨⟨g⁻¹ * u.val.val * g,?_⟩,?_⟩
    · rw [mem_stabilizer_iff,mul_smul,mul_smul,hu,inv_smul_smul]
    · change (g⁻¹ * u.val.val * g) • (g⁻¹ • x) = _
      rw [mul_smul,smul_inv_smul,mul_smul,hx]
  map_one' := Subtype.ext (Subtype.ext (by change g⁻¹ * 1 * g = 1; simp))
  map_mul' u v := Subtype.ext (Subtype.ext (by
    change g⁻¹ * (u.val.val*v.val.val) * g =
      (g⁻¹ * u.val.val * g) * (g⁻¹ * v.val.val * g)
    simp only [mul_assoc,mul_inv_cancel_left]))

theorem transport_surjective (x : X) (g : G) : Function.Surjective (transport x g) := by
  intro v
  have hv : v.val.val • (g⁻¹ • x) = g⁻¹ • x := v.property
  have hx : v.val.val • x = x := v.val.property
  refine ⟨⟨⟨g * v.val.val * g⁻¹,?_⟩,?_⟩,?_⟩
  · rw [mem_stabilizer_iff,mul_smul,mul_smul,hv,smul_inv_smul]
  · change (g * v.val.val * g⁻¹) • (g • x) = _
    rw [mul_smul,inv_smul_smul,mul_smul,hx]
  · apply Subtype.ext
    apply Subtype.ext
    change g⁻¹ * (g * v.val.val * g⁻¹) * g = v.val.val
    rw [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]

variable [Finite G] [FaithfulSMul G X] [IsPreprimitive G X]

/-- A transitive local quotient controlling one neighbor suffices. The
hypothesis on images of two-point stabilizers accounts for all transports
to points further away. -/
theorem point_profile {x y : X} (hxy : x ≠ y) (p : stabilizer G x →* Q)
    (hk : ∀ u : stabilizer G x, p u = 1 → (u:G) • y = y)
    (hq : ∀ z : X, Profile ((stabilizer (stabilizer G x) z).map p) B) :
    Profile (stabilizer G x) B := by
  by_contra h
  obtain ⟨U,hU,hu⟩ := obstruction h
  let P : X → Prop := fun z => ∀ u : U, u.val.val • z = z
  have hx : P x := fun u => u.val.property
  have hf (t : G) (ht : P (t • x)) : P (t • y) := by
    let K := stabilizer (stabilizer G x) (t • x)
    let L := stabilizer (stabilizer G x) (t⁻¹ • x)
    have hUK : U ≤ K := fun a ha => ht ⟨a,ha⟩
    let f := (p.subgroupMap L).comp (transport x t)
    have hs : Function.Surjective f :=
      (p.subgroupMap_surjective L).comp (transport_surjective x t)
    intro u
    let v := transport x t (inclusion hUK u)
    have hm : p v.val = 1 :=
      congrArg Subtype.val (hu K hUK _ f hs (hq (t⁻¹ • x)) u)
    have he : (t⁻¹ * u.val.val * t) • y = y := hk v.val hm
    rw [mul_smul,mul_smul] at he
    exact (inv_smul_eq_iff.mp he)
  have hall : ∀ z, P z := orbital hxy hx hf
  have he : U = ⊥ := by
    apply bot_unique
    intro u h
    exact mem_bot.mpr (Subtype.ext (eq_of_smul_eq_smul (α := X)
      fun z => (hall z ⟨u,h⟩).trans (one_smul G z).symm))
  rw [he] at hU
  exact hU (Profile.of_small Sections.Small.solvable)

variable [Finite X]

/-- The entire stabilizer inherits a profile from a quotient that sees one
other point. A single low-index correction suffices, even when the orbital
graph has large diameter. -/
theorem point_profile_of_quotient {x y : X} (hxy : x ≠ y) (p : stabilizer G x →* Q)
    (hp : Function.Surjective p) (hk : ∀ u : stabilizer G x, p u = 1 → (u:G) • y = y)
    (hq : Profile Q B) :
    Profile (stabilizer G x) (max B (10^4 * (1 + log (Nat.card X:ℝ))^2)) := by
  have : Finite Q := Finite.of_surjective p hp
  apply point_profile hxy p hk
  intro z
  apply hq.low_index_sharp
  refine (Nat.le_of_dvd index_pos (Subgroup.index_map_dvd _ hp)).trans ?_
  rw [index_stabilizer]
  exact Set.ncard_le_card _

omit [Finite G] [Finite X] [FaithfulSMul G X] [IsPreprimitive G X] in
/-- The faithful image on a single orbit of the point stabilizer. -/
abbrev localGroup (G : Type) [Group G] [MulAction G X] (x y : X) :=
  (toPermHom (stabilizer G x) ↥(orbit (stabilizer G x) y)).range

omit [Finite G] [Finite X] [FaithfulSMul G X] [IsPreprimitive G X] in
lemma kernel_fixes (x y : X) (u : stabilizer G x)
    (h : (toPermHom (stabilizer G x) ↥(orbit (stabilizer G x) y)).rangeRestrict u = 1) :
    (u:G) • y = y := by
  let v : ↥(orbit (stabilizer G x) y) := ⟨y,mem_orbit_self y⟩
  have he : toPermHom (stabilizer G x) ↥(orbit (stabilizer G x) y) u = 1 :=
    congrArg Subtype.val h
  exact congrArg Subtype.val (DFunLike.congr_fun he v)

theorem point_profile_of_orbit {x y : X} (hxy : x ≠ y) (h : Profile (localGroup G x y) B) :
    Profile (stabilizer G x) (max B (10^4 * (1 + log (Nat.card X:ℝ))^2)) :=
  point_profile_of_quotient hxy _ (MonoidHom.rangeRestrict_surjective _) (kernel_fixes x y) h

omit [Finite X] in
theorem point_profile_of_small {x y : X} (hxy : x ≠ y) (h : Sections.Small (localGroup G x y) B) :
    Profile (stabilizer G x) B :=
  point_profile hxy _ (kernel_fixes x y) (fun _ => Profile.of_small (h.subgroup _))

theorem point_profile_of_size (G : Type) [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] [IsPreprimitive G X] {x y : X} (hxy : x ≠ y) :
    Profile (stabilizer G x) (log (Nat.factorial (orbit (stabilizer G x) y).ncard : ℝ)) := by
  let Ω := ↥(orbit (stabilizer G x) y)
  let _ := Fintype.ofFinite Ω
  apply point_profile_of_small hxy
  apply Sections.Small.subgroup (G := Equiv.Perm Ω)
  apply Sections.Small.of_order
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,← Nat.card_eq_fintype_card]
  exact le_of_eq (by rw [show Nat.card Ω = (orbit (stabilizer G x) y).ncard from
    Nat.card_coe_set_eq _])

#print axioms point_profile_of_orbit
#print axioms point_profile_of_size

end LogRank.CosetCharts
