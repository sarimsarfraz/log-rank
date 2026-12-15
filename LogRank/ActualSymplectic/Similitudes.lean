module

public import LogRank.ActualSymplectic.Spec
public import LogRank.ActualSymplectic.Factors

/-!
# The multiplier map on finite symplectic similitudes
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

open scoped MatrixGroups

variable {A C : GL (n ⊕ n) F} {u v : Fˣ}

lemma scales_one : Scales (1 : GL (n ⊕ n) F) 1 := by simp [Scales]

lemma scales_iff : Scales A 1 ↔ A.val ∈ symplecticGroup n F := by
  simp [Scales,SymplecticGroup.mem_iff]

lemma Scales.mul (ha : Scales A u) (hc : Scales C v) : Scales (A*C) (u*v) := by
  unfold Scales at *
  rw [Units.val_mul,Units.val_mul,transpose_mul,mul_assoc,mul_assoc,← mul_assoc C.val,
    ← mul_assoc (C.val * J n F),hc,Matrix.smul_mul,Matrix.mul_smul,← mul_assoc,ha,
    smul_smul,mul_comm]

lemma Scales.inv (ha : Scales A u) : Scales A⁻¹ u⁻¹ := by
  unfold Scales at *
  have hh := congrArg (fun M => (A⁻¹).val * M * (A⁻¹).valᵀ) ha
  change (A⁻¹).val * (A.val * J n F * A.valᵀ) * (A⁻¹).valᵀ = _ at hh
  rw [← mul_assoc,← mul_assoc,Units.inv_mul,one_mul,mul_assoc,← transpose_mul,Units.inv_mul,
    transpose_one,mul_one,Matrix.mul_smul,Matrix.smul_mul] at hh
  calc
    _ = ((u⁻¹).val * u.val) • ((A⁻¹).val * J n F * (A⁻¹).valᵀ) := by
      rw [Units.inv_mul,one_smul]
    _ = _ := by rw [← smul_smul,← hh]

def embed (n F : Type) [Fintype n] [DecidableEq n] [Field F] :
    symplecticGroup n F →* GL (n ⊕ n) F :=
  (symplecticGroup n F).subtype.toHomUnits

lemma scales_embed (x : symplecticGroup n F) : Scales (embed n F x) 1 :=
  scales_iff.mpr x.property

lemma embed_injective : Function.Injective (embed n F) :=
  fun _ _ h => Subtype.ext (congrArg Units.val h)

/-- Concrete symplectic similitudes in the general linear group. -/
def GSp (n F : Type) [Fintype n] [DecidableEq n] [Field F] : Subgroup (GL (n ⊕ n) F) where
  carrier := {A | ∃ t, Scales A t}
  one_mem' := ⟨1,scales_one⟩
  mul_mem' := fun ⟨_,ha⟩ ⟨_,hc⟩ => ⟨_,ha.mul hc⟩
  inv_mem' := fun ⟨_,ha⟩ => ⟨_,ha.inv⟩

lemma interval_GSp : Interval (GSp n F) := ⟨fun _ h => ⟨1,h⟩,fun _ h => h⟩

lemma interval_embed : Interval (embed n F).range := by
  constructor
  · intro A h
    exact ⟨⟨A.val,scales_iff.mp h⟩,Units.ext rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨1,scales_embed x⟩

/-- Keep the multiplier as part of the group to cover the empty index type,
where it need not be unique. -/
def graph (H : Subgroup (GL (n ⊕ n) F)) : Subgroup (H × Fˣ) where
  carrier := {p | Scales p.1.val p.2}
  one_mem' := scales_one
  mul_mem' := fun ha hc => Scales.mul ha hc
  inv_mem' := fun ha => Scales.inv ha

variable {H : Subgroup (GL (n ⊕ n) F)}

def multiplier (H : Subgroup (GL (n ⊕ n) F)) : graph H →* Fˣ :=
  (MonoidHom.snd _ _).comp (graph H).subtype

def liftSp (h : Interval H) : symplecticGroup n F →* (multiplier H).ker where
  toFun x := ⟨⟨(⟨embed n F x,h.1 _ (scales_embed x)⟩,1),scales_embed x⟩,rfl⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (map_one (embed n F))) rfl
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (map_mul (embed n F) x y)) (one_mul (1:Fˣ)).symm

lemma liftSp_surjective (h : Interval H) : Function.Surjective (liftSp h) := by
  rintro ⟨⟨⟨⟨A,hA⟩,t⟩,ht⟩,hk⟩
  change t = 1 at hk
  subst t
  refine ⟨⟨A.val,scales_iff.mp ht⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (Units.ext rfl)) rfl

theorem listed_interval [Finite F] (h : Interval H) : OnFactors H ListedFactor := by
  have hg : OnFactors (graph H) ListedFactor := by
    refine OnFactors.extension (multiplier H).rangeRestrict
      (multiplier H).rangeRestrict_surjective ?_ OnFactors.of_solvable
    rw [MonoidHom.ker_rangeRestrict]
    exact (listed_sp n F).of_surjective (liftSp h) (liftSp_surjective h)
  refine hg.of_surjective ((MonoidHom.fst _ _).comp (graph H).subtype) ?_
  intro A
  obtain ⟨t,ht⟩ := h.2 A.val A.property
  exact ⟨⟨(A,t),ht⟩,rfl⟩

theorem listed_gsp (n F : Type) [Fintype n] [DecidableEq n] [Field F] [Finite F] :
    OnFactors (GSp n F) ListedFactor := listed_interval interval_GSp

#print axioms listed_interval
#print axioms listed_gsp

end LogRank.ActualSymplectic
