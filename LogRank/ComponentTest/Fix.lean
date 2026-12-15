module

public import LogRank.Sections.Component
public import LogRank.Interaction.Clifford.Inertia
public import LogRank.Interaction.Tensor.Cosets

/-!
# Fixed matrices, perfect quotients, and normal closure
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentTest
open GroupEntropy Interaction Interaction.Tensor Interaction.Clifford Finset Subgroup
open scoped Classical Matrix ComplexConjugate commutatorElement

variable {G Q ι κ A : Type} [Group G] [Group Q]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {φ : G →* Q} {K : Subgroup G} {L : Subgroup Q} {U : URep G ι} {V : URep G κ}

lemma action_one (U : URep G ι) (V : URep G κ) (M : Matrix ι κ ℂ) :
    U.act V 1 M = M := by simp [URep.act_apply]

def fixes (U : URep G ι) (V : URep G κ) (M : Matrix ι κ ℂ) : Subgroup G where
  carrier := {g | U.act V g M = M}
  one_mem' := action_one _ _ _
  mul_mem' {g h} hg hh := by
    change U.act V (g*h) M = M
    rw [URep.act_mul,show U.act V h M = M from hh]
    exact hg
  inv_mem' {g} hg := by
    change U.act V g⁻¹ M = M
    exact (congrArg (U.act V g⁻¹) (show U.act V g M = M from hg).symm).trans
      (by rw [← URep.act_mul,inv_mul_cancel,action_one])

lemma mem_fixes {g : G} {M : Matrix ι κ ℂ} :
    g ∈ fixes U V M ↔ U.act V g M = M := Iff.rfl

lemma inter_iff {M : Matrix ι κ ℂ} :
    M ∈ (U.restrict K).inter (V.restrict K) ↔ K ≤ fixes U V M := by
  rw [URep.act_fixed]
  exact ⟨fun h _ hg => h ⟨_,hg⟩,fun h g => h g.property⟩

lemma act_inter [K.Normal] {M : Matrix ι κ ℂ} (hM : M ∈ (U.restrict K).inter (V.restrict K))
    (g : G) : U.act V g M ∈ (U.restrict K).inter (V.restrict K) := by
  rw [inter_iff]
  intro x hx
  have h := mem_fixes.mp ((inter_iff.mp hM) (Normal.conj_mem' ‹K.Normal› x hx g))
  rw [mem_fixes,← URep.act_mul,show x*g = g * (g⁻¹*x*g) by group,URep.act_mul,h]

/-- On a perfect quotient it is enough to prove that the actions commute
on an individual vector. -/
lemma perfect_fixed (hφ : Function.Surjective φ) (hp : ⁅L,L⁆ = L) {M : Matrix ι κ ℂ}
    (hM : M ∈ (U.restrict φ.ker).inter (V.restrict φ.ker))
    (hc : ∀ g ∈ L.comap φ, ∀ k ∈ L.comap φ, U.act V g (U.act V k M) = U.act V k (U.act V g M)) :
    M ∈ (U.restrict (L.comap φ)).inter (V.restrict (L.comap φ)) := by
  let N := L.comap φ
  have hd : ⁅N,N⁆ ≤ fixes U V M := by
    rw [commutator_le]
    intro g hg k hk
    rw [mem_fixes,commutatorElement_def, mul_assoc (g*k),URep.act_mul,URep.act_mul _ _ g⁻¹,
      hc _ (N.inv_mem hg) _ (N.inv_mem hk),← URep.act_mul,← URep.act_mul]
    rw [show g*k*k⁻¹*g⁻¹ = 1 by group,action_one]
  have hm := Subgroup.map_mono (f := φ) hd
  rw [map_commutator,show N.map φ = L from map_comap_eq_self_of_surjective hφ L,hp] at hm
  rw [inter_iff,← comap_map_eq_self (inter_iff.mp hM)]
  exact comap_mono hm

lemma perfect_line (hφ : Function.Surjective φ) (hp : ⁅L,L⁆ = L) {M : Matrix ι κ ℂ}
    (hM : M ∈ (U.restrict φ.ker).inter (V.restrict φ.ker))
    (hc : ∀ g ∈ L.comap φ, ∃ c : ℂ, U.act V g M = c • M) :
    M ∈ (U.restrict (L.comap φ)).inter (V.restrict (L.comap φ)) := by
  apply perfect_fixed hφ hp hM
  intro g hg k hk
  obtain ⟨c,hg'⟩ := hc g hg
  obtain ⟨d,hk'⟩ := hc k hk
  rw [hg',hk',map_smul,map_smul,hg',hk',smul_smul,smul_smul,mul_comm]

def fixesInter (U : URep G ι) (V : URep G κ) (K : Subgroup G) : Subgroup G :=
  ⨅ M : ↥((U.restrict K).inter (V.restrict K)), fixes U V M.val

lemma mem_fixesInter {g : G} :
    g ∈ fixesInter U V K ↔ ∀ M ∈ (U.restrict K).inter (V.restrict K), U.act V g M = M := by
  rw [fixesInter,Subgroup.mem_iInf]
  exact ⟨fun h _ hM => h ⟨_,hM⟩,fun h M => h _ M.property⟩

lemma fixesInter_normal [K.Normal] : (fixesInter U V K).Normal := by
  refine ⟨fun x hx g => mem_fixesInter.mpr fun M hM => ?_⟩
  rw [URep.act_mul,URep.act_mul,(mem_fixesInter.mp hx _ (act_inter hM g⁻¹)),
    ← URep.act_mul,mul_inv_cancel,action_one]

lemma fixesInter_le_iff {N : Subgroup G} : N ≤ fixesInter U V K ↔
    (U.restrict K).inter (V.restrict K) ≤ (U.restrict N).inter (V.restrict N) := by
  constructor
  · intro h M hM
    rw [inter_iff]
    exact fun g hg => mem_fixesInter.mp (h hg) M hM
  · intro h g hg
    exact mem_fixesInter.mpr fun _ hM => inter_iff.mp (h hM) hg

lemma orbit_transfer [Finite Q] (hφ : Function.Surjective φ)
    (hle : (U.restrict φ.ker).inter (V.restrict φ.ker) ≤
      (U.restrict (L.comap φ)).inter (V.restrict (L.comap φ))) :
    (U.restrict φ.ker).inter (V.restrict φ.ker) ≤
      (U.restrict ((Sections.Joined (Sections.orbit L)).comap φ)).inter
        (V.restrict ((Sections.Joined (Sections.orbit L)).comap φ)) := by
  let S := fixesInter U V φ.ker
  have hs : φ.ker ≤ S := fixesInter_le_iff.mpr le_rfl
  have : (S.map φ).Normal := (fixesInter_normal (U := U) (V := V) (K := φ.ker)).map φ hφ
  have hm := Subgroup.map_mono (f := φ) (fixesInter_le_iff.mpr hle)
  rw [map_comap_eq_self_of_surjective hφ L] at hm
  apply fixesInter_le_iff.mp
  change _ ≤ S
  rw [← comap_map_eq_self hs]
  exact comap_mono (Sections.orbit_le hm)

end LogRank.ComponentTest
