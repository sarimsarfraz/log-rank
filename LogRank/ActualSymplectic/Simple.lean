module

public import LogRank.ActualSymplectic.Relations
public import Mathlib.GroupTheory.QuotientGroup.Simple

/-!
# Simplicity outside the three exceptional symplectic parameters
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

abbrev PSp (n F : Type) [Fintype n] [DecidableEq n] [Field F] :=
  symplecticGroup n F ⧸ center (symplecticGroup n F)

theorem not_central {x : Vec n F} (hx : x ≠ 0) :
    T x 1 ∉ center (symplecticGroup n F) := by
  obtain ⟨y,hy⟩ := pair_ne hx
  have hv : B y x ≠ 0 := by rw [B_swap]; exact neg_ne_zero.mpr hy
  intro h
  have he := congrArg (fun g => act g x) (mem_center_iff.mp h (T y 1))
  rw [act_mul,act_mul,T_fixed 1 (B_self x),act_T,act_T,left_eq_add,
    B_add,B_self,B_smul,zero_add,one_mul,one_mul] at he
  exact smul_ne_zero (mul_ne_zero hy hv) hx he

theorem projective_nontrivial [Nonempty n] : Nontrivial (PSp n F) := by
  let x := axis F (Classical.arbitrary n)
  refine ⟨⟨(QuotientGroup.mk (T x 1) : PSp n F),1,fun h => ?_⟩⟩
  exact not_central (axis_nonzero _) ((QuotientGroup.eq_one_iff _).mp h)

variable [Finite F]

lemma four_or_odd (hq : 3 ≤ Nat.card F) : 4 ≤ Nat.card F ∨ (2:F) ≠ 0 := by
  by_cases h : (2:F) = 0
  · left
    let _ := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card] at hq ⊢
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card (s := {0,1}) (t := (univ : Finset F))
      (by simp; omega)
    have ha' : a ≠ 0 ∧ a ≠ 1 := by simpa using ha
    have he : a+1 ≠ 0 := fun h' => ha'.2 (add_right_cancel (h'.trans ((one_add_one_eq_two.trans h).symm)))
    have hm : ({a+1,a,0,1} : Finset F).card = 4 := by simp [ha'.1,ha'.2,he]
    exact hm.symm.le.trans (card_le_univ _)
  exact Or.inr h


/-- The noncentral normal subgroups of a finite symplectic group are the whole group
once the rank and field size avoid the low-parameter exceptions. -/
theorem kernel_dichotomy {Q : Type} [Group Q] (p : symplecticGroup n F →* Q)
    (h : 3 ≤ Fintype.card n ∨ (2 ≤ Fintype.card n ∧ 3 ≤ Nat.card F) ∨ 4 ≤ Nat.card F) :
    p.ker ≤ center (symplecticGroup n F) ∨ p.ker = ⊤ := by
  by_cases hk : p.ker ≤ center (symplecticGroup n F)
  · exact Or.inl hk
  right
  apply generate
  intro x a
  apply MonoidHom.mem_ker.mpr
  rcases h with h|⟨hn,hq⟩|hq
  · exact collapse_three p hk h x a
  · rcases four_or_odd hq with h4|ho
    · exact collapse_field p hk h4 x a
    · exact collapse_odd p hk hn ho x a
  exact collapse_field p hk hq x a

/-- Simplicity of the projective symplectic group for finite fields, including
fields of characteristic two and odd prime powers. -/
theorem psp_simple [Nonempty n]
    (h : 3 ≤ Fintype.card n ∨ (2 ≤ Fintype.card n ∧ 3 ≤ Nat.card F) ∨ 4 ≤ Nat.card F) :
    IsSimpleGroup (PSp n F) := by
  have : Nontrivial (PSp n F) := projective_nontrivial
  constructor
  intro N hN
  let q := QuotientGroup.mk' (center (symplecticGroup n F))
  let p := (QuotientGroup.mk' N).comp q
  rcases kernel_dichotomy p h with hk|hk
  · left
    apply bot_unique
    intro u hu
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center (symplecticGroup n F)) u
    have hg : g ∈ p.ker := (QuotientGroup.eq_one_iff (N := N) (q g)).mpr hu
    exact mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr (hk hg))
  · right
    apply top_unique
    intro u _
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center (symplecticGroup n F)) u
    have hg : g ∈ p.ker := by rw [hk]; exact mem_top _
    exact (QuotientGroup.eq_one_iff _).mp (show p g = 1 from MonoidHom.mem_ker.mp hg)

#print axioms kernel_dichotomy
#print axioms psp_simple

end LogRank.ActualSymplectic
