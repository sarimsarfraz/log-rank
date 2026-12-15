module

public import LogRank.AltSlots.NormalizerSpec

/-!
# Passing a bound on simple sections across a common cover
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {Γ D H : Type} [Group Γ] [Group D] [Group H]

theorem factor_through (p : Γ →* D) (hp : Function.Surjective p) (f : Γ →* H)
    (hk : p.ker ≤ f.ker) : ∃ g : D →* H, ∀ x, g (p x) = f x := by
  exact ⟨p.liftOfSurjective hp ⟨f,hk⟩,fun x =>
    p.liftOfRightInverse_comp_apply (Function.surjInv hp)
      (Function.rightInverse_surjInv hp) ⟨f,hk⟩ x⟩

/-- Two quotient maps out of a common group. When the image of the
first kernel is killed, the second quotient above a given normal subgroup
is a quotient of the corresponding first one. -/
lemma small_from_cover {B : ℝ} (p : Γ →* D) (hp : Function.Surjective p)
    (f : Γ →* H) (hf : Function.Surjective f) (C L : Subgroup H) [C.Normal] [L.Normal]
    (T : Subgroup D) [T.Normal] (hL : p.ker.map f ≤ L)
    (hT : T ≤ (C.comap f).map p) (hs : Sections.Small (D ⧸ T) B) :
    Sections.Small (H ⧸ (C ⊔ L)) B := by
  let q := QuotientGroup.mk' (C ⊔ L)
  have hk : p.ker ≤ (q.comp f).ker := by
    intro x hx
    apply (QuotientGroup.eq_one_iff (f x)).mpr
    exact (le_sup_right : L ≤ C ⊔ L) (hL (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩))
  obtain ⟨g,hg⟩ := factor_through p hp (q.comp f) hk
  have ht : T ≤ g.ker := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp (hT hy)
    rw [MonoidHom.mem_ker,hg,MonoidHom.comp_apply]
    exact (QuotientGroup.eq_one_iff (f x)).mpr ((le_sup_left : C ≤ C ⊔ L) hx)
  apply hs.of_surjective (QuotientGroup.lift T g ht)
  intro z
  obtain ⟨x,rfl⟩ := ((QuotientGroup.mk'_surjective (C ⊔ L)).comp hf) z
  exact ⟨↑(p x),(QuotientGroup.lift_mk' T ht (p x)).trans (hg x)⟩

/-- The only homomorphisms to groups with small simple sections are trivial. -/
def Avoids (S : Type) [Group S] (B : ℝ) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], Sections.Small Q B → ∀ f : S →* Q, ∀ s, f s = 1

end LogRank.AltSlots
