module
public import LogRank.Chief.Series

/-!
# Simple sections of the common complement

At each selected level the intersection with C stays unchanged.
At an unselected level its image lies in the small quotient and
the kernel embeds in the intersection from the preceding level.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G : Type} [Group G] {B : ℝ}

namespace Series
variable (S : Series G B)

def cut (i : ℕ) : Subgroup G := S.C ⊓ S.N i

lemma cut_large {i : ℕ} (hi : i < S.depth) (hl : S.large i) : S.cut (i+1) = S.cut i := by
  apply le_antisymm _ (inf_le_inf_left _ (S.monotone (Nat.le_succ i)))
  exact fun x hx => ⟨hx.1,S.separate i hi hl ⟨hx.2,S.mem_C.mp hx.1 i hi hl⟩⟩

def onCut (i : ℕ) : S.cut (i+1) →* S.Q i :=
  (S.p i).comp (inclusion inf_le_right)

lemma onCut_ker (i : ℕ) (x : S.cut (i+1)) : S.onCut i x = 1 ↔ (x:G) ∈ S.N i :=
  S.ker i ⟨x,x.property.2⟩

lemma onCut_onto {i : ℕ} (hi : ¬ S.large i) : Function.Surjective (S.onCut i) := by
  intro q
  obtain ⟨x,hx⟩ := S.surjective i q
  obtain ⟨y,hy,h⟩ := S.adjust_small hi x.property
  let z : S.N (i+1) := ⟨y,S.monotone (Nat.le_succ i) hy⟩
  refine ⟨⟨x*z,⟨h,(x*z).property⟩⟩,?_⟩
  change S.p i (x*z) = q
  rw [map_mul,hx,(S.ker i z).mpr hy,mul_one]

lemma small_cut (i : ℕ) (hi : i ≤ S.depth) : Sections.Small (S.cut i) B := by
  induction i with
  | zero =>
    rw [cut,S.bottom,inf_bot_eq]
    exact Sections.Small.solvable
  | succ i ih =>
    have hp := ih (Nat.le_of_succ_le hi)
    by_cases hl : S.large i
    · rwa [S.cut_large hi hl]
    apply Sections.Small.extension (S.onCut i) _ (S.small i hi hl)
    let f : (S.onCut i).ker →* S.cut i :=
      ((S.cut (i+1)).subtype.comp (S.onCut i).ker.subtype).codRestrict (S.cut i)
        fun x => ⟨x.val.property.1,(S.onCut_ker i x.val).mp x.property⟩
    apply hp.of_injective f
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun x : S.cut i => x.val) hxy))

theorem small_C : Sections.Small S.C B := by
  have h := S.small_cut S.depth le_rfl
  rwa [cut,S.top,inf_top_eq] at h

end Series
end LogRank.Chief
