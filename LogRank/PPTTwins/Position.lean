module
public import LogRank.PPTTwins.Double

/-! Single-site retention with either choice of copy. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Twin
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {A X I J : Type} {B R S : X → Type}

abbrev branch {Y : Type} (c : Bool) (x : Y × Y) : Y := if c then x.2 else x.1

variable (j : X) (s : S j) (c : Bool)
    (x y : System A (Flagged B) S × System A (Flagged B) S)

lemma value :
    ((joined A B S).symm x).1.2 j (side s c) = ((joined A B S).symm y).1.2 j (side s c) ↔
      (branch c x).2 j s = (branch c y).2 j s := by
  cases c
  · rfl
  · exact (Flags.flip _).injective.eq_iff

variable [DecidableEq X] [∀ k, DecidableEq (S k)]

lemma other :
    ((atSite A (Flagged B) j (side s c)).symm ((joined A B S).symm x).1).2 =
    ((atSite A (Flagged B) j (side s c)).symm ((joined A B S).symm y).1).2 ↔
      ((atSite A (Flagged B) j s).symm (branch c x)).2 =
        ((atSite A (Flagged B) j s).symm (branch c y)).2 ∧
      (branch (!c) x).2 = (branch (!c) y).2 := by
  rw [others_iff,others_iff]
  constructor
  · rintro ⟨hs,hk⟩
    refine ⟨⟨fun t ht => (value j t c x y).mp
      (hs _ fun h => ht ((side_eq _ _ _ _).mp h).1),?_⟩,?_⟩
    · exact fun k h => funext fun t =>
        (value k t c x y).mp (congrFun (hk k h) (side t c))
    · funext k t
      apply (value k t (!c) x y).mp
      by_cases h : k = j
      · subst k
        apply hs
        simp [side_eq]
      · exact congrFun (hk k h) _
  · rintro ⟨⟨hs,hk⟩,hp⟩
    have hb (k : X) (t : S k) (d : Bool) (h : k = j → d = c →
        ∀ (hjk : k = j), hjk ▸ t ≠ s) :
        ((joined A B S).symm x).1.2 k (side t d) = ((joined A B S).symm y).1.2 k (side t d) := by
      apply (value k t d x y).mpr
      by_cases hd : d = c
      · subst d
        by_cases h' : k = j
        · subst k
          exact hs t (h rfl rfl rfl)
        · exact congrFun (hk k h') t
      · have h' : d = !c := by cases c <;> cases d <;> simp_all
        rw [h']
        exact congrFun (congrFun hp k) t
    constructor
    · intro t ht
      cases t with
      | inl t => exact hb j t false fun _ he _ hn => ht ((side_eq t s false c).mpr ⟨hn,he⟩)
      | inr t => exact hb j t true fun _ he _ hn => ht ((side_eq t s true c).mpr ⟨hn,he⟩)
    · intro k h
      funext t
      cases t with
      | inl t => exact hb k t false fun he => (h he).elim
      | inr t => exact hb k t true fun he => (h he).elim

end LogRank.PPT.Twin
