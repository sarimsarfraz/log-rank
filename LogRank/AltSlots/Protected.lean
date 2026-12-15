module

public import LogRank.AltSlots.Normalizer
public import LogRank.AltSlots.Chain

/-!
# Triviality of the first action away from marked points
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  {b B B' : ℝ} {r : ℕ} (R : Chief.Series G B) (j : ℕ)

/-- The small-section estimate on normalizers and the protection of
earlier factors make the inertia action on a fixed type trivial.
Here the inertia group is computed inside H. -/
theorem fixed_of_protected_in (H : Subgroup G) (hH : R.N j ≤ H)
    (P : Table ((R.N j).subgroupOf H) A) (a : A) (S : Subgroup H)
    (hn : RelativeNormalizer.Bound r b B') (h : Chief.Profile G b)
    (hd : P.dim a ≤ r) (hp : R.Protected j B')
    (ha : Avoids S B') (hk : ∀ i < j, S.map H.subtype ≤ R.K i)
    (hi : S ≤ inertia (action P) a) : Fixed P a S := by
  let e := H.subtype.comp (inertia (action P) a).subtype
  have he : Function.Injective e :=
    H.subtype_injective.comp (inertia (action P) a).subtype_injective
  have hh : R.N j ≤ e.range := by
    intro n hn
    exact ⟨⟨⟨n,hH hn⟩,le_inertia P a (show (⟨n,hH hn⟩ : H) ∈
      (R.N j).subgroupOf H from hn)⟩,rfl⟩
  let u := (Subgroup.subgroupOfEquivOfLe hH).symm
  have hN : Chief.Profile ((R.N j).subgroupOf H) b :=
    (h.subnormal (R.normal j).isSubnormal).of_surjective u.toMonoidHom u.surjective
  obtain ⟨L,hl,hv,hb⟩ := inertia_bound P a hn hN hd
  have hs : ∀ i < j, ∀ s : S, e (Subgroup.inclusion hi s) ∈ R.K i :=
    fun i h s => hk i h (Subgroup.mem_map.mpr ⟨s,s.property,rfl⟩)
  have ht := protected_chain R e (Subgroup.inclusion hi) L he hh hp ha hs hb
  exact fun s n => hv _ (ht s) n

/-- Specialization to layer j in the chief series. -/
theorem fixed_of_protected
    (P : Table ((R.N j).subgroupOf (R.N (j+1))) A) (a : A)
    (S : Subgroup (R.N (j+1)))
    (hn : RelativeNormalizer.Bound r b B') (h : Chief.Profile G b)
    (hd : P.dim a ≤ r) (hp : R.Protected j B')
    (ha : Avoids S B') (hk : S.map (R.N (j+1)).subtype ≤ R.T j)
    (hi : S ≤ inertia (action P) a) : Fixed P a S :=
  fixed_of_protected_in R j _ (R.monotone (Nat.le_succ j)) P a S hn h hd hp ha
    (fun _ hii => hk.trans (R.T_prior hii)) hi

end LogRank.AltSlots
