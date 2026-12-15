module
public import LogRank.AltChart.Free
public import LogRank.AltChart.Price

/-! Computing the unmarked action from a second adaptive record. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

variable (S : Marks I α)

abbrev More := ∀ i, Finset ↥((S i)ᶜ)

def extra (U : More S) : Marks I α :=
  fun i => (U i).map (Function.Embedding.subtype _)

variable {S}

lemma mem_extra {U : More S} (i : I) {x : ↥((S i)ᶜ)} (hx : x ∈ U i) :
    (x : α) ∈ extra S U i := mem_map.mpr ⟨x,hx,rfl⟩

variable {p : T →* Alt I α} {a d : G → T}
    (h : ∀ x, (d x)⁻¹*a x ∈ away p S)

def remainder (x : G) : Free S := project p S ⟨(d x)⁻¹*a x,h x⟩

omit [Group G] in
lemma remainder_apply (x : G) (i : I) (v : ↥((S i)ᶜ)) :
    (((remainder h x i:Perm ↥((S i)ᶜ)) v) : α) =
      (p (d x) i:Perm α)⁻¹ ((p (a x) i:Perm α) v) := by
  unfold remainder
  rw [point_image]
  change ((p ((d x)⁻¹ * a x)) i:Perm α) v.val = _
  rw [map_mul,map_inv]
  rfl

variable [Fintype I]

lemma Tracks.observes (ha : Tracks p a charge) (U : Marks I α) :
    ∃ k : G → T, Reads alphabet (charge U) k ∧ ∀ x y, k x = k y →
      ∀ i v, v ∈ U i → (p (a x) i:Perm α) v = (p (a y) i:Perm α) v := by
  obtain ⟨k,hk,hk'⟩ := ha U
  refine ⟨k,hk,?_⟩
  intro x y e i v hv
  have h₁ := away_fixed (hk' x)
  have h₂ := away_fixed (hk' y)
  rw [map_mul,map_inv,e] at h₁
  rw [map_mul,map_inv] at h₂
  exact (fixes h₁ i v hv).symm.trans (fixes h₂ i v hv)

theorem combined {B : Type} (ha : Tracks p a charge) (hd : Reads alphabet (charge S) d)
    (U : More S) (F : Free S → B) (hF : ∀ g g', (∀ i v, v ∈ U i →
      (g i : Perm ↥((S i)ᶜ)) v = (g' i : Perm ↥((S i)ᶜ)) v) → F g = F g') :
    Reads alphabet (charge S + charge (extra S U)) (fun x => (d x,F (remainder h x))) := by
  obtain ⟨k,hk,ho⟩ := ha.observes (extra S U)
  refine (hd.map₂ hk Prod.mk).of_fiber _ ?_
  intro x y he
  have e₁ : d x = d y := congrArg Prod.fst he
  have e₂ : k x = k y := congrArg Prod.snd he
  refine Prod.ext e₁ (hF _ _ ?_)
  intro i v hv
  apply Subtype.ext
  rw [remainder_apply,remainder_apply,e₁,ho x y e₂ i v (mem_extra i hv)]

end LogRank.AltChart
