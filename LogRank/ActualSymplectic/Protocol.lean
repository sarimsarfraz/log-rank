module

public import LogRank.ActualSymplectic.Similitudes
public import LogRank.ActualLinear.Protocol

/-!
# Rank-only protocols for the symplectic families and mixed products
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

open ActualLinear
open scoped MatrixGroups

variable {G : Type} [Group G]

theorem Packet.listed (h : Packet G) : OnFactors G ListedFactor := by
  rcases h with h|⟨n,F,_,_,_,_,H,hH,p,hp⟩
  · exact h.listed
  exact (listed_interval hH).of_surjective p hp

theorem Packet.structural (h : Packet G) : OnFactors G StructuralFactor :=
  ActualLinear.structural h.listed

theorem Packet.image {S : Type} [Group S] (h : Packet G)
    (p : G →* S) (hp : Function.Surjective p) : Packet S := by
  rcases h with h|⟨n,F,_,_,_,_,H,hH,f,hf⟩
  · exact Or.inl (h.image p hp)
  exact Or.inr ⟨n,F,inferInstance,inferInstance,inferInstance,inferInstance,H,hH,p.comp f,
    hp.comp hf⟩

theorem Packet.protocol (h : Packet G) : RankBound G :=
  fun f => listed_two_thirds G h.listed f

theorem series_listed [Finite G] (h : SeriesWith (Layer Packet) G) : OnFactors G ListedFactor :=
  h.factors fun _ _ _ t => t.factors fun _ _ _ u => u.listed

theorem series_structural [Finite G] (h : SeriesWith (Layer Packet) G) :
    OnFactors G StructuralFactor := ActualLinear.structural (series_listed h)

theorem product_two_thirds : ProductTwoThirds := by
  intro I _ S _ _ h _ f
  exact listed_two_thirds _ (OnFactors.pi S (fun i => (h i).listed)) f

theorem series_two_thirds : SeriesTwoThirds := by
  intro G _ _ h _ f
  exact listed_two_thirds _ (series_listed h) f

variable (n F : Type) [Fintype n] [DecidableEq n] [Field F] [Finite F]

theorem factors_sp : OnFactors (symplecticGroup n F) StructuralFactor :=
  ActualLinear.structural (listed_sp n F)

theorem factors_psp : OnFactors (PSp n F) StructuralFactor :=
  ActualLinear.structural (listed_psp n F)

theorem factors_gsp : OnFactors (GSp n F) StructuralFactor :=
  ActualLinear.structural (listed_gsp n F)

theorem Packet.sp : Packet (symplecticGroup n F) := by
  let e := (MulEquiv.ofBijective (embed n F).rangeRestrict
    ⟨fun _ _ h => embed_injective (congrArg Subtype.val h),
      (embed n F).rangeRestrict_surjective⟩).symm
  exact Or.inr ⟨n,F,inferInstance,inferInstance,inferInstance,inferInstance,
    (embed n F).range,interval_embed,e.toMonoidHom,e.surjective⟩

theorem Packet.psp : Packet (PSp n F) :=
  (Packet.sp n F).image (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

theorem Packet.interval {H : Subgroup (GL (n ⊕ n) F)} (h : Interval H) : Packet H :=
  Or.inr ⟨n,F,inferInstance,inferInstance,inferInstance,inferInstance,H,h,MonoidHom.id _,
    Function.surjective_id⟩

theorem Packet.gsp : Packet (GSp n F) := Packet.interval n F interval_GSp

theorem symplectic_two_thirds : SymplecticTwoThirds := by
  intro n F _ _ _ _
  refine ⟨(Packet.sp n F).protocol,(Packet.psp n F).protocol,?_⟩
  intro H h
  have hh := Packet.interval n F h
  exact ⟨hh.protocol,(hh.image (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)).protocol⟩

#print axioms factors_sp
#print axioms factors_psp
#print axioms factors_gsp
#print axioms series_structural
#print axioms product_two_thirds
#print axioms series_two_thirds
#print axioms symplectic_two_thirds

end LogRank.ActualSymplectic
