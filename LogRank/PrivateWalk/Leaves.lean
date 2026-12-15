module
public import LogRank.PrivateWalk.Book

/-! A common family of trace projections for all Bob inputs. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


namespace Book

def join (F : Book U n) (G : Book A n) (hu : U ⊆ S) (ha : A ⊆ S) : Book S (n+1) where
  sets := F.sets ∪ G.sets
  count := by
    rw [pow_succ,mul_two]
    exact (card_union_le _ _).trans (Nat.add_le_add F.count G.count)
  sub := by
    intro R hR
    rcases mem_union.mp hR with h|h
    · exact (F.sub R h).trans hu
    exact (G.sub R h).trans ha

theorem leaves {f : X → Y → Z} (h : BobProtocol f n) (S : Finset X) :
    ∃ F : Book S n, ∀ y, F.fixes fun x => f x y := by
  induction h generalizing S with
  | leaf v n =>
    exact ⟨base S n,fun _ _ hx => ⟨S,mem_singleton_self _,hx,fun _ _ => rfl⟩⟩
  | alice q g n _ ih =>
    obtain ⟨F,hF⟩ := ih true (S.filter (fun x => q x = true))
    obtain ⟨G,hG⟩ := ih false (S.filter (fun x => q x = false))
    refine ⟨join F G (filter_subset _ _) (filter_subset _ _),?_⟩
    intro y x hx
    dsimp only
    cases he : q x
    · obtain ⟨U,hU,hu,ha⟩ := hG y x (mem_filter.mpr ⟨hx,he⟩)
      refine ⟨U,mem_union_right _ hU,hu,?_⟩
      intro z hz
      rw [(mem_filter.mp (G.sub U hU hz)).2]
      exact ha z hz
    obtain ⟨U,hU,hu,ha⟩ := hF y x (mem_filter.mpr ⟨hx,he⟩)
    refine ⟨U,mem_union_left _ hU,hu,?_⟩
    intro z hz
    rw [(mem_filter.mp (F.sub U hU hz)).2]
    exact ha z hz
  | bob q g n _ ih =>
    obtain ⟨F,hF⟩ := ih true S
    obtain ⟨G,hG⟩ := ih false S
    refine ⟨join F G Subset.rfl Subset.rfl,?_⟩
    intro y x hx
    dsimp only
    cases q y
    · obtain ⟨U,hU,hu,ha⟩ := hG y x hx
      exact ⟨U,mem_union_right _ hU,hu,ha⟩
    obtain ⟨U,hU,hu,ha⟩ := hF y x hx
    exact ⟨U,mem_union_left _ hU,hu,ha⟩

theorem projections {f : X → Y → Z} (h : BobOn f S T n) :
    ∃ F : Book S n, ∀ y ∈ T, F.fixes fun x => f x y := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨F,hF⟩ := leaves hg S
  refine ⟨F,?_⟩
  intro y hy x hx
  obtain ⟨U,hU,hu,ha⟩ := hF y x hx
  exact ⟨U,hU,hu,fun z hz =>
    (he z (F.sub _ hU hz) y hy).symm.trans ((ha z hz).trans (he x hx y hy))⟩

end Book

end LogRank.PrivateWalk
