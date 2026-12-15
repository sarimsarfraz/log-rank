module
public import LogRank.PermutationNetwork.Parity

/-!
# Two layers of locally even permutations

Pair consecutive blocks starting at the first block in one layer
and at the second in the other. A required odd sign is transferred
across the boundary using a transposition in the next block. Applying
the induction hypothesis to the inverse allows the next correction
to sit on the opposite side of the product.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermutationNetwork
open Equiv Finset
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

variable {B C D : List (Finset X)} {σ : Perm X}

namespace Parity

def Realizes (B C D : List (Finset X)) : Prop :=
  ∀ σ, balanced B σ → ∃ u v : Perm X, even C u ∧ even D v ∧ σ = u*v

lemma Realizes.reverse (h : Realizes B C D) (hb : B.Pairwise Disjoint)
    (hc : C.Pairwise Disjoint) (hd : D.Pairwise Disjoint) : Realizes B D C := by
  intro σ hσ
  obtain ⟨u,v,hu,hv,he⟩ := h σ⁻¹ ⟨free_inv hσ.1 hb,(Perm.sign_inv σ).trans hσ.2⟩
  exact ⟨v⁻¹,u⁻¹,even_inv hv hd,even_inv hu hc,by rw [← mul_inv_rev,← he,inv_inv]⟩

theorem pair_up (h : Good 2 4 B) :
    ∃ C D, Good 2 8 C ∧ Good 2 8 D ∧ area C ⊆ area B ∧ area D ⊆ area B.tail ∧
      Realizes B C D := by
  induction B with
  | nil =>
    refine ⟨[],[],Good.nil,Good.nil,Subset.rfl,Subset.rfl,fun σ hσ => ?_⟩
    exact ⟨1,1,Runs.nil,Runs.nil,by rw [hσ.1.of_nil,mul_one]⟩
  | cons b L ih =>
    cases L with
    | nil =>
      have hb : 2 ≤ b.card ∧ b.card ≤ 8 := ⟨h.head.1,h.head.2.trans (by decide)⟩
      refine ⟨[b],[],Good.cons (by simp) hb Good.nil,Good.nil,Subset.rfl,Subset.rfl,
        fun σ hσ => ?_⟩
      have he : σ.support ⊆ b := by simpa using hσ.1.support
      exact ⟨σ,1,Runs.single ⟨hσ.2,he⟩,Runs.nil,(mul_one _).symm⟩
    | cons c L =>
      obtain ⟨C,D,hC,hD,hc,hd,hr⟩ := ih h.tail
      change area D ⊆ area L at hd
      have hb := disjoint_union_right.mp h.separate
      have hbc : Disjoint (b ∪ c) (area L) := disjoint_union_left.mpr ⟨hb.2,h.tail.separate⟩
      have hs : 2 ≤ (b ∪ c).card ∧ (b ∪ c).card ≤ 8 := by
        rw [card_union_of_disjoint hb.1]
        have h₁ := h.head
        have h₂ := h.tail.head
        omega
      refine ⟨(b ∪ c)::D,C,Good.cons (hbc.mono_right hd) hs hD,hC,?_,hc,fun σ hσ => ?_⟩
      · rw [area_cons,area_cons,area_cons,← union_assoc]
        exact union_subset_union Subset.rfl hd

      obtain ⟨w,z,hw,hz,hσ'⟩ := hσ.1.split
      obtain ⟨t,ht,hwt⟩ := correction h.tail.head.1 w
      have hmul : σ = (w*t)*(t⁻¹*z) := by simp [hσ',mul_assoc]
      have he : (t⁻¹*z).sign = 1 := by
        have hh := hσ.2
        rwa [hmul,Perm.sign_mul,hwt,one_mul] at hh
      have hz' : free (c::L) (t⁻¹*z) := by
        obtain ⟨u,v,hu,hv,rfl⟩ := hz.split
        rw [← mul_assoc]
        exact Runs.cons ⟨trivial,supported_same (supported_inv ht) hu.2⟩ hv
      obtain ⟨u,v,hu,hv,he'⟩ := hr.reverse h.tail.disjoint hC.disjoint hD.disjoint _
        ⟨hz',he⟩
      exact ⟨w*t*u,v,Runs.cons ⟨hwt,supported_mul hw.2 ht⟩ hu,hv,
        by rw [hmul,he',mul_assoc (w*t)]⟩

end Parity
end LogRank.PermutationNetwork
