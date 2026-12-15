module
public import LogRank.Sections.Visible

/-!
# Irreducible representations detect few perfect factors

In a representation of the commuting product with scalar commutant,
at most 4 log d factors act nontrivially. The ambient group can be
a cover of the product with kernel acting trivially.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open GroupEntropy Module
open scoped Matrix ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : URep G ι}
  {X Y Z P D R : Matrix ι ι ℂ}

variable {p : G →* Q} {s t : Finset (Subgroup Q)} [Fintype G]

lemma rank_drop (hu : U.Scalar) (hk : p.ker ≤ U.ker)
    (hc : Commutes s) (hp : p.range = Joined s) (hper : ∀ L ∈ s, ⁅L,L⁆ = L)
    (ht : t ⊆ s) (hv : ∀ L ∈ t, Visible p U L) :
    2^t.card * finrank ℂ (commonEnd p U t) ≤ (Fintype.card ι)^2 := by
  induction t using Finset.induction_on with
  | empty =>
    simpa [finrank_matrix,sq] using (commonEnd p U ∅).finrank_le
  | @insert L t hn ih =>
    obtain ⟨hl,ht⟩ := insert_subset_iff.mp ht
    have hsub := subset_insert L t
    have hh := ih ht (fun K hK => hv K (hsub hK))
    have hr : L ≤ p.range := by rw [hp]; exact le_joined hl
    obtain ⟨x,hx,y,hy,hxy⟩ := (hv L (mem_insert_self _ _)).pair hk hr (hper L hl)
    have ht' := halve hu (split_of_range hk hc hp hl) hx hy hxy
      (commonEnd p U t) (commonEnd p U (insert L t)) (end_le hsub)
      (fun _ h => mem_end.mpr (mem_common.mp h L (mem_insert_self _ _)))
      (fun _ h => end_close hk hc ht hl hn hx (end_le hsub h))
    rw [card_insert_of_notMem hn,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ ht').trans hh

theorem support_size [Nonempty ι] (hu : U.Scalar) (hk : p.ker ≤ U.ker)
    (hc : Commutes s) (hp : p.range = Joined s) (hper : ∀ L ∈ s, ⁅L,L⁆ = L)
    (ht : t ⊆ s) (hv : ∀ L ∈ t, Visible p U L) :
    (t.card:ℝ) ≤ 4 * log (Fintype.card ι:ℝ) := by
  have hn := rank_drop hu hk hc hp hper ht hv
  have hle : 2^t.card ≤ (Fintype.card ι)^2 :=
    (Nat.le_mul_of_pos_right _ end_positive).trans hn
  have hh := Interaction.Refine.log_generator_count hle
  rw [Nat.cast_pow,log_pow] at hh
  push_cast at hh
  linarith only [hh]

theorem active_size [Nonempty ι] (hu : U.Scalar) (hk : p.ker ≤ U.ker)
    (hc : Commutes s) (hp : p.range = Joined s) (hper : ∀ L ∈ s, ⁅L,L⁆ = L) :
    ((s.filter (Visible p U)).card:ℝ) ≤ 4 * log (Fintype.card ι:ℝ) :=
  support_size hu hk hc hp hper (filter_subset _ _) fun _ h => (mem_filter.mp h).2

end LogRank.Sections
