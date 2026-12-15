module
public import LogRank.Sections.Coverage
public import LogRank.UnitaryBasis

/-!
# Components seen by two representations

For a jointly faithful pair there are at most quadratically many
components in total, and the count drops to O(m log d) if the pair
is irreducible and every orbit has at most m members.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open GroupEntropy Interaction.Clifford
open scoped Matrix ComplexOrder
variable {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {U : URep G ι} {V : URep G κ} [Fintype G] [Fintype A]
  {p : G →* Q} {s t : Finset (Subgroup Q)} {L : Subgroup Q}

omit [Fintype G] in
lemma visible_or (hp : Function.Surjective p) (hk : p.ker = U.ker ⊓ V.ker)
    (hl : L ≠ ⊥) : Visible p U L ∨ Visible p V L := by
  by_contra h
  rw [not_or,Visible,Visible,not_not,not_not] at h
  have hh : L.comap p ≤ p.ker := by rw [hk]; exact le_inf h.1 h.2
  exact hl (eq_bot_iff.mpr ((comap_le_comap_of_surjective hp).mp
    (hh.trans (MonoidHom.comap_bot p).ge)))

omit [Fintype G] in
lemma Visible.turn (hv : Visible p U L) (hp : Function.Surjective p) (g : Q) :
    Visible p U (Sections.turn g L) := by
  obtain ⟨x,rfl⟩ := hp g
  intro h
  apply hv
  intro y hy
  have ht : x*y*x⁻¹ ∈ (Sections.turn (p x) L).comap p := by
    refine ⟨_,hy,?_⟩
    change p x * p y * (p x)⁻¹ = p (x*y*x⁻¹)
    rw [map_mul,map_mul,map_inv]
  rw [U.mem_ker,← U.chi_id_iff,← U.chi_conj x]
  exact (U.chi_id_iff _).mpr ((U.mem_ker _).mp (h ht))

omit [Fintype G] in
lemma count_pair {x y : ℝ} (hp : Function.Surjective p) (hk : p.ker = U.ker ⊓ V.ker)
    (hper : ∀ L ∈ s, Component L) (hu : ((s.filter (Visible p U)).card:ℝ) ≤ x)
    (hv : ((s.filter (Visible p V)).card:ℝ) ≤ y) : (s.card:ℝ) ≤ x + y := by
  have ht : s ⊆ s.filter (Visible p U) ∪ s.filter (Visible p V) := by
    intro L hL
    exact mem_union.mpr ((visible_or hp hk (hper L hL).ne_bot).imp
      (fun h => mem_filter.mpr ⟨hL,h⟩) (fun h => mem_filter.mpr ⟨hL,h⟩))
  refine (Nat.cast_le.mpr ((card_le_card ht).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add hu hv

omit [Fintype G] in
lemma kernel_pair (hk : p.ker = U.ker ⊓ V.ker) : p.ker ≤ U.ker ∧ p.ker ≤ V.ker :=
  ⟨hk.le.trans inf_le_left,hk.le.trans inf_le_right⟩

variable [Nonempty ι] [Nonempty κ]

theorem total_count (hp : Function.Surjective p) (hk : p.ker = U.ker ⊓ V.ker)
    (hc : Commutes s) (hper : ∀ L ∈ s, Component L) :
    (s.card:ℝ) ≤ 4 * ((Fintype.card ι + Fintype.card κ:ℕ):ℝ)^2 := by
  obtain ⟨_,⟨P⟩⟩ := table_exists ((Joined s).comap p)
  have hu := visible_count P hp (kernel_pair hk).1 hc hper
  have hv := visible_count P hp (kernel_pair hk).2 hc hper
  refine (count_pair hp hk hper hu hv).trans ?_
  have hi : 0 < (Fintype.card ι:ℝ) := by positivity
  have hj : 0 < (Fintype.card κ:ℝ) := by positivity
  rw [Nat.cast_add]
  linarith only [hi,hj,mul_pos hi hj,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hi) hi.le,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hj) hj.le]

variable [Finite Q]

theorem orbit_count {m : ℝ} (hm : 0 ≤ m) (hp : Function.Surjective p)
    (hk : p.ker = U.ker ⊓ V.ker) (hc : Commutes s) (hper : ∀ L ∈ s, Component L)
    (hs : Stable s) (hu : U.Scalar) (hv : V.Scalar)
    (ho : ∀ L ∈ s, ((Sections.orbit L).card:ℝ) ≤ m) :
    (s.card:ℝ) ≤ 8 * log ((Fintype.card ι + Fintype.card κ:ℕ):ℝ) * m := by
  obtain ⟨_,⟨P⟩⟩ := table_exists ((Joined s).comap p)
  have hh := few_visible P hm hp (kernel_pair hk).1 hc hper hs hu ho
  have hh' := few_visible P hm hp (kernel_pair hk).2 hc hper hs hv ho
  refine (count_pair hp hk hper hh hh').trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hm
  have hi := log_nat_mono (Fintype.card_pos (α := ι)) (Nat.le_add_right _ (Fintype.card κ))
  have hj := log_nat_mono (Fintype.card_pos (α := κ)) (Nat.le_add_left _ (Fintype.card ι))
  linarith only [hi,hj]

theorem many_types (P : Table ((Joined (Sections.orbit L)).comap p) A)
    (hp : Function.Surjective p) (hk : p.ker = U.ker ⊓ V.ker)
    (hc : Commutes (Sections.orbit L)) (hper : ∀ K ∈ Sections.orbit L, Component K)
    (hl : 4 * log ((Fintype.card ι + Fintype.card κ:ℕ):ℝ) < (Sections.orbit L).card) :
    1 < (types P U).card ∨ 1 < (types P V).card := by
  by_contra! ht
  apply hl.not_ge
  rcases visible_or hp hk (hper L (orbit_self _)).ne_bot with hu|hv
  · refine (single_bound P hp (kernel_pair hk).1 hc hper ht.1 ?_).trans
      (mul_le_mul_of_nonneg_left (log_nat_mono Fintype.card_pos (Nat.le_add_right _ _))
        (by norm_num))
    intro K hK
    obtain ⟨g,rfl⟩ := Sections.mem_orbit.mp hK
    exact hu.turn hp g
  refine (single_bound P hp (kernel_pair hk).2 hc hper ht.2 ?_).trans
    (mul_le_mul_of_nonneg_left (log_nat_mono Fintype.card_pos (Nat.le_add_left _ _))
      (by norm_num))
  intro K hK
  obtain ⟨g,rfl⟩ := Sections.mem_orbit.mp hK
  exact hv.turn hp g

end LogRank.Sections
