module
public import LogRank.AltTuple.Pieces

/-! Packing a maximal collection of simultaneously active five-point blocks. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open GroupEntropy Sections Interaction.Clifford Matrix Subgroup Real
open scoped Matrix ComplexOrder commutatorElement

variable {I : Type} {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

open AltProjective

variable [Fintype I] {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : URep (Product α) ι} {S : ∀ i, Finset (Finset (α i))} {v : ι → ℂ}

def marks (S : ∀ i : I, Finset (Finset (α i))) : ∀ i, Finset (α i) :=
  fun i => (S i).biUnion id

def count (S : ∀ i : I, Finset (Finset (α i))) : ℕ := ∑ i, (S i).card

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
lemma count_eq (S : ∀ i : I, Finset (Finset (α i))) :
    Fintype.card (Σ i, S i) = count S := by
  simp only [Fintype.card_sigma,Fintype.card_coe,count]

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
lemma count_coord (S : ∀ i : I, Finset (Finset (α i))) (i : I) :
    (S i).card ≤ count S :=
  single_le_sum (f := fun j => (S j).card) (fun _ _ => Nat.zero_le _) (mem_univ i)

structure Family (U : URep (Product α) ι) (S : ∀ i, Finset (Finset (α i))) (v : ι → ℂ) : Prop where
  ne : v ≠ 0
  card : ∀ i, ∀ s ∈ S i, s.card = 5
  disjoint : ∀ i, (S i : Set (Finset (α i))).PairwiseDisjoint id
  active : ∀ i, ∀ s ∈ S i, Moving U (piece α i s) v

structure MaxFamily (U : URep (Product α) ι) (S : ∀ i, Finset (Finset (α i))) (v : ι → ℂ) : Prop
    extends Family U S v where
  maximal : ∀ T w, Family U T w → count T ≤ count S

lemma maximal_family [Nonempty ι] (U : URep (Product α) ι) : ∃ S v, MaxFamily U S v := by
  let A := univ.filter (fun T => ∃ w, Family U T w)
  have h₀ : (fun i => (∅ : Finset (Finset (α i)))) ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,1,one_ne_zero,?_,?_,?_⟩
    · simp
    · simp
    · simp
  obtain ⟨T,hT,h⟩ := A.exists_max_image count ⟨_,h₀⟩
  obtain ⟨w,hw⟩ := (mem_filter.mp hT).2
  exact ⟨T,w,hw,fun S v hv => h S (mem_filter.mpr ⟨mem_univ _,v,hv⟩)⟩

omit [Fintype I] in
lemma Family.marks_card (h : Family U S v) (i : I) :
    (marks S i).card = 5 * (S i).card := by
  rw [marks,card_biUnion (h.disjoint i)]
  calc
    _ = ∑ _s ∈ S i, 5 := sum_congr rfl (h.card i)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

lemma Family.marks_total (h : Family U S v) :
    ∑ i, (marks S i).card = 5*count S := by
  simp only [h.marks_card,count,mul_sum]

lemma Family.count_le (h : Family U S v) :
    (count S:ℝ) ≤ 4 * log (Fintype.card ι:ℝ) := by
  let K := fun b : Σ i, S i => piece α b.1 b.2.val
  rw [← count_eq]
  refine indexed_bound (U := U) K ?_ ?_ h.ne ?_
  · rintro ⟨i,s,hs⟩ ⟨j,t,ht⟩ hn
    by_cases he : i=j
    · subst j
      have hst : s ≠ t := by intro e; subst t; exact hn rfl
      exact piece_disjoint (h.disjoint i hs ht hst)
    exact piece_commute he _ _
  · rintro ⟨i,s,hs⟩
    exact piece_perfect (h.card i s hs).ge
  · rintro ⟨i,s,hs⟩
    exact h.active i s hs

lemma MaxFamily.fixed_disjoint (h : MaxFamily U S v) {i : I} {t : Finset (α i)}
    (hc : t.card = 5) (ht : ∀ s ∈ S i, _root_.Disjoint t s) : piece α i t ≤ fixedBy U v := by
  intro g hg
  change U.mat g *ᵥ v = v
  by_contra he
  let w := U.mat g *ᵥ v - v
  have hm (j : I) (s : Finset (α j)) (hs : s ∈ S j) : Moving U (piece α j s) w := by
    refine (h.active j s hs).preserve ?_
    by_cases hj : i=j
    · subst j
      exact piece_disjoint (ht s hs) hg
    exact piece_commute hj _ _ hg
  have hn : t ∉ S i := by
    intro hh
    have ht' : t = ∅ := disjoint_self.mp (ht t hh)
    rw [ht',card_empty] at hc
    contradiction
  let T := Function.update S i (insert t (S i))
  have hi : T i = insert t (S i) := Function.update_self _ _ _
  have hj (j : I) (hne : j ≠ i) : T j = S j := Function.update_of_ne hne _ _
  have h' : Family U T w := by
    refine ⟨sub_ne_zero.mpr he,?_,?_,?_⟩
    · intro j
      by_cases e : j=i
      · subst j
        rw [hi]
        intro s hs
        rcases mem_insert.mp hs with rfl | hh
        · exact hc
        exact h.card _ _ hh
      rw [hj j e]
      exact h.card j
    · intro j
      by_cases e : j=i
      · subst j
        rw [hi,coe_insert]
        exact (h.disjoint i).insert (fun s hs _ => ht s hs)
      rw [hj j e]
      exact h.disjoint j
    · intro j
      by_cases e : j=i
      · subst j
        rw [hi]
        intro s hs
        rcases mem_insert.mp hs with rfl | hh
        · exact Moving.difference hg _
        exact hm _ _ hh
      rw [hj j e]
      exact hm j
  have hlt : (S i).card < (T i).card := by rw [hi,card_insert_of_notMem hn]; omega
  apply (h.maximal T w h').not_gt
  apply sum_lt_sum _ ⟨i,mem_univ _,hlt⟩
  intro j _
  by_cases e : j=i
  · exact e.symm ▸ hlt.le
  exact le_of_eq (congrArg Finset.card (hj j e).symm)

theorem MaxFamily.fixed (h : MaxFamily U S v)
    (hc : ∀ i, 5 ≤ (marks S i)ᶜ.card) (g : Product α)
    (hg : ∀ i x, x ∈ marks S i → (g i : Perm (α i)) x = x) : U.mat g *ᵥ v = v := by
  refine fixed_off (marks S) hc (fun i t ht he => h.fixed_disjoint he ?_) g hg
  intro s hs
  exact Finset.disjoint_left.mpr fun x hx hs' =>
    mem_compl.mp (ht hx) (mem_biUnion.mpr ⟨s,hs,hs'⟩)

end LogRank.AltTuple
