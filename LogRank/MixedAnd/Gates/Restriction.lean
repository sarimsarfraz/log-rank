module
public import LogRank.MixedAnd.Gates.Pivot
public import LogRank.MixedAnd.Gates.Terms
public import LogRank.MixedAnd.PrivateDegree.Certificate

/-!
# Restricting a cube and charging sensitive sets

A nonconstant restriction has a small sensitive set contained in the
free coordinates, simultaneously for every completion. Querying those
coordinates spends one disjoint sensitive block at each completion.
-/

@[expose] public section
noncomputable section
namespace LogRank.Gates
open Finset PrivateDegree
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool}
  {z x : Cube I} {S R : Finset I} {b d : ℕ} {v : Bool}

def fill (z : Cube I) (R : Finset I) (x : Cube I) (i : I) :=
  if i ∈ R then x i else z i

lemma fill_eq (h : change z x ⊆ R) : fill z R x = x := by
  funext i
  by_cases hi : i ∈ R
  · simp [fill,hi]
  have he : z i = x i := by_contra fun hn => hi (h (mem_change.mpr hn))
  simp [fill,hi,he]

omit [Fintype I] in
lemma restrict_degree (h : HasDegree f d) (z : Cube I) (R : Finset I) :
    HasDegree (fun t => f (fill z R t)) d := by
  obtain ⟨m,g,hg,hs⟩ := h
  refine ⟨m,fun j t => g j (fill z R t),fun t => hg _,fun j => ?_⟩
  obtain ⟨S,hS,hl⟩ := hs j
  refine ⟨S,hS,fun x y he => hl _ _ ?_⟩
  intro i hi
  simp [fill,he i hi]

theorem pivot_on (h : HasDegree f d) (hn : ∃ x, change z x ⊆ R ∧ f x ≠ f z) :
    ∃ S ⊆ R, S.card ≤ d ∧ ∀ x, change z x ⊆ R → Sensitive f x S := by
  obtain ⟨t,ht,hne⟩ := hn
  have hp := degree_iff.mp (restrict_degree h z R)
  have hzz : change z z ⊆ R := by simp [change]
  obtain ⟨S,hS,hs⟩ := hp.pivot ⟨t,z,by
    rw [fill_eq ht,fill_eq hzz]
    cases he : f t <;> cases he' : f z <;> simp [he,he',bit] at hne ⊢⟩
  refine ⟨S ∩ R,inter_subset_right,(card_le_card inter_subset_left).trans hS,fun x hx => ?_⟩
  obtain ⟨y,hy,hp'⟩ := hs x
  rw [fill_eq hx] at hp'
  refine ⟨fill z R y,?_,fun he => hp' (congrArg bit he)⟩
  intro i hi
  by_cases hir : i ∈ R
  · exact mem_inter.mpr ⟨hy (by simpa [fill,hir] using hi),hir⟩
  have he : z i = x i := by_contra fun hn => hir (hx (mem_change.mpr hn))
  simp [fill,hir,he] at hi

lemma shrink_budget (hb : Budget f x R (b+1)) (hs : S ⊆ R) (h : Sensitive f x S) :
    Budget f x (R \ S) b := by
  intro B hB
  have hd (T) (ht : T ∈ B) : Disjoint S T :=
    disjoint_left.mpr fun i hi hj => (mem_sdiff.mp ((hB.2 T ht).1 hj)).2 hi
  have hn : S ∉ B := by
    obtain ⟨i,hi⟩ := h.nonempty
    exact fun he => disjoint_left.mp (hd _ he) hi hi
  have hsep : Separated id (insert S B) := by
    convert hB.1.add hd using 3
  have h' := hb (insert S B) ⟨hsep,fun T ht => by
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨hs,h⟩
    exact ⟨(hB.2 T ht).1.trans sdiff_subset,(hB.2 T ht).2⟩⟩
  rw [card_insert_of_notMem hn] at h'
  omega

lemma flip_change (z x : Cube I) : flip z (change z x) = x := by
  funext i
  simp only [flip,mem_change]
  cases z i <;> cases x i <;> decide

lemma Bound.budget (h : Bound f v b) (hx : f x = v) :
    Budget f x univ (b+1) := by
  intro B hB
  choose! y hy hy' using fun S hS => (hB.2 S hS).2
  let L (S : Finset I) := change x (y S)
  have hp : Packing f x B L (fun _ => 1) := by
    refine ⟨fun _ _ => zero_le_one,fun i => ?_,fun S hs => ?_⟩
    · have hc : (B.filter fun S => i ∈ L S).card ≤ 1 := by
        refine card_le_one.mpr ?_
        intro S hS T hT
        obtain ⟨hs,hi⟩ := mem_filter.mp hS
        obtain ⟨ht,hj⟩ := mem_filter.mp hT
        by_contra hn
        exact disjoint_left.mp (hB.1 _ hs _ ht hn) (hy S hs hi) (hy T ht hj)
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hc
    simpa [L,flip_change] using hy' S hs
  have h' := h x hx _ _ _ _ hp
  simp only [sum_const,nsmul_eq_mul,mul_one] at h'
  exact Nat.lt_succ_of_le (Nat.cast_le.mp h')

end LogRank.Gates
