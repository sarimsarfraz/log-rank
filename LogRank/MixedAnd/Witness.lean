module
public import LogRank.MixedAnd.Cover

/-!
# Witness rectangles

The witnesses for a monomial are the one-leaves of the comparison
of two public slices, clipped to the activation rectangle. A nonzero
coefficient gives a witness for a possibly smaller monomial.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset Fractional
open scoped Classical

variable {X Y : Type} {f g : X → Y → Bool} {n m : ℕ}

private lemma follow (h : Protocol f n) (F : Bool → X → Y → Bool)
    (hf : ∀ b, Protocol (F b) m) :
    Protocol (fun x y => F (f x y) x y) (m+n) := by
  induction h with
  | leaf v n => exact (hf v).mono (Nat.le_add_right ..)
  | alice q A n _ ih =>
    exact .alice q (fun b x y => F (A b x y) x y) (m+n) ih
  | bob q A n _ ih =>
    exact .bob q (fun b x y => F (A b x y) x y) (m+n) ih

private lemma compare (h : Protocol f n) (hg : Protocol g n) :
    Protocol (fun x y => decide (f x y ≠ g x y)) (2*n) := by
  rw [two_mul]
  refine follow h (fun v x y => decide (v ≠ g x y)) (fun v => ?_)
  simpa only [zero_add] using follow hg (fun w _ _ => decide (v ≠ w)) (m := 0)
    (fun w => .leaf _ _)

abbrev Rect (X Y : Type) := Finset X × Finset Y

def inside (w : Rect X Y) (x : X) (y : Y) := x ∈ w.1 ∧ y ∈ w.2

private lemma one_leaves (h : Protocol f n) (U : Finset X) (V : Finset Y) :
    ∃ W : Finset (Rect X Y), W.card ≤ 2^n ∧
      ∀ x y, (∃ w ∈ W, inside w x y) ↔ x ∈ U ∧ y ∈ V ∧ f x y = true := by
  induction h generalizing U V with
  | leaf v n =>
    cases v with
    | false => exact ⟨∅,by simp,by simp⟩
    | true =>
      refine ⟨{(U,V)},?_,by simp [inside]⟩
      rw [card_singleton]
      exact one_le_pow₀ (by decide)
  | alice q F n _ ih =>
    obtain ⟨A,ha,ea⟩ := ih true (U.filter fun x => q x = true) V
    obtain ⟨B,hb,eb⟩ := ih false (U.filter fun x => q x = false) V
    refine ⟨A ∪ B,(card_union_le ..).trans (by rw [pow_succ]; omega),fun x y => ?_⟩
    simp only [mem_union,or_and_right,exists_or,ea,eb,mem_filter]
    cases hq : q x <;> simp
  | bob q F n _ ih =>
    obtain ⟨A,ha,ea⟩ := ih true U (V.filter fun y => q y = true)
    obtain ⟨B,hb,eb⟩ := ih false U (V.filter fun y => q y = false)
    refine ⟨A ∪ B,(card_union_le ..).trans (by rw [pow_succ]; omega),fun x y => ?_⟩
    simp only [mem_union,or_and_right,exists_or,ea,eb,mem_filter]
    cases hq : q y <;> simp

namespace Node
variable {I A : Type} [DecidableEq I] {G : Game I X Y A} (N : Node G)

def changed (s : Finset I) (x : X) (y : Y) :=
  s ⊆ G.P x ∧ s ⊆ G.Q y ∧ G.F (N.Z ∪ s) x y ≠ G.F N.Z x y

def Witnesses (W : Finset (Rect X Y)) :=
  ∀ s ∈ N.S, ∀ x ∈ N.U, ∀ y ∈ N.V, N.changed s x y →
    ∃ w ∈ W, inside w x y ∧ ∀ x y, inside w x y → N.changed s x y

lemma witnesses {c b : ℕ} (hc : G.evaluates c (b+1)) (hb : N.covered b) :
    ∃ W : Finset (Rect X Y), W.card ≤ N.S.card * 2^(2*c) ∧ N.Witnesses W := by
  obtain ⟨f,hf,ef⟩ := hc N.Z (Covered.mono hb (Nat.le_succ _))
  have hex (s) (hs : s ∈ N.S) :
      ∃ W : Finset (Rect X Y), W.card ≤ 2^(2*c) ∧
        ∀ x y, (∃ w ∈ W, inside w x y) ↔ x ∈ N.U ∧ y ∈ N.V ∧ N.changed s x y := by
    obtain ⟨g,hg,eg⟩ := hc (N.Z ∪ s) (Covered.join hb (.one (N.label s hs)))
    obtain ⟨W,hw,he⟩ := one_leaves (compare hg hf) (active G.P N.U s) (active G.Q N.V s)
    refine ⟨W,hw,fun x y => ?_⟩
    rw [he,mem_active,mem_active,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hx,hp⟩,⟨hy,hq⟩,hd⟩
      have hl := N.knownL x hx
      have hr := N.knownR y hy
      rw [eg x y (union_subset hl hp) (union_subset hr hq),ef x y hl hr] at hd
      exact ⟨hx,hy,hp,hq,hd⟩
    rintro ⟨hx,hy,hp,hq,hd⟩
    refine ⟨⟨hx,hp⟩,⟨hy,hq⟩,?_⟩
    have hl := N.knownL x hx
    have hr := N.knownR y hy
    rwa [eg x y (union_subset hl hp) (union_subset hr hq),ef x y hl hr]
  choose! W hw he using hex
  refine ⟨N.S.biUnion W,card_biUnion_le.trans ?_,?_⟩
  · rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum hw
  intro s hs x hx y hy hd
  obtain ⟨w,hW,hi⟩ := (he s hs x y).mpr ⟨hx,hy,hd⟩
  exact ⟨w,mem_biUnion.mpr ⟨s,hs,hW⟩,hi,
    fun x y hi => ((he s hs x y).mp ⟨w,hW,hi⟩).2.2⟩

lemma minimal {u : Finset I} {x : X} {y : Y} (hx : x ∈ N.U) (hy : y ∈ N.V)
    (hu : u ∈ N.S) (hp : u ⊆ G.P x) (hq : u ⊆ G.Q y) (hn : N.H u x y ≠ 0) :
    ∃ s ∈ N.S, s ⊆ u ∧ N.changed s x y := by
  let E := N.S.filter fun s => s ⊆ u ∧ N.H s x y ≠ 0
  have hue : u ∈ E := mem_filter.mpr ⟨hu,Subset.rfl,hn⟩
  obtain ⟨s,hs,hm⟩ := exists_min_image E Finset.card ⟨u,hue⟩
  obtain ⟨hs,hsu,hn⟩ := mem_filter.mp hs
  refine ⟨s,hs,hsu,hsu.trans hp,hsu.trans hq,?_⟩
  have h := N.eval x hx y hy s (hsu.trans hp) (hsu.trans hq)
  have ht : (∑ z ∈ N.S with z ⊆ s, N.H z x y) = N.H s x y := by
    refine sum_eq_single_of_mem s (mem_filter.mpr ⟨hs,Subset.rfl⟩) ?_
    intro z hz hne
    obtain ⟨hz,hzs⟩ := mem_filter.mp hz
    by_contra he
    exact hne (eq_of_subset_of_card_le hzs (hm z (mem_filter.mpr ⟨hz,hzs.trans hsu,he⟩)))
  intro he
  rw [ht,he] at h
  exact hn (by linarith)

lemma witness_of_weight {W : Finset (Rect X Y)} (hw : N.Witnesses W)
    {U : Finset X} {V : Finset Y} (hu : U ⊆ N.U) (hv : V ⊆ N.V)
    {u : Finset I} (hs : u ∈ N.S) (hn : 0 < N.w U V u) :
    ∃ s ∈ N.S, s ⊆ u ∧ ∃ w ∈ W, (∀ x y, inside w x y → N.changed s x y) ∧
      ∃ x ∈ U, ∃ y ∈ V, inside w x y := by
  have he := mt (rank_zero_iff (N.H u) (active G.P U u) (active G.Q V u)).mpr hn.ne'
  push Not at he
  obtain ⟨x,hx,y,hy,hn⟩ := he
  obtain ⟨hx,hp⟩ := mem_active.mp hx
  obtain ⟨hy,hq⟩ := mem_active.mp hy
  obtain ⟨s,hS,hsu,hd⟩ := N.minimal (hu hx) (hv hy) hs hp hq hn
  obtain ⟨w,hW,hi,hc⟩ := hw s hS x (hu hx) y (hv hy) hd
  exact ⟨s,hS,hsu,w,hW,hc,x,hx,y,hy,hi⟩

end Node
end LogRank.MixedAnd
