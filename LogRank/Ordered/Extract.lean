module
public import LogRank.Ordered.Mass

/-! Extract a single transcript with a prescribed property of the private output. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {s : ℕ → X → Y → ℝ}

lemma left_half (S : Finset X) (T : Finset Y) (P : X → Y → Prop) (q : X → Bool) :
    ∃ i, ∃ U ⊆ S, (∀ x ∈ U, q x = i) ∧ mass S T P ≤ 2*mass U T P := by
  have h := mass_split_left S T P (fun x => q x = true)
  by_cases he : mass S T P ≤ 2*mass (S.filter fun x => q x = true) T P
  · exact ⟨true,_,filter_subset _ _,fun _ hx => (mem_filter.mp hx).2,he⟩
  exact ⟨false,S.filter (fun x => ¬q x = true),filter_subset _ _,
    fun _ hx => Bool.eq_false_iff.mpr (mem_filter.mp hx).2,by omega⟩

lemma right_half (S : Finset X) (T : Finset Y) (P : X → Y → Prop) (q : Y → Bool) :
    ∃ i, ∃ V ⊆ T, (∀ y ∈ V, q y = i) ∧ mass S T P ≤ 2*mass S V P := by
  have h := mass_split_right S T P (fun y => q y = true)
  by_cases he : mass S T P ≤ 2*mass S (T.filter fun y => q y = true) P
  · exact ⟨true,_,filter_subset _ _,fun _ hy => (mem_filter.mp hy).2,he⟩
  exact ⟨false,T.filter (fun y => ¬q y = true),filter_subset _ _,
    fun _ hy => Bool.eq_false_iff.mpr (mem_filter.mp hy).2,by omega⟩

lemma extract_aux {f : X → Y → Z} (h : BobProtocol f n)
    (P : X → Y → Prop) (p : Z → Y → Prop)
    (hp : ∀ x ∈ S, ∀ y ∈ T, P x y ↔ p (f x y) y) :
    ∃ U ⊆ S, ∃ V ⊆ T, mass S T P ≤ 2^n*(U.card*V.card) ∧
      Column f U V ∧ ∀ x ∈ U, ∀ y ∈ V, P x y := by
  induction h generalizing S T with
  | leaf v n =>
    let V := T.filter fun y => p (v y) y
    refine ⟨S,Subset.rfl,V,filter_subset _ _,?_,⟨v,fun _ _ _ _ => rfl⟩,?_⟩
    · refine (mass_mono (Q := fun _ y => p (v y) y) (fun x hx y hy =>
        (hp x hx y hy).mp)).trans ?_
      rw [mass_rows,sum_const,smul_eq_mul]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact fun x hx y hy => (hp x hx y (mem_filter.mp hy).1).mpr (mem_filter.mp hy).2
  | alice q F n _ ih =>
    obtain ⟨i,A,ha,he,hc⟩ := left_half S T P q
    obtain ⟨U,hu,V,hv,hl,⟨v,hv'⟩,hg⟩ := ih i (S := A) (T := T) fun x hx y hy => by
      simpa only [he x hx] using hp x (ha hx) y hy
    refine ⟨U,hu.trans ha,V,hv,?_,⟨v,?_⟩,hg⟩
    · rw [pow_succ',Nat.mul_assoc]
      exact hc.trans (Nat.mul_le_mul_left _ hl)
    · intro x hx y hy
      simp only [he x (hu hx),hv' x hx y hy]
  | bob q F n _ ih =>
    obtain ⟨i,B,hb,he,hc⟩ := right_half S T P q
    obtain ⟨U,hu,V,hv,hl,⟨v,hv'⟩,hg⟩ := ih i (S := S) (T := B) fun x hx y hy => by
      simpa only [he y hy] using hp x hx y (hb hy)
    refine ⟨U,hu,V,hv.trans hb,?_,⟨v,?_⟩,hg⟩
    · rw [pow_succ',Nat.mul_assoc]
      exact hc.trans (Nat.mul_le_mul_left _ hl)
    · intro x hx y hy
      simp only [he y (hv hy),hv' x hx y hy]

theorem BobOn.extract {f : X → Y → Z} (h : BobOn f S T n) (p : Z → Y → Prop) :
    ∃ U ⊆ S, ∃ V ⊆ T, mass S T (fun x y => p (f x y) y) ≤ 2^n*(U.card*V.card) ∧
      Column f U V ∧ ∀ x ∈ U, ∀ y ∈ V, p (f x y) y := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨U,hu,V,hv,hl,⟨v,hv'⟩,hp⟩ :=
    extract_aux (S := S) (T := T) hg (fun x y => p (f x y) y) p
      (fun x hx y hy => by rw [he x hx y hy])
  exact ⟨U,hu,V,hv,hl,⟨v,fun x hx y hy => (he x (hu hx) y (hv hy)).symm.trans
    (hv' x hx y hy)⟩,hp⟩

theorem BobOn.column {f : X → Y → Z} (h : BobOn f S T n) :
    ∃ U ⊆ S, ∃ V ⊆ T, Large S T U V n ∧ Column f U V := by
  obtain ⟨U,hu,V,hv,hl,hc,_⟩ := h.extract (fun _ _ => True)
  rw [mass_all] at hl
  exact ⟨U,hu,V,hv,hl,hc⟩

end LogRank.Ordered
