module
public import LogRank.MixedAnd.PrivateDegree.Heavy
public import LogRank.MixedAnd.PrivateDegree.Public
public import LogRank.MixedAnd.Main

/-! A protocol producing a public hitting set for arbitrary labeled predicates. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset MixedAnd
open scoped Classical

variable {I A X Y J : Type}

private def silent (U : Finset X) (W : Finset J) (S : J → Finset X) :=
  U.filter fun x => ∀ w ∈ W, x ∉ S w

private lemma speak (U : Finset X) (W : Finset J) (S : J → Finset X) :
    ∀ x ∈ U, x ∈ silent U W S ∨ ∃ w ∈ W, x ∈ S w := by
  intro x hx
  by_cases h : ∀ w ∈ W, x ∉ S w
  · exact .inl (mem_filter.mpr ⟨hx,h⟩)
  push Not at h
  exact .inr h

private lemma decrease {p N M : ℕ} (h : 3^(p+1)*M < 4^(p+1)) (hd : 4*N ≤ 3*M) :
    3^p*N < 4^p := by
  rw [pow_succ,pow_succ,Nat.mul_assoc] at h
  apply Nat.lt_of_mul_lt_mul_right (a := 4)
  rw [Nat.mul_assoc,Nat.mul_comm N 4]
  exact (Nat.mul_le_mul_left _ hd).trans_lt h

namespace Tests
variable (D : Tests I A X Y) {U : Finset X} {V : Finset Y} {W : Finset (Rect X Y)}
  {n p d s w k u v l : ℕ}

def Witnesses (W : Finset (Rect X Y)) :=
  ∀ a ∈ D.K, ∀ x y, D.g a x y ≠ 0 →
    ∃ r ∈ W, inside r x y ∧ ∀ x y, inside r x y → D.g a x y ≠ 0

variable [Fintype I]

theorem phase (hd : ∀ a ∈ D.K, (D.L a).card ≤ d)
    (hw : D.Witnesses W) (hc : W.card < 2^w) (hm : D.Matching U V s)
    (hp : allowance s d ≤ p) (hk : 3^k * D.mass U V s < 4^k)
    (hz : ∀ U V, D.Matching U V s → D.mass U V s = 0 → Reveals (D.Hit p) U V n) :
    Reveals (D.Hit p) U V (n+k*(2*w)) := by
  induction k generalizing U V with
  | zero =>
    simp only [pow_zero,one_mul] at hk
    rw [zero_mul,add_zero]
    exact hz _ _ hm (by omega)
  | succ k ih =>
    by_cases h : D.mass U V s = 0
    · exact (hz _ _ hm h).mono (Nat.le_add_right ..)
    let L := fun r : Rect X Y => U ∩ r.1
    let R := fun r : Rect X Y => V ∩ r.2
    let E := W.filter fun r => 4*D.mass (L r) V s ≤ 3*D.mass U V s
    let F := W.filter fun r => 4*D.mass U (R r) s ≤ 3*D.mass U V s
    let U' := silent U E L
    let V' := silent V F R
    have hu : U' ⊆ U := filter_subset ..
    have hv : V' ⊆ V := filter_subset ..
    rw [show n+(k+1)*(2*w) = n+k*(2*w)+w+w from by ring]
    refine Reveals.send E L ((card_filter_le ..).trans_lt hc) (speak U E L) ?_ ?_
    · intro r hr
      exact (ih (D.shrink hm inter_subset_left Subset.rfl)
        (decrease hk (mem_filter.mp hr).2)).mono (Nat.le_add_right ..)
    apply Reveals.flip (P := fun y x => D.Hit p x y)
    refine Reveals.send F R ((card_filter_le ..).trans_lt hc) (speak V F R) ?_ ?_
    · intro r hr
      exact ((ih (D.shrink hm Subset.rfl inter_subset_left)
        (decrease hk (mem_filter.mp hr).2)).restrict hu Subset.rfl).flip
    refine ⟨_,.leaf (D.heavy U V s d) _,fun y hy x hx =>
      ⟨(D.card_heavy hd (Nat.pos_of_ne_zero h)).trans hp,?_⟩⟩
    intro a ha hact hdis
    obtain ⟨r,hr,hi,hi'⟩ := hw a ha x y hact
    have ht : ∀ x ∈ L r, ∀ y ∈ R r, D.g a x y ≠ 0 :=
      fun x hx y hy => hi' _ _ ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩
    rcases D.drop hm inter_subset_left inter_subset_left ha (hd a ha) ht hdis with hl | hr'
    · exact (mem_filter.mp hx).2 r (mem_filter.mpr ⟨hr,hl⟩) (mem_inter.mpr ⟨hu hx,hi.1⟩)
    exact (mem_filter.mp hy).2 r (mem_filter.mpr ⟨hr,hr'⟩) (mem_inter.mpr ⟨hv hy,hi.2⟩)

variable [Fintype X] [Fintype Y]

/-- A hitting set with at most 2ld² coordinates, using separate costs
for matrix rank and the number of witness rectangles. -/
theorem hitting (hd : ∀ a ∈ D.K, (D.L a).card ≤ d) (hk : D.K.card ≤ 2^u)
    (hr : ∀ a ∈ D.K, (Matrix.of (D.g a)).rank ≤ 2^v)
    (hw : D.Witnesses W) (hc : W.card < 2^w) (hm : D.Matching U V l) :
    Reveals (D.Hit (allowance l d)) U V (6*l^2*(u+v+1)*w) := by
  suffices ∀ s ≤ l, ∀ U V, D.Matching U V s →
      Reveals (D.Hit (allowance l d)) U V (6*s*l*(u+v+1)*w) by
    convert this l le_rfl U V hm using 1
    ring
  intro s
  induction s with
  | zero =>
    intro _ U V h
    exact ⟨_,.leaf ∅ _,D.no_active h _⟩
  | succ s ih =>
    intro hs U V h
    have hp : allowance (s+1) d ≤ allowance l d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    have hmass : D.mass U V (s+1) < 2^(l*(u+v+1)) := by
      refine (D.mass_bound hk hr U V (s+1)).trans_lt (Nat.pow_lt_pow_right (by decide) ?_)
      exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _)).trans_le
        (Nat.mul_le_mul_right _ hs)
    refine (D.phase hd hw hc h hp (MixedAnd.phases hmass)
      (fun U V h' hz => ih (by omega) U V (D.step_down h' hz))).mono ?_
    exact le_of_eq (by ring)

end Tests
end LogRank.PrivateDegree
