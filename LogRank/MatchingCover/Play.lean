module
public import LogRank.MatchingCover.Cover

/-! Two reports per round suffice. No output symbol is sent separately. -/
@[expose] public section
noncomputable section
namespace LogRank.MatchingCover
open Finset PrivateDegree
open scoped Classical

variable {X Y Z A : Type} {f : X → Y → Z}
  {U : Finset X} {V : Finset Y} {P : A → Finset X} {Q : A → Finset Y}
  {E : Finset A} {d k : ℕ}

private lemma decrease {n m : ℕ} (h : 3^(k+1)*m < 4^(k+1)) (hd : 4*n ≤ 3*m) :
    3^k*n < 4^k := by
  rw [pow_succ,pow_succ,Nat.mul_assoc] at h
  apply Nat.lt_of_mul_lt_mul_right (a := 4)
  rw [Nat.mul_assoc,Nat.mul_comm n 4]
  exact (Nat.mul_le_mul_left _ hd).trans_lt h

lemma play [Nonempty Z] (hm : Mono f P Q E) (hc : Covers P Q E U V)
    (he : E.card < 2^d) (hk : 3^k * E.card < 4^k) :
    Reveals (fun x y z => z = f x y) U V (k*(2*d)) := by
  induction k generalizing U V E with
  | zero =>
    simp only [pow_zero,one_mul] at hk
    have h : E = ∅ := card_eq_zero.mp (by omega)
    refine ⟨_,.leaf (Classical.arbitrary Z) _,fun x hx y hy => ?_⟩
    obtain ⟨a,ha,_⟩ := hc x hx y hy
    simp [h] at ha
  | succ k ih =>
    rw [show (k+1)*(2*d) = k*(2*d)+d+d by ring]
    refine Reveals.send (cheap P E) (fun a => U ∩ P a)
      ((card_filter_le ..).trans_lt he) (report P E U) ?_ ?_
    · intro a ha
      have hmono : Mono f P Q (meets P E a) :=
        fun b hb => hm b (mem_filter.mp hb).1
      exact (ih hmono (hc.left a) ((card_filter_le ..).trans_lt he)
        (decrease hk (mem_filter.mp ha).2)).mono (Nat.le_add_right ..)
    apply Reveals.flip (P := fun y x z => z = f x y)
    refine Reveals.send (cheap Q E) (fun a => V ∩ Q a)
      ((card_filter_le ..).trans_lt he) (report Q E V) ?_ ?_
    · intro a ha
      have hmono : Mono f P Q (meets Q E a) :=
        fun b hb => hm b (mem_filter.mp hb).1
      exact ((ih hmono (hc.right a) ((card_filter_le ..).trans_lt he)
        (decrease hk (mem_filter.mp ha).2)).restrict
          (show silent P E U ⊆ U from filter_subset ..) Subset.rfl).flip
    by_cases h : (silent P E U).Nonempty ∧ (silent Q E V).Nonempty
    · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
      exact ⟨_,.leaf (f x y) _,fun _ hy' _ hx' => silent_unique hm hc hx hy hx' hy'⟩
    exact ⟨_,.leaf (Classical.arbitrary Z) _,fun y hy x hx =>
      (h ⟨⟨x,hx⟩,⟨y,hy⟩⟩).elim⟩

variable [Fintype X] [Fintype Y]

/-- A finite monochromatic cover gives a deterministic protocol with
a public output. Only nonemptiness of the leaf type is required. -/
theorem cover [Nonempty Z] {K : ℕ} (f : X → Y → Z) (E : Finset A)
    (P : A → Finset X) (Q : A → Finset Y) (he : E.card ≤ K)
    (hm : Mono f P Q E) (hc : ∀ x y, ∃ a ∈ E, x ∈ P a ∧ y ∈ Q a) :
    ValueProtocol f (6*(Nat.clog 2 (2+K))^2) := by
  let d := Nat.clog 2 (2+K)
  have hd : E.card < 2^d :=
    lt_of_lt_of_le (by omega : E.card < 2+K) (Nat.le_pow_clog (by decide) _)
  have hk : 3^(3*d)*E.card < 4^(3*d) := by
    refine (Nat.mul_lt_mul_of_pos_left hd (by positivity : 0 < 3^(3*d))).trans_le ?_
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have h : Covers P Q E univ univ := fun x _ y _ => hc x y
  obtain ⟨g,hg,heq⟩ := play hm h hd hk
  have he : f = g := funext fun x => funext fun y => (heq x (mem_univ _) y (mem_univ _)).symm
  rw [he,show 6*(Nat.clog 2 (2+K))^2 = 3*d*(2*d) by unfold d; ring]
  exact hg

end LogRank.MatchingCover
