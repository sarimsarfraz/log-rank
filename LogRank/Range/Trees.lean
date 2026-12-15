module

public import LogRank.RangeSpec
public import LogRank.Trees

/-! Sequential tests for the levels of a finite-range function. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LogRank
variable {G : Type} [AddCommGroup G] {X Y Z : Type} {n m : ℕ}

lemma ValueTree.pad {g : G → Z} (h : ValueTree g n) (m : ℕ) : ValueTree g (m + n) := by
  induction h with
  | leaf c _ => exact .leaf c _
  | ask q F n _ ih => rw [← Nat.add_assoc]; exact .ask q F (m + n) ih

lemma CharacterTree.follow {f : G → Bool} (h : CharacterTree f n)
    (F : Bool → G → Z) (hF : ∀ b, ValueTree (F b) m) :
    ValueTree (fun x => F (f x) x) (m + n) := by
  induction h with
  | leaf c a => simpa only [Nat.add_comm a m] using (hF c).pad a
  | ask q H a _ ih =>
    rw [← Nat.add_assoc]
    exact .ask q (fun z x => F (H z x) x) (m + a) ih

theorem value_tree_of_levels [Fintype G] (f : G → ℂ)
    (h : ∀ v, CharacterTree (fun x => decide (f x = v)) n) :
    ValueTree f ((univ.image f).card * n) := by
  have test (S : Finset ℂ) : ValueTree (fun x => if f x ∈ S then f x else 0) (S.card * n) := by
    induction S using Finset.induction_on with
    | empty => simpa using (ValueTree.leaf (G := G) (0 : ℂ) 0)
    | @insert v S hv ih =>
      let F (b : Bool) (x : G) := if b then v else if f x ∈ S then f x else 0
      have hF (b : Bool) : ValueTree (F b) (S.card * n) := by
        cases b
        · exact ih
        · exact .leaf v _
      rw [card_insert_of_notMem hv, Nat.succ_mul]
      convert (h v).follow F hF using 1
      funext x
      by_cases he : f x = v <;> simp [F, he]
  simpa using test (univ.image f)

lemma ValueProtocol.precomp {X' Y' : Type} {f : X → Y → Z} (h : ValueProtocol f n)
    (a : X' → X) (b : Y' → Y) : ValueProtocol (fun x y => f (a x) (b y)) n := by
  induction h with
  | leaf c _ => exact .leaf c _
  | alice q F n _ ih => exact .alice (q ∘ a) (fun i x y => F i (a x) (b y)) n ih
  | bob q F n _ ih => exact .bob (q ∘ b) (fun i x y => F i (a x) (b y)) n ih

lemma ValueProtocol.flip {f : X → Y → Z} (h : ValueProtocol f n) :
    ValueProtocol (fun y x => f x y) n := by
  induction h with
  | leaf c _ => exact .leaf c _
  | alice q F n _ ih => exact .bob q (fun i y x => F i x y) n ih
  | bob q F n _ ih => exact .alice q (fun i y x => F i x y) n ih

lemma ValueProtocol.send (a : X → Fin m → Bool) (F : (Fin m → Bool) → X → Y → Z)
    (h : ∀ s, ValueProtocol (F s) n) : ValueProtocol (fun x y => F (a x) x y) (n + m) := by
  induction m with
  | zero =>
    have h0 : ∀ x, a x = (fun _ => false) := fun x => Subsingleton.elim _ _
    simp_rw [h0, Nat.add_zero]
    exact h _
  | succ m ih =>
    have hc (b : Bool) :=
      ih (fun x => Fin.tail (a x)) (fun t => F (Fin.cons b t)) (fun t => h _)
    simpa only [Fin.cons_self_tail, Nat.add_succ] using
      ValueProtocol.alice (fun x => a x 0)
        (fun b x y => F (Fin.cons b (Fin.tail (a x))) x y) (n + m) hc

theorem ValueTree.protocol [Fintype G] {f : G → Z} (h : ValueTree f n) :
    ValueProtocol (fun x y => f (x + y)) (2 * n) := by
  induction h with
  | leaf c _ => exact .leaf c _
  | ask q F k _ ih =>
    obtain ⟨a, d, hd⟩ := char_code q
    let l := Nat.clog 2 (addOrderOf q)
    have hp (s : Fin l → Bool) := ValueProtocol.send a
      (fun t y x => F (d s * d t) (x + y)) (fun t => (ih _).flip)
    have hp' := ValueProtocol.send a (fun s x y => F (d s * d (a y)) (x + y))
      (fun s => (hp s).flip)
    rw [show 2 * (k + Nat.clog 2 (addOrderOf q)) =
      2 * k + Nat.clog 2 (addOrderOf q) + Nat.clog 2 (addOrderOf q) by omega]
    simpa only [hd, AddChar.map_add_eq_mul] using hp'

end LogRank
