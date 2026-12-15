module
public import Challenge
public import Mathlib.Algebra.Polynomial.Roots

/-! Query and protocol constructions, including exact bit accounting. -/
@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace LogRank

section Protocol
variable {X Y X' Y' : Type} {f : X → Y → Bool} {n : ℕ}

lemma Protocol.precomp (h : Protocol f n) (a : X' → X) (b : Y' → Y) :
    Protocol (fun x y => f (a x) (b y)) n := by
  induction h with
  | leaf c n => exact .leaf c n
  | alice q F n _ ih =>
    exact .alice (q ∘ a) (fun i x y => F i (a x) (b y)) n ih
  | bob q F n _ ih =>
    exact .bob (q ∘ b) (fun i x y => F i (a x) (b y)) n ih

lemma Protocol.flip (h : Protocol f n) : Protocol (fun y x => f x y) n := by
  induction h with
  | leaf c n => exact .leaf c n
  | alice q F n _ ih => exact .bob q (fun i y x => F i x y) n ih
  | bob q F n _ ih => exact .alice q (fun i y x => F i x y) n ih

lemma Protocol.send {k : ℕ} (a : X → Fin k → Bool) (F : (Fin k → Bool) → X → Y → Bool)
    (h : ∀ s, Protocol (F s) n) : Protocol (fun x y => F (a x) x y) (n + k) := by
  induction k with
  | zero =>
    have h0 : ∀ x, a x = (fun _ => false) := fun x => Subsingleton.elim _ _
    simp_rw [h0, Nat.add_zero]
    exact h _
  | succ k ih =>
    have hc (b : Bool) :=
      ih (fun x => Fin.tail (a x))
        (fun t => F (Fin.cons b t)) (fun t => h _)
    simpa only [Fin.cons_self_tail, Nat.add_succ] using
      Protocol.alice (fun x => a x 0)
        (fun b x y => F (Fin.cons b (Fin.tail (a x))) x y) (n + k) hc

lemma Protocol.exchange {k : ℕ} (a : X → Fin k → Bool) (b : Y → Fin k → Bool)
    (F : (Fin k → Bool) → (Fin k → Bool) → X → Y → Bool)
    (h : ∀ s t, Protocol (F s t) n) :
    Protocol (fun x y => F (a x) (b y) x y) (n + k + k) := by
  refine Protocol.send a (fun s x y => F s (b y) x y) ?_
  intro s
  exact (Protocol.send b (fun t y x => F s t x y) (fun t => (h s t).flip)).flip

end Protocol

variable {G : Type} [AddCommGroup G]

lemma ParityTree.mono {f : G → Bool} {a : ℕ} (h : ParityTree f a)
    {b : ℕ} (hab : a ≤ b) : ParityTree f b := by
  induction h generalizing b with
  | leaf c _ => exact .leaf c b
  | ask q F n _ ih =>
    cases b with
    | zero => omega
    | succ b => exact .ask q F b fun i => ih i (by omega)

lemma CharacterTree.mono {f : G → Bool} {a : ℕ} (h : CharacterTree f a)
    {b : ℕ} (hab : a ≤ b) : CharacterTree f b := by
  induction h generalizing b with
  | leaf c _ => exact .leaf c b
  | ask q F n _ ih =>
    set k := Nat.clog 2 (addOrderOf q)
    have h' := CharacterTree.ask q F (b - k)
      (fun i => ih i (by unfold k; omega))
    rwa [show b - k + Nat.clog 2 (addOrderOf q) = b by unfold k; omega] at h'

/-- Encode the possible answers by bit strings using the polynomial root bound. -/
lemma char_code [Fintype G] (q : AddChar G ℂ) :
    let k := Nat.clog 2 (addOrderOf q)
    ∃ (encode : G → Fin k → Bool) (decode : (Fin k → Bool) → ℂ),
      ∀ x, decode (encode x) = q x := by
  let S := (Polynomial.nthRoots (addOrderOf q) (1 : ℂ)).toFinset
  let k := Nat.clog 2 (addOrderOf q)
  have h (x : G) : q x ∈ S := by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (addOrderOf_pos q)]
    rw [← AddChar.nsmul_apply, addOrderOf_nsmul_eq_zero, AddChar.zero_apply]
  have hcard : Fintype.card S ≤ Fintype.card (Fin k → Bool) := by
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_nthRoots _ _).trans (Nat.le_pow_clog (by decide : 1 < 2) _))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have : Nonempty S := ⟨⟨q 0, h 0⟩⟩
  exact ⟨fun x => e ⟨q x, h x⟩, fun bits => (Function.invFun e bits).val,
    fun x => congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨q x, h x⟩)⟩

theorem CharacterTree.protocol [Fintype G] {f : G → Bool} {k : ℕ}
    (h : CharacterTree f k) : Protocol (fun x y => f (x + y)) (2 * k) := by
  induction h with
  | leaf c n => exact .leaf c _
  | ask q F n _ ih =>
    obtain ⟨a, d, hd⟩ := char_code q
    have hp := Protocol.exchange a a
      (fun s t x y => F (d s * d t) (x + y)) (fun s t => ih _)
    rw [show 2 * (n + Nat.clog 2 (addOrderOf q)) =
      2 * n + Nat.clog 2 (addOrderOf q) + Nat.clog 2 (addOrderOf q) by omega]
    simpa only [hd, AddChar.map_add_eq_mul] using hp

end LogRank
