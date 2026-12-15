module
public import LogRank.TwoThirds.Values
public import LogRank.Range.Trees

/-! Binary encodings of an arbitrary finite output set. -/
@[expose] public section
noncomputable section
namespace LogRank.Alphabet
open Finset Matrix Module Real
open scoped Classical

variable {X Y : Type} {ι K : Type*} [Field K] {m n : ℕ}

variable {Z : Type} {G : Type} [AddCommGroup G]

lemma code [Nonempty Z] (S : Finset Z) {b : ℕ} (hb : S.card ≤ b) :
    ∃ (e : Z → Fin (Nat.clog 2 b) → Bool) (d : (Fin (Nat.clog 2 b) → Bool) → Z),
      ∀ z ∈ S, d (e z) = z := by
  have hc : Fintype.card S ≤ Fintype.card (Fin (Nat.clog 2 b) → Bool) := by
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact hb.trans (Nat.le_pow_clog (by decide) _)
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hc
  let e (z : Z) : Fin (Nat.clog 2 b) → Bool := if h : z ∈ S then a ⟨z,h⟩ else fun _ => false
  let d (w : Fin (Nat.clog 2 b) → Bool) : Z :=
    if h : ∃ z, a z = w then h.choose.val else Classical.arbitrary Z
  refine ⟨e,d,fun z hz => ?_⟩
  have h : ∃ y, a y = e z := ⟨⟨z,hz⟩,by simp [e,hz]⟩
  have he : a h.choose = a ⟨z,hz⟩ := h.choose_spec.trans (by simp [e,hz])
  exact (dite_eq_left h).trans (congrArg Subtype.val (a.injective he))

theorem protocol_bits (F : X → Y → Fin m → Bool)
    (d : (Fin m → Bool) → Z) (h : ∀ i, Protocol (fun x y => F x y i) n) :
    ValueProtocol (fun x y => d (F x y)) (m*n) := by
  induction m with
  | zero =>
    have h₀ : ∀ x y, F x y = fun _ => false := fun _ _ => Subsingleton.elim _ _
    simp_rw [h₀]
    exact .leaf _ _
  | succ m ih =>
    have ht (b : Bool) := ih (fun x y => Fin.tail (F x y))
      (fun s => d (Fin.cons b s)) (fun i => h i.succ)
    rw [Nat.succ_mul]
    simpa only [Fin.cons_self_tail] using
      (h 0).followValue (fun b x y => d (Fin.cons b (Fin.tail (F x y)))) ht

theorem tree_bits (F : G → Fin m → Bool)
    (d : (Fin m → Bool) → Z) (h : ∀ i, CharacterTree (fun x => F x i) n) :
    ValueTree (fun x => d (F x)) (m*n) := by
  induction m with
  | zero =>
    have h₀ : ∀ x, F x = fun _ => false := fun _ => Subsingleton.elim _ _
    simp_rw [h₀]
    exact .leaf _ _
  | succ m ih =>
    have ht (b : Bool) := ih (fun x => Fin.tail (F x))
      (fun s => d (Fin.cons b s)) (fun i => h i.succ)
    rw [Nat.succ_mul]
    simpa only [Fin.cons_self_tail] using
      (h 0).follow (fun b x => d (Fin.cons b (Fin.tail (F x)))) ht

lemma from_value (h : Z → Bool) {f : X → Y → Z} (hf : ValueProtocol f n) :
    Protocol (fun x y => h (f x y)) n := by
  induction hf with
  | leaf _ _ => exact .leaf _ _
  | alice q F n _ ih => exact .alice q (fun b x y => h (F b x y)) n ih
  | bob q F n _ ih => exact .bob q (fun b x y => h (F b x y)) n ih

end LogRank.Alphabet
