module
public import LogRank.BinaryPencil.Spec
public import LogRank.Range.Trees

/-! Fixed-length binary encodings and protocols for vectors of values. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise


open Module
variable {X Y Z W T I : Type} {n m : ℕ}

lemma grow {f : X → Y → Z} (h : ValueProtocol f n) (hn : n ≤ m) : ValueProtocol f m := by
  induction h generalizing m with
  | leaf c _ => exact .leaf c _
  | alice q F a _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .alice q F m fun i => ih i (by omega)
  | bob q F a _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .bob q F m fun i => ih i (by omega)

lemma decode {f : X → Y → Z} (h : ValueProtocol f n) (g : Z → W) :
    ValueProtocol (fun x y => g (f x y)) n := by
  induction h with
  | leaf _ _ => exact .leaf _ _
  | alice q F a _ ih => exact .alice q (fun b x y => g (F b x y)) a ih
  | bob q F a _ ih => exact .bob q (fun b x y => g (F b x y)) a ih

lemma decide_with {f : X → Y → Z} (h : ValueProtocol f n) (g : Z → Bool) :
    Protocol (fun x y => g (f x y)) n := by
  induction h with
  | leaf _ _ => exact .leaf _ _
  | alice q F a _ ih => exact .alice q (fun b x y => g (F b x y)) a ih
  | bob q F a _ ih => exact .bob q (fun b x y => g (F b x y)) a ih

lemma follow {f : X → Y → Z} (h : ValueProtocol f n)
    (J : Z → X → Y → T) (k : ∀ z, ValueProtocol (J z) m) :
    ValueProtocol (fun x y => J (f x y) x y) (n+m) := by
  induction h with
  | leaf c n => exact grow (k c) (Nat.le_add_left _ _)
  | alice q F a _ ih =>
    rw [Nat.succ_add]
    exact .alice q (fun b x y => J (F b x y) x y) _ ih
  | bob q F a _ ih =>
    rw [Nat.succ_add]
    exact .bob q (fun b x y => J (F b x y) x y) _ ih

lemma combine {f : X → Y → Z} {g : X → Y → W} (h : ValueProtocol f n)
    (k : ValueProtocol g m) (op : Z → W → T) :
    ValueProtocol (fun x y => op (f x y) (g x y)) (n+m) := by
  exact follow h (fun z x y => op z (g x y)) (fun z => decode k (op z))

lemma all_coordinates [Fintype I] [Zero Z] (f : X → Y → I → Z)
    (h : ∀ i, ValueProtocol (fun x y => f x y i) n) :
    ValueProtocol f (Fintype.card I * n) := by
  have aux (S : Finset I) :
      ValueProtocol (fun x y i => if i ∈ S then f x y i else 0) (S.card*n) := by
    induction S using Finset.induction_on with
    | empty => simpa using (ValueProtocol.leaf (X := X) (Y := Y) (fun _ : I => (0 : Z)) 0)
    | @insert i S hi ih =>
      rw [card_insert_of_notMem hi,Nat.succ_mul]
      convert combine ih (h i) (fun v a j => if j = i then a else v j) using 1
      funext x y j
      by_cases he : j = i <;> simp [he]
  simpa using aux univ

def bit : F ≃ Bool := Fintype.equivOfCardEq (by rw [ZMod.card,Fintype.card_bool])

def word [Fintype I] : (I → F) ≃ (Fin (Fintype.card I) → Bool) :=
  Equiv.arrowCongr (Fintype.equivFin I) bit

def wordSpace (T : Type) [AddCommGroup T] [Module F T] [FiniteDimensional F T] :
    T ≃ (Fin (finrank F T) → Bool) :=
  (finBasis F T).equivFun.toEquiv.trans (Equiv.arrowCongr (Equiv.refl _) bit)

def wordDual (T : Type) [AddCommGroup T] [Module F T] [FiniteDimensional F T] :
    Dual F T ↪ (Fin (finrank F T) → Bool) where
  toFun f i := bit (f (finBasis F T i))
  inj' _ _ he := (finBasis F T).ext fun i => bit.injective (congrFun he i)

lemma transmit [Nonempty T] (e : T ↪ (Fin m → Bool)) (a : X → T) (J : T → X → Y → Z)
    (h : ∀ t, ValueProtocol (J t) n) :
    ValueProtocol (fun x y => J (a x) x y) (n+m) := by
  simpa only [Function.comp_apply,Function.leftInverse_invFun e.injective _] using
    ValueProtocol.send (e ∘ a) (fun v => J (Function.invFun e v)) (fun v => h _)

lemma from_alice [Nonempty T] (e : T ↪ (Fin m → Bool)) (a : X → T) :
    ValueProtocol (fun x (_ : Y) => a x) m := by
  simpa only [zero_add] using
    transmit (Y := Y) e a (fun t _ _ => t) (fun _ => .leaf _ 0)

lemma from_bob [Nonempty T] (e : T ↪ (Fin m → Bool)) (a : Y → T) :
    ValueProtocol (fun (_ : X) y => a y) m := (from_alice e a).flip

lemma share [Fintype I] (a : X → I → F) (b : Y → I → F) :
    ValueProtocol (fun x y i => a x i + b y i) (2*Fintype.card I) := by
  rw [two_mul]
  exact combine (from_alice word.toEmbedding a) (from_bob word.toEmbedding b) (· + ·)

end LogRank.BinaryPencil
