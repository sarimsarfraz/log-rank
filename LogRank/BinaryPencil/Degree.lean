module
public import LogRank.BinaryPencil.DegreeSpec
public import LogRank.BinaryPencil.Quadratic

/-! An affine base case from compression and induction by binary directional differences. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]


open Matrix

section Reconstruction
variable {T : Type} [AddCommGroup T]

omit [Fintype I] in
lemma affine_iff (f : (I → F) → T) :
    Degree 1 f ↔ ∀ z w, f (z+w) - f 0 = (f z - f 0) + (f w - f 0) := by
  simp only [Degree,step,zero_add]
  constructor
  · intro h z w
    rw [← h w z]
    abel
  intro h z w
  have he := h w z
  calc
    _ = f (w+z) - f 0 - (f w - f 0) := by abel
    _ = _ := by rw [he];abel

omit [Fintype I] in
theorem degree_two (f : (I → F) → T) : Degree 2 f ↔ Quadratic f := by
  rw [Degree,Quadratic]
  simp only [affine_iff,step,diff,zero_add]

def increments (f : (I → F) → T) := (f 0,fun i => step f (unit i))

theorem increments_injective : Function.Injective (increments (I := I) (T := T)) := by
  intro f g he
  have hz : f 0 = g 0 := congrArg Prod.fst he
  have hs (i : I) (z : I → F) : f (z+unit i)-f z = g (z+unit i)-g z :=
    congrFun (congrFun (congrArg Prod.snd he) i) z
  ext z
  have aux (S : Finset I) : f (∑ i ∈ S, z i • unit i) = g (∑ i ∈ S, z i • unit i) := by
    induction S using Finset.induction_on with
    | empty => simpa using hz
    | @insert i S hi ih =>
      rw [sum_insert hi]
      rcases bit_cases (z i) with h|h
      · rw [h,zero_smul,zero_add,ih]
      rw [h,one_smul,add_comm]
      have hd := hs i (∑ j ∈ S, z j • unit j)
      rw [ih] at hd
      exact sub_left_inj.mp hd
  simpa only [decompose] using aux univ

def linearPart (f : (I → F) → T) (i : I) := f (unit i) - f 0

omit [Fintype I] in
lemma step_affine {f : (I → F) → T} (h : Degree 1 f) (i : I) (z : I → F) :
    step f (unit i) z = linearPart f i := by
  change f (z+unit i) - f z = f (unit i) - f 0
  have he := (affine_iff f).mp h z (unit i)
  calc
    _ = f (z+unit i) - f 0 - (f z - f 0) := by abel
    _ = _ := by rw [he];abel

end Reconstruction

lemma affine_rank {A : (I → F) → Matrix U V F} (h : Degree 1 A) {s : ℕ}
    (hs : ∀ z, (A z).rank ≤ s) (z : I → F) :
    (pencil (linearPart A) z).rank ≤ 2*s := by
  have he : A z - A 0 = pencil (linearPart A) z :=
    additive_formula (fun z => A z - A 0) ((affine_iff _).mp h) z
  rw [← he,two_mul]
  exact (rank_sub _ _).trans (Nat.add_le_add (hs _) (hs _))

omit [Fintype I] in
lemma step_exponent (A : (I → F) → Matrix U V F)
    (u : X → U → F) (v : Y → V → F)
    (p : X → (I → F) → F) (q : Y → (I → F) → F)
    (x : X) (y : Y) (d : I → F) :
    step (exponent A u v p q x y) d =
    exponent (step A d) u v (fun x => step (p x) d) (fun y => step (q y) d) x y := by
  funext z
  simp only [step,exponent,sub_mulVec,dotProduct_sub]
  simp only [sub_eq_add_neg,neg_add]
  abel

lemma by_steps (g : X → Y → (I → F) → F) {n m : ℕ}
    (h₀ : ValueProtocol (fun x y => g x y 0) n)
    (h : ∀ i, ValueProtocol (fun x y => step (g x y) (unit i)) m) :
    ValueProtocol g (n+Fintype.card I*m) := by
  have ht : ValueProtocol (fun x y => increments (g x y)) (n+Fintype.card I*m) :=
    combine h₀ (all_coordinates _ h) Prod.mk
  simpa only [Function.leftInverse_invFun increments_injective _] using
    decode ht (Function.invFun increments)

lemma cost_successor (d k s : ℕ) :
    (s+2) + k * degreeCost d k (2*s) ≤ degreeCost (d+1) k s := by
  let C := 5 * 2^d * (k+1)^d
  have hc : 0 < C := by unfold C;positivity
  calc
    _ ≤ 2*C*(k+s+1) + k * (C * (2*(k+s+1))) := by
      exact Nat.add_le_add (by nlinarith)
        (Nat.mul_le_mul_left k (Nat.mul_le_mul_left C (by omega)))
    _ = _ := by unfold C degreeCost;rw [pow_succ,pow_succ];ring

theorem recover_any : RecoverAny := by
  intro I U V X Y _ _ _ A u v p q d
  induction d generalizing A p q with
  | zero =>
    intro s h hp hq hs
    have h₀ : ValueProtocol (fun x y => exponent A u v p q x y 0) (s+2) :=
      single (A 0) u v (fun x => p x 0) (fun y => q y 0) (hs 0)
    have ht := shares (linearPart A) u v (fun x => linearPart (p x))
      (fun y => linearPart (q y)) (affine_rank h hs)
    have he (x : X) (y : Y) (i : I) (z : I → F) :
        step (exponent A u v p q x y) (unit i) z =
          forms (linearPart A) (u x) (v y) i + linearPart (p x) i + linearPart (q y) i := by
      rw [step_exponent,exponent,step_affine h,step_affine (hp x),step_affine (hq y)]
      rfl
    have hi := combine h₀ ht (fun z d => (z,fun i (_ : I → F) => d i))
    have hr : ValueProtocol (fun x y => increments (exponent A u v p q x y))
        (s+2+(2*(2*s)+2*Fintype.card I)) := by
      unfold increments
      simp_rw [show ∀ x y i, step (exponent A u v p q x y) (unit i) =
        fun _ => forms (linearPart A) (u x) (v y) i +
          linearPart (p x) i + linearPart (q y) i from fun x y i => funext (he x y i)]
      exact hi
    have h' := decode hr (Function.invFun increments)
    simp only [Function.leftInverse_invFun increments_injective _] at h'
    apply grow h'
    simp only [degreeCost,pow_zero]
    omega
  | succ d ih =>
    intro s h hp hq hs
    apply grow _ (cost_successor d (Fintype.card I) s)
    apply by_steps
    · exact single (A 0) u v (fun x => p x 0) (fun y => q y 0) (hs 0)
    intro i
    simp_rw [step_exponent]
    exact ih _ _ _ (2*s) (h (unit i)) (fun x => hp x (unit i)) (fun y => hq y (unit i))
      fun z => (rank_sub _ _).trans ((Nat.add_le_add (hs _) (hs _)).trans_eq (two_mul s).symm)

theorem phase_any : PhaseAny := by
  intro I U V X Y _ _ _ A u v p q d s a h hp hq hs f b hb hf
  have ht := decide_with (recover_any A u v p q d s h hp hq hs)
    (fun e => Function.invFun b (∑ z, a z * phase (e z)))
  simpa only [← hf,Function.leftInverse_invFun hb _] using ht

end LogRank.BinaryPencil
