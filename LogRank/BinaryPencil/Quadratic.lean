module
public import LogRank.BinaryPencil.Polynomial
public import LogRank.BinaryPencil.Recovery

/-! Recover all values of a private quadratic exponent by a public coefficient transcript. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]


open Matrix

def coeff (A : (I → F) → Matrix U V F) (i j : I) := diff A (unit i) (unit j)

lemma derivative_rank {A : (I → F) → Matrix U V F} (h : Quadratic A) {s : ℕ}
    (hs : ∀ z, (A z).rank ≤ s) (i : I) (z : I → F) :
    (pencil (coeff A i) z).rank ≤ 4*s := by
  change (∑ j, z j • diff A (unit i) (unit j)).rank ≤ _
  rw [← mixed_formula h,diff]
  exact (rank_sub _ _).trans ((Nat.add_le_add
    ((rank_sub _ _).trans (Nat.add_le_add (hs _) (hs _)))
    ((rank_sub _ _).trans (Nat.add_le_add (hs _) (hs _)))).trans_eq (by omega))

def evaluate (x : U → F) (y : V → F) : Matrix U V F →+ F where
  toFun A := x ⬝ᵥ (A *ᵥ y)
  map_zero' := by simp
  map_add' := by intro A B;rw [add_mulVec,dotProduct_add]

variable (A : (I → F) → Matrix U V F) (u : X → U → F) (v : Y → V → F)
  (p : X → (I → F) → F) (q : Y → (I → F) → F)

omit [Fintype I] in
lemma diff_exponent (x : X) (y : Y) (d z : I → F) :
    diff (exponent A u v p q x y) d z =
      u x ⬝ᵥ (diff A d z *ᵥ v y) + diff (p x) d z + diff (q y) d z := by
  simp only [diff,exponent,sub_mulVec,dotProduct_sub]
  simp only [sub_eq_add_neg,neg_add]
  abel

theorem read_derivative (h : Quadratic A) {s : ℕ} (hs : ∀ z, (A z).rank ≤ s) (i : I) :
    ValueProtocol (fun x y j => diff (exponent A u v p q x y) (unit i) (unit j))
      (8*s + 2*Fintype.card I) := by
  have ht := shares (coeff A i) u v
    (fun x j => diff (p x) (unit i) (unit j))
    (fun y j => diff (q y) (unit i) (unit j)) (derivative_rank h hs i)
  rw [show 2 * (4*s) = 8*s by omega] at ht
  simpa only [forms,coeff,diff_exponent] using ht

theorem read_record (h : Quadratic A) {s : ℕ} (hs : ∀ z, (A z).rank ≤ s) :
    ValueProtocol (fun x y => record (exponent A u v p q x y)) (cost (Fintype.card I) s) := by
  let E := exponent A u v p q
  have ht (z) : ValueProtocol (fun x y => E x y z) (s+2) :=
    single (A z) u v (fun x => p x z) (fun y => q y z) (hs z)
  have h₁ := all_coordinates (fun x y i => E x y (unit i)) (fun i => ht (unit i))
  have h₂ := all_coordinates (fun x y i j => diff (E x y) (unit i) (unit j))
    (read_derivative A u v p q h hs)
  rw [cost,Nat.succ_mul,Nat.add_comm (Fintype.card I * _),Nat.add_assoc]
  exact combine (ht 0) (combine h₁ h₂ Prod.mk) Prod.mk

theorem recover_quadratic : RecoverQuadratic := by
  intro I U V X Y _ _ _ A u v p q s h hp hq hs
  let D := {f : (I → F) → F // Quadratic f}
  have : Nonempty D := ⟨⟨fun _ => 0,Quadratic.const _⟩⟩
  let E (x : X) (y : Y) : D := ⟨exponent A u v p q x y,
    ((h.map (evaluate (u x) (v y))).add (hp x)).add (hq y)⟩
  let f := fun z : D => record z.val
  have hi : Function.Injective f := fun x y he => Subtype.ext (record_unique x.property y.property he)
  have ht : ValueProtocol (fun x y => f (E x y)) (cost (Fintype.card I) s) :=
    read_record A u v p q h hs
  have hr := decode ht (fun t => (Function.invFun f t).val)
  simpa only [Function.leftInverse_invFun hi _,E] using hr

theorem phase_protocol : PhaseProtocol := by
  intro I U V X Y _ _ _ A u v p q s a h hp hq hs f b hb hf
  have ht := decide_with (recover_quadratic A u v p q s h hp hq hs)
    (fun e => Function.invFun b (∑ z, a z * phase (e z)))
  simpa only [← hf,Function.leftInverse_invFun hb _] using ht

lemma cost_upper (k s : ℕ) : cost k s ≤ 5*(1+k+s)^2 := by
  unfold cost
  nlinarith

end LogRank.BinaryPencil
