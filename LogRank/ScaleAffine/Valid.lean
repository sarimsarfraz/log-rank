module

public import LogRank.ScaleAffine.Pair
public import LogRank.ScaleAffine.Count
public import LogRank.ScaleModel.Tensor

/-!
# Allowed words and their real moment bounds
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

variable {D V X Z I J : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {m : ℕ} {B : ℝ}
  {ν : Law X} {H : Fields D V X Z} {guard : Guard D V Z}
  {A : Matrix (J → Z) (I → Z) ℝ} {f : I → Role D V} {g : J → Role D V}

structure Allowed (guard : Guard D V Z) (m : ℕ)
    (A : Matrix (J → Z) (I → Z) ℝ) (f : I → Role D V) (g : J → Role D V) : Prop where
  len : Fintype.card I + Fintype.card J ≤ m
  validL : ∀ i, (f i).valid
  validR : ∀ j, (g j).valid
  small : Small A
  labels : guard.ok A f g

lemma Allowed.flip (h : Allowed guard m A f g) : Allowed guard m Aᵀ g f :=
  ⟨(Nat.add_comm _ _).trans_le h.len,h.validR,h.validL,h.small.transpose,guard.flip h.labels⟩

lemma Allowed.change (h : Allowed guard m A f g) {i : I} (hi : (f i).active)
    {t : Role D V} (ht : t.valid) : Allowed guard m A (update f i t) g := by
  refine ⟨h.len,?_,h.validR,h.small,guard.update h.labels i hi t⟩
  intro k
  by_cases hk : k = i
  · subst k; rwa [update_self]
  rw [update_of_ne hk]
  exact h.validL k

lemma Allowed.both (h : Allowed guard m A f g) {i : I} {j : J}
    (hi : (f i).active) (hj : (g j).active)
    {x y : V → ℝ} (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) :
    Allowed guard m A (update f i (.fixed x)) (update g j (.fixed y)) := by
  simpa only [transpose_transpose] using
    (((h.change hi (t := .fixed x) hx).flip.change hj (t := .fixed y) hy).flip)

structure Bounded (ν : Law X) (H : Fields D V X Z) (B : ℝ) : Prop where
  size : 1 ≤ B
  high : Bdd ν H.F B
  base : Bdd ν H.G B
  old : ∀ i, Bdd ν (H.d i) B
  op : ∀ x, 0 < ν x → Bound (H.L x) B

lemma Bounded.eval (h : Bounded ν H B) {s : Role D V} (hs : s.valid) :
    Bdd ν (H.eval s) B := by
  cases s with
  | F => exact h.high
  | G => exact h.base
  | fixed y =>
    exact fun x hx => (h.op x hx y).trans (mul_le_of_le_one_right (zero_le_one.trans h.size) hs)
  | old i => exact h.old i

lemma Bounded.word (h : Bounded ν H B) (hf : ∀ i, (f i).valid)
    {x : X} (hx : 0 < ν x) :
    vnorm (product (fun i => H.eval (f i) x)) ≤ B ^ Fintype.card I := by
  simpa only [prod_const,card_univ] using
    product_le (U := fun _ : I => Z) (a := fun _ => B)
      (v := fun i => H.eval (f i) x) (fun i => h.eval (hf i) x hx)

lemma Bounded.observed (h : Bounded ν H B) (ha : Allowed guard m A f g) :
    |ScaleAffine.observed ν H A f g| ≤ B^m := by
  refine (ν.abs_E_le _).trans (ν.E_le_of_forall_le (fun x hx => ?_))
  refine (dot_bound _ _).trans ((mul_le_mul (h.word ha.validR hx)
    ((vnorm_small ha.small _).trans (h.word ha.validL hx)) (vnorm_nn _)
      (pow_nonneg (zero_le_one.trans h.size) _)).trans ?_)
  rw [← pow_add,add_comm]
  exact pow_le_pow_right₀ h.size ha.len

end LogRank.ScaleAffine
