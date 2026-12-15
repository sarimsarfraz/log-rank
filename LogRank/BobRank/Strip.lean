module
public import LogRank.BobRank.Grid

/-!
# A column-constant corner reduces one strip

The corner has rank at most one. Sylvester's rank inequality gives
the sum of the two strip ranks at most the current rank plus one.
Thus the excess of rank over one halves on one of the two strips.
-/

@[expose] public section
noncomputable section
namespace LogRank.Ordered.Rank
open Finset Fractional
open scoped Classical Matrix

variable {X Y : Type} {f : X → Y → ℝ}
  {S U : Finset X} {T W : Finset Y} {a d r n : ℕ}


open Matrix Real TwoThirds

lemma strip (hu : U ⊆ S) (hw : W ⊆ T) (h : Column f U W) :
    rk f U T + rk f S W ≤ rk f S T + 1 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨I,_,hi,A,B,he⟩ := Factors.full (fun x : S => fun y : T => f x.val y.val)
  let u (x : U) : S := ⟨x.val,hu x.property⟩
  let w (y : W) : T := ⟨y.val,hw y.property⟩
  let L := Matrix.of (fun x : U => fun i => A i (u x))
  let R := Matrix.of (fun i => fun y : W => B i (w y))
  have h₁ : rk f U T ≤ L.rank := by
    have h : Matrix.of (fun x : U => fun y : T => f x.val y.val) = L * Matrix.of B := by
      ext x y
      exact he (u x) y
    change (Matrix.of (fun x : U => fun y : T => f x.val y.val)).rank ≤ L.rank
    rw [h]
    exact rank_mul_le_left _ _
  have h₂ : rk f S W ≤ R.rank := by
    have h : Matrix.of (fun x : S => fun y : W => f x.val y.val) =
        (Matrix.of fun x i => A i x) * R := by
      ext x y
      exact he x (w y)
    change (Matrix.of (fun x : S => fun y : W => f x.val y.val)).rank ≤ R.rank
    rw [h]
    exact rank_mul_le_right _ _
  have h₃ : L*R = vecMulVec (fun _ : U => (1:ℝ)) (fun y : W => v y) := by
    ext x y
    rw [vecMulVec_apply,one_mul]
    exact (he (u x) (w y)).symm.trans (hv x x.property y y.property)
  refine (Nat.add_le_add h₁ h₂).trans ((rank_mul_ge L R).trans ?_)
  rw [h₃,Nat.add_comm]
  exact Nat.add_le_add hi (rank_vecMulVec_le _ _)

lemma density {s t u w : ℕ} (ht : 0 < t) (hw : w ≤ t) (hl : s*t ≤ 2^a * (u*w)) :
    exp (-(a:ℝ)) * s ≤ (u:ℝ) := by
  have hu : s ≤ 2^a * u := Nat.le_of_mul_le_mul_right
    (hl.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw))) ht
  have hh : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have hp : (2:ℝ)^a ≤ exp a :=
    (pow_le_pow_left₀ (by norm_num) hh _).trans_eq (by rw [← exp_nat_mul,mul_one])
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact le_trans (by exact_mod_cast hu) (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg u))

lemma ready {B : ℕ} (hr : rk f S T ≤ 2^(n+1) + 1) (hh : Hereditary f S T a)
    (hlo : ∀ U ⊆ S, ∀ W ⊆ T, rk f U W ≤ 2^n + 1 → BobOn f U W B) :
    Ready f S T a B := by
  by_cases hs : S.Nonempty
  swap
  · exact Or.inl ⟨_,BobProtocol.leaf (fun _ => 0) _,fun x hx => (hs ⟨x,hx⟩).elim⟩
  by_cases ht : T.Nonempty
  swap
  · exact Or.inl ⟨_,BobProtocol.leaf (fun _ => 0) _,fun _ _ y hy => (ht ⟨y,hy⟩).elim⟩
  obtain ⟨U,hu,W,hw,hl,hc⟩ := hh _ Subset.rfl _ Subset.rfl hs ht
  have hp := strip hu hw hc
  rw [pow_succ] at hr
  by_cases h : rk f U T ≤ 2^n + 1
  · exact Or.inr (Or.inl ⟨U,hu,density (card_pos.mpr ht) (card_le_card hw) hl,
      hlo _ hu _ Subset.rfl h⟩)
  unfold Large at hl
  rw [Nat.mul_comm S.card,Nat.mul_comm U.card] at hl
  exact Or.inr (Or.inr ⟨W,hw,density (card_pos.mpr hs) (card_le_card hu) hl,
    hlo _ Subset.rfl _ hw (by omega)⟩)

end LogRank.Ordered.Rank
