module

public import LogRank.GroupProtocol.Rank
public import LogRank.Products.Protocol

/-!
# One round of the nonabelian rank reduction

The rank dichotomy determines who speaks first. Representatives of
right cosets and left cosets are kept separate, since no normality is assumed.
-/
@[expose] public section
noncomputable section
open scoped Classical
namespace LogRank
variable {G : Type} [Group G] [Fintype G]

namespace GroupProtocol

lemma left_cosets (H : Subgroup G) :
    ∃ (i : G → Fin H.index) (u : Fin H.index → G) (A : G → H),
      ∀ x, x = u (i x) * (A x : G) := by
  let e : (G ⧸ H) ≃ Fin H.index :=
    Fintype.equivFinOfCardEq (by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card])
  let i (x : G) := e (QuotientGroup.mk x)
  let u (j : Fin H.index) := (e.symm j).out
  have h (x : G) : (u (i x))⁻¹ * x ∈ H := by
    apply QuotientGroup.eq.mp
    simp only [u, i, Equiv.symm_apply_apply]
    exact Quotient.out_eq _
  exact ⟨i, u, fun x => ⟨_, h x⟩, fun x => (mul_inv_cancel_left _ _).symm⟩

lemma right_cosets (H : Subgroup G) :
    ∃ (i : G → Fin H.index) (u : Fin H.index → G) (A : G → H),
      ∀ x, x = (A x : G) * u (i x) := by
  obtain ⟨i, u, A, h⟩ := left_cosets H
  refine ⟨fun x => i x⁻¹, fun j => (u j)⁻¹, fun x => (A x⁻¹)⁻¹, fun x => ?_⟩
  simpa only [inv_inv, mul_inv_rev, Subgroup.coe_inv] using congrArg Inv.inv (h x⁻¹)

lemma row_protocol (f : G → Bool) (g : G) (H : Subgroup G) (n : ℕ)
    (h : ∀ v : G, Protocol (fun x y : H => f (g * ↑(x * y) * v)) n) :
    Protocol (fun x y => f (x * y)) (n + Nat.clog 2 H.index + Nat.clog 2 H.index) := by
  obtain ⟨i, u, A, hu⟩ := right_cosets H
  let a (x : G) := i (g⁻¹ * x)
  let b (j : Fin H.index) (y : G) := i (u j * y)
  let F (j k : Fin H.index) (x y : G) :=
    f (g * ↑(A (g⁻¹ * x) * A (u j * y)) * u k)
  have hF (j k : Fin H.index) : Protocol (F j k) n :=
    (h (u k)).precomp (fun x => A (g⁻¹ * x)) (fun y => A (u j * y))
  have hB (j : Fin H.index) :
      Protocol (fun x y => F j (b j y) x y) (n + Nat.clog 2 H.index) :=
    (Protocol.select (b j) (fun k y x => F j k x y) (fun k => (hF j k).flip)).flip
  have he (x y : G) : F (a x) (b (a x) y) x y = f (x * y) := by
    unfold F b a
    rw [Subgroup.coe_mul, mul_assoc g, mul_assoc, ← hu, ← mul_assoc _ (u _),
      ← hu, ← mul_assoc, mul_inv_cancel_left]
  simpa only [he] using Protocol.select a (fun j x y => F j (b j y) x y) hB

lemma column_protocol (f : G → Bool) (H : Subgroup G) (n : ℕ)
    (h : ∀ u : G, Protocol (fun x y : H => f (u * ↑(x * y) * 1)) n) :
    Protocol (fun x y => f (x * y)) (n + Nat.clog 2 H.index + Nat.clog 2 H.index) := by
  obtain ⟨i, u, A, hu⟩ := left_cosets H
  let a (j : Fin H.index) (x : G) := i (x * u j)
  let F (j k : Fin H.index) (x y : G) := f (u k * ↑(A (x * u j) * A y) * 1)
  have hF (j k : Fin H.index) : Protocol (F j k) n :=
    (h (u k)).precomp (fun x => A (x * u j)) A
  have hA (j : Fin H.index) :
      Protocol (fun x y => F j (a j x) x y) (n + Nat.clog 2 H.index) :=
    Protocol.select (a j) (F j) (hF j)
  have he (x y : G) : F (i y) (a (i y) x) x y = f (x * y) := by
    unfold F a
    rw [mul_one, Subgroup.coe_mul, ← mul_assoc, ← hu, mul_assoc, ← hu]
  simpa only [he] using (Protocol.select i
    (fun j y x => F j (a j x) x y) (fun j => (hA j).flip)).flip

end GroupProtocol

/-- A constant left coset halves the rank excess over one on every branch. -/
theorem constant_coset_step (f : G → Bool) (g : G) (H : Subgroup G)
    (hc : ∀ x : H, f (g * x) = f g) (n : ℕ)
    (h : ∀ u v : G, 2 * (productMatrix (fun x : H => f (u * x * v))).rank ≤
      (productMatrix f).rank + 1 →
      Protocol (fun x y : H => f (u * ↑(x * y) * v)) n) :
    Protocol (fun x y => f (x * y)) (n + Nat.clog 2 H.index + Nat.clog 2 H.index) := by
  rcases coset_rank_dichotomy f g H hc with hr | hc'
  · exact GroupProtocol.row_protocol f g H n fun v => h g v (hr v)
  · exact GroupProtocol.column_protocol f H n fun u => h u 1 (hc' u)

/-- Every rank-one sign multiplication matrix costs at most two bits. -/
theorem rank_one_protocol (f : G → Bool) (hr : (productMatrix f).rank = 1) :
    Protocol (fun x y => f (x * y)) 2 := by
  have he := Products.row_expansion f
  rw [hr] at he
  obtain ⟨a, c, h⟩ := he
  simp only [Fin.sum_univ_one] at h
  have hf (x y : G) : f (x * y) = if f x = f 1 then f y else !(f y) := by
    have hid : sign (f (x * y)) * sign (f 1) = sign (f x) * sign (f y) := by
      have aux : sign (f (x * y)) * sign (f (1 * 1)) =
          sign (f (x * 1)) * sign (f (1 * y)) := by
        rw [h x y, h 1 1, h x 1, h 1 y]
        ring
      simpa only [mul_one, one_mul] using aux
    cases h1 : f 1 <;> cases hx : f x <;> cases hy : f y <;> cases hz : f (x * y) <;>
      norm_num [h1, hx, hy, hz, sign] at hid <;> decide
  simp_rw [hf]
  exact Protocol.exchange (k := 1) (n := 0) (fun x _ => f x) (fun y _ => f y)
    (fun i j _ _ => if i 0 = f 1 then j 0 else !(j 0)) (fun _ _ => .leaf _ _)

end LogRank
