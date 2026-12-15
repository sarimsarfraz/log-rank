module
public import LogRank.Fractional.Rank

/-!
# Fractional covers from group products

A shift g tests whether xg⁻¹ belongs to A and gy belongs to B. Every
representation of xy as ab yields one such shift. The theorem allows a
restricted shift set and arbitrary maps of the two input domains.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Matrix Real
open scoped Classical

variable {G X Y : Type} [Group G] [Fintype X] [Fintype Y] {K : Type*} [Field K]

def representations (A B : Finset G) (z : G) : Finset (G × G) :=
  (A ×ˢ B).filter fun p => p.1 * p.2 = z

lemma mem_representations {A B : Finset G} {z : G} {p : G × G} :
    p ∈ representations A B z ↔ (p.1 ∈ A ∧ p.2 ∈ B) ∧ p.1*p.2 = z := by
  simp [representations]

lemma shift_of_representation {A B : Finset G} {x y : G} {p : G × G}
    (hp : p ∈ representations A B (x*y)) :
    x * (p.1⁻¹*x)⁻¹ = p.1 ∧ (p.1⁻¹*x)*y = p.2 := by
  refine ⟨by simp,?_⟩
  rw [mul_assoc,← (mem_representations.mp hp).2,inv_mul_cancel_left]

lemma representation_shifts (A B W : Finset G) (x y : G)
    (hw : ∀ p ∈ representations A B (x*y), p.1⁻¹*x ∈ W) :
    (representations A B (x*y)).card ≤ (W.filter fun g => x*g⁻¹ ∈ A ∧ g*y ∈ B).card := by
  refine card_le_card_of_injOn (fun p => p.1⁻¹*x) ?_ ?_
  · intro p hp
    have he := shift_of_representation hp
    refine mem_filter.mpr ⟨hw p hp,?_⟩
    rw [he.1,he.2]
    exact (mem_representations.mp hp).1
  intro p hp q hq he
  have hp' := shift_of_representation hp
  have hq' := shift_of_representation hq
  change p.1⁻¹*x = q.1⁻¹*x at he
  rw [he] at hp'
  exact Prod.ext (hp'.1.symm.trans hq'.1) (hp'.2.symm.trans hq'.2)

def products (f : G → K) : Matrix G G K := Matrix.of fun x y => f (x*y)

lemma shift_rank (f : G → K) (A B : Finset G) (u : X → G) (v : Y → G) (g : G) :
    rankOn (Matrix.of fun x y => f (u x * v y))
      (univ.filter fun x => u x * g⁻¹ ∈ A) (univ.filter fun y => g * v y ∈ B) ≤
      rankOn (products f) A B := by
  let U := univ.filter fun x => u x * g⁻¹ ∈ A
  let V := univ.filter fun y => g * v y ∈ B
  let i : U → A := fun x => ⟨u x * g⁻¹,(mem_filter.mp x.property).2⟩
  let j : V → B := fun y => ⟨g * v y,(mem_filter.mp y.property).2⟩
  let N := (products f).submatrix (fun a : A => a.val) (fun b : B => b.val)
  have he : (Matrix.of fun x y => f (u x * v y)).submatrix (fun x : U => x.val)
      (fun y : V => y.val) = N.submatrix i j := by
    ext x y
    simp [N,products,i,j,mul_assoc]
  unfold rankOn
  rw [he]
  exact N.rank_submatrix_le i j

variable [Fintype G] {r : ℕ} {δ : ℝ}

theorem product_rank_on (f : G → K) (A B W : Finset G) (u : X → G) (v : Y → G)
    (hw : W.Nonempty) (hr : 1 ≤ r) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hrank : rankOn (products f) A B ≤ r)
    (hc : ∀ x y, δ * W.card ≤ ((representations A B (u x*v y)).card:ℝ))
    (hs : ∀ x y, ∀ p ∈ representations A B (u x*v y), p.1⁻¹ * u x ∈ W) :
    log (2 + ((Matrix.of fun x y => f (u x * v y)).rank:ℝ)) ≤
      48 * (δ⁻¹)^2 * log (2 * (r:ℝ) / δ) := by
  have hw' : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hw)
  let w (g : G) := if g ∈ W then (W.card:ℝ)⁻¹ else 0
  have hnn (g : G) : 0 ≤ w g := by unfold w; split <;> positivity
  have ht : ∑ g, w g = 1 := by
    unfold w
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ hw'.ne']
  refine rank_bound_weights _ w (fun g => univ.filter fun x => u x * g⁻¹ ∈ A)
    (fun g => univ.filter fun y => g * v y ∈ B) hnn ht hr hd hd'
    (fun g _ => (shift_rank f A B u v g).trans hrank) ?_
  intro x y
  let U := W.filter fun g => u x*g⁻¹ ∈ A ∧ g*v y ∈ B
  have hh : δ * W.card ≤ (U.card:ℝ) :=
    (hc x y).trans (Nat.cast_le.mpr (representation_shifts A B W _ _ (hs x y)))
  have he : δ ≤ (U.card:ℝ) * (W.card:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hw']
    exact hh
  refine he.trans_eq ?_
  rw [← nsmul_eq_mul,← sum_const]
  unfold U
  rw [sum_filter]
  conv_lhs =>
    arg 1
    rw [show W = univ.filter (· ∈ W) by ext; simp]
  rw [sum_filter]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : g ∈ W <;> simp [w,hg]

theorem product_rank (f : G → K) (A B : Finset G) (hr : 1 ≤ r) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hrank : rankOn (products f) A B ≤ r)
    (hc : ∀ z, δ * (Fintype.card G:ℝ) ≤ ((representations A B z).card:ℝ)) :
    log (2 + ((products f).rank:ℝ)) ≤ 48 * (δ⁻¹)^2 * log (2 * (r:ℝ) / δ) :=
  product_rank_on f A B univ id id univ_nonempty hr hd hd' hrank
    (fun x y => by rw [card_univ]; exact hc (x*y)) (fun _ _ _ _ => mem_univ _)

end LogRank.Fractional
