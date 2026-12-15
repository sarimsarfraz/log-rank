module
public import LogRank.ShortMoves.Geometry

/-! The short-move criterion with public-output protocols on the actual centers. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Matrix Real

variable {P Q X Y ι : Type} [Fintype P] [Fintype Q] [Fintype X] [Fintype Y]
  {I : X → Type} {J : Y → Type} [∀ x, Fintype (I x)] [∀ y, Fintype (J y)]

omit [Fintype P] [∀ x,Fintype (I x)] [∀ y,Fintype (J y)] in
theorem transfer (f : P → Q → Bool) (a : X → P) (b : Y → Q)
    (m : ∀ x, I x → P) (n : ∀ y, J y → Q)
    (ha : Antichain f a m) (hb : Antichain (flip f) b n) {d R : ℕ}
    (hd : ValueProtocol (difference f a b m n) d)
    (hr : (Matrix.of fun p q => LogRank.sign (f p q)).rank ≤ R) :
    Protocol (fun x y => f (a x) (b y)) (peelBudget ((1+3*d:ℕ):ℝ) R) :=
  box_protocol (project (leaves hd) ha hb).boxes LogRank.sign_injective
    ((center_rank f a b).trans hr)

def alphabet5 : Finset ℝ := {-2,-1,0,1,2}

lemma alphabet5_sep (a : ℝ) (ha : a ∈ alphabet5) (b : ℝ) (hb : b ∈ alphabet5)
    (hlt : a < b) : a+1 ≤ b := by
  simp only [alphabet5,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> norm_num at *

theorem antichains : ShortMoveBound := by
  intro P Q X Y ι _ _ _ _ _ I J _ _ f a b m n s t L A B R hr hrk hl ha hb he hs ht hx hy
  obtain ⟨u,v,hu,hv,hm⟩ := factor f a b m n s t hl ha hb he hs ht
  have hm' : ∀ i j, difference f a b m n i j ∈ alphabet5 := fun i j =>
    cell_range (f (a i.1) (b j.1)) (f (m i.1 i.2) (b j.1))
      (f (a i.1) (n j.1 j.2)) (f (m i.1 i.2) (n j.1 j.2))
  obtain ⟨d,hd,hc⟩ := alphabet _ _ R (1+4*L*A*B) u v hr (le_add_of_nonneg_right (by positivity))
    ((difference_rank f a b m n).trans hrk) hm' alphabet5_sep hu hv hm
  have hcard : alphabet5.card = 5 := by norm_num [alphabet5]
  rw [hcard,Nat.cast_ofNat] at hc
  exact ⟨_,transfer f a b m n hx hy hd hrk,final_budget hr ha hb hl hc⟩

theorem balanced [Fintype ι] (f : P → Q → Bool) (a : X → P) (b : Y → Q)
    (m : ∀ x, I x → P) (n : ∀ y, J y → Q)
    (s : P → ι → ℝ) (t : Q → ι → ℝ) (L A B : ℝ) (R : ℕ)
    (hr : 1 ≤ R) (hrk : (Matrix.of fun p q => LogRank.sign (f p q)).rank ≤ R)
    (hl : 0 < L) (ha : 0 < A) (hb : 0 < B)
    (he : ∀ p q, LogRank.sign (f p q) = L * (s p ⬝ᵥ t q))
    (hs : ∀ x i, (s (a x) - s (m x i)) ⬝ᵥ (s (a x) - s (m x i)) ≤ 4*A^2)
    (ht : ∀ y j, (t (b y) - t (n y j)) ⬝ᵥ (t (b y) - t (n y j)) ≤ 4*B^2)
    (hx : Balanced f a m) (hy : Balanced (flip f) b n) :
    ∃ d : ℕ, Protocol (fun x y => f (a x) (b y)) d ∧
      (d : ℝ) ≤ 10^20 * (1 + L*A*B) * (1 + log (2*(R:ℝ)))^3 :=
  antichains f a b m n s t L A B R hr hrk hl ha hb he hs ht hx.antichain hy.antichain

end LogRank.ShortMoves
