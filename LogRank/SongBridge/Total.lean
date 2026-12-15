module
public import LogRank.SongBridge

/-!
# The general matrix protocol bound, including rank zero

For an injective Boolean encoding, a matrix of rank zero is constant.
The exact cost is zero even if one of the domains is empty.
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang
open Fractional Matrix Finset Real
open scoped Classical Matrix

lemma zero_protocol {X Y : Type} [Fintype X] [Fintype Y]
    {g : Bool → ℝ} (hg : Function.Injective g) (f : X → Y → Bool)
    (h : (Matrix.of fun x y => g (f x y)).rank = 0) : Protocol f 0 := by
  obtain ⟨S,_,hc,hs⟩ := basis_exists (Matrix.of fun x y => g (f x y)) univ univ
  rw [rankOn_univ,h,card_eq_zero] at hc
  subst S
  have he : f = fun _ _ => decide (g true = 0) := by
    funext x y
    obtain ⟨a,ha⟩ := hs x (mem_univ _)
    have hb := ha y (mem_univ _)
    rw [sum_empty,of_apply] at hb
    cases hx : f x y
    · rw [hx] at hb
      exact (decide_eq_false (fun ht => hg.ne (show true ≠ false by decide) (ht.trans hb.symm))).symm
    · rw [hx] at hb
      exact (decide_eq_true hb).symm
  rw [he]
  exact Protocol.leaf _ _

theorem bridge_total (hr : Regularization) (hc : Gram.Rectangles) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
      let r := (Matrix.of fun x y => g (f x y)).rank
      ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ C * (r:ℝ)^(1/3:ℝ) * log (2*(r:ℝ))^7 := by
  obtain ⟨C,hC,h⟩ := bridge_arbitrary hr hc
  refine ⟨C,hC,?_⟩
  intro X Y _ _ g hg f r
  rcases Nat.eq_zero_or_pos r with hz|hp
  · exact ⟨0,zero_protocol hg f hz,by rw [hz]; norm_num⟩
  exact h g hg f hp

end LogRank.SongZhang
