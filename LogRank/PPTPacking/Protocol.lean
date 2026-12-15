module
public import LogRank.PPTPacking.Rows
public import LogRank.Trees
public import LogRank.ScaleBridge.Heavy

/-!
# Deterministic communication and monochromatic rectangles from PPT interpolation
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
  {f : X → Y → Bool} {e : I → Y} {γ : ℝ}

/-- This includes the last bit from the receiver, so both players learn the answer. -/
def bitCost (r : ℕ) (γ : ℝ) :=
  3 + 2^27 * (log (2 + 2*(r:ℝ)))^3 / ((log 2)^2 * γ^2)

omit [Fintype X] [Fintype Y] in
lemma common_output {k : ℕ} (hs : Sim.Sends f k) : Protocol f (k+1) := by
  obtain ⟨send,read,h⟩ := hs
  have hr (s : Fin k → Bool) : Protocol (fun _ : X => read s) 1 :=
    Protocol.bob (read s) (fun b _ _ => b) 0 (fun b => .leaf b 0)
  have ht := Protocol.send send (fun s _ => read s) hr
  rw [show (fun x y => read (send x) y) = f from funext fun x => funext (h x),Nat.add_comm] at ht
  exact ht

lemma cost_bound (r : ℕ) (γ : ℝ) :
    ((Sim.binaryLength (rowCost r γ) + 1 : ℕ) : ℝ) ≤ bitCost r γ := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  rw [Nat.cast_add,Nat.cast_one]
  refine (add_le_add_left (Sim.binaryLength_le (ht.le.trans (rowCost_lower r γ))) 1).trans_eq ?_
  unfold bitCost rowCost
  rw [mul_add,add_div,mul_div_cancel_right₀ _ ht.ne']
  ring

lemma protocol_of_rows {r : ℕ} (h : log (univ.image f).card ≤ rowCost r γ) :
    let B := bitCost r γ
    (∃ k : ℕ, Sim.Sends f k ∧ Protocol f (k+1) ∧ ((k+1:ℕ):ℝ) ≤ B) ∧
      JointRectangle f B := by
  have he := Sim.sends_of_log f h
  have hp := common_output he
  exact ⟨⟨_,he,hp,cost_bound _ _⟩,hp.joint (cost_bound _ _)⟩

/-- A one-way message, a protocol with common output, and a monochromatic
rectangle for arbitrary joint input laws follow from local secant tests. -/
theorem protocol (hd : Distinguishes f e) (hγ : 0 < γ)
    (hs : LocalSecants (mark f e) γ) :
    let B := bitCost (Fintype.card I) γ
    (∃ k : ℕ, Sim.Sends f k ∧ Protocol f (k+1) ∧ ((k+1:ℕ):ℝ) ≤ B) ∧
      JointRectangle f B :=
  protocol_of_rows (r:=Fintype.card I) (γ:=γ) (f:=f) (Packing.rows hd hγ hs)

/-- The full interpolation hypothesis uses just one test and asks for exact
squared overlaps. No sign assumption on the eigenvalues of the test is required. -/
theorem protocol_of_interpolation (hd : Distinguishes f e) (hγ : 0 < γ)
    (hs : Interpolates (mark f e) γ) :
    let B := bitCost (Fintype.card I) γ
    (∃ k : ℕ, Sim.Sends f k ∧ Protocol f (k+1) ∧ ((k+1:ℕ):ℝ) ≤ B) ∧
      JointRectangle f B := by
  by_cases hi : Nonempty I
  · exact protocol hd hγ (hs.secants (mark_unit f e)).local
  refine protocol_of_rows (r:=Fintype.card I) (γ:=γ) (f:=f) ?_
  have hc : (univ.image f).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact hd a b fun i => (hi ⟨i⟩).elim
  have hh := (log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans
    (rowCost_lower (Fintype.card I) γ)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h|h <;> simpa [h] using hh

end LogRank.PPT.Packing
