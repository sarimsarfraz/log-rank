module
public import LogRank.PPTEquality.Protocol

/-! Equality at any fixed positive error using two independent classical messages. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.EqComm
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


/-- Each player independently samples a uniform index in Fin m and sends a binary string of
length a. A Boolean predicate on the two strings decides equality with the stated advantage. -/
def Upper : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/2 → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (a m : ℕ) (hm : 0 < m), (a:ℝ) + a ≤ C * √(n:ℝ) ∧
      ∃ (A B : bits n → Fin m → bits a) (f : bits a → bits a → Bool),
        Decides (fun x y => decide (x = y)) (fun x => send (pick hm) (A x))
          (fun y => send (pick hm) (B y)) (read f) γ

def width (γ : ℝ) := ⌈2/(1/2-γ)⌉₊

lemma width_bound {γ : ℝ} (hγ : γ < 1/2) : 2 ≤ (width γ:ℝ)*(1/2-γ) :=
  (div_le_iff₀ (sub_pos.mpr hγ)).mp (Nat.le_ceil _)

lemma cost_le {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (((t+1)*side n:ℕ):ℝ) + ((t+1)*side n:ℕ) ≤ 4*((t:ℝ)+1)*√(n:ℝ) := by
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left (side_le hn) (by positivity : 0 ≤ (t:ℝ)+1)]

theorem upper : Upper := by
  intro γ _ hγ
  let t := width γ
  refine ⟨4*((t:ℝ)+1),by positivity,fun n hn => ?_⟩
  obtain ⟨v,hv⟩ := square_code n t
  exact ⟨(t+1)*side n,side n,side_pos _,cost_le hn t,
    binary_protocol hγ (width_bound hγ) (side_pos n) hv⟩

end LogRank.PPT.EqComm
