module
public import LogRank.Heat.Asymmetric

/-!
# A variational price at dyadic scales

All logarithms are natural. The objective is minimized over strictly
positive noises. The spectral law p may have zero entries.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

def D (w : Law G) (a : G) : ℝ := (w.shift a).KL w

def price (w : Law G) (N : ℕ) (a : G) : ℝ :=
  (∑ i ∈ range N, D (w.walk (2 ^ i)) a) / (N : ℝ)

def k (w : Law G) (N : ℕ) (a b : G) : ℝ :=
  exp ((price w N (a + b) - price w N a - price w N b) / 2)

def Z (p w : Law G) (N : ℕ) : ℝ := p.E fun a => exp (price w N a)

lemma Z_pos (p w : Law G) (N : ℕ) : 0 < Z p w N := by
  obtain ⟨a,ha⟩ := p.exists_pos
  exact p.E_single_pos (fun x => (exp_pos _).le) ha (exp_pos _)

def tilt (p w : Law G) (N : ℕ) : Law G where
  mass a := p a * exp (price w N a) / Z p w N
  nn a := div_nonneg (mul_nonneg (p.nn _) (exp_pos _).le) (Z_pos p w N).le
  total := by
    rw [← sum_div]
    exact div_self (Z_pos p w N).ne'

lemma tilt_apply (p w : Law G) (N : ℕ) (a : G) :
    tilt p w N a = p a * exp (price w N a) / Z p w N := rfl

def topTime (N : ℕ) : ℕ := 2 ^ (N - 1)

def fee (w : Law G) (N T : ℕ) (ε : ℝ) : ℝ :=
  ε / 2 * (w.walk (topTime N)).H + ε / (2 * (T : ℝ)) * ((w.walk (topTime N)).walk T).H

def potential (p w : Law G) (N T : ℕ) (ε : ℝ) : ℝ := log (Z p w N) + fee w N T ε

structure Minimum (p w : Law G) (N T : ℕ) (ε : ℝ) : Prop where
  pos : ∀ x, 0 < w x
  le : ∀ v : Law G, (∀ x, 0 < v x) → potential p w N T ε ≤ potential p v N T ε

def Generates (p : Law G) : Prop := AddSubgroup.closure {a | 0 < p a} = ⊤

def ratio (w : Law G) (a b z : G) : ℝ :=
  w (z+a) * w (z+b) / (w z * w (z+a+b))

def phi (x : ℝ) : ℝ := exp x - 1 - x

def decay (w : Law G) (a b : G) : ℝ := w.E fun z => phi (log (ratio w a b z))

def Stationary (p w : Law G) (N T : ℕ) (ε : ℝ) : Prop :=
  ∀ b : G,
    (∑ i ∈ range N, (2 : ℝ) ^ i *
        (tilt p w N).E (fun a => decay (w.walk (2 ^ i)) a b)) / (N : ℝ) =
      ε * (topTime N : ℝ) / 2 *
        (D (w.walk (topTime N)) b + D ((w.walk (topTime N)).walk T) b)

end LogRank.Dyadic
