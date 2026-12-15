module
public import Challenge

/-! Actual adaptive query trees with query-dependent answer types and costs. -/
@[expose] public section
noncomputable section
namespace LogRank.QueryAudit
open Finset
open scoped Classical ComplexConjugate

set_option genCtorIdx false in
/-- A query can branch only on an answer of its own result type. -/
inductive Tree (Q : Type) (R : Q → Type) where
  | leaf (b : Bool)
  | ask (q : Q) (child : R q → Tree Q R)

variable {Q X : Type} {R : Q → Type}

protected noncomputable def Tree.ctorIdx : Tree Q R → ℕ
  | .leaf _ => 0
  | .ask _ _ => 1

namespace Tree

variable (obs : ∀ q : Q, X → R q) (fee : Q → ℕ)

def run : Tree Q R → X → Bool
  | .leaf b, _ => b
  | .ask q t, x => run (t (obs q x)) x

def bits : Tree Q R → X → ℕ
  | .leaf _, _ => 0
  | .ask q t, x => bits (t (obs q x)) x + fee q

/-- Replace branches never reached from a live input by arbitrary leaves.
Induction is on the tree itself. Zero-bit queries are allowed. -/
theorem restrict (B : (X → Bool) → ℕ → Prop)
    (stop : ∀ b n, B (fun _ => b) n)
    (step : ∀ q (F : R q → X → Bool) n, (∀ a, B (F a) n) →
      B (fun x => F (obs q x) x) (n + fee q))
    (t : Tree Q R) (p : X → Prop) (n : ℕ)
    (h : ∀ x, p x → bits obs fee t x ≤ n) :
    ∃ f, B f n ∧ ∀ x, p x → f x = run obs t x := by
  induction t generalizing n p with
  | leaf b => exact ⟨_,stop b n,fun _ _ => rfl⟩
  | ask q t ih =>
    by_cases hn : fee q ≤ n
    · have hh (a : R q) (x : X) (hx : p x ∧ obs q x = a) :
          bits obs fee (t a) x ≤ n - fee q := by
        have ht := h x hx.1
        rw [bits,hx.2] at ht
        omega
      choose F hF he using fun a => ih a (fun x => p x ∧ obs q x = a) (n - fee q) (hh a)
      refine ⟨_,?_,fun x hx => he _ x ⟨hx,rfl⟩⟩
      simpa only [Nat.sub_add_cancel hn] using step q F (n - fee q) hF
    · refine ⟨_,stop false n,?_⟩
      intro x hx
      have ht := h x hx
      rw [bits] at ht
      omega

theorem sound (B : (X → Bool) → ℕ → Prop)
    (stop : ∀ b n, B (fun _ => b) n)
    (step : ∀ q (F : R q → X → Bool) n, (∀ a, B (F a) n) →
      B (fun x => F (obs q x) x) (n + fee q))
    (t : Tree Q R) (n : ℕ) (h : ∀ x, bits obs fee t x ≤ n) : B (run obs t) n := by
  obtain ⟨f,hf,he⟩ := restrict obs fee B stop step t (fun _ => True) n (fun x _ => h x)
  rwa [← show f = run obs t from funext fun x => he x trivial]

end Tree

end LogRank.QueryAudit
