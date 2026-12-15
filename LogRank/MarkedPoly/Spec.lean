module

public import LogRank.MarkedPoly.Model
public import LogRank.Heat.Asymmetric

/-!
# Interfaces for the polynomial comparison

A scheme exposes single-record tests and joint tests. Given the prior
records, the predicted mark set and the joint test, resampling the
two letters at their sum leaves their law unchanged. This is exactly
the operation needed below.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {A M Ω B Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype M] [Fintype Ω]
  [Fintype Δ] [Nonempty Δ]

abbrev Tag (M : Type) := M → ZMod 4
abbrev RecPair (A M : Type) := Record A M × Record A M

def labels (p : RecPair A M) : A × A := (p.1.1,p.2.1)
def total (l : A × A) : A := l.1 + l.2
def marks (p : RecPair A M) : Inventory.EdgePair M := (p.1.2,p.2.2)
def code (p : RecPair A M) : Tag M := Inventory.code (marks p)
def level (p : RecPair A M) : A := total (labels p)

def denom (μ : Law A) (h : A) : ℝ := (μ.pair μ).push total h

def weight (μ : Law A) (l : A × A) : ℝ := μ.pair μ l / denom μ (total l)

structure Scheme (A M Ω B Δ : Type) [Fintype A] [Fintype Ω] where
  μ : Law A
  ν : Law Ω
  prior : Ω → B
  record : Ω → RecPair A M
  ready : Finset (Record A M)
  book : A → Finset (A × A)
  predict : A → A → Finset M → RecPair A M
  tag : Ω → Tag M
  single : Record A M → Δ → ℂ
  joint : Ω → A × A → Δ → ℂ

namespace Scheme

variable (S : Scheme A M Ω B Δ)

def post := Heat.posterior S.ν S.prior

def α (x : Ω) := (S.post x).push S.record

def η (x : Ω) := (S.post x).push fun y => (S.record y).1

def kept (L : ℝ) (x : Ω) (r : Record A M) : Prop :=
  (S.η x).push Prod.fst r.1 ≤ exp L * S.μ r.1

def active (L : ℝ) (x : Ω) := S.ready.filter (S.kept L x)

def score (x : Ω) := level (S.record x)

def product (p : RecPair A M) := S.single p.1 * S.single p.2

def decode (t : Tag M) (l : A × A) :=
  S.predict l.1 l.2 (univ.filter fun m => t m ≠ 0)

def emits (t : Tag M) (l : A × A) : Prop :=
  let p := S.decode t l
  p ∈ S.ready ×ˢ S.ready ∧ code p = t ∧ labels p = l

def signal (t : Tag M) (l : A × A) : Δ → ℂ :=
  if S.emits t l then S.product (S.decode t l) else 0

def success (x : Ω) : Prop :=
  let p := S.record x
  p ∈ S.ready ×ˢ S.ready ∧ code p = S.tag x ∧
    S.decode (S.tag x) (labels p) = p ∧ S.product p = S.joint x (labels p)

def target (x : Ω) : ℝ := energy (∑ l ∈ S.book (S.score x),
  (√(weight S.μ l):ℂ) • S.joint x l)

/-- Conditional on the retained data, resample the two letters at their sum. -/
def Resample : Prop :=
  ∀ f : B → Tag M → (A × A → Δ → ℂ) → A × A → ℝ,
    S.ν.E (fun x => f (S.prior x) (S.tag x) (S.joint x) (labels (S.record x))) =
    S.ν.E (fun x => ∑ l with total l = S.score x,
      weight S.μ l * f (S.prior x) (S.tag x) (S.joint x) l)

structure Estimates (D : ℕ) (L : ℝ) : Prop where
  big : 10 ≤ (D:ℝ)
  scale : 100 * (D:ℝ) ≤ L
  degree : ∀ r ∈ S.ready, r.2.card ≤ D
  width : ∀ u : Finset M, ((S.ready.filter fun r => r.2 = u).card:ℝ) ≤ exp (L/10)
  same : ∀ h, ∀ l ∈ S.book h, total l = h
  short : ∀ h, ((S.book h).card:ℝ) ≤ exp (D:ℝ)
  miss : (S.μ.pair S.μ).prob (fun l => l ∉ S.book (total l)) ≤ exp (-5*L)
  close : S.ν.E (fun x => ∑ p, |S.α x p - S.η x p.1 * S.η x p.2|) ≤ exp (-20*(D:ℝ))
  prune : S.ν.E (fun x => (S.η x).prob (fun r => ¬ S.kept L x r)) ≤ exp (-20*(D:ℝ))
  failure : S.ν.prob (fun x => ¬ S.success x) ≤ exp (-20*(D:ℝ))
  resample : S.Resample
  unit : ∀ r ∈ S.ready, energy (S.single r) = 1
  orth : ∀ r ∈ S.ready, ∀ s ∈ S.ready, r ≠ s → ip (S.single r) (S.single s) = 0 ∨ r.2 ≠ s.2
  prod : ∀ p ∈ S.ready ×ˢ S.ready, energy (S.product p) ≤ (4:ℝ)^D
  cross : ∀ p ∈ S.ready ×ˢ S.ready, ∀ q ∈ S.ready ×ˢ S.ready,
    labels p ∈ S.book (level p) → labels q ∈ S.book (level q) → level p ≠ level q →
    ip (S.product p) (S.product q) = 0
  joint_unit : ∀ x, 0 < S.ν x → ∀ l ∈ S.book (S.score x), energy (S.joint x l) ≤ 1
  cancellation : S.ν.E S.target ≤ exp (-20*(D:ℝ))

end Scheme

end LogRank.MarkedPoly
