module
public import LogRank.ParkMany.Absorb
public import LogRank.ParkWeights.Gibbs

/-! The Gibbs sum over all ordered decompositions of any fixed total. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Many
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton LogRank.Dyadic

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I]

def fiber (I : Type) [Fintype I] [DecidableEq I] (h : G) :=
  univ.filter (fun x : I → G => ∑ i, x i = h)

/-- Squared product weight of an ordered decomposition in the fiber of h. -/
def weight (w : Law G) (N : ℕ) (h : G) (x : I → G) :=
  exp (price w N h - ∑ j, price w N (x j))

def mass (w : Law G) (N : ℕ) (I : Type) [Fintype I] [DecidableEq I] (h : G) :=
  ∑ x ∈ fiber I h, weight w N h x

theorem variational (w : Law G) (N : ℕ) (S : Finset (I → G)) (h : G) {C : ℝ}
    (hc : ∀ μ : Law (I → G), (∀ x, 0 < μ x → x ∈ S) → objective w N μ h ≤ C) :
    ∑ x ∈ S, weight w N h x ≤ exp C := by
  refine Weights.masked_gibbs S (fun x => price w N h - ∑ j, price w N (x j))
    C fun μ hm => ?_
  rw [E_sub,E_const,← add_sub_assoc]
  exact hc μ hm

variable {w : Law G} {N : ℕ} {ε θ : ℝ}

/-- A dimension-free bound on every fiber. The divergence at h is
charged only at the boundary scales of a logarithmic shift. -/
theorem full (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (hb : ∀ a : G, a+a=0)
    (hw : ∀ a, 0 < w a) (hn : 1 ≤ N) (hε : 0 ≤ ε) (hθ : 0 ≤ θ)
    (hl : Loss w N (Fintype.card I) ε θ) (h : G) :
    mass w N I h ≤ exp ((Nat.clog 2 (Fintype.card I):ℝ)*D w h / N + Fintype.card I * ε +
        θ * Fintype.card I * (price w N h + Fintype.card I * (w.walk (topTime N)).H)) := by
  refine variational w N (fiber I h) h fun μ hm => ?_
  exact Fixed.cap (fun x hx => (mem_filter.mp (hm x hx)).2) hb hw hn hε hθ hl

/-- Restricted inputs need the loss estimate only on laws supported in S.
The bound allows a different constant at every scale. -/
theorem restricted (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (hb : ∀ a : G, a+a=0) (hw : ∀ a, 0 < w a) (hn : 1 ≤ N)
    (S : Finset G) (b : ℕ → ℝ)
    (hl : ∀ i < N, ∀ X : Law G, (∀ x, 0 < X x → x ∈ S) →
      Two.loss X ((w.walk (2^i)).walk (Fintype.card I)) ≤ b i) (h : G) :
    ∑ x ∈ (fiber I h).filter (fun x => ∀ j, x j ∈ S), weight w N h x ≤
      exp ((Nat.clog 2 (Fintype.card I):ℝ)*D w h / N +
        Fintype.card I * (∑ i ∈ range N, b i)/(N:ℝ)) := by
  refine variational w N _ h fun μ hm => ?_
  have hh : Fixed μ h := fun x hx => (mem_filter.mp (mem_filter.mp (hm x hx)).1).2
  refine (hh.telescope hb hw hn).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hs (j : I) (x : G) (hx : 0 < coord μ j x) : x ∈ S := by
    obtain ⟨y,hy,rfl⟩ := (μ.push_pos_iff (fun y => y j) x).mp hx
    exact (mem_filter.mp (hm y hy)).2 j
  have he := sum_le_sum (s := univ) fun j _ => hl i (mem_range.mp hi) (coord μ j) (hs j)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact he

end LogRank.Park.Many
