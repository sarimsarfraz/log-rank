module

public import LogRank.TensorTest.Sequence
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Independent tensor products of finite probes. The first contraction
takes values in a Hilbert direct sum over the second coordinate. Applying
the relative small-ball estimate twice costs a union bound. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

open Parent Fusion

variable {I J V : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : Probe I} {Q : Probe J} {δ ε δ' ε' : ℝ}

def tensor (P : Probe I) (Q : Probe J) : Probe (I × J) where
  Ω := P.Ω × Q.Ω
  p ω := P.p ω.1 * Q.p ω.2
  law := law_pair P.law Q.law
  g ω ij := P.g ω.1 ij.1 * Q.g ω.2 ij.2

def slices (v : I × J → V) (i : I) : PiLp 2 (fun _ : J => V) :=
  WithLp.toLp 2 (fun j => v (i, j))

omit [InnerProductSpace ℝ V] in
lemma slices_energy (v : I × J → V) : energy (slices v) = energy v := by
  simp only [energy, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, slices]

lemma tensor_contract (P : Probe I) (Q : Probe J) (x : P.Ω) (y : Q.Ω) (v : I × J → V) :
    contract ((tensor P Q).g (x, y)) v =
      contract (Q.g y) (contract (P.g x) (slices v)).ofLp := by
  have hc (j : J) : (contract (P.g x) (slices v)).ofLp j = ∑ i, P.g x i • v (i, j) := by
    let f : PiLp 2 (fun _ : J => V) →ₗ[ℝ] V := PiLp.projₗ 2 (fun _ => V) j
    change f (∑ i, P.g x i • slices v i) = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul]; rfl
  rw [contract, contract]
  simp only [tensor, Fintype.sum_prod_type, hc, smul_sum, mul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

lemma tensor_avg (P : Probe I) (Q : Probe J) (v : I × J → V) (F : V → ℝ) :
    avg (tensor P Q).p (fun ω => F (contract ((tensor P Q).g ω) v)) =
      avg P.p (fun x => avg Q.p (fun y =>
        F (contract (Q.g y) (contract (P.g x) (slices v)).ofLp))) := by
  rw [← avg_pair]
  apply avg_ext
  rintro ⟨x,y⟩
  rw [tensor_contract]

lemma Bounded.tensor (hp : Bounded P 1) (hq : Bounded Q 1) : Bounded (tensor P Q) 1 := by
  intro V _ _ v
  rw [tensor_avg _ _ _ (fun x => ‖x‖ ^ 2), ← slices_energy v]
  refine (avg_mono P.law ?_).trans (hp _ (slices v))
  intro x
  rw [PiLp.norm_sq_eq_of_L2]
  simpa only [one_mul, energy] using hq V (contract (P.g x) (slices v)).ofLp

lemma Small.tensor (hp : Small P δ ε) (hq : Small Q δ' ε')
    (hd : 0 ≤ δ) (hd' : 0 ≤ δ') (he' : 0 ≤ ε') : Small (tensor P Q) (δ * δ') (ε + ε') := by
  intro V _ _ v hv
  rw [tensor_avg _ _ _ (fun x => mark (‖x‖ ^ 2 ≤ δ * δ' * energy v))]
  have hs : 0 < energy (slices v) := by rwa [slices_energy]
  have h₁ := hp _ (slices v) hs
  rw [slices_energy] at h₁
  refine (avg_mono P.law ?_).trans
    ((avg_add P.p _ _).le.trans (add_le_add h₁ (avg_const P.law ε').le))
  intro x
  let w := contract (P.g x) (slices v)
  by_cases hx : ‖w‖ ^ 2 ≤ δ * energy v
  · rw [mark_true hx]
    exact (avg_mark_le_one Q.law _).trans (le_add_of_nonneg_right he')
  rw [mark_false hx, zero_add]
  have hlow : δ * energy v < energy w.ofLp := by
    have h := lt_of_not_ge hx
    rw [PiLp.norm_sq_eq_of_L2] at h
    exact h
  have hw : 0 < energy w.ofLp := lt_of_le_of_lt (mul_nonneg hd hv.le) hlow
  refine (avg_mono Q.law ?_).trans (hq V w.ofLp hw)
  intro y
  apply mark_mono
  intro h
  refine h.trans ?_
  rw [mul_comm δ, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlow.le hd'

lemma Good.tensor (hp : Good P δ ε) (hq : Good Q δ' ε')
    (hd : 0 ≤ δ) (hd' : 0 ≤ δ') (he' : 0 ≤ ε') : Good (tensor P Q) (δ * δ') (ε + ε') :=
  ⟨hp.bounded.tensor hq.bounded, hp.small.tensor hq.small hd hd' he'⟩

/-- Transport a probe along bijections of its coordinate and sample spaces. -/
lemma Good.reindex (hp : Good P δ ε) (e : I ≃ J) (d : P.Ω ≃ Q.Ω)
    (hw : ∀ ω, Q.p (d ω) = P.p ω) (hg : ∀ ω i, Q.g (d ω) (e i) = P.g ω i) :
    Good Q δ ε := by
  have he (V : Type) [NormedAddCommGroup V] (v : J → V) : energy (v ∘ e) = energy v :=
    e.sum_comp (fun j => ‖v j‖ ^ 2)
  have hc (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (v : J → V) (ω : P.Ω) : contract (Q.g (d ω)) v = contract (P.g ω) (v ∘ e) := by
    rw [contract, ← e.sum_comp (fun j => Q.g (d ω) j • v j)]
    simp only [hg, contract, Function.comp_apply]
  constructor
  · intro V _ _ v
    rw [← avg_equiv d Q.p _ hw, ← he V v]
    simp only [hc]
    exact hp.bounded V _
  intro V _ _ v hv
  rw [← avg_equiv d Q.p _ hw, ← he V v]
  simp only [hc]
  exact hp.small V _ (by rwa [he])

end LogRank.TensorTest
