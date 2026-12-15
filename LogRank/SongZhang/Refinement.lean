module
public import LogRank.SongZhang.System
public import LogRank.SongZhang.Scale

/-! A predictor at any good anchor and its exact contribution to the descent. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι Z : Type} [Fintype X] [Fintype Y] [Fintype ι] [Fintype Z]
  [DecidableEq ι]

namespace System
variable (s : System X Y ι) (r : Scale) (x : X)

def predictor : Model X ι where
  a := s.geometry.diff x
  W := s.W
  R := s.R
  k := r.k
  M := r.M
  hk := r.k_one
  hM := r.M_one
  hw := s.Wpd
  hr := s.Rpd
  wmin := s.Wwide
  rmin := s.Rwide

lemma inverse_cap (hd : s.d ≤ r.n) (hx : s.good r.w x) :
    (((s.predictor r x).F 1)⁻¹).trace ≤ 10^8*r.w := by
  apply first_trace (s.predictor r x) s.σ s.u s.Q x r.w_one s.hs s.hn
    (hd.trans r.n_le_wsq) _ (s.difference_eq x) rfl s.weight_le s.R_le hx.1
  change s.d ≤ r.k*r.w
  rwa [r.w_mul]

lemma penalty_cap (hd : s.d ≤ r.n) : Dom (s.W + r.M • s.R) (r.P • s.W) := by
  intro u
  rw [quad_plus,quad_smul,quad_smul]
  have ht := s.R_le u
  rw [quad_smul] at ht
  have h₁ := quad_nonneg s.Wpd.posSemidef u
  have h₂ := mul_le_mul_of_nonneg_right hd h₁
  have h₃ := mul_le_mul_of_nonneg_left (ht.trans h₂) r.M_pos.le
  linarith [mul_le_mul_of_nonneg_right r.P_bound h₁]

lemma expansion (hd : s.d ≤ r.n) :
    Dom (form (s.geometry.diff x) ((s.predictor r x).F (r.j+1)))
      (box (form (s.geometry.diff x) s.geometry.W) r.t) := by
  let m := s.predictor r x
  have e : Expand.Sequence m.K r.P r.k :=
    ⟨r.k_one,r.P_one,m.K_psd,m.K_bound (s.penalty_cap r hd),m.recursion⟩
  have h := e.expansion r.cutoff (le_refl r.t)
  simp only [Model.K,m.start] at h
  exact h

variable [DecidableEq X] [DecidableEq Y]

theorem refine_anchor (hd : s.d ≤ r.n) (hx : s.good r.w x) (o : Obs s.ν Z) :
    ∃ (B : Type) (_ : Fintype B) (b : Obs s.ν B),
      Dom (b.cov s.v) (o.cov s.v) ∧
      b.cost ≤ o.cost + 1000*r.k*r.L^2 ∧
      ((s.geometry.J x r.t)ᵀ * s.geometry.J x r.t * b.cov s.v).trace ≤ 40*s.d/r.M := by
  let m := s.predictor r x
  obtain ⟨B,inst,b,hb,hc,hz,he⟩ := m.signed o s.hv hd r.n_one
    (s.inverse_cap r x hd hx) (s.geometry.s x) (s.sign x) (s.binary x) r.j r.precision
  refine ⟨B,inst,b,o.cov_mono hb _,hc.trans (add_le_add le_rfl r.bill),?_⟩
  have t := s.geometry.interpolation_cost x (by linarith [r.t_min] : 0 ≤ r.t)
    (m.pd _) (s.expansion r x hd) (b.cov_psd s.v) hz he
  refine t.trans_eq ?_
  change 8 * (5/r.M) * s.d = _
  ring

end System
end LogRank.SongZhang.Gram
