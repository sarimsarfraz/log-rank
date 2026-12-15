module
public import LogRank.TangentArity.SplitBall

/-! A single small net and low complement for all singleton marginals. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {q k δ : ℝ}

def margins (u : Signal μ I) (F : Matrix (A → I) I ℝ) :=
  ∑ i, front u (face F i)

omit [DecidableEq I] in
lemma margins_psd (u : Signal μ I) (F : Matrix (A → I) I ℝ) :
    (margins u F).PosSemidef :=
  posSemidef_sum _ fun i _ => front_psd u (face F i)

omit [DecidableEq I] in
lemma margins_trace (hq : 0 < q) (ha : (Fintype.card A:ℝ) ≤ q) (h : Op F q) :
    (margins u F).trace ≤ q^3 := by
  rw [margins,trace_sum]
  refine (sum_le_sum (fun i _ => front_bound (a:=u) (axis_op h i))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,pow_succ' q 2]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

omit [DecidableEq I] in
lemma margins_dom (i : A) : Dom (front u (face F i)) (margins u F) := by
  intro z
  rw [margins,quad_sum]
  exact single_le_sum (f:=fun i => quad (front u (face F i)) z)
    (fun _ _ => quad_nonneg (front_psd _ _) _) (mem_univ i)

lemma high_dom {H : Mat I} (h : High H (1/q^20)) (g : Room k q)
    (hd : 1/q ≤ δ) {v : I → ℝ} (hv : vnorm v ≤ 1) (he : (1-h.Q) *ᵥ v = v) :
    quad H v ≤ δ^2 := by
  have hs : (1-h.Q)ᵀ = 1-h.Q := by rw [transpose_sub,transpose_one,h.symm]
  have hh := quad_compress (1-h.Q) H v
  rw [hs,he] at hh
  have hu := h.upper v
  rw [hh,quad_smul,quad_one,← vnorm_sq] at hu
  have hq := g.pos
  refine hu.trans ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (vnorm_nn _) hv)).trans ?_)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd 2)
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (g.mono (by decide))

lemma high_low (h : High (margins u F) (1/q^20)) (g : Room k q)
    (hd : 1/q ≤ δ) {z : I → ℂ} (hz : InSpace (1-h.Q) z) : Diffuse u F δ z := by
  refine ⟨hz.1,fun j b => (margins_dom j _).trans
    (high_dom h g hd ((axisPart_norm _ b).trans hz.1) ?_)⟩
  cases b
  · change (1-h.Q) *ᵥ imVec z = _
    rw [← opC_im,hz.2]
    rfl
  change (1-h.Q) *ᵥ reVec z = _
  rw [← opC_re,hz.2]
  rfl

structure SplitNet (u : Signal μ I) (F : Matrix (A → I) I ℝ) (q δ : ℝ) where
  J : Type
  [fin : Fintype J]
  w : J → I → ℂ
  size : (Fintype.card J:ℝ) ≤ exp (q^100)
  unit : ∀ j, cnorm (w j) ≤ 1
  split : ∀ x : I → ℂ, cnorm x ≤ 1 →
    ∃ (a b : ℝ) (y z : I → ℂ), 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 ≤ 1 ∧
      cnorm y ≤ 1 ∧ Diffuse u F δ z ∧ x = (a:ℂ) • y + (b:ℂ) • z ∧
      ∃ j, cnorm (y-w j) ≤ 1/q^16

attribute [instance] SplitNet.fin

def splitNet (u : Signal μ I) (g : Room k q) (hd : 1/q ≤ δ)
    (ha : (Fintype.card A:ℝ) ≤ q) (h : Op F q) : SplitNet u F q δ := by
  have hp := g.pos
  let H := High.make (margins_psd u F) (by positivity : 0 ≤ 1/q^20)
  apply Classical.choice
  obtain ⟨U,fU,B,hB,hQ,hU⟩ := H.budget
  have hh := hU.trans (margins_trace hp ha h)
  rw [one_div,inv_mul_le_iff₀ (by positivity),← pow_add] at hh
  change (Fintype.card U:ℝ) ≤ q^23 at hh
  have h₂ : (Fintype.card (RealSpace U):ℝ) ≤ q^25 := by
    rw [Fintype.card_sum,Nat.cast_add]
    exact (le_trans (by linarith only [hh,Nat.cast_nonneg (α:=ℝ) (Fintype.card U)] :
      (Fintype.card U:ℝ)+Fintype.card U ≤ 100*q^23) (g.next 23)).trans (g.mono (by decide))
  obtain ⟨J,fJ,w,hJ,hw,he⟩ := g.narrow h₂ hB hQ
  refine ⟨⟨J,w,hJ,hw,fun x hx => ?_⟩⟩
  obtain ⟨a,b,y,z,ha,hb,hc,hy,hz,hx⟩ := split_ball H.symm H.square hx
  exact ⟨a,b,y,z,ha,hb,hc,hy.1,high_low H g hd hz,hx,he y hy⟩

end LogRank.TangentArity.Cut
