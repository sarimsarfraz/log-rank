module
public import LogRank.TangentQuantum.Size

/-! An admissible approximation for an arbitrary programmed rotation. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


theorem rotations {L : ℕ} (hl : 256 ≤ L) : Rotations L := by
  intro X U V Y E S _ _ _ _ _ _ μ s v B A K D e T δ m hk hd he he' ht hδ hδ' hm hs
    hu hU hY hS hb ha hv h₁ h₂ r
  let p : Setting K D e m T δ := ⟨hk,hd,he,he',hm,ht,hδ,hδ'⟩
  let f x := prodVec (v x) (s.v x)
  let M := after A (attach B S)
  have hf : Bdd μ f 1 := by
    simpa only [one_mul,f] using pair_bdd hv (signal_bdd s)
  have hp := p.program ((pow_le_pow_right₀ p.one hl).trans hs) hu hU hY hS s f hf h₁ h₂
  have hh : Op M T := by
    simpa only [M,mul_one] using after_op ha (attach_op S hb.1)
  have hh' : Op M (T*T) := hh.mono (le_mul_of_one_le_right p.tp.le ht)
  have hh'' := after_bound ha (attach_bound S hb.2)
  let τ := δ / (T*T)
  have ht' := p.tp
  have htau : 0 < τ := by unfold τ; positivity
  have htau' : τ ≤ 1 := div_le_one_of_le₀
    (hδ'.trans (one_le_mul_of_one_le_of_one_le ht ht)) (by positivity)
  have hτ : -log τ ≤ size K D e m T δ ^ 40 := by
    unfold τ
    rw [Real.log_div hδ.ne' (by positivity),Real.log_mul ht'.ne' ht'.ne',
      neg_sub,sub_eq_add_neg,add_comm]
    exact ((p.δBound.add (p.TBound.add p.TBound)).inc (by decide : 3 ≤ 40)).le
  have hcost := p.sqrt_cost_le htau htau' hτ (show 220 ≤ L by omega)
  obtain ⟨C,hc,hb'⟩ := hp.approx (mul_pos ht' ht') hh' hh'' htau htau'
  have hr : r = observe M s f := rotation_observe s v B A
  refine ⟨C,hc.mono hcost,?_,?_⟩
  · rw [hr]
    exact hp.bdd hh
  · rw [hr]
    unfold τ at hb'
    rwa [mul_div_cancel₀ _ (by positivity : T*T ≠ 0)] at hb'

end LogRank.TangentQuantum
