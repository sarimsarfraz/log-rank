module
public import LogRank.TangentOptimize.Prices
public import LogRank.TangentOptimize.Iterate

/-! Pointwise optimization with a route for arbitrary later admissible tests. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


namespace Resources
variable {J n : ℕ} {L s H R K D β α σ : ℝ}
  (p : Resources J L s H R K D β α σ n)
include p
local notation "N" => optSize K D J L s β σ
local notation "M" => magnitude J L s

lemma control (hr : Regularization n) : Control J L s H R K D β α σ := by
  refine ⟨p.tariff,p.base,p.dim,p.precision,p.precision',p.dimension,p.bin_price,p.margin.unit,
    p.full_price,?_⟩
  intro X Z _ _ μ f hz hf
  have hd : 1 ≤ 3*D := by linarith only [p.dim]
  have hI : PowerLimit N 30 (log (2+(Fintype.card Unit : ℝ))) := by
    rw [Fintype.card_unit,Nat.cast_one]
    exact (log_bound (number p.large (by norm_num) (by norm_num)) (by norm_num)).inc (by decide)
  have hd' : PowerLimit N 30 (log (2*(3*D))) := by
    have h₃ := number p.large (by norm_num : (0:ℝ)≤3) (by norm_num)
    exact (log_bound (p.two.mul (h₃.mul p.dlim)) (by linarith only [hd])).inc (by decide)
  obtain ⟨ν,hν,hs,_,hm⟩ := p.margin.regular (W := fun _ : Unit => Z) hr hd hI hd'
    (fun _ => hz) (fun _ => f) (fun _ => hf)
  exact ⟨ν,hν.mono (Real.rpow_le_rpow_of_exponent_le p.margin.k1
      (by linarith only [p.slack])),hs (),hm ()⟩

end Resources

theorem optimize_of_regular {n : ℕ} (hr : Regularization n) : Optimize (threshold n) := by
  intro X Y _ _ μ J A B _ _ u F a c L K D Lstar s β α σ hK hD hJ hL hs hs' hβ hβ' hα hα' hσ
    hσ' hlarge hY hu hA hB hl hlo hhi hop ha hc hfit he
  have p : Resources J Lstar s (penalty J Lstar s) (rangeCost J Lstar s) K D β α σ n :=
    ⟨tariff hJ hL hs hs',hD,hβ,hβ',hK,hα,hα',hσ,hσ',hlarge⟩
  let t : Trial X Y A B :=
    ⟨μ,u,F,L,Lstar,s,_,_,K,D,β,α,σ,p.control hr,hY,hA,hB,hu,hl,hlo,hhi,hop,he⟩
  exact t.solve a c ha hc hfit

end LogRank.TangentOptimize
