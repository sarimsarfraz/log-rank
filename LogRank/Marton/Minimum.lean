module
public import LogRank.Marton.Score
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A minimizing pair exists on the full closed simplices, including their boundaries. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {G : Type} [AddCommGroup G] [Fintype G]

private def rawH (u : G → ℝ) := -(∑ g, u g * log (u g))

private def rawD (u v : G → ℝ) :=
  rawH (fun g => ∑ i, u i * v (g-i)) - (rawH u + rawH v)/2

private theorem continuous_rawD {Z : Type} [TopologicalSpace Z]
    {u v : Z → G → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun z => rawD (u z) (v z) := by
  have hc : Continuous (rawH (G := G)) :=
    (continuous_finsetSum _ fun g _ => continuous_mul_log.comp (continuous_apply g)).neg
  have hd : Continuous (fun z g => ∑ i, u z i * v z (g-i)) :=
    continuous_pi fun g => continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hu).mul ((continuous_apply (g-i)).comp hv)
  exact (hc.comp hd).sub (((hc.comp hu).add (hc.comp hv)).div_const 2)

theorem exists_optimal (p : Law G) : ∃ x y, Optimal p x y := by
  let S := Set.Icc (0 : G → ℝ) 1 ∩ {u | ∑ g, u g = 1}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun g _ => continuous_apply g) continuous_const)
  have mem (q : Law G) : q.mass ∈ S := ⟨⟨q.nn,q.le_one⟩,q.total⟩
  let f (z : (G → ℝ) × (G → ℝ)) :=
    10*rawD z.1 z.2 + rawD p z.1 + rawD p z.2
  have hf : Continuous f :=
    ((continuous_const.mul (continuous_rawD continuous_fst continuous_snd)).add
      (continuous_rawD continuous_const continuous_fst)).add
        (continuous_rawD continuous_const continuous_snd)
  obtain ⟨z,hz,hm⟩ := (hs.prod hs).exists_isMinOn
    ⟨(p.mass,p.mass),mem p,mem p⟩ hf.continuousOn
  exact ⟨⟨z.1,hz.1.1.1,hz.1.2⟩,⟨z.2,hz.2.1.1,hz.2.2⟩,
    fun u v => hm (a := (u.mass,v.mass)) ⟨mem u,mem v⟩⟩

end LogRank.Marton
