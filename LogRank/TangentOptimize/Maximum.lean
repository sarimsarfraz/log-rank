module
public import LogRank.TangentOptimize.Objective

/-! Existence of a global optimizer by restriction to a finite coordinate box. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {H ρ : ℝ} {u t : Y → ℝ} {x : V → ℝ} {v : Z → ℝ}
    {Q : Matrix Y (V × V) ℝ} {F : Matrix Y V ℝ} {P : Matrix Z V ℝ} {c : Z → ℝ}


lemma objective_continuous (u : Y → ℝ) (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ)
    (P : Matrix Z V ℝ) (c : Z → ℝ) (H : ℝ) (hρ : 0 < ρ) :
    Continuous (objective u Q F P c H ρ) := by
  have h : Continuous (fun x => log (radial ρ (P *ᵥ x - c))) := by
    refine Continuous.log ?_ (fun x => (radial_pos hρ _).ne')
    simp only [radial,dotProduct,Pi.sub_apply,mulVec]
    fun_prop
  unfold objective charge
  apply Continuous.sub
  · simp only [baseline,score,polynomial,Pi.add_apply,prodVec,mulVec,dotProduct]
    fun_prop
  · exact (h.sub continuous_const).div_const _

lemma in_box (hx : vnorm x ≤ H) :
    x ∈ Set.Icc (fun _ => -H) (fun _ => H) := by
  have hh (i : V) : |x i| ≤ H := by
    apply le_trans _ hx
    apply le_of_sq_le_sq _ (vnorm_nn _)
    rw [sq_abs,vnorm_sq,dot_sq]
    exact single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
  exact ⟨fun i => (abs_le.mp (hh i)).1,fun i => (abs_le.mp (hh i)).2⟩

lemma max_exists (hH : 0 < H) (hρ : 0 < ρ) (hu : vnorm u ≤ 1)
    (hx : 0 ≤ objective u Q F P c H ρ x) :
    ∃ y, ∀ z, objective u Q F P c H ρ z ≤ objective u Q F P c H ρ y := by
  have hc := in_box (objective_bounds hH hρ hu hx).1
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hc⟩
    (objective_continuous u Q F P c H hρ).continuousOn
  refine ⟨y,fun z => ?_⟩
  rcases le_total (objective u Q F P c H ρ z) 0 with hn|hp
  · exact hn.trans (hx.trans (hy hc))
  · exact hy (in_box (objective_bounds hH hρ hu hp).1)

end LogRank.TangentOptimize
