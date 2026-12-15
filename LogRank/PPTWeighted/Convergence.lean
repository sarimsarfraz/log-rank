module
public import LogRank.PPTLimit.Score

/-!
# Entrywise limits of finite quantum ensembles
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology

variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]

def Converges (A : ℕ → Matrix I J ℂ) (B : Matrix I J ℂ) : Prop :=
  ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j))

variable {A : ℕ → Matrix I J ℂ} {B : Matrix I J ℂ}

omit [Fintype I] [Fintype J] in
lemma Converges.const (A : Matrix I J ℂ) : Converges (fun _ => A) A :=
  fun _ _ => tendsto_const_nhds

omit [Fintype I] [Fintype J] in
lemma Converges.comp (h : Converges A B) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Converges (fun n => A (f n)) B := fun i j => (h i j).comp hf

omit [Fintype I] [Fintype J] in
lemma Converges.unique {D : Matrix I J ℂ} (h : Converges A B) (h' : Converges A D) :
    B = D := by
  ext i j : 1
  exact tendsto_nhds_unique (h i j) (h' i j)

omit [Fintype I] [Fintype J] in
lemma Converges.transpose (h : Converges A B) : Converges (fun n => (A n)ᵀ) Bᵀ :=
  fun i j => h j i

omit [Fintype I] [Fintype J] in
lemma Converges.adj (h : Converges A B) : Converges (fun n => (A n)ᴴ) Bᴴ :=
  fun i j => (h j i).star

omit [Fintype I] [Fintype K] in
lemma Converges.mul {C : ℕ → Matrix J K ℂ} {D : Matrix J K ℂ}
    (h : Converges A B) (h' : Converges C D) :
    Converges (fun n => A n * C n) (B * D) :=
  fun i k => tendsto_finsetSum univ fun j _ => (h i j).mul (h' j k)

lemma Converges.trace {A : ℕ → Mat I} {B : Mat I} (h : Converges A B) :
    Tendsto (fun n => (A n).trace) atTop (𝓝 B.trace) :=
  tendsto_finsetSum univ fun i _ => h i i

lemma score_tendsto {ρ : ℕ → State I} {σ : ℕ → State J} {ρ₀ : State I} {σ₀ : State J}
    (T : Mat (I × J)) (hρ : Converges (fun n => (ρ n).A) ρ₀.A)
    (hσ : Converges (fun n => (σ n).A) σ₀.A) :
    Tendsto (fun n => score T (ρ n) (σ n)) atTop (𝓝 (score T ρ₀ σ₀)) := by
  have h : Converges (fun n => (ρ n).A ⊗ₖ (σ n).A) (ρ₀.A ⊗ₖ σ₀.A) :=
    fun i j => (hρ i.1 j.1).mul (hσ i.2 j.2)
  exact Complex.continuous_re.continuousAt.tendsto.comp ((Converges.const T).mul h).trace

lemma mean_tendsto (μ : Law X) {σ : ℕ → X → State I} {σ₀ : X → State I}
    (h : ∀ x, Converges (fun n => (σ n x).A) (σ₀ x).A) :
    Converges (fun n => (mean μ (σ n)).A) (mean μ σ₀).A := by
  intro i j
  simp only [mean,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  exact tendsto_finsetSum univ fun x _ => (h x i j).const_mul _

lemma smooth_tendsto (U ρ : State I) :
    Converges (fun n => (Limit.smooth n U ρ).A) ρ.A := by
  intro i j
  let f : ℝ → ℂ := fun t => (t:ℂ)*U.A i j + ((1-t:ℝ):ℂ)*ρ.A i j
  have hc : Continuous f := by unfold f; fun_prop
  simpa only [Function.comp_def,f,Limit.smooth_A,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.ofReal_zero,zero_mul,sub_zero,Complex.ofReal_one,one_mul,zero_add]
    using (hc.tendsto 0).comp Limit.step_zero

end LogRank.PPT.Weighted
