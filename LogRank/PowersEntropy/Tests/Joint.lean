module
public import LogRank.PowersEntropy.Tests.Compress
public import LogRank.PowersEntropy.Diminishing

/-! Testing a block of independent pure states. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι : Type} [Fintype X] [Fintype ι] {m : ℕ}

def peeled (F : Mat (Fin (m+1) → ι)) : Mat (ι × (Fin m → ι)) :=
  F.submatrix (peel m ι) (peel m ι)

omit [Fintype ι] in
lemma firstVec_peel (m : ℕ) (v w : ι → ℝ) (z : ι × (Fin m → ι)) :
    firstVec m v w (peel m ι z) = v z.1 * ∏ i, w (z.2 i) := by
  change tensorVec _ (Fin.cons z.1 z.2) = _
  rw [tensorVec_cons]
  simp only [Fin.cons_zero,Fin.cons_succ,tensorVec]

lemma quad_peeled (F : Mat (Fin (m+1) → ι)) (v : Fin (m+1) → ι → ℝ) :
    quad F (tensorVec v) = quad (peeled F) (pairVec (v 0) (tensorVec (fun i => v i.succ))) := by
  rw [peeled,quad_submatrix]
  congr 1
  funext a
  obtain ⟨⟨i,b⟩,rfl⟩ := (peel m ι).surjective a
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  exact tensorVec_cons _ i b

lemma firstVec_quad (F : Mat (Fin (m+1) → ι)) (v w : ι → ℝ) :
    quad F (firstVec m v w) = quad (peeled F) (pairVec v (tensorVec (fun _ : Fin m => w))) := by
  simp only [firstVec,quad_peeled,Fin.cons_zero,Fin.cons_succ]

namespace Ensemble
variable (e : Ensemble X ι)

def joint (m : ℕ) := e.groups (id : Fin m → Fin m)

lemma joint_zero (F : Mat (Fin 0 → ι)) (z : Fin 0 → X) :
    (e.joint 0).test F z = F.trace := by
  let : Unique (Fin 0 → ι) := ⟨⟨Fin.elim0⟩,fun _ => Subsingleton.elim _ _⟩
  change quad F (tensorVec (fun i => e.s (z i))) = F.trace
  simp [quad,mulVec,dotProduct,tensorVec,Matrix.trace]

lemma joint_succ (F : Mat (Fin (m+1) → ι)) (x : X) (y : Fin m → X) :
    (e.joint (m+1)).test F (Fin.cons x y) =
      quad (peeled F) (pairVec (e.s x) ((e.joint m).s y)) := by
  change quad F (tensorVec fun i => e.s ((Fin.cons x y : Fin (m+1) → X) i)) = _
  rw [quad_peeled]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

lemma E_joint_succ (F : Mat (Fin (m+1) → ι)) :
    (e.joint (m+1)).μ.E ((e.joint (m+1)).test F) =
      e.μ.E (fun x => (e.joint m).μ.E
        (fun y => quad (peeled F) (pairVec (e.s x) ((e.joint m).s y)))) := by
  change (e.μ.samples _).E _ = _
  rw [Law.E_samples_succ]
  exact e.μ.E_congr fun x _ => (e.joint m).μ.E_congr fun y _ => e.joint_succ _ _ _

variable [DecidableEq ι]

lemma right_average (F : Mat (Fin (m+1) → ι)) (x : X) :
    (e.joint m).μ.E (fun y => quad (peeled F) (pairVec (e.s x) ((e.joint m).s y))) =
      e.test (average (e.joint m).μ (fun y => fixRight (peeled F) ((e.joint m).s y))) x := by
  rw [test,quad_average]
  exact (e.joint m).μ.E_congr fun _ _ => (fixRight_quad _ _ _).symm

lemma joint_mean_aux (h : e.Isotropic 4) (n : ℕ) (F : Mat (Fin n → ι)) (hF : Contractive F) :
    (e.joint n).μ.E ((e.joint n).test F) ≤ (4 / (Fintype.card ι:ℝ)) ^ n * F.trace := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact Law.E_le_of_forall_le _ fun z _ => (e.joint_zero _ z).le
  | succ n ih =>
    let T := peeled F
    have ht : Contractive T := hF.reindex (peel n ι)
    let a := 4 / (Fintype.card ι:ℝ)
    have ha : 0 ≤ a := by unfold a; positivity
    have hu : (ptr (flipMat T)).PosSemidef := ptr_psd (ht.1.submatrix _)
    have htr : (ptr (flipMat T)).trace = F.trace := by
      rw [trace_ptr,flipMat,trace_submatrix]
      exact trace_submatrix _ _
    rw [E_joint_succ]
    calc
      _ ≤ e.μ.E (fun x => a^n * e.test (ptr (flipMat T)) x) := by
        apply e.μ.E_mono
        intro x hx
        have hi := ih (fixLeft T (e.s x)) (ht.fixLeft (e.unit x hx))
        rw [fixLeft_trace] at hi
        refine le_trans ?_ hi
        exact le_of_eq ((e.joint n).μ.E_congr fun _ _ => (fixLeft_quad _ _ _).symm)
      _ = a^n * e.μ.E (e.test (ptr (flipMat T))) := e.μ.E_mul_left _ _
      _ ≤ a^n * (4 * (ptr (flipMat T)).trace / Fintype.card ι) :=
        mul_le_mul_of_nonneg_left (h _ hu) (pow_nonneg ha n)
      _ = _ := by rw [htr,pow_succ]; unfold a; ring

lemma joint_mean (h : e.Isotropic 4) (n : ℕ) (F : Mat (Fin n → ι)) (hF : Contractive F) :
    (e.joint n).μ.E ((e.joint n).test F) ≤
      4^n * F.trace / (Fintype.card ι:ℝ)^n := by
  refine (e.joint_mean_aux h n F hF).trans_eq ?_
  rw [div_pow,div_mul_eq_mul_div]

end Ensemble
end LogRank.PowersEntropy
