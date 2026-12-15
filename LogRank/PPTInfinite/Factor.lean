module
public import LogRank.PPTInfinite.Quadratic

/-! An extreme retained state is independent of the additional site. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


variable {M : Mat (A × (R → B))} {H : State ((A × (R → B)) × B)}

def Aligned (M : Mat (A × (R → B))) (H : State ((A × (R → B)) × B)) (v : B → ℂ) :=
  ∃ c : ℝ, probe v H.A = c • M

lemma Aligned.scale {v : B → ℂ} (h : Aligned M H v) (r : ℂ) : Aligned M H (r • v) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨_,by rw [probe_scale,hc,smul_smul]⟩

lemma Aligned.neg {v : B → ℂ} (h : Aligned M H v) : Aligned M H (-v) := by
  simpa only [neg_one_smul] using h.scale (-1)

variable (h : M ∈ (tower A B R).extremePoints ℝ) (hc : ∀ v, Cone (probe v H.A))
include h hc

lemma aligned_basis (hm : H.leftMarg.A = M) (b : B) : Aligned M H (basis b) := by
  let P (c : B) := probe (basis c) H.A
  have he : P b + ∑ c ∈ univ.erase b, P c = (1:ℝ) • M := by
    rw [one_smul,add_sum_erase _ P (mem_univ b),← hm]
    ext i j
    simp only [P,Matrix.sum_apply,probe_basis,State.leftMarg_apply]
  exact ⟨_,extreme_ray h (hc _) (Cone.sum _ fun c _ => hc (basis c)) he⟩

lemma aligned_add {v w : B → ℂ} (hv : Aligned M H v) (hw : Aligned M H w) :
    Aligned M H (v+w) := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hw
  have he := probe_add H.A v w
  rw [ha,hb,← add_smul,smul_smul] at he
  exact ⟨_,extreme_ray h (hc _) (hc _) he⟩

lemma mixed_factor {v w : B → ℂ} (hv : Aligned M H v) (hw : Aligned M H w) :
    ∃ t : ℂ, mixed v w H.A = t • M := by
  obtain ⟨a,ha⟩ := aligned_add h hc hv hw
  obtain ⟨b,hb⟩ := aligned_add h hc hv hw.neg
  obtain ⟨c,hc'⟩ := aligned_add h hc hv (hw.scale Complex.I)
  obtain ⟨d,hd⟩ := aligned_add h hc hv (hw.scale Complex.I).neg
  refine ⟨((a:ℂ)-b+Complex.I*(c-d))/4,?_⟩
  have he := polar H.A v w
  rw [sub_eq_add_neg v,sub_eq_add_neg v,ha,hb,hc',hd] at he
  ext i j
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  have hij := congrArg (fun P => P i j) he
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Complex.real_smul,
    smul_eq_mul] at hij ⊢
  exact hij.trans (by ring)

lemma independent (hm : H.leftMarg.A = M) : H.A = M ⊗ₖ H.rightMarg.A := by
  ext ⟨i,b⟩ ⟨j,c⟩
  obtain ⟨t,ht⟩ := mixed_factor h hc (aligned_basis h hc hm b) (aligned_basis h hc hm c)
  have htr : H.rightMarg.A b c = t := by
    rw [State.rightMarg_apply]
    have hh := congrArg Matrix.trace ht
    rw [trace_smul,(tower_density h.1).2,smul_eq_mul,mul_one] at hh
    simpa only [trace,diag_apply,mixed_basis] using hh
  rw [kroneckerMap_apply,htr,← mixed_basis H.A i j b c,ht,Matrix.smul_apply,smul_eq_mul,mul_comm]

end LogRank.PPT.Site
