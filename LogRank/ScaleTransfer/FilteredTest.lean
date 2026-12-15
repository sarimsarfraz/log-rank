module

public import LogRank.ScaleTransfer.Filter

/-!
# Combining the two filters

The law in the independent experiment remains the product of the same
two marginals. The range condition on each preconditioner keeps all
linear relations on the actual signals available to the joint readout.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U W D E : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype W]
  {μ : Law X} {s : Signal μ V} {t : Signal μ U} {P H : Mat V} {Q G : Mat U}

lemma kron_prod (A : Matrix D V ℝ) (B : Matrix E U ℝ) (v : V → ℝ) (u : U → ℝ) :
    (A ⊗ₖ B) *ᵥ prodVec v u = prodVec (A *ᵥ v) (B *ᵥ u) := by
  funext i
  exact prod_dot (A.row i.1) v (B.row i.2) u

lemma Prepared.joint (hp : Prepared s H P) (hq : Prepared t G Q) :
    7/8 ≤ μ.E (fun x => quad (P ⊗ₖ Q) (prodVec (s.v x) (t.v x))) := by
  have hu : μ.E (fun x => quad P (s.v x) + quad Q (t.v x) - 1) ≤
      μ.E (fun x => quad (P ⊗ₖ Q) (prodVec (s.v x) (t.v x))) := by
    apply μ.E_mono
    intro x hx
    have h₁ := (le_abs_self _).trans ((contract_quad hp.small _).trans_eq (s.unit x hx))
    have h₂ := (le_abs_self _).trans ((contract_quad hq.small _).trans_eq (t.unit x hx))
    unfold quad at *
    rw [kron_prod,prod_dot]
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [Law.E_sub,Law.E_add,Law.E_const] at hu
  linarith only [hu,hp.overlap,hq.overlap]

variable [DecidableEq V] [DecidableEq U]

omit [DecidableEq V] in
lemma Prepared.mean (hp : Prepared s H P) (A : Matrix W V ℝ) :
    μ.E (fun x => vnorm (A *ᵥ P *ᵥ s.v x)^2) ≤ μ.E (fun x => vnorm (A *ᵥ s.v x)^2) := by
  have hh := hp.dom.pair (gram_psd A)
  rw [trace_mul_comm _ (Aᵀ*A), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc, trace_mul_comm s.ensemble.state.A] at hh
  simp only [vnorm_sq, ← quad_gram, ← quad_compress P]
  exact (s.ensemble.mean_test _).le.trans (hh.trans_eq (s.ensemble.mean_test _).symm)

def insertLeft (v : V → ℝ) : Matrix (V × U) U ℝ :=
  Matrix.of fun z i => if i = z.2 then v z.1 else 0

omit [Fintype V] [DecidableEq V] in
lemma insertLeft_apply (v : V → ℝ) (u : U → ℝ) :
    insertLeft v *ᵥ u = prodVec v u := by
  funext z
  simp [insertLeft,mulVec,dotProduct,prodVec,ite_mul]

lemma Prepared.independent (hp : Prepared s H P) (hq : Prepared t G Q)
    (A : Matrix W (V × U) ℝ) :
    μ.E (fun y => μ.E (fun x =>
      vnorm ((A * (P ⊗ₖ Q)) *ᵥ prodVec (s.v x) (t.v y)) ^ 2)) ≤
    μ.E (fun y => μ.E (fun x => vnorm (A *ᵥ prodVec (s.v x) (t.v y)) ^ 2)) := by
  simp only [← mulVec_mulVec,kron_prod]
  refine le_trans (b := μ.E fun y => μ.E fun x =>
    vnorm (A *ᵥ prodVec (s.v x) (Q *ᵥ t.v y))^2) ?_ ?_
  · refine μ.E_mono fun y _ => ?_
    have hu := hp.mean (A * appendVec (Q *ᵥ t.v y))
    simp only [← mulVec_mulVec, appendVec_mul] at hu
    exact hu
  rw [Law.E_comm μ μ, Law.E_comm μ μ (fun y x => vnorm (A *ᵥ prodVec (s.v x) (t.v y)) ^ 2)]
  refine μ.E_mono fun x _ => ?_
  have hu := hq.mean (A * insertLeft (s.v x))
  simp only [← mulVec_mulVec, insertLeft_apply] at hu
  exact hu

theorem filtered_test (hp : Prepared s H P) (hq : Prepared t G Q)
    {A : Matrix W (V × U) ℝ} {L θ b : ℝ}
    (hL : 0 ≤ L) (hθ : 0 < θ) (hlt : L*θ ≤ 1/16) (hb : 0 ≤ b)
    (hread : ∀ x, 0 < μ x → ∀ w,
      |prodVec (s.v x) (t.v x) ⬝ᵥ ((P ⊗ₖ Q) *ᵥ w)| ≤
        vnorm w / 16 + L * vnorm (A *ᵥ ((P ⊗ₖ Q) *ᵥ w)))
    (hind : μ.E (fun y => μ.E (fun x =>
      vnorm (A *ᵥ prodVec (s.v x) (t.v y)) ^ 2)) ≤ θ^2 * exp (-b)) :
    b/2 - log 2 ≤ s.II t := by
  refine Comparison.directional s t (small_kron hp.small hq.small) hL hθ hlt hb
    (hp.joint hq) ?_ ((hp.independent hq A).trans hind)
  simp only [← mulVec_mulVec]
  exact hread

#print axioms filtered_test
#print axioms Comparison.power_two_block

end LogRank.ScaleTransfer
