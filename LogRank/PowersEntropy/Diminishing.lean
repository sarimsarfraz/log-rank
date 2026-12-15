module
public import LogRank.PowersEntropy.ComparisonSpec
public import LogRank.PowersEntropy.Tensor.Groups
public import LogRank.PowersEntropy.DPI.Partial

/-!
# Diminishing entropy increments

Compare the common input with two independent inputs, isolating the
last register. Trace out the first register and use data processing.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι J : Type} [Fintype X] [Fintype ι] [Fintype J] [DecidableEq J]

def peel (n : ℕ) (ι : Type) : (ι × (Fin n → ι)) ≃ (Fin (n+1) → ι) :=
  Fin.consEquiv (fun _ => ι)

lemma forget_first {n : ℕ} (d : Ensemble X (Fin (n+1) → ι))
    (r : Ensemble X (Fin n → ι)) (u : X → ι → ℝ)
    (hμ : d.μ = r.μ) (hu : ∀ x, 0 < d.μ x → u x ⬝ᵥ u x = 1)
    (h : ∀ x i a, d.s x (Fin.cons i a) = u x i * r.s x a) :
    (d.state.pull (peel n ι)).marginal = r.state := by
  apply State.ext
  ext a b
  change (∑ i, d.state.A (Fin.cons i a) (Fin.cons i b)) = _
  simp only [Ensemble.state_apply,h,← hμ]
  rw [← Law.E_sum]
  apply d.μ.E_congr
  intro x hx
  have he := hu x hx
  unfold dotProduct at he
  calc
    _ = ∑ i, (u x i * u x i) * (r.s x a * r.s x b) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← Finset.sum_mul,he,one_mul]

omit [Fintype ι] in
lemma tensorVec_cons {n : ℕ} (v : Fin (n+1) → ι → ℝ) (i : ι) (a : Fin n → ι) :
    tensorVec v (Fin.cons i a) = v 0 i * tensorVec (fun j => v j.succ) a := by
  simp only [tensorVec,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

namespace Ensemble
variable (e : Ensemble X ι)

lemma forget_copy (n : ℕ) : ((e.ρ (n+1)).pull (peel n ι)).marginal = e.ρ n := by
  apply forget_first (e.copies (Fin (n+1))) (e.copies (Fin n)) e.s rfl e.unit
  exact fun x i a => tensorVec_cons (fun _ => e.s x) i a

lemma forget_group {n : ℕ} (p : Fin (n+1) → J) :
    ((e.groups p).state.pull (peel n ι)).marginal = (e.groups (fun i => p i.succ)).state := by
  refine forget_first (e.groups p) (e.groups (fun i : Fin n => p i.succ))
    (fun x => e.s (x (p 0))) rfl ?_ ?_
  · exact fun x hx => e.unit _ (Law.tensor_pos (fun _ => e.μ) hx (p 0))
  exact fun x i a => tensorVec_cons (fun j => e.s (x (p j))) i a

end Ensemble

def isolated (n : ℕ) (i : Fin (n+1)) : Bool := decide (i = Fin.last n)

lemma isolated_succ (n : ℕ) :
    (fun i : Fin (n+1) => isolated (n+1) i.succ) = isolated n := by
  funext i
  simp [isolated]

variable [DecidableEq ι]

lemma last_divergence (e : Ensemble X ι) (n : ℕ) :
    (e.ρ (n+1)).rel (e.groups (isolated n)).state = e.H n + e.H 1 - e.H (n+1) := by
  have ht : Fintype.card (Fiber (isolated n) true) = 1 := by
    simp [Fiber,isolated]
  have hf : Fintype.card (Fiber (isolated n) false) = n := by
    simp [Fiber,isolated,Fintype.card_subtype]
    rw [show (univ.filter fun i => ¬ i = Fin.last n) = univ.erase (Fin.last n) by
      ext i; simp]
    simp
  rw [Ensemble.ρ,e.groups_rel,Fintype.sum_bool,ht,hf,Fintype.card_fin,add_comm]

theorem diminishing : Diminishing := by
  intro X ι _ _ _ e n
  let p := isolated (n+1)
  let f := peel (n+1) ι
  have h := State.rel_dpi (State.pull_ac _ _ f (e.groups_ac p))
  change ((e.ρ (n+2)).pull f).marginal.rel ((e.groups p).state.pull f).marginal ≤ _ at h
  rw [State.pull_rel,e.forget_copy,e.forget_group] at h
  unfold p at h
  rw [isolated_succ] at h
  change (e.ρ (n+1)).rel (e.groups (isolated n)).state ≤
    (e.ρ (n+2)).rel (e.groups (isolated (n+1))).state at h
  rw [last_divergence,last_divergence] at h
  linarith only [h]

end LogRank.PowersEntropy
