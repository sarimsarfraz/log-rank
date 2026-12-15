module
public import LogRank.PPTInfinite.Ray
public import LogRank.PPTInfinite.Extra

/-! Conditioning a spare register on any vector preserves symmetric extendibility. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


def probe (v : B → ℂ) (M : Mat (A × B)) : Mat A :=
  Matrix.of fun x y => ∑ b, ∑ c, v b * M (x,b) (y,c) * conj (v c)

lemma probe_psd (v : B → ℂ) {M : Mat (A × B)} (h : M.PosSemidef) :
    (probe v M).PosSemidef := by
  let L : Matrix A (A × B) ℂ := Matrix.of fun x p => if x = p.1 then v p.2 else 0
  have he : probe v M = L * M * Lᴴ := by
    ext x y
    simp only [probe,L,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,of_apply,
      ite_mul,zero_mul,← Finset.ite_sum_zero,sum_ite_eq,mem_univ,ite_true,
      apply_ite star,star_zero,mul_ite,mul_zero,Complex.star_def,Finset.sum_mul]
    exact sum_comm
  rw [he]
  exact h.mul_mul_conjTranspose_same _

lemma probe_fixed (v : B → ℂ) {G : State (A × (Option S → B))} (h : Symmetric G) :
    fixed (probe v (G.pull (adjoin A B S)).A) := by
  intro σ x y
  have hh (x : A × (S → B)) (b : B) :
      adjoin A B S (reorder σ x,b) =
        reorder (Equiv.optionCongr σ) (adjoin A B S (x,b)) := by
    exact Prod.ext rfl (funext fun i => by cases i <;> rfl)
  simp only [probe,of_apply,State.pull_apply,hh,h (Equiv.optionCongr σ)]

lemma probe_keep (v : B → ℂ) (G : State ((A × (S → B)) × B)) (e : R ↪ S) :
    reduce (split A B e) (probe v G.A) = probe v (G.retain (keep A B e)).A := by
  ext i j
  simp only [reduce_apply,probe,of_apply,State.retain_apply,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem probe_cone {H : State (A × (Option R → B))}
    (h : H.A ∈ tower A B (Option R)) (v : B → ℂ) : Cone (probe v (H.pull (adjoin A B R)).A) := by
  intro n
  let e := front R n
  obtain ⟨G,hG,he⟩ := tower_witness h e.optionMap
  refine ⟨_,probe_psd v (G.pull (adjoin A B _)).psd,probe_fixed v hG,?_⟩
  rw [probe_keep,← adjoin_marginal,State.ext he]

end LogRank.PPT.Site
