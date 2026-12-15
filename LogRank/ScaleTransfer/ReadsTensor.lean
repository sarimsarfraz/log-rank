module

public import LogRank.ScaleTransfer.Reads

/-! Reindexing powers and reading one consecutive group of factors. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {X U V H G : Type} [Fintype U] [Fintype V] [Fintype H] [Fintype G]

lemma Reads.reindex {A : X → U → ℂ} {B : X → V → ℂ}
    (e : V ≃ U) (he : ∀ x a, A x (e a) = B x a) : Reads A B 1 1 := by
  intro z
  refine ⟨z ∘ e.symm,by rw [cnorm_comp,one_mul],?_⟩
  intro x
  rw [Pi.one_apply,one_mul,dotProduct,← e.sum_comp]
  simp only [he,Function.comp_apply,Equiv.symm_apply_apply,dotProduct]

lemma Reads.consume (A : X → U → ℂ) (B : X → V → ℂ) (u : U → ℂ) :
    Reads (fun x => pair (A x) (B x)) B (fun x => A x ⬝ᵥ u) (cnorm u) := by
  intro z
  exact ⟨pair u z,(cnorm_pair _ _).le,fun x => dot_pair _ _ _ _⟩

omit [Fintype H] in
lemma pw_append (v : H → ℂ) {m n : ℕ} (a : (Fin m → H) × (Fin n → H)) :
    pw (m+n) v (Fin.appendEquiv m n a) = pair (pw m v) (pw n v) a := by
  change (∏ i, v (Fin.append a.1 a.2 i)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,pw,pair]

lemma Reads.split (v : X → H → ℂ) (m n : ℕ) :
    Reads (fun x => pw (m+n) (v x)) (fun x => pair (pw m (v x)) (pw n (v x))) 1 1 :=
  Reads.reindex (Fin.appendEquiv m n) (fun x => pw_append (v x))

lemma Reads.plain (v : X → H → ℂ) (m n : ℕ) (u : (Fin m → H) → ℂ) :
    Reads (fun x => pw (m+n) (v x)) (fun x => pw n (v x))
      (fun x => pw m (v x) ⬝ᵥ u) (cnorm u) :=
  (Reads.split v m n).one_comp (Reads.consume _ _ u)

lemma Reads.power (v : X → H → ℂ) (m n : ℕ) (u : H → ℂ) :
    Reads (fun x => pw (m+n) (v x)) (fun x => pw n (v x))
      (fun x => (v x ⬝ᵥ u)^m) (cnorm u ^ m) := by
  simpa only [cnorm_pw,dot_pw] using Reads.plain v m n (pw m u)

def pairEquiv (H G : Type) (n : ℕ) :
    (Fin n → H × G) ≃ (Fin n → H) × (Fin n → G) :=
  Equiv.arrowProdEquivProdArrow _ _ _

omit [Fintype H] [Fintype G] in
lemma pw_pair (v : H → ℂ) (w : G → ℂ) (n : ℕ) (a : Fin n → H × G) :
    pair (pw n v) (pw n w) (pairEquiv H G n a) = pw n (pair v w) a := by
  simp only [pw,pair,prod_mul_distrib]
  rfl

lemma Reads.paired (v : X → H → ℂ) (w : X → G → ℂ) (n : ℕ) :
    Reads (fun x => pair (pw n (v x)) (pw n (w x))) (fun x => pw n (pair (v x) (w x))) 1 1 :=
  Reads.reindex (pairEquiv H G n) (fun x => pw_pair (v x) (w x) n)

lemma Reads.prepend {A : X → U → ℂ} {v : X → H → ℂ} {f : X → ℂ}
    {m n : ℕ} {r : ℝ} (h : Reads A (fun x => pw (m+n) (v x)) f r)
    (hr : 0 ≤ r) (u : H → ℂ) :
    Reads A (fun x => pw n (v x)) (fun x => f x * (v x ⬝ᵥ u)^m) (r * cnorm u ^ m) :=
  h.comp hr (Reads.power v m n u)

end LogRank.ScaleTransfer.Coord
