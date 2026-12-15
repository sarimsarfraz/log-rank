module

public import LogRank.ScaleIteration.Recover

/-!
# The Gaussian extension spends one degree of each recorded map
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

open ScaleAffine

variable {X W I J : Type} [Fintype X] [Fintype W] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {F : Collection X} {p : ℕ}
variable (T : Tape X F.Z p) (C : Chart X F.Z p)
variable {Γ : Mat C.H} (hp : Γ.PosSemidef) (b : ℝ)

omit [Fintype W] [Fintype X] in
lemma fresh_degree {P : (extend T C).Form W} {k : ℕ} (h : (extend T C).Degree P k)
    (i : F.L) (hi : k < F.level i) (z : F.U i) :
    (fresh (prior T C P) (root hp).col b ⟨i,z⟩).totalDegree ≤ F.weight i := by
  unfold fresh
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine degree_sum _ _ fun j => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X,add_comm]
  exact (Nat.add_le_add_right (totalDegree_rename_le _ _) _).trans
    (h.maps i hi none ((root hp).col j) z)

omit [Fintype W] [Fintype X] in
lemma recover_degree {P : (extend T C).Form W} {k : ℕ} (h : (extend T C).Degree P k) :
    T.Degree (recover T C hp b P) k := by
  constructor
  · intro i hi z
    change (rename Sum.inl (P.active ⟨i,z⟩) +
      fresh (prior T C P) (root hp).col b ⟨i,z⟩).totalDegree ≤ _
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_rename_le _ _).trans (h.active i hi z)) (fresh_degree T C hp b h i hi z))
  · intro i hi z
    exact (totalDegree_rename_le _ _).trans (h.retained i hi z)
  intro i hi j y z
  exact (Nat.add_le_add_right (totalDegree_rename_le _ _) _).trans (h.maps i hi (some j) y z)

variable {F : Collection X} {u : Step} {T : Tape X F.Z u.p} {C : Chart X F.Z u.p}
  {ν ρ : Law X} {r f g : X → F.Z → ℝ} {Γ : Mat C.H} {hp : Γ.PosSemidef}
  {k n : ℕ} {R D δ : ℝ} {P : (extend T C).Form W}

lemma backstep (h : u.Compares ν T f g r C hp) (hs : Shift ν ρ (u.s.K^(u.rate-10*u.gap)))
    (hF : F.Valid ρ R n D) (hd : 0 ≤ δ)
    (hc : (extend T C).Compare ρ g r P k u.m δ) :
    T.Compare ρ f r (recover T C hp u.B₀ P) k u.m (wordLoss u.m u.B₁*(δ+u.η)) := by
  apply recover_compare T C hp u.B₀ (g := g) hF
  exact h hs hd (guarded T C.H k u.m) (prior T C P)
    (forward_compare T C (f := f) hc)

end LogRank.ScaleIteration
