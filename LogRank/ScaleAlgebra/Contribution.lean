module

public import LogRank.ScaleAlgebra.Charge

/-!
# Each contribution to the error across a cut
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] {S : Finset A} {T : Finset B}
  {p : Blocks A} {q : Blocks B} {n : ℕ}
  {D : Family A W} {E : Family B V} {G : Matrix (A → W) (B → V) ℝ}

def contribution (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) (p : Blocks A) (q : Blocks B) :=
  act (sideTerm n D S p) (sideTerm n E T q) G

def localPair (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) (p : Blocks A) (q : Blocks B)
    (w : Matrix (Words W S) (Words V T) ℝ) (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :=
  ip (act (acrossBlocks D S p ⊗ₖ freePair n D S (covered p))
    (acrossBlocks E T q ⊗ₖ freePair n E T (covered q))
    (separate S T (covered p) (covered q) G))
    (interleave (separateHalf S T (covered p) (covered q) w)
      (separateHalf Sᶜ Tᶜ (covered p) (covered q) v))

lemma contribution_pair (n : ℕ) (D : Family A W) (E : Family B V)
    (G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B) (p : Blocks A) (q : Blocks B)
    (w : Matrix (Words W S) (Words V T) ℝ) (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    ip (contribution n D E G S T p q) (testTensor S T w v) =
      (coeff n p^2 * coeff n q^2) * localPair n D E G S T p q w v := by
  rw [contribution,← ip_via (regroup W S (covered p)).symm (regroup V T (covered q)).symm,
    via_act,pull_sideTerm,pull_sideTerm,act_smul,ip_smul]
  rw [localPair,← separate_tensor]
  rfl

lemma localPair_sq (d : Qualified D) (e : Qualified E) (hg : TestBound n D E G)
    (hp : p ∈ crossings S) (hq : q ∈ crossings T)
    (w : Matrix (Words W S) (Words V T) ℝ) (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    localPair n D E G S T p q w v ^ 2 ≤
      2 * threshold n (covered p).card (covered q).card *
        halfCost n D E S T p q w * halfCost n D E Sᶜ Tᶜ p q v := by
  obtain ⟨_,hd⟩ := d.derived
  obtain ⟨_,he⟩ := e.derived
  exact crossing_cut (mul_nonneg (by norm_num) (threshold_pos n _ _).le)
    (separate S T (covered p) (covered q) G)
    (separateHalf S T (covered p) (covered q) w)
    (separateHalf Sᶜ Tᶜ (covered p) (covered q) v)
    (acrossBlocks_pd d.adm (mem_crossings.mp hp).1 S).posSemidef
    (acrossBlocks_pd e.adm (mem_crossings.mp hq).1 T).posSemidef
    (onSlice_pd d.adm hp) (onSlice_pd e.adm hq)
    (onSlice_pd d.adm (crossings_compl hp)) (onSlice_pd e.adm (crossings_compl hq))
    (assemble_pd n d.adm (S \ covered p)).posSemidef
    (assemble_pd n e.adm (T \ covered q)).posSemidef
    (assemble_pd n d.adm (Sᶜ \ covered p)).posSemidef
    (assemble_pd n e.adm (Tᶜ \ covered q)).posSemidef
    (across_marginals d.adm hd hp) (across_marginals e.adm he hq)
    (separate_test d.adm e.adm hg S T (covered p) (covered q))

theorem contribution_bound (d : Qualified D) (e : Qualified E) (hg : TestBound n D E G)
    (hp : p ∈ crossings S) (hq : q ∈ crossings T)
    (w : Matrix (Words W S) (Words V T) ℝ) (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    |ip (contribution n D E G S T p q) (testTensor S T w v)| ≤
      amplification n * (ratio n S p * ratio n T q) *
      √(energy w (assemble n D S) (assemble n E T)) *
      √(energy v (assemble n D Sᶜ) (assemble n E Tᶜ)) := by
  rw [contribution_pair]
  exact charge n S T p q
    (halfCost_nonneg _ d.adm e.adm hp hq w)
    (halfCost_nonneg _ d.adm e.adm (crossings_compl hp) (crossings_compl hq) v)
    (halfCost_le _ d.adm e.adm hp hq w)
    (halfCost_le _ d.adm e.adm (crossings_compl hp) (crossings_compl hq) v)
    (localPair_sq d e hg hp hq w v)

#print axioms contribution_bound

end LogRank.ScaleAlgebra
