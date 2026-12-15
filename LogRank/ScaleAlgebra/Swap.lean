module

public import LogRank.ScaleAlgebra.Permute
public import LogRank.ScaleAlgebra.TraceLower

/-!
# The pairing for an exchange is a trace of a square
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V I J : Type}

lemma trace_square_sum [Fintype I] [Fintype J] (X Y : Matrix I J ℝ) :
    ((X * Yᵀ) * (X * Yᵀ)).trace =
      ∑ p : I × I, ∑ q : J × J, X p.1 q.2 * X p.2 q.1 * (Y p.1 q.1 * Y p.2 q.2) := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The row set of the realigned matrix. Its column set has complementary slots. -/
abbrev Half (W V : Type) (S : Finset A) (T : Finset B) := Words W S × Words V T

def crossCopies (W V : Type) (S : Finset A) (T : Finset B) :
    ((A → W) × (A → W)) × ((B → V) × (B → V)) ≃
      (Half W V S T × Half W V S T) × (Half W V (Sᶜ) (Tᶜ) × Half W V (Sᶜ) (Tᶜ)) :=
  let e := ((cutWords W S).prodCongr (cutWords V T)).trans
    (Equiv.prodProdProdComm _ _ _ _)
  (Equiv.prodProdProdComm _ _ _ _).trans ((e.prodCongr e).trans
    (Equiv.prodProdProdComm _ _ _ _))

def across (S : Finset A) (T : Finset B) (F : Matrix (A → W) (B → V) ℝ) :
    Matrix (Half W V S T) (Half W V (Sᶜ) (Tᶜ)) ℝ := realign (cutAt S T F)

lemma term_exchange_entry (F G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) (x y : A → W) (u v : B → V) :
    (F ⊗ₖ F) (shuffle W (exchange S) (x,y)) (shuffle V (exchange T) (u,v)) *
      (G ⊗ₖ G) (x,y) (u,v) =
      let p := crossCopies W V S T ((x,y),(u,v))
      across S T F p.1.1 p.2.2 * across S T F p.1.2 p.2.1 *
        (across S T G p.1.1 p.2.1 * across S T G p.1.2 p.2.2) := by
  rw [kron_entry,kron_entry]
  conv_lhs =>
    simp only [← cutAt_apply S T F,← cutAt_apply S T G,
      exchange_cut_left,exchange_cut_right]
  rfl

variable [Fintype W] [Fintype V]

lemma term_exchange (F G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B) :
    term F G (exchange S) (exchange T) =
      ((across S T F * (across S T G)ᵀ) * (across S T F * (across S T G)ᵀ)).trace := by
  rw [trace_square_sum,term]
  let f (p : ((A → W) × (A → W)) × ((B → V) × (B → V))) :=
    (F ⊗ₖ F) (shuffle W (exchange S) p.1) (shuffle V (exchange T) p.2) *
      (G ⊗ₖ G) p.1 p.2
  let g (p : (Half W V S T × Half W V S T) × (Half W V (Sᶜ) (Tᶜ) × Half W V (Sᶜ) (Tᶜ))) :=
    across S T F p.1.1 p.2.2 * across S T F p.1.2 p.2.1 *
      (across S T G p.1.1 p.2.1 * across S T G p.1.2 p.2.2)
  rw [← Fintype.sum_prod_type f,← Fintype.sum_prod_type g]
  exact Fintype.sum_equiv (crossCopies W V S T) _ _ fun p =>
    term_exchange_entry F G S T p.1.1 p.1.2 p.2.1 p.2.2

/-- A lower bound on every term in the average follows from one estimate for
each cut. -/
theorem term_lower {F G : Matrix (A → W) (B → V) ℝ}
    (hf : BiSymmetric F) (hg : BiSymmetric G) {δ : ℝ}
    (h : ∀ S T, -(δ^2) ≤
      ((across S T F * (across S T G)ᵀ) * (across S T F * (across S T G)ᵀ)).trace)
    (σ : Equiv.Perm (A ⊕ A)) (τ : Equiv.Perm (B ⊕ B)) :
    -(δ^2) ≤ term F G σ τ := by
  obtain ⟨S,T,e⟩ := term_normal hf hg σ τ
  rw [e,term_exchange]
  exact h S T

#print axioms term_lower

end LogRank.ScaleAlgebra
