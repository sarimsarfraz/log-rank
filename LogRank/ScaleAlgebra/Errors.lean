module

public import LogRank.ScaleAlgebra.Contribution
public import LogRank.ScaleAlgebra.TraceLower

/-!
# Summing the error contributions over both crossing families
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L : Type} [Fintype I] [Fintype J]

lemma act_sum (p : Finset K) (q : Finset L) (X : K → Mat I) (Y : L → Mat J)
    (G : Matrix I J ℝ) :
    act (∑ i ∈ p, X i) (∑ j ∈ q, Y j) G =
    ∑ z ∈ p ×ˢ q, act (X z.1) (Y z.2) G := by
  rw [act,Matrix.sum_mul,Matrix.sum_mul,transpose_sum,Finset.sum_product]
  simp only [Matrix.mul_sum,act]

lemma ip_sum_left (p : Finset K) (F : K → Matrix I J ℝ) (X : Matrix I J ℝ) :
    ip (∑ i ∈ p, F i) X = ∑ i ∈ p, ip (F i) X := by
  simp only [ip,transpose_sum,Matrix.sum_mul,trace_sum]

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] {n : ℕ}
  {D : Family A W} {E : Family B V} {G : Matrix (A → W) (B → V) ℝ}

lemma sum_errors (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) :
    act (whole n D) (whole n E) G - act (uncrossed n D S) (uncrossed n E T) G =
      ∑ z ∈ errors S T, contribution n D E G S T z.1 z.2 := by
  rw [whole_expansion n D S,whole_expansion n E T,act_sum,errors,
    sum_erase_eq_sub (mem_product.mpr ⟨empty_crossings S,empty_crossings T⟩)]
  simp only [contribution,sideTerm_empty]

lemma error_pair (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) (w : Matrix (Words W S) (Words V T) ℝ)
    (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    ip (cutAt S T (act (whole n D) (whole n E) G) -
      act (assemble n D S ⊗ₖ assemble n D Sᶜ) (assemble n E T ⊗ₖ assemble n E Tᶜ)
        (cutAt S T G)) (w ⊗ₖ v) =
      ∑ z ∈ errors S T, ip (contribution n D E G S T z.1 z.2) (testTensor S T w v) := by
  rw [← ip_sum_left,← sum_errors]
  have hu (F : Matrix (A → W) (B → V) ℝ) :
      via (cutWords W S) (cutWords V T) (cutAt S T F) = F :=
    via_cancel' (cutWords W S) (cutWords V T) F
  have hs (P Q : Matrix (Words W S × Words W Sᶜ) (Words V T × Words V Tᶜ) ℝ) :
      via (cutWords W S) (cutWords V T) (P-Q) =
        via (cutWords W S) (cutWords V T) P - via (cutWords W S) (cutWords V T) Q := rfl
  rw [← ip_via (cutWords W S) (cutWords V T),hs,hu,via_act,hu]
  rfl

theorem error_bound (hn : 0 < n) (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n)
    (d : Qualified D) (e : Qualified E) (hg : TestBound n D E G)
    (S : Finset A) (T : Finset B) (w : Matrix (Words W S) (Words V T) ℝ)
    (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    |ip (cutAt S T (act (whole n D) (whole n E) G) -
      act (assemble n D S ⊗ₖ assemble n D Sᶜ) (assemble n E T ⊗ₖ assemble n E Tᶜ)
        (cutAt S T G)) (w ⊗ₖ v)| ≤
      tolerance n * √(energy w (assemble n D S) (assemble n E T)) *
        √(energy v (assemble n D Sᶜ) (assemble n E Tᶜ)) := by
  rw [error_pair]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (total_loss hn ha hb S T) (sqrt_nonneg _)) (sqrt_nonneg _))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_erase.mp hz).2
  exact contribution_bound d e hg hp hq w v

lemma uncrossed_energy (n : ℕ) (d : Admissible D) (e : Admissible E)
    (G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B) :
    energy (cutAt S T G) (assemble n D S ⊗ₖ assemble n D Sᶜ)
      (assemble n E T ⊗ₖ assemble n E Tᶜ) ≤ energy G (whole n D) (whole n E) := by
  have he : (uncrossed n E T).PosSemidef := pull_psd _
    (kron_psd (assemble_pd _ e _).posSemidef (assemble_pd _ e _).posSemidef)
  refine le_trans ?_ (energy_mono G (whole_pd n d).posSemidef he
    (uncrossed_dom n d S) (uncrossed_dom n e T))
  exact le_of_eq (energy_pull (cutWords W S).symm (cutWords V T).symm _ _ G)

/-- Every exchange term is bounded below by minus the squared tolerance. -/
theorem across_trace (hn : 0 < n) (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n)
    (d : Qualified D) (e : Qualified E) (hg : TestBound n D E G)
    (he : energy G (whole n D) (whole n E) = 1) (S : Finset A) (T : Finset B) :
    let X := across S T (act (whole n D) (whole n E) G) * (across S T G)ᵀ
    (-(tolerance n ^ 2)) ≤ (X * X).trace :=
  cut_trace_lower (assemble_pd n d.adm S) (assemble_pd n e.adm T)
    (assemble_pd n d.adm Sᶜ).posSemidef (assemble_pd n e.adm Tᶜ).posSemidef
    (cutAt S T (act (whole n D) (whole n E) G)) (cutAt S T G)
    ((uncrossed_energy n d.adm e.adm G S T).trans_eq he)
    (error_bound hn ha hb d e hg S T)

#print axioms across_trace

end LogRank.ScaleAlgebra
